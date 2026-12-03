"""Split a frozen cut statement of the shape

    [prefix] ∃ (xK : ℕ), ∀ (xM ...), xK ≤ xM → <rest>

into two child statements at ``CUT`` and emit the assembly proof.  Pure
functions only; the caller writes the file and compiles it.

The prefix may mix: single antecedent hypotheses (``(GRH) →``), ``∀`` binder
runs with ``→`` hypotheses, and ``have name : T := e;`` definition chains
(which the assembly zeta-reduces with ``dsimp``).
"""

from __future__ import annotations

import re

CUT = 1_000_000

SUGAR1 = re.compile(r"∀ \((\w+) : ℕ\) ≥ (\w+), ")
SUGAR2 = re.compile(r"∀ (\w+) ≥ (\w+), ")
HAVE_HEAD = re.compile(r"^(?:have\s[^;]*;\s*)+", re.S)


def norm(st: str) -> str:
    st = SUGAR1.sub(lambda m: f"∀ ({m.group(1)} : ℕ), {m.group(2)} ≤ {m.group(1)} → ", st)
    st = SUGAR2.sub(lambda m: f"∀ {m.group(1)}, {m.group(2)} ≤ {m.group(1)} → ", st)
    return st


def _binder_names(group: str) -> list[str]:
    left = group.split(":")[0]
    return [w for w in left.replace(",", " ").split() if w]


def _balanced(s: str, i: int) -> int:
    """Index just after the bracket group starting at s[i] ('(' , '[' or '{')."""
    pairs = {"(": ")", "[": "]", "{": "}", "⦃": "⦄"}
    close = pairs[s[i]]
    depth = 0
    j = i
    while j < len(s):
        if s[j] == s[i] and s[i] in pairs:
            depth += 1
        elif s[j] == close:
            depth -= 1
            if depth == 0:
                return j + 1
        j += 1
    return -1


def _top_level_pos(s: str, targets: tuple[str, ...]) -> int:
    depth = 0
    for j, ch in enumerate(s):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif depth == 0 and s.startswith(targets, j):
            return j
    return -1


def analyze_prefix(prefix: str):
    """Return a list of items: ('hyp',) or ('binder', names) or ('have',)."""
    s = prefix
    i = 0
    items: list[tuple] = []
    while True:
        while i < len(s) and s[i].isspace():
            i += 1
        if i >= len(s):
            break
        if s.startswith("have ", i):
            j = _top_level_pos(s[i:], (";",))
            if j < 0:
                return None
            items.append(("have",))
            i += j + 1
            continue
        if s[i] == "∀":
            i += 1
            names: list[str] = []
            while True:
                while i < len(s) and s[i].isspace():
                    i += 1
                if i >= len(s):
                    return None
                if s[i] in "([{⦃":
                    if s[i] == "(":
                        end = _balanced(s, i)
                        if end < 0:
                            return None
                        names += _binder_names(s[i + 1:end - 1])
                        i = end
                    else:
                        end = _balanced(s, i)
                        if end < 0:
                            return None
                        names += _binder_names(s[i + 1:end - 1])
                        i = end
                    continue
                if s[i] == ",":
                    i += 1
                    break
                m = re.match(r"[A-Za-z_][\w']*", s[i:])
                if not m:
                    return None
                names.append(m.group(0))
                i += m.end()
            if not names:
                return None
            items.append(("binder", names))
            stop = _top_level_pos(s[i:], ("∃", "have "))
            body = s[i:] if stop < 0 else s[i:i + stop]
            arrows = body.count("→")
            items += [("hyp",)] * arrows
            i = i + (len(body) if stop < 0 else stop)
            continue
        if s[i] in "([{⦃":
            end = _balanced(s, i)
            if end < 0:
                return None
            items.append(("hyp",))
            i = end
            while i < len(s) and s[i].isspace():
                i += 1
            if i < len(s) and s[i] == "→":
                i += 1
            continue
        return None
    return items


def parse(st: str):
    st = norm(st)
    pos = st.find("∃ (")
    if pos < 0:
        return None
    prefix = st[:pos]
    items = analyze_prefix(prefix)
    if items is None:
        return None
    m = re.match(r"∃ \((x\d+) : ℕ\),\s*", st[pos:])
    if not m:
        return None
    kvar = m.group(1)
    body = st[pos + m.end():]
    m2 = re.match(r"∀ \((?P<names>[\w\s,]+) : ℕ\),\s*", body)
    if m2:
        names = [w for w in m2.group("names").replace(",", " ").split() if w]
    else:
        m2 = re.match(r"∀ (\w+),\s*", body)
        if not m2:
            return None
        names = [m2.group(1)]
    if not names:
        return None
    mvar, extras = names[0], names[1:]
    body2 = body[m2.end():]
    m3 = re.match(rf"{kvar} ≤ {mvar} →\s*", body2)
    if not m3:
        return None
    rest = body2[m3.end():]
    if re.search(rf"(?<![A-Za-z0-9_]){kvar}(?![A-Za-z0-9_])", rest):
        return None  # the witness also occurs in the conclusion: not splittable this way
    head = st[: pos + m.end() + m2.end() + m3.end()]
    return {"prefix": prefix, "items": items, "kvar": kvar, "mvar": mvar,
            "extras": extras, "head": head, "rest": rest, "st": st}


def classify(parsed) -> str:
    if parsed is None:
        return "unsupported"
    items = parsed["items"]
    kinds = {it[0] for it in items}
    if not items:
        return "BASE"
    if "binder" in kinds and "have" not in kinds and "hyp" not in kinds:
        return "PI"
    return "PREFIX"


def split(parsed):
    kind = classify(parsed)
    if kind == "unsupported":
        return None
    kvar, mvar, head, rest = parsed["kvar"], parsed["mvar"], parsed["head"], parsed["rest"]
    prefix, items = parsed["prefix"], parsed["items"]
    extras = parsed.get("extras") or []
    mvars = " ".join([mvar] + extras)
    child1 = head + f"{mvar} ≤ {CUT} → " + rest
    child2 = prefix + f"∀ ({mvars} : ℕ), {CUT} ≤ {mvar} → " + rest
    args: list[str] = []
    intro_tokens: list[str] = []
    has_have = False
    for item in items:
        if item[0] == "binder":
            for _ in item[1]:
                args.append(f"a{len(args) + 1}")
                intro_tokens.append(args[-1])
        elif item[0] == "hyp":
            args.append(f"h{len(args) + 1}")
            intro_tokens.append(args[-1])
        else:
            has_have = True
    all_args = " ".join(args)
    body: list[str] = []
    if has_have:
        body.append("  dsimp only")
    if intro_tokens:
        body.append(f"  intro {' '.join(intro_tokens)}")
    if args:
        body.append("  try dsimp only at h₁ h₂")
        body.append(f"  rcases (h₁ {all_args}) with ⟨K₁, hK₁⟩")
    else:
        body.append("  rcases h₁ with ⟨K₁, hK₁⟩" if not has_have else "  try dsimp only at h₁ h₂ ⊢\n  rcases h₁ with ⟨K₁, hK₁⟩")
    body += [
        f"  refine ⟨max K₁ {CUT}, ?_⟩",
        f"  intro {mvars} h{mvar}",
        f"  rcases le_total {mvar} {CUT} with h | h",
        f"  · exact hK₁ {mvars} (le_trans (le_max_left _ _) h{mvar}) h",
        (f"  · exact h₂ {mvars} h" if not args else f"  · exact h₂ {all_args} {mvars} h"),
    ]
    return {"kind": kind, "child1": child1, "child2": child2, "body": body}


def theorem(module: str, head: str, split_result) -> str:
    lines = [f"theorem {module} (h₁ : {split_result['child1']}) (h₂ : {split_result['child2']}) :",
             f"    ({head}) := by"]
    lines += split_result["body"]
    return "\n".join(lines)
