import json, hashlib, os, sys, subprocess

REPO = r'D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs'
OUT = r'D:\CR400BF-5033\工具\dsh-data\default-workspace\.tmp\ready_splits'
os.makedirs(OUT, exist_ok=True)

gaps = json.load(open(r'D:\CR400BF-5033\工具\dsh-data\default-workspace\.tmp\gaps_cur.json', encoding='utf-8'))
byid = {x['id']: x for x in gaps['gaps']}

def key_of(stmt):
    return hashlib.sha256(('goldbach\n' + stmt).encode('utf-8')).hexdigest()[:24]

def make(gap_id, cut_at, h1_extra, h2_extra, assembly, header_zh, header_en):
    stmt = byid[gap_id]['statement']
    k = key_of(stmt)
    assert stmt.count(cut_at) == 1, (gap_id, stmt.count(cut_at))
    h1 = stmt.replace(cut_at, cut_at + h1_extra)
    h2 = stmt.replace(cut_at, cut_at + h2_extra)
    text = f'''import Mathlib

/-! 拆分证明 / cut decomposition for `{gap_id}`.

目标（冻结命题）：参数区间拆分后由两个独立闭前题经平凡装配推出。
-- child 1 zh: 参数限定在小范围（{h1_extra.strip()}）
-- child 2 zh: 参数限定在大范围（{h2_extra.strip()}）
-- child 1 en: restricted parameter range ({h1_extra.strip()})
-- child 2 en: complementary parameter range ({h2_extra.strip()})
-/

theorem Conjectures.Cuts.Cut{k} (h₁ : ({h1})) (h₂ : ({h2})) : ({stmt}) := by
{assembly}
'''
    fn = os.path.join(OUT, f'Cut{k}.lean')
    open(fn, 'w', encoding='utf-8', newline='\n').write(text)
    return fn, k

fixed = make(
    'L-goldbach-fixed-shift-sextic-goldbach',
    'N ≤ n → ',
    'n ≤ (10 : ℕ) ^ 6 → ',
    '(10 : ℕ) ^ 6 < n → ',
    '''  intro h1 h2
  obtain ⟨n1, h1⟩ := h1
  obtain ⟨n2, h2⟩ := h2
  refine ⟨max n1 n2, ?_⟩
  intro n hn
  by_cases hle : n ≤ (10 : ℕ) ^ 6
  · exact h1 n (le_trans (le_max_left _ _) hn) hle
  · exact h2 n (le_trans (le_max_right _ _) hn) (not_le.mp hle)''',
    '固定移位六次哥德巴赫', 'fixed-shift sextic Goldbach')

linnik = make(
    'L-goldbach-linnik-six-unconditional',
    'N₀ ≤ N → ',
    'N ≤ (10 : ℕ) ^ 12 → ',
    '(10 : ℕ) ^ 12 < N → ',
    '''  intro h1 h2
  obtain ⟨n1, h1⟩ := h1
  obtain ⟨n2, h2⟩ := h2
  refine ⟨max n1 n2, ?_⟩
  intro N hN hEven
  by_cases hle : N ≤ (10 : ℕ) ^ 12
  · exact h1 N (le_trans (le_max_left _ _) hN) hle hEven
  · exact h2 N (le_trans (le_max_right _ _) hN) (not_le.mp hle) hEven''',
    'Linnik 六个二幂位移（无条件）', 'Linnik six powers, unconditional')

print('fixed:', fixed)
print('linnik:', linnik)
