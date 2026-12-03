# GRH 鏉′欢璺�绾匡細鍚� P3 杩涘彂鐨勫舰寮忓寲璁″垝

## 0. 鐩�鏍囦笌鐜扮姸

骞冲彴鐖堕�� `L-goldbach-dyadic-central-prime-mass`锛�2799 鍒嗭級鍞�涓�缂哄彛鏄� **P3**
(`DyadicCellReflectedCancellation`)銆傛垜浠�宸插湪 `dyadic/P3_goldbach_formal.lean` 涓�鏈哄櫒楠岃瘉锛�

* `p3_and_p1_imply_goldbach`锛歅1 鈭� P3 鈬� 姣忎釜鍏呭垎澶х殑 `2^k` 鏄�涓ょ礌鏁颁箣鍜岋紱
* `p3_implies_band_mass`锛歅1 鈭� P3 鈬� 涓�闂村甫鍔犳潈 Goldbach 璐ㄩ噺 鈮� `n/64`銆�

鍥犳�� **P3 鐨勬棤鏉′欢璇佹槑 = 寮�鏀鹃棶棰�**銆傛湰璁″垝璧板敮涓�鍙�鑳界殑鎶�鏈�璺�绾匡細鐢ㄤ粨搴撳凡浣滀负瀹氱悊鎻愪緵鐨�
RH/GRH锛坄ResearchSupport.GRHSource.Main`锛歚riemannHypothesis`銆乣LFunction_ne_zero_of_half_lt_re`銆�
`LFunction_eq_zero_re`銆乣PrimitiveDirichletLZerosOnLine`銆乣riemannZeta_eq_zero_re`锛夊姞鍦嗘硶锛�
鎶� P3 鍖栧綊涓烘樉寮忕殑鐗瑰緛鍜�/绱犳暟瀵逛及璁°��

## 1. 鐜版湁鍙�澶嶇敤璧勪骇锛堜粨搴撳唴锛�

| 妯″潡 | 鍐呭�� |
| --- | --- |
| `Conjectures/Goldbach/DyadicCellParentAssembly.lean` | P1/P2/P3 鈬� 鐖堕�橈紙16 琛岋級 |
| `Conjectures/Goldbach/DyadicCellWindowTransfer.lean` | P1 鈬� P2锛堝崟鍏冩亽绛夊紡銆佹眰鍜屾崲搴忋�乣n/32 + 危cell 鈮� 危central`锛� |
| `Conjectures/Goldbach/DyadicCellShortPrimeFloor.lean` | P1锛�1.9 MB 璇佷功璁＄畻锛� |
| `Conjectures/Goldbach/DyadicReflectedPrimeTwo.lean` | 鍙嶅皠绱犳暟瀵规亽绛夊紡锛堟ā 2q 鐨勭簿纭� identity锛� |
| `Conjectures/Goldbach/DyadicCoarseReflectionBudget.lean` | 鐗瑰緛鍜屼笂鐣� 鈬� 鍙嶅皠鍜岀殑涓婄晫锛圙RH 鍨嬭緭鍏ワ級 |
| `Conjectures/Goldbach/RhSchoenfeldPsi.lean` | RH 鈬� `|蠄(x) 鈭� x| 鈮� 鈭歺 log虏x/(8蟺)` |
| `Conjectures/Goldbach/GmSmoothedExplicitFormula.lean`銆乣GmDirichletZeroCount.lean`銆乣ZetaZeroCountExplicit.lean` | 骞虫粦鏄惧紡鍏�寮忋�丏irichlet 闆剁偣璁℃暟銆佄� 闆剁偣璁℃暟 |
| `ResearchSupport/GRHSource/Main.lean` | GRH 浜旀潯涓荤粨璁猴紙宸蹭綔涓� theorem锛� |

**缂哄彛**锛氫粨搴撴病鏈夊渾娉曞熀寤猴紙major/minor arcs銆佹寚鏁板拰銆佸�囧紓绾ф暟銆乂inogradov 浼拌�★級锛屼篃娌℃湁 Granville
銆孏RH 鈬� Goldbach 娓愯繎銆嶇殑褰㈠紡鍖栥��

## 2. 鏁板�︽柟妗堬紙姣忓崟鍏� j 鐨勫弽灏勫拰锛�

璁� `e(伪) = exp(2蟺i伪)`锛宍S_j(伪) = 危_{t<H} w(n/2 + jH + t) e((n/2+jH+t)伪)`锛宍T_j(伪) = 危_{t<H} w(n 鈭� (n/2+jH+t)) e(鈭�(n/2+jH+t)伪)`銆�
鍗曞厓鍙嶅皠鍜� `E_j = 危_s a_s b_s 鈭� (危a)(危b)/H` 鍙�鍐欐垚

```
E_j = 鈭玙0^1 S_j(伪) T_j(伪) e(鈭抧伪) d伪 鈭� (危a)(危b)/H .
```

鍦嗘硶澶勭悊锛�
1. **涓诲姬**锛坄伪` 闈犺繎鍒嗘瘝灏忕殑鏈夌悊鏁� `a/q`锛宍q 鈮� Q`锛夛細GRH 涓嬫樉寮忓叕寮忕粰鍑烘瘡涓�绐楀彛绱犳暟鍜岀殑娓愯繎涓婚」锛�
   涓婚」璐＄尞涓哄�囧紓绾ф暟 `饾敄(n)` 涔樼獥鍙ｈ川閲忕殑涔樼Н锛宍饾敄(n) 鈮� 1`锛屾晠 `E_j 鈮� 鈭�(1/8)H` 鏈変綑閲忋��
2. **娆″姬**锛欸RH 涓嬪�� `L`-鍑芥暟闆剁偣姹傚拰缁� `|S_j(伪)| 鈮� H (log n)^{-A}`锛圴inogradov 鍨嬶級锛�
   `|鈭玙饾敧| 鈮� H虏 (log n)^{-A} 鈮� H`銆�
3. **璇�宸�**锛氭樉寮忓叕寮忕殑璇�宸� `O(鈭歺 log虏x)` 杩滃皬浜庣獥鍙ｈ川閲� `H 鈮� n^{3/4}`銆�

缁撹�猴細`CellBounds k`锛堟瘡鍗曞厓 `E_j 鈮� 鈭扝/8`锛夆�斺�旀�ｆ槸鏈�浠撳簱鏂伴�ㄦ灦鎵�闇�鐨勯偅鏉¤緭鍏ャ��

## 3. Lean 閲岀▼纰�

* **M1锛堝凡瀹屾垚锛�** `dyadic/P3_grh_skeleton.lean`锛歚CellBounds k 鈫� 鈭抧/64 鈮� CellSum k`锛�
  绾�绠楁湳锛坄B路H = n/8`锛夛紝`lean 4.36.0` 缂栬瘧閫氳繃銆佹棤 `sorry`銆�
* **M2** 鎶娿�屼富寮� + 娆″姬 鈬� `CellBounds k`銆嶅舰寮忓寲涓轰竴鏉�**鏄惧紡鐨勮В鏋愬亣璁�**锛堝父鏁板啓姝伙紝
  渚夸簬浠ュ悗鏇挎崲涓鸿瘉鏄庯級锛歚theorem cellBounds_of_grh_analytic (hAnalytic : 鈥�) : CellBounds k`銆�
* **M3** 濂囧紓绾ф暟涓嬬晫 `饾敄(n) 鈮� 1`锛堝垵绛夛紝鍙�鐢ㄤ粨搴撶殑 `DyadicReflectedPrimeTwo` 绛夋亽绛夊紡锛夈��
* **M4** 浠� `ResearchSupport.GRHSource.Main` 鎺ㄥ嚭娆″姬浼拌�★紙鏈�闅撅紝闇�瑕侀浂鐐硅�℃暟 + 鏄惧紡鍏�寮� +
  `L`-鍑芥暟鐨� Vinogradov 浼拌�★級銆�
* **M5** 缁勮�咃細`P3 := 鈭� K, 鈭� k 鈮� K, CellSum k 鈮� 鈭抧/64` 鈬� 鎺ュ洖鐖堕�樸��

## 4. 椋庨櫓涓庡垽鏂�

* M4 鏄�鏁版湀绾у伐绋嬶紱鍗充娇瀹屾垚锛屽钩鍙伴�樼洰瑕佹眰**鏃犳潯浠�**璇�鍙ヤ笖 `gap.imports = []`锛�
  瀵煎叆 `ResearchSupport.GRHSource.Main` 鏄�鍚﹁��鎺ュ彈浠嶉渶纭�璁わ紙鍙備笌鎸囧崡鍙�璇淬�屽厑璁告椂銆嶏級銆�
* 鍥犳�ゆ湰璺�绾跨殑鐜板疄浠峰�兼槸锛�(a) 鎶� P3 鎷嗘垚鍙�閫愭潯褰㈠紡鍖栫殑瑙ｆ瀽杈撳叆锛�(b) 浜у嚭涓�浠藉彲澶嶇敤鐨�
  鍦嗘硶楠ㄦ灦锛�(c) 鑻ュ钩鍙版棩鍚庡厑璁� GRH 瀵煎叆锛屽彲鐩存帴鎺ヤ笂銆�

## 5. 进度更新（M2 已完成）

* **M2 (已完成)** `dyadic/P3_grh_m2.lean`（Lean 4.36.0，编译 exit=0，无 `sorry`）：
  * `CellDecomp`：`refSum = ∑ a_s b_s ? (∑a)(∑b)/H`（纯代数恒等式，已作为独立 Prop 留出）；
  * `cellBounds_of_mean_upper`：`CellDecomp` + 每单元 `(∑a)(∑b)/H ≤ ∑ a_s b_s + H/8` ? `CellBounds`；
  * `cellSum_ge_of_cellBounds`：`CellBounds` ? `?n/64 ≤ CellSum`（`B·H = n/8`）。
  因此从「主弧均值上界」到 P3 只剩纯代数的 `CellDecomp` 与 M3/M4 的解析输入。

## 6. 杩涘害鏇存柊锛圡2-a 涓� M3 宸插畬鎴愶級

* **M2-a锛堝凡瀹屾垚锛�** cellDecomp锛氣垜_{s,t}(a_s鈭抋_t)(b_s鈭抌_t) = 2H鈭慳_s b_s 鈭� 2(鈭慳)(鈭慴)锛�
  鍗� efSum = 鈭� a_s b_s 鈭� (鈭慳)(鈭慴)/H锛屽湪 Lean 閲屽�逛换鎰忕獥鍙ｅ嚱鏁拌瘉鏄庯紝鏃� sorry銆�
* **M3锛堝凡瀹屾垚锛�** p3_of_cellBounds锛氳嫢姣忎釜 k 鈮� 12 婊¤冻 CellBounds k锛�
  鍒欏钩鍙� P3 璇�鍙ワ紙鈭� K, 鈭� k 鈮� K, 鈭抧/64 鈮� CellSum k锛屽惈 let n/H/B/p/a/b 閾撅級鎴愮珛銆�
* 鐜板湪 P3 鐨勫敮涓�鍓╀綑杈撳叆鏄� **M2-b 鐨勫潎鍊间笂鐣�**锛�
  (鈭慳)(鈭慴)/H 鈮� 鈭� a_s b_s + H/8锛堝嵆涓诲姬瀵硅�掕川閲忓帇杩囦袱涓�绐楀彛璐ㄩ噺鐨勪箻绉�锛夛紝
  浠ュ強 M4锛氫粠 ResearchSupport.GRHSource.Main 鎺ㄥ嚭璇ヤ笂鐣屻��
## 7. M3/M4 鎺ュ彛瀹屾垚锛堟湰杞�锛�

鏂囦欢 dyadic/P3_grh_m2.lean锛圠ean 4.36.0 缂栬瘧 exit=0锛屾棤 sorry锛夌幇鍦ㄦ彁渚涳細

* cellDecomp锛�efSum = 鈭� a_s b_s 鈭� (鈭慳)(鈭慴)/H锛堝潎鍊煎満鍒嗚В锛屾満鍣ㄩ獙璇侊級锛�
* cellBounds_of_mean_upper锛氬崟鍏冧笂鐣� (鈭慳)(鈭慴)/H 鈮� 鈭慳_s b_s + H/8 鈬� CellBounds锛�
* cellSum_ge_of_cellBounds锛欳ellBounds 鈬� 鈭抧/64 鈮� CellSum锛圔路H = n/8 绠楁湳锛夛紱
* P3Statement锛氬钩鍙� P3 鍐荤粨璇�鍙ョ殑 Lean 瀹氫箟锛�
* MajorArcInput锛歁4 鐨勫敮涓�瑙ｆ瀽杈撳叆锛堥�愬崟鍏冪殑鍧囧�间笂鐣岋級锛�
* p3_of_cellBounds : (鈭� k 鈮� 12, CellBounds k) 鈫� P3Statement锛�
* p3_of_major_arc : (鈭� k 鈮� 12, MajorArcInput k) 鈫� P3Statement銆�

鍗筹細**P3 鈬愩�岄�愬崟鍏冧富寮у潎鍊间笂鐣屻��**锛屽叾浣欏叏閮ㄦ満鍣ㄦ��鏌ャ�侻4 鐨勪换鍔″氨鏄�
浠� ResearchSupport.GRHSource.Main锛�iemannHypothesis銆丩Function_ne_zero_of_half_lt_re锛�
鍔犱笂鍦嗘硶锛堢敓鎴愬嚱鏁� + 涓诲姬濂囧紓绾ф暟 + 娆″姬 Vinogradov/GRH 鐣岋級鎺ㄥ嚭 MajorArcInput銆�
涓嬩竴姝ワ紙M4a锛夊厛鎶婂崟鍏冨拰鍐欐垚鍗曚綅鍦嗕笂鐨勭Н鍒�
S = 鈭玙0^1 |鈭慱s 螞(p_s) e(s伪)|虏 e(鈭抧伪) d伪锛屾妸涓诲姬/娆″姬鎷嗘垚鍙�褰㈠紡鍖栫殑瀵硅薄銆�
## 8. M4a 杩涘睍锛氬渾娉曟�ｄ氦鎬э紙鏈哄櫒楠岃瘉锛�

dyadic/P3_grh_m4a.lean锛圠ean 4.36.0 缂栬瘧 exit=0锛夛細

* integral_cexp_two_pi_I_mul_int (m : 鈩�)锛�
  鈭玙0^1 exp(2蟺i路m路x) dx = if m = 0 then 1 else 0銆�
  璇佹槑璺�寰勶細HasDerivAt 鍙嶅�� exp(c路x)/c锛圕omplex.ofRealCLM.hasDerivAt + HasDerivAt.cexp + div_const锛夛紝
  intervalIntegral.integral_eq_sub_of_hasDerivAt锛岀��鐐圭敤
  Complex.exp_int_mul_two_pi_mul_I : exp(鈫憂 * (2蟺i)) = 1銆�
  锛堟敞鎰忔湰 Mathlib 娌℃湁鐜版垚鐨� integral_exp_mul_I锛汣omplex.exp_mul_I 鏄� Euler 鍏�寮忋�傦級
* exp_mul_exp_neg u v x : exp(2蟺i u x)路exp(鈭�2蟺i v x) = exp(2蟺i (u鈭抳) x)锛堚啇 Complex.exp_add + push_cast + ing锛夈��

**寰呭姙锛圡4a 绗�浜岄儴鍒嗭級**锛氭妸鍗曞厓鍜屽啓鎴愮Н鍒�
鈭慱s a_s b_s = 鈭玙0^1 (鈭慱s a_s e(p_s x))路(鈭慱t b_t e(鈭抪_t x)) dx銆�
Lean 渚у凡瀹氫綅涓変釜鍏蜂綋闅滅�嶏紝涓嬫�＄洿鎺ユ寜姝ゆ竻鍗曞啓锛�
1. 娌℃湁 intervalIntegral.integral_finset_sum锛岄渶鍏堢敤 Finset.induction + intervalIntegral.integral_add 鑷�寤猴紱
2. intervalIntegral.integral_add 鐨勫弬鏁板舰鎬佷笌鐩磋�変笉鍚岋紙鎶� Application type mismatch锛夛紝闇� #check 鏍″噯锛�
3. 瀵硅�掑寲鐢� Finset.sum_eq_single + 棰戠巼鏄犲皠鍗曞皠鎬э紙p s = p t 鈫� s = t锛夛紝
   澶嶆暟鐗堝厛璇� ((鈭� a_s b_s : 鈩�) : 鈩�) = 鈭� 鈥︼紝瀹炴暟鐗堝彇 .re銆�
## 9. M4a complete (machine-checked)

- `P3GrhIntegral.lean` now proves: integral_cexp_two_pi_I_mul_int (orthogonality), intervalIntegrable_finset_sum, intervalIntegral_finset_sum and sum_diag_eq_integral (diagonal cell sum = integral of squared amplitude).
- Remaining: M4b (major-arc lower bound for the amplitude integral), M4c (explicit zero-count input).


- M4a+ (`sum_products_eq_integral`): for injective frequencies `p`, the weighted diagonal sum equals the integral of the product of the two amplitudes. This is the analytic entry point for the major-arc estimate.

- M4a++ (`refSum_eq_integral`): the cell sum of the dyadic task is now formally equal to `Re 鈭� A路B 鈭� (危a)(危b)/H` with `A = 危 a_s e(p_s x)`, `B = 危 b_t e(鈭抪_t x)`; all of `cellDecomp`, the orthogonality pairing and the finite-sum integral are machine-checked.

## 10. M4b, first layer: lag decomposition + signed criterion (machine-checked)

`P3GrhLag.lean` (imports `P3GrhM2`) proves, all with no `sorry`:

* `lag_decomp_general`: for a symmetric kernel `f` with zero diagonal,
  `sum_{s,t<H} f s t = 2 * sum_{d=1}^{H-1} sum_{s<H-d} f s (s+d)`.
* `sum_Ico_sub_reflect`: the reindexing `d |-> H - d` used above.
* `cell_double_eq_two_lag`: the dyadic cell double sum is twice its lag sum.
* `refSum_eq_lagSum_div`: `refSum k j = cellLagSum k j / H k` - the reflected
  bound is a *lag average*, exactly the rearrangement requested by the task brief.
* `eq_pos_part_sub_neg_part` / `sum_eq_pos_part_sub_neg_part`: `x = max 0 x - max 0 (-x)`.
* `cellLagSum_eq_aligned_sub_opposed`: the lag sum splits into aligned pairs
  (increments of the same sign) minus opposed pairs.
* `refSum_eq_aligned_sub_opposed_div` and `cell_bound_iff_signed`:
  the per-cell bound `-H/8 <= refSum` is equivalent to
  `-H^2/8 <= alignedPart - opposedPart`.
* `p3_of_signed_cells`: **P3 follows from the per-cell signed inequalities**
  `alignedPart k j - opposedPart k j >= -H k^2 / 8` for all `k >= 12`, `j < B k`.

So the whole platform statement is now reduced to a single family of
sign-counting inequalities: in each dyadic cell, the total strength of
sign-agreeing lag increments must exceed the strength of sign-opposing ones
by at most `H^2/8`. That is the "odd-character interference" input in the
task brief; it is not derivable from crude size bounds
(see `P3_grh_obstruction.lean`: an explicit weight family makes the cell sum
equal to `-H/4 < -H/8`).
