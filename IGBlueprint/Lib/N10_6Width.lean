import IGBlueprint.Lib.N10_6WidthGen
import IGBlueprint.Lib.N10_6WidthPad
import IGBlueprint.Lib.N10_6Stop
import IGBlueprint.Lib.N10_6Tilt
import IGBlueprint.Lib.N10_5Fin

/-!
# Node 10.6: a balanced time before the outer radius

`width106`: apart from an event of probability `C * R ^ (-c)`, a stage of infinite life has a time
at which its two gaps are comparable and their sum lies between `b R^(1/4)` and `b √R`.

The evolution is extended to one with outermost marks `-b` and `b` (`pad_both`), so that the images
of these two points are force points. The first exit from the region where the width is below
`b √R`, and the gaps are not comparable once the width exceeds `b R^(1/4)`, happens at a finite
time since the width grows at least like `4 √t`. If no balanced time exists, the width at the exit
is at least `b √R`, and the supermartingale of `test_width` bounds the probability (`tail_exit`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N10_6

open IGBlueprint IGBlueprint.Lib InteractingSLE
open N2_6 IGBlueprint.Lib.N10_5
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N4_6PrefixGeom
open InteractingSLE.MartChar.RealFlow

/-! ### The first exit along a path -/

/-- The gauge of `wQ` written with the gaps of a driver. -/
def gaugeQ (b ε g0 g1 : ℝ) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  max (gapSum f b t - g1) (min (gapSum f b t - g0)
    (min (gapR f b t - ε * gapSum f b t) (gapL f b t - ε * gapSum f b t)))

theorem continuous_gaugeQ {b ε g0 g1 : ℝ} {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    Continuous (gaugeQ b ε g0 g1 f) :=
  ((continuous_gapSum hf b).sub continuous_const).max
    (((continuous_gapSum hf b).sub continuous_const).min
      (((continuous_gapR hf b).sub (continuous_const.mul (continuous_gapSum hf b))).min
        ((continuous_gapL hf b).sub (continuous_const.mul (continuous_gapSum hf b)))))

/-- Without a balanced time the gauge first vanishes at a time of width at least `g1`. -/
theorem exists_exit {b ε g0 g1 : ℝ} {f : ℝ≥0 → ℝ} (hf : Continuous f) (hg1 : 0 ≤ g1)
    (hno : ∀ t, margin b g0 g1 ε f t < 0) :
    ∃ t : ℝ≥0, 0 ≤ gaugeQ b ε g0 g1 f t ∧ (∀ s < t, gaugeQ b ε g0 g1 f s < 0) ∧
      g1 ≤ gapSum f b t := by
  have hT : 0 ≤ gaugeQ b ε g0 g1 f ((g1 / 4) ^ 2).toNNReal := by
    refine le_max_of_le_left (sub_nonneg.2 ?_)
    have h1 := four_sqrt_le_gapSum hf b ((g1 / 4) ^ 2).toNNReal
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq (by linarith)] at h1
    linarith
  obtain ⟨t, -, h1, h2⟩ := firstHit_spec (continuous_gaugeQ hf) (T := ⊤)
    ((firstHit_le hT).trans_lt ENNReal.coe_lt_top)
  refine ⟨t, h1, h2, ?_⟩
  by_contra h3
  have h3 := not_le.1 h3
  rcases le_max_iff.1 h1 with h4 | h4
  · linarith
  · rw [le_min_iff, le_min_iff, sub_nonneg, sub_nonneg, sub_nonneg] at h4
    exact absurd (margin_nonneg.2 ⟨h4.1, h3.le, h4.2.2, h4.2.1⟩) (not_le.2 (hno t))

/-! ### The coordinates of the padded evolution -/

section Coordinates

variable {Ω : Type} {nL nR : ℕ} {S : Proc Ω nL nR} {y : Ω}

theorem cW_sat (t : ℝ≥0) : cW S.q (sat S t y) = S.W t y := by
  change S.W t y - Real.sqrt S.q * S.B t y + Real.sqrt S.q * S.B t y = S.W t y
  ring

theorem path_continuous (hp : S.Path y) (hζ : S.ζ y = ⊤) : Continuous fun t => S.W t y := by
  have h1 := hp.2.2.2.1
  rw [hζ] at h1
  rw [← continuousOn_univ]
  exact h1.mono fun t _ => ENNReal.coe_lt_top

theorem ord_path (hp : S.Path y) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < S.ζ y) : Ord S.q (sat S t y) := by
  obtain ⟨-, -, -, -, -, -, h1, h2, h3, h4, -⟩ := hp
  refine ⟨fun j => ?_, fun i => ?_, h1 t ht, h4 t ht⟩
  · rw [cW_sat]
    exact h2 t ht j
  · rw [cW_sat]
    exact h3 t ht i

variable {b : ℝ} {D : WD nL nR}

theorem wa_sat (hp : S.Path y) (hζ : S.ζ y = ⊤) (hDq : D.q = S.q) (hi : S.xR D.iP = b)
    (t : ℝ≥0) : wa D (sat S t y) = gapR (fun s => S.W s y) b t := by
  have h1 : S.VR D.iP t y = rightImg (Ito.rpath fun s => S.W s y) (S.xR D.iP) t :=
    WangWu.vR_eq_rightImg hp (path_continuous hp hζ) (by rw [hζ]; exact ENNReal.coe_lt_top) D.iP
  unfold wa
  rw [hDq, cW_sat]
  change S.VR D.iP t y - S.W t y = _
  rw [h1, hi]
  rfl

theorem wc_sat (hp : S.Path y) (hζ : S.ζ y = ⊤) (hDq : D.q = S.q) (hj : S.xL D.jM = -b)
    (t : ℝ≥0) : wc D (sat S t y) = gapL (fun s => S.W s y) b t := by
  have h1 : S.VL D.jM t y = -rightImg (fun s => -Ito.rpath (fun s => S.W s y) s) (-S.xL D.jM) t :=
    WangWu.vL_eq_neg_rightImg hp (path_continuous hp hζ) (by rw [hζ]; exact ENNReal.coe_lt_top) D.jM
  unfold wc
  rw [hDq, cW_sat]
  change S.W t y - S.VL D.jM t y = _
  rw [h1, hj, neg_neg]
  change S.W t y - -rightImg (fun s : ℝ => -S.W s.toNNReal y) b t =
    rightImg (fun s : ℝ => -S.W s.toNNReal y) b t - -S.W t y
  ring

theorem wG_sat (hp : S.Path y) (hζ : S.ζ y = ⊤) (hDq : D.q = S.q) (hi : S.xR D.iP = b)
    (hj : S.xL D.jM = -b) (t : ℝ≥0) :
    wG D (sat S t y) = gapSum (fun s => S.W s y) b t := by
  rw [← wa_add_wc, wa_sat hp hζ hDq hi, wc_sat hp hζ hDq hj]
  unfold gapSum
  ring

theorem wQ_sat {ε g0 g1 : ℝ} (hp : S.Path y) (hζ : S.ζ y = ⊤) (hDq : D.q = S.q)
    (hi : S.xR D.iP = b) (hj : S.xL D.jM = -b) (t : ℝ≥0) :
    wQ D ε g0 g1 (sat S t y) = gaugeQ b ε g0 g1 (fun s => S.W s y) t := by
  unfold wQ gaugeQ
  rw [wG_sat hp hζ hDq hi hj, wa_sat hp hζ hDq hi, wc_sat hp hζ hDq hj]

end Coordinates

/-! ### The bound for the padded evolution -/

section Bound

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {nL nR : ℕ} {S : Proc Ω nL nR}

theorem exit_bound (hE : Evo S P F) (hord : IsOrderedForceWord S.xL S.xR)
    (hthr : ¬ ForceWord.ThresholdCondition S.ρL S.ρR 0 S.xL S.xR) (hq : 0 < S.q)
    {j : Fin nL} {i : Fin nR} (hj : ∀ j', j' ≤ j) (hi : ∀ i', i' ≤ i) {b : ℝ} (hb : 0 < b)
    (hxj : S.xL j = -b) (hxi : S.xR i = b) {lam ε m K g0 g1 N : ℝ} (hl : 0 < lam)
    (hl1 : lam ≤ 1) (hε : 0 < ε) (hg0 : 2 * b < g0) (hg1 : g0 < g1) (hK0 : 0 ≤ K)
    (hK : 2 * K * lam = 2 * lam + 4 + S.q + ∑ i, S.ρR i + ∑ j, S.ρL j) (hm : 0 ≤ m)
    (hml : m ≤ 2 + ∑ j, S.ρL j - 2 * lam) (hmr : m ≤ 2 + ∑ i, S.ρR i - 2 * lam)
    (hεm : 2 * K * lam * ε ≤ m * (1 - ε)) (hN : N = ∑ i, |S.ρR i| + ∑ j, |S.ρL j|) :
    P {y | S.ζ y = ⊤ ∧ ∀ t, margin b g0 g1 ε (fun s => S.W s y) t < 0} ≤
      ENNReal.ofReal (((2 * b) ^ lam * (1 + N / 4) + K * g0 ^ lam) / (3 / 4 * g1 ^ lam)) := by
  have hg0p : 0 < g0 := by linarith
  have hg1p : 0 < g1 := by linarith
  set D : WD nL nR := ⟨S.q, lam, K, g0 ^ lam, i, j, S.ρL, S.ρR⟩ with hD
  have hApos : 0 < g0 ^ lam := Real.rpow_pos_of_pos hg0p _
  have hv : 0 < 3 / 4 * g1 ^ lam := by have := Real.rpow_pos_of_pos hg1p lam; positivity
  have hok : Test S.q S.ρL S.ρR {z | 0 < wG D z} (wQ D ε g0 g1) (wPhi D) 0 (K * g0 ^ lam) :=
    test_width D (ε := ε) (m := m) (C0 := 2 * K * lam) (g0 := g0) (g1 := g1) hq.le hl hl1 hε hg0p
      rfl hi hj hK (by positivity) rfl hm hml hmr hεm
  have hG0 : wG D S.z0 = 2 * b := by
    change S.xR i - S.xL j = 2 * b
    rw [hxi, hxj]
    ring
  have hW0 : cW D.q S.z0 = 0 := by
    change (0 : ℝ) + Real.sqrt S.q * 0 = 0
    ring
  have ha0 : wa D S.z0 = b := by
    unfold wa
    rw [hW0]
    change S.xR i - 0 = b
    rw [hxi, sub_zero]
  have hc0 : wc D S.z0 = b := by
    unfold wc
    rw [hW0]
    change 0 - S.xL j = b
    rw [hxj]
    ring
  have hS0 : wS D S.z0 ≤ b * N := by
    change ∑ i', |S.ρR i'| * (S.xR i - S.xR i') + ∑ j', |S.ρL j'| * (S.xL j' - S.xL j) ≤ b * N
    rw [hN, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i' _ => ?_) (Finset.sum_le_sum fun j' _ => ?_)
    · rw [mul_comm b]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      linarith [hord.2.2.2 i', hxi]
    · rw [mul_comm b]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      linarith [hord.2.1 j', hxj]
  have hz0 : S.z0 ∈ {z | 0 < wG D z} := by
    change 0 < wG D S.z0
    rw [hG0]
    linarith
  have hQ0 : wQ D ε g0 g1 S.z0 < 0 := by
    unfold wQ
    rw [hG0]
    exact max_lt (by linarith) ((min_le_left _ _).trans_lt (by linarith))
  have hmain := tail_exit S hE hthr hq hok hz0 hQ0 hv
  have hstart : wPhi D S.z0 ≤ (2 * b) ^ lam * (1 + N / 4) :=
    wPhi_start D hK0 hApos hb hG0 (by rw [ha0]; exact hb.le) (by rw [hc0]; exact hb.le) hS0
  refine le_trans ?_ (hmain.trans (ENNReal.ofReal_le_ofReal ?_))
  · have hpath : ∀ᵐ y ∂P, S.Path y := hE.2.2.2.2
    refine measure_mono_ae ?_
    filter_upwards [hpath] with y hp hy
    obtain ⟨hζ, hno⟩ := hy
    have hf : Continuous fun s => S.W s y := path_continuous hp hζ
    have hf0 : S.W 0 y = 0 := hp.1
    have hlife : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S.ζ y := fun t => by
      rw [hζ]
      exact ENNReal.coe_lt_top
    have hG : ∀ t, wG D (sat S t y) = gapSum (fun s => S.W s y) b t := fun t =>
      wG_sat hp hζ rfl hxi hxj t
    have hQ : ∀ t, wQ D ε g0 g1 (sat S t y) = gaugeQ b ε g0 g1 (fun s => S.W s y) t := fun t =>
      wQ_sat hp hζ rfl hxi hxj t
    have hpos : ∀ t, 0 < wG D (sat S t y) := fun t => by
      rw [hG]
      have h1 := gapSum_mono hf b (zero_le : 0 ≤ t)
      rw [gapSum_zero hf hf0 hb.le] at h1
      linarith
    obtain ⟨t, h1, h2, h3⟩ := exists_exit hf hg1p.le hno
    refine ⟨t, hlife t, fun s _ => hpos s, fun s hs => ?_, ?_, ?_⟩
    · rw [hQ]
      exact h2 s hs
    · rw [hQ]
      exact h1
    · refine le_trans ?_ (wPhi_low D hK0 hApos hi hj (hpos t) (ord_path hp (hlife t)))
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [hG]
      exact Real.rpow_le_rpow hg1p.le h3 hl.le
  · exact div_le_div_of_nonneg_right (by linarith) hv.le

end Bound

/-! ### Constants -/

/-- The bound of `exit_bound` at the radii `b R^(1/4)` and `b √R`. -/
theorem ratio_le {b R lam N K : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (hN : 0 ≤ N) :
    ((2 * b) ^ lam * (1 + N / 4) + K * (b * R ^ ((1 : ℝ) / 4)) ^ lam) /
        (3 / 4 * (b * Real.sqrt R) ^ lam) ≤
      4 / 3 * (2 * (1 + N / 4) + K) * R ^ (-(lam / 4)) := by
  have hR0 : 0 < R := by linarith
  have hbl : 0 < b ^ lam := Real.rpow_pos_of_pos hb _
  set u := R ^ (lam / 4) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hR0 _
  have hu1 : 1 ≤ u := Real.one_le_rpow hR (by positivity)
  have e1 : (b * R ^ ((1 : ℝ) / 4)) ^ lam = b ^ lam * u := by
    rw [Real.mul_rpow hb.le (Real.rpow_nonneg hR0.le _), ← Real.rpow_mul hR0.le, hu]
    congr 2
    ring
  have e2 : (b * Real.sqrt R) ^ lam = b ^ lam * (u * u) := by
    rw [Real.mul_rpow hb.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hR0.le, hu,
      ← Real.rpow_add hR0]
    congr 2
    ring
  have e3 : (2 * b) ^ lam ≤ 2 * b ^ lam := by
    rw [Real.mul_rpow (by norm_num) hb.le]
    refine mul_le_mul_of_nonneg_right ?_ hbl.le
    calc (2 : ℝ) ^ lam ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hl1
      _ = 2 := Real.rpow_one 2
  have e4 : R ^ (-(lam / 4)) = u⁻¹ := Real.rpow_neg hR0.le _
  rw [e1, e2, e4, div_le_iff₀ (by positivity)]
  have h1 : 4 / 3 * (2 * (1 + N / 4) + K) * u⁻¹ * (3 / 4 * (b ^ lam * (u * u))) =
      (2 * (1 + N / 4) + K) * (b ^ lam * u) := by
    field_simp
  rw [h1]
  have h2 : (2 * b) ^ lam * (1 + N / 4) ≤ 2 * b ^ lam * (1 + N / 4) :=
    mul_le_mul_of_nonneg_right e3 (by positivity)
  have h3 : 2 * b ^ lam * (1 + N / 4) * 1 ≤ 2 * b ^ lam * (1 + N / 4) * u :=
    mul_le_mul_of_nonneg_left hu1 (by positivity)
  nlinarith

theorem sum_ρL {w : Word} {l r : List ℝ} (h : w.hasWeights l r) : ∑ i, w.ρL i = l.sum := by
  have h1 : ∑ i : Fin w.left.length, (w.left.get i).2 = (w.left.map Prod.snd).sum := by
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_get (by simp) fun n h1 h2 => by simp
  change ∑ i : Fin w.left.length, (w.left.get i).2 = l.sum
  rw [h1, h.1]

/-! ### The theorem -/

/-- **`width106`.** Apart from an event of polynomially small probability, a stage of infinite life
has a time at which its two gaps are comparable and their sum lies between the two radii. -/
theorem width106 (k : ℝ) (hk : ordinary k) (l r : List ℝ) :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧ Errors106 k l r ε C c := by
  by_cases hlr : -2 < l.sum ∧ -2 < r.sum
  swap
  · exact ⟨1, 1, 1, one_pos, one_pos, one_pos, fun w hw => absurd (totals_gt hk hw) hlr⟩
  obtain ⟨hls, hrs⟩ := hlr
  set μ := min (2 + l.sum) (2 + r.sum) with hμ
  have hμ0 : 0 < μ := lt_min (by linarith) (by linarith)
  have hμl : μ ≤ 2 + l.sum := min_le_left _ _
  have hμr : μ ≤ 2 + r.sum := min_le_right _ _
  set lam := min (1 / 2) (μ / 4) with hlam
  have hl : 0 < lam := lt_min (by norm_num) (by linarith)
  have hl1 : lam ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hlμ : lam ≤ μ / 4 := min_le_right _ _
  set C0 := 2 * lam + 4 + k + r.sum + l.sum with hC0
  have hk0 : 0 < k := hk.1
  have hC0p : 0 < C0 := by linarith
  set K := C0 / (2 * lam) with hK
  have hKp : 0 < K := by positivity
  have hKl : 2 * K * lam = C0 := by
    rw [hK]
    field_simp
  set m := μ / 2 with hm
  have hmp : 0 < m := by positivity
  set ε := m / (m + C0) with hε
  have hεp : 0 < ε := by positivity
  have hεm : C0 * ε ≤ m * (1 - ε) := by
    refine le_of_eq ?_
    rw [hε]
    field_simp
    ring
  set N := (r.map abs).sum + (l.map abs).sum with hN
  have habs : ∀ s : List ℝ, 0 ≤ (s.map abs).sum := fun s => List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg y
  have hN0 : 0 ≤ N := add_nonneg (habs r) (habs l)
  set A := 4 / 3 * (2 * (1 + N / 4) + K) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨ε, A + 16 ^ (lam / 4), lam / 4, hεp, by positivity, by positivity, ?_⟩
  intro w hw b R hrad
  obtain ⟨hwl, hrd, -, -⟩ := hw
  obtain ⟨hb, hmarks, hR2⟩ := hrad
  have hR0 : 0 < R := by linarith
  have hRc : 0 < R ^ (-(lam / 4)) := Real.rpow_pos_of_pos hR0 _
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hPm, hE⟩, -⟩, -, hmap⟩ := isStageLaw_stageLaw hk0 hrd.1
  haveI := hPm
  have hprob : IsProbabilityMeasure (stageLaw k w) := by
    rw [← hmap]
    exact (Measure.isProbabilityMeasure_map_iff (μ := e.law) hXm.aemeasurable).2 inferInstance
  rcases le_or_gt R 16 with hR16 | hR16
  · refine measureReal_le_one.trans ?_
    have h1 : (16 : ℝ) ^ (-(lam / 4)) ≤ R ^ (-(lam / 4)) :=
      Real.rpow_le_rpow_of_nonpos hR0 hR16 (by linarith)
    have h2 : (16 : ℝ) ^ (lam / 4) * 16 ^ (-(lam / 4)) = 1 := by
      rw [Real.rpow_neg (by norm_num), mul_inv_cancel₀ (by positivity)]
    have h3 : (16 : ℝ) ^ (lam / 4) * 16 ^ (-(lam / 4)) ≤ 16 ^ (lam / 4) * R ^ (-(lam / 4)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 0 ≤ A * R ^ (-(lam / 4)) := by positivity
    rw [add_mul]
    linarith
  set g0 := b * R ^ ((1 : ℝ) / 4) with hg0
  set g1 := b * Real.sqrt R with hg1
  have hg0b : 2 * b < g0 := by
    rw [hg0, mul_comm 2 b]
    exact mul_lt_mul_of_pos_left (two_lt_rpow hR16) hb
  have hg01 : g0 < g1 := by
    rw [hg0, hg1, Real.sqrt_eq_rpow]
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)) hb
  -- the evolution of the run, with outer marks
  set S := runProc k w X B with hS
  have hE2 : Evo S e.law F := hE
  have hmem : ∀ x ∈ w.marks, -b ≤ x ∧ x ≤ b := fun x hx => abs_le.1 (hmarks x hx)
  obtain ⟨Ω', mΩ', P', F', φ, nL', nR', S', j, i, hpad, hj, hi, hxj, hxi⟩ :=
    pad_both hE2 hrd.1 hk0 hb (fun j => (hmem _ (Or.inr (Or.inl ⟨j, rfl⟩))).1)
      (fun i => (hmem _ (Or.inr (Or.inr ⟨i, rfl⟩))).2)
  haveI := hpad.prob
  have hsL : ∑ j, S'.ρL j = l.sum := hpad.sumL.trans (sum_ρL hwl)
  have hsR : ∑ i, S'.ρR i = r.sum := hpad.sumR.trans (sum_ρR hwl)
  have haL : ∑ j, |S'.ρL j| = (l.map abs).sum := hpad.absL.trans (sum_abs_ρL hwl)
  have haR : ∑ i, |S'.ρR i| = (r.map abs).sum := hpad.absR.trans (sum_abs_ρR hwl)
  have hq' : S'.q = k := hpad.q
  have hbound := exit_bound (S := S') (ε := ε) (m := m) (K := K) (lam := lam) (N := N) hpad.evo
    hpad.ord (hpad.threshold hrd.2) (by rw [hq']; exact hk0) hj hi hb hxj hxi hl hl1 hεp hg0b hg01
    hKp.le (by rw [hKl, hq', hsL, hsR]) hmp.le (by rw [hsL]; linarith) (by rw [hsR]; linarith)
    (by rw [hKl]; exact hεm) (by rw [haL, haR])
  have hratio : ((2 * b) ^ lam * (1 + N / 4) + K * g0 ^ lam) / (3 / 4 * g1 ^ lam) ≤
      A * R ^ (-(lam / 4)) := ratio_le hb (by linarith) hl hl1 hN0
  -- the event in the law of the stage
  set T : Set Stage := {a | a ∈ Gen ∧ a.life = ⊤ ∧ ¬ goodHit b g0 g1 ε a < a.life} with hT
  have hTm : MeasurableSet T := measurableSet_gen.inter
    ((PathMeasurable.measurable_life (measurableSet_singleton ⊤)).inter
      (measurableSet_lt measurable_goodHit PathMeasurable.measurable_life).compl)
  have hsub : stageLaw k w {a | a.life = ⊤ ∧ ¬ ∃ t, Hit106 a b R ε t} ≤ stageLaw k w T := by
    refine measure_mono_ae ?_
    filter_upwards [ae_fine hk hrd] with a ha h
    refine ⟨ha.gen, h.1, fun hlt => h.2 ?_⟩
    obtain ⟨-, hW, hW0⟩ := gen_facts ha.gen
    rw [goodHit_eq hW] at hlt
    obtain ⟨t, -, ht, -⟩ := firstHit_spec (continuous_margin hW) hlt
    obtain ⟨h1, h2, h3, h4⟩ := margin_nonneg.1 ht
    have hx : a.W t - a.imageOf .left (-b) t = gapL a.W b t := by
      rw [imageOf_left hW hW0 hb.le]
      unfold gapL gapR
      ring
    have hy : a.imageOf .right b t - a.W t = gapR a.W b t := by
      rw [imageOf_right hW hW0 hb.le]
      rfl
    have hG : 0 < gapSum a.W b t := by linarith
    refine ⟨t, by rw [h.1]; exact ENNReal.coe_lt_top, ?_⟩
    rw [hx, hy]
    refine ⟨h1, h2, ?_, ?_, h3, h4⟩
    · exact lt_of_lt_of_le (mul_pos hεp hG) h3
    · exact lt_of_lt_of_le (mul_pos hεp hG) h4
  have hTle : stageLaw k w T ≤ ENNReal.ofReal (A * R ^ (-(lam / 4))) := by
    rw [← hmap, Measure.map_apply hXm hTm]
    refine le_trans (measure_mono (t := {ω | S.ζ ω = ⊤ ∧
      ∀ t, margin b g0 g1 ε (fun s => S.W s ω) t < 0}) fun ω hω => ?_) ?_
    · obtain ⟨h1, h2, h3⟩ := hω
      obtain ⟨-, hW, -⟩ := gen_facts h1
      refine ⟨h2, fun t => ?_⟩
      by_contra h4
      refine h3 ?_
      rw [goodHit_eq hW, h2]
      exact (firstHit_le (not_lt.1 h4)).trans_lt ENNReal.coe_lt_top
    · refine (hpad.le _).trans (le_trans (measure_mono fun y hy => ?_)
        (hbound.trans (ENNReal.ofReal_le_ofReal hratio)))
      obtain ⟨h1, h2⟩ := hy
      have hWy : (fun s => S'.W s y) = fun s => S.W s (φ y) := funext fun s => hpad.W s y
      refine ⟨(hpad.ζ y).trans h1, fun t => ?_⟩
      rw [hWy]
      exact h2 t
  have hfin : (stageLaw k w).real {a | a.life = ⊤ ∧ ¬ ∃ t, Hit106 a b R ε t} ≤
      A * R ^ (-(lam / 4)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hsub.trans hTle)
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ hRc.le)
  have : (0 : ℝ) < 16 ^ (lam / 4) := by positivity
  linarith

end IGBlueprint.Lib.N10_6
