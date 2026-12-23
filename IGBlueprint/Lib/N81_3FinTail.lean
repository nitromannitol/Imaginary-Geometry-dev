import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N81_3FinFrame

/-! # Node 81.3: tails and the recent circle through the independent pieces

`tails_pr`: the tail at level `n` is a function `glue` of the outer paths, the phase at `-n` and the displacement. `recent_pr`: the recent circle is a function
`rc` of its first phase and the inner paths. `disp_pr`: the displacement is the sum of the inner displacement and the two increments between. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 QuantumZipper.RS RadTransfer

variable {v m₀ m₁ : ℝ}

theorem cis_neg (a : ℝ) : cis (-a) = star (cis a) := by
  unfold cis
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem star_mul_cis (a : ℝ) : star (cis a) * cis a = 1 := by rw [← cis_neg, ← cis_add, neg_add_cancel, cis_zero]

/-- An outer path with drift. -/
def exc (v m : ℝ) (n : ℕ) (g : Path) (t : ℝ) : ℝ := Real.sqrt v * g (-(n : ℝ) - min t (-(n : ℝ))).toNNReal + m * (min t (-(n : ℝ)) + n)

/-- The space of tails. -/
abbrev Tl := (ℝ → ℂ) × (ℝ → ℂ) × ℝ

/-- A tail from the outer paths, the first phase and the displacement. -/
def glue (v m₀ m₁ : ℝ) (n : ℕ) (y : (Path × Path) × (ℂ × ℝ)) : Tl :=
  (fun t => y.2.1 * cis (exc v m₀ n y.1.1 t), fun t => star (y.2.1 * cis y.2.2) * cis (exc v m₁ n y.1.2 t), y.2.2)

/-- Turn the second outer path. -/
def neg2 (o : Path × Path) : Path × Path := (o.1, fun t => -(o.2 t))

theorem neg2_measurable : Measurable neg2 := measurable_fst.prodMk (Measurable.of_eval fun t => ((measurable_pi_apply t).comp measurable_snd).neg)

theorem exc_measurable (m : ℝ) (n : ℕ) (t : ℝ) : Measurable fun g => exc v m n g t := ((measurable_pi_apply _).const_mul _).add_const _

theorem glue_measurable (n : ℕ) : Measurable (glue v m₀ m₁ n) := by
  have hc := N73_1Fin.measurable_cis
  have hz : Measurable fun y : (Path × Path) × (ℂ × ℝ) => y.2.1 := measurable_fst.comp measurable_snd
  have hd : Measurable fun y : (Path × Path) × (ℂ × ℝ) => y.2.2 := measurable_snd.comp measurable_snd
  refine (Measurable.of_eval fun t => hz.mul (hc.comp ((exc_measurable m₀ n t).comp (measurable_fst.comp measurable_fst)))).prodMk
    ((Measurable.of_eval fun t => ?_).prodMk hd)
  exact (continuous_star.measurable.comp (hz.mul (hc.comp hd))).mul (hc.comp ((exc_measurable m₁ n t).comp (measurable_snd.comp measurable_fst)))

/-- The displacement over `[-S,S]`, from the inner paths. -/
def innerDisp (v m₀ m₁ : ℝ) (S : ℝ≥0) (I : Path × Path) : ℝ := Real.sqrt v * (I.2 S - I.1 S) + (m₀+m₁) * S
/-- The increment over `[-n,-S]`. -/
def lft (v m₀ : ℝ) (S : ℝ≥0) (n : ℕ) (y : ℝ) : ℝ := -(Real.sqrt v * y) + m₀ * (n - S)
/-- The increment over `[S,n]`. -/
def rgt (v m₁ : ℝ) (S : ℝ≥0) (n : ℕ) (y : ℝ) : ℝ := Real.sqrt v * y + m₁ * (n - S)

/-- The recent circle from its first phase and the inner paths. -/
def rc (v m₀ m₁ : ℝ) (S : ℝ≥0) (y : ℂ × (Path × Path)) : (ℝ → ℂ) × ℝ :=
  (fun t => let u := max (-(S : ℝ)) (min t S)
    y.1 * cis (Real.sqrt v * (y.2.1 (-u).toNNReal + y.2.2 u.toNNReal - y.2.1 S) + (m₀ * (min u 0 + S) + m₁ * max u 0)), innerDisp v m₀ m₁ S y.2)

theorem innerDisp_measurable (S : ℝ≥0) : Measurable (innerDisp v m₀ m₁ S) :=
  ((((measurable_pi_apply _).comp measurable_snd).sub ((measurable_pi_apply _).comp measurable_fst)).const_mul _).add_const _

theorem rc_measurable (S : ℝ≥0) : Measurable (rc v m₀ m₁ S) := by
  have hc := N73_1Fin.measurable_cis
  have p1 (r : ℝ≥0) : Measurable fun y : ℂ × (Path × Path) => y.2.1 r := (measurable_pi_apply r).comp (measurable_fst.comp measurable_snd)
  have p2 (r : ℝ≥0) : Measurable fun y : ℂ × (Path × Path) => y.2.2 r := (measurable_pi_apply r).comp (measurable_snd.comp measurable_snd)
  have h0 (t : ℝ) : Measurable fun y : ℂ × (Path × Path) => (rc v m₀ m₁ S y).1 t :=
    Measurable.mul (f := fun y : ℂ × (Path × Path) => y.1) measurable_fst (hc.comp (((((p1 _).add (p2 _)).sub (p1 _)).const_mul _).add_const _))
  have h1 : Measurable fun y : ℂ × (Path × Path) => (rc v m₀ m₁ S y).1 := measurable_pi_iff.2 h0
  exact h1.prodMk ((innerDisp_measurable S).comp measurable_snd)

theorem nz_neg (w : CPath × CPath) {s : ℝ} (hs : 0 ≤ s) : nz v m₀ m₁ w (-s) = Real.sqrt v * canonBM0 s.toNNReal w.1 - m₀ * s := by
  have h1 : (-s).toNNReal = 0 := Real.toNNReal_of_nonpos (by linarith)
  unfold nz bilateralNoise
  rw [neg_neg, h1, canonBM0_zero, min_eq_left (by linarith), max_eq_right (by linarith)]; ring

theorem nz_pos (w : CPath × CPath) {s : ℝ} (hs : 0 ≤ s) : nz v m₀ m₁ w s = Real.sqrt v * canonBM0 s.toNNReal w.2 + m₁ * s := by
  have h1 : (-s).toNNReal = 0 := Real.toNNReal_of_nonpos (by linarith)
  unfold nz bilateralNoise
  rw [h1, canonBM0_zero, min_eq_right hs, max_eq_left hs]; ring

theorem exc_left (w : CPath × CPath) (n : ℕ) (t : ℝ) :
    exc v m₀ n (fut n w.1) t = nz v m₀ m₁ w (min t (-(n : ℝ))) - nz v m₀ m₁ w (-(n : ℝ)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set s := min t (-(n : ℝ)) with hs
  have hs' : s ≤ -(n : ℝ) := min_le_right _ _
  have e : (n : ℝ≥0) + (-(n : ℝ) - s).toNNReal = (-s).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith), NNReal.coe_natCast]; ring
  have h1 := nz_neg (v := v) (m₀ := m₀) (m₁ := m₁) w (s := -s) (by linarith)
  rw [neg_neg] at h1
  rw [h1, nz_neg w hn, Real.toNNReal_natCast]
  unfold exc fut
  rw [← hs, e]; ring

theorem exc_right (w : CPath × CPath) (n : ℕ) (t : ℝ) :
    exc v m₁ n (fun r => -(fut n w.2 r)) t = nz v m₀ m₁ w n - nz v m₀ m₁ w (max (-t) n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : min t (-(n : ℝ)) = -(max (-t) n) := by rw [← min_neg_neg, neg_neg]
  set s := max (-t) (n : ℝ)
  have hs' : (n : ℝ) ≤ s := le_max_right _ _
  have e : (n : ℝ≥0) + (-(n : ℝ) - -s).toNNReal = s.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith), NNReal.coe_natCast]; ring
  rw [nz_pos w hn, nz_pos w (hn.trans hs'), Real.toNNReal_natCast]
  unfold exc fut
  rw [hs]
  show Real.sqrt v * -(canonBM0 (n + (-(n : ℝ) - -s).toNNReal) w.2 - canonBM0 n w.2) + _ = _
  rw [e]; ring

/-- **The tail of the process.** -/
theorem tails_pr (n : ℕ) (x : EntranceSample) : circleTails n (pr v m₀ m₁ x) =
    glue v m₀ m₁ n (neg2 (outer n x.1), (cis (pr v m₀ m₁ x (-(n : ℝ))), pr v m₀ m₁ x n - pr v m₀ m₁ x (-(n : ℝ)))) := by
  unfold circleTails glue neg2 outer
  refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) rfl)
  · show cis _ = cis _ * cis _
    rw [← cis_add, exc_left (m₁ := m₁)]
    congr 1
    unfold pr; ring
  · show cis _ = star (cis _ * cis _) * cis _
    rw [← cis_add, ← cis_neg, ← cis_add, exc_right (m₀ := m₀)]
    congr 1
    unfold pr; ring

theorem disp_pr {S : ℝ≥0} {n : ℕ} (x : EntranceSample) : pr v m₀ m₁ x n - pr v m₀ m₁ x (-(n : ℝ)) =
    lft v m₀ S n (gapInc S n x.1).1 + innerDisp v m₀ m₁ S (inner S x.1) + rgt v m₁ S n (gapInc S n x.1).2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [pr_sub, nz_pos _ hn, nz_neg _ hn, Real.toNNReal_natCast]
  unfold lft rgt innerDisp inner gapInc past
  simp only [min_self]
  ring

theorem phase_pr {S : ℝ≥0} {n : ℕ} (x : EntranceSample) : cis (pr v m₀ m₁ x (-(S : ℝ))) =
    cis (pr v m₀ m₁ x (-(n : ℝ))) * cis (lft v m₀ S n (gapInc S n x.1).1) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [← cis_add]
  congr 1
  unfold pr
  rw [nz_neg _ hn, nz_neg _ S.coe_nonneg, Real.toNNReal_natCast, Real.toNNReal_coe]
  unfold lft gapInc
  ring

/-- **The recent circle of the process.** -/
theorem recent_pr (S : ℝ≥0) (x : EntranceSample) : recentCircle S (pr v m₀ m₁ x) = rc v m₀ m₁ S (cis (pr v m₀ m₁ x (-(S : ℝ))), inner S x.1) := by
  have hS : (0 : ℝ) ≤ S := S.coe_nonneg
  unfold recentCircle midDisplacement rc
  refine Prod.ext (funext fun t => ?_) ?_
  · set u := max (-(S : ℝ)) (min t S) with hu
    show cis (pr v m₀ m₁ x u) = cis (pr v m₀ m₁ x (-(S : ℝ))) * cis (Real.sqrt v * ((inner S x.1).1 (-u).toNNReal + (inner S x.1).2 u.toNNReal -
      (inner S x.1).1 S) + (m₀ * (min u 0 + S) + m₁ * max u 0))
    rw [← cis_add]
    congr 1
    have hu1 : -(S : ℝ) ≤ u := le_max_left _ _
    have hu2 : u ≤ S := max_le (by linarith) (min_le_right _ _)
    have e1 : min (-u).toNNReal S = (-u).toNNReal := min_eq_left (Real.toNNReal_le_iff_le_coe.2 (by linarith))
    have e2 : min u.toNNReal S = u.toNNReal := min_eq_left (Real.toNNReal_le_iff_le_coe.2 hu2)
    unfold inner past pr
    simp only [e1, e2, min_self]
    rw [nz_neg _ hS, Real.toNNReal_coe]
    unfold nz bilateralNoise
    ring
  · show pr v m₀ m₁ x S - pr v m₀ m₁ x (-(S : ℝ)) = _
    rw [pr_sub, nz_pos _ hS, nz_neg _ hS, Real.toNNReal_coe]
    unfold innerDisp inner past
    simp only [min_self]
    ring

/-- The law of the inner displacement. -/
theorem innerDisp_law (hv : 0 < v) {S : ℝ≥0} (hS : 0 < S) :
    (inLaw S).map (innerDisp v m₀ m₁ S) = gaussianReal ((m₀+m₁)*S) (v*(2*S)).toNNReal := by
  have hS' : (0 : ℝ) < S := hS
  have h := nz_inc_law (v := v) (m₀ := m₀) (m₁ := m₁) hv (fun i => -(S : ℝ) + i * (2*S)) (fun i j hij => by
    have : (i : ℝ) < j := Nat.cast_lt.2 hij
    show -(S : ℝ) + i * (2*S) < -(S : ℝ) + j * (2*S)
    nlinarith) 0
  unfold inLaw
  rw [Measure.map_map (innerDisp_measurable S) (inner_measurable S)]
  have e1 : -(S : ℝ) + ((0 + 1 : ℕ) : ℝ) * (2*S) = S := by push_cast; ring
  have e2 : -(S : ℝ) + ((0 : ℕ) : ℝ) * (2*S) = -S := by push_cast; ring
  simp only [e1, e2] at h
  have e3 : driftAcross m₀ m₁ (-(S : ℝ)) S = (m₀+m₁)*S := by
    unfold driftAcross
    rw [min_eq_right hS'.le, min_eq_left (by linarith), max_eq_left hS'.le, max_eq_right (by linarith)]; ring
  rw [e3, show (S : ℝ) - -S = 2*S by ring] at h
  rw [← h]
  refine congrArg (fun F => (W0.prod W0).map F) (funext fun w => ?_)
  rw [nz_pos _ hS'.le, nz_neg _ hS'.le, Real.toNNReal_coe]
  simp only [Function.comp, innerDisp, inner, past, min_self]
  ring_nf

theorem lft_law (hv : 0 < v) {S : ℝ≥0} {n : ℕ} (h : (S : ℝ) ≤ n) :
    (gaussianReal 0 (n - S)).map (lft v m₀ S n) = gaussianReal (m₀*(n-S)) (v*(n-S)).toNNReal := by
  have e : lft v m₀ S n = (fun y => y + m₀*(n-S)) ∘ (fun y => (-Real.sqrt v) * y) := funext fun y => by simp [lft]
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_add_const, mul_zero, zero_add]
  congr 1
  have h1 := sqrt_sq_nn hv ((n : ℝ) - S) (by linarith)
  rw [← h1]
  congr 1
  apply NNReal.eq; show (-Real.sqrt v)^2 = Real.sqrt v ^2; ring

theorem rgt_law (hv : 0 < v) {S : ℝ≥0} {n : ℕ} (h : (S : ℝ) ≤ n) :
    (gaussianReal 0 (n - S)).map (rgt v m₁ S n) = gaussianReal (m₁*(n-S)) (v*(n-S)).toNNReal := by
  have e : rgt v m₁ S n = (fun y => y + m₁*(n-S)) ∘ (fun y => Real.sqrt v * y) := funext fun y => by simp [rgt]
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_add_const, mul_zero, zero_add]
  congr 1
  rw [← sqrt_sq_nn hv ((n : ℝ) - S) (by linarith)]
  congr 1

end IGBlueprint.Lib.N81_3Fin
