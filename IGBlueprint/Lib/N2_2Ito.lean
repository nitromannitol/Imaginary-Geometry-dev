import Mathlib.Probability.Martingale.Basic

/-!
# Node 2.2, item 3: elementary stochastic sums against a square integrable martingale

For a martingale `X` whose square has compensator `A` (that is, `X` and `X² - A` are martingales),
the increments over two intervals `(s, t]`, `(s', t']` with coefficients measurable at the left
ends pair to the compensator increment over the intersection (`integral_pair`). Summing gives the
isometry for elementary sums with possibly different grids (`integral_elem_mul_elem`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_2Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓗 : Filtration ℝ≥0 mΩ}

/-- A square integrable martingale `X` whose square has the compensator `A`. -/
structure IsSqMart (𝓗 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X A : ℝ≥0 → Ω → ℝ) : Prop where
  mart : Martingale X 𝓗 P
  sq : Martingale (fun t ω => X t ω ^ 2 - A t ω) 𝓗 P
  memLp : ∀ t, MemLp (X t) 2 P

variable {X A : ℝ≥0 → Ω → ℝ}

theorem IsSqMart.integrable_mul {Y : Ω → ℝ} (hY : MemLp Y 2 P) (hX : IsSqMart 𝓗 P X A)
    (s t : ℝ≥0) : Integrable (fun ω => Y ω * (X t ω - X s ω)) P :=
  hY.integrable_mul ((hX.memLp t).sub (hX.memLp s))

/-- Martingale increments are orthogonal to square integrable variables known at the left end. -/
theorem IsSqMart.integral_mul_incr [IsFiniteMeasure P] (hX : IsSqMart 𝓗 P X A) {s t : ℝ≥0}
    (hst : s ≤ t) {Y : Ω → ℝ} (hYm : StronglyMeasurable[𝓗 s] Y) (hY : MemLp Y 2 P) :
    ∫ ω, Y ω * (X t ω - X s ω) ∂P = 0 := by
  have hint := hX.integrable_mul hY s t
  have hinc : Integrable (fun ω => X t ω - X s ω) P :=
    ((hX.memLp t).sub (hX.memLp s)).integrable one_le_two
  have h1 : P[fun ω => Y ω * (X t ω - X s ω) | 𝓗 s] =ᵐ[P]
      fun ω => Y ω * (P[fun ω => X t ω - X s ω | 𝓗 s]) ω :=
    condExp_mul_of_stronglyMeasurable_left hYm hint hinc
  have h2 : P[fun ω => X t ω - X s ω | 𝓗 s] =ᵐ[P] 0 := by
    have ht : Integrable (X t) P := (hX.memLp t).integrable one_le_two
    have hs : Integrable (X s) P := (hX.memLp s).integrable one_le_two
    have e1 := condExp_sub ht hs (𝓗 s)
    have e2 := hX.mart.condExp_ae_eq hst
    have e3 : P[X s | 𝓗 s] = X s :=
      condExp_of_stronglyMeasurable (𝓗.le s) (hX.mart.1 s) hs
    filter_upwards [e1, e2] with ω h1 h2
    have : (P[fun ω => X t ω - X s ω | 𝓗 s]) ω = (P[X t - X s | 𝓗 s]) ω := rfl
    rw [this, h1, Pi.sub_apply, h2, e3]
    simp
  rw [← integral_condExp (𝓗.le s)]
  refine (integral_congr_ae (h1.trans ?_)).trans (integral_zero _ _)
  filter_upwards [h2] with ω hω
  simp [hω]

/-- The square of an increment minus the compensator increment is orthogonal to bounded variables
known at the left end. -/
theorem IsSqMart.integral_mul_sq_incr [IsFiniteMeasure P] (hX : IsSqMart 𝓗 P X A)
    (hA : ∀ t, Integrable (A t) P) {s t : ℝ≥0} (hst : s ≤ t) {Y : Ω → ℝ}
    (hYm : StronglyMeasurable[𝓗 s] Y) {C : ℝ} (hYC : ∀ ω, |Y ω| ≤ C) :
    ∫ ω, Y ω * ((X t ω - X s ω) ^ 2 - (A t ω - A s ω)) ∂P = 0 := by
  have hYL : MemLp Y 2 P := MemLp.of_bound (hYm.mono (𝓗.le s)).aestronglyMeasurable C
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hYC ω)
  have hYX : MemLp (fun ω => Y ω * X s ω) 2 P := by
    refine (hX.memLp s).of_le_mul (c := C) ((hYm.mono (𝓗.le s)).aestronglyMeasurable.mul
      (hX.memLp s).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hYC ω) (abs_nonneg _)
  have hYXm : StronglyMeasurable[𝓗 s] (fun ω => Y ω * X s ω) :=
    hYm.mul (hX.mart.1 s)
  have horth := hX.integral_mul_incr hst hYXm hYX
  -- the square martingale
  set Z : ℝ≥0 → Ω → ℝ := fun t ω => X t ω ^ 2 - A t ω
  have hZs : Integrable (Z s) P := hX.sq.integrable s
  have hZt : Integrable (Z t) P := hX.sq.integrable t
  have hZinc : Integrable (fun ω => Z t ω - Z s ω) P := hZt.sub hZs
  have hsq : ∫ ω, Y ω * (Z t ω - Z s ω) ∂P = 0 := by
    have h1 : P[fun ω => Y ω * (Z t ω - Z s ω) | 𝓗 s] =ᵐ[P]
        fun ω => Y ω * (P[fun ω => Z t ω - Z s ω | 𝓗 s]) ω :=
      condExp_stronglyMeasurable_mul_of_bound (𝓗.le s) hYm hZinc C
        (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hYC ω)
    have h2 : P[fun ω => Z t ω - Z s ω | 𝓗 s] =ᵐ[P] 0 := by
      have e1 := condExp_sub hZt hZs (𝓗 s)
      have e2 := hX.sq.condExp_ae_eq hst
      have e3 : P[Z s | 𝓗 s] = Z s :=
        condExp_of_stronglyMeasurable (𝓗.le s) (hX.sq.1 s) hZs
      filter_upwards [e1, e2] with ω h1 h2
      have : (P[fun ω => Z t ω - Z s ω | 𝓗 s]) ω = (P[Z t - Z s | 𝓗 s]) ω := rfl
      rw [this, h1, Pi.sub_apply, h2, e3]
      simp [Z]
    have hint : Integrable (fun ω => Y ω * (Z t ω - Z s ω)) P :=
      hZinc.bdd_mul (hYm.mono (𝓗.le s)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hYC ω)
    rw [← integral_condExp (𝓗.le s)]
    refine (integral_congr_ae (h1.trans ?_)).trans (integral_zero _ _)
    filter_upwards [h2] with ω hω
    simp [hω]
  have e : ∀ ω, Y ω * ((X t ω - X s ω) ^ 2 - (A t ω - A s ω)) =
      Y ω * (Z t ω - Z s ω) - 2 * (Y ω * X s ω * (X t ω - X s ω)) := by
    intro ω; simp only [Z]; ring
  simp_rw [e]
  have hint1 : Integrable (fun ω => Y ω * (Z t ω - Z s ω)) P :=
    hZinc.bdd_mul (hYm.mono (𝓗.le s)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hYC ω)
  have hint2 : Integrable (fun ω => Y ω * X s ω * (X t ω - X s ω)) P :=
    hX.integrable_mul hYX s t
  rw [integral_sub hint1 (hint2.const_mul 2), integral_const_mul, hsq, horth]
  simp

theorem memLp_bdd_mul {s : ℝ≥0} {c f : Ω → ℝ} (hc : StronglyMeasurable[𝓗 s] c) {C : ℝ}
    (hcC : ∀ ω, |c ω| ≤ C) (hf : MemLp f 2 P) : MemLp (fun ω => c ω * f ω) 2 P := by
  refine hf.of_le_mul (c := C) ((hc.mono (𝓗.le s)).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hcC ω) (abs_nonneg _)

/-- Two increments from a common left end `u`, the shorter one up to `a`. -/
theorem IsSqMart.integral_mul_incr_incr [IsFiniteMeasure P] (hX : IsSqMart 𝓗 P X A)
    (hA : ∀ t, Integrable (A t) P) {u a b : ℝ≥0} (hua : u ≤ a) (hab : a ≤ b) {Y : Ω → ℝ}
    (hYm : StronglyMeasurable[𝓗 u] Y) {C : ℝ} (hYC : ∀ ω, |Y ω| ≤ C) :
    ∫ ω, Y ω * (X a ω - X u ω) * (X b ω - X u ω) ∂P = ∫ ω, Y ω * (A a ω - A u ω) ∂P := by
  have hYa : StronglyMeasurable[𝓗 a] Y := hYm.mono (𝓗.mono hua)
  have hYL : MemLp (fun ω => Y ω * (X a ω - X u ω)) 2 P :=
    memLp_bdd_mul hYm hYC ((hX.memLp a).sub (hX.memLp u))
  have hm : StronglyMeasurable[𝓗 a] (fun ω => Y ω * (X a ω - X u ω)) :=
    hYa.mul ((hX.mart.1 a).sub ((hX.mart.1 u).mono (𝓗.mono hua)))
  have h0 := hX.integral_mul_incr hab hm hYL
  have h1 := hX.integral_mul_sq_incr hA hua hYm hYC
  have e : ∀ ω, Y ω * (X a ω - X u ω) * (X b ω - X u ω) =
      Y ω * ((X a ω - X u ω) ^ 2 - (A a ω - A u ω)) + Y ω * (A a ω - A u ω) +
        Y ω * (X a ω - X u ω) * (X b ω - X a ω) := by intro ω; ring
  simp_rw [e]
  have i1 : Integrable (fun ω => Y ω * ((X a ω - X u ω) ^ 2 - (A a ω - A u ω))) P := by
    refine Integrable.bdd_mul ?_ (hYm.mono (𝓗.le u)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hYC ω)
    exact (((hX.memLp a).sub (hX.memLp u)).integrable_sq).sub ((hA a).sub (hA u))
  have i2 : Integrable (fun ω => Y ω * (A a ω - A u ω)) P :=
    ((hA a).sub (hA u)).bdd_mul (hYm.mono (𝓗.le u)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hYC ω)
  have i3 : Integrable (fun ω => Y ω * (X a ω - X u ω) * (X b ω - X a ω)) P :=
    hX.integrable_mul hYL a b
  have i12 : Integrable (fun ω => Y ω * ((X a ω - X u ω) ^ 2 - (A a ω - A u ω)) +
      Y ω * (A a ω - A u ω)) P := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, h1, h0]
  simp

/-- **The pairing of two increments** with coefficients known at their left ends, the first
interval starting no later than the second. -/
theorem IsSqMart.integral_pair_of_le [IsFiniteMeasure P] (hX : IsSqMart 𝓗 P X A)
    (hA : ∀ t, Integrable (A t) P) {s t s' t' : ℝ≥0} (hst : s ≤ t) (hst' : s' ≤ t')
    (hss : s ≤ s') {c d : Ω → ℝ} (hc : StronglyMeasurable[𝓗 s] c)
    (hd : StronglyMeasurable[𝓗 s'] d) {C D : ℝ} (hcC : ∀ ω, |c ω| ≤ C) (hdD : ∀ ω, |d ω| ≤ D) :
    ∫ ω, c ω * d ω * (X t ω - X s ω) * (X t' ω - X s' ω) ∂P =
      ∫ ω, c ω * d ω * (A (max s' (min t t')) ω - A s' ω) ∂P := by
  have hc' : StronglyMeasurable[𝓗 s'] c := hc.mono (𝓗.mono hss)
  have hcd : StronglyMeasurable[𝓗 s'] (fun ω => c ω * d ω) := hc'.mul hd
  have hcdC : ∀ ω, |c ω * d ω| ≤ C * D := fun ω => by
    rw [abs_mul]
    exact mul_le_mul (hcC ω) (hdD ω) (abs_nonneg _) ((abs_nonneg _).trans (hcC ω))
  by_cases hts : t ≤ s'
  · have hR : max s' (min t t') = s' := max_eq_left ((min_le_left _ _).trans hts)
    rw [hR]
    simp only [sub_self, mul_zero, integral_zero]
    have hm : StronglyMeasurable[𝓗 s'] (fun ω => c ω * d ω * (X t ω - X s ω)) :=
      hcd.mul (((hX.mart.1 t).mono (𝓗.mono hts)).sub ((hX.mart.1 s).mono (𝓗.mono hss)))
    have hL : MemLp (fun ω => c ω * d ω * (X t ω - X s ω)) 2 P :=
      memLp_bdd_mul hcd hcdC ((hX.memLp t).sub (hX.memLp s))
    exact hX.integral_mul_incr hst' hm hL
  · push Not at hts
    have hR : max s' (min t t') = min t t' := max_eq_right (le_min hts.le hst')
    rw [hR]
    -- split off `(s, s']`
    have hm : StronglyMeasurable[𝓗 s'] (fun ω => c ω * d ω * (X s' ω - X s ω)) :=
      hcd.mul ((hX.mart.1 s').sub ((hX.mart.1 s).mono (𝓗.mono hss)))
    have hL : MemLp (fun ω => c ω * d ω * (X s' ω - X s ω)) 2 P :=
      memLp_bdd_mul hcd hcdC ((hX.memLp s').sub (hX.memLp s))
    have h0 := hX.integral_mul_incr hst' hm hL
    have e : ∀ ω, c ω * d ω * (X t ω - X s ω) * (X t' ω - X s' ω) =
        c ω * d ω * (X s' ω - X s ω) * (X t' ω - X s' ω) +
          c ω * d ω * (X t ω - X s' ω) * (X t' ω - X s' ω) := by intro ω; ring
    simp_rw [e]
    have i1 : Integrable (fun ω => c ω * d ω * (X s' ω - X s ω) * (X t' ω - X s' ω)) P :=
      hX.integrable_mul hL s' t'
    have hL2 : MemLp (fun ω => c ω * d ω * (X t ω - X s' ω)) 2 P :=
      memLp_bdd_mul hcd hcdC ((hX.memLp t).sub (hX.memLp s'))
    have i2 : Integrable (fun ω => c ω * d ω * (X t ω - X s' ω) * (X t' ω - X s' ω)) P :=
      hX.integrable_mul hL2 s' t'
    rw [integral_add i1 i2, h0, zero_add]
    rcases le_total t t' with htt | htt
    · rw [min_eq_left htt]
      exact hX.integral_mul_incr_incr hA hts.le htt hcd hcdC
    · rw [min_eq_right htt]
      have e2 : ∀ ω, c ω * d ω * (X t ω - X s' ω) * (X t' ω - X s' ω) =
          c ω * d ω * (X t' ω - X s' ω) * (X t ω - X s' ω) := by intro ω; ring
      simp_rw [e2]
      exact hX.integral_mul_incr_incr hA hst' htt hcd hcdC

/-- **The pairing of two increments** in general position. -/
theorem IsSqMart.integral_pair [IsFiniteMeasure P] (hX : IsSqMart 𝓗 P X A)
    (hA : ∀ t, Integrable (A t) P) {s t s' t' : ℝ≥0} (hst : s ≤ t) (hst' : s' ≤ t')
    {c d : Ω → ℝ} (hc : StronglyMeasurable[𝓗 s] c)
    (hd : StronglyMeasurable[𝓗 s'] d) {C D : ℝ} (hcC : ∀ ω, |c ω| ≤ C) (hdD : ∀ ω, |d ω| ≤ D) :
    ∫ ω, c ω * d ω * (X t ω - X s ω) * (X t' ω - X s' ω) ∂P =
      ∫ ω, c ω * d ω * (A (max (max s s') (min t t')) ω - A (max s s') ω) ∂P := by
  rcases le_total s s' with hss | hss
  · rw [max_eq_right hss]
    exact hX.integral_pair_of_le hA hst hst' hss hc hd hcC hdD
  · rw [max_eq_left hss]
    have e1 : ∀ ω, c ω * d ω * (X t ω - X s ω) * (X t' ω - X s' ω) =
        d ω * c ω * (X t' ω - X s' ω) * (X t ω - X s ω) := by intro ω; ring
    have e2 : ∀ ω, c ω * d ω * (A (max s (min t t')) ω - A s ω) =
        d ω * c ω * (A (max s (min t' t)) ω - A s ω) := by intro ω; rw [min_comm]; ring
    simp_rw [e1, e2]
    exact hX.integral_pair_of_le hA hst' hst hss hd hc hdD hcC


end IGBlueprint.Lib.N2_2Ito
