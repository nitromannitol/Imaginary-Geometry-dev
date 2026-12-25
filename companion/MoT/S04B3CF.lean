import MoT.S04B3CE

/-!
# 4.B3c, part F: the reversal of a block, from the Poisson property of the marks

`block_reversal_of` takes from 4.B3b only that the marks of the gaps form a Poisson process with intensity `dv ⊗ n`, that `n` is invariant under
reversal of the marks, and that `n` is finite on the marks which exceed a positive level. `block_reversal_from` is 4.B3c with the conclusion of 4.B3b
(`MarksPoisson`) as hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.S04B3C

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **Reversal of a block**, from the Poisson property of the marks. -/
theorem block_reversal_of {a β : ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {B X : ℝ≥0 → Ω → ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}
    (hs : ∀ᵐ ω ∂P, InteractingSLE.Bessel.IsBesselPath a 0 (B · ω) (X · ω))
    (hℓ : IsLocalTime 𝓕 (fun ω => {t | X t ω = 0}) X β ℓ P) {n : Measure (C(ℝ≥0, ℝ) × ℝ≥0)} [SFinite n]
    (h : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path X ω))) (leb.prod n) P)
    (hn : ∀ ε : ℝ, 0 < ε → n {e | ∃ s, ε < e.1 s} < ⊤) (hr : n.map revMark = n) :
    (∀ u : ℝ≥0, ∀ᵐ ω ∂P, invL (path ℓ ω) u = invR (path ℓ ω) u ∧ X (invR (path ℓ ω) u) ω = 0) ∧
    ∀ u u' : ℝ≥0, u ≤ u' →
      IdentDistrib (fun ω => Sk04.blockRev (X · ω) (invR (path ℓ ω) u) (invR (path ℓ ω) u'))
        (fun ω => Sk04.block (X · ω) (invR (path ℓ ω) u) (invR (path ℓ ω) u')) P P := by
  have hg : ∀ᵐ ω ∂P, GoodPath (X · ω) (path ℓ ω) := by
    filter_upwards [hs, hℓ.clock, Pf.S02_B6b.ae_invR_zero hℓ] with ω h1 h2 h3
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h2, h3⟩
  have h1 : ∀ u : ℝ≥0, ∀ᵐ ω ∂P, invL (path ℓ ω) u = invR (path ℓ ω) u := fun u => by
    have hA : MeasurableSet (({u} : Set ℝ≥0) ×ˢ (univ : Set (C(ℝ≥0, ℝ) × ℝ≥0))) := (measurableSet_singleton u).prod MeasurableSet.univ
    have hl : leb {u} = 0 := by
      rw [leb, Measure.map_apply measurable_real_toNNReal (measurableSet_singleton u),
        Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton u))]
      refine measure_mono_null (t := {(u : ℝ)}) ?_ Real.volume_singleton
      rintro s ⟨h2, h3⟩
      rw [mem_singleton_iff, ← show s.toNNReal = u from h2, Real.coe_toNNReal s h3]
    have h0 : (leb.prod n) (({u} : Set ℝ≥0) ×ˢ univ) = 0 := by rw [Measure.prod_prod, hl, zero_mul]
    -- the expected number of marks with label `u` is zero
    have h4 : ∀ᵐ ω ∂P, markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path X ω)) (({u} : Set ℝ≥0) ×ˢ univ) = 0 := by
      have h5 := h.law _ hA (by rw [h0]; exact ENNReal.zero_ne_top)
      have h6 : ((poissonMeasure ((leb.prod n) (({u} : Set ℝ≥0) ×ˢ univ)).toNNReal).map fun k : ℕ => (k : ℝ≥0∞)) {0}ᶜ = 0 := by
        rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _).compl, h0, ENNReal.toNNReal_zero]
        have h7 : (fun k : ℕ => (k : ℝ≥0∞)) ⁻¹' {0}ᶜ = {0}ᶜ := by ext k; simp
        rw [h7]
        simp [poissonMeasure_singleton]
      rw [← h5.map_eq, Measure.map_apply_of_aemeasurable h5.aemeasurable (measurableSet_singleton _).compl] at h6
      exact h6
    filter_upwards [h4, hg] with ω h5 h6
    refine le_antisymm (Pf.S02_B6b.invL_le_invR h6.clock u) (not_lt.1 fun h7 => ?_)
    have h8 : Measure.dirac ((u : ℝ≥0), gapMark (path ℓ ω) (path X ω) u) (({u} : Set ℝ≥0) ×ˢ univ) ≤
        markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path X ω)) (({u} : Set ℝ≥0) ×ˢ univ) :=
      Measure.le_sum (fun v : gapLabels (path ℓ ω) => Measure.dirac ((v : ℝ≥0), gapMark (path ℓ ω) (path X ω) v)) ⟨u, h7⟩ _
    rw [h5, Measure.dirac_apply' _ hA, indicator_of_mem (mk_mem_prod (mem_singleton u) (mem_univ _))] at h8
    simp at h8
  refine ⟨fun u => ?_, fun u u' huu => ?_⟩
  · filter_upwards [h1 u, hg] with ω h2 h3
    exact ⟨h2, zero_invR h3.clock u⟩
  obtain ⟨h2, h3⟩ := identDistrib_refl h hn hr u u'
  have h4 : ∀ᵐ ω ∂P, invR (path ℓ ω) u ≤ invL (path ℓ ω) u' ∧ invL (path ℓ ω) u' = invR (path ℓ ω) u' := by
    filter_upwards [h1 u', hg] with ω h5 h6
    exact ⟨h5 ▸ (Pf.S02_B6b.strictMono_invR h6.clock).monotone huu, h5⟩
  refine (identDistrib_of_read h2 h3 ?_ ?_).symm
  · filter_upwards [hg, h4] with ω h5 h6
    exact (coords_block h5 h6.1 h6.2).trans (congrArg read (restrict_marks h5 u u').symm)
  · filter_upwards [hg, h4] with ω h5 h6
    refine (coords_blockRev h5 h6.1 h6.2).trans (congrArg read ?_)
    exact ((congrArg (Measure.map (refl u u')) (restrict_marks h5 u u')).trans (map_marks u u' _)).symm

/-- The conclusion of 4.B3b (`S04B3B.excursions`) for the parameters `γ, v, c`: in the Bessel clock the marks of the gaps form a Poisson process with
intensity `dv ⊗ C · excLaw γ v c`. -/
def MarksPoisson (γ v c : ℝ) : Prop :=
  AEMeasurable (fun q : TwoSided × ℝ => Sk04.excClock γ v fun x => q.2 + hat v c q.1 x) (twoSided.prod (maxInt v c)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 mΩ)
      (B X : ℝ≥0 → Ω → ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0), IsBrownianReal B P → IsIncrFilt 𝓕 B P → (∀ t, Measurable[𝓕 t] (X t)) →
      (∀ᵐ ω ∂P, InteractingSLE.Bessel.IsBesselPath (S04B1.coef γ v (-c)) 0 (B · ω) (X · ω)) →
      IsLocalTime 𝓕 (fun ω => {t | X t ω = 0}) X (2 * c / (γ * v)) ℓ P →
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path X ω)))
        (leb.prod (ENNReal.ofReal C • Sk04.excLaw γ v c)) P

/-- **4.B3c from 4.B3b**, used with `γ = v = 1`, `c = (1 - 2a)/4`. -/
theorem block_reversal_from (h3b : ∀ {γ v c : ℝ}, 0 < γ → 0 < v → 0 < c → 4 * c < γ * v → MarksPoisson γ v c)
    {a : ℝ} (ha : a ∈ Ioo 0 (1 / 2)) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {B X : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (h𝓕 : IsIncrFilt 𝓕 B P) (hX : ∀ t, Measurable[𝓕 t] (X t))
    (hs : ∀ᵐ ω ∂P, InteractingSLE.Bessel.IsBesselPath a 0 (B · ω) (X · ω)) {ℓ : ℝ≥0 → Ω → ℝ≥0}
    (hℓ : IsLocalTime 𝓕 (fun ω => {t | X t ω = 0}) X (1 / 2 - a) ℓ P) :
    (∀ u : ℝ≥0, ∀ᵐ ω ∂P, invL (path ℓ ω) u = invR (path ℓ ω) u ∧ X (invR (path ℓ ω) u) ω = 0) ∧
    ∀ u u' : ℝ≥0, u ≤ u' →
      IdentDistrib (fun ω => Sk04.blockRev (X · ω) (invR (path ℓ ω) u) (invR (path ℓ ω) u'))
        (fun ω => Sk04.block (X · ω) (invR (path ℓ ω) u) (invR (path ℓ ω) u')) P P := by
  -- `γ = v = 1`, `c = (1 - 2a)/4`
  have hc : 0 < (1 - 2 * a) / 4 := by linarith [ha.2]
  have hcoef : S04B1.coef 1 1 (-((1 - 2 * a) / 4)) = a := by unfold S04B1.coef S04B1.dim; ring
  have hβ : 2 * ((1 - 2 * a) / 4) / (1 * 1) = 1 / 2 - a := by ring
  obtain ⟨hm, C, -, hP⟩ := h3b (γ := 1) (v := 1) one_pos one_pos hc (by linarith [ha.1])
  have h := hP Ω mΩ P inferInstance 𝓕 B X ℓ hB h𝓕 hX (by rw [hcoef]; exact hs) (by rw [hβ]; exact hℓ)
  have : SFinite (Sk04.excLaw 1 1 ((1 - 2 * a) / 4)) := by unfold Sk04.excLaw; infer_instance
  refine block_reversal_of hs hℓ h (fun ε hε => ?_) ?_
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (excLaw_level one_pos one_pos hc hm hε)
  · rw [Measure.map_smul, map_revMark one_pos one_pos hm]
    exact measurable_revMark.aemeasurable

end MoT.S04B3C
