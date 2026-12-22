import IGBlueprint.Lib.ExtMillerWuWinD
import InteractingSLE.Spec.Dimension.FiniteGirsanov
import InteractingSLE.Spec.Sec2.RestartMarkov

/-!
# Miller–Wu, intersection dimension: the driver after a time as a Brownian motion

`loc_equiv` is `InteractingSLE.Dimension.exists_brownian_localization` with the equivalent measure and the
independence of the past kept.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open QuantumZipper QuantumZipper.RS InteractingSLE InteractingSLE.Girsanov InteractingSLE.Dimension
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

theorem loc_equiv {κ : ℝ} (hκ : 0 < κ) {nL nR : ℕ} {xL : Fin nL → ℝ}
    {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) (a T : ℝ≥0) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (Q : Measure Ω) (X : Ω → CPath), IsProbabilityMeasure Q ∧ P ≪ Q ∧ Q ≪ P ∧ Measurable X ∧
      IsBrownianReal canonBM (Q.map X) ∧ (∀ ω, (X ω).1 0 = 0) ∧
      (∀ E, MeasurableSet[𝓕 a] E → ∀ A : Set CPath, MeasurableSet A → Q (E ∩ X ⁻¹' A) = Q E * Q.map X A) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → ((a + t : ℝ≥0) : ℝ≥0∞) < ζ ω →
        (∀ s : ℝ≥0, a ≤ s → s ≤ a + t →
          GapsGE δ (W s ω) (fun i => VL i s ω) (fun i => VR i s ω)) →
        W (a + t) ω - W a ω = Real.sqrt κ * (X ω).1 t := by
  obtain ⟨hBF, hW, hVL, hVR, hpath⟩ := hE
  set U : Fin (nL + nR) → ℝ≥0 → Ω → ℝ := allMarks VL VR with hUdef
  set σ : Fin (nL + nR) → ℝ := Fin.addCases (motive := fun _ => ℝ) ρL ρR with hσ
  set F : ℝ → (Fin (nL + nR) → ℝ) → ℝ := fun w u => (Real.sqrt κ)⁻¹ * addedDriftCut σ δ w u
    with hFdef
  have hFc : Continuous fun p : ℝ × (Fin (nL + nR) → ℝ) => F p.1 p.2 :=
    continuous_const.mul (continuous_addedDriftCut σ hδ)
  have hFb : ∀ w u, |F w u| ≤ (Real.sqrt κ)⁻¹ * ((∑ j, |σ j|) * δ⁻¹) := fun w u => by
    rw [hFdef, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg κ))]
    exact mul_le_mul_of_nonneg_left (abs_addedDriftCut_le σ hδ w u)
      (inv_nonneg.2 (Real.sqrt_nonneg κ))
  set τ : Ω → ℝ≥0∞ := fun ω => min (ζ ω) ((a + T : ℝ≥0) : ℝ≥0∞) with hτdef
  have hτ : ∀ s : ℝ≥0, MeasurableSet[𝓕 s] {ω | τ ω ≤ s} := by
    intro s
    have h1 : MeasurableSet[𝓕 s] {ω | (s : ℝ≥0∞) < ζ ω ∧ W s ω ∈ (univ : Set ℝ)} :=
      hW s univ MeasurableSet.univ
    have h2 : {ω | τ ω ≤ s} = {ω | (s : ℝ≥0∞) < ζ ω ∧ W s ω ∈ (univ : Set ℝ)}ᶜ ∪
        {_ω : Ω | ((a + T : ℝ≥0) : ℝ≥0∞) ≤ s} := by
      ext ω
      simp [hτdef, min_le_iff, not_lt]
    rw [h2]
    exact h1.compl.union (MeasurableSet.const _)
  have hτζ : ∀ ω, τ ω ≤ ζ ω := fun ω => min_le_left _ _
  have hτT : ∀ ω, τ ω ≤ ((a + T : ℝ≥0) : ℝ≥0∞) := fun ω => min_le_right _ _
  have hU : ∀ k, AdaptedBefore 𝓕 ζ (U k) := fun k => by
    cases k using Fin.addCases with
    | left i => simpa [hUdef, allMarks] using hVL i
    | right i => simpa [hUdef, allMarks] using hVR i
  have hcont : ∀ᵐ ω ∂P, ContinuousOn (fun s => W s ω) {s | (s : ℝ≥0∞) < ζ ω} ∧
      ∀ k, ContinuousOn (fun s => U k s ω) {s | (s : ℝ≥0∞) < ζ ω} := by
    filter_upwards [hpath] with ω hp
    refine ⟨hp.2.2.2.1, fun k => ?_⟩
    cases k using Fin.addCases with
    | left i => simpa [hUdef, allMarks] using hp.2.2.2.2.1 i
    | right i => simpa [hUdef, allMarks] using hp.2.2.2.2.2.1 i
  obtain ⟨hequiv, hBM, hident⟩ := girsanov_cutDrift hBF hFc hFb hW hU hτ hτζ hτT hcont
  set θ := cutDrift τ ζ F W U with hθ
  set Q := girsanovMeasure P 𝓕 B θ (a + T + 1) with hQ
  set Bh := girsanovProcess B θ with hBh
  have : IsProbabilityMeasure Q := hequiv.isProb
  have hshift : IsBrownianReal (fun t ω => Bh (a + t) ω - Bh a ω) Q := hBM.1.shift a
  obtain ⟨G, hGm, hGc, hG0, hGbr, hGeq⟩ := exists_good_version0 hshift
  have hXm := measurable_toCPath hGm hGc
  refine ⟨Q, toCPath G hGc, inferInstance, hequiv.ac', hequiv.ac, hXm,
    isBrownianReal_canonBM hGbr.toIsPreBrownianReal hGm hGc, hG0, fun E hE A hA => ?_, ?_⟩
  · have hi := Sec2.Restart.indep_future hBM a
    obtain ⟨A', hA', rfl⟩ := hA
    have e : (toCPath G hGc ⁻¹' (Subtype.val ⁻¹' A') : Set Ω) =ᵐ[Q]
        StrongMarkov.smPath Bh (fun _ => a) ⁻¹' A' := by
      filter_upwards [hGeq] with ω h
      refine propext (iff_of_eq ?_)
      show ((fun t => G t ω) ∈ A') = ((fun t => Bh (a + t) ω - Bh a ω) ∈ A')
      rw [funext h]
    rw [Measure.map_apply hXm (measurable_subtype_coe hA'), measure_congr (Filter.EventuallyEqSet.inter (ae_eq_refl E) e), measure_congr e]
    exact (Indep_iff _ _ _).1 hi E _ hE ⟨A', hA', rfl⟩
  filter_upwards [hident, hpath, hequiv.ac'.ae_le hGeq, hcont] with ω hid hp hG hc t htT htζ hgap
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hgapL, hgapR, hweq, -⟩ := hp
  have hX : (toCPath G hGc ω).1 t = Bh (a + t) ω - Bh a ω := hG t
  rw [hX]
  have hale : a ≤ a + t := le_self_add
  have haζ : (a : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hale) htζ
  have ht' : ((a + t : ℝ≥0) : ℝ≥0∞) ≤ τ ω :=
    le_min htζ.le (ENNReal.coe_le_coe.2 (add_le_add_right htT a))
  have ha' : (a : ℝ≥0∞) ≤ τ ω :=
    le_min haζ.le (ENNReal.coe_le_coe.2 le_self_add)
  have hsplit : ∀ r : ℝ≥0, (∑ k, ∫ s in (0 : ℝ)..(r : ℝ), σ k / (W s.toNNReal ω - U k s.toNNReal ω))
      = (∑ i, ∫ s in (0 : ℝ)..(r : ℝ), ρL i / (W s.toNNReal ω - VL i s.toNNReal ω))
        + (∑ i, ∫ s in (0 : ℝ)..(r : ℝ), ρR i / (W s.toNNReal ω - VR i s.toNNReal ω)) := by
    intro r
    rw [Fin.sum_univ_add]
    simp only [hσ, hUdef, allMarks, Fin.addCases_left, Fin.addCases_right]
  have hint : ∀ k, IntervalIntegrable (fun s : ℝ => σ k / (W s.toNNReal ω - U k s.toNNReal ω))
      volume 0 ((a + t : ℝ≥0) : ℝ) := fun k => by
    cases k using Fin.addCases with
    | left i =>
      simp only [hσ, hUdef, allMarks, Fin.addCases_left, div_eq_mul_inv]
      exact (hgapL (a + t) htζ i).const_mul (ρL i)
    | right i =>
      simp only [hσ, hUdef, allMarks, Fin.addCases_right, div_eq_mul_inv]
      exact (hgapR (a + t) htζ i).const_mul (ρR i)
  have hfint := intervalIntegrable_comp_of_le hFc hFb hW hU hτ (hτζ ω) hc.1 hc.2 ht'
  refine sub_eq_sqrt_mul_sub_of_cut (u := fun k s => U k s ω) (w := fun s => W s ω)
    (b := fun s => B s ω) (bh := fun s => Bh s ω) hκ hδ σ hint hfint ?_ ?_ (hid _ ht') (hid _ ha') ?_
  · have h1 := hweq (a + t) htζ
    beta_reduce at h1
    rw [hsplit]; linarith
  · have h1 := hweq a haζ
    beta_reduce at h1
    rw [hsplit]; linarith
  · intro s h1 h2 k
    cases k using Fin.addCases with
    | left i =>
      simp only [hUdef, allMarks, Fin.addCases_left]
      exact (hgap s h1 h2).1 i
    | right i =>
      simp only [hUdef, allMarks, Fin.addCases_right]
      exact (hgap s h1 h2).2 i


end IGBlueprint.Lib.ExtMillerWu
