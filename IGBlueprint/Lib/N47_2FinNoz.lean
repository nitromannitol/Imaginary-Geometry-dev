import IGBlueprint.Lib.N47_2FinCore

/-!
# Node 47.2, no full fusion: the last gap does not vanish

`ae_no_zero`: the localized bounds of `event_le`, first for all localizations and then for smaller and smaller levels.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib.N35_2Fin InteractingSLE

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {ι : Type*} [Fintype ι] {ρ : ι → ℝ} {e ε : ℝ} {m i₀ : ι} {X : ι → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- **The last gap does not vanish** before it reaches the level `y₀`. -/
theorem ae_no_zero [IsProbabilityMeasure P] (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (hX : ∀ i t, Measurable[𝓕 t] (X i t)) (hXc : ∀ i ω, Continuous (X i · ω))
    (hS : ∀ᵐ ω ∂P, Sys ρ e ε m i₀ (fun i t => X i t ω) (B · ω)) (hε : 0 < ε) (he : 1 ≤ e ^ 2)
    (htot : e ^ 2 / 2 - 2 ≤ ∑ j, ρ j) {s : ℝ} (hs0 : 0 < s) (hs : ∀ᵐ ω ∂P, X m 0 ω = s) (hsy : s < y₀ ρ) :
    ∀ᵐ ω ∂P, ¬∃ t, X m t ω = 0 ∧ ∀ u ≤ t, X m u ω < y₀ ρ := by
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hS.and hs))
  set G := Nᶜ with hGdef
  have hG : MeasurableSet G := hN.compl
  have hGc : P Gᶜ = 0 := by rwa [hGdef, compl_compl]
  have hGp : ∀ ω ∈ G, Sys ρ e ε m i₀ (fun i t => X i t ω) (B · ω) ∧ X m 0 ω = s := fun ω hω => by
    by_contra hp; exact hω (hsub hp)
  set Z : ℕ → Set Ω := fun T => {ω | ω ∈ G ∧ ∃ t ≤ (T : ℝ≥0), X m t ω = 0 ∧ ∀ u ≤ t, X m u ω < y₀ ρ} with hZ
  have hZ0 : ∀ T, P (Z T) = 0 := by
    intro T
    set c : ℝ := -Real.log s + 4 * π / ((1 / e ^ 2) * min 1 ε) * s ^ (-(1 / e ^ 2)) + Cg ρ * ((T : ℝ≥0) : ℝ) with hc
    have hle : ∀ η, 0 < η → η ≤ s → η < 1 → P (Z T) ≤ ENNReal.ofReal (c / (-Real.log η)) := by
      intro η hη hηs hη1
      set E : ℕ → Set Ω := fun n => {ω | ω ∈ G ∧ ∃ t ≤ (T : ℝ≥0), X m t ω ≤ η ∧ ∀ u ≤ t, |B u ω| < n ∧ X m u ω < y₀ ρ ∧
        Gq (vG ρ m X G) (wG η m i₀ X G) u ω < n} with hE
      have hEb : ∀ n, P (E n) ≤ ENNReal.ofReal (c / (-Real.log η)) := fun n =>
        event_le hB hBc hB0 hX hXc hG hGc (fun ω hω => (hGp ω hω).1) hε he htot (fun ω hω => (hGp ω hω).2) hsy hη hηs hη1 n T
      have hEm : Monotone E := by
        intro n n' hnn ω hω
        obtain ⟨hg, t, ht, h0, hu⟩ := hω
        have h1 : (n : ℝ) ≤ n' := by exact_mod_cast hnn
        exact ⟨hg, t, ht, h0, fun u hut => ⟨(hu u hut).1.trans_le h1, (hu u hut).2.1, (hu u hut).2.2.trans_le h1⟩⟩
      have hU : P (⋃ n, E n) ≤ ENNReal.ofReal (c / (-Real.log η)) := by
        rw [hEm.measure_iUnion]; exact iSup_le hEb
      refine (measure_mono fun ω hω => ?_).trans hU
      obtain ⟨hg, t, ht, h0, hu⟩ := hω
      have hv := dens_v (P := P) hX hXc hG hGc fun ω hω => (hGp ω hω).1
      have hw := dens_w (P := P) hη hX hXc hG hGc fun ω hω => (hGp ω hω).1
      obtain ⟨u₁, -, hu₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : 0 ≤ t))
        ((hBc ω).abs.continuousOn (s := Icc 0 t))
      obtain ⟨u₂, -, hu₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : 0 ≤ t))
        (((hv.total hw).cont ω).continuousOn (s := Icc 0 t))
      obtain ⟨n1, h1⟩ := exists_nat_gt |B u₁ ω|
      obtain ⟨n2, h2⟩ := exists_nat_gt (Gq (vG ρ m X G) (wG η m i₀ X G) u₂ ω)
      refine mem_iUnion.2 ⟨max n1 n2, hg, t, ht, by rw [h0]; exact hη.le, fun u hut => ⟨?_, hu u hut, ?_⟩⟩
      · refine (hu₁ ⟨zero_le, hut⟩).trans_lt (h1.trans_le ?_)
        exact_mod_cast le_max_left _ _
      · refine lt_of_le_of_lt (hu₂ ⟨zero_le, hut⟩) (h2.trans_le ?_)
        exact_mod_cast le_max_right _ _
    have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal (c / (-Real.log η))) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun η : ℝ => c / (-Real.log η)) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_div_atTop c
      simpa using ENNReal.tendsto_ofReal h1
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    have h2 : Ioo (0 : ℝ) (min s 1) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hs0 one_pos)
    filter_upwards [h2] with η hη
    exact hle η hη.1 (hη.2.le.trans (min_le_left _ _)) (hη.2.trans_le (min_le_right _ _))
  have hG' : ∀ᵐ ω ∂P, ω ∈ G := by rw [ae_iff]; exact hGc
  have hall : ∀ᵐ ω ∂P, ∀ T, ω ∉ Z T := ae_all_iff.2 fun T => measure_eq_zero_iff_ae_notMem.1 (hZ0 T)
  filter_upwards [hG', hall] with ω hω h1
  rintro ⟨t, h0, hu⟩
  obtain ⟨T, hT⟩ := exists_nat_ge t
  exact h1 T ⟨hω, t, hT, h0, hu⟩

end IGBlueprint.Lib.N47_2Fin
