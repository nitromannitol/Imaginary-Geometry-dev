import IGBlueprint.Lib.N27_3FinSide

/-!
# `SideDoor` of node 79.1: one side of a proper curve, straightened at a real point

`flat_side`: at a real point `z₀` of a proper curve `γ`, different from its start, a plane homeomorphism `G` sends the side of `γ` on which there is no
point of the lower half-plane near `z₀` to the upper half-plane, and `γ` to the real line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N79_1FedSdr

open IGBlueprint.Lib.N27_3Fin
open InteractingSLE
open InteractingSLE.Supp9B

/-- `G` is near `z₀` a straightening of the curve with trace `R` and of its side `S`. -/
structure Flat (G : ℂ ≃ₜ ℂ) (R S : Set ℂ) (z₀ : ℂ) : Prop where
  zero : G z₀ = 0
  up : ∀ᶠ z in 𝓝 z₀, 0 < (G z).im → z ∈ S
  real : ∀ᶠ z in 𝓝 z₀, (G z).im = 0 → z ∈ R
  im : ∀ᶠ z in 𝓝 z₀, z ∈ S → 0 < z.im
  off : ∀ z ∈ S, z ∉ R
  back : ∀ᶠ z in 𝓝 z₀, z ∈ S ∨ z ∈ R → 0 ≤ (G z).im

/-- Two disjoint open sides, the second with the lower half-plane near `z₀`. -/
theorem flat_of {G : ℂ ≃ₜ ℂ} {R S T : Set ℂ} {z₀ : ℂ} (h0 : G z₀ = 0) (hST : Disjoint S T) (hS : Disjoint S R) (hR : Disjoint T R)
    (h1 : ∀ᶠ z in 𝓝 z₀, 0 < (G z).im → z ∈ S) (h2 : ∀ᶠ z in 𝓝 z₀, (G z).im < 0 → z ∈ T) (h3 : ∀ᶠ z in 𝓝 z₀, (G z).im = 0 → z ∈ R)
    (h4 : ∀ᶠ z in 𝓝 z₀, z.im < 0 → z ∈ T) (hSo : IsOpen S) : Flat G R S z₀ := by
  refine ⟨h0, h1, h3, ?_, fun z hz => Set.disjoint_left.1 hS hz, ?_⟩
  · filter_upwards [h4.eventually_nhds] with z hz hzS
    by_contra hc
    -- a point of `S` on or below the real line is a limit of points of `T`
    have h5 : z ∈ closure {w : ℂ | w.im < 0} := by
      rw [Complex.closure_setOfPred_im_lt]; exact not_lt.1 hc
    obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := mem_closure_iff_nhds.1 h5 _ (inter_mem hz (hSo.mem_nhds hzS))
    exact Set.disjoint_left.1 hST hw2 (hw1 hw3)
  · filter_upwards [h2] with z hz hzS
    by_contra hc
    have h5 := hz (not_le.1 hc)
    exact hzS.elim (fun h => Set.disjoint_left.1 hST h h5) (fun h => Set.disjoint_left.1 hR h5 h)

variable {γ : ℝ≥0 → ℂ}

/-- Near an inner point of the straightened arc the real points are on the curve. -/
theorem real_mem (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) {F : ℂ ≃ₜ ℂ} {u d : ℝ} (hu : 0 < u) (hF : Straight F (closedLine γ) u d) :
    ∀ᶠ z in 𝓝 (closedLine γ u), (F z).im = 0 → z ∈ range γ := by
  have hd := hF.pos
  set e := min d u with he
  have he0 : 0 < e := lt_min hd hu
  have hsub : Icc (u - e) (u + e) ⊆ Icc (u - d) (u + d) := Icc_subset_Icc (by linarith [min_le_left d u]) (by linarith [min_le_left d u])
  let f : ℝ → ℝ := fun v => (F (closedLine γ v)).re
  have hc : Continuous f := Complex.continuous_re.comp (F.continuous.comp (closedLine_embedding hγ h0).continuous)
  have m : ∀ v ∈ Icc (u - e) (u + e), v ∈ Icc (u - d) (u + d) := hsub
  have hf0 : f u = 0 := by show (F (closedLine γ u)).re = 0; rw [hF.zero]; rfl
  have h1 : f (u - e) < 0 := hf0 ▸ hF.mono (m _ ⟨le_rfl, by linarith⟩) (m _ ⟨by linarith, by linarith⟩) (by linarith)
  have h2 : 0 < f (u + e) := hf0 ▸ hF.mono (m _ ⟨by linarith, by linarith⟩) (m _ ⟨by linarith, le_rfl⟩) (by linarith)
  have h3 : ∀ᶠ z in 𝓝 (closedLine γ u), (F z).re ∈ Ioo (f (u - e)) (f (u + e)) := by
    refine (Complex.continuous_re.comp F.continuous).continuousAt.eventually (Ioo_mem_nhds ?_ ?_)
    · show _ < f u; rwa [hf0]
    · show f u < _; rwa [hf0]
  filter_upwards [h3] with z hz hz0
  obtain ⟨v, hv, hvz⟩ := intermediate_value_Icc (by linarith : u - e ≤ u + e) hc.continuousOn (Ioo_subset_Icc_self hz)
  have h4 : z = closedLine γ v := F.injective (Complex.ext hvz.symm (by rw [hz0, hF.real v (m v hv)]))
  have h5 : 0 ≤ v := by linarith [hv.1, min_le_right d u]
  exact ⟨v.toNNReal, by rw [h4, closedLine_pos h5]⟩

/-- **The side at a real point, straightened.** -/
theorem flat_side (hγ : IsProperCurve γ) {x z₀ : ℝ} (h0 : γ 0 = (x : ℂ)) {σ : ℝ≥0} (hσ : 0 < σ) (hz : γ σ = (z₀ : ℂ)) {S : Set ℂ}
    (hS : (z₀ < x ∧ S = rightSide γ) ∨ (x < z₀ ∧ S = leftSide γ)) : ∃ G : ℂ ≃ₜ ℂ, Flat G (range γ) S (z₀ : ℂ) := by
  have hi : (γ 0).im = 0 := by rw [h0]; rfl
  have hr : (γ 0).re = x := by rw [h0]; rfl
  have hσ' : (0 : ℝ) < σ := hσ
  obtain ⟨F, L, d, -, hF, hs⟩ := local_sides hγ hi hσ'
  have hreal := real_mem hγ hi hσ' hF
  have hF0 := hF.zero
  have e : closedLine γ (σ : ℝ) = (z₀ : ℂ) := by rw [closedLine_pos hσ'.le, Real.toNNReal_coe, hz]
  rw [e] at hs hreal hF0
  have dl : Disjoint (leftSide γ) (range γ) := Set.disjoint_left.2 fun z h1 h2 => leftSide_subset_compl γ h1 (Or.inl h2)
  have dr : Disjoint (rightSide γ) (range γ) := Set.disjoint_left.2 fun z h1 h2 => rightSide_subset_compl γ h1 (Or.inl h2)
  have dd := disjoint_leftSide_rightSide hγ hi
  rcases hS with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
  · refine ⟨F.trans (Homeomorph.neg ℂ), flat_of (T := leftSide γ) ?_ dd.symm dr dl ?_ ?_ ?_ ?_ (isOpen_rightSide hγ)⟩
    · show -(F z₀) = 0; rw [hF0, neg_zero]
    · filter_upwards [hs] with z h1 h2
      exact h1.2 (by have : 0 < (-(F z)).im := h2
                     rw [Complex.neg_im] at this; linarith)
    · filter_upwards [hs] with z h1 h2
      exact h1.1 (by have : (-(F z)).im < 0 := h2
                     rw [Complex.neg_im] at this; linarith)
    · filter_upwards [hreal] with z h1 h2
      exact h1 (by have : (-(F z)).im = 0 := h2
                   rw [Complex.neg_im] at this; linarith)
    · filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (show (z₀ : ℂ).re < x from hlt))] with z h1 h2
      exact lowerLeft_subset_leftSide hγ.2.2.1 hi ⟨by rw [hr]; exact h1, h2⟩
  · refine ⟨F, flat_of (T := rightSide γ) hF0 dd dl dr ?_ ?_ hreal ?_ (isOpen_leftSide hγ)⟩
    · filter_upwards [hs] with z h1 using h1.1
    · filter_upwards [hs] with z h1 using h1.2
    · filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (show x < (z₀ : ℂ).re from hlt))] with z h1 h2
      exact lowerRight_subset_rightSide hγ.2.2.1 hi ⟨by rw [hr]; exact h1, h2⟩

end IGBlueprint.Lib.N79_1FedSdr
