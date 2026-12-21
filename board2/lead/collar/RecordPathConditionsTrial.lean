import IGBlueprint.Lib.N4_1RecordForceGeometry
import InteractingSLE.Spec.Sec2.AddMarksPath

/-! The canonical original force reads preserve the closed bank
ordering and both sides of the stopping threshold. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
open InteractingSLE
namespace IGBlueprint.Lib.N4_1

variable {nL nR : ℕ} {q : ℝ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
  {w β : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
  {ζ : ℝ≥0∞} {T : ℝ≥0}

theorem record_path_conditions (hp : IsIntegratedSLEPath q xL xR ρL ρR w vL vR β ζ)
    (hW : Continuous w) (hLc : ∀ i, Continuous (vL i)) (hRc : ∀ j, Continuous (vR j))
    (hT : 0<T) (hTl : (T:ℝ≥0∞)≤ζ) {v : ℝ≥0 → ℝ}
    (hV : Continuous v) (he : EqOn v w (Icc 0 T)) :
    let L := fun t i => recordLeft (xL i) v t
    let R := fun t i => recordRight (xR i) v t
    (∀ t≤T, Antitone (L t) ∧ (∀ i, L t i≤v t) ∧
      (∀ j, v t≤R t j) ∧ Monotone (R t)) ∧
    (∀ t<T, ¬ForceWord.ThresholdCondition ρL ρR (v t) (L t) (R t)) ∧
    ((T:ℝ≥0∞)=ζ → ForceWord.ThresholdCondition ρL ρR (v T) (L T) (R T)) := by
  intro L R
  obtain ⟨hL,hR⟩ := stopped_force_read hp hW hLc hRc hT hTl hV he
  have hp' := hp.isSLEPathUpTo hTl
  have hle_of_prefix {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
      (h : ∀ t<T, f t≤g t) (t : ℝ≥0) (ht : t≤T) : f t≤g t := by
    have hcl : closure (Ico 0 T)⊆{t | f t≤g t} :=
      closure_minimal (fun t ht => h t ht.2) (isClosed_le hf hg)
    rw [closure_Ico hT.ne] at hcl
    exact hcl ⟨bot_le,ht⟩
  have hLe (t : ℝ≥0) (ht : t≤T) : L t=(fun i => vL i t) :=
    funext fun i => (hL i ⟨bot_le,ht⟩).symm
  have hRe (t : ℝ≥0) (ht : t≤T) : R t=(fun i => vR i t) :=
    funext fun i => (hR i ⟨bot_le,ht⟩).symm
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [hLe t ht,hRe t ht,he ⟨bot_le,ht⟩]
    refine ⟨fun i j hij => ?_,fun i => ?_,fun j => ?_,fun i j hij => ?_⟩
    · exact hle_of_prefix (hLc j) (hLc i) (fun s hs => hp'.antitone_vL (ENNReal.coe_lt_coe.2 hs) hij) t ht
    · exact hle_of_prefix (hLc i) hW (fun s hs => hp'.vL_le_w (ENNReal.coe_lt_coe.2 hs) i) t ht
    · exact hle_of_prefix hW (hRc j) (fun s hs => hp'.w_le_vR (ENNReal.coe_lt_coe.2 hs) j) t ht
    · exact hle_of_prefix (hRc i) (hRc j) (fun s hs => hp'.monotone_vR (ENNReal.coe_lt_coe.2 hs) hij) t ht
  · intro t ht
    rw [hLe t ht.le,hRe t ht.le,he ⟨bot_le,ht.le⟩]
    exact hp'.not_threshold (ENNReal.coe_lt_coe.2 ht)
  · intro ht
    rw [hLe T le_rfl,hRe T le_rfl,he ⟨bot_le,le_rfl⟩]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hterm⟩ := hp
    have hcont : Continuous (fun t => (w t,fun i => vL i t,fun j => vR j t)) :=
      hW.prodMk ((continuous_pi hLc).prodMk (continuous_pi hRc))
    exact hterm T hT ht _ _ _ (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.record_path_conditions
