import IGBlueprint.Lib.N3_2ZhanProtectedRange

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2

/-- The genuinely protected driver parameter vectors on a positive
seed-gap band. A separate denominator margin makes the cross-ratio
continuous on the entire closed parameter set. -/
def rawBandGuard (δ M : ℝ) : Set (Fin 13→ℝ) :=
  closedBall 0 M∩{z|δ≤|z 10-z 7| ∧ δ≤|z 5-z 8|}

def primitiveBand (δ : ℝ) : Set (Fin 10→ℝ) :=
  {z| (∀ i : Fin 9,δ≤|z (Fin.castSucc i)|) ∧ z 5∈Icc δ (1-δ)}

def rawSafeBand (δ M : ℝ) : Set (Fin 13→ℝ) :=
  rawBandGuard δ M∩rawToPrimitive ⁻¹' primitiveBand δ

theorem rawBandGuard_isCompact (δ M : ℝ) : IsCompact (rawBandGuard δ M) := by
  exact (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const ((continuous_apply 10).sub (continuous_apply 7)).abs).inter
      (isClosed_le continuous_const ((continuous_apply 5).sub (continuous_apply 8)).abs))

theorem primitiveBand_isClosed (δ : ℝ) : IsClosed (primitiveBand δ) := by
  change IsClosed ((⋂ i : Fin 9,{z : Fin 10→ℝ|δ≤|z (Fin.castSucc i)|})∩
    (fun z=>z 5) ⁻¹' Icc δ (1-δ))
  exact (isClosed_iInter (fun i=>isClosed_le continuous_const (continuous_apply _).abs)).inter
    (isClosed_Icc.preimage (continuous_apply _))

theorem rawSafeBand_isCompact {δ M : ℝ} (hδ : 0<δ) : IsCompact (rawSafeBand δ M) := by
  have hG : rawBandGuard δ M⊆{z : Fin 13→ℝ|z 10≠z 7 ∧ z 5≠z 8} := by
    intro z hz
    exact ⟨sub_ne_zero.1 (abs_pos.1 (hδ.trans_le hz.2.1)),
      sub_ne_zero.1 (abs_pos.1 (hδ.trans_le hz.2.2))⟩
  have hc := rawToPrimitive_smooth.continuousOn.mono hG
  exact (rawBandGuard_isCompact δ M).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed (rawBandGuard_isCompact δ M).isClosed (primitiveBand_isClosed δ)) inter_subset_left

theorem rawSafeBand_subset {δ M : ℝ} (hδ : 0<δ) : rawSafeBand δ M⊆safeRawLog := by
  intro z hz
  refine ⟨sub_ne_zero.1 (abs_pos.1 (hδ.trans_le hz.1.2.1)),
    sub_ne_zero.1 (abs_pos.1 (hδ.trans_le hz.1.2.2)),?_⟩
  refine ⟨fun i=>abs_pos.1 (hδ.trans_le hz.2.1 i),?_⟩
  exact ⟨hδ.trans_le hz.2.2.1,hz.2.2.2.trans_lt (by linarith)⟩

/-- A numerical positive-band bound at the driver gives a common
strict neighborhood of analyticity. Free spatial perturbations in
this neighborhood have a uniform positive raw-domain clearance. -/
theorem rawSafeBand_uniform_neighborhood {δ M : ℝ} (hδ : 0<δ) :
    ∃ η>0,∃ D>0,∀ z∈rawSafeBand δ M,∀ v : Fin 13→ℝ,‖v-z‖≤η→
      v∈protectedRawRange D (M+η) := by
  have hK := rawSafeBand_isCompact (M:=M) hδ
  have hsub := rawSafeBand_subset (M:=M) hδ
  by_cases hne : (rawSafeBand δ M).Nonempty
  · obtain ⟨d,hd,hdb⟩ := hK.exists_forall_le' continuous_infDist_pt.continuousOn
      (fun z hz=>safeRawLog_distance_pos (hsub hz))
    let η := d/2
    have hη : 0<η := half_pos hd
    refine ⟨η,hη,η,hη,?_⟩
    intro z hz v hv
    refine ⟨?_,?_⟩
    · rw [mem_closedBall_zero_iff]
      have hzb := mem_closedBall_zero_iff.1 hz.1.1
      calc ‖v‖=‖(v-z)+z‖ := by rw [sub_add_cancel]
        _≤‖v-z‖+‖z‖ := norm_add_le _ _
        _≤M+η := by linarith
    · have hLip := lipschitz_infDist_pt safeRawLogᶜ
      have h := hLip.dist_le_mul v z
      simp only [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm] at h
      have hdist := (abs_le.1 h).1
      dsimp [η] at hv ⊢
      linarith [hdb z hz]
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨1,one_pos,1,one_pos,fun z hz=>False.elim (by rw [hne] at hz;exact hz)⟩

end IGBlueprint.Lib.N3_2
