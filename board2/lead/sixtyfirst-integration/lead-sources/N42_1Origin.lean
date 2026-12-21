import IGBlueprint.Restart
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N2_3Stage
import InteractingSLE.Spec.Coupling.MartMeans2Lemma71

/-! Zero-time own stops retain the exact initial chart, force word and
field, also when an instruction is followed by another one. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1Origin

/-- The rewording at capacity zero preserves each original labelled mark. -/
theorem reword_zero {a : Stage} {w : Word} (ha : N2_3.Regular w a) : a.reword w 0 = w := by
  obtain ⟨-, -, hW, hL,hR⟩ := ha
  have hl : (a.reword w 0).left = w.left := by
    change List.ofFn (fun i => (a.toDrive.left w i 0-a.W 0,w.ρL i)) = w.left
    simp_rw [hW,hL,sub_zero]
    exact List.ofFn_get w.left
  have hr : (a.reword w 0).right = w.right := by
    change List.ofFn (fun i => (a.toDrive.right w i 0-a.W 0,w.ρR i)) = w.right
    simp_rw [hW,hR,sub_zero]
    exact List.ofFn_get w.right
  cases he : a.reword w 0 with
  | mk l r =>
    cases w with
    | mk wl wr =>
      simp only [he] at hl hr
      cases hl
      cases hr
      rfl

/-- The exact chosen closed chart at zero capacity is the identity. -/
theorem zipChart_zero {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0) :
    EqOn (a.zipChart 0) id (closure half) := by
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hzero : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using h0
  have hi : EqOn (a.unzip 0) id H := by
    intro z hz
    exact InteractingSLE.fwdMapInv_zero_time hc hzero hz
  have he : ∃ f : SphereMap, ContinuousOn f (closure half) ∧ ∀ z ∈ H, f (pt z) = pt (a.unzip 0 z) :=
    ⟨id,continuous_id.continuousOn,fun z hz => congrArg pt (hi hz).symm⟩
  have h := Classical.epsilon_spec he
  refine EqOn.of_subset_closure (s := half) ?_ h.1 continuous_id.continuousOn subset_closure le_rfl
  rintro _ ⟨z,hz,rfl⟩
  exact (h.2 z hz).trans (congrArg pt (hi hz))

/-- The active field at zero capacity is the unchanged original field. -/
theorem active_zero {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0) (k : ℝ) (T : HField) :
    a.active k T 0 = T := by
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hzero : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using h0
  unfold Stage.active
  have he : pullAdd hWin (a.unzip 0)
      (fun z => chi k * (QuantumZipper.logDerivFwd a.toDrive.realDriver 0 (a.unzip 0 z)).im) T =
      pullAdd hWin id (fun _ => 0) T := by
    apply N4_6FieldRead.pullAdd_congr_on
    · intro z hz
      exact InteractingSLE.fwdMapInv_zero_time hc hzero hz
    · intro z hz
      simp [InteractingSLE.Coupling.MartMeans2.logDerivFwd_zero]
  change pullAdd hWin (a.unzip 0) (fun z => chi k * (QuantumZipper.logDerivFwd a.toDrive.realDriver 0 (a.unzip 0 z)).im) T = T
  rw [he,N21_2.pullAdd_id_restrict le_rfl,N21_2.restrictField_self]

end IGBlueprint.Lib.N42_1Origin

#print axioms IGBlueprint.Lib.N42_1Origin.reword_zero
#print axioms IGBlueprint.Lib.N42_1Origin.zipChart_zero
#print axioms IGBlueprint.Lib.N42_1Origin.active_zero
