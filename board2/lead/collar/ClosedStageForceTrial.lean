import IGBlueprint.Lib.N4_1OriginalStageRecord
import IGBlueprint.Lib.N4_1RecordClosedForces
import IGBlueprint.Lib.N4_1ActiveStageMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE IGBlueprint
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N15_1M

/-- Force order persists at the closed terminal time, including a
simultaneous collision at the lifetime. -/
theorem terminal_force_order {q : ℝ} {w : Word} {a : Stage} {b : ℝ≥0 → ℝ}
    (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun i => a.toDrive.right w i) b a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life) :
    (a.reword w T).ordered ∧
      (∀ i, a.toDrive.left w i T≤a.W T) ∧
      (∀ i, a.W T≤a.toDrive.right w i T) := by
  haveI : NeBot (𝓝[<] T) := nhdsLT_neBot_of_exists_lt ⟨0,hT⟩
  have hW : Continuous a.W := hf.1
  have hL (i : Fin w.left.length) : Continuous (a.toDrive.left w i) := hf.2.1 _ _
  have hR (i : Fin w.right.length) : Continuous (a.toDrive.right w i) := hf.2.1 _ _
  have hlocal := hp.isSLEPathUpTo hTl
  have hlt : ∀ᶠ t : ℝ≥0 in 𝓝[<] T,(t:ℝ≥0∞)<(T:ℝ≥0∞) :=
    (show ∀ᶠ t in 𝓝[<] T,t∈Iio T from self_mem_nhdsWithin).mono fun t ht => ENNReal.coe_lt_coe.2 ht
  have hanti : Antitone (fun i => a.toDrive.left w i T) := fun i j hij =>
    le_of_tendsto_of_tendsto ((hL j).continuousWithinAt) ((hL i).continuousWithinAt)
      (hlt.mono fun _ ht => hlocal.antitone_vL ht hij)
  have hleft (i : Fin w.left.length) : a.toDrive.left w i T≤a.W T :=
    le_of_tendsto_of_tendsto ((hL i).continuousWithinAt) hW.continuousWithinAt
      (hlt.mono fun _ ht => hlocal.vL_le_w ht i)
  have hmono : Monotone (fun i => a.toDrive.right w i T) := fun i j hij =>
    le_of_tendsto_of_tendsto ((hR i).continuousWithinAt) ((hR j).continuousWithinAt)
      (hlt.mono fun _ ht => hlocal.monotone_vR ht hij)
  have hright (i : Fin w.right.length) : a.W T≤a.toDrive.right w i T :=
    le_of_tendsto_of_tendsto hW.continuousWithinAt ((hR i).continuousWithinAt)
      (hlt.mono fun _ ht => hlocal.w_le_vR ht i)
  refine ⟨⟨?_,?_,?_,?_⟩,hleft,hright⟩
  · intro i j hij
    simp_rw [xL_rw]
    exact sub_le_sub_right (hanti (show Fin.cast length_left_rw i≤Fin.cast length_left_rw j from hij)) _
  · intro i
    rw [xL_rw]
    exact sub_nonpos.2 (hleft _)
  · intro i j hij
    simp_rw [xR_rw]
    exact sub_le_sub_right (hmono (show Fin.cast length_right_rw i≤Fin.cast length_right_rw j from hij)) _
  · intro i
    rw [xR_rw]
    exact sub_nonneg.2 (hright _)

theorem actual_stopped_force_data {q : ℝ} {w : Word} {a : Stage} {β : ℝ≥0 → ℝ}
    (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun i => a.toDrive.right w i) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life) :
    let b := actualStoppedStage a T
    let W := fun r : ℝ => b.W r.toNNReal
    Continuous b.W ∧ b.W 0=0 ∧
    (∀ i, Continuous (b.toDrive.left w i)) ∧ (∀ i, Continuous (b.toDrive.right w i)) ∧
    (∀ i, ClosedForce W (fun r => b.toDrive.left w i r.toNNReal) T) ∧
    (∀ i, ClosedForce W (fun r => b.toDrive.right w i r.toNNReal) T) ∧
    (∀ i,b.toDrive.left w i 0=w.xL i) ∧ (∀ i,b.toDrive.right w i 0=w.xR i) ∧
    (b.reword w T).ordered := by
  intro b W
  have hW : Continuous a.W := hf.1
  have hL (i : Fin w.left.length) : Continuous (a.toDrive.left w i) := hf.2.1 _ _
  have hR (i : Fin w.right.length) : Continuous (a.toDrive.right w i) := hf.2.1 _ _
  have hmin : Continuous (fun r : ℝ≥0 => min T r) := continuous_const.min continuous_id
  have hWb : Continuous b.W := hW.comp hmin
  have hLb (i : Fin w.left.length) : Continuous (b.toDrive.left w i) := (hL i).comp hmin
  have hRb (i : Fin w.right.length) : Continuous (b.toDrive.right w i) := (hR i).comp hmin
  have hpref : EqOn (fun r : ℝ => a.W r.toNNReal) W (Icc 0 (T:ℝ)) := by
    intro r hr
    change a.W r.toNNReal=a.W (min T r.toNNReal)
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  obtain ⟨hLc,hRc⟩ := closed_forces_of_local_path hT (hp.isSLEPathUpTo hTl) hL hR
  have hLb' (i : Fin w.left.length) : ClosedForce W (fun r => b.toDrive.left w i r.toNNReal) T := by
    refine (hLc i).congr_prefix T.coe_nonneg hpref ?_
    intro r hr
    change a.toDrive.left w i r.toNNReal=a.toDrive.left w i (min T r.toNNReal)
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  have hRb' (i : Fin w.right.length) : ClosedForce W (fun r => b.toDrive.right w i r.toNNReal) T := by
    refine (hRc i).congr_prefix T.coe_nonneg hpref ?_
    intro r hr
    change a.toDrive.right w i r.toNNReal=a.toDrive.right w i (min T r.toNNReal)
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  have hrew : b.reword w T=a.reword w T := by
    unfold Stage.reword
    simp only [b,actualStoppedStage,Drive.left,Drive.right,min_self]
  refine ⟨hWb,?_,hLb,hRb,hLb',hRb',?_,?_,?_⟩
  · change a.W (min T 0)=0
    simpa using hp.1
  · intro i
    change a.toDrive.left w i (min T 0)=w.xL i
    simpa using hp.2.1 i
  · intro i
    change a.toDrive.right w i (min T 0)=w.xR i
    simpa using hp.2.2.1 i
  · rw [hrew]
    exact (terminal_force_order hf hp hT hTl).1

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.terminal_force_order
#print axioms IGBlueprint.Lib.N4_1.actual_stopped_force_data
