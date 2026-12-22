import IGBlueprint.Lib.N35_3TurnWord
import IGBlueprint.Lib.N35_3InteriorGraph
import IGBlueprint.Lib.N35_3MenuHalf
import IGBlueprint.Lib.N35_3TurnMarks
import IGBlueprint.Lib.N35_3TurnKernel
/-!
# Node 35.3: the disk after a change of target
`disk_turn35`: the path to an interior point `u` of the word `w` is the image under the target
map of the path of the retargeted word to the point `backChart e u`.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

/-- The point of the new disk goes back to `u`. -/
theorem target_back {e : ℝ} (he : e ≠ 0) {u : ℂ} (hu : u ∈ H) :
    targetMap e (pt (backChart e u)) = pt u := by
  have hb := backChart_mem he hu
  have h1 : backChart e u ≠ -(e : ℂ) := fun h => add_ne (e := e) hb (by rw [h]; ring)
  change (if backChart e u = -(e : ℂ) then pole else pt (e*backChart e u/(e+backChart e u))) = _
  rw [ite_eq_right h1, ← outChart_eq (add_ne hb), out_back he hu]

/-- A disk version read on a turned coupling. -/
theorem version_turn35 {K C C' c κ : ℝ} (hK : 0 < K) {a a' : CircleWord} (ha : a.legal)
    {σ : a.Idx → a'.Idx}
    (hk : diskK K 0 C a =
      (diskK K 0 C' a').map fun x => (turnRadial a a' c σ x.1,rotField c κ x.2)) :
    ∀ᵐ x ∂diskK K 0 C' a', jointDisk K 0 ((C,a),rotField c κ x.2) = turnRadial a a' c σ x.1 := by
  have h1 := ((jointDisk_spec K hK).2 C a ha).2
  rw [hk] at h1
  exact ae_of_ae_map (((measurable_turnRadial a a' c σ).comp measurable_fst).prodMk
    ((measurable_rotField c κ).comp measurable_snd)).aemeasurable h1

/-- Almost every path of the kernel is continuous. -/
theorem ae_cont_diskK {K : ℝ} (hK : 0 < K) {a : CircleWord} (ha : a.legal) (C : ℝ) :
    ∀ᵐ x ∂diskK K 0 C a, x.1 ∈ RadTransfer.Cont := by
  filter_upwards [(N35_2.diskK_live_stops (b := 0) (C := C) hK ha).2.2.1] with x hx
  exact hx.1

/-- The interior target path seen after a change of the boundary target. -/
theorem disk_turn35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K) (e : ℝ) (he : e ≠ 0)
    (hb : boundaryGraph K w e) (u : ℂ) (hu : u ∈ H) (hi : interiorGraph K w u) :
    ∃ u' ∈ H, targetMap e (pt u') = pt u ∧ interiorGraph K (w.retarget K e) u' ∧
      ∀ᵐ h ∂w.field K, interiorTarget K w u h =
        (interiorTarget K (w.retarget K e) u' (targetField K e h)).map (targetMap e) := by
  have hK0 : 0 < K := by linarith
  have hb' := backChart_mem he hu
  have hw' := retarget_branching hK hw he
  have hi' := interiorGraph_of_branching hK hw' hb'
  refine ⟨backChart e u, hb', target_back he hu, hi', ?_⟩
  obtain ⟨σ, hs⟩ := marks_turn35 K w hw.1.1 e he u hu
  have ha := circular35 K w hK hw u hu
  have ha' := circular35 K _ hK hw' _ hb'
  have hk := kernel_turn35 hK0 ha.1 ha'.1 hs (mean_turn35 hK0 hw.1.1 he hu hs)
    (radial_turn35 hK0 ha'.1.1 hs)
  have h1 := version_turn35 hK0 ha.1 hk
  have h2 := ae_cont_diskK hK0 ha'.1 ((w.retarget K e).diskConstant K (backChart e u))
  have hp := poleField35 K w hK hw e he hb.1
  have hl := hi'.2.2.2.2.1
  have h3 := h1.and h2
  rw [← hl.2] at h3
  have h4 := (ae_of_ae_map hl.1 h3).and hi'.2.2.2.2.2
  rw [← hp.2] at h4
  filter_upwards [ae_of_ae_map hp.1 h4] with h ⟨⟨h5, h6⟩, h7, h8, h9⟩
  have h10 : radialTarget K w u h = turnRadial (w.circular K u)
      ((w.retarget K e).circular K (backChart e u)) (turnC u e) σ
        (radialTarget K (w.retarget K e) (backChart e u) (targetField K e h)) := by
    rw [← h5]
    unfold radialTarget
    rw [field_turn35 K he hu h]
  unfold interiorTarget
  rw [h10]
  exact path_turn35 he hu _ _ σ h6 h7 h8 h9

end IGBlueprint.Lib.N35_3
