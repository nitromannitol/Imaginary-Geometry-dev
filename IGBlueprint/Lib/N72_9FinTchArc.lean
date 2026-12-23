import IGBlueprint.Lib.N72_9FinTchFre
import IGBlueprint.Lib.N72_2FinSpa

/-!
# Node 72.9, `TouchStep`: the free points of the circle, almost surely

`arc_marked`: almost surely, at every time the free points of the circle are images of points of the arc `spanAt` of the marked word.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_9FinTch
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Free)
open IGBlueprint.Lib.N35_2Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N72_2Fin

/-- Every angle in one turn from `w`. -/
theorem turn_from (w : ℝ) {y : ℝ} (hne : cis y ≠ cis w) : ∃ a ∈ Ioo w (w + 2 * π), cis a = cis y := by
  have h0 := toIcoMod_mem_Ico Real.two_pi_pos w y
  have h1 : cis (toIcoMod Real.two_pi_pos w y) = cis y := by
    unfold cis
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-toIcoDiv Real.two_pi_pos w y, ?_⟩
    rw [toIcoMod]; push_cast; rw [zsmul_eq_mul]; ring
  exact ⟨_, ⟨lt_of_le_of_ne h0.1 fun h => hne (by rw [← h1, ← h]), h0.2⟩, h1⟩

/-- **The free points come from the arc of the marked word**, and the driver starts at the opening. -/
theorem arc_marked {p : ConeProfile} (hp : p.good) (hc : -2 < p.c) : ∀ᵐ x ∂p.markedLaw, N23_1Fin.AllGen x.1.W ∧ x.1.W 0 = 0 ∧
    ∀ (t : ℝ≥0) (y : ℝ), Free x.1.W t y → cis y ∈ (x.1.inv t ∘ cis) '' x.1.spanAt p.markedWord t := by
  have hK0 : 0 < p.K := by linarith [hp.1]
  have hleg := marked_legal hp hc
  obtain ⟨ε, hε, hcl⟩ := exists_cls hleg
  refine ae_of_radial (Q := fun r => N23_1Fin.AllGen r.W ∧ r.W 0 = 0 ∧ ∀ (t : ℝ≥0) (y : ℝ), Free r.W t y → cis y ∈ (r.inv t ∘ cis) '' r.spanAt (markedWord p) t) hp ?_
  filter_upwards [ae_good (μ := drift p) hK0 hε hcl, N21_1Pair.ae_radialValidityEvent (μ := drift p) hK0 hleg.1] with r hr hv
  have hA : N23_1Fin.AllGen r.W := N40_2Cor.allGen_of_event hr.1.life ⟨hr.1.contW, hr.1.contV⟩ hv
  obtain ⟨B, hB0, hBc, hrun, hWB⟩ := hr.1.run
  have hF := run_force hrun hWB
  have hP0 : r.gap (markedWord p) (first p) 0 = 0 := (gap_start hr.2 hcl.sib _).trans gap_first
  have hQ0 : r.gap (markedWord p) (last p) 0 = 2 * π := (gap_start hr.2 hcl.sib _).trans gap_last
  have hV0 : ∀ t, r.V 0 t = r.W t + r.gap (markedWord p) (first p) t := fun t => by
    show _ = r.W t + (r.V 0 t + (markedWord p).offset (first p) - r.W t)
    rw [offset_first]; ring
  have hVm : ∀ t, r.V ((markedWord p).data.length - 1) t = r.W t + r.gap (markedWord p) (last p) t := fun t => by
    show _ = r.W t + (r.V (last p).val t + (markedWord p).offset (last p) - r.W t)
    have h2 : (markedWord p).data.length - 1 = (last p).val := by
      show (markedWord p).data.length - 1 = p.circular.data.length + 1
      rw [marked_len]; rfl
    rw [offset_last, show r.V ((markedWord p).data.length - 1) t = r.V (last p).val t from congrFun (congrArg r.V h2) t]; ring
  refine ⟨hA, congrArg CircleWord.w hr.2, fun t y hy => ?_⟩
  have hne : cis y ≠ cis (r.W 0) := fun e => hy.1 0 bot_le ((N38_3Fin.tip_zero hA).trans e.symm)
  obtain ⟨α, hα, e⟩ := turn_from (r.W 0) hne
  have hfr : Free r.W t α := by unfold Free at hy ⊢; rwa [e]
  obtain ⟨u, hu, h⟩ := free_mem hA (hF (first p)) (hF (last p)) hP0 hQ0 hfr hα
  refine ⟨u, ?_, h.trans e⟩
  unfold Radial.spanAt
  rw [hV0, hVm]; exact hu

end IGBlueprint.Lib.N72_9FinTch
