import IGBlueprint.Lib.N40_2RepLocal
import IGBlueprint.Lib.N40_2RepLin

/-!
# Node 40.2 in the author's repaired form

`n40_2_rep : Repaired40_2`. The radial path at each change is read from `jointDisk`, one jointly measurable choice in the
word and the field. The proof uses of this choice only `Choice p F` (`choice_jointDisk`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor

variable {F : CircleWord → DiskField → Radial} {p : Seed} {K : ℝ}

/-- **Every run is proper, and its ray is nice.** -/
theorem run_proper (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) :
    ∀ᵐ x ∂wpField p.r, (runF F u p x.rep).proper p u.first ∧ RayNice (runF F u p x.rep).e := by
  filter_upwards [run_good hp hF hu, run_ne hp hF hu] with x ⟨hm, S, j, θ, y, _, hy⟩ hne
  obtain ⟨h1, h2⟩ := linePart p u.first _ hy.held.gen hy.held.nice hy.trans hne
  exact ⟨⟨hy.held.gen, h1, fun t => ⟨hne t, h2 t, (hm t).1, (hm t).2⟩⟩, hy.held.nice⟩

/-- **Node 40.2 in the author's repaired form.** -/
theorem n40_2_rep : Repaired40_2 := by
  intro K p C hp hc hv
  have hF := choice_jointDisk (p := p) hp.2.2.1.1
  have hprop (u : StrictPlan) (hu : u ∈ C) := run_proper hp hF (hv u hu)
  refine ⟨fun u hu => local_graph hp hF (hv u hu), ?_, ?_, fun q hq A _ => rational_dense p hq A⟩
  · refine N40_2RepGrm.germPart' K p C hp hc hv fun u hu => ⟨(local_graph hp hF (hv u hu)).1,
      (hprop u hu).mono fun x hx => hx.1, (hprop u hu).mono fun x hx => hx.2, fun O W N h0 hW hN => ?_⟩
    exact ray_loc hp hF (hv u hu) ((hprop u hu).mono fun x hx => N40_2RepGrm.fl_of_proper hx.1 hx.2) h0 hW hN
  · refine (ae_ball_iff hc).2 fun u hu => ?_
    filter_upwards [(originPart K p u.first hp (hv u hu).1).2, hprop u hu] with x h1 h2
    exact ⟨h1, h2.1⟩

end IGBlueprint.Lib.N40_2Rep
