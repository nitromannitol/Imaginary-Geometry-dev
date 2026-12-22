import IGBlueprint.Lib.N32_3FinDefs

/-!
# Node 32.3, step `ConfineStep`: the rays from the seeds of one side stay on that side

The lift of the ray from `u` in the strip about `v` stays in the closed sides of the two lines which bound the region
(`idx_side` of node 32.1). It does not run in the line of the opposite angle, so it is off this line at a dense set of times,
and at these times it is in the closure of the open region.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- A path in the closures of two open sets, which does not run in the closed set `B`, is in the closure of the intersection,
if it is in the second open set whenever it is off `B`. -/
theorem range_closure {b : ℝ → ℂ} (hb : Continuous b) {B U V : Set ℂ} (hV : IsOpen V)
    (hno : ∀ p q : ℝ, p < q → ¬ b '' Icc p q ⊆ B) (hU : ∀ r, b r ∈ closure U) (h : ∀ r, b r ∉ B → b r ∈ V) (r : ℝ) :
    b r ∈ closure (V ∩ U) := by
  refine isClosed_closure.closure_subset_iff.2 (?_ : b '' {q | b q ∉ B} ⊆ closure (V ∩ U)) ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact hV.inter_closure ⟨h q hq, hU q⟩
  · refine image_closure_subset_closure_image hb ⟨r, Metric.mem_closure_iff.2 fun ε hε => ?_, rfl⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, h1⟩ := not_subset.1 (hno r (r + ε / 2) (by linarith))
    refine ⟨q, h1, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hq.1, hq.2]

/-- **The rays from the seeds of one side stay on that side.** -/
theorem confineStep : ConfineStep := by
  intro k e e' S W v hv d hd u hu
  have nR := W.nR v hv
  have cov := (properLine nR (0 + 1 - d)).sides.2.2.2.1
  have key : ∀ {b : ℝ → ℂ} {A : Set ℂ}, prj v b = pth e u → (∀ r, b r ∈ closure A) → ∀ r,
      pth e u r ∈ closure ((fun a => Complex.exp a + v) '' A) := fun {b A} hp h r => by
    have h1 : pth e u r = Complex.exp (b r) + v := (congrFun hp r).symm
    rw [h1]
    exact map_mem_closure (f := fun a => Complex.exp a + v) (by fun_prop) (h r) (mapsTo_image _ _)
  constructor <;> intro h
  · obtain ⟨a, b, hb, hp, hst, -, -, h1, -⟩ := idx_side W hu hv h.1 hd h.2
    obtain ⟨-, h1⟩ := h1 rfl
    refine insert_subset (subset_closure (lf_of_lt W hu hv hd h)) (range_subset_iff.2 (key hp fun r => ?_))
    rw [inter_comm]
    refine range_closure hb (properLine nR _).sides.2.1 (W.sw.noRun hu hv b hb hp (0 + 1 - d))
      (fun r => (hst r).1) (fun r hr => ?_) r
    exact (cov.ge hr).resolve_left fun h2 => not_up_down nR h2 (h1 (mem_range_self r))
  · have h0 := (antiStep k e e' S W v hv u hu h.1).1 h
    obtain ⟨a, b, hb, hp, hst, -, -, -, h1⟩ := idx_side W hu hv h.1.symm hd
      ((idx_one W hu hv h.1.symm 0).2 fun h3 => h0 ⟨h.1.symm, h3⟩)
    obtain ⟨-, h1⟩ := h1 rfl
    refine insert_subset (subset_closure (rt_of_lt W hu hv hd h)) (range_subset_iff.2 (key hp fun r => ?_))
    refine range_closure hb (properLine nR _).sides.1 (W.sw.noRun hu hv b hb hp (0 + 1 - d))
      (fun r => (hst r).2) (fun r hr => ?_) r
    exact (cov.ge hr).resolve_right fun h2 =>
      not_down_up nR h2 (h1 (mem_range_self r))

end IGBlueprint.Lib.N32_3Fin
