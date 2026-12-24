import IGBlueprint.Lib.N69_4FinSeeDet
import IGBlueprint.Lib.N69_4FinSeeRgt
import IGBlueprint.Lib.N69_4FinSeeLoc
import IGBlueprint.Lib.N69_3FinRun
import IGBlueprint.Lib.N69_3FinChd
import IGBlueprint.Lib.N69_3FinCpy

/-!
# Node 69.4, `SeedStep`: the chart of the first copy at the target

`cht_up`, `cht_disk`, `cht_zero`: the chart of a copy is a chart up to the boundary, it is over the disk the map which the programs read, and it fixes the target if
the seam is at the target. `dc_line`: the cover is continuous on a line in the image of a curve. `fst_simple`, `way_tame`: the shape of the first strand and of the
path of a program.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N69_1Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N69_2Fin (gapV chtV Rm Unfold cht_strip cht_out region_sub)
open IGBlueprint.Lib.N69_3Fin (toO toD toD_cont)

variable {a : Arrival} {i : ℕ} {Ψ : SphereMap} {u : ℂ} {S : Curve} {l : ℝ} {k ρ : ℝ} {b : Steps} {h : HField} {V : BoundaryPlan}

theorem cht_up (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ) : Up (chtV a i Ψ ∘ exchange) := by
  have h1 := cht_strip hg hU
  have h2 : Extended (chtV a i Ψ ∘ exchange) half _ := N16_1Fin.mob_exchange.pre h1.1.1
  refine ⟨h2.2, h1.2.comp N16_1Fin.mob_exchange.bij.1.injOn N16_1Fin.mob_exchange.closed, fun z hz => ?_⟩
  have h3 : (chtV a i Ψ ∘ exchange) (pt z) ∈ half := region_sub hU (h2.1.2.2.1.mapsTo (N6_6.pt_mem_half hz))
  have h4 : (chtV a i Ψ ∘ exchange) (pt z) ≠ pole := by
    obtain ⟨w, -, e⟩ := h3; rw [← e]; exact OnePoint.coe_ne_infty _
  exact ⟨h4, h2.1.2.2.2.2 z (N6_6.pt_mem_half hz) h4⟩

theorem cht_closed (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ) {q : Sph} (hq : q ∈ closure half) : (chtV a i Ψ ∘ exchange) q ∈ closure half := by
  have h1 := cht_strip hg hU
  have h2 : MapsTo (chtV a i Ψ ∘ exchange) half half := fun x hx =>
    region_sub hU ((N16_1Fin.mob_exchange.pre h1.1.1).1.2.2.1.mapsTo hx)
  exact h2.closure_of_continuousOn (cht_up hg hU).cont hq

theorem cht_disk (hu : u ∈ H) (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ) {q : Sph} (hq : q ∈ closure half) :
    coverDisk u ((chtV a i Ψ ∘ exchange) q) = toD u a i q := by
  have h1 : toOut u (coverDisk u ((chtV a i Ψ ∘ exchange) q)) = toO a i q := cht_out hg hU hq
  show _ = roundOut u (toO a i q)
  rw [← h1]
  exact (N47_4Fin.out_back hu (N68_1Fin.dcl u (cht_closed hg hU hq))).symm

theorem cov_zero_of {x : Sph} (h : coverDisk u x = pt 0) : x = pt 0 := by
  by_contra h0
  unfold coverDisk at h
  rw [ite_eq_right h0] at h
  have h1 := OnePoint.coe_injective h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 (by unfold cis; exact Complex.exp_ne_zero _)
  · exact Complex.exp_ne_zero _ h2

theorem toD_zero (hu : u ∈ H) (hs : a.z = -u⁻¹) (h0 : toO a i (pt 0) = pt a.z) : toD u a i (pt 0) = pt 0 := by
  show roundOut u (toO a i (pt 0)) = _
  have h1 : toOut u (coverDisk u (pt 0)) = pt (ctr u) := cov_ctr hu
  have h2 : pt a.z = pt (ctr u) := by rw [hs]; rfl
  rw [h0, h2, ← h1, N47_4Fin.out_back hu (N68_1Fin.dcl u N6_6.pt_zero_mem_closure_half), N57_2Fin.cov_zero]

theorem cht_zero (hu : u ∈ H) (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ) (hs : a.z = -u⁻¹) (h0 : toO a i (pt 0) = pt a.z) :
    (chtV a i Ψ ∘ exchange) (pt 0) = pt 0 :=
  cov_zero_of ((cht_disk hu hg hU N6_6.pt_zero_mem_closure_half).trans (toD_zero hu hs h0))

/-- The cover is continuous on a line in the image of a curve. -/
theorem dc_line (hu : u ∈ H) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ)
    (h0 : (chtV a i Ψ ∘ exchange) (pt 0) = pt 0) {ϑ : ℝ → ℂ} {R : ℝ} (hl : ProperLine ϑ) (hO : ∀ t ≤ R, ϑ t ∈ Om u) {Y : Curve} (hY0 : Y.start = pt 0)
    (hYc : Y.trace ⊆ closure half) (hon : ∀ t ≤ R, Fi u (ϑ t) ∈ (chtV a i Ψ ∘ exchange) '' Y.trace) :
    ContinuousOn (coverDisk u) (crvB u ϑ R).trace := by
  refine (N69_2Fin.down_cont (G := coverDisk u) (N4_1.isCompact_trace Y) ((cht_up hg hU).cont.mono hYc) ((toD_cont hu hz hg).mono hYc)
    fun q hq => cht_disk hu hg hU (hYc hq)).mono ?_
  rw [crvB_trace hu hl hO]
  rintro x (hx | ⟨t, ht, rfl⟩)
  · rw [mem_singleton_iff.1 hx]; exact ⟨pt 0, hY0 ▸ N7_3Fin.start_mem _, h0⟩
  · exact hon t ht

theorem reg_simple {v : Word} {X : Stage} (h : N42_1Fin.Reg v X) (hp : 0 < X.life) : X.path.Simple :=
  N7_3Fin.path_simple h.gen (N2_8.simpleStage_of h.gen.1 h.fr.1 h.zero h.inj) hp fun hl u hu e =>
    hu.ne (h.inj (show (u : ℝ≥0∞) ≤ X.life from by rw [← ENNReal.coe_toNNReal hl]; exact_mod_cast hu.le)
      (show (X.life.toNNReal : ℝ≥0∞) ≤ X.life from (ENNReal.coe_toNNReal hl).le) e)

/-- The aim of a program which avoids the target. -/
theorem aim_zero {q : HitProgram} {D : HitBook} (h : q.avoids D (pt 0)) : pt 0 ∉ q.aim D 0 := by
  unfold HitProgram.aim
  cases ht : q.tests with
  | nil => exact notMem_empty _
  | cons x t => exact h x t ht

theorem first_letter (q : HitProgram) : q.letters[0]?.getD 0 = q.first := by
  unfold HitProgram.first
  cases q.letters <;> rfl

end IGBlueprint.Lib.N69_4Fin
