import IGBlueprint.Lib.N53_1FinSDefs
import IGBlueprint.Lib.N42_4FinBak

/-!
# Node 53.1: the statements on the arms, first the walls, then the field given the walls

A label is a fixed point of the plane but a random point of the half-plane of its cell: it depends on the walls. So the statements on the cells are proved for
almost every value `d` of the walls and then for almost every field `y` under the law `J d` given the walls. `CellTwo`, `SideTwo`: `CellStep` and `SideStep` in this form.

`two_of_full`: an almost sure property holds in this form. `full_of_two`: conversely, if the event is measurable up to a null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N40_4Fin (walls sector_shift)
open IGBlueprint.Lib.N42_4Fin (ae_fib back2 aem_walls aem_sector reduce_sector r_pos prob_wp)

/-- The arms of the logarithms of `v` in their cells, in every section of the field `y`. -/
def CellAt (K : ℝ) (G : HGraph) (p : Seed) (v : ℂ) (y : PlaneField) : Prop := ∀ n j : ℤ,
  let g := shift y (n * p.r)
  let u := deck j v.log
  u ∈ sectorInterior p (sectorWalls p g) → ∀ l : Lens, l.occupied p (sectorWalls p g) → l.scaled → u ∈ points l.dom → ∃ T, CellArms K G p g l u T

/-- The past of the logarithms of `v` between their arms, in every section of the field `y`. -/
def SideAt (K : ℝ) (G : HGraph) (p : Seed) (v : ℂ) (y : PlaneField) : Prop := ∀ n j : ℤ,
  let g := shift y (n * p.r)
  let u := deck j v.log
  u ∈ sectorInterior p (sectorWalls p g) → Between (regularArms p g u).1 (regularArms p g u).2 (pastSet (lowInterpolation K G p g) u)

/-- `A` holds for almost every value of the walls and then for almost every field given the walls. -/
def OverWalls (p : Seed) (A : PlaneField → Prop) : Prop := ∀ J : Walls → Measure PlaneField, Given (wpField p.r) (walls p) (sectorField p) J →
  ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ᵐ y ∂J d, A y

/-- **The arms of each label in the band bound its past in its cell**, given the walls. -/
def CellTwo : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (v : ℂ), Inp K G → p.sector K → v ≠ 0 → OverWalls p (CellAt K G p v)

/-- **The past of a label lies between its two arms**, given the walls. -/
def SideTwo : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (v : ℂ), Inp K G → p.sector K → v ≠ 0 → OverWalls p (SideAt K G p v)

variable {K : ℝ} {p : Seed}

theorem OverWalls.imp {A B C : PlaneField → Prop} (hA : OverWalls p A) (hB : OverWalls p B) (h : ∀ y, A y → B y → C y) : OverWalls p C := fun J hJ => by
  filter_upwards [hA J hJ, hB J hJ] with d a b
  filter_upwards [a, b] with y a b using h y a b

theorem sections (y : PlaneField) {A : PlaneField → Prop} (m : ℤ) : (∀ n : ℤ, A (shift (shift y (m * p.r)) (n * p.r))) ↔ ∀ n : ℤ, A (shift y (n * p.r)) := by
  have e : ∀ n : ℤ, shift (shift y (m * p.r)) (n * p.r) = shift y (((m + n : ℤ) : ℝ) * p.r) := fun n => by
    rw [N21_2.shift_shift_window]; push_cast; ring_nf
  constructor
  · intro h n
    have := h (n - m)
    rwa [e, add_sub_cancel] at this
  · intro h n; rw [e]; exact h _

/-- **An almost sure property of the sections holds given the walls.** -/
theorem two_of_full (hp : p.sector K) {A : PlaneField → Prop} (h : ∀ᵐ x ∂wpField p.r, ∀ n : ℤ, A (shift x.rep (n * p.r))) :
    OverWalls p fun y => ∀ n : ℤ, A (shift y (n * p.r)) := fun J hJ => by
  refine ae_fib hp hJ (q := fun _ y => ∀ n : ℤ, A (shift y (n * p.r))) ?_
  filter_upwards [h] with x hx
  obtain ⟨m, hm⟩ := sector_shift p x
  rw [hm]; exact (sections _ m).2 hx

/-- **Back to the law of the field**, for an event which is measurable up to a null set. -/
theorem full_of_two (hp : p.sector K) {A : PlaneField → Prop} (hA : NullMeasurableSet {x : WPField p.r | ∀ n : ℤ, A (shift x.rep (n * p.r))} (wpField p.r))
    (h : OverWalls p fun y => ∀ n : ℤ, A (shift y (n * p.r))) : ∀ᵐ x ∂wpField p.r, ∀ n : ℤ, A (shift x.rep (n * p.r)) := by
  have hr := r_pos hp
  obtain ⟨J, hJ, -⟩ := N40_4Fin.fieldStep K p hp
  set E := {x : WPField p.r | ∀ n : ℤ, A (shift x.rep (n * p.r))} with hE
  have hm := (aem_walls hp).prodMk (aem_sector hp)
  have hred : Measurable fun q : Walls × PlaneField => reduceField p.r q.2 := (N22_1Fin.measurable_reduceField p.r).comp measurable_snd
  have h1 : ((wpField p.r).map fun x => (walls p x, sectorField p x)).map (fun q => reduceField p.r q.2) = wpField p.r := by
    rw [AEMeasurable.map_map_of_aemeasurable hred.aemeasurable hm]
    conv_rhs => rw [← Measure.map_id (μ := wpField p.r)]
    exact Measure.map_congr (ae_of_all _ fun x => reduce_sector hp x)
  have h2 : NullMeasurableSet {q : Walls × PlaneField | reduceField p.r q.2 ∈ Eᶜ} ((wpField p.r).map fun x => (walls p x, sectorField p x)) :=
    hA.compl.preimage ⟨hred, by rw [h1]⟩
  have h3 := back2 hp hJ h2
  have h4 := ae_of_ae_map (aem_walls hp) (h J hJ)
  filter_upwards [h3, h4] with x a1 a2
  have a3 := a1 (by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [a2] with y hy hn
    refine hn ?_
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (reduceField p.r y).rep = shift y (m * p.r) := ⟨_, N21_2.rep_reduce hr y⟩
    show ∀ n : ℤ, A (shift (reduceField p.r y).rep (n * p.r))
    rw [hm]; exact (sections _ m).2 hy)
  have a4 : reduceField p.r (sectorField p x) ∈ E := by
    by_contra h; exact a3 h
  rwa [reduce_sector hp] at a4

end IGBlueprint.Lib.N53_1Fin
