import IGBlueprint.Lib.N27_1RayStep

/-! Node 27.1 (board draft, igc-c2): **the ray cap step with the cap reading measurable on the
cap event only.**

`RayStep.ray_cap_step_ae` asks for the a.e.-measurability of the cap reading
`(x, y) ↦ (o x).fromExit N p x.1 y` on the whole stop-data law. The decoder argument
(`Tested.ae_decoder_of_conditional_ae`) reads it only at stop data in the cap event `A`. So:

* `readOn A o N p c0`: the cap reading on `A`, a fixed constant `c0` off `A`;
* `ray_cap_step_on`: `ray_cap_step_ae` with `hφ` asked only of `readOn`. Off the cap event nothing
  about the openings `o x` is used. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

open Classical in
/-- The cap reading on the cap event, a fixed constant off it. -/
def readOn (A : Set (ℝ × PlaneRay)) (o : ℝ × PlaneRay → Opening) (N : Nest) (p : Seed)
    {U : Window} (c0 : Curve × Fld N.middle.inside) (x : ℝ × PlaneRay) (y : ExitPair U) :
    Curve × Fld N.middle.inside :=
  if x ∈ A then (o x).fromExit N p x.1 y else c0

/-- **Ray-side cap step, the cap reading measurable on the cap event.** -/
theorem ray_cap_step_on (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) {τ : PlaneRay → ℝ} (hτ : exitStop V (exitJoint p m V U) τ)
    {N : Nest} (hN : N.valid) {A : Set (ℝ × PlaneRay)} (hA : MeasurableSet A)
    {o : ℝ × PlaneRay → Opening}
    (ho : ∀ x ∈ A, (o x).a = x.2.lifted p.ρ x.1 ∧ (o x).usable N ∧ (o x).unforced ∧
      MapsTo (localCoord (x.2.inv x.1) ∘ (o x).f) (closure (points N.outer.inside)) (points V) ∧
      (o x).word.ready)
    {D : ℝ × PlaneRay → Fld N.middle.inside → Curve}
    (hD : Measurable fun z : (ℝ × PlaneRay) × Fld N.middle.inside => D z.1 z.2)
    (hDmod : ∀ x ∈ A, ∀ᵐ c ∂paired k (o x).word,
      D x ((N4_6.idLaunch (o x).word).localField N k c.2) =
        (N4_6.idLaunch (o x).word).segment N c.1)
    (c0 : Curve × Fld N.middle.inside)
    (hφ : AEMeasurable (fun z : (ℝ × PlaneRay) × ExitPair U => readOn A o N p c0 z.1 z.2)
      ((exitJoint p m V U).map fun y => (stopData τ y, id y))) :
    ∀ᵐ y ∂exitJoint p m V U, stopData τ y ∈ A →
      D (stopData τ y) ((o (stopData τ y)).fromExit N p (τ y.1) y).2 =
        ((o (stopData τ y)).fromExit N p (τ y.1) y).1 := by
  haveI : IsProbabilityMeasure (exitJoint p m V U) := (exitJoint_spec h22 hp hU hV).1.1
  have hC := hIT.2 U V m hU hV p hp hpk τ hτ
  have h := ae_decoder_of_conditional_ae (F := stopData τ) (G := id)
    (φ := readOn A o N p c0) (D := D) hC hA hφ hD fun x ν hR hx => by
      have hfun : readOn (U := U) A o N p c0 x = fun y : ExitPair U => (o x).fromExit N p x.1 y :=
        funext fun y : ExitPair U => if_pos hx
      rw [hfun]
      exact decoder_eq_of_tested hk hN (ho x hx).2.2.2.2
        (hR (o x) N (ho x hx).1 (ho x hx).2.1 (ho x hx).2.2.1 (ho x hx).2.2.2.1)
        (hD.comp (measurable_const.prodMk measurable_id)) (hDmod x hx)
  filter_upwards [h] with y hy hyA
  have h1 := hy hyA
  rw [show readOn A o N p c0 (stopData τ y) (id y) =
    (o (stopData τ y)).fromExit N p (stopData τ y).1 y from if_pos hyA] at h1
  exact h1

end IGBlueprint.Lib.N27_1
