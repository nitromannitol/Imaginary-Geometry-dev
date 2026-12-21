import IGBlueprint.Lib.N27_1Tested
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N27_1CapDecoders

/-! Node 27.1, the ray-side cap step (board draft).

At a cap stop `τ` of the exit law, InteriorTests (clause 2 of 25.6) tests the continuation from
every admissible cap conditionally on the absolute prefix. With one fixed decoder per cap
(`decoder_eq_of_tested`, the paired graph of the identity launch) and a measurable choice of the
cap from the conditioning data, the decoder recovers the actual continuation almost surely under
the exit law (`ae_decoder_of_conditional`). The joint measurability of the cap reading
`fromExit` is an explicit hypothesis `hφ` (a technical interface, see DESIGN-27.1). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- The conditioning data at a cap stop: the stop time and the absolute prefix. -/
def stopData {U : Window} (τ : PlaneRay → ℝ) (y : ExitPair U) : ℝ × PlaneRay :=
  (τ y.1, y.1.absolute (τ y.1))

/-- **Ray-side cap step.** -/
theorem ray_cap_step (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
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
    (hφ : Measurable fun z : (ℝ × PlaneRay) × ExitPair U => (o z.1).fromExit N p z.1.1 z.2) :
    ∀ᵐ y ∂exitJoint p m V U, stopData τ y ∈ A →
      D (stopData τ y) ((o (stopData τ y)).fromExit N p (τ y.1) y).2 =
        ((o (stopData τ y)).fromExit N p (τ y.1) y).1 := by
  haveI : IsProbabilityMeasure (exitJoint p m V U) := (exitJoint_spec h22 hp hU hV).1.1
  have hC := hIT.2 U V m hU hV p hp hpk τ hτ
  exact ae_decoder_of_conditional (F := stopData τ) (G := id)
    (φ := fun x y => (o x).fromExit N p x.1 y) (D := D) hC hA hφ hD
    fun x ν hR hx => decoder_eq_of_tested hk hN (ho x hx).2.2.2.2
      (hR (o x) N (ho x hx).1 (ho x hx).2.1 (ho x hx).2.2.1 (ho x hx).2.2.2.1)
      (hD.comp (measurable_const.prodMk measurable_id)) (hDmod x hx)

/-- **Ray-side cap step, a.e.-measurable reading.** As `ray_cap_step`, with the cap reading only
a.e.-measurable for the joint law of (stop data, exit pair). -/
theorem ray_cap_step_ae (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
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
    (hφ : AEMeasurable (fun z : (ℝ × PlaneRay) × ExitPair U => (o z.1).fromExit N p z.1.1 z.2)
      ((exitJoint p m V U).map fun y => (stopData τ y, id y))) :
    ∀ᵐ y ∂exitJoint p m V U, stopData τ y ∈ A →
      D (stopData τ y) ((o (stopData τ y)).fromExit N p (τ y.1) y).2 =
        ((o (stopData τ y)).fromExit N p (τ y.1) y).1 := by
  haveI : IsProbabilityMeasure (exitJoint p m V U) := (exitJoint_spec h22 hp hU hV).1.1
  have hC := hIT.2 U V m hU hV p hp hpk τ hτ
  exact ae_decoder_of_conditional_ae (F := stopData τ) (G := id)
    (φ := fun x y => (o x).fromExit N p x.1 y) (D := D) hC hA hφ hD
    fun x ν hR hx => decoder_eq_of_tested hk hN (ho x hx).2.2.2.2
      (hR (o x) N (ho x hx).1 (ho x hx).2.1 (ho x hx).2.2.1 (ho x hx).2.2.2.1)
      (hD.comp (measurable_const.prodMk measurable_id)) (hDmod x hx)

/-- **Ray-side cap step for a countable cap family.** The decoders come from proven 4.1
(`exists_cap_decoders`). The same decoders decode every matching chordal launch
(`chordal_decoder_eq`). -/
theorem ray_cap_step_family (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) {τ : PlaneRay → ℝ} (hτ : exitStop V (exitJoint p m V U) τ)
    {N : Nest} (hN : N.valid) {A : Set (ℝ × PlaneRay)} (hA : MeasurableSet A)
    {ι : ℝ × PlaneRay → ℕ} (hι : Measurable ι) {O : ℕ → Opening} (hO : ∀ i, (O i).word.ready)
    (ho : ∀ x ∈ A, (O (ι x)).a = x.2.lifted p.ρ x.1 ∧ (O (ι x)).usable N ∧ (O (ι x)).unforced ∧
      MapsTo (localCoord (x.2.inv x.1) ∘ (O (ι x)).f) (closure (points N.outer.inside)) (points V))
    (hφ : Measurable fun z : (ℝ × PlaneRay) × ExitPair U => (O (ι z.1)).fromExit N p z.1.1 z.2) :
    ∃ D : ℕ → Fld N.middle.inside → Curve, (∀ i, Measurable (D i)) ∧
      (∀ i, ∀ᵐ c ∂paired k (O i).word, D i ((N4_6.idLaunch (O i).word).localField N k c.2) =
        (N4_6.idLaunch (O i).word).segment N c.1) ∧
      ∀ᵐ y ∂exitJoint p m V U, stopData τ y ∈ A →
        D (ι (stopData τ y)) ((O (ι (stopData τ y))).fromExit N p (τ y.1) y).2 =
          ((O (ι (stopData τ y))).fromExit N p (τ y.1) y).1 := by
  obtain ⟨D, hD, hDa⟩ := exists_cap_decoders hk hN (fun i => (O i).word) hO
  refine ⟨D, hD, hDa, ?_⟩
  exact ray_cap_step h22 hk hIT hU hV hp hpk hτ hN hA (o := fun x => O (ι x))
    (fun x hx => ⟨(ho x hx).1, (ho x hx).2.1, (ho x hx).2.2.1, (ho x hx).2.2.2, hO (ι x)⟩)
    (D := fun x => D (ι x)) (measurable_decoder_choice hι hD) (fun x _ => hDa (ι x)) hφ

end IGBlueprint.Lib.N27_1
