import IGBlueprint.Lib.N27_5AgreesOn
import IGBlueprint.Lib.N27_5SecantCalibration

/-! One calibrated real height on equal directed simple physical
pieces fixes the actual weighted secant identity on the whole ordered
triangle of a short common interval. This converts the field bank
comparison into the literal frozen matchedIn or matchedOut. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_5MatchedHeight
open N27_5SecantCalibration N27_5PieceClock

/-- On one common directed interval the secant difference is constant
as a real number, with the original offset and branch retained. -/
theorem height_of_one_pair {a b : Passage} {k s u t v : ℝ}
    (ha : liftedSecants (Icc s u) a.pos a.arg)
    (hb : liftedSecants (Icc t v) b.pos b.arg)
    {R : ℝ→ℝ} (hRc : ContinuousOn R (Icc s u)) (hRm : StrictMonoOn R (Icc s u))
    (hMap : MapsTo R (Icc s u) (Icc t v))
    (hEq : ∀ w∈Icc s u,a.pos w=b.pos (R w))
    {x₀ y₀ : ℝ} (hx₀ : x₀∈Icc s u) (hy₀ : y₀∈Icc s u) (hxy₀ : x₀<y₀)
    (hAnchor : a.offset+chi k*a.arg x₀ y₀=b.offset+chi k*b.arg (R x₀) (R y₀)) :
    ∀ x∈Icc s u,∀ y∈Icc s u,x<y→a.offset+chi k*a.arg x y=b.offset+chi k*b.arg (R x) (R y) := by
  let D := secantDomain (Icc s u)
  let B (q : ℝ×ℝ) := b.arg (R q.1) (R q.2)
  have hMap₂ : MapsTo (fun q : ℝ×ℝ=>(R q.1,R q.2)) D (secantDomain (Icc t v)) :=
    fun q hq=>⟨hMap hq.1,hMap hq.2.1,hRm hq.1 hq.2.1 hq.2.2⟩
  have hBc : ContinuousOn B D := hb.1.comp
    ((hRc.comp continuous_fst.continuousOn (fun q hq=>hq.1)).prodMk
      (hRc.comp continuous_snd.continuousOn (fun q hq=>hq.2.1))) hMap₂
  have hArg (q : ℝ×ℝ) (hq : q∈D) : ArgOf (B q) (a.pos q.2-a.pos q.1) := by
    rw [hEq _ hq.1,hEq _ hq.2.1]
    exact hb.2 _ (hMap₂ hq)
  have hConst := arg_lift_increment (convex_secantDomain (convex_Icc s u)).isPreconnected
    ha.1 hBc ha.2 hArg (show (x₀,y₀)∈D from ⟨hx₀,hy₀,hxy₀⟩)
  intro x hx y hy hxy
  have h := hConst (x,y) (show (x,y)∈D from ⟨hx,hy,hxy⟩)
  change a.arg x y-b.arg (R x) (R y)=a.arg x₀ y₀-b.arg (R x₀) (R y₀) at h
  linear_combination hAnchor+chi k*h

/-- An exact real height on all ordered pairs, with an actual simple
time correspondence, supplies the frozen local-pair test. -/
theorem agreesOn_of_height {a b : Passage} {k s u t v : ℝ}
    (hPiece : a.piece s u=b.piece t v)
    (hb : InjOn b.pos (Icc t v))
    {R : ℝ→ℝ} (hMap : MapsTo R (Icc s u) (Icc t v))
    (hEq : ∀ w∈Icc s u,a.pos w=b.pos (R w))
    (hHeight : ∀ x∈Icc s u,∀ y∈Icc s u,x<y→
      a.offset+chi k*a.arg x y=b.offset+chi k*b.arg (R x) (R y)) :
    a.agreesOn b k s u t v := by
  refine ⟨hPiece,fun x hx y hy hxy=>Eventually.of_forall fun q=>?_⟩
  -- This is an eventually-forall assertion in the topology of the
  -- paired clock, not a probabilistic restriction.
  intro hp₁ hp₂ hq₁ hq₂ hpq₁ hpq₂ he₁ he₂
  have hp : R q.1.1=q.1.2 :=
    hb (hMap hp₁) hp₂ ((hEq _ hp₁).symm.trans he₁)
  have hq : R q.2.1=q.2.2 :=
    hb (hMap hq₁) hq₂ ((hEq _ hq₁).symm.trans he₂)
  rw [←hp,←hq]
  exact hHeight _ hp₁ _ hq₁ hpq₁

/-- Exact directed matching from a single calibrated bank pair and
the original physical piece equality. -/
theorem agreesOn_of_one_pair {a b : Passage} {k s u t v : ℝ}
    (hPiece : a.piece s u=b.piece t v) (hbi : InjOn b.pos (Icc t v))
    (ha : liftedSecants (Icc s u) a.pos a.arg)
    (hb : liftedSecants (Icc t v) b.pos b.arg)
    {R : ℝ→ℝ} (hRc : ContinuousOn R (Icc s u)) (hRm : StrictMonoOn R (Icc s u))
    (hMap : MapsTo R (Icc s u) (Icc t v))
    (hEq : ∀ w∈Icc s u,a.pos w=b.pos (R w))
    {x₀ y₀ : ℝ} (hx₀ : x₀∈Icc s u) (hy₀ : y₀∈Icc s u) (hxy₀ : x₀<y₀)
    (hAnchor : a.offset+chi k*a.arg x₀ y₀=b.offset+chi k*b.arg (R x₀) (R y₀)) :
    a.agreesOn b k s u t v :=
  agreesOn_of_height hPiece hbi hMap hEq (height_of_one_pair ha hb hRc hRm hMap hEq hx₀ hy₀ hxy₀ hAnchor)

end IGBlueprint.Lib.N27_5MatchedHeight

#print axioms IGBlueprint.Lib.N27_5MatchedHeight.height_of_one_pair
#print axioms IGBlueprint.Lib.N27_5MatchedHeight.agreesOn_of_height
#print axioms IGBlueprint.Lib.N27_5MatchedHeight.agreesOn_of_one_pair
