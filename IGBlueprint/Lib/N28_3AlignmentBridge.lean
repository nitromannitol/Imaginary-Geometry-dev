import IGBlueprint.Lib.N29_1CutBank
import IGBlueprint.Lib.N29_2FieldIndex
import IGBlueprint.Lib.N24_5Ray
import IGBlueprint.Lib.N29_1AlignmentOrbit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2

/-- A genuine absolute disk lift with simultaneous calibrated bank
readings produces a single integer plane-ray alignment. The shift
between representatives is the same at every admissible opening. -/
theorem aligned_of_disk_lift {p : Seed} (hp : p.good) {e : PlaneRay}
    (he : e.generated) (hN : e.normalized) (y : WPField p.r) (g : DiskField)
    (hred : reduceField p.r (restrictField punctured g) = e.rechart p 0 y)
    (hreads : ∀ o : Opening, o.a = e.initial p.ρ 0 → o.valid → o.unforced →
      o.reads p.q (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) (restrictField punctured g))) :
    ∃ i : ℤ, (e.addIndex i).aligned p y.rep := by
  let K := cutExteriorField p e 0 y.rep
  change reduceField p.r (restrictField punctured g) = reduceField p.r K at hred
  obtain ⟨i,hi⟩ := N25_2Pin.reduce_eq_iff.1 hred
  have hf := (N24_5Ray.atTip_of_generated he 0).1
  have hshift : cutExteriorField p e 0 (shift y.rep ((-i : ℤ)*p.r)) = restrictField punctured g := by
    have h := PlaneTurn.exterior_shift hf p y.rep ((-i : ℤ)*p.r)
    change cutExteriorField p e 0 (shift y.rep ((-i : ℤ)*p.r)) = shift K ((-i : ℤ)*p.r) at h
    rw [h,hi,N25_2Pin.shift_shift]
    have hc : (i : ℝ)*p.r+((-i : ℤ) : ℝ)*p.r = 0 := by push_cast; ring
    rw [hc,N25_2Pin.shift_zero]
  have hword : e.lifted p.ρ 0 = e.initial p.ρ 0 := by
    unfold PlaneRay.lifted PlaneRay.initial PlaneRay.w PlaneRay.v PlaneRay.V
    rw [← hN]
    congr 1
    rw [PlaneRay.w,← hN]
    ring
  have ha : e.aligned p (shift y.rep ((-i : ℤ)*p.r)) := by
    unfold PlaneRay.aligned
    change (∃ o : Opening, o.a = e.lifted p.ρ 0 ∧ o.valid ∧ o.unforced) ∧
      ∀ o : Opening, o.a = e.lifted p.ρ 0 → o.valid → o.unforced →
        o.reads p.q (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b)
          (cutExteriorField p e 0 (shift y.rep ((-i : ℤ)*p.r))))
    rw [hshift,hword]
    refine ⟨?_,hreads⟩
    have hw := legal_lifted_of_generated he hp.2 0
    rw [hword] at hw
    change (CircleWord.reciprocal (e.w 0) (e.v 0) p.ρ).legal at hw
    obtain ⟨hv,hu,-⟩ := openingCodeIndex_spec hw
    let a := code (openingCodeIndex p.ρ (e.w 0) (e.v 0))
    exact ⟨PlaneTurn.before (e.w 0) (e.v 0) p.ρ (target a) (radius a) (anchor a),rfl,hv,hu⟩
  have hzero : e.addIndex 0 = e := by
    cases e
    simp [PlaneRay.addIndex]
  have ha' : (e.addIndex 0).aligned p (shift y.rep ((-i : ℤ)*p.r)) := by rwa [hzero]
  have h := aligned_add_int hf ha' i
  rw [zero_add,N25_2Pin.shift_shift] at h
  have hcancel : ((-i : ℤ) : ℝ)*p.r+(i : ℝ)*p.r = 0 := by push_cast; ring
  rw [hcancel,N25_2Pin.shift_zero] at h
  exact ⟨i,h⟩

end IGBlueprint.Lib.N28_3
