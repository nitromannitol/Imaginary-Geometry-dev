import IGBlueprint.Lib.N28_4FinAlign
import IGBlueprint.Lib.N27_3FinRead
import IGBlueprint.Lib.N25_6FinRed

/-!
# Node 31.1, piece N6: the disc field of an aligned lift

`dsk p e H`: the plane field `H` in the exterior chart of the ray `e` at the capacity time `0`. `bck W p e`: the way back
from the punctured disc to a plane window `W` outside the ray.

* `dsk_eq`: a disc field which agrees with `dsk p e H` modulo the period and reads every opening IS `dsk p e H`, if `e` is
  aligned with `H`.
* `bck_dsk`, `bck_restr`: the way back gives the restriction of `H`, and `planeField`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N21_2Fin (planeField)

/-- The plane field `H` in the exterior chart of `e` at the time `0`. -/
abbrev dsk (p : Seed) (e : PlaneRay) (H : PlaneField) : Fld punctured := cutExteriorField p e 0 H

variable {p : Seed} {e : PlaneRay}

theorem initial_eq_lifted (hN : e.normalized) (ρ : ℝ) : e.lifted ρ 0 = e.initial ρ 0 := by
  unfold PlaneRay.lifted PlaneRay.initial PlaneRay.w PlaneRay.v PlaneRay.V
  rw [← hN]
  congr 1
  rw [PlaneRay.w, ← hN]
  ring

/-- A field which reads every opening is aligned. -/
theorem aligned_of_reads (hp : p.good) (he : e.generated) (hN : e.normalized) {H : PlaneField}
    (hreads : ∀ o : Opening, o.a = e.initial p.ρ 0 → o.valid → o.unforced →
      o.reads p.q (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) (dsk p e H))) : e.aligned p H := by
  have hword := initial_eq_lifted hN p.ρ
  unfold PlaneRay.aligned
  change (∃ o : Opening, o.a = e.lifted p.ρ 0 ∧ o.valid ∧ o.unforced) ∧
    ∀ o : Opening, o.a = e.lifted p.ρ 0 → o.valid → o.unforced →
      o.reads p.q (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) (dsk p e H))
  rw [hword]
  refine ⟨?_, hreads⟩
  have hw := legal_lifted_of_generated he hp.2 0
  rw [hword] at hw
  change (CircleWord.reciprocal (e.w 0) (e.v 0) p.ρ).legal at hw
  obtain ⟨hv, hu, -⟩ := openingCodeIndex_spec hw
  let a := code (openingCodeIndex p.ρ (e.w 0) (e.v 0))
  exact ⟨PlaneTurn.before (e.w 0) (e.v 0) p.ρ (target a) (radius a) (anchor a), rfl, hv, hu⟩

theorem reduce_shift {V : Window} (r : ℝ) (j : ℤ) (g : Fld V) :
    reduceField r (shift g (j * r)) = reduceField r g :=
  (N25_2Pin.reduce_eq_iff.2 ⟨j, rfl⟩).symm

theorem dsk_shift (he : e.generated) (H : PlaneField) (c : ℝ) :
    dsk p e (shift H c) = shift (dsk p e H) c :=
  PlaneTurn.exterior_shift (N24_5Ray.atTip_of_generated he 0).1 p H c

/-- The rechart of a field modulo the period, read from any representative. -/
theorem rechart_eq (hp : p.good) (he : e.generated) (H : PlaneField) :
    e.rechart p 0 (reduceField p.r H) = reduceField p.r (dsk p e H) := by
  have hr := N21_2.seed_r_pos hp
  change reduceField p.r (dsk p e (reduceField p.r H).rep) = _
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 (N21_2.reduce_rep hr (reduceField p.r H)).symm
  rw [hj, dsk_shift he, reduce_shift]

/-- **The exact lift.** -/
theorem dsk_eq (hp : p.good) (he : e.generated) (hN : e.normalized) {H : PlaneField} (ha : e.aligned p H)
    {g : Fld punctured} (hred : reduceField p.r g = reduceField p.r (dsk p e H))
    (hreads : ∀ o : Opening, o.a = e.initial p.ρ 0 → o.valid → o.unforced →
      o.reads p.q (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) g)) : g = dsk p e H := by
  obtain ⟨i, hi⟩ := N25_2Pin.reduce_eq_iff.1 hred.symm
  rw [← dsk_shift he] at hi
  rw [hi] at hreads
  have h0 := eq_zero_of_aligned_reciprocal (N24_5Ray.atTip_of_generated he 0).1 ha
    (aligned_of_reads hp he hN hreads)
  rw [hi, h0, N25_2Pin.shift_zero]

/-! ### Back to the plane -/

/-- The way back from the punctured disc to the window `W`. -/
def bck (W : Window) (p : Seed) (e : PlaneRay) (g : Fld punctured) : Fld W :=
  pullAdd W (e.jCoord 0) (e.chartTerm p 0) g

theorem maps_j {W : Window} (he : e.generated) (hW : points W ⊆ e.exterior 0) :
    MapsTo (e.jCoord 0) (points W) (points punctured) := fun z hz => by
  rw [PlaneTurn.points_punctured]
  exact N21_3.jCoord_mem (N21_2Fin.rd he 0) (hW hz)

theorem bck_dsk {W : Window} (he : e.generated) (hW : points W ⊆ e.exterior 0) (H : PlaneField) :
    bck W p e (dsk p e H) = restrictField W H := by
  have hf := N21_2Fin.rd he 0
  obtain ⟨hd, hi, hm⟩ := N21_2Fin.chart_conf he 0
  have hb := N27_3Fin.pull_back (U := ⊤) (V := punctured) (W := W) le_top hd hi (fun _ _ => trivial)
    (N21_2Fin.contOn_chart_back he p 0) (N21_2Fin.jd he hW) (maps_j he hW)
    (fun z hz => N21_3.chart_jCoord hf (hW hz)) H
  rw [← hb]
  refine N21_2Fin.pullAdd_congr_window _ (fun _ _ => rfl) fun z hz => ?_
  show _ = - -e.chartTerm p 0 (localCoord (e.inv 0) (e.jCoord 0 z))
  rw [neg_neg, show localCoord (e.inv 0) (e.jCoord 0 z) = z from N21_3.chart_jCoord hf (hW hz)]

theorem bck_restr {W : Window} (he : e.generated) (hW : points W ⊆ e.exterior 0) (g : DiskField) :
    bck W p e (restrictField punctured g) = planeField W e p 0 g :=
  N25_6Fin.pullAdd_restr (N21_2Fin.jd he hW) (N21_2Fin.ji he hW) (maps_j he hW) (interior_mono sdiff_subset)
    (N21_2Fin.contOn_chartTerm he p hW) g

theorem measurable_bck {W : Window} (he : e.generated) (hW : points W ⊆ e.exterior 0) :
    Measurable (bck W p e) := by
  obtain ⟨P, -, hP, -, -⟩ := N4_6FieldCompose.pullAdd_rule (N21_2Fin.jd he hW) (N21_2Fin.ji he hW) (maps_j he hW)
    (N21_2Fin.contOn_chartTerm he p hW)
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  have e1 : (fun g => bck W p e g φ) = fun g => g (P φ) + ∫ z, e.chartTerm p 0 z * φ z := funext fun g => hP g φ
  rw [e1]
  exact (N25_2.measurable_eval _).add_const _

theorem points_ext (he : e.generated) : points (win (e.exterior 0)) = e.exterior 0 :=
  (N21_2Fin.isOpen_exterior he 0).interior_eq

/-- Rays with the same history at the time `0` have the same charts at the time `0`. -/
theorem same_past {a b : PlaneRay} (h : a.absolute 0 = b.absolute 0) : N22_1Fin.SamePast a b 0 := by
  have h1 := N22_1Fin.SamePast.absolute a 0
  have h2 := N22_1Fin.SamePast.absolute b 0
  exact ⟨h1.U.trans ((h ▸ h2.U.symm)), h1.X.trans (h ▸ h2.X.symm), h1.η.trans (h ▸ h2.η.symm)⟩

theorem chartTerm_congr {a b : PlaneRay} (h : N22_1Fin.SamePast a b 0) (p : Seed) :
    a.chartTerm p 0 = b.chartTerm p 0 := by
  funext z
  unfold PlaneRay.chartTerm
  rw [h.jCoord le_rfl, h.extLog le_rfl, h.extLog le_rfl]

theorem bck_congr {a b : PlaneRay} (h : N22_1Fin.SamePast a b 0) (W : Window) (p : Seed) :
    bck W p a = bck W p b := by
  funext g
  unfold bck
  rw [h.jCoord le_rfl, chartTerm_congr h]

end IGBlueprint.Lib.N31_1Fin
