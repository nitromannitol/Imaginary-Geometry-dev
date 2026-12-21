import IGBlueprint.Lib.N8_2Factor
import IGBlueprint.Lib.N8_2Half

/-! # 8.2: the downward reading through the turned pass and a chart code

The downward arc of the upward pass `A = upPass k .left u h` is `downRead k (upData k u h) A.noise`,
and by `N8_2Factor.downRead_eq` it is the turned-pass arc `flipArc k s w A.noise` (side `s`,
remaining wall `w`) read by the chart `downChart`. Replacing that chart by a measurable chart code
`code : UpData → C(closure half, Sph)` gives the reading

  `flipRead k code (r, y) = mapCurve (code r) (flipArc k r.side r.wall y)`.

* It is jointly measurable once the turned-pass arc is jointly measurable in (side, wall, noise),
  without the measurability of `downRead` itself (row 3').
* Its conditional kernel is exactly the coded kernel `codedKernel L (code r, ω (side, wall))`, for
  every record, once the turned-pass law is wall-coded: `flipLaw k s w = L (ω (s, w))`.
* It is almost surely the actual downward arc: 7.3 makes the turned pass good, so its trace lies in
  the closed upper half, where `mapCurve (code r)` is the reading by `downChart r` as soon as the
  code agrees with a chart continuous on the closed upper half. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N8_2FlipRead

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Down IGBlueprint.Lib.N8_2Split
  IGBlueprint.Lib.N8_2Factor

/-- The downward reading through the turned pass and a chart code. -/
def flipRead (k : ℝ) (code : UpData → C(N42_1ChartRead.K, Sph)) (p : UpData × HField) : Curve :=
  N42_1RecordOperations.mapCurve (code p.1) (flipArc k p.1.2.2.1 p.1.2.2.2 p.2)

theorem measurable_flipRead {k : ℝ} {code : UpData → C(N42_1ChartRead.K, Sph)}
    (hcode : Measurable code)
    (hF : Measurable fun p : (Side × Wall) × HField => flipArc k p.1.1 p.1.2 p.2) :
    Measurable (flipRead k code) := by
  have hsw : Measurable fun p : UpData × HField => ((p.1.2.2.1, p.1.2.2.2), p.2) :=
    (measurable_fst.snd.snd.fst.prodMk measurable_fst.snd.snd.snd).prodMk measurable_snd
  have h := N42_1RecordOperations.measurable_mapCurve.comp
    ((hcode.comp measurable_fst).prodMk (hF.comp hsw))
  exact h

/-- The turned-pass arc at fixed side and wall is measurable in the noise. -/
theorem measurable_flipArc_of {k : ℝ}
    (hF : Measurable fun p : (Side × Wall) × HField => flipArc k p.1.1 p.1.2 p.2) (s : Side)
    (w : Wall) : Measurable (flipArc k s w) :=
  Measurable.comp (g := fun p : (Side × Wall) × HField => flipArc k p.1.1 p.1.2 p.2)
    (f := fun y : HField => ((s, w), y)) hF (measurable_const.prodMk measurable_id)

/-- **The kernel of the coded reading is the coded kernel**, for every record. -/
theorem readKernel_flipRead {k : ℝ} {Z : Type*} {code : UpData → C(N42_1ChartRead.K, Sph)}
    {ω : Side × Wall → Z} {L : Z → Measure Curve}
    (hF : Measurable fun p : (Side × Wall) × HField => flipArc k p.1.1 p.1.2 p.2)
    (hL : ∀ s w, flipLaw k s w = L (ω (s, w))) (r : UpData) :
    readKernel k (flipRead k code) r = codedKernel L (codeOf code ω r) := by
  have hFr := measurable_flipArc_of hF r.2.2.1 r.2.2.2
  show ((passWord k r.2.2.1 r.2.2.2).field k).map
      (N42_1RecordOperations.mapCurve (code r) ∘ flipArc k r.2.2.1 r.2.2.2) =
    (L (ω (r.2.2.1, r.2.2.2))).map (N42_1RecordOperations.mapCurve (code r))
  rw [← hL]
  exact (Measure.map_map (measurable_mapCurve_const (code r)) hFr).symm

/-- **The coded reading is almost surely the actual downward arc** (7.3: the turned pass is good,
hence in the closed upper half). -/
theorem downArc_eq_flipRead (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k) {u : Wall}
    (hu : u.valid) {code : UpData → C(N42_1ChartRead.K, Sph)}
    (hagree : ∀ᵐ h ∂(passWord k .left u).field k,
      ContinuousOn (downChart (upData k u h)) (closure half) ∧
        ∀ z : N42_1ChartRead.K, code (upData k u h) z = downChart (upData k u h) z) :
    ∀ᵐ h ∂(passWord k .left u).field k,
      (bothPasses k .left u h).2 = flipRead k code (upData k u h, (upPass k .left u h).noise) := by
  have hgood := (h73 k .left u hk hu).2.2.1
  filter_upwards [hgood, hagree] with h hg hc
  have htr : (flipArc k (upData k u h).2.2.1 (upData k u h).2.2.2
      (upPass k .left u h).noise).trace ⊆ closure half :=
    N8_2Half.arc_inHalf hg.2.1
  show downRead k (upData k u h) (upPass k .left u h).noise = _
  rw [downRead_eq]
  exact (N42_1RecordOperations.mapCurve_eq hc.1 hc.2 htr).symm

/-- With the reading defined for every record, the full-mass set may be everything. -/
theorem fullOnChanged_univ {k : ℝ} (hprob : ∀ w : Word, IsProbabilityMeasure (w.field k)) :
    N8_2MatchOn.FullOnChanged k univ := by
  intro w c _ _ _ n
  haveI := hprob (passWord k .left (w.changeTop (c n)))
  show ((passWord k .left (w.changeTop (c n))).field k).map (upData k (w.changeTop (c n))) univ = 1
  exact measure_univ

end IGBlueprint.Lib.N8_2FlipRead
