import IGBlueprint.Lib.N27_1RayStepOn
import IGBlueprint.Lib.N27_1EdgeRead
import IGBlueprint.Lib.N27_1FieldRead

/-! Node 27.1 (board draft, igc-c2): **the cap reading `readOn` is a.e.-measurable** (`hφ` of
`ray_cap_step_on`) from pointwise conditions holding a.s. on the cap event.

* `aemeasurable_readOn_of_ae`: if a predicate `P` holds a.s. on the cap event and `fromExit` is
  measurable on every measurable set of data satisfying `P`, the reading is a.e.-measurable. The
  set used is the complement of a measurable hull of the exceptional set, cut to the cap event.
* `CapGood`: the pointwise conditions. They are: a continuous ray whose chart at the stop is a
  reciprocal disc map read by `Gc` from the prefix curve; the clock `κ` equal to
  the exit clock; the opening in the upper half plane; up to the exit clock, a continuous
  generating driver and a continuous tip avoiding the opening's pole image; the middle cap away from the opening's pole; and the plane
  chart conditions of the field pull.
* `measurable_fromExit_on`: the edge half by `EdgeRead.measurable_toEdge`; the field half by
  `CapRead.capRead_eq_fromExit` and `FieldRead.measurable_capField`. The chart conditions are moved
  to the read form by `capChart_eqOn` and `capTerm_eqOn`.
* `aemeasurable_readOn`: the assembly. It takes a measurable clock `κ`, an opening family with
  measurable map, window term and inverse, a measurable prefix chart read, and `CapGood` a.s. on
  the cap event. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace ReadOnAE

variable {U : Window}

/-- **The cap reading is a.e.-measurable** if `fromExit` is measurable on measurable sets of
good data and the data is good a.s. on the cap event. -/
theorem aemeasurable_readOn_of_ae {L : Measure ((ℝ × PlaneRay) × ExitPair U)}
    {A : Set (ℝ × PlaneRay)} (hA : MeasurableSet A) {o : ℝ × PlaneRay → Opening} {N : Nest}
    {p : Seed} (c0 : Curve × Fld N.middle.inside) {P : (ℝ × PlaneRay) × ExitPair U → Prop}
    (hP : ∀ᵐ z ∂L, z.1 ∈ A → P z)
    (hE : ∀ S : Set ((ℝ × PlaneRay) × ExitPair U), MeasurableSet S → (∀ z ∈ S, P z) →
      Measurable fun z : S => (o z.1.1).fromExit N p z.1.1.1 z.1.2) :
    AEMeasurable (fun z => readOn A o N p c0 z.1 z.2) L := by
  classical
  have hB : MeasurableSet (toMeasurable L {z | ¬ (z.1 ∈ A → P z)}) :=
    measurableSet_toMeasurable _ _
  have hB0 : L (toMeasurable L {z | ¬ (z.1 ∈ A → P z)}) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hP
  let S : Set ((ℝ × PlaneRay) × ExitPair U) :=
    (toMeasurable L {z | ¬ (z.1 ∈ A → P z)})ᶜ ∩ (Prod.fst ⁻¹' A)
  have hS : MeasurableSet S := hB.compl.inter (measurable_fst hA)
  have hSP : ∀ z ∈ S, P z := by
    intro z hz
    by_contra h
    exact hz.1 (subset_toMeasurable L {z | ¬ (z.1 ∈ A → P z)}
      (show ¬ (z.1 ∈ A → P z) from fun h' => h (h' hz.2)))
  have hg : Measurable fun z : (ℝ × PlaneRay) × ExitPair U =>
      if h : z ∈ S then (o z.1).fromExit N p z.1.1 z.2 else c0 :=
    Measurable.dite (s := S) (hE S hS hSP) measurable_const hS
  refine ⟨_, hg, ?_⟩
  have hBc : ∀ᵐ z ∂L, z ∉ toMeasurable L {z | ¬ (z.1 ∈ A → P z)} := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using hB0
  filter_upwards [hBc] with z hz
  by_cases hzA : z.1 ∈ A
  · have hzS : z ∈ S := ⟨hz, hzA⟩
    rw [dif_pos hzS]
    exact if_pos hzA
  · have hzS : z ∉ S := fun h => hzA h.2
    rw [dif_neg hzS]
    exact if_neg hzA

/-- The pointwise conditions on the data `z = ((s, a), (e, h))` of a cap reading. The exit ray
`e` is frozen after its exit time, so it is not asked to be generated: only its chart at the stop
`s` is used (`atTip`), read from the prefix curve (`chart`). -/
structure CapGood (Gc : Curve × ℂ → Sph) (N : Nest) (p : Seed) (o : ℝ × PlaneRay → Opening)
    (κ : (ℝ × PlaneRay) × ExitPair U → ℝ≥0) (z : (ℝ × PlaneRay) × ExitPair U) : Prop where
  cont : z.2.1 ∈ N20_0.planeCont
  atTip : reciprocalDisk (z.2.1.trace z.1.1) z.1.1 (z.2.1.inv z.1.1)
  chart : ∀ w ∈ closure D, Gc (N22_1.prefixRead (z.1.1, z.2.1), w) = z.2.1.inv z.1.1 (pt w)
  clock : κ z = (o z.1).exitClock N (z.2.1.inward z.1.1)
  im : 0 < (o z.1).z.im
  contW : Continuous (z.2.1.inward z.1.1).W
  genTo : ∀ u ≤ (o z.1).exitClock N (z.2.1.inward z.1.1), diskGenerated (z.2.1.inward z.1.1).W u
  tipCont : ContinuousOn (z.2.1.inward z.1.1).tip (Iic ((o z.1).exitClock N (z.2.1.inward z.1.1)))
  avoid : ∀ u ≤ (o z.1).exitClock N (z.2.1.inward z.1.1),
    (z.2.1.inward z.1.1).tip u ≠ (o z.1).poleImage
  away : ∀ w ∈ points N.middle.inside, 0 < w.im ∧ w ≠ (o z.1).z
  diff : DifferentiableOn ℂ (localCoord (z.2.1.inv z.1.1) ∘ (o z.1).f) (points N.middle.inside)
  inj : InjOn (localCoord (z.2.1.inv z.1.1) ∘ (o z.1).f) (points N.middle.inside)
  maps : MapsTo (localCoord (z.2.1.inv z.1.1) ∘ (o z.1).f) (points N.middle.inside) (points U)
  term : ContinuousOn (fun w => (o z.1).windowTerm N p.q p.b w -
    z.2.1.chartTerm p z.1.1 ((localCoord (z.2.1.inv z.1.1) ∘ (o z.1).f) w)) (points N.middle.inside)

set_option maxHeartbeats 4000000 in
/-- The edge half of `fromExit` is measurable on a measurable set of good data. -/
theorem measurable_edge_on {N : Nest} {p : Seed}
    {o : ℝ × PlaneRay → Opening} {S : Set ((ℝ × PlaneRay) × ExitPair U)} {Gc : Curve × ℂ → Sph}
    (hinv : Measurable fun q : (ℝ × PlaneRay) × ℂ => (o q.1).inv q.2)
    {κ : (ℝ × PlaneRay) × ExitPair U → ℝ≥0} (hκ : Measurable fun z : S => κ z.1)
    (hgood : ∀ z ∈ S, CapGood Gc N p o κ z) :
    Measurable fun z : S => (o z.1.1).toEdge N (z.1.2.1.inward z.1.1.1) := by
  have hin : Measurable fun z : S => z.1.2.1.inward z.1.1.1 :=
    N20_0.measurable_inward_of_cont (measurable_snd.fst.comp measurable_subtype_coe)
      (fun z => (hgood z.1 z.2).cont) (measurable_fst.fst.comp measurable_subtype_coe)
  have hW : Measurable fun z : S => (z.1.2.1.inward z.1.1.1).W := N20_1R.measurable_W.comp hin
  have hκ' : Measurable fun z : S => (o z.1.1).exitClock N (z.1.2.1.inward z.1.1.1) := by
    have h : (fun z : S => (o z.1.1).exitClock N (z.1.2.1.inward z.1.1.1)) =
        fun z : S => κ z.1 := funext fun z => (hgood z.1 z.2).clock.symm
    rw [h]
    exact hκ
  have hinv' : Measurable fun q : S × ℂ => (o q.1.1.1).inv q.2 :=
    hinv.comp ((measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      measurable_snd)
  exact EdgeRead.measurable_toEdge (S := S) (o := fun z => o z.1)
    (r := fun z => z.2.1.inward z.1.1) hW hκ' hinv' fun z hz =>
      ⟨(hgood z hz).contW, (hgood z hz).genTo, (hgood z hz).tipCont, (hgood z hz).avoid⟩

set_option maxHeartbeats 4000000 in
/-- The field half of `fromExit` is measurable on a measurable set of good data. -/
theorem measurable_field_on {N : Nest} {p : Seed}
    {o : ℝ × PlaneRay → Opening} {S : Set ((ℝ × PlaneRay) × ExitPair U)} (hS : MeasurableSet S)
    {Gc : Curve × ℂ → Sph} (hGcm : Measurable Gc)
    (hOf : ∀ w ∈ points N.middle.inside, Measurable fun x => (o x).f w)
    (hOw : ∀ w ∈ points N.middle.inside, Measurable fun x => (o x).windowTerm N p.q p.b w)
    {κ : (ℝ × PlaneRay) × ExitPair U → ℝ≥0} (hgood : ∀ z ∈ S, CapGood Gc N p o κ z) :
    Measurable fun z : S => ((o z.1.1).fromExit N p z.1.1.1 z.1.2).2 := by
  have heq : (fun z : S => ((o z.1.1).fromExit N p z.1.1.1 z.1.2).2) = fun z : S =>
      pullAdd N.middle.inside
        (CapRead.capChart Gc (o z.1.1) (N22_1.prefixRead (z.1.1.1, z.1.2.1)))
        (CapRead.capTerm Gc (o z.1.1) N p (N22_1.prefixRead (z.1.1.1, z.1.2.1))) z.1.2.2 := by
    funext z
    have hz := hgood z.1 z.2
    exact (CapRead.capRead_eq_fromExit hz.atTip hz.chart p _ hz.im N hz.away z.1.2.2).symm
  rw [heq]
  by_cases hne : S.Nonempty
  · obtain ⟨ω0, hω0⟩ := hne
    have hfst : Measurable (Prod.fst : (ℝ × PlaneRay) × ExitPair U → ℝ × PlaneRay) :=
      measurable_fst
    have hm := FieldRead.measurable_capField (W := N.middle.inside) (U := U) hS hω0 hGcm
      (C := fun z : (ℝ × PlaneRay) × ExitPair U => N22_1.prefixRead (z.1.1, z.2.1))
      (N22_1.measurable_prefixRead.comp (measurable_fst.fst.prodMk measurable_snd.fst))
      (O := fun z => o z.1)
      (fun w hw => by
        have h := (hOf w hw).fun_comp hfst
        exact h)
      (fun w hw => by
        have h := (hOw w hw).fun_comp hfst
        exact h)
      (fun z hz => (hgood z hz).diff.congr
        (FieldRead.capChart_eqOn (hgood z hz).chart _ (hgood z hz).im N (hgood z hz).away))
      (fun z hz => (hgood z hz).inj.congr
        (FieldRead.capChart_eqOn (hgood z hz).chart _ (hgood z hz).im N (hgood z hz).away).symm)
      (fun z hz => (hgood z hz).maps.congr
        (FieldRead.capChart_eqOn (hgood z hz).chart _ (hgood z hz).im N (hgood z hz).away).symm)
      (fun z hz => (hgood z hz).term.congr
        (FieldRead.capTerm_eqOn (hgood z hz).atTip (hgood z hz).chart p _ (hgood z hz).im N
          (hgood z hz).away))
    have hψ : Measurable fun z : S => (z.1.2.2, z) :=
      (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)).prodMk measurable_id
    have hm2 := hm.fun_comp hψ
    exact hm2
  · haveI : Subsingleton S := ⟨fun a _ => (hne ⟨a.1, a.2⟩).elim⟩
    exact Subsingleton.measurable

/-- **`fromExit` is measurable on a measurable set of good data.** -/
theorem measurable_fromExit_on {N : Nest} {p : Seed}
    {o : ℝ × PlaneRay → Opening} {S : Set ((ℝ × PlaneRay) × ExitPair U)} (hS : MeasurableSet S)
    {Gc : Curve × ℂ → Sph} (hGcm : Measurable Gc)
    (hOf : ∀ w ∈ points N.middle.inside, Measurable fun x => (o x).f w)
    (hOw : ∀ w ∈ points N.middle.inside, Measurable fun x => (o x).windowTerm N p.q p.b w)
    (hinv : Measurable fun q : (ℝ × PlaneRay) × ℂ => (o q.1).inv q.2)
    {κ : (ℝ × PlaneRay) × ExitPair U → ℝ≥0} (hκ : Measurable fun z : S => κ z.1)
    (hgood : ∀ z ∈ S, CapGood Gc N p o κ z) :
    Measurable fun z : S => (o z.1.1).fromExit N p z.1.1.1 z.1.2 :=
  Measurable.prodMk (f := fun z : S => ((o z.1.1).fromExit N p z.1.1.1 z.1.2).1)
    (measurable_edge_on hinv hκ hgood) (measurable_field_on hS hGcm hOf hOw hgood)

/-- **`hφ` of `ray_cap_step_on` from the a.s. cap conditions.** -/
theorem aemeasurable_readOn {L : Measure ((ℝ × PlaneRay) × ExitPair U)}
    {A : Set (ℝ × PlaneRay)} (hA : MeasurableSet A) {o : ℝ × PlaneRay → Opening} {N : Nest}
    {p : Seed} (c0 : Curve × Fld N.middle.inside)
    {Gc : Curve × ℂ → Sph} (hGcm : Measurable Gc)
    (hOf : ∀ w ∈ points N.middle.inside, Measurable fun x => (o x).f w)
    (hOw : ∀ w ∈ points N.middle.inside, Measurable fun x => (o x).windowTerm N p.q p.b w)
    (hinv : Measurable fun q : (ℝ × PlaneRay) × ℂ => (o q.1).inv q.2)
    {κ : (ℝ × PlaneRay) × ExitPair U → ℝ≥0} (hκ : Measurable κ)
    (hP : ∀ᵐ z ∂L, z.1 ∈ A → CapGood Gc N p o κ z) :
    AEMeasurable (fun z => readOn A o N p c0 z.1 z.2) L :=
  aemeasurable_readOn_of_ae hA c0 hP fun _ hS hSP =>
    measurable_fromExit_on hS hGcm hOf hOw hinv (hκ.comp measurable_subtype_coe) hSP

end ReadOnAE

end IGBlueprint.Lib.N27_1
