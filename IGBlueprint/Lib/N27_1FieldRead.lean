import IGBlueprint.Lib.N27_1CapRead
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N24_5RayCore

/-! Node 27.1 (board draft, igc-c2): **the cap field of `fromExit` is measurable in its data.**

The field half of `o.fromExit N p s (e, h)` is a pull-add of `h` through the plane chart at the
stop, `localCoord (e.inv s) ∘ o.f`. `CapRead.capRead_eq_fromExit` writes it through a measurable
chart read `Gc` of the prefix curve. Here:

* `prefixChart_eq`: Lib's measurable prefix curve `N22_1.prefixRead (s, e)` is a valid prefix
  state (`PrefixState.inv_prefixTo`), so a prefix chart read `Gc` as given by
  `exists_prefix_chart_read` reads `e.inv s` from it;
* `fromExit_field_eq`: for generated `e`, the field of `fromExit` is the cap read of the prefix
  curve `prefixRead (s, e)`;
* `capChart_eqOn`, `capTerm_eqOn`: on the middle cap the reads are the plane chart and term, so
  chart conditions transfer between the two forms;
* `measurable_capField`: the cap read is jointly measurable in the field and in a parameter `ω`
  carrying a measurable prefix curve and an opening with pointwise measurable map and window term.
  The chart hypotheses of Lib `N29_2.measurable_pullAdd_chartFamily` are asked only on a
  measurable set `S` of parameters; off `S` the parameter is moved to a fixed point of `S`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace FieldRead

/-- The chart read hypothesis of `exists_prefix_chart_read`. -/
def PrefixChartRead (Gc : Curve × ℂ → Sph) : Prop :=
  ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
    c.run 0 = pt 0 → ∀ z ∈ closure D, Gc (c, z) = e.inv s (pt z)

theorem exists_prefixChartRead : ∃ Gc : Curve × ℂ → Sph, Measurable Gc ∧ PrefixChartRead Gc :=
  exists_prefix_chart_read

theorem prefixRegular_of_generated {e : PlaneRay} (hg : e.generated) (hc : e ∈ N20_0.planeCont) :
    e ∈ N22_1.PrefixRegular :=
  N22_1.prefixRegular_of_cont hc (hg 0).1

/-- **The prefix curve reads the plane chart.** -/
theorem prefixChart_eq {Gc : Curve × ℂ → Sph} (hGc : PrefixChartRead Gc) {e : PlaneRay}
    (hg : e.generated) (he : e ∈ N22_1.PrefixRegular) (s : ℝ) :
    ∀ z ∈ closure D, Gc (N22_1.prefixRead (s, e), z) = e.inv s (pt z) := by
  rw [N22_1.prefixRead_eq he s]
  have h := PrefixState.inv_read (PrefixState.inv_prefixTo hg s)
  exact hGc e hg s _ h.1 h.2

/-- **The field of `fromExit` is the cap read of the prefix curve.** -/
theorem fromExit_field_eq {Gc : Curve × ℂ → Sph} (hGc : PrefixChartRead Gc) {e : PlaneRay}
    (hg : e.generated) (he : e ∈ N22_1.PrefixRegular) (s : ℝ) (p : Seed) (o : Opening)
    (hz : 0 < o.z.im) (N : Nest) (hW : ∀ z ∈ points N.middle.inside, 0 < z.im ∧ z ≠ o.z)
    {U : Window} (h : Fld U) :
    (o.fromExit N p s (e, h)).2 =
      pullAdd N.middle.inside (CapRead.capChart Gc o (N22_1.prefixRead (s, e)))
        (CapRead.capTerm Gc o N p (N22_1.prefixRead (s, e))) h :=
  (CapRead.capRead_eq_fromExit (N24_5Ray.atTip_of_generated hg s).1 (prefixChart_eq hGc hg he s)
    p o hz N hW h).symm

/-- On the middle cap, the cap chart read is the plane chart through the opening. -/
theorem capChart_eqOn {Gc : Curve × ℂ → Sph} {e : PlaneRay} {s : ℝ} {c : Curve}
    (hc : ∀ z ∈ closure D, Gc (c, z) = e.inv s (pt z)) (o : Opening) (hz : 0 < o.z.im)
    (N : Nest) (hW : ∀ z ∈ points N.middle.inside, 0 < z.im ∧ z ≠ o.z) :
    EqOn (CapRead.capChart Gc o c) (localCoord (e.inv s) ∘ o.f) (points N.middle.inside) := by
  intro w hw
  exact chartRd_eq hc (OpeningLift.f_mem_puncDisc o hz (hW w hw).1 (hW w hw).2).1

/-- On the middle cap, the cap term read is the `fromExit` term. -/
theorem capTerm_eqOn {Gc : Curve × ℂ → Sph} {e : PlaneRay} {s : ℝ} {c : Curve}
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hc : ∀ z ∈ closure D, Gc (c, z) = e.inv s (pt z)) (p : Seed) (o : Opening)
    (hz : 0 < o.z.im) (N : Nest) (hW : ∀ z ∈ points N.middle.inside, 0 < z.im ∧ z ≠ o.z) :
    EqOn (CapRead.capTerm Gc o N p c)
      (fun z => o.windowTerm N p.q p.b z - e.chartTerm p s ((localCoord (e.inv s) ∘ o.f) z))
      (points N.middle.inside) := by
  intro w hw
  have hpd : o.f w ∈ (N21_3.puncDisc : Set ℂ) :=
    OpeningLift.f_mem_puncDisc o hz (hW w hw).1 (hW w hw).2
  show o.windowTerm N p.q p.b w - chartTermRead Gc p c (o.f w) =
    o.windowTerm N p.q p.b w - e.chartTerm p s (N21_3.chart (e.inv s) (o.f w))
  rw [chartTermRead_eq hf hc p hpd]

set_option maxHeartbeats 4000000 in
/-- **The cap read is measurable** in the field and a parameter, the chart conditions holding on
a measurable set `S` of parameters. -/
theorem measurable_capField {Ω : Type} [MeasurableSpace Ω] {S : Set Ω} (hS : MeasurableSet S)
    {ω0 : Ω} (hω0 : ω0 ∈ S) {Gc : Curve × ℂ → Sph} (hGc : Measurable Gc) {C : Ω → Curve}
    (hC : Measurable C) {O : Ω → Opening} {W U : Window}
    (hOf : ∀ z ∈ points W, Measurable fun ω => (O ω).f z) {N : Nest}
    {p : Seed} (hOw : ∀ z ∈ points W, Measurable fun ω => (O ω).windowTerm N p.q p.b z)
    (hd : ∀ ω ∈ S, DifferentiableOn ℂ (CapRead.capChart Gc (O ω) (C ω)) (points W))
    (hi : ∀ ω ∈ S, InjOn (CapRead.capChart Gc (O ω) (C ω)) (points W))
    (hm : ∀ ω ∈ S, MapsTo (CapRead.capChart Gc (O ω) (C ω)) (points W) (points U))
    (hc : ∀ ω ∈ S, ContinuousOn (CapRead.capTerm Gc (O ω) N p (C ω)) (points W)) :
    Measurable fun q : Fld U × S =>
      pullAdd W (CapRead.capChart Gc (O q.2.1) (C q.2.1))
        (CapRead.capTerm Gc (O q.2.1) N p (C q.2.1)) q.1 := by
  classical
  obtain ⟨r, hr, hrS, hrid⟩ : ∃ r : Ω → Ω, Measurable r ∧ (∀ ω, r ω ∈ S) ∧ ∀ ω ∈ S, r ω = ω := by
    refine ⟨S.piecewise id (fun _ => ω0), Measurable.piecewise hS measurable_id measurable_const,
      fun ω => ?_, fun ω h => S.piecewise_eq_of_mem _ _ h⟩
    by_cases h : ω ∈ S
    · rw [S.piecewise_eq_of_mem _ _ h]
      exact h
    · rw [S.piecewise_eq_of_notMem _ _ h]
      exact hω0
  have hF := N29_2.measurable_pullAdd_chartFamily (Ω := Ω) (U := U) (V := W)
    (fun ω => CapRead.capChart Gc (O (r ω)) (C (r ω)))
    (fun ω => CapRead.capTerm Gc (O (r ω)) N p (C (r ω)))
    (fun ω => hd _ (hrS ω)) (fun ω => hi _ (hrS ω)) (fun ω => hm _ (hrS ω))
    (fun z hz => by
      show Measurable fun ω => value (Gc (C (r ω), (O (r ω)).f z))
      have h0 := (hOf z hz).fun_comp hr
      have hc' := hC.fun_comp hr
      have h1 := hGc.fun_comp (hc'.prodMk h0)
      have h2 := N1_1.measurable_value.fun_comp h1
      exact h2)
    (fun ω => hc _ (hrS ω))
    (fun z hz => by
      show Measurable fun ω =>
        (O (r ω)).windowTerm N p.q p.b z - chartTermRead Gc p (C (r ω)) ((O (r ω)).f z)
      have h1 := (hOw z hz).fun_comp hr
      have h0 := (hOf z hz).fun_comp hr
      have hc' := hC.fun_comp hr
      have h2 := (measurable_chartTermRead hGc p).fun_comp (hc'.prodMk h0)
      have h3 := h1.sub h2
      exact h3)
  have hφ : Measurable fun q : Fld U × S => (q.1, (q.2 : Ω)) :=
    measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hcomp0 := hF.fun_comp hφ
  have hcomp : Measurable fun q : Fld U × S =>
      pullAdd W (CapRead.capChart Gc (O (r q.2.1)) (C (r q.2.1)))
        (CapRead.capTerm Gc (O (r q.2.1)) N p (C (r q.2.1))) q.1 := hcomp0
  have heq : (fun q : Fld U × S =>
      pullAdd W (CapRead.capChart Gc (O q.2.1) (C q.2.1))
        (CapRead.capTerm Gc (O q.2.1) N p (C q.2.1)) q.1) =
      fun q : Fld U × S => pullAdd W (CapRead.capChart Gc (O (r q.2.1)) (C (r q.2.1)))
        (CapRead.capTerm Gc (O (r q.2.1)) N p (C (r q.2.1))) q.1 := by
    funext q
    rw [hrid q.2.1 q.2.2]
  rw [heq]
  exact hcomp

end FieldRead

end IGBlueprint.Lib.N27_1
