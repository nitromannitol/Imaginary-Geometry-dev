import IGBlueprint.Lib.N11_4SchCnd
import IGBlueprint.Lib.N11_4SqeBeg
import IGBlueprint.Lib.N11_4RfcLus

/-! # Node 11.4, the rule of a walk: properties of the path which are seen in the reference

`sep`: a Borel property of environment and path which on the environments of an analytic set depends only on the reference is there given by a Borel set of references
and paths (separation of analytic sets). `meas_keep`, `meas_over`: the properties `Keep` and `Over` are Borel. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdj (Geo meas_path meas_cross meas_out meas_arc Before)
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Ref Env see Over Sofar)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY meas_resX meas_resY)
open IGBlueprint.Lib.N11_4Sgs (meas_way)

theorem sep {Z S C : Type} [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace C] [StandardBorelSpace Z] [StandardBorelSpace S] [StandardBorelSpace C]
    {s : Z → S} (hs : Measurable s) {E : Set Z} (hE : Ana E) {P Q : Set (Z × C)} (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (tr : ∀ y ∈ E, ∀ y' ∈ E, s y = s y' → ∀ m, (y, m) ∈ P → (y', m) ∈ Q → (y', m) ∈ P) :
    ∃ F : Set (S × C), MeasurableSet F ∧ ∀ y ∈ E, ∀ m, (y, m) ∈ Q → ((s y, m) ∈ F ↔ (y, m) ∈ P) := by
  let _ := upgradeStandardBorel (S × C)
  have key : ∀ R : Set (Z × C), MeasurableSet R → Ana {q : S × C | ∃ z : Z, (z ∈ E ∧ s z = q.1) ∧ (z, q.2) ∈ R} := fun R hR => by
    refine Ana.proj (S := {t : (S × C) × Z | (t.2 ∈ E ∧ s t.2 = t.1.1) ∧ (t.2, t.1.2) ∈ R}) ?_
    have h1 : MeasurableSet {t : (S × C) × Z | s t.2 = t.1.1} := measurableSet_eq_fun (hs.comp measurable_snd) measurable_fst.fst
    exact ((hE.preimage measurable_snd).inter h1.ana).inter ((measurable_snd.prodMk measurable_fst.snd) hR).ana
  obtain ⟨F, h1, h2, h3⟩ := (key P hP).analyticSet.measurablySeparable (key (Q \ P) (hQ.diff hP)).analyticSet (disjoint_left.2 (by
    rintro ⟨q, m⟩ ⟨y, ⟨a, b⟩, c⟩ ⟨y', ⟨a', b'⟩, c', d'⟩
    exact d' (tr y a y' a' (b.trans b'.symm) m c c')))
  refine ⟨F, h3, fun y hy m hq => ⟨fun h => ?_, fun h => h1 ⟨y, ⟨hy, rfl⟩, h⟩⟩⟩
  by_contra hn
  exact disjoint_left.1 h2 ⟨y, ⟨hy, rfl⟩, hq, hn⟩ h

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ}

theorem meas_keep (T : N11_4Sch.Site Φ Dm) : MeasurableSet {q : Env × Curve | Keep Φ (resY Φ.i q.1.1) q.1.2 q.2} := by
  have h1 : MeasurableSet {q : Env × Curve | q.2.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b} :=
    ((N1_1.measurable_finish.comp measurable_snd) (((N12_2Fin.near_open _ _).union (N12_2Fin.near_open _ _)).measurableSet)).compl
  have h2 : MeasurableSet {q : Env × Curve | Disjoint q.2.trace (core Φ Φ.b)} := measurable_snd (N11_4Sch.meas_off (N12_2Fin.near_open _ _))
  have h3 : MeasurableSet {q : Env × Curve | Sofar Φ (resY Φ.i q.1.1) q.1.2 q.2} :=
    ((((meas_resY Φ.i).comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd) (N11_4Sqe.meas_sofar T.geo T.base₀)
  refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mp ((meas_pointS (N11_4Sde.Boxed Φ.i Φ.a Φ.u)).union ((h1.inter h2).inter h3))
  exact or_congr Iff.rfl ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.fin, h.off⟩, h.sofar⟩⟩

/-- `Over`, with the clause that the flank is simple. -/
theorem meas_over (T : N11_4Sch.Site Φ Dm) : MeasurableSet {q : Env × Curve | (Φ.i = false → (resY Φ.i q.1.1).Simple) ∧ Over Φ (resY Φ.i q.1.1) q.1.2 q.2} := by
  have mw : Measurable fun q : Env × Curve => way q.1.2 q.2 := meas_way
  have h1 := mw N4_5I.measurableSet_simple
  have h2 : MeasurableSet {q : Env × Curve | (Φ.i = false → (resY Φ.i q.1.1).Simple) ∧ Φ.Mid (resY Φ.i q.1.1) (way q.1.2 q.2)} :=
    (((meas_resY Φ.i).comp measurable_fst.fst).prodMk mw) (N11_4Sqe.meas_mid T.geo T.base₀ T.base₁)
  have h3 : MeasurableSet {q : Env × Curve | Φ.front (way q.1.2 q.2) = q.1.2} :=
    measurableSet_eq_fun (((meas_cross T.geo).prodMk (meas_out T.geo)).comp mw) measurable_fst.snd
  have h4 : MeasurableSet {q : Env × Curve | Φ.arc (way q.1.2 q.2) = q.2} := measurableSet_eq_fun ((meas_arc T.geo).comp mw) measurable_snd
  refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mp (h1.inter (h2.inter (h3.inter h4)))
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨b.1, a, b.2, c, d⟩, fun ⟨a, b, c, d, e⟩ => ⟨b, ⟨a, c⟩, d, e⟩⟩

end IGBlueprint.Lib.N11_4Shg
