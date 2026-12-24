import IGBlueprint.Lib.N11_4SchCde

/-! # Node 11.4, the middle of a walk: the environments are analytic

`meas_leg0`: the way along the flank from the start is a Borel function of its length and the view. `ana_env`: `envS` is analytic. `codeStep`: **`CodeStep` holds**. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sch
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Env)
open IGBlueprint.Lib.N11_4Sdg (Cht sd ana_goodV)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk imgB measurable_imgB)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Rgd (meas_bk)
open IGBlueprint.Lib.N11_4Sdj (meas_cross meas_out)
open IGBlueprint.Lib.N11_4Sdp (goodV)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem line_sub (a : ℝ) : (linePiece 0 a).trace ⊆ closure half := by
  let R : RawCurve := ⟨fun s => realPt (0 + s * (a - 0)), OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))⟩
  have e : linePiece 0 a = Curve.ofRaw R := N17_2Chart.ofFun_eq fun u => rfl
  rw [e, N19_2.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  exact N7_3Fin.realPt_mem _

/-- The way along the flank from the start, from the chart in Borel form. -/
theorem leg_img {t : Side} {φ : SphereMap} {g : Sph → Sph} (hφ : ContinuousOn φ (closure half)) (e : EqOn φ g (closure half)) (r : ℝ) :
    leg t φ 0 r = imgB (bk g, linePiece 0 (t.sign * r)) := by
  have h0 := line_sub (t.sign * r)
  rw [N8_1Fin.bk_congr e.symm]
  unfold imgB leg
  rw [ite_eq_left h0, mul_zero]
  exact N17_2Chart.map_congr h0 (fill_bk hφ).symm

/-- The way along the flank from the start, in Borel form. -/
def leg0 (t : Side) {Y : Type} (f : Y × Sph → Sph) (x : Y × ℝ) : Curve := imgB (bk fun p => f (x.1, p), linePiece 0 (t.sign * x.2))

theorem meas_leg0 (t : Side) {Y : Type} [MeasurableSpace Y] {f : Y × Sph → Sph} (mf : Measurable f) : Measurable (leg0 t f) := by
  have mfb : Measurable fun y : Y => bk fun p => f (y, p) := meas_bk fun p _ => mf.comp (measurable_id.prodMk measurable_const)
  exact measurable_imgB.comp ((mfb.comp measurable_fst).prodMk (measurable_linePiece.comp (measurable_snd.const_mul t.sign)))

/-- The first point of the flank in a closed set, from the way to it. -/
theorem first_iff {t : Side} {φ : SphereMap} (hφ : Cht φ) (cφ : ContinuousOn φ (closure half)) {Z : Set Sph} {r : ℝ} (hr : 0 ≤ r)
    (hZ : fp t φ r ∈ Z) : (∀ q, 0 ≤ q → q < r → fp t φ q ∉ Z) ↔ (leg t φ 0 r).trace ∩ Z ⊆ {(leg t φ 0 r).finish} := by
  obtain ⟨-, h2, h3⟩ := leg_facts t cφ 0 r
  rw [h2, h3 hr]
  constructor
  · rintro h _ ⟨⟨q, hq, rfl⟩, hz⟩
    rcases hq.2.lt_or_eq with h1 | rfl
    · exact absurd hz (h q hq.1 h1)
    · rfl
  · intro h q hq hqr hz
    have h1 : fp t φ q = fp t φ r := h ⟨⟨q, ⟨hq, hqr.le⟩, rfl⟩, hz⟩
    have h2 : realPt (t.sign * q) = realPt (t.sign * r) := hφ.inj (N7_3Fin.realPt_mem _) (N7_3Fin.realPt_mem _) h1
    have h3 : t.sign * q = t.sign * r := Complex.ofReal_injective (OnePoint.coe_injective h2)
    have h4 : t.sign ≠ 0 := by cases t <;> norm_num [Side.sign]
    exact hqr.ne (mul_left_cancel₀ h4 h3)

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {n : ℕ} {B : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {f : View × Sph → Sph}

/-- The way along the flank from the start, in Borel form. -/
def legB (Φ : Strand A) (f : View × Sph → Sph) (x : Env × ℝ) : Curve := leg0 (sd Φ) f (x.1.1, x.2)

theorem meas_legB (Φ : Strand A) {f : View × Sph → Sph} (mf : Measurable f) : Measurable (legB Φ f) :=
  (meas_leg0 (sd Φ) mf).comp (f := fun x : Env × ℝ => (x.1.1, x.2)) (measurable_fst.fst.prodMk measurable_snd)

/-- The way from the start ends at its first point at the gate, and the crossing is the one of the environment. -/
def Leads (Φ : Strand A) (y : Env) (r : ℝ) (c : Curve) : Prop := 0 ≤ r ∧ (c.finish ∈ Φ.W Φ.a ∧ c.trace ∩ Φ.W Φ.a ⊆ {c.finish}) ∧ Φ.front c = y.2

theorem meas_leads (T : Site Φ Dm) {c : Env × ℝ → Curve} (mc : Measurable c) : MeasurableSet {x | Leads Φ x.1 x.2 (c x)} := by
  have hW : IsClosed (Φ.W Φ.a) := T.geo.W_closed _
  have a1 : MeasurableSet {x : Env × ℝ | (0 : ℝ) ≤ x.2} := measurableSet_le measurable_const measurable_snd
  have a3 : MeasurableSet {x : Env × ℝ | Φ.front (c x) = x.1.2} :=
    measurableSet_eq_fun (((meas_cross T.geo).prodMk (meas_out T.geo)).comp mc) measurable_fst.snd
  exact a1.inter (((mc (N1_1.measurable_finish hW.measurableSet)).inter (mc (N11_4Sgc.meas_only hW))).inter a3)

theorem leads_iff (X : Fam Φ n B G w φ f) {y : Env} (hv : y.1 ∈ goodV Φ G) (r : ℝ) :
    (0 ≤ r ∧ fp (sd Φ) (φ y.1) r ∈ Φ.W Φ.a ∧ (∀ q, 0 ≤ q → q < r → fp (sd Φ) (φ y.1) q ∉ Φ.W Φ.a) ∧
      Φ.front (leg (sd Φ) (φ y.1) 0 r) = y.2) ↔ Leads Φ y r (legB Φ f (y, r)) := by
  have hc := (X.bed _ hv).1.bed.cht
  have cφ : ContinuousOn (φ y.1) (closure half) := by obtain ⟨V, hV, -⟩ := hc.ext; exact hV.2
  have e : leg (sd Φ) (φ y.1) 0 r = legB Φ f (y, r) := leg_img (t := sd Φ) cφ (X.bed _ hv).2 r
  have e2 := (leg_facts (sd Φ) cφ 0 r).2.1
  rw [← e]
  constructor
  · rintro ⟨hr, b1, b2, b3⟩; exact ⟨hr, ⟨by rw [e2]; exact b1, (first_iff hc cφ hr b1).1 b2⟩, b3⟩
  · rintro ⟨hr, ⟨b1, b2⟩, b3⟩
    rw [e2] at b1
    exact ⟨hr, b1, (first_iff hc cφ hr b1).2 b2, b3⟩

/-- **The environments are analytic.** -/
theorem ana_env (T : Site Φ Dm) (X : Fam Φ n B G w φ f) (aL : Ana (liveS Φ G w φ)) : Ana (envS Φ G w φ) := by
  have aV : Ana {y : Env | y.1 ∈ goodV Φ G} := (ana_goodV T.geo X.ana).preimage measurable_fst
  have mc : Measurable fun y : Env => (y, Curve.const y.2.1.finish) := measurable_id.prodMk (meas_const.comp measurable_snd.fst)
  have aB : Ana {y : Env | (y, Curve.const y.2.1.finish) ∈ liveS Φ G w φ} := aL.preimage mc
  have aF : Ana {y : Env | ∃ r : ℝ, Leads Φ y r (legB Φ f (y, r))} := (meas_leads T (meas_legB Φ X.mf)).ana.proj
  have h := aV.inter ((Ana.imp (N11_4Sde.Boxed Φ.i Φ.a Φ.u) aB).inter (Ana.imp (¬N11_4Sde.Boxed Φ.i Φ.a Φ.u) aF))
  refine (congrArg Ana (Set.ext fun y => ?_)).mpr h
  exact and_congr_right fun hv => and_congr_right fun _ => forall_congr' fun _ => exists_congr fun r => leads_iff X hv r

/-- **`CodeStep`.** -/
theorem codeStep : CodeStep := fun Φ Dm T n B G w φ f X => by
  obtain ⟨aL, hS⟩ := states T X
  exact ⟨aL, ana_env T X aL, hS⟩

end IGBlueprint.Lib.N11_4Sch
