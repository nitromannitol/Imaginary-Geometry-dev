import IGBlueprint.Lib.N11_4SchCnd
import IGBlueprint.Lib.N11_4SchDet
import IGBlueprint.Lib.N11_4SchPar

/-! # Node 11.4, the middle of a walk: the states are Borel

`ana_launch`: the paths of the cursors with a ready word, with word and chart. `frs_valid`: the box of `frs Φ` is valid. `ana_live`: the graph of the states is
analytic. `live_unique`: a path has one state. `states`: **the live points are analytic and the states Borel.** -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sch
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Env Way BorelPt)
open IGBlueprint.Lib.N11_4Sdg (Under Cht sd runs_st under_dom under_good tidy_congr ana_goodV)
open IGBlueprint.Lib.N11_4Sgc (Reach runs_iff ana_reach chS chS_eq tidyData_good meas_tidy codeStepB)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N3_2 (BankMap fillChart)
open IGBlueprint.Lib.N8_1Fin (bk bk_congr fill_bk st imgB measurable_imgB)
open IGBlueprint.Lib.N11_4Rgd (meas_fill meas_bk)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY meas_resX meas_resY)
open Strand (Based)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### The cursors with a ready word -/

section
variable {k : ℝ} {t : Side} {u : Wall} {φ : SphereMap} {P : Curve}

theorem launch_iff (hk : ordinary k) (hu : u.valid) (hφ : Cht φ) (W : Word) (F : BankMap) :
    (∃ c, N11_4Sdg.Runs k t u c ∧ c.w.ready ∧ strokePath φ c = P ∧ W = (tidyData φ c).w ∧ F = bk (tidyData φ c).f) ↔
      ∃ s : Cst, (u, s) ∈ Reach k t ∧ s.2.1.ready ∧ P = imgB (bk φ, s.1) ∧ W = tidy s.2.1 ∧ F = bk (chS φ s).f := by
  obtain ⟨V, hV, -⟩ := hφ.ext
  have key : ∀ {h : HField} {c : Cursor}, St k t u h c → strokePath φ c = imgB (bk φ, (st c).1) ∧ bk (tidyData φ c).f = bk (chS φ (st c)).f :=
    fun {h c} hS => ⟨by
      rw [imgB_eq (show (st c).1.trace ⊆ closure half from hS.trav.walk.sub)]
      exact N17_2Chart.map_congr hS.trav.walk.sub (fill_bk hV.2).symm, bk_congr (chS_eq (φ := φ) hS).2⟩
  constructor
  · rintro ⟨c, hc, hr, rfl, rfl, rfl⟩
    obtain ⟨h, hS⟩ := runs_st hk hu hc
    exact ⟨st c, (runs_iff hk hu _).1 ⟨c, hc, rfl⟩, hr, (key hS).1, rfl, (key hS).2⟩
  · rintro ⟨s, hs, hr, rfl, rfl, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (runs_iff hk hu s).2 hs
    obtain ⟨h, hS⟩ := runs_st hk hu hc
    exact ⟨c, hc, hr, (key hS).1, rfl, (key hS).2.symm⟩

/-- **The paths of the cursors with a ready word**, with word and chart. -/
theorem ana_launch (hk : ordinary k) (t : Side) {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {V : Set Y} {w : Y → Wall} {φ : Y → SphereMap}
    {f : Y × Sph → Sph} (hV : Ana V) (mw : Measurable w) (mf : Measurable f)
    (H : ∀ v ∈ V, (w v).valid ∧ Cht (φ v) ∧ EqOn (φ v) (fun p => f (v, p)) (closure half)) :
    Ana {q : (Y × Curve) × (Word × BankMap) | q.1.1 ∈ V ∧ ∃ c, N11_4Sdg.Runs k t (w q.1.1) c ∧ c.w.ready ∧ strokePath (φ q.1.1) c = q.1.2 ∧
      q.2.1 = (tidyData (φ q.1.1) c).w ∧ q.2.2 = bk (tidyData (φ q.1.1) c).f} := by
  have mfb : Measurable fun y : Y => bk fun p => f (y, p) := meas_bk fun p _ => mf.comp (measurable_id.prodMk measurable_const)
  let P := ((Y × Curve) × (Word × BankMap)) × Cst
  have my : Measurable fun x : P => x.1.1.1 := measurable_fst.fst.fst
  have ms : Measurable fun x : P => x.2 := measurable_snd
  have a0 : Ana {x : P | (w x.1.1.1, x.2) ∈ Reach k t} := (ana_reach k t).preimage ((mw.comp my).prodMk ms)
  have a1 : MeasurableSet {x : P | x.2.2.1.ready} := ms.snd.fst N7_3Fin.measurableSet_rdy
  have a2 : MeasurableSet {x : P | x.1.1.2 = imgB (bk fun p => f (x.1.1.1, p), x.2.1)} :=
    measurableSet_eq_fun measurable_fst.fst.snd (measurable_imgB.comp ((mfb.comp my).prodMk ms.fst))
  have a3 : MeasurableSet {x : P | x.1.2.1 = tidy x.2.2.1} := measurableSet_eq_fun measurable_fst.snd.fst (meas_tidy.comp ms.snd.fst)
  have mg : Measurable fun x : P => bk fun p => f (x.1.1.1, fillChart x.2.2.2 p) :=
    meas_bk (f := fun z : P × Sph => f (z.1.1.1.1, fillChart z.1.2.2.2 z.2)) fun p _ =>
      mf.comp (my.prodMk (meas_fill.comp (ms.snd.snd.prodMk measurable_const)))
  have a4 : MeasurableSet {x : P | x.1.2.2 = bk fun p => f (x.1.1.1, fillChart x.2.2.2 p)} := measurableSet_eq_fun measurable_fst.snd.snd mg
  convert ((hV.preimage my).inter (a0.inter (a1.inter (a2.inter (a3.inter a4))).ana)).proj using 1
  have e2 : ∀ v ∈ V, ∀ s : Cst, (w v, s) ∈ Reach k t → bk (chS (φ v) s).f = bk fun p => f (v, fillChart s.2.2 p) := fun v hv s hs => by
    obtain ⟨c, hc, rfl⟩ := (runs_iff hk (H v hv).1 s).2 hs
    obtain ⟨h, hS⟩ := runs_st hk (H v hv).1 hc
    refine bk_congr fun p hp => (H v hv).2.2 ?_
    show fillChart (bk c.chart) p ∈ closure half
    rw [fill_bk hS.trav.emb.cont hp]; exact hS.trav.emb.maps hp
  ext ⟨⟨v, R⟩, W, F⟩
  constructor
  · rintro ⟨hv, hq⟩
    have hv : v ∈ V := hv
    obtain ⟨s, h1, h2, h3, h4, h5⟩ := (launch_iff hk (H v hv).1 (H v hv).2.1 W F).1 hq
    have e3 : bk (φ v) = bk fun p => f (v, p) := bk_congr (H v hv).2.2
    exact ⟨s, hv, h1, h2, by show R = imgB (bk fun p => f (v, p), s.1); rw [← e3]; exact h3, h4, h5.trans (e2 v hv s h1)⟩
  · rintro ⟨s, hv, h1, h2, h3, h4, h5⟩
    have hv : v ∈ V := hv
    have e3 : bk (φ v) = bk fun p => f (v, p) := bk_congr (H v hv).2.2
    have h3 : R = imgB (bk fun p => f (v, p), s.1) := h3
    exact ⟨hv, (launch_iff hk (H v hv).1 (H v hv).2.1 W F).2 ⟨s, h1, h2, by rw [e3]; exact h3, h4, h5.trans (e2 v hv s h1).symm⟩⟩

end

/-! ### The box of `frs Φ` -/

theorem shBox_valid {B : EndBox} (hB : B.valid) : (shBox B).valid := by
  have m : ∀ z ∈ EndBox.frame, (⟨2 + z.re/2, z.im⟩ : ℂ) ∈ EndBox.frame := fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    exact ⟨⟨by show (-4 : ℝ) ≤ 2 + z.re/2; linarith, by show 2 + z.re/2 ≤ (5 : ℝ); linarith⟩, h3⟩
  have c : Continuous fun z : ℂ => (⟨2 + z.re/2, z.im⟩ : ℂ) := by
    have : (fun z : ℂ => (⟨2 + z.re/2, z.im⟩ : ℂ)) = fun z : ℂ => ((2 + z.re/2 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
      funext z; exact Complex.ext (by simp) (by simp)
    rw [this]; fun_prop
  refine ⟨hB.1.comp c.continuousOn m, fun z hz z' hz' h => ?_, ?_⟩
  · have h1 := hB.2.1 (m z hz) (m z' hz') h
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    change 2 + z.re/2 = 2 + z'.re/2 at h2
    exact Complex.ext (by linarith) h3
  · rintro _ ⟨z, hz, rfl⟩
    exact hB.2.2 ⟨_, m z hz, rfl⟩

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ}

theorem frs_valid (T : Site Φ Dm) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) : (frs Φ).F₁.F.box.valid :=
  shBox_valid (T.base₀.ok.models.edgeBox Φ.J₀.h Φ.s (N11_4Sgs.wall₀ T.base₀ hb)).valid.1

/-! ### The states -/

variable {n : ℕ} {B : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {f : View × Sph → Sph}

/-- **A path has one state.** -/
theorem live_unique (T : Site Φ Dm) (X : Fam Φ n B G w φ f) {q : Env × Curve} (hq : q.1.1 ∈ goodV Φ G) {z z' : Pt} (h : LiveAt Φ w φ q z)
    (h' : LiveAt Φ w φ q z') : z'.d.w = z.d.w ∧ EqOn z'.d.f z.d.f (closure half) := by
  have hw := (X.bed _ hq).1.bed.valid
  have hφ := (X.bed _ hq).1.bed.cht
  rcases h.mode with ⟨-, hb, hm, c, y, b, H⟩ | ⟨-, hn, -, c, hc, hr, e, ed⟩ <;> rcases h'.mode with ⟨-, hb', hm', c', y', b', H'⟩ | ⟨-, hn', -, c', hc', hr', e', ed'⟩
  · exact under_dom (Φ := frs Φ) N11_4Sgd.detStep T.hk hw hφ H H'
  · exact absurd ⟨hb, hm⟩ hn'
  · exact absurd ⟨hb', hm'⟩ hn
  · obtain ⟨a1, a2⟩ := launch_det T.hk hw hφ hc' hr' hc hr (e'.trans e.symm)
    rw [ed, ed']
    exact tidy_congr a1 a2

/-- The chart of a state is continuous. -/
theorem live_cont (T : Site Φ Dm) (X : Fam Φ n B G w φ f) {q : Env × Curve} (hq : q.1.1 ∈ goodV Φ G) {z : Pt} (h : LiveAt Φ w φ q z) :
    z.d.good := by
  have hw := (X.bed _ hq).1.bed.valid
  have hφ := (X.bed _ hq).1.bed.cht
  rcases h.mode with ⟨-, hb, hm, c, y, b, H⟩ | ⟨-, hn, -, c, hc, hr, e, ed⟩
  · exact under_good (Φ := frs Φ) H
  · obtain ⟨g, hS⟩ := runs_st T.hk hw hc
    rw [ed]; exact tidyData_good T.hk hS hr hφ

variable (Φ G w φ) in
/-- The graph of the states: word and chart. -/
def liveG : Set ((Env × Curve) × (Word × BankMap)) := {o | o.1.1.1 ∈ goodV Φ G ∧ ∃ z, LiveAt Φ w φ o.1 z ∧ o.2.1 = z.d.w ∧ o.2.2 = bk z.d.f}

theorem fam_bed (X : Fam Φ n B G w φ f) : ∀ v ∈ goodV Φ G, (w v).valid ∧ Cht (φ v) ∧ EqOn (φ v) (fun p => f (v, p)) (closure half) := fun v hv =>
  ⟨(X.bed v hv).1.bed.valid, (X.bed v hv).1.bed.cht, (X.bed v hv).2⟩

/-- What `codeStepB` says of the first strokes. -/
def freshG (Φ : Strand A) (V : Set View) (w : View → Wall) (φ : View → SphereMap) : Set ((View × Curve) × (Word × BankMap)) :=
  {q | q.1.1 ∈ V ∧ ∃ c z b d, Under (sd Φ) (w q.1.1) (φ q.1.1) (frs Φ) q.1.2 c z b d ∧ q.2.1 = d.w ∧ q.2.2 = bk d.f}

/-- What `ana_launch` says of the later strokes. -/
def launchG (Φ : Strand A) (V : Set View) (w : View → Wall) (φ : View → SphereMap) : Set ((View × Curve) × (Word × BankMap)) :=
  {q | q.1.1 ∈ V ∧ ∃ c, N11_4Sdg.Runs Φ.k (sd Φ) (w q.1.1) c ∧ c.w.ready ∧ strokePath (φ q.1.1) c = q.1.2 ∧
      q.2.1 = (tidyData (φ q.1.1) c).w ∧ q.2.2 = bk (tidyData (φ q.1.1) c).f}

theorem ana_freshG (T : Site Φ Dm) (X : Fam Φ n B G w φ f) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) : Ana (freshG Φ (goodV Φ G) w φ) :=
  codeStepB (frs Φ) T.hk (frs_valid T hb) (sd Φ) View (goodV Φ G) w φ f (ana_goodV T.geo X.ana) X.mw X.mf (fam_bed X)

theorem ana_launchG (T : Site Φ Dm) (X : Fam Φ n B G w φ f) : Ana (launchG Φ (goodV Φ G) w φ) :=
  ana_launch T.hk (sd Φ) (ana_goodV T.geo X.ana) X.mw X.mf (fam_bed X)

/-- The view, the path from the beginning, and word and chart. -/
def big (o : (Env × Curve) × (Word × BankMap)) : (View × Curve) × (Word × BankMap) := ((o.1.1.1, way o.1.1.2 o.1.2), o.2)

theorem meas_big : Measurable big :=
  (measurable_fst.fst.fst.prodMk (N11_4Sgs.meas_way.comp measurable_fst)).prodMk measurable_snd

/-- The path is the point on the box. -/
def pointS (Φ : Strand A) : Set (Env × Curve) := {q | N11_4Sde.Boxed Φ.i Φ.a Φ.u ∧ q.2 = Curve.const q.1.2.1.finish}

/-- The conditions on the path which are common to all strokes. -/
def commS (Φ : Strand A) : Set (Env × Curve) := {q | Way Φ (resX q.1.1) (resY Φ.i q.1.1) q.1.2 q.2} ∩ {q | q.2.start = q.1.2.1.finish ∧
    (N11_4Sde.Boxed Φ.i Φ.a Φ.u → N11_4Sdj.ThinAt Φ.a (Φ.h Φ.a - 40 * Φ.L) (way q.1.2 q.2))}

theorem live_iff (o : (Env × Curve) × (Word × BankMap)) : o ∈ liveG Φ G w φ ↔ o.1 ∈ commS Φ ∧
    ((o.1 ∉ pointS Φ ∧ Far Φ (resY Φ.i o.1.1.1) o.1.1.2 o.1.2 ∧ big o ∈ launchG Φ (goodV Φ G) w φ) ∨
      (o.1 ∈ pointS Φ ∧ big o ∈ freshG Φ (goodV Φ G) w φ)) := by
  obtain ⟨q, W, F⟩ := o
  constructor
  · rintro ⟨hv, z, L, e1, e2⟩
    refine ⟨⟨L.way, L.link, L.thin⟩, ?_⟩
    rcases L.mode with ⟨-, hb, hm, c, y, b, U⟩ | ⟨-, hn, hf, c, hc, hr, e, ed⟩
    · exact Or.inr ⟨⟨hb, hm⟩, hv, c, y, b, z.d, U, e1, e2⟩
    · exact Or.inl ⟨hn, hf, hv, c, hc, hr, e, (show z.d = tidyData (φ q.1.1) c from ed) ▸ e1, (show z.d = tidyData (φ q.1.1) c from ed) ▸ e2⟩
  · rintro ⟨⟨h1, h2, h3⟩, ⟨hn, hf, hv, c, hc, hr, e, e1, e2⟩ | ⟨⟨hb, hm⟩, hv, c, y, b, d, U, e1, e2⟩⟩
    · exact ⟨hv, ⟨_, _, .launch, _, _, _⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, h1, h2, h3, Or.inr ⟨rfl, hn, hf, c, hc, hr, e, rfl⟩⟩, e1, e2⟩
    · exact ⟨hv, ⟨_, _, .fresh, _, _, _⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, h1, h2, h3, Or.inl ⟨rfl, hb, hm, c, y, b, U⟩⟩, e1, e2⟩

theorem ana_live (T : Site Φ Dm) (X : Fam Φ n B G w φ f) : Ana (liveG Φ G w φ) := by
  let Q := (Env × Curve) × (Word × BankMap)
  have m1 : Measurable fun o : Q => o.1 := measurable_fst
  have mW : MeasurableSet (commS Φ) := (meas_wayS T).inter meas_linkS
  have mP : MeasurableSet (pointS Φ) := meas_pointS _
  have a1 : Ana {o : Q | o.1 ∉ pointS Φ ∧ Far Φ (resY Φ.i o.1.1.1) o.1.1.2 o.1.2 ∧ big o ∈ launchG Φ (goodV Φ G) w φ} :=
    (m1 mP.compl).ana.inter (((ana_far T).preimage m1).inter ((ana_launchG T X).preimage meas_big))
  have a2 : Ana {o : Q | o.1 ∈ pointS Φ ∧ big o ∈ freshG Φ (goodV Φ G) w φ} := by
    by_cases hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u
    · exact (m1 mP).ana.inter ((ana_freshG T X hb).preimage meas_big)
    · refine (congrArg Ana ?_).mpr (MeasurableSet.empty (α := Q)).ana
      exact eq_empty_iff_forall_notMem.2 fun o h => hb h.1.1
  exact (congrArg Ana (Set.ext live_iff)).mpr ((m1 mW).ana.inter (ana_union a1 a2))

/-- **The live points are analytic, and the states are Borel.** -/
theorem states (T : Site Φ Dm) (X : Fam Φ n B G w φ f) : Ana (liveS Φ G w φ) ∧
    ∃ S : Env × Curve → Pt, (∀ q ∈ liveS Φ G w φ, LiveAt Φ w φ q (S q)) ∧ BorelPt (liveS Φ G w φ) S := by
  have aG := ana_live T X
  have aL : Ana (liveS Φ G w φ) := by
    convert aG.proj using 1
    ext q
    exact ⟨fun ⟨h, z, L⟩ => ⟨(z.d.w, bk z.d.f), h, z, L, rfl, rfl⟩, fun ⟨_, h, z, L, _, _⟩ => ⟨h, z, L⟩⟩
  refine ⟨aL, ?_⟩
  let S : Env × Curve → Pt := fun q => if h : q ∈ liveS Φ G w φ then h.2.choose else ⟨q.2, q.2, .idle, q.1.2, q.2, default⟩
  have hS : ∀ q ∈ liveS Φ G w φ, LiveAt Φ w φ q (S q) := fun q hq => by
    show LiveAt Φ w φ q (dite _ _ _)
    rw [dite_eq_left hq]; exact hq.2.choose_spec
  let o : liveS Φ G w φ → Word × BankMap := fun x => ((S x).d.w, bk (S x).d.f)
  have mo : Measurable o := by
    refine N11_4Rfc.meas_graph aL (R := {p : liveS Φ G w φ × (Word × BankMap) | (p.1.1, p.2) ∈ liveG Φ G w φ})
      (aG.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)) fun x p => ⟨?_, ?_⟩
    · rintro ⟨hv, z, L, e1, e2⟩
      obtain ⟨a1, a2⟩ := live_unique T X hv (hS _ x.2) L
      exact Prod.ext (e1.trans a1) (e2.trans (bk_congr a2))
    · rintro rfl
      exact ⟨x.2.1, _, hS _ x.2, rfl, rfl⟩
  obtain ⟨O, mO, hO⟩ : ∃ O : Env × Curve → Word × BankMap, Measurable O ∧ o = O ∘ Subtype.val := Measurable.exists_eq_measurable_comp mo
  have h1 : ∀ x (hx : x ∈ liveS Φ G w φ), O x = o ⟨x, hx⟩ := fun x hx => (congrFun hO ⟨x, hx⟩).symm
  refine ⟨S, hS, ⟨fun q => ((resX q.1.1, resY Φ.i q.1.1), (q.1.2, q.2)), ?_, fun q hq => ?_⟩, ⟨fun q => (O q).1, mO.fst, fun q hq => ?_⟩,
    ⟨fun p => fillChart (O p.1).2 p.2, meas_fill.comp ((mO.snd.comp measurable_fst).prodMk measurable_snd), fun q hq p hp => ?_⟩⟩
  · exact ((meas_resX.comp measurable_fst.fst).prodMk ((meas_resY Φ.i).comp measurable_fst.fst)).prodMk (measurable_fst.snd.prodMk measurable_snd)
  · obtain ⟨a, b, c, d⟩ := (hS q hq).env
    exact Prod.ext (Prod.ext a b) (Prod.ext c d)
  · show _ = (O q).1
    rw [h1 q hq]
  · show _ = fillChart (O q).2 p
    rw [h1 q hq]
    exact (fill_bk (live_cont T X hq.1 (hS q hq)).2.1.2 hp).symm

end IGBlueprint.Lib.N11_4Sch
