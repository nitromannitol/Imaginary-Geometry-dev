import IGBlueprint.Lib.N11_4ShfThn
import IGBlueprint.Lib.N11_4ShkKer

/-! # Node 11.4: `WholeStep`

`ana_rests`: the paths of the cursors of a pass are an analytic set. `ae_code`: almost every chord is the picture of the path of a nice code.
**`wholeStep`: almost every stroke is a whole one of the pass**, on an analytic set of pairs. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Pt Env Ready Stroke BorelPt pick strokeLaw)
open IGBlueprint.Lib.N11_4Sdg (Cht sd runs_st ana_goodV)
open IGBlueprint.Lib.N7_3Fin (Cst pth measurable_pth)
open IGBlueprint.Lib.N11_4Sgc (Reach runs_iff ana_reach)
open IGBlueprint.Lib.N8_1Fin (bk bk_congr fill_bk st imgB measurable_imgB)
open IGBlueprint.Lib.N11_4Rgd (meas_bk)
open IGBlueprint.Lib.N11_4Sdp (goodV)
open IGBlueprint.Lib.N11_4Sch (Fam LiveAt Rests Whole fam_bed ana_union)
open IGBlueprint.Lib.N78_Kme (Cod dcd standard_cod meas_dcd)
open IGBlueprint.Lib.N11_4Shk (Cnd Path meas_cnd exists_cut stroke_iff)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel standard_cod

local notation "I" => unitInterval

/-- **The paths of the cursors of a pass are an analytic set.** -/
theorem ana_rests {k : ℝ} (hk : ordinary k) (t : Side) {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {V : Set Y} {w : Y → Wall} {φ : Y → SphereMap}
    {f : Y × Sph → Sph} (hV : Ana V) (mw : Measurable w) (mf : Measurable f)
    (H : ∀ v ∈ V, (w v).valid ∧ Cht (φ v) ∧ EqOn (φ v) (fun p => f (v, p)) (closure half)) :
    Ana {q : Y × Curve | q.1 ∈ V ∧ ∃ c, N11_4Sdg.Runs k t (w q.1) c ∧ strokePath (φ q.1) c = q.2} := by
  have mfb : Measurable fun y : Y => bk fun p => f (y, p) := meas_bk fun p _ => mf.comp (measurable_id.prodMk measurable_const)
  let P := (Y × Curve) × Cst
  have my : Measurable fun x : P => x.1.1 := measurable_fst.fst
  have ms : Measurable fun x : P => x.2 := measurable_snd
  have a0 : Ana {x : P | (w x.1.1, x.2) ∈ Reach k t} := (ana_reach k t).preimage ((mw.comp my).prodMk ms)
  have a2 : MeasurableSet {x : P | x.1.2 = imgB (bk fun p => f (x.1.1, p), x.2.1)} :=
    measurableSet_eq_fun measurable_fst.snd (measurable_imgB.comp ((mfb.comp my).prodMk ms.fst))
  convert ((hV.preimage my).inter (a0.inter a2.ana)).proj using 1
  have key : ∀ v ∈ V, ∀ c, N11_4Sdg.Runs k t (w v) c → strokePath (φ v) c = imgB (bk fun p => f (v, p), (st c).1) := fun v hv c hc => by
    obtain ⟨h, hS⟩ := runs_st hk (H v hv).1 hc
    obtain ⟨U, hU, -⟩ := (H v hv).2.1.ext
    rw [← bk_congr (H v hv).2.2, show imgB (bk (φ v), (st c).1) = _ from ite_eq_left (show (st c).1.trace ⊆ closure half from hS.trav.walk.sub)]
    exact N17_2Chart.map_congr hS.trav.walk.sub (fill_bk hU.2).symm
  ext ⟨v, R⟩
  constructor
  · rintro ⟨hv, c, hc, e⟩
    exact ⟨st c, hv, (runs_iff hk (H v hv).1 _).1 ⟨c, hc, rfl⟩, (show R = strokePath (φ v) c from e.symm).trans (key v hv c hc)⟩
  · rintro ⟨s, hv, h1, h2⟩
    have hv : v ∈ V := hv
    obtain ⟨c, hc, rfl⟩ := (runs_iff hk (H v hv).1 s).2 h1
    exact ⟨hv, c, hc, (key v hv c hc).trans h2.symm⟩

/-- **Almost every chord is the picture of the path of a nice code.** -/
theorem ae_code {k : ℝ} (hk : ordinary k) {d : ChordData} (hd : d.good) : ∀ᵐ c ∂d.law k, ∃ a : Cod, N11_4Rfc.Nice d.w a ∧ (dcd a).path.map d.f = c := by
  have h := N11_4Rfc.ae_nice_path hk hd.1
  have : IsProbabilityMeasure (chordal k d.w) := StageLaw.isProbabilityMeasure_chordal hk.1 hd.1.1
  show ∀ᵐ c ∂(chordal k d.w).map (fun c : Curve => c.map d.f), _
  have hm : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) := by
    refine ⟨fun c => imgB (bk d.f, c), measurable_imgB.comp measurable_prodMk_left, ?_⟩
    filter_upwards [N11_3Fin.ae_trace_half hk hd.1] with c h
    exact ((ite_eq_left h).trans (N17_2Chart.map_congr h (fill_bk hd.2.1.2))).symm
  filter_upwards [N11_1Rep.rd_fib hm h] with c hc
  obtain ⟨_, ⟨a, h1, h8, rfl⟩, h3⟩ := hc
  obtain ⟨h4, h5⟩ := N11_4Rfc.nice_cod hd.1.1 h1 h8
  exact ⟨_, h4, by rw [h5]; exact h3⟩

theorem img_code {d : ChordData} (hd : d.good) {a : Cod} (h : N11_4Rfc.Nice d.w a) {f : Sph → Sph} (hf : EqOn d.f f (closure half)) :
    imgB (bk f, pth (dcd a)) = (dcd a).path.map d.f := by
  have h0 : pth (dcd a) = (dcd a).path := (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h.fine.traced.generated)).symm
  rw [h0]
  have h1 : (dcd a).path.trace ⊆ closure half := N4_1.trace_path_subset h.fine.traced.generated
  rw [← bk_congr hf, show imgB (bk d.f, (dcd a).path) = _ from ite_eq_left h1]
  exact N17_2Chart.map_congr h1 (fill_bk hd.2.1.2)

/-- **What holds for the strokes with which almost every chord begins holds for almost every stroke.** -/
theorem ae_stroke {A : Scheme} {Φ : Strand A} {Dm : ℝ} {z : Pt} {N₀ : ℕ} {B₀ : ℝ} (T : N11_4Sch.Site Φ Dm) (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle)
    {q : Curve → Prop} (hq : ∀ᵐ x ∂z.d.law Φ.k, ∀ t ∈ I, Stroke Φ z (x.part 0 t) → q (x.part 0 t)) : ∀ᵐ σ ∂strokeLaw Φ z, q σ := by
  obtain ⟨D, g, mD, mg, hD, hg⟩ := exists_cut (Z := Unit) T (c := fun _ => ((z.x, z.y), (z.u, z.m))) measurable_const
  have mg' : Measurable fun x : Curve => g ((), x) := mg.comp measurable_prodMk_left
  have : IsProbabilityMeasure (chordal Φ.k z.d.w) := StageLaw.isProbabilityMeasure_chordal T.hk.1 h.good.1.1
  have : IsFiniteMeasure (z.d.law Φ.k) := inferInstanceAs (IsFiniteMeasure ((chordal Φ.k z.d.w).map fun c : Curve => c.map z.d.f))
  have hP := N11_4Shk.ae_path T.hk h.good
  have key : ∀ᵐ x ∂z.d.law Φ.k, ∀ σ, Stroke Φ z σ → σ.Prefix x → g ((), x) = σ := by
    filter_upwards [hP] with x hx σ hσ hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact hg ((), x) t ht ((stroke_iff T h hi hx ht).1 hσ)
  have mE : MeasurableSet (Prod.mk () ⁻¹' D) := measurable_prodMk_left mD
  have e1 : (Prod.mk () ⁻¹' D : Set Curve) =ᵐ[z.d.law Φ.k] {x | ∃ σ, Stroke Φ z σ ∧ σ.Prefix x} := by
    filter_upwards [hP] with x hx
    refine propext ((hD ((), x)).trans ⟨?_, ?_⟩)
    · rintro ⟨t, ht, h1⟩; exact ⟨_, (stroke_iff T h hi hx ht).2 h1, t, ht, rfl⟩
    · rintro ⟨_, h1, t, ht, rfl⟩; exact ⟨t, ht, (stroke_iff T h hi hx ht).1 h1⟩
  have h2 : ∀ᵐ x ∂(z.d.law Φ.k).restrict {x | ∃ σ, Stroke Φ z σ ∧ σ.Prefix x}, ∃ σ, Stroke Φ z σ ∧ σ.Prefix x := by
    rw [← Measure.restrict_congr_set e1]
    filter_upwards [ae_restrict_mem mE, ae_restrict_of_ae e1] with x h3 h4
    exact h4.mp h3
  have e2 : strokeLaw Φ z = ((z.d.law Φ.k).restrict {x | ∃ σ, Stroke Φ z σ ∧ σ.Prefix x}).map fun x => g ((), x) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_of_ae key, h2] with x hx h3
    have e3 : pick Φ z x = h3.choose := dite_eq_left h3
    exact e3.trans (hx _ h3.choose_spec.1 h3.choose_spec.2).symm
  rw [e2]
  refine (N11_1Rep.rd_fib mg'.aemeasurable (q := fun x => q (g ((), x))) ?_).mono fun σ hσ => by
    obtain ⟨x, h6, rfl⟩ := hσ; exact h6
  filter_upwards [ae_restrict_of_ae key, h2, ae_restrict_of_ae hq] with x hx h3 h6
  obtain ⟨_, hσ, t, ht, rfl⟩ := h3
  rw [hx _ hσ ⟨t, ht, rfl⟩]
  exact h6 t ht hσ

section
variable {A : Scheme} (Φ : Strand A) (G : Set (Curve × Curve)) (w : View → Wall) (φ : View → SphereMap)

/-- The paths of the cursors of the passes. -/
def restS : Set (View × Curve) := {p | p.1 ∈ goodV Φ G ∧ ∃ c, N11_4Sdg.Runs Φ.k (sd Φ) (w p.1) c ∧ strokePath (φ p.1) c = p.2}

/-- The strokes which end at a gate or are whole ones of the pass. -/
def endS : Set ((Env × Curve) × Curve) := {q | q.2.finish ∈ Φ.V Φ.b} ∪
  {q | (q.1.1.1, way q.1.1.2 (q.1.2.join q.2)) ∈ restS Φ G w φ}

/-- The beginnings of the chords with the conditions of a stroke, in terms of the code of the stage and the time. -/
def cutS (V : Set (Env × Curve)) (c : Env × Curve → N11_4Shk.Cvs) (W : Env × Curve → Word) (F : (Env × Curve) × Sph → Sph) :
    Set (((Env × Curve) × Curve) × (Cod × ℝ)) := {p | p.1.1 ∈ V ∧ p.1 ∈ endS Φ G w φ ∧ N11_4Rfc.Nice (W p.1.1) p.2.1 ∧
      p.1.2 = (imgB (bk fun x => F (p.1.1, x), pth (dcd p.2.1))).part 0 p.2.2 ∧
      Cnd Φ (c p.1.1).1.1 (c p.1.1).1.2 (c p.1.1).2.1 (c p.1.1).2.2 p.1.2 ∧ p.2.2 ∈ I}

variable {Φ G w φ} {Dm : ℝ} {n : ℕ} {B : ℝ} {f : View × Sph → Sph}

theorem ana_restS (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) : Ana (restS Φ G w φ) :=
  ana_rests T.hk (sd Φ) (ana_goodV T.geo X.ana) X.mw X.mf (fam_bed X)

theorem meas_aft : Measurable fun q : (Env × Curve) × Curve => (q.1.1.1, way q.1.1.2 (q.1.2.join q.2)) := by
  have mj : Measurable fun q : (Env × Curve) × Curve => q.1.2.join q.2 := CurveMeas.measurable_join.comp (measurable_fst.snd.prodMk measurable_snd)
  have m1 : Measurable fun q : (Env × Curve) × Curve => (q.1.1, q.1.2.join q.2) := measurable_fst.fst.prodMk mj
  exact measurable_fst.fst.fst.prodMk (N11_4Sgs.meas_way.comp m1)

theorem meas_gate (T : N11_4Sch.Site Φ Dm) : MeasurableSet {q : (Env × Curve) × Curve | q.2.finish ∈ Φ.V Φ.b} := by
  have mV : MeasurableSet (Φ.V Φ.b) := (T.geo.V_closed _).measurableSet
  have m1 : Measurable fun q : (Env × Curve) × Curve => q.2.finish := N1_1.measurable_finish.comp measurable_snd
  exact m1 mV

theorem ana_endS (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) : Ana (endS Φ G w φ) :=
  ana_union (meas_gate T).ana ((ana_restS T X).preimage meas_aft)

theorem ana_cutS (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) {V : Set (Env × Curve)} (hV : Ana V) {c : Env × Curve → N11_4Shk.Cvs}
    {W : Env × Curve → Word} {F : (Env × Curve) × Sph → Sph} (mc : Measurable c) (mW : Measurable W) (mF : Measurable F) : Ana (cutS Φ G w φ V c W F) := by
  let P := ((Env × Curve) × Curve) × (Cod × ℝ)
  have m1 : Measurable fun p : P => p.1.1 := measurable_fst.fst
  have ma : Measurable fun p : P => p.2.1 := measurable_snd.fst
  have mb : Measurable fun x : Env × Curve => bk fun p => F (x, p) := meas_bk fun p _ => mF.comp (measurable_id.prodMk measurable_const)
  have mp : Measurable fun p : P => pth (dcd p.2.1) := (measurable_pth.comp meas_dcd).comp ma
  have a1 : MeasurableSet {p : P | N11_4Rfc.Nice (W p.1.1) p.2.1} := ((mW.comp m1).prodMk ma) N11_4Rfc.meas_nice
  have a2 : MeasurableSet {p : P | p.1.2 = (imgB (bk fun x => F (p.1.1, x), pth (dcd p.2.1))).part 0 p.2.2} :=
    measurableSet_eq_fun measurable_fst.snd (N11_4Sdy.meas_part₀ (measurable_imgB.comp ((mb.comp m1).prodMk mp)) measurable_snd.snd)
  have a3 : MeasurableSet {p : P | Cnd Φ (c p.1.1).1.1 (c p.1.1).1.2 (c p.1.1).2.1 (c p.1.1).2.2 p.1.2} :=
    ((mc.comp m1).prodMk measurable_fst.snd) (meas_cnd T)
  have a4 : MeasurableSet {p : P | p.2.2 ∈ I} := measurable_snd.snd measurableSet_Icc
  have m0 : Measurable fun p : P => p.1 := measurable_fst
  exact (hV.preimage m1).inter (((ana_endS T X).preimage m0).inter (a1.inter (a2.inter (a3.inter a4))).ana)

end

/-- **Almost every stroke is a whole one of the pass.** -/
theorem wholeStep : N11_4Sch.WholeStep := by
  intro A Φ Dm T n B G w φ f X N₀ B₀ V S hV hS hr
  obtain ⟨c, mc, hc⟩ := hS.curves
  obtain ⟨W, mW, hW⟩ := hS.word
  obtain ⟨F, mF, hF⟩ := hS.chart
  refine ⟨{q | ∃ p, (q, p) ∈ cutS Φ G w φ V c W F}, (ana_cutS T X hV mc mW mF).proj, ?_, fun z hz => ?_⟩
  · rintro ⟨z, σ⟩ ⟨⟨a, r⟩, hz, hE, h1, h2, h3, h4⟩
    have hz : z ∈ V := hz
    obtain ⟨hq, L, h⟩ := hr z hz
    have h1 : N11_4Rfc.Nice (S z).d.w a := (hW z hz).symm ▸ h1
    have h2 : σ = (imgB (bk fun x => F (z, x), pth (dcd a))).part 0 r := h2
    have h3 : Cnd Φ (c z).1.1 (c z).1.2 (c z).2.1 (c z).2.2 σ := h3
    rw [img_code h.good h1 (hF z hz)] at h2
    rw [← hc z hz, h2] at h3
    have hs : Stroke Φ (S z) σ := h2 ▸ (stroke_iff T h (live_idle L) ⟨_, h1.fine, rfl⟩ h4).2 h3
    refine ⟨hz, hs, ⟨?_, fun hb => ?_⟩⟩
    · rcases hE with h5 | h5
      · exact Or.inl h5
      · exact Or.inr h5.2
    · obtain ⟨-, -, eu, em⟩ := L.env
      have h6 := L.thin hb
      rw [← eu, ← em] at h6 ⊢
      exact stroke_thin T h (live_idle L) hs h6
  · obtain ⟨hq, L, h⟩ := hr z hz
    refine ae_stroke T h (live_idle L) (q := fun σ => (z, σ) ∈ {q | ∃ p, (q, p) ∈ cutS Φ G w φ V c W F}) ?_
    filter_upwards [ae_rest T X hq L h, ae_code T.hk h.good] with x h6 h7 t ht hσ
    obtain ⟨a, h8, rfl⟩ := h7
    refine ⟨(a, t), hz, ?_, (hW z hz) ▸ h8, ?_, ?_, ht⟩
    · rcases h6 t ht hσ with h9 | h9
      · exact Or.inl h9
      · exact Or.inr ⟨hq, h9⟩
    · show _ = (imgB (bk fun x => F (z, x), pth (dcd a))).part 0 t
      rw [img_code h.good h8 (hF z hz)]
    · show Cnd Φ (c z).1.1 (c z).1.2 (c z).2.1 (c z).2.2 _
      rw [← hc z hz]
      exact (stroke_iff T h (live_idle L) ⟨_, h8.fine, rfl⟩ ht).1 hσ

end IGBlueprint.Lib.N11_4Shf
