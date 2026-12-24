import IGBlueprint.Lib.N78_MucCha

/-!
# Node 78.1: `ChamberAna`

`cb_meas`: the Borel clauses are an event. **`chamberAna`**: the values read in the chambers form a projection of a Borel set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical
open QuantumZipper (H)
open IGBlueprint.E3 (HeldPath)
open IGBlueprint.Lib.N79_1FedBev (all_pos all_le)
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Pth Lk Rd Ze Lgp lgp_std lk_meas read_ana)
open IGBlueprint.Lib.N78_Mhg

namespace IGBlueprint.Lib.N78_Muc

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

section Meas

variable {Ω : Type} [MeasurableSpace Ω]

theorem rp_meas {f : Ω → Maps} (hf : Measurable f) {G : Ω → Cf} (hG : Measurable G) : MeasurableSet {ω | Rp (f ω) (G ω)} := by
  have hc : Continuous fun z : HO => (⟨pt z.1, half_pt z.2⟩ : HP) := (Piece.GACross.continuous_pt.comp continuous_subtype_val).subtype_mk _
  exact all_le (fun ω => ((f ω).continuous.comp hc).dist (Piece.GACross.continuous_pt.comp (G ω).continuous))
    fun z => (at_m hf _).dist (Piece.GACross.continuous_pt.measurable.comp (cev hG z))

theorem ox_meas {m : Ω → ℝ} (hm : Measurable m) {f : Ω → Maps} (hf : Measurable f) : MeasurableSet {ω | Ox (m ω) (f ω)} := edge_meas hm (at_m hf o1)

theorem ww_meas (p : PairParameters) (s : Bool) {I : Ω → AnnularCut} (hI : Measurable I) {f : Ω → Maps} (hf : Measurable f) {y : Ω → Side → ℝ} (hy : Measurable y)
    {v : Ω → Word} (hv : Measurable v) : Measurable fun ω => ww p s (I ω) (f ω) (y ω) (v ω) :=
  Measurable.ite (ox_meas (Piece.measurable_gs.comp hI) hf) hv (wd_meas p s hI (at_m hf o0) hy)

theorem hoval {ζ : Ω → HO} (h : Measurable ζ) : Measurable fun ω => (ζ ω).1 := measurable_subtype_coe.comp h

theorem cb_meas (p : PairParameters) (s : Bool) {I : Ω → AnnularCut} (hI : Measurable I) {A : Ω → Curve} (hA : Measurable A) {x : Ω → ℂ} (hx : Measurable x)
    {r : Ω → ℝ} (hr : Measurable r) {c : Ω → Vc} (hc : Measurable c) : Measurable fun ω => Cb p s (I ω) (A ω) (x ω) (r ω) (c ω) := by
  have hm : Measurable fun ω => (I ω).modulus := Piece.measurable_gs.comp hI
  have hb : Measurable fun ω => (c ω).1.1.1 := hc.fst.fst.fst
  have hf : Measurable fun ω => (c ω).1.1.2.1 := hc.fst.fst.snd.fst
  have hy : Measurable fun ω => (c ω).1.1.2.2 := hc.fst.fst.snd.snd
  have hv : Measurable fun ω => (c ω).1.2.1.1 := hc.fst.snd.fst.fst
  have hxs : Measurable fun ω => (c ω).1.2.1.2 := hc.fst.snd.fst.snd
  have hL : Measurable fun ω => (c ω).1.2.2.1 := hc.fst.snd.snd.fst
  have hG : Measurable fun ω => (c ω).2.1.1 := hc.snd.fst.fst
  have hT : Measurable fun ω => (c ω).2.1.2 := hc.snd.fst.snd
  have hζ : Measurable fun ω => (c ω).2.2 := hc.snd.snd
  have hGz := cev2 hG hζ
  have a1 := ms (lk_meas hb.fst.fst hA)
  have a2 := ms (bas_meas hI hb.fst.fst hb.snd.fst hb.snd.snd)
  have a3 := ms (chb_m hI hA hb s hf)
  have a4 := ms (fre_meas hf)
  have a5 := ptc_meas s hI hb.snd.fst hb.snd.snd hf hy
  have a6 := ms (ox_meas hm hf)
  have a7 := ms (trc_meas p s hI hb.fst.snd hxs hf (wd_meas p s hI (at_m hf o0) hy) hv)
  have a8 := ms (N78_Mug.tight_meas hv)
  have a9 := ms (rp_meas hf hG)
  have b1 := ms (measurableSet_eq_fun (value_meas.comp (rl_meas hL hm hGz)) hx)
  have b2 := ms (measurableSet_eq_fun hr ((((mean_meas p.q (ww_meas p s hI hf hy hv) (hoval hζ) fun ω => (c ω).2.2.2).add ((cev2 hT hζ).const_mul (chi p.q))).sub_const
    (if s then p.d else 0)).add ((edx_meas hb.fst.snd hm hGz).const_mul (AnnularCut.γ p))))
  exact (a1.and (.imp measurable_const a2)).and ((a3.and (a4.and a5)).and ((a6.imp (a7.and a8)).and (a9.and (b1.and b2))))

end Meas

theorem side_std : StandardBorelSpace (Side → ℝ) := by
  have : Countable Side := Function.Injective.countable (β := Bool) (f := fun s => match s with | .left => false | .right => true)
    fun a b h => by cases a <;> cases b <;> simp_all
  infer_instance

theorem vc_std : StandardBorelSpace Vc := by
  have i4 : CompleteSpace Sph := complete_of_compact
  have i5 : StandardBorelSpace Maps := inferInstance
  have i6 : StandardBorelSpace Pth := inferInstance
  have j1 : StandardBorelSpace Edg := edg_std
  have j2 := side_std
  have j3 := lgp_std
  have j4 : StandardBorelSpace Piece.PhiC := inferInstance
  have j5 := cf_std
  have j6 := cr_std
  have j7 : StandardBorelSpace HO := inferInstance
  have j8 : StandardBorelSpace Bc := inferInstance
  have j9 : StandardBorelSpace (Word × (ℕ → ℝ)) := inferInstance
  have k1 : StandardBorelSpace (Bc × (Maps × (Side → ℝ))) := inferInstance
  have k2 : StandardBorelSpace ((Word × (ℕ → ℝ)) × (Lgp × Piece.PhiC)) := inferInstance
  have k3 : StandardBorelSpace ((Cf × Cr) × HO) := inferInstance
  exact inferInstance

/-- **The values read in the chambers form a projection of a Borel set.** -/
theorem chamberAna (p : PairParameters) : ChamberAna p := by
  intro s
  have i := vc_std
  have hI : Measurable fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vc => w.1.1.1.1 := measurable_fst.fst.fst.fst
  have hA : Measurable fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vc => w.1.1.1.2 := measurable_fst.fst.fst.snd
  have hx : Measurable fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vc => w.1.1.2 := measurable_fst.fst.snd
  have hr : Measurable fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vc => w.1.2 := measurable_fst.snd
  have hc : Measurable fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vc => w.2 := measurable_snd
  have hb : Measurable fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vc => w.2.1.1.1 := hc.fst.fst.fst
  have hbk := bk_meas s hI hA hb.snd.fst hb.snd.snd
  have h1 := (rdg_ana marked_an).comp (f := fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vc => (w.1.1.1.1, w.2.1.1.1.1.2)) (hI.prodMk hb.fst.snd)
  have h2 := (read_ana marked_an).comp (f := fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vc => (w.1.1.1.1, w.2.1.2.2.1, w.2.1.2.2.2))
    (hI.prodMk (hc.fst.snd.snd.fst.prodMk hc.fst.snd.snd.snd))
  have h3 := (held_ana s).comp (f := fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vc => w.1.1.1) measurable_fst.fst.fst
  have h4 := Ana.of_meas (cb_meas p s hI hA hx hr hc)
  have h5 := turn_ana (Piece.measurable_gs.comp hI) hbk.fst hbk.snd hc.fst.fst.snd.fst hc.snd.fst.fst hc.snd.fst.snd
  have h6 : Ana fun w : (((AnnularCut × Curve) × ℂ) × ℝ) × Vc => (w.1.1.1.1.marked ∧ HeldPath w.1.1.1.1 w.1.1.1.2 s) ∧ Cv p s w.1.1.1.1 w.1.1.1.2 w.1.1.2 w.1.2 w.2 :=
    (((h1.and h2).and h3).and (h4.and h5)).congr fun w =>
      ⟨fun ⟨⟨⟨⟨a, b⟩, _, d, e⟩, _, g⟩, k, l⟩ => ⟨⟨a, g⟩, b, ⟨d, e⟩, k, l⟩, fun ⟨⟨a, g⟩, b, ⟨d, e⟩, k, l⟩ => ⟨⟨⟨⟨a, b⟩, a, d, e⟩, a.2.2.2.1, g⟩, k, l⟩⟩
  refine h6.ex.congr fun z => ?_
  constructor
  · rintro ⟨c, ⟨a, b⟩, h⟩; exact ⟨a, b, of_cv a b h⟩
  · rintro ⟨a, b, h⟩
    obtain ⟨c, hc⟩ := cv_of a b h
    exact ⟨c, ⟨a, b⟩, hc⟩

end IGBlueprint.Lib.N78_Muc
