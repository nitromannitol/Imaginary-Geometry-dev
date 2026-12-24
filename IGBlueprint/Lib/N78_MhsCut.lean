import IGBlueprint.Lib.N80_4MapAnalytic

/-!
# Node 78.1: `cutPoint_measurable` of `MeansFlowRoot.lean` of the other group, words unchanged

The proof is the first part of their `Lib/N78_1CutMeas.lean` (`cut_measurable`, commit f9480b81), in a name space of this file. The disc map and the
ring map of a marked cut are coded by one point of a Polish space, and the code is unique, so it is a Borel function of the cut.
-/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mhs

noncomputable section

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- The codes of the cuts: the outer data are simple enough, the stub starts at `0`, and the two maps are those of
the cut. -/
def Codes : Set (AnnularCut × Maps × Code) :=
  {q | q ∈ Gr ∧ q.1 ∈ Simple ∧ q.1.stub.start = pt 0 ∧ CondF q.1 q.2.1 q.2.2}

theorem measurableSet_Codes : MeasurableSet Codes := by
  have mx : Measurable fun q : AnnularCut × Maps × Code => q.1 := measurable_fst
  have mf : Measurable fun q : AnnularCut × Maps × Code => q.2.1 := measurable_snd.fst
  have mk : Measurable fun q : AnnularCut × Maps × Code => q.2.2 := measurable_snd.snd
  have h1 : MeasurableSet {q : AnnularCut × Maps × Code | q.1 ∈ Simple} := mx measurableSet_Simple
  have h2 : MeasurableSet {q : AnnularCut × Maps × Code | q.1.stub.start = pt 0} :=
    measurableSet_eq_fun (measurable_run (measurable_gc.comp mx) measurable_const) measurable_const
  exact measurableSet_Gr.inter (h1.inter (h2.inter (measurableSet_CondF mx mf mk)))

theorem codes_unique {x : AnnularCut} {y y' : Maps × Code} (h : (x, y) ∈ Codes) (h' : (x, y') ∈ Codes) :
    y = y' := by
  obtain ⟨⟨hp, hdk, han⟩, -⟩ := h
  obtain ⟨⟨-, hdk', han'⟩, -⟩ := h'
  have hf : y.1 = y'.1 := diskGood_unique hp hdk hdk'
  change AnnGood gc gs x y.1 y.2 at han
  change AnnGood gc gs x y'.1 y'.2 at han'
  rw [← hf] at han'
  exact Prod.ext hf (annGood_unique han han')

/-- The set of cuts is Borel and the code is a Borel function of the cut. -/
theorem exists_code : ∃ (G : Set AnnularCut) (y : AnnularCut → Maps × Code),
    MeasurableSet G ∧ Measurable y ∧ (∀ x ∈ G, (x, y x) ∈ Codes) ∧ ∀ x z, (x, z) ∈ Codes → x ∈ G := by
  have := maps_standard
  have := code_standard
  have : StandardBorelSpace Codes := measurableSet_Codes.standardBorel
  have hm : Measurable fun q : Codes => q.1.1 := measurable_fst.comp measurable_subtype_coe
  have hinj : Function.Injective fun q : Codes => q.1.1 := by
    rintro ⟨⟨x, y⟩, h⟩ ⟨⟨x', y'⟩, h'⟩ (e : x = x')
    subst e
    obtain rfl := codes_unique h h'
    rfl
  have emb := hm.measurableEmbedding hinj
  have : Nonempty (Maps × Code) :=
    ⟨(ContinuousMap.const _ (pt 0), ContinuousMap.const _ 0)⟩
  obtain ⟨y, hy, hye⟩ := emb.exists_measurable_extend (g := fun q : Codes => q.1.2)
    (measurable_snd.comp measurable_subtype_coe) (fun _ => this)
  refine ⟨range fun q : Codes => q.1.1, y, emb.measurableSet_range, hy, ?_,
    fun x z h => ⟨⟨(x, z), h⟩, rfl⟩⟩
  rintro _ ⟨q, rfl⟩
  have : y q.1.1 = q.1.2 := congrFun hye q
  show (q.1.1, y q.1.1) ∈ Codes
  rw [this]
  exact q.2

theorem code_of_marked {x : AnnularCut} (h : x.marked) : ∃ z, (x, z) ∈ Codes := by
  obtain ⟨hgood, hfill, hfc, hs, hext, htip, hforce, ⟨e, he, hstub, -⟩, hfit⟩ := h
  obtain ⟨f, κ, hG, -, huc, htip', -, hdisj⟩ := ring_forward' x hgood hfill hfc hs hext htip hfit
  have h0 : x.stub.start = pt 0 := by rw [hstub]; exact prefix_start e he _
  exact ⟨(f, κ), hG, ((good_iff x).1 hgood).1, h0,
    (disjoint_iff_far x).1 hdisj, (uc_iff hs).1 huc, htip', hforce⟩

/-- The covering map of a coded cut, read from the code. -/
theorem log_of_code {x : AnnularCut} {f : Maps} {κ : Code} (h : (x, f, κ) ∈ Codes) :
    ∀ w ∈ N79_1Edge.strip x.modulus, x.logPoint w = logCode f κ x.modulus w := by
  obtain ⟨hG, hS, h0, hfar, huck, htip, -⟩ := h
  have hG' := hG
  obtain ⟨hp, hdk, han⟩ := hG'
  change pole ∈ cut ga gb x at hp
  change DiskGood ga gb x f at hdk
  change AnnGood gc gs x f κ at han
  have hs : 0 < x.modulus := han.pos
  have hgood : x.outer.good := (good_iff x).2 ⟨hS, chart_of_code x f hp hdk⟩
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf0 : f (clamp 0) = x.stub.start := by rw [h0, hdk.zero]
  have hst : x.stub.start ∈ x.outer.region := by
    show x.stub.start ∈ region ga gb x
    rw [← image_disc hp hdk, ← hf0]
    exact ⟨_, mem_image_of_mem _ h0b, pt_fval hp hdk h0b⟩
  obtain ⟨-, -, -, -, -, -, hmap⟩ := ring_marked_pre x f κ hG hgood hst
    ((disjoint_iff_far x).2 hfar) ((uc_iff hs).2 huck) htip
  exact fun w hw => hmap _ (exp_mem_ann hw)

end

end IGBlueprint.Lib.N78_Mhs

namespace IGBlueprint.E3

/-- The point of the cut at a point of the strip is measurable in both (`Lib.N78_1CutMeas.cut_measurable`). -/
theorem cutPoint_measurable : ∃ Pt : AnnularCut × ℂ → Sph, Measurable Pt ∧
    ∀ I : AnnularCut, I.marked → ∀ t ∈ I.openStrip, Pt (I, t) = I.logPoint t := by
  obtain ⟨G, y, -, hy, hyG, hGy⟩ := Lib.N78_Mhs.exists_code
  have hmy : Measurable fun p : AnnularCut × ℂ => y p.1 := hy.comp measurable_fst
  refine ⟨fun p => Piece.logCode (y p.1).1 (y p.1).2 p.1.modulus p.2,
    Piece.measurable_logCode hmy.fst hmy.snd ((comap_measurable (fun I : AnnularCut => (I.outer,I.stub,I.time,I.modulus,I.driver,I.force))).snd.snd.snd.fst.comp measurable_fst) measurable_snd, fun I hI t ht => ?_⟩
  obtain ⟨z, hz⟩ := Lib.N78_Mhs.code_of_marked hI
  exact (Lib.N78_Mhs.log_of_code (hyG I (hGy I z hz)) t ht).symm

end IGBlueprint.E3
