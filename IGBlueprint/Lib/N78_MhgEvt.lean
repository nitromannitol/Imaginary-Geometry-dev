import IGBlueprint.Lib.N78_MhgScl
import IGBlueprint.Lib.N78_MhgCht
import IGBlueprint.Lib.N78_MhgLaw
import IGBlueprint.Lib.N78_MhgUni
import IGBlueprint.Lib.N79_1LineKernel
import IGBlueprint.Lib.N7_3FinLists
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N42_1FinMWord
import IGBlueprint.Lib.N37_3MC

/-!
# Node 78.1, the graph of the flow law: the clauses about the law are events

`lw_meas`: the law of the last piece is measurable in the code. `given_iff`: the product form of the clause `Given`. `flw_meas`, `rest_meas`,
`free_meas`, `before_meas`: the clauses about the pieces, the last piece, the independence and the order are events. `free_iff`: constants do not change
independence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint.Lib.N79_1FedBev (all_pos all_le run_meas)
open IGBlueprint.Lib.N78_CcdFin (sigma_open ft_meas bt_meas aft_thr)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)

namespace IGBlueprint.Lib.N78_Mhg

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Points of a coded chamber -/

/-- The point `x` is in the chamber of `f`. -/
def InH (f : Maps) (x : Sph) : Prop := ¬ ∀ p : {p : HP // p.1 ∈ half}, 0 < dist (f p.1) x

theorem inH_iff {f : Maps} {x : Sph} : InH f x ↔ x ∈ (ch f).U := by
  unfold InH
  rw [not_forall]
  constructor
  · rintro ⟨p, h⟩
    have e : f p.1 = x := by by_contra hn; exact h (dist_pos.2 hn)
    exact ⟨p.1.1, p.2, (ext_eq f p.1.2).trans e⟩
  · rintro ⟨p, hp, e⟩
    refine ⟨⟨⟨p, subset_closure hp⟩, hp⟩, fun h => dist_pos.1 h ?_⟩
    exact (ext_eq f (subset_closure hp)).symm.trans e

theorem inH_meas {f : Ω → Maps} (hf : Measurable f) {x : Ω → Sph} (hx : Measurable x) : MeasurableSet {ω | InH (f ω) (x ω)} := by
  have s2 : SigmaCompactSpace {p : HP // p.1 ∈ half} := sigma_open half_open
  have h : MeasurableSet {ω | ∀ p : {p : HP // p.1 ∈ half}, 0 < dist (f ω p.1) (x ω)} :=
    all_pos (fun ω => ((f ω).continuous.comp continuous_subtype_val).dist continuous_const) fun p => (at_m hf p.1).dist hx
  exact h.compl

/-- The chart `f` does not reach the point at infinity. -/
def Fre (f : Maps) : Prop := ∀ p : HP, 0 < dist (f p) pole

theorem fre_ne {f : Maps} (h : Fre f) (x : Sph) : ext f x ≠ pole := dist_pos.1 (h _)

theorem fre_meas {f : Ω → Maps} (hf : Measurable f) : MeasurableSet {ω | Fre (f ω)} :=
  all_pos (fun ω => by fun_prop) fun p => (at_m hf p).dist measurable_const

/-! ### The law of the last piece -/

/-- The outer edge with the point at infinity, on the code of the modulus. -/
def edS (m : ℝ) : Set Sph := insert pole (pt '' {z : ℂ | z.re = m})

theorem flp_zz {m : ℝ} {x : Sph} : flp m x ∈ ({x | ¬ ∃ z : ℂ, z.re ≠ 0 ∧ pt z = x} : Set Sph) ↔ x ∈ edS m := by
  by_cases hx : x = pole
  · rw [hx]
    exact iff_of_true (fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e) (mem_insert _ _)
  · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hx
    rw [← hz]
    constructor
    · intro h
      refine mem_insert_of_mem _ ⟨z, ?_, rfl⟩
      by_contra hn
      exact h ⟨(m : ℂ) - z, fun h' => hn (by simp only [Complex.sub_re, Complex.ofReal_re] at h'; show z.re = m; linarith), rfl⟩
    · rintro (h | ⟨w, hw, e⟩) ⟨u, hu, e'⟩
      · exact absurd h (OnePoint.coe_ne_infty z)
      · have e1 : w = z := OnePoint.coe_injective e
        have e2 : u = (m : ℂ) - z := OnePoint.coe_injective e'
        have hw : w.re = m := hw
        exact hu (by rw [e2, ← e1]; simp [hw])

theorem zs_closed : IsClosed ({x | ¬ ∃ z : ℂ, z.re ≠ 0 ∧ pt z = x} : Set Sph) :=
  (OnePoint.isOpenMap_coe _ (isOpen_ne_fun Complex.continuous_re continuous_const)).isClosed_compl

theorem edS_closed (m : ℝ) : IsClosed (edS m) := by
  have : edS m = flp m ⁻¹' {x | ¬ ∃ z : ℂ, z.re ≠ 0 ∧ pt z = x} := by ext x; exact flp_zz.symm
  rw [this]; exact zs_closed.preimage (flp_cont m)

/-- A path up to the outer edge. -/
def thr (m : ℝ) (c : Curve) : Curve := c.part 0 (c.firstTime (edS m))

theorem thr_eq (I : AnnularCut) {c : Curve} (h : pole ∉ c.trace) : c.through I.oneEdge = thr I.modulus c := N79_1Rul.through_edge I h

theorem thr_meas {m : Ω → ℝ} (hm : Measurable m) {c : Ω → Curve} (hc : Measurable c) : Measurable fun ω => thr (m ω) (c ω) := by
  have hne : ({x | ¬ ∃ z : ℂ, z.re ≠ 0 ∧ pt z = x} : Set Sph).Nonempty := ⟨pole, fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e⟩
  have h1 : Measurable fun ω => (c ω).firstTime (edS (m ω)) := by
    refine measurable_of_Iic fun a => ?_
    have e : (fun ω => (c ω).firstTime (edS (m ω))) ⁻¹' Iic a = {_ω | 1 ≤ a} ∪
        {ω | ∀ t : {t : unitInterval // (t : ℝ) ≤ a}, 0 < infDist (flp (m ω) ((c ω).rep t.1)) {x | ¬ ∃ z : ℂ, z.re ≠ 0 ∧ pt z = x}}ᶜ := by
      ext ω
      refine (N37_3.firstTime_le_iff (edS_closed _) (c ω) a).trans (or_congr Iff.rfl ?_)
      simp only [mem_compl_iff, mem_ofPred_eq, not_forall, ← zs_closed.notMem_iff_infDist_pos hne, not_not]
      constructor
      · rintro ⟨t, h, h'⟩; exact ⟨⟨t, h⟩, flp_zz.2 h'⟩
      · rintro ⟨t, h⟩; exact ⟨t.1, t.2, flp_zz.1 h⟩
    rw [e]
    have s1 : CompactSpace {t : unitInterval // (t : ℝ) ≤ a} := isCompact_iff_compactSpace.1 (isClosed_le continuous_subtype_val continuous_const).isCompact
    refine (MeasurableSet.const _).union (all_pos (fun ω => ?_) fun t => ?_).compl
    · exact (continuous_infDist_pt _).comp ((flp_cont _).comp ((c ω).rep.continuous.comp continuous_subtype_val))
    · refine (continuous_infDist_pt _).measurable.comp (flp_meas hm ?_)
      exact (continuous_eval_const (F := RawCurve) t.1).measurable.comp (CurveRepMeasurable.measurable_rep.comp hc)
  exact CurveMeas.measurable_part.comp (hc.prodMk (measurable_const.prodMk h1))

/-- An ordered word in all cases. -/
def ow (w : Word) : Word := open Classical in if w.ordered then w else .bare

theorem ow_ord (w : Word) : (ow w).ordered := by
  unfold ow; split_ifs with h
  · exact h
  · exact N1_3.ordered_bare

theorem ow_eq {w : Word} (h : w.ordered) : ow w = w := ite_eq_left h

theorem ow_meas {w : Ω → Word} (hw : Measurable w) : Measurable fun ω => ow (w ω) := by
  classical
  exact Measurable.ite (N42_1Fin.measurableSet_ordered hw) hw measurable_const

theorem post_meas {f : Ω → Maps} (hf : Measurable f) {c : Ω → Curve} (hc : Measurable c) : Measurable fun ω => (c ω).map (ext (f ω)) :=
  N77_3Fin.image_meas.comp (hf.prodMk hc)

/-- The law of the last piece on codes. -/
def Lw (q m : ℝ) (f : Maps) (w : Word) : Measure Curve := (chordal q (ow w)).map fun c => thr m (c.map (ext f))

theorem lw_prob {q : ℝ} (hq : 0 < q) (m : ℝ) (f : Maps) (w : Word) : IsProbabilityMeasure (Lw q m f w) := by
  have := StageLaw.isProbabilityMeasure_chordal hq (ow_ord w)
  exact (Measure.isProbabilityMeasure_map_iff (thr_meas measurable_const (post_meas measurable_const measurable_id)).aemeasurable).2 inferInstance

theorem lw_meas {q : ℝ} (hq : 0 < q) {m : Ω → ℝ} (hm : Measurable m) {f : Ω → Maps} (hf : Measurable f) {w : Ω → Word} (hw : Measurable w) :
    Measurable fun ω => Lw q (m ω) (f ω) (w ω) := by
  have h1 := N79_1Kernel.measurable_chordal hq (ow_meas hw) fun ω => ow_ord (w ω)
  have h2 : ∀ ω, IsProbabilityMeasure (chordal q (ow (w ω))) := fun ω => StageLaw.isProbabilityMeasure_chordal hq (ow_ord _)
  exact map_meas h1 (g := fun z : Ω × Curve => thr (m z.1) (z.2.map (ext (f z.1)))) (thr_meas (hm.comp measurable_fst) (post_meas (hf.comp measurable_fst) measurable_snd))

theorem lw_eq {q : ℝ} {I : AnnularCut} {f : Maps} (hf : Fre f) {w : Word} (hw : w.ordered) :
    (inChart (ext f) (chordal q w)).map (fun B => B.through I.oneEdge) = Lw q I.modulus f w := by
  have hm : Measurable fun c : Curve => c.map (ext f) := post_meas measurable_const measurable_id
  have h1 : ∀ᵐ B ∂inChart (ext f) (chordal q w), B.through I.oneEdge = thr I.modulus B := by
    have h2 : ∀ᵐ B ∂inChart (ext f) (chordal q w), pole ∉ B.trace := by
      refine (ae_map_iff hm.aemeasurable (in_meas measurable_id measurable_const).compl).2 (Eventually.of_forall fun c => ?_)
      show pole ∉ (c.map (ext f)).trace
      rw [N61_3Fin.map_trace (ext_cont f).continuousOn]
      rintro ⟨x, -, e⟩; exact fre_ne hf x e
    exact h2.mono fun B hB => thr_eq I hB
  rw [Measure.map_congr h1]
  unfold inChart Lw
  have ht : Measurable (thr I.modulus) := thr_meas (c := fun c : Curve => c) measurable_const measurable_id
  rw [Measure.map_map ht hm, ow_eq hw]; rfl

/-! ### The last piece given the past -/

theorem given_iff {ν μ : Measure Curve} [IsProbabilityMeasure ν] {F G : Curve → Curve} (hF : Measurable F) (hG : Measurable G) :
    Given ν F G (fun _ => μ) ↔ IsProbabilityMeasure μ ∧ ν.map (fun B => (F B, G B)) = (ν.map F).prod μ := by
  have hp : IsProbabilityMeasure (ν.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have key : ∀ (S T : Set Curve), MeasurableSet S → MeasurableSet T → ν.map (fun B => (F B, G B)) (S ×ˢ T) = ν {B | F B ∈ S ∧ G B ∈ T} := fun S T hS hT => by
    rw [Measure.map_apply (hF.prodMk hG) (hS.prod hT)]; rfl
  have key' : ∀ (S T : Set Curve), MeasurableSet S → ∫⁻ _ω in F ⁻¹' S, μ T ∂ν = ν.map F S * μ T := fun S T hS => by
    rw [setLIntegral_const, mul_comm, Measure.map_apply hF hS]
  constructor
  · rintro ⟨-, -, -, h1, h2⟩
    obtain ⟨x₀, hμ'⟩ := h1.exists
    have hμ : IsProbabilityMeasure μ := hμ'
    refine ⟨hμ, (Measure.prod_eq fun S T hS hT => ?_).symm⟩
    rw [key S T hS hT, h2 S T hS hT, key' S T hS]
  · rintro ⟨hμ, h⟩
    refine ⟨hF.aemeasurable, hG.aemeasurable, aemeasurable_const, Eventually.of_forall fun _ => hμ, fun S T hS hT => ?_⟩
    rw [← key S T hS hT, h, Measure.prod_prod, key' S T hS]

theorem upto_meas {B : Ω → Curve} (hB : Measurable B) {x : Ω → Sph} (hx : Measurable x) : Measurable fun ω => (B ω).through {x ω} :=
  CurveMeas.measurable_part.comp (hB.prodMk (measurable_const.prodMk (ft_meas hB hx)))

theorem past_meas {B : Ω → Curve} (hB : Measurable B) {x : Ω → Sph} (hx : Measurable x) : Measurable fun ω => (B ω).after ((B ω).through {x ω}) := by
  have h : (fun ω => (B ω).after ((B ω).through {x ω})) = fun ω => N10_9Fin.aft (B ω, (B ω).through {x ω}) := funext fun ω => aft_thr _ _
  rw [h]; exact N10_9Fin.measurable_aft.comp (hB.prodMk (upto_meas hB hx))

/-- The clause of the last piece on codes. -/
def Rst (q m : ℝ) (ν : Measure Curve) (f : Maps) (w : Word) : Prop :=
  ν.map (fun B => (B.through {f o0}, B.after (B.through {f o0}))) = (ν.map fun B => B.through {f o0}).prod (Lw q m f w)

theorem rest_meas {q : ℝ} (hq : 0 < q) {m : Ω → ℝ} (hm : Measurable m) {ν : Ω → Measure Curve} (hν : Measurable ν) [∀ ω, IsProbabilityMeasure (ν ω)]
    {f : Ω → Maps} (hf : Measurable f) {w : Ω → Word} (hw : Measurable w) : MeasurableSet {ω | Rst q (m ω) (ν ω) (f ω) (w ω)} := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hx : Measurable fun z : Ω × Curve => f z.1 o0 := (at_m hf _).comp measurable_fst
  have h1 := map_meas hν ((upto_meas measurable_snd hx).prodMk (past_meas measurable_snd hx))
  have h2 := map_meas hν (upto_meas measurable_snd hx)
  have p0 := fun ω => lw_prob hq (m ω) (f ω) (w ω)
  have p1 : ∀ ω, IsProbabilityMeasure ((ν ω).map fun B => (B.through {f ω o0}, B.after (B.through {f ω o0}))) := fun ω =>
    (Measure.isProbabilityMeasure_map_iff ((upto_meas measurable_id measurable_const).prodMk (past_meas measurable_id measurable_const)).aemeasurable).2 inferInstance
  have p2 : ∀ ω, IsProbabilityMeasure ((ν ω).map fun B => B.through {f ω o0}) := fun ω =>
    (Measure.isProbabilityMeasure_map_iff (upto_meas measurable_id measurable_const).aemeasurable).2 inferInstance
  exact eq_meas h1 (prod_meas h2 (lw_meas hq hm hf hw))

/-! ### The complete chambers -/

theorem flw_meas {q : ℝ} (hq : 0 < q) {ν : Ω → Measure Curve} (hν : Measurable ν) [∀ ω, IsProbabilityMeasure (ν ω)] {f : Ω → Maps} (hf : Measurable f)
    {w : Ω → Word} (hw : Measurable w) {G : Ω × Curve → HField} (hG : Measurable G) :
    MeasurableSet {ω | Flw q (ν ω) (ext (f ω)) (w ω) fun B => G (ω, B)} := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hGs : ∀ ω, Measurable fun B => G (ω, B) := fun ω => hG.comp measurable_prodMk_left
  have p1 : ∀ ω, IsProbabilityMeasure ((ν ω).map fun B => G (ω, B)) := fun ω => (Measure.isProbabilityMeasure_map_iff (hGs ω).aemeasurable).2 inferInstance
  have p2 : ∀ ω, IsProbabilityMeasure ((w ω).field q) := fun ω => N7_3Base.isProbabilityMeasure_word_field hq _
  have h1 := N42_1Fin.measurableSet_ordered hw
  have h2 := eq_meas (η := fun ω => (w ω).field q) (map_meas hν hG) ((N7_3Base.measurable_word_field q hq).comp hw)
  have hj : Measurable fun z : Ω × Curve => jointGraph ((q, w z.1), G z) :=
    N47_2Fin.Wal.jointGraph_spec.1.comp ((measurable_const.prodMk (hw.comp measurable_fst)).prodMk hG)
  have hx : ∀ o : HP, Measurable fun z : Ω × Curve => f z.1 o := fun o => (at_m hf _).comp measurable_fst
  have h3 := sure_meas hν (P := fun z : Ω × Curve => z.2.between (f z.1 o0) (f z.1 o1) = (jointGraph ((q, w z.1), G z)).map (ext (f z.1)))
    (measurableSet_eq_fun (bt_meas measurable_snd (hx o0) (hx o1)) (post_meas (hf.comp measurable_fst) hj))
  refine (h1.inter (h2.inter h3)).congr ?_
  ext ω
  have e0 : ext (f ω) (pt 0) = f ω o0 := ext_eq _ _
  have e1 : ext (f ω) pole = f ω o1 := ext_eq _ _
  show _ ↔ (_ ∧ (_ ∧ _) ∧ _)
  rw [e0, e1]
  exact ⟨fun h => ⟨h.1, ⟨(hGs ω).aemeasurable, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1, h.2.1.2, h.2.2⟩⟩

/-! ### Independence -/

/-- Constants do not change independence. -/
theorem free_iff {ι Z T : Type} [MeasurableSpace Z] [MeasurableSpace T] {ν : Measure Z} [IsProbabilityMeasure ν] (S : ι → Prop) (X : ι → Z → T) (a : T)
    [DecidablePred S] : iIndepFun (fun i z => if S i then X i z else a) ν ↔ iIndepFun (fun i : {i // S i} => X i.1) ν := by
  constructor
  · intro h
    have h1 := h.precomp (g := fun i : {i // S i} => i.1) Subtype.val_injective
    refine (iIndepFun_congr fun i => ?_).1 h1
    exact Eventually.of_forall fun z => ite_eq_left i.2
  · intro h
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
    intro s A hA
    by_cases hc : ∃ i ∈ s, ¬ S i ∧ a ∉ A i
    · obtain ⟨i, hi, hn, ha⟩ := hc
      have e1 : (fun z => if S i then X i z else a) ⁻¹' A i = ∅ := by
        ext z; simp [hn, ha]
      rw [Finset.prod_eq_zero hi (by rw [e1, measure_empty])]
      exact measure_mono_null (iInter₂_subset i hi) (by rw [e1, measure_empty])
    · push Not at hc
      let t : Finset {i // S i} := s.subtype S
      have h1 := h t (sets := fun i => A i.1) fun i hi => hA _ (Finset.mem_subtype.1 hi)
      have e1 : ⋂ i ∈ s, (fun z => if S i then X i z else a) ⁻¹' A i = ⋂ i ∈ t, X i.1 ⁻¹' A i.1 := by
        ext z
        simp only [mem_iInter, mem_preimage]
        constructor
        · intro h i hi
          have := h i.1 (Finset.mem_subtype.1 hi)
          rwa [ite_eq_left i.2] at this
        · intro h i hi
          by_cases hS : S i
          · rw [ite_eq_left hS]; exact h ⟨i, hS⟩ (Finset.mem_subtype.2 hi)
          · rw [ite_eq_right hS]; exact hc i hi hS
      rw [e1, h1]
      have e2 : ∏ i ∈ s, ν ((fun z => if S i then X i z else a) ⁻¹' A i) = ∏ i ∈ s with S i, ν (X i ⁻¹' A i) := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun i hi => ?_
        by_cases hS : S i
        · simp only [ite_eq_left hS]
        · rw [ite_eq_right hS]
          have : (fun z => if S i then X i z else a) ⁻¹' A i = univ := by ext z; simp [hS, hc i hi hS]
          rw [this, measure_univ]
      rw [e2, ← Finset.prod_subtype_eq_prod_filter]

/-! ### The order of the pieces -/

theorem before_meas {ν : Ω → Measure Curve} (hν : Measurable ν) [∀ ω, IsProbabilityMeasure (ν ω)] {f g : Ω → Maps} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | ∀ᵐ B ∂ν ω, (ch (f ω)).prior (ch (g ω)) B ∨ (ch (g ω)).prior (ch (f ω)) B} := by
  have h : ∀ {f : Ω → Maps}, Measurable f → ∀ o : HP, Measurable fun z : Ω × Curve => z.2.firstTime {f z.1 o} := fun hf o =>
    ft_meas measurable_snd ((at_m hf o).comp measurable_fst)
  exact sure_meas hν (P := fun z : Ω × Curve => z.2.firstTime {f z.1 o1} ≤ z.2.firstTime {g z.1 o0} ∨ z.2.firstTime {g z.1 o1} ≤ z.2.firstTime {f z.1 o0})
    ((measurableSet_le (h hf o1) (h hg o0)).union (measurableSet_le (h hg o1) (h hf o0)))

end IGBlueprint.Lib.N78_Mhg
