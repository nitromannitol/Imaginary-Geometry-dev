import IGBlueprint.Lib.N78_MhgEdg
import IGBlueprint.Lib.N78_MhgScl
import IGBlueprint.Lib.N78_MhgCht
import IGBlueprint.Lib.N42_1FinMWord
import IGBlueprint.Lib.N68_1FinEvA
import IGBlueprint.Lib.N79_1RulLevWrd

/-!
# Node 78.1, the graph of the flow law: the terminal word on codes

`Trc`: the clauses `Trm` of the terminal word with a dense sequence of places on the outer edge (`trm_iff`). It is an event (`trc_meas`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open IGBlueprint.Lib.N79_1FedBev (all_pos)
open IGBlueprint.Lib.N78_CcdFin (sigma_open)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq foldK)

namespace IGBlueprint.Lib.N78_Mhg

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {Ω : Type} [MeasurableSpace Ω]

/-- The outer edge: the chart takes the place `x` to it. -/
def On (m : ℝ) (f : Maps) (x : ℝ) : Prop := ext f (realPt x) ≠ pole ∧ (value (ext f (realPt x))).re = m

theorem on_iff {I : AnnularCut} {f : Maps} {x : ℝ} : On I.modulus f x ↔ ext f (realPt x) ∈ I.oneEdge := edge_mem.symm

/-- The vertical axis with the point at infinity. -/
def Zz : Set Sph := (pt '' {z : ℂ | z.re ≠ 0})ᶜ

theorem zz_closed : IsClosed Zz :=
  (OnePoint.isOpenMap_coe _ (isOpen_ne_fun Complex.continuous_re continuous_const)).isClosed_compl

/-- The distance of a point to the outer edge, after the reflection. -/
def eg (m : ℝ) (x : Sph) : ℝ := infDist (flp m x) Zz

theorem eg_cont (m : ℝ) : Continuous (eg m) := (continuous_infDist_pt _).comp (flp_cont m)

theorem eg_meas {m : Ω → ℝ} (hm : Measurable m) {x : Ω → Sph} (hx : Measurable x) : Measurable fun ω => eg (m ω) (x ω) :=
  (continuous_infDist_pt _).measurable.comp (flp_meas hm hx)

theorem eg_pos {m : ℝ} {x : Sph} (hx : x ≠ pole) : 0 < eg m x ↔ ¬ (x ≠ pole ∧ (value x).re = m) := by
  unfold eg
  rw [← zz_closed.notMem_iff_infDist_pos ⟨pole, fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h⟩]
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hx
  rw [← hz]
  unfold Zz
  rw [notMem_compl_iff]
  constructor
  · rintro ⟨w, hw, e⟩ ⟨-, h⟩
    have e : w = (m : ℂ) - z := OnePoint.coe_injective e
    have h : z.re = m := h
    exact hw (by rw [e]; simp [h])
  · intro h
    refine ⟨(m : ℂ) - z, fun h' => h ⟨OnePoint.coe_ne_infty _, ?_⟩, rfl⟩
    show z.re = m
    have h' : ((m : ℂ) - z).re = 0 := h'
    simp only [Complex.sub_re, Complex.ofReal_re] at h'
    linarith

theorem real_cont (f : Maps) : Continuous fun x : ℝ => ext f (realPt x) :=
  (ext_cont f).comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)

theorem real_meas {f : Ω → Maps} (hf : Measurable f) {x : Ω → ℝ} (hx : Measurable x) : Measurable fun ω => ext (f ω) (realPt (x ω)) := by
  have h : Measurable fun z : Maps × ℝ => ext z.1 (realPt z.2) := by
    refine Continuous.measurable ?_
    show Continuous fun z : Maps × ℝ => z.1 (foldK (realPt z.2))
    exact ContinuousEval.continuous_eval.comp (continuous_fst.prodMk
      (N77_3Fin.foldK_cont.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp continuous_snd))))
  exact h.comp (hf.prodMk hx)

/-- The clauses of the terminal word; `x` is a dense sequence of places on the outer edge. -/
def Trc (p : PairParameters) (s : Bool) (I : AnnularCut) (E : Edg) (x : ℕ → ℝ) (f : Maps) (v w : Word) : Prop :=
  w.ready ∧ (∀ σ : Side, ∀ r : ℚ, (0 ≤ r ∧ ¬ On I.modulus f (σ.sign * r)) → w.cum σ r = v.cum σ r) ∧
    (∀ a b : ℚ, (∃ n, (x n ∈ Ioo (a : ℝ) b) ∧ On I.modulus f (x n)) ∨ ∀ z : Ioo (a : ℝ) b, 0 < eg I.modulus (ext f (realPt z))) ∧
    ∀ n, (On I.modulus f (x n) ∧ x n ∉ w.breaks ∧ Ok I E (value (ext f (realPt (x n)))).im) →
      w.heights p.q (x n) = rh p I E (value (ext f (realPt (x n)))).im + (if s then p.d else 0) - chi p.q * (if 0 < x n then Real.pi / 2 else -(3 * Real.pi / 2))

theorem cum_right (w : Word) (σ : Side) (r : ℝ) : ∀ᶠ t in 𝓝[≥] r, w.cum σ t = w.cum σ r := by
  simp only [N7_3Fin.cum_list]
  generalize w.atSide σ = l
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : ∀ᶠ t in 𝓝[≥] r, (|a.1| ≤ t ↔ |a.1| ≤ r) := by
      by_cases h : |a.1| ≤ r
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact iff_of_true (h.trans ht) h
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.1 h))] with t ht
        exact iff_of_false (not_le.2 ht) h
    filter_upwards [h1, ih] with t h2 h3
    simp only [List.map_cons, List.sum_cons, h2, h3]

theorem value_at {x : Sph} (hx : x ≠ pole) : ContinuousAt value x :=
  N9_3.continuousOn_value.continuousAt (isOpen_ne.mem_nhds hx)

theorem trm_iff {p : PairParameters} {s : Bool} {I : AnnularCut} (hI : I.marked) {E : Edg} (hE : Rdg I E) {f : Maps} (hf : ∀ y, ext f y ≠ pole) {v w : Word} :
    Trm p s I (ext f) v w ↔ ∃ x : ℕ → ℝ, Trc p s I E x f v w := by
  have hv : Continuous fun x : ℝ => value (ext f (realPt x)) := continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (f := fun x : ℝ => ext f (realPt x)) (value_at (hf _)) (real_cont f).continuousAt
  have hcl : IsClosed {x : ℝ | On I.modulus f x} := by
    have : {x : ℝ | On I.modulus f x} = {x | (value (ext f (realPt x))).re = I.modulus} := by
      ext x; exact and_iff_right (hf _)
    rw [this]; exact isClosed_eq (Complex.continuous_re.comp hv) continuous_const
  have hpt : ∀ x t : ℝ, ext f (realPt x) = pt ((I.modulus : ℂ) + t * Complex.I) ↔ On I.modulus f x ∧ (value (ext f (realPt x))).im = t := by
    intro x t
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hf (realPt x))
    unfold On
    rw [← hz]
    constructor
    · intro e
      rw [show z = _ from OnePoint.coe_injective e]
      exact ⟨⟨OnePoint.coe_ne_infty _, by simp [value]⟩, by simp [value]⟩
    · rintro ⟨⟨-, h1⟩, h2⟩
      have h1 : z.re = I.modulus := h1
      have h2 : z.im = t := h2
      rw [← h1, ← h2, Complex.re_add_im]; rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, {y : ℝ | On I.modulus f y} ⊆ closure ({y | On I.modulus f y} ∩ range x) := by
      rcases {y : ℝ | On I.modulus f y}.eq_empty_or_nonempty with h | h
      · exact ⟨fun _ => 0, by rw [h]; exact empty_subset _⟩
      · obtain ⟨d, hd, hd'⟩ := N77_3Fin.Sup.exists_dense h
        exact ⟨d, hd'.trans (closure_mono fun y ⟨n, hn⟩ => ⟨hn ▸ hd n, n, hn⟩)⟩
    refine ⟨x, h1, fun σ r hr => h2 σ r (by exact_mod_cast hr.1) fun h => hr.2 (on_iff.2 h), fun a b => ?_, fun n hn => ?_⟩
    · by_cases h : ∃ y ∈ Ioo (a : ℝ) b, On I.modulus f y
      · obtain ⟨y, hy, hy'⟩ := h
        obtain ⟨z, hz, h4, n, rfl⟩ := mem_closure_iff.1 (hx hy') _ isOpen_Ioo hy
        exact .inl ⟨n, hz, h4⟩
      · exact .inr fun z => (eg_pos (hf _)).2 fun h' => h ⟨z, z.2, h'⟩
    · rw [rh_eq p hE]
      exact h3 _ hn.2.1 _ ((hpt _ _).2 ⟨hn.1, rfl⟩) ((ok_iff hI hE _).1 hn.2.2)
  · rintro ⟨x, h1, h2, h3, h4⟩
    refine ⟨h1, fun σ r hr hn => ?_, fun y hy t ht hc => ?_⟩
    · have a1 : ∀ᶠ u in 𝓝[≥] r, ¬ On I.modulus f (σ.sign * u) := by
        have a2 : Tendsto (fun u : ℝ => σ.sign * u) (𝓝[≥] r) (𝓝 (σ.sign * r)) :=
          ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
        exact a2.eventually (hcl.isOpen_compl.mem_nhds fun h => hn (on_iff.1 h))
      have a3 : ∀ᶠ u in 𝓝[>] r, ¬ On I.modulus f (σ.sign * u) ∧ w.cum σ u = w.cum σ r ∧ v.cum σ u = v.cum σ r :=
        (a1.and ((cum_right w σ r).and (cum_right v σ r))).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
      obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 a3)
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show r < b from hb)
      obtain ⟨c1, c2, c3⟩ := hb' ⟨hq, hq'⟩
      rw [← c2, ← c3]
      exact h2 σ q ⟨by exact_mod_cast hr.trans hq.le, c1⟩
    · obtain ⟨hon, rfl⟩ := (hpt y t).1 ht
      have b1 := N79_1Rul.heights_near w p.q hy
      have b2 : ∀ᶠ u in 𝓝 y, u ∉ w.breaks := (w.breaks.finite_toSet.isClosed.isOpen_compl).mem_nhds hy
      have b3 : ∀ᶠ u in 𝓝 y, (0 < u ↔ 0 < y) := by
        have h0 : y ≠ 0 := fun e => hy (by rw [e]; exact Finset.mem_insert_self _ _)
        rcases lt_or_gt_of_ne h0 with h | h
        · filter_upwards [Iio_mem_nhds h] with u hu using iff_of_false (not_lt.2 (le_of_lt hu)) (not_lt.2 h.le)
        · filter_upwards [Ioi_mem_nhds h] with u hu using iff_of_true hu h
      have b4 : Tendsto (fun u : ℝ => (value (ext f (realPt u))).im) (𝓝 y) (𝓝 (value (ext f (realPt y))).im) := (Complex.continuous_im.comp hv).tendsto y
      have b5 := b4.eventually (ok_near hc)
      have b6 := b4.eventually (N79_1Rul.right_near (p := p) hI hc)
      obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (b1.and (b2.and (b3.and (b5.and b6))))
      obtain ⟨a, ha, ha'⟩ := exists_rat_btwn hlu.1
      obtain ⟨b, hb, hb'⟩ := exists_rat_btwn hlu.2
      rcases h3 a b with ⟨n, hn, hn'⟩ | h
      · obtain ⟨c1, c2, c3, c4, c5⟩ := hsub ⟨ha.trans hn.1, hn.2.trans hb'⟩
        have := h4 n ⟨hn', c2, (ok_iff hI hE _).2 c4⟩
        rw [rh_eq p hE, c5, c1] at this
        simpa only [c3] using this
      · exact absurd ((eg_pos (hf _)).1 (h ⟨y, ha', hb⟩)) (not_not.2 hon)

theorem on_meas {m : Ω → ℝ} (hm : Measurable m) {f : Ω → Maps} (hf : Measurable f) {x : Ω → ℝ} (hx : Measurable x) :
    MeasurableSet {ω | On (m ω) (f ω) (x ω)} := edge_meas hm (real_meas hf hx)

theorem trc_meas (p : PairParameters) (s : Bool) {I : Ω → AnnularCut} (hI : Measurable I) {E : Ω → Edg} (hE : Measurable E) {x : Ω → ℕ → ℝ} (hx : Measurable x)
    {f : Ω → Maps} (hf : Measurable f) {v w : Ω → Word} (hv : Measurable v) (hw : Measurable w) :
    MeasurableSet {ω | Trc p s (I ω) (E ω) (x ω) (f ω) (v ω) (w ω)} := by
  have hm : Measurable fun ω => (I ω).modulus := Piece.measurable_gs.comp hI
  have hxn : ∀ n, Measurable fun ω => x ω n := fun n => (measurable_pi_apply n).comp hx
  have ht : ∀ n, Measurable fun ω => (value (ext (f ω) (realPt (x ω n)))).im := fun n => Complex.measurable_im.comp (value_meas.comp (real_meas hf (hxn n)))
  have a1 : MeasurableSet {ω | (w ω).ready} := N42_1Fin.measurableSet_ready hw
  have a2 : ∀ (σ : Side) (r : ℚ), MeasurableSet {ω | (0 ≤ r ∧ ¬ On (I ω).modulus (f ω) (σ.sign * r)) → (w ω).cum σ r = (v ω).cum σ r} := fun σ r =>
    measurableSet_setOfPred.2 (.imp (.and measurable_const (measurableSet_setOfPred.1 (on_meas hm hf measurable_const)).not)
      (measurableSet_setOfPred.1 (measurableSet_eq_fun ((N7_3Fin.measurable_cum σ).comp (hw.prodMk measurable_const)) ((N7_3Fin.measurable_cum σ).comp (hv.prodMk measurable_const)))))
  have a3 : ∀ a b : ℚ, MeasurableSet {ω | (∃ n, (x ω n ∈ Ioo (a : ℝ) b) ∧ On (I ω).modulus (f ω) (x ω n)) ∨
      ∀ z : Ioo (a : ℝ) b, 0 < eg (I ω).modulus (ext (f ω) (realPt z))} := fun a b => by
    have s1 : SigmaCompactSpace (Ioo (a : ℝ) b) := sigma_open isOpen_Ioo
    refine measurableSet_setOfPred.2 (.or (.exists fun n => .and (measurableSet_setOfPred.1 ((hxn n) measurableSet_Ioo)) (measurableSet_setOfPred.1 (on_meas hm hf (hxn n))))
      (measurableSet_setOfPred.1 (all_pos (fun ω => (eg_cont _).comp ((real_cont _).comp continuous_subtype_val)) fun z => eg_meas hm (real_meas hf measurable_const))))
  have a4 : ∀ n, MeasurableSet {ω | (On (I ω).modulus (f ω) (x ω n) ∧ x ω n ∉ (w ω).breaks ∧ Ok (I ω) (E ω) (value (ext (f ω) (realPt (x ω n)))).im) →
      (w ω).heights p.q (x ω n) = rh p (I ω) (E ω) (value (ext (f ω) (realPt (x ω n)))).im + (if s then p.d else 0) -
        chi p.q * (if 0 < x ω n then Real.pi / 2 else -(3 * Real.pi / 2))} := fun n =>
    measurableSet_setOfPred.2 (.imp (.and (measurableSet_setOfPred.1 (on_meas hm hf (hxn n)))
      (.and (measurableSet_setOfPred.1 ((hw.prodMk (hxn n)) N68_1Fin.brk_meas)).not (measurableSet_setOfPred.1 (ok_meas hI hE (ht n)))))
      (measurableSet_setOfPred.1 (measurableSet_eq_fun (N42_1Fin.measurable_heights hw p.q (hxn n)) (((rh_meas p hI hE (ht n)).add_const _).sub
        ((Measurable.ite (measurableSet_lt measurable_const (hxn n)) measurable_const measurable_const).const_mul _)))))
  refine measurableSet_setOfPred.2 (.and (measurableSet_setOfPred.1 a1) (.and (.forall fun σ => .forall fun r => measurableSet_setOfPred.1 (a2 σ r))
    (.and (.forall fun a => .forall fun b => measurableSet_setOfPred.1 (a3 a b)) (.forall fun n => measurableSet_setOfPred.1 (a4 n)))))

end IGBlueprint.Lib.N78_Mhg
