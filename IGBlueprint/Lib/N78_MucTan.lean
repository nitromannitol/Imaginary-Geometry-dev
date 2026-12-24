import IGBlueprint.Lib.N78_MucTrn
import IGBlueprint.Lib.N78_MucAsm
import IGBlueprint.Lib.N78_MytCod

/-!
# Node 78.1: the turns on codes form a projection of a Borel set

`pte_meas`, `sre_meas`, `cte_meas`: events. `Tc`: the turn of a chamber on codes, `ht_code`; `turn_ana`: it is a projection of a Borel set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real
open QuantumZipper (H)
open IGBlueprint.Lib.N79_1FedBev (all_pos all_le)
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)
open IGBlueprint.Lib.N78_Mhg (tr_pos trd_meas Zz zz_closed real_cont real_meas Fre fre_ne at_m)

namespace IGBlueprint.Lib.N78_Muc

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {Ω : Type} [MeasurableSpace Ω]

theorem rt_meas {P : Ω → ℝ → Prop} {Q : ℝ → Prop} {F : Ω → ℝ → ℝ} (hP : ∀ ω ξ, P ω ξ ↔ F ω ξ ≤ 0) (hc : ∀ ω, Continuous (F ω)) (hm : ∀ ξ, Measurable fun ω => F ω ξ)
    (a b : ℚ) : MeasurableSet {ω | Rt2 (P ω) Q a b} := by
  have e : {ω | Rt2 (P ω) Q a b} = {ω | ∀ ξ : Icc (a : ℝ) b, F ω ξ ≤ 0} ∩ {_ω | ∀ ξ ∈ Icc (a : ℝ) b, Q ξ} := by
    ext ω
    simp only [Rt2, hP, mem_ofPred_eq, mem_inter_iff, Subtype.forall]
    exact ⟨fun h => ⟨fun ξ hξ => (h ξ hξ).1, fun ξ hξ => (h ξ hξ).2⟩, fun h ξ hξ => ⟨h.1 ξ hξ, h.2 ξ hξ⟩⟩
  rw [e]
  exact (all_le (fun ω => (hc ω).comp continuous_subtype_val) fun ξ => hm ξ.1).inter (.const _)

theorem onE_iff (f : Maps) (E : Curve) (ξ : ℝ) : onE f E ξ ↔ infDist (ext f (realPt ξ)) E.trace ≤ 0 := by
  rw [← not_lt, tr_pos, not_not]; rfl

theorem onB_iff (f : Maps) (ξ : ℝ) : onB f ξ ↔ infDist (ext f (realPt ξ)) Zz ≤ 0 := by
  rw [← not_lt, ← zz_closed.notMem_iff_infDist_pos ⟨pole, fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h⟩, not_not]; rfl

theorem rtE {f : Ω → Maps} (hf : Measurable f) {E : Ω → Curve} (hE : Measurable E) (Q : ℝ → Prop) (a b : ℚ) : MeasurableSet {ω | Rt2 (onE (f ω) (E ω)) Q a b} :=
  rt_meas (fun ω ξ => onE_iff (f ω) (E ω) ξ) (fun _ => (continuous_infDist_pt _).comp (real_cont _)) (fun _ => trd_meas hE (real_meas hf measurable_const)) a b

theorem rtB {f : Ω → Maps} (hf : Measurable f) (Q : ℝ → Prop) (a b : ℚ) : MeasurableSet {ω | Rt2 (onB (f ω)) Q a b} :=
  rt_meas (fun ω ξ => onB_iff (f ω) ξ) (fun _ => (continuous_infDist_pt _).comp (real_cont _))
    (fun _ => (continuous_infDist_pt _).measurable.comp (real_meas hf measurable_const)) a b

theorem ms {S : Set Ω} (h : MeasurableSet S) : Measurable fun ω => ω ∈ S := measurableSet_setOfPred.1 h

theorem pte_meas {f : Ω → Maps} (hf : Measurable f) {G : Ω → Cf} (hG : Measurable G) {τ : Ω → Cr} (hτ : Measurable τ) :
    Measurable fun ω => PtE (f ω) (G ω) (τ ω) :=
  (ms (lift_meas hG hτ)).and ((Measurable.exists fun a => .exists fun b => .and measurable_const (ms (rtB hf _ a b))).and
    (ms (ulim_meas (fun a b => rtB hf _ a b) (fun ω => (τ ω).continuous) (fun z => cev hτ z) _)))

theorem sre_meas {m : Ω → ℝ} (hm : Measurable m) {E : Ω → Curve} (hE : Measurable E) {f : Ω → Maps} (hf : Measurable f) {G : Ω → Cf} (hG : Measurable G) :
    Measurable fun ω => SrE (m ω) (E ω) (f ω) (G ω) := by
  have hep : ∀ s y : ℝ, Measurable fun ω => ept (m ω) s y := fun s y => (Complex.measurable_ofReal.comp (hm.sub_const _)).add_const _
  refine (Measurable.exists fun a => .exists fun b => .and measurable_const (ms (rtE hf hE _ a b))).and
    (.exists fun y => .exists fun δ => .and measurable_const ((ms (all_pos (fun ω => ?_) fun s => ?_)).and
      (ms (comp_meas (g := fun ω => gq (m ω) (E ω)) (fun ω => gq_cont _ _) (fun z => gq_meas hm hE measurable_const) (cev hG iO) (hep δ y)))))
  · exact (continuous_infDist_pt _).comp (Piece.GACross.continuous_pt.comp ((ept_cont _ _).comp (by fun_prop)))
  · exact trd_meas hE (Piece.GACross.continuous_pt.measurable.comp (hep _ y))

theorem cte_meas {m : Ω → ℝ} (hm : Measurable m) {E : Ω → Curve} (hE : Measurable E) {f : Ω → Maps} (hf : Measurable f) {G : Ω → Cf} (hG : Measurable G)
    {τ : Ω → Cr} (hτ : Measurable τ) {c : Ω → Scd} (hc : Measurable c) : Measurable fun ω => CtE (m ω) (E ω) (f ω) (G ω) (τ ω) (c ω) := by
  have hΦ : Measurable fun ω => (c ω).1.1.1 := hc.fst.fst.fst
  have hα : Measurable fun ω => (c ω).1.1.2 := hc.fst.fst.snd
  have hu : Measurable fun ω => (c ω).1.2 := hc.fst.snd
  refine (ms (lift_meas hG hτ)).and ((Measurable.exists fun a => .exists fun b => .and measurable_const (ms (rtE hf hE _ a b))).and
    (((sc_meas hm hE hΦ hα hc.snd.fst hc.snd.snd).and (ms (all_le (fun ω => ?_) fun z => ?_))).and
      (ms (ulim_meas (fun a b => rtE hf hE _ a b) (fun ω => ?_) (fun z => ?_) _))))
  · fun_prop
  · exact (cev2 hΦ (cev hu z)).dist (cev hG z)
  · fun_prop
  · exact (cev hτ z).sub (cev2 hα (cev hu z))

/-- The turn on codes. -/
def Tc (m : ℝ) (B C : Curve) (f : Maps) (G : Cf) (τ : Cr) : Prop :=
  ((∃ c, CtE m B f G τ c) ∨ ∃ c, CtE m C f G τ c) ∨ ((¬ SrE m B f G ∧ ¬ SrE m C f G) ∧ PtE f G τ) ∨
    ((¬ SrE m B f G ∧ ¬ SrE m C f G) ∧ ¬ ∃ a b : ℚ, a < b ∧ Rt2 (onB f) (· ≠ 0) a b) ∧ ∃ c, StE B f G τ c

theorem ht_code {I : AnnularCut} (hm : 0 < I.modulus) {B C : Curve} {f : Maps} {G : Cf} {τ : Cr} (hf : Fre f) (hG : Rp f G) (hin : Ins I B C (ext f))
    (hd : DifferentiableOn ℂ (fx G) H) (hi : InjOn (fx G) H) (hP : N29_1.ProperLine (N79_1Cross.ext B)) (h0 : ∃ σ, StF I B (ext f) σ) (h2 : StP B (ext f)) : HtF I B C (ext f) (fx τ) ↔ Tc I.modulus B C f G τ := by
  unfold HtF Tc
  rw [ct_code hm hG hin hd hi, sr_code hm hG, pt_code hf hG hd hi, nb_code hf, st_code hG hd hi hP h0 h2, not_or, and_assoc (c := ∃ c, StE B f G τ c)]

theorem scd_std : StandardBorelSpace Scd := by
  have := cf_std; have := cr_std; have := ch_std
  infer_instance

/-- **The turns form a projection of a Borel set.** -/
theorem turn_ana {m : Ω → ℝ} (hm : Measurable m) {B C : Ω → Curve} (hB : Measurable B) (hC : Measurable C) {f : Ω → Maps} (hf : Measurable f) {G : Ω → Cf}
    (hG : Measurable G) {τ : Ω → Cr} (hτ : Measurable τ) : Ana fun ω => Tc (m ω) (B ω) (C ω) (f ω) (G ω) (τ ω) := by
  have := scd_std
  have key : ∀ {E : Ω → Curve}, Measurable E → Ana fun ω => ∃ c, CtE (m ω) (E ω) (f ω) (G ω) (τ ω) c := fun {E} hE =>
    Ana.ex (P := fun x : Ω × Scd => CtE (m x.1) (E x.1) (f x.1) (G x.1) (τ x.1) x.2) (.of_meas (cte_meas (hm.comp measurable_fst) (hE.comp measurable_fst)
      (hf.comp measurable_fst) (hG.comp measurable_fst) (hτ.comp measurable_fst) measurable_snd))
  have hsr := (sre_meas hm hB hf hG).not.and (sre_meas hm hC hf hG).not
  have hst : Ana fun ω => ∃ c, StE (B ω) (f ω) (G ω) (τ ω) c :=
    Ana.ex (P := fun x : Ω × ((ℝ × ℝ) × (ℝ × ℝ)) => StE (B x.1) (f x.1) (G x.1) (τ x.1) x.2) (.of_meas (ste_meas (hB.comp measurable_fst)
      (hf.comp measurable_fst) (hG.comp measurable_fst) (hτ.comp measurable_fst) measurable_snd))
  exact Ana.or (Ana.or (key hB) (key hC)) (Ana.or (.of_meas (hsr.and (pte_meas hf hG hτ)))
    ((Ana.of_meas (hsr.and (Measurable.exists fun a => .exists fun b => .and measurable_const (ms (rtB hf _ a b))).not)).and hst))

end IGBlueprint.Lib.N78_Muc
