import MoT.S13R3G
import MoT.S13R3B
import MoT.S05M6

/-!
# 12.E3, part H: the clause `area` is universally measurable in the field
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint LQGMetric
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R3

variable {γ : ℝ} (q : ℚ × ℚ × ℚ × ℚ)

instance : CompactSpace (cbox q) := isCompact_iff_compactSpace.1 (cbox_compact q)
instance : StandardBorelSpace (cbox q) := (cbox_compact q).measurableSet.standardBorel

variable {q}

/-- A function on the closed rectangle, zero outside. -/
def ext0 (S : C(cbox q, ℂ)) (z : ℂ) : ℂ := if h : z ∈ cbox q then S ⟨z, h⟩ else 0

theorem ext0_eq (S : C(cbox q, ℂ)) (z : cbox q) : ext0 S z = S z := dite_eq_left z.2

theorem ext0_cont (S : C(cbox q, ℂ)) : ContinuousOn (ext0 S) (cbox q) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact S.continuous.congr fun z => (ext0_eq S z).symm

theorem closed_diff : IsClosed {S : C(cbox q, ℂ) | DifferentiableOn ℂ (ext0 S) (box q)} := by
  refine isClosed_of_closure_subset fun S hS => ?_
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 hS
  refine TendstoLocallyUniformlyOn.differentiableOn (F := fun n => ext0 (u n)) (φ := atTop) ?_ (Eventually.of_forall hu) (box_open q)
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
  have h := ContinuousMap.tendsto_iff_tendstoUniformly.1 hl
  rw [Metric.tendstoUniformlyOn_iff]
  rw [Metric.tendstoUniformly_iff] at h
  intro ε hε
  filter_upwards [h ε hε] with n hn z hz
  have := hn ⟨z, box_sub q hz⟩
  rwa [← ext0_eq, ← ext0_eq] at this

theorem meas_inj : MeasurableSet {S : C(cbox q, ℂ) | Function.Injective S} := by
  have h1 : ∀ k : ℕ, IsClosed {S : C(cbox q, ℂ) | ∃ p : cbox q × cbox q, (k + 1 : ℝ)⁻¹ ≤ dist p.1 p.2 ∧ S p.1 = S p.2} := by
    intro k
    have h2 : IsClosed {p : C(cbox q, ℂ) × (cbox q × cbox q) | (k + 1 : ℝ)⁻¹ ≤ dist p.2.1 p.2.2 ∧ p.1 p.2.1 = p.1 p.2.2} :=
      (isClosed_le (f := fun _ => (k + 1 : ℝ)⁻¹) (g := fun p : C(cbox q, ℂ) × (cbox q × cbox q) => dist p.2.1 p.2.2) continuous_const (by fun_prop)).inter
        (isClosed_eq (f := fun p : C(cbox q, ℂ) × (cbox q × cbox q) => p.1 p.2.1) (g := fun p => p.1 p.2.2) (by fun_prop) (by fun_prop))
    convert isClosedMap_fst_of_compactSpace _ h2 using 1
    ext S; constructor
    · rintro ⟨p, hp⟩; exact ⟨(S, p), hp, rfl⟩
    · rintro ⟨⟨S', p⟩, hp, rfl⟩; exact ⟨p, hp⟩
  convert (MeasurableSet.iUnion fun k => (h1 k).measurableSet).compl using 1
  ext S
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_and]
  constructor
  · intro hS k p hp e
    rw [hS e, dist_self] at hp
    exact absurd hp (not_le.2 (by positivity))
  · intro H x y e
    by_contra hxy
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.2 hxy)
    exact H k (x, y) (by rw [← one_div]; exact hk.le) e

/-- The good maps. -/
def KK (q : ℚ × ℚ × ℚ × ℚ) : Set C(cbox q, ℂ) := {S | Fit q (ext0 S)}

theorem fit_iff (S : C(cbox q, ℂ)) : Fit q (ext0 S) ↔ DifferentiableOn ℂ (ext0 S) (box q) ∧ Function.Injective S ∧ MapsTo S univ H := by
  constructor
  · intro h
    exact ⟨h.diff, fun x y e => Subtype.ext (h.inj x.2 y.2 (by rw [ext0_eq, ext0_eq]; exact e)), fun x _ => ext0_eq S x ▸ h.maps x.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ext0_cont S, fun x hx y hy e => ?_, fun x hx => ?_⟩
    · have := h2 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (by rw [← ext0_eq, ← ext0_eq]; exact e)
      exact congrArg Subtype.val this
    · have := h3 (mem_univ ⟨x, hx⟩); rwa [← ext0_eq] at this

theorem meas_KK : MeasurableSet (KK q) := by
  have h : KK q = {S | DifferentiableOn ℂ (ext0 S) (box q)} ∩ ({S | Function.Injective S} ∩ {S | MapsTo S univ H}) := ext fun S => fit_iff S
  rw [h]
  exact closed_diff.measurableSet.inter (meas_inj.inter (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hWin.isOpen).measurableSet)

instance : StandardBorelSpace (KK q) := meas_KK.standardBorel

/-- The field in the chart. -/
theorem meas_chart : Measurable fun p : HField × KK q => chg γ (boxW q) (ext0 p.2.1) p.1 := by
  refine S05M6.measurable_chg_family (F := fun S : KK q => ext0 S.1) γ (fun S => S.2.conf) fun z hz => ?_
  have e : (fun S : KK q => ext0 S.1 z) = fun S : KK q => S.1 ⟨z, box_sub q hz⟩ := funext fun S => ext0_eq S.1 ⟨z, box_sub q hz⟩
  rw [e]
  exact (continuous_eval_const _).measurable.comp measurable_subtype_coe

theorem meas_im : MeasurableSet {p : ℂ × (HField × KK q) | p.1 ∈ ext0 p.2.2.1 '' box q} := by
  have h1 : MeasurableSet {p : ℂ × KK q | p.1 ∈ ext0 p.2.1 '' box q} := by
    have hs : MeasurableSet {p : cbox q × KK q | p.1.1 ∈ box q} := (measurable_subtype_coe.comp measurable_fst) (box_open q).measurableSet
    have hf : Continuous fun p : cbox q × KK q => (p.2.1 p.1, p.2) := by fun_prop
    convert hs.image_of_measurable_injOn hf.measurable ?_ using 1
    · ext ⟨w, S⟩; constructor
      · rintro ⟨z, hz, e⟩
        exact ⟨(⟨z, box_sub q hz⟩, S), hz, Prod.ext ((ext0_eq _ _).symm.trans e) rfl⟩
      · rintro ⟨⟨z, S'⟩, hz, e⟩
        obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        exact ⟨z, hz, (ext0_eq _ _).trans e1⟩
    · rintro ⟨z, S⟩ _ ⟨z', S'⟩ _ e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain rfl : S = S' := e2
      exact Prod.ext (((fit_iff S.1).1 S.2).2.1 e1) rfl
  exact (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) h1

theorem meas_ar : Measurable fun p : HField × KK q => ar γ p.1 (boxW q) (ext0 p.2.1) univ :=
  (Measure.measurable_coe MeasurableSet.univ).comp (((S03A2M.choice_borel γ).1 (boxW q)).1.comp meas_chart)

theorem fit_congr {ψ : ℂ → ℂ} (h : Fit q ψ) : ∃ S : KK q, EqOn ψ (ext0 S.1) (cbox q) := by
  let S : C(cbox q, ℂ) := ⟨(cbox q).domRestrict ψ, continuousOn_iff_continuous_domRestrict.1 h.cont⟩
  have e : EqOn ψ (ext0 S) (cbox q) := fun z hz => (ext0_eq S ⟨z, hz⟩).symm
  exact ⟨⟨S, h.diff.congr fun z hz => (e (box_sub q hz)).symm, ext0_cont S, h.inj.congr e, h.maps.congr e⟩, e⟩

local instance : StandardBorelSpace HField := standardBorelSpace_distOn _

theorem um_reg : UMeasurableSet {h : HField | Reg γ h} := by
  have e : {h : HField | Reg γ h} = ⋂ q, {h | ∀ S : KK q, Lim γ h (boxW q) (ext0 S.1) ∧ ar γ h (boxW q) (ext0 S.1) univ = qArea γ h (ext0 S.1 '' box q)} := by
    ext h; simp only [mem_iInter]
    refine ⟨fun H q S => H q _ S.2, fun H q ψ hf => ?_⟩
    obtain ⟨S, hS⟩ := fit_congr hf
    have hS' := hS.mono (box_sub q)
    have := ar_congr (γ := γ) (h := h) (V := boxW q) hS'
    rw [this.2, this.1, hS'.image_eq]; exact H q S
  rw [e]
  refine UMeasurableSet.iInter fun q => UMeasurableSet.setOf_forall (S := {p : HField × KK q | Lim γ p.1 (boxW q) (ext0 p.2.1) ∧
    ar γ p.1 (boxW q) (ext0 p.2.1) univ = qArea γ p.1 (ext0 p.2.1 '' box q)}) ?_
  refine (meas_chart ((S03A2M.choice_borel γ).1 (boxW q)).2).inter (measurableSet_eq_fun meas_ar ?_)
  exact meas_sec hWin.isOpen (((S03A2M.choice_borel γ).1 hWin).1.comp measurable_fst) (fun p => S12N.loc_area γ p.1) meas_im

theorem um_nil : UMeasurableSet {h : HField | Nil γ h} := by
  have e : {h : HField | Nil γ h} = {h | qArea γ h univ = 0} ∩ ⋂ q, {h | ∀ S : KK q, ar γ h (boxW q) (ext0 S.1) univ = 0} := by
    ext h; simp only [mem_inter_iff, mem_iInter]
    refine and_congr Iff.rfl ⟨fun H q S => H q _ S.2, fun H q ψ hf => ?_⟩
    obtain ⟨S, hS⟩ := fit_congr hf
    rw [(ar_congr (γ := γ) (h := h) (V := boxW q) (hS.mono (box_sub q))).1]; exact H q S
  rw [e]
  refine (UMeasurableSet.of_measurableSet ?_).inter (UMeasurableSet.iInter fun q =>
    UMeasurableSet.setOf_forall (S := {p : HField × KK q | ar γ p.1 (boxW q) (ext0 p.2.1) univ = 0}) (meas_ar (measurableSet_singleton 0)))
  exact ((Measure.measurable_coe MeasurableSet.univ).comp ((S03A2M.choice_borel γ).1 hWin).1) (measurableSet_singleton 0)

/-- **The clause `area` is universally measurable.** -/
theorem um_rule : UMeasurableSet {h : HField | Rule γ h} := by
  have e : {h : HField | Rule γ h} = {h | Reg γ h} ∪ {h | Nil γ h} := ext fun h => rule_iff
  rw [e]; exact um_reg.union um_nil

end MoT.S13R3
