import IGBlueprint.Lib.N28_1RadialBankEvent
import IGBlueprint.Lib.N28_1FirstRepeat

/-! A simple physical interval extends a little beyond its endpoint
by positive collision separation of the continuous injective lift.
Use a later separated rational inward horizon and restrict its exact
bank conclusion to the required physical time. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1RetainedPlane
open N28_1CollisionGap N28_1FirstRepeat N28_1RadialBankEvent N28_1BankOutcome
open N28_1BankCodeEquiv N28_1TipCode

/-- On a compact time interval the first possible new collision is
attained at positive separation. Hence a closed simple initial
interval is still simple on some strictly longer interval. -/
theorem exists_simple_extension {η l : ℝ→ℂ} {s t : ℝ} (hst : s≤t)
    (hc : Continuous η) (hl : Continuous l) (hi : Function.Injective l)
    (hexp : ∀ t,Complex.exp (l t)=η t) (hI : InjOn η (Icc s t)) :
    ∃ T>t,InjOn η (Icc s T) := by
  by_cases h : InjOn η (Icc s (t+1))
  · exact ⟨t+1,by linarith,h⟩
  obtain ⟨δ,hδ,hgap⟩ := exists_collision_gap (s:=s) (T:=t+1) hl.continuousOn
    hi.injOn (fun u _=>hexp u)
  obtain ⟨R,hR,hRδ,hSimple,u,hu,he⟩ := exists_first_repeat hδ hc.continuousOn hgap h
  have htR : t<R := by
    by_contra! hRt
    exact hu.2.ne (hI ⟨hu.1,hu.2.le.trans hRt⟩ ⟨hR.1,hRt⟩ he)
  refine ⟨(t+R)/2,by linarith,hSimple.mono ?_⟩
  intro v hv
  exact ⟨hv.1,hv.2.trans_lt (by linarith)⟩

/-- Actual generated inward data on the entire positive capacity clock. -/
theorem inward_data {a : PlaneRay} (ha : a.generated) (hU : Continuous a.U) (s : ℝ) :
    Continuous (a.inward s).W ∧ Continuous (a.inward s).tip ∧ ∀ u,diskGenerated (a.inward s).W u := by
  let r := a.inward s
  have hW : Continuous r.W := continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hgen (u : ℝ≥0) : diskGenerated r.W u := (((ha (s+u)).2.2.2 s (le_add_of_nonneg_right u.coe_nonneg)).2.2.2 u le_rfl).1
  have hc : Continuous r.tip := by
    refine continuous_iff_continuousAt.2 fun u=>?_ 
    have h := (((ha (s+(u:ℝ)+1)).2.2.2 s (by linarith [u.coe_nonneg])).2.2.1)
    have hm : {v : ℝ≥0 | s+(v:ℝ) ≤ s+u+1}∈𝓝 u := by
      refine mem_of_superset (Iio_mem_nhds (show u<u+1 by simp)) ?_
      intro v hv
      have hh : (v:ℝ)≤(u:ℝ)+1 := by exact_mod_cast hv.le
      linarith
    exact (h u (mem_of_mem_nhds hm)).continuousAt hm
  exact ⟨hW,hc,hgen⟩

/-- The exact retained-bank predicate at an arbitrary simple physical
interval follows from the Borel event on its actual inward sample. -/
theorem retained_at_simple {a : PlaneRay} (ha : a.generated) (hU : Continuous a.U)
    {l : ℝ→ℂ} (hl : Continuous l) (hli : Function.Injective l) (hexp : ∀ t,Complex.exp (l t)=a.η t)
    {s t : ℝ} (hst : s<t) (hI : InjOn a.η (Icc s t))
    (hgap : a.X s=0∨a.X s=fullTurn) (hE : a.inward s∈Event) :
    BankOutcome (a.inward s).W (if a.X s=0 then .left else .right) (t-s).toNNReal := by
  let r := a.inward s
  obtain ⟨hW,hc,hgen⟩ := inward_data ha hU s
  have hη := N24_5Ray.continuous_eta ha
  have hcode := tipCode_eq hW hc hgen
  have hno : ∀ u>0,r.tip u≠cis (r.W 0) := by
    intro u hu
    simpa [hcode] using hE.1 u hu
  obtain ⟨T,hT,hSimple⟩ := exists_simple_extension hst.le hη hl hli hexp hI
  obtain ⟨b,hb1,hb2⟩ := exists_rat_btwn (show t-s<T-s by linarith)
  obtain ⟨c,hc1,hc2⟩ := exists_rat_btwn (show (b:ℝ)<T-s from hb2)
  have hb0 : 0≤b := by exact_mod_cast (show (0:ℝ)≤b by linarith)
  have hbLt : b<c := by exact_mod_cast hc1
  obtain ⟨q,hq1,hq2,hqgap⟩ := hE.2.1 b c hb0 hbLt
  let Q := (q:ℝ).toNNReal
  have hq0 : (0:ℝ)<q := by have h := (show (b:ℝ)<q by exact_mod_cast hq1);linarith
  have hqR : (Q:ℝ)=q := Real.coe_toNNReal _ hq0.le
  have hQ1 : t-s<(Q:ℝ) := by rw [hqR];exact hb1.trans (by exact_mod_cast hq1)
  have hQ2 : s+(Q:ℝ)<T := by rw [hqR];have h : (q:ℝ)<c := by exact_mod_cast hq2;linarith
  have hIrad : InjOn r.tip (Icc 0 Q) := by
    intro u hu v hv he
    have h_u := ((ha T).2.2.2 s (hst.le.trans hT.le)).2.2.2 u (by linarith [show (u:ℝ)≤Q from NNReal.coe_le_coe.2 hu.2])
    have h_v := ((ha T).2.2.2 s (hst.le.trans hT.le)).2.2.2 v (by linarith [show (v:ℝ)≤Q from NNReal.coe_le_coe.2 hv.2])
    have hEq : a.η (s+u)=a.η (s+v) := OnePoint.coe_injective (h_u.2.1.symm.trans ((congrArg (a.inv s∘pt) he).trans h_v.2.1))
    have h := hSimple ⟨by linarith [u.coe_nonneg],by linarith [show (u:ℝ)≤Q from NNReal.coe_le_coe.2 hu.2]⟩
      ⟨by linarith [v.coe_nonneg],by linarith [show (v:ℝ)≤Q from NNReal.coe_le_coe.2 hv.2]⟩ hEq
    exact NNReal.coe_injective (add_left_cancel h)
  have hNot : r∉repeatEvent Q := by
    intro h
    exact (segment_noninjective_iff (W:=r.W) (T:=Q) (Real.toNNReal_pos.2 hq0)).1 h (by simpa [hcode] using hIrad)
  have hgap0 : gap r 0=2*π-a.X s := by simp [gap,Radial.oneGap,r,PlaneRay.inward];ring
  have hb : r.W∈BankCode (if a.X s=0 then .left else .right) Q := by
    rcases hgap with h0|hfull
    · rw [if_pos h0]
      have he : gap r 0=2*π := by rw [hgap0,h0,sub_zero]
      exact hE.2.2.2 he q (by exact_mod_cast hq0) hNot hqgap
    · rw [if_neg (by rw [hfull,fullTurn];positivity : a.X s≠0)]
      have he : gap r 0=0 := by rw [hgap0,hfull,fullTurn,sub_self]
      exact hE.2.2.1 he q (by exact_mod_cast hq0) hNot hqgap
  have hb' := outcome_of_bankCode hW hgen hc hno hb
  have hd : (t-s).toNNReal≤Q := by
    rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (sub_nonneg.2 hst.le)]
    exact hQ1.le
  exact hb'.mono (hgen _) (hgen _) hd

end IGBlueprint.Lib.N28_1RetainedPlane

#print axioms IGBlueprint.Lib.N28_1RetainedPlane.exists_simple_extension
#print axioms IGBlueprint.Lib.N28_1RetainedPlane.inward_data
#print axioms IGBlueprint.Lib.N28_1RetainedPlane.retained_at_simple
