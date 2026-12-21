import IGBlueprint.Lib.N28_1BankCodeEquiv
import IGBlueprint.Lib.N20_0Kernel
import IGBlueprint.Lib.N20_0UnboundedStop
import IGBlueprint.Lib.N21_3Third

/-! A single measurable radial event supplies the no-return statement,
dense separated gaps and all rational simple-horizon bank tests for
the physical reciprocal continuation. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1RadialBankEvent
open N28_1BankTests N28_1BankCodeEquiv N28_1BankMirror N28_1NoLaunchReturn
open N28_1BankMesh N28_1TipCode N4_5CompactObservation N23_1

def gap (r : Radial) (t : ℝ≥0) := r.oneGap t+2*π

theorem measurable_gap (t : ℝ≥0) : Measurable (fun r=>gap r t) := by
  exact (((RadTransfer.measurable_V 0 t).sub (RadTransfer.measurable_W t)).add_const _)

def NoLaunch : Set Angle := {W | ∀ t>0,tipCode W t≠cis (W 0)}

theorem measurableSet_noLaunch : MeasurableSet NoLaunch := by
  have he : NoLaunch=(⋃ n : ℕ,{W | ∃ t∈Icc (1/((n:ℝ≥0)+1)) (n:ℝ≥0),
      dist (tipCode W t) (cis (W 0))≤0})ᶜ := by
    ext W
    simp only [NoLaunch,mem_setOf_eq,mem_compl_iff,mem_iUnion,dist_le_zero]
    constructor
    · intro h hn
      obtain ⟨n,t,ht,he⟩ := hn
      exact h t ((by positivity : 0<1/((n:ℝ≥0)+1)).trans_le ht.1) he
    · intro h t ht he
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 ht)
      obtain ⟨m,hm⟩ := exists_nat_ge t
      let N := max n m
      have hδ : (1:ℝ≥0)/(N+1)≤t := by
        rw [←NNReal.coe_le_coe];push_cast
        exact ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_max_left n m)).trans hn.le)
      exact h ⟨N,t,⟨hδ,hm.trans (by exact_mod_cast Nat.le_max_right n m)⟩,he⟩
  rw [he]
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro n
  exact measurableSet_exists_le_compact isCompact_Icc
    (f:=fun W t=>dist (tipCode W t) (cis (W 0)))
    (fun W=>((tipCode W).continuous.dist continuous_const).continuousOn)
    (fun t _=>((ContinuousMap.continuous_eval_const t).measurable.comp measurable_tipCode).dist
      ((show Continuous cis by unfold cis;fun_prop).measurable.comp (measurable_pi_apply 0))) measurable_const

def DenseGap : Set Radial := {r | ∀ a b : ℚ,0≤a→a<b→∃ t : ℚ,a<t∧t<b∧gap r (t:ℝ).toNNReal∈Ioo 0 (2*π)}

theorem measurableSet_denseGap : MeasurableSet DenseGap := by
  have he : DenseGap=⋂ a : ℚ,⋂ b : ℚ,⋂ _ : 0≤a,⋂ _ : a<b,⋃ t : ℚ,⋃ _ : a<t∧t<b,
      {r | gap r (t:ℝ).toNNReal∈Ioo 0 (2*π)} := by ext r;simp [DenseGap, and_assoc]
  rw [he]
  exact MeasurableSet.iInter fun a=>MeasurableSet.iInter fun b=>MeasurableSet.iInter fun _=>MeasurableSet.iInter fun _=>
    MeasurableSet.iUnion fun t=>MeasurableSet.iUnion fun _=>measurable_gap _ measurableSet_Ioo

def BankImp (e : Side) : Set Radial := {r | ∀ t : ℚ,0<t→r∉repeatEvent (t:ℝ).toNNReal→
    gap r (t:ℝ).toNNReal∈Ioo 0 (2*π)→r.W∈BankCode e (t:ℝ).toNNReal}

theorem measurableSet_bankImp (e : Side) : MeasurableSet (BankImp e) := by
  have he : BankImp e=⋂ t : ℚ,⋂ _ : 0<t,(repeatEvent (t:ℝ).toNNReal ∪
      {r | gap r (t:ℝ).toNNReal∉Ioo 0 (2*π)}) ∪ {r | r.W∈BankCode e (t:ℝ).toNNReal} := by
    ext r;simp [BankImp,or_iff_not_imp_left,or_assoc]
  rw [he]
  exact MeasurableSet.iInter fun t=>MeasurableSet.iInter fun _=>
    ((measurableSet_repeatEvent _).union (measurable_gap _ measurableSet_Ioo).compl).union
      (N20_1T.measurable_W (measurableSet_bankCode e _))

def Event : Set Radial := {r | r.W∈NoLaunch ∧ r∈DenseGap ∧
    (gap r 0=0→r∈BankImp .right) ∧ (gap r 0=2*π→r∈BankImp .left)}

theorem measurableSet_event : MeasurableSet Event := by
  have he : Event=({r | r.W∈NoLaunch}∩DenseGap)∩
      ({r | gap r 0≠0}∪BankImp .right)∩({r | gap r 0≠2*π}∪BankImp .left) := by
    ext r;simp [Event,or_iff_not_imp_left,and_assoc]
  rw [he]
  exact ((N20_1T.measurable_W measurableSet_noLaunch).inter measurableSet_denseGap).inter
    ((measurableSet_eq_fun (measurable_gap 0) measurable_const).compl.union (measurableSet_bankImp .right)) |>.inter
    ((measurableSet_eq_fun (measurable_gap 0) measurable_const).compl.union (measurableSet_bankImp .left))

theorem gap_shift (r : Radial) (t : ℝ≥0) : gap (N20_1R.Sh (-(2*π)) r) t=r.oneGap t := by
  simp [gap,N20_1R.Sh,Radial.oneGap];ring

/-- The ordinary one-force law supplies the measurable reciprocal bank
record after the physical shift of the force angle by one turn. -/
theorem ae_shift_event {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2<ρ) (hx : x∈Icc 0 (2*π)) :
    ∀ᵐ r∂OneRadial q ρ μ w x,N20_1R.Sh (-(2*π)) r∈Event := by
  have hRight : ∀ᵐ r∂OneRadial q ρ μ w x,x=0→∀ t : ℚ,0<t→
      InjOn r.tip (Icc 0 (t:ℝ).toNNReal)→r.oneGap (t:ℝ).toNNReal∈Ioo 0 (2*π)→BankOutcome r.W .right (t:ℝ).toNNReal := by
    by_cases h0 : x=0
    · exact (ae_bank_outcome (μ:=μ) (w:=w) hq hρ (Or.inl h0)).mono fun r hr _=>by simpa [h0] using hr
    · exact ae_of_all _ fun r hr=>(h0 hr).elim
  have hLeft : ∀ᵐ r∂OneRadial q ρ μ w x,x=2*π→∀ t : ℚ,0<t→
      InjOn r.tip (Icc 0 (t:ℝ).toNNReal)→r.oneGap (t:ℝ).toNNReal∈Ioo 0 (2*π)→BankOutcome r.W .left (t:ℝ).toNNReal := by
    by_cases h0 : x=2*π
    · have hn : x≠0 := by rw [h0];positivity
      exact (ae_bank_outcome (μ:=μ) (w:=w) hq hρ (Or.inr h0)).mono fun r hr _=>by simpa [hn] using hr
    · exact ae_of_all _ fun r hr=>(h0 hr).elim
  filter_upwards [N20_1G.good (μ:=μ) (w:=w) hq.1 hρ hx,N20_1.ae_force_regularity (μ:=μ) (w:=w) hq.1 hρ hx,
    ae_no_launch_return (μ:=μ) (w:=w) hq hρ hx,hRight,hLeft,ae_initial_gap (μ:=μ) (w:=w) hq.1 hρ hx] with r hg hf hno hR hL h0
  have hgen (t : ℝ≥0) := hg.2.1.2 t (by rw [hg.1];exact ENNReal.coe_lt_top)
  have hc : Continuous r.tip := continuousOn_univ.1 (hg.2.1.1.mono (fun t _=>by rw [hg.1];exact ENNReal.coe_lt_top))
  have hcode := tipCode_eq hg.2.2.1 hc hgen
  have hW : (N20_1R.Sh (-(2*π)) r).W=r.W := rfl
  have htest (t : ℚ) (ht : 0<t) (hnot : N20_1R.Sh (-(2*π)) r∉repeatEvent (t:ℝ).toNNReal) :
      InjOn r.tip (Icc 0 (t:ℝ).toNNReal) := by
    have ht' : (0:ℝ)<t := by exact_mod_cast ht
    have h := not_not.1 (fun hn=>hnot ((segment_noninjective_iff (W:=r.W) (Real.toNNReal_pos.2 ht')).2 (by simpa [hcode] using hn)))
    exact h
  refine ⟨?_,?_,?_,?_⟩
  · rw [hW];intro t ht;simpa [hcode] using hno t ht
  · intro a b ha hab
    obtain ⟨t,ht,hgap⟩ := exists_separated_rat hf.2.1 (fun t=>(hf.2.2 t).1) (by exact_mod_cast ha) (by exact_mod_cast hab)
    exact ⟨t,by exact_mod_cast ht.1,by exact_mod_cast ht.2,by rw [gap_shift];exact hgap⟩
  · intro h0' t ht hs hgap
    rw [gap_shift,h0] at h0'
    rw [gap_shift] at hgap
    rw [hW]
    exact bankCode_of_outcome hg.2.2.1 hgen hc (hR h0' t ht (htest t ht hs) hgap)
  · intro h0' t ht hs hgap
    rw [gap_shift,h0] at h0'
    rw [gap_shift] at hgap
    rw [hW]
    exact bankCode_of_outcome hg.2.2.1 hgen hc (hL h0' t ht (htest t ht hs) hgap)

theorem ae_reciprocal_event {q ρ μ w v : ℝ} (hq : flowing q) (hρ : -2<ρ)
    (hx : v+2*π-w∈Icc 0 (2*π)) :
    ∀ᵐ r∂radial q μ (CircleWord.reciprocal w v ρ),r∈Event := by
  rw [N20_0.reciprocal_radial_eq_map q ρ μ w v hρ hx]
  exact (ae_map_iff (N20_1R.measurable_Sh _).aemeasurable measurableSet_event).2 (ae_shift_event hq hρ hx)

/-- The same actual event is available on the inward ray at every
finite record stop, without assuming a future-dependent cut. -/
theorem ae_inward_event {p : Seed} (hp : p.good) (hk : p.q<4) {τ : PlaneRay→ℝ}
    (hτ : RecordStop p.rayLaw PlaneRay.past τ) : ∀ᵐ a∂p.rayLaw,a.inward (τ a)∈Event := by
  have hP := N21_3.rayLaw_planeLaw p hp
  letI : IsProbabilityMeasure p.rayLaw := hP.1
  letI : IsProbabilityMeasure (wpLaw p.q p.ρ p.μ) := hP.1
  have hG := N20_0.wpLaw_restart hp.1 hp.2 hτ
  have hker : ∀ᵐ a∂p.rayLaw,∀ᵐ r∂radial p.q (-p.μ) (a.record p.ρ (τ a)).2.2,r∈Event := by
    filter_upwards [hP.2.1] with a ha
    have hg := ((ha.1 (τ a)).2.2.2 (τ a) le_rfl).1
    have hx : a.v (τ a)+2*π-a.w (τ a)∈Icc 0 (2*π) := by
      change a.X (τ a)∈Icc 0 (2*π) at hg
      unfold PlaneRay.v
      exact ⟨by linarith [hg.2],by linarith [hg.1]⟩
    exact ae_reciprocal_event ⟨hp.1,hk⟩ hp.2 hx
  exact ae_of_given_on_samples hG (measurableSet_event.preimage measurable_snd) hker

end IGBlueprint.Lib.N28_1RadialBankEvent

#print axioms IGBlueprint.Lib.N28_1RadialBankEvent.gap
#print axioms IGBlueprint.Lib.N28_1RadialBankEvent.measurable_gap
#print axioms IGBlueprint.Lib.N28_1RadialBankEvent.NoLaunch
#print axioms IGBlueprint.Lib.N28_1RadialBankEvent.measurableSet_noLaunch
#print axioms IGBlueprint.Lib.N28_1RadialBankEvent.DenseGap
#print axioms IGBlueprint.Lib.N28_1RadialBankEvent.measurableSet_denseGap
#print axioms IGBlueprint.Lib.N28_1RadialBankEvent.BankImp
#print axioms IGBlueprint.Lib.N28_1RadialBankEvent.measurableSet_bankImp
#print axioms IGBlueprint.Lib.N28_1RadialBankEvent.Event
#print axioms IGBlueprint.Lib.N28_1RadialBankEvent.measurableSet_event
#print axioms IGBlueprint.Lib.N28_1RadialBankEvent.gap_shift
#print axioms IGBlueprint.Lib.N28_1RadialBankEvent.ae_shift_event
#print axioms IGBlueprint.Lib.N28_1RadialBankEvent.ae_reciprocal_event
#print axioms IGBlueprint.Lib.N28_1RadialBankEvent.ae_inward_event
