import IGBlueprint.Lib.N27_5CorridorShape
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N5_2WeightRead
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N42_1Translation
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.S04Local
import IGBlueprint.Lib.N4_6

/-! Fixed bare comparison readers on the individual nests are
valid for every deterministic matched launch in the common field.
The free gate data give exactly the ready bare weights on the
small opening base. No intersection over varying real-valued
launch charts is needed. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical
open InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

namespace IGBlueprint.Lib.N27_5GateGraphReader

/-- A free launch has zero initial cumulative force weights in the
angle-shifted word, hence is ready. -/
theorem free_word_ready {k : ℝ} (hk : 0<k) {g : GatePair}
    (hb : g.steps.valid) {x θ : ℝ} (hf : g.freeAt k x θ) :
    (∀ s,(g.steps.word k x θ).cum s 0=0) ∧ (g.steps.word k x θ).ready := by
  obtain ⟨r,hr,hFree⟩ := hf
  have hL : leftLim g.steps.value x= -lam k-θ*chi k := by
    unfold leftLim
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (show x-r<x by linarith)] with t ht
    have htr : t-x∈Ioo (-r) r := by constructor <;> linarith [ht.1,ht.2]
    have ht' : t-x<0 := sub_neg.2 ht.2
    have he := hFree _ htr ht'.ne
    rw [if_pos ht',show x+(t-x)=t by ring] at he
    exact he.symm
  have hR : rightLim g.steps.value x=lam k-θ*chi k := by
    unfold rightLim
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show x<x+r by linarith)] with t ht
    have htr : t-x∈Ioo (-r) r := by constructor <;> linarith [ht.1,ht.2]
    have ht' : 0<t-x := sub_pos.2 ht.1
    have he := hFree _ htr ht'.ne'
    rw [if_neg (not_lt_of_gt ht'),show x+(t-x)=t by ring] at he
    exact he.symm
  have hCum (s : Side) : (g.steps.word k x θ).cum s 0=0 := by
    cases s
    · rw [N5_2.left_cum_height hk hb x θ le_rfl,sub_zero,hL]
      unfold Sec4.cumWeightLeft
      change -(-lam k-θ*chi k+θ*chi k)/lam k-1=0
      rw [sub_add_cancel,neg_neg,div_self (N4_3.lam_pos hk).ne',sub_self]
    · rw [N5_2.right_cum_height hk hb x θ le_rfl,add_zero,hR]
      unfold Sec4.cumWeightRight
      change (lam k-θ*chi k+θ*chi k)/lam k-1=0
      rw [sub_add_cancel,div_self (N4_3.lam_pos hk).ne',sub_self]
  exact ⟨hCum,N61_1.ready_of (N5_2.word_ordered _ _ _ _) (fun s=>by rw [hCum];norm_num)⟩

/-- The actual translated word agrees with the free height off
its starting mark and has no other mark on a cleared launch
interval. This uses the literal law of the same shifted field. -/
theorem free_word_height {k : ℝ} (hk : 0<k) {g : GatePair}
    (hb : g.steps.valid) {x θ r : ℝ} (hr : 0<r)
    (hClear : ∀ t∈Ioo (-r) r,t≠0→t+x∉g.steps.changes)
    (hFree : ∀ t∈Ioo (-r) r,t≠0→
      g.steps.value (x+t)=(if t<0 then -lam k else lam k)-θ*chi k) :
    ∀ t∈Ioo (-r) r,
      (t∈(g.steps.word k x θ).marks↔t=0) ∧
      (t≠0→(g.steps.word k x θ).heights k t=(if t<0 then -lam k else lam k)) := by
  intro t ht
  have hMark : t∈(g.steps.word k x θ).marks↔t=0 := by
    rw [N5_2.marks_flowWord]
    constructor
    · rintro (h|h)
      · exact h
      · by_contra hn
        exact hClear t ht hn (Finset.mem_filter.1 h).1
    · exact Or.inl
  refine ⟨hMark,?_⟩
  intro ht0
  have hne : t∉(g.steps.word k x θ).marks := fun h=>ht0 (hMark.mp h)
  have hword := N4_1.mean_spec' k (g.steps.word k x θ)
  have hB := N42_1WordField.steps_mean_spec hb
  have hShift : Tendsto (fun z : ℂ=>z+(x:ℂ)) (𝓝[H] (t:ℂ)) (𝓝[H] ((t+x:ℝ):ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · push_cast
      exact ((continuous_id.add_const (x:ℂ)).tendsto _).mono_left nhdsWithin_le_nhds
    · exact self_mem_nhdsWithin.mono fun z hz=>by
        change 0<(z+(x:ℂ)).im
        simpa using hz
  have hRef := ((hB.2.2 (t+x) (hClear t ht ht0)).comp hShift).add
    (tendsto_const_nhds (x:=θ*chi k))
  have hActual : Tendsto ((g.steps.word k x θ).mean k) (𝓝[H] (t:ℂ))
      (𝓝 (g.steps.value (t+x)+θ*chi k)) := by
    refine hRef.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (N42_1WordField.word_mean hb hk x θ hz).symm
  haveI : (𝓝[H] (t:ℂ)).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.1
    rw [InteractingSLE.closure_H]
    simp [QuantumZipper.Hbar]
  have he := tendsto_nhds_unique (hword.2.2 t hne) hActual
  rw [he,add_comm t x,hFree t ht ht0,sub_add_cancel]

/-- A deterministic launch in the common reference word agrees with
the fixed bare reader whenever its flat is in the free interval
and its derivative lift has the real zero boundary branch. -/
theorem matches_bare_launch {k : ℝ} (hk : 0<k) {N : Nest} (hN : N.valid)
    {g : GatePair} (hb : g.steps.valid) {x θ r : ℝ} (hr : 0<r)
    (hClear : ∀ t∈Ioo (-r) r,t≠0→t+x∉g.steps.changes)
    (hFree : ∀ t∈Ioo (-r) r,t≠0→
      g.steps.value (x+t)=(if t<0 then -lam k else lam k)-θ*chi k)
    {B : Launch} (hw : B.word=g.steps.word k x θ)
    (hWall : ∀ t∈Ioo N.outer.l N.outer.r,B.wall t∈Ioo (-r) r ∧
      (B.wall t=0↔t=0) ∧ (B.wall t<0↔t<0))
    (hArg : ∀ t∈Ioo N.outer.l N.outer.r,
      Tendsto B.arg (𝓝[points N.outer.inside] (t:ℂ)) (𝓝 0)) :
    (⟨Word.bare,id,fun _=>0⟩ : Launch).matchesOn N k B := by
  intro t ht
  obtain ⟨hIn,hZero,hSign⟩ := hWall t ht
  have hF := free_word_height hk hb hr hClear hFree (B.wall t) hIn
  refine ⟨?_,⟨0,tendsto_const_nhds,hArg t ht⟩,?_⟩
  · change t∈Word.bare.marks↔B.wall t∈B.word.marks
    rw [hw,hF.1,hZero]
    simp [Word.marks,InteractingSLE.forceJumpSet,Word.bare,Word.xL,Word.xR]
  · intro hne
    change t∉Word.bare.marks at hne
    have ht0 : t≠0 := fun h=>hne (by simp [h,Word.marks,InteractingSLE.forceJumpSet])
    change Word.bare.heights k t=B.word.heights k (B.wall t)
    rw [hw,hF.2 (fun h=>ht0 (hZero.mp h))]
    by_cases h : t<0
    · simp [Word.heights,InteractingSLE.forceBoundaryData,Word.bare,Word.ρL,Word.ρR,h,hSign.mpr h,lam]
    · simp [Word.heights,InteractingSLE.forceBoundaryData,Word.bare,Word.ρL,Word.ρR,h,fun h' =>h (hSign.mp h'),lam]

/-- The reference cap reader is chosen once from the bare word.
For each deterministic matched launch in the common reference
field, its stopped path is read by that very same reader.
The universal launch quantifier is outside its almost-sure
statement, which is the form required inside each frozen fiber. -/
theorem fixed_reference_reader {k : ℝ} (hk : 0<k) {N : Nest} (hN : N.valid) :
    ∃ G : Fld N.middle.inside→Curve,Measurable G ∧
      ∀ (g : GatePair) (hb : g.steps.valid) (x θ : ℝ) (B : Launch),
        B.word=g.steps.word k x θ→B.valid N→
        (⟨Word.bare,id,fun _=>0⟩ : Launch).matchesOn N k B→
        ∀ᵐ H ∂g.steps.law,
          let H' := pullAdd hWin (fun z=>z+x) (fun _=>θ*chi k) H
          G (B.localField N k H')=B.segment N (graphPath k B.word H') := by
  obtain ⟨G,hG,_,hRead⟩ := N5_2.fixed_ambient_graph hk (n4_1 k hk).1 hN N4_6.ready_bare
  refine ⟨G,hG,?_⟩
  intro g hb x θ B hw hB hm
  have h := hRead B hB hm
  let Φ := pullAdd hWin (fun z=>z+x) (fun _=>θ*chi k)
  have hLaw : g.steps.law.map Φ=B.word.field k := by
    rw [hw,show Φ=Exist.flowField x (θ*chi k) from funext (N42_1Translation.pullAdd_translate x (θ*chi k))]
    exact N42_1WordField.word_flow_field_law hb hk x θ
  rw [←hLaw] at h
  have hMeas : Measurable Φ := by
    unfold Φ
    exact N4_1.measurable_pullAdd (differentiable_id.add_const _).differentiableOn
      (fun _ _ _ _ he=>add_right_cancel he)
      (fun z hz=>by change 0<(z+(x:ℂ)).im;simpa using hz)
      (fun z _=>by simp [deriv_add_const,deriv_id'']) continuousOn_const
  exact ae_of_ae_map hMeas.aemeasurable h

end IGBlueprint.Lib.N27_5GateGraphReader

#print axioms IGBlueprint.Lib.N27_5GateGraphReader.free_word_ready
#print axioms IGBlueprint.Lib.N27_5GateGraphReader.matches_bare_launch
#print axioms IGBlueprint.Lib.N27_5GateGraphReader.fixed_reference_reader
