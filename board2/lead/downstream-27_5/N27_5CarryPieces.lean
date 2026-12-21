import IGBlueprint.CommonGate
import IGBlueprint.Lib.N1_2Clock
import IGBlueprint.Lib.N17_2Chart

/-! A carried directed passage keeps the actual oriented curve when
read in its own continuous increasing chart clock. This deterministic
transport is needed before using first-contact or bank comparisons in
the reference gate coordinates. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N27_5CarryPieces

/-- Normalize a continuous increasing real clock on a compact interval
to the order isomorphism of the two oriented curve parameters. -/
theorem normalize_clock {τ : ℝ→ℝ} {p q : ℝ} (hpq : p<q)
    (hc : ContinuousOn τ (Icc p q)) (hm : StrictMonoOn τ (Icc p q)) :
    ∃ e : unitInterval ≃o unitInterval,∀ u : unitInterval,
      τ (p+(q-p)*u)=τ p+(τ q-τ p)*(e u:ℝ) := by
  let L (u:ℝ) := p+(q-p)*u
  have hL : MapsTo L unitInterval (Icc p q) := by
    intro u hu
    change p≤p+(q-p)*u ∧ p+(q-p)*u≤q
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hpq.le) hu.1)
    · linarith [mul_le_of_le_one_right (sub_nonneg.2 hpq.le) hu.2]
  have hτ : τ p<τ q := hm ⟨le_rfl,hpq.le⟩ ⟨hpq.le,le_rfl⟩ hpq
  let M (u:ℝ) := (τ (L u)-τ p)/(τ q-τ p)
  have hMc : ContinuousOn M unitInterval := ((hc.comp (by fun_prop) hL).sub continuousOn_const).div_const _
  have hMm : StrictMonoOn M unitInterval := by
    intro a ha b hb hab
    apply div_lt_div_of_pos_right _ (sub_pos.2 hτ)
    apply sub_lt_sub_right
    exact hm (hL ha) (hL hb) (by dsimp [L];nlinarith [mul_pos (sub_pos.2 hpq) (sub_pos.2 hab)])
  have hM0 : M 0=0 := by simp [M,L]
  have hM1 : M 1=1 := by dsimp [M,L];rw [mul_one,add_sub_cancel];exact div_self (sub_ne_zero.2 hτ.ne')
  let e (u : unitInterval) : unitInterval := ⟨M u,by
    refine ⟨?_,?_⟩
    · rw [←hM0];exact hMm.monotoneOn (by norm_num) u.property u.property.1
    · rw [←hM1];exact hMm.monotoneOn u.property (by norm_num) u.property.2⟩
  have hem : StrictMono e := fun a b hab=>hMm a.property b.property hab
  have hes : Function.Surjective e := by
    intro v
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc zero_le_one hMc (show (v:ℝ)∈Icc (M 0) (M 1) by rw [hM0,hM1];exact v.property)
    exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  refine ⟨hem.orderIsoOfSurjective e hes,fun u=>?_⟩
  change τ (L u)=τ p+(τ q-τ p)*M u
  dsimp [M]
  field_simp [sub_ne_zero.2 hτ.ne']
  <;> ring

/-- Exact orientation-preserving piece equality for a locally carried
reference arc, on compact intervals where the actual two passages
are continuous. Every such interval uses the same carrying clock. -/
theorem carried_piece {O : Window} {C : GateChart} (hC : C.good O) {a v : Passage} {k s u : ℝ}
    (h : C.carries k a s v u) (ha : ContinuousOn a.pos a.I) (hv : ContinuousOn v.pos v.I) :
    ∃ I : Set ℝ,I∈𝓝 s ∧ ∃ τ : ℝ→ℝ,τ s=u ∧
      ∀ p q,p<q→Icc p q⊆I→τ p<τ q ∧
        a.piece p q=Curve.ofFun (fun r=>pt (C.map (v.pos (τ p+(τ q-τ p)*r)))) ∧
        (∀ x∈Icc p q,∀ y∈Icc p q,x<y→a.offset+chi k*a.arg x y=
          v.offset+chi k*(v.arg (τ x) (τ y)+C.turn (v.pos (τ x)) (v.pos (τ y)))) := by
  obtain ⟨_,I,hIs,hIa,τ,hτs,hτV,hτm,hτc,hPos,hArg⟩ := h
  refine ⟨I,hIs,τ,hτs,fun p q hpq hsub=>?_⟩
  have hpI : p∈I := hsub ⟨le_rfl,hpq.le⟩
  have hqI : q∈I := hsub ⟨hpq.le,le_rfl⟩
  have hτpq := hτm hpI hqI hpq
  have hct : ContinuousOn τ (Icc p q) := hτc.mono hsub
  have hmt : StrictMonoOn τ (Icc p q) := hτm.mono hsub
  obtain ⟨e,he⟩ := normalize_clock hpq hct hmt
  have hV : Icc (τ p) (τ q)⊆v.I := by
    intro r hr
    obtain ⟨t,ht,het⟩ := intermediate_value_Icc hpq.le hct hr
    rw [←het]
    exact hτV (hsub ht)
  have hCap : MapsTo v.pos (Icc (τ p) (τ q)) (points C.cap) := by
    intro r hr
    obtain ⟨t,ht,het⟩ := intermediate_value_Icc hpq.le hct hr
    rw [←het]
    exact (hPos t (hsub ht)).1
  let L (r:ℝ) := p+(q-p)*r
  let M (r:ℝ) := τ p+(τ q-τ p)*r
  have hL : MapsTo L unitInterval (Icc p q) := by
    intro r hr
    change p≤p+(q-p)*r ∧ p+(q-p)*r≤q
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hpq.le) hr.1),
      by linarith [mul_le_of_le_one_right (sub_nonneg.2 hpq.le) hr.2]⟩
  have hM : MapsTo M unitInterval (Icc (τ p) (τ q)) := by
    intro r hr
    change τ p≤τ p+(τ q-τ p)*r ∧ τ p+(τ q-τ p)*r≤τ q
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hτpq.le) hr.1),
      by linarith [mul_le_of_le_one_right (sub_nonneg.2 hτpq.le) hr.2]⟩
  have hAc : Continuous (fun r:unitInterval=>pt (a.pos (L r))) := by
    apply continuousOn_univ.mp
    exact OnePoint.continuous_coe.comp_continuousOn (ha.comp (by fun_prop)
      (fun r _=>hIa (hsub (hL r.property))))
  have hBc : Continuous (fun r:unitInterval=>pt (C.map (v.pos (M r)))) := by
    apply continuousOn_univ.mp
    exact OnePoint.continuous_coe.comp_continuousOn (hC.2.2.1.continuousOn.comp
      (hv.comp (by fun_prop) (fun r _=>hV (hM r.property))) (fun r _=>hCap (hM r.property)))
  let A : RawCurve := ⟨fun r=>pt (a.pos (L r)),hAc⟩
  let B : RawCurve := ⟨fun r=>pt (C.map (v.pos (M r))),hBc⟩
  have hEq : matchCost A B=0 := N1_2.matchCost_eq_zero_of e fun r=>by
    change pt (a.pos (L r))=pt (C.map (v.pos (M (e r))))
    rw [←he r]
    exact congrArg pt (hPos (L r) (hsub (hL r.property))).2.symm
  have hA : a.piece p q=Curve.ofRaw A := N17_2Chart.ofFun_eq fun r=>rfl
  have hB : (Curve.ofFun (fun r=>pt (C.map (v.pos (τ p+(τ q-τ p)*r)))))=Curve.ofRaw B :=
    N17_2Chart.ofFun_eq fun r=>rfl
  refine ⟨hτpq,?_,fun x hx y hy hxy=>hArg x (hsub hx) y (hsub hy) hxy⟩
  rw [hA,hB]
  exact Quot.sound hEq

end IGBlueprint.Lib.N27_5CarryPieces

#print axioms IGBlueprint.Lib.N27_5CarryPieces.normalize_clock
#print axioms IGBlueprint.Lib.N27_5CarryPieces.carried_piece
