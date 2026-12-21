import IGBlueprint.Lib.N4_1LaunchInverse
import IGBlueprint.Lib.N4_1InverseTrace
import IGBlueprint.Lib.N4_1ReferenceClosed
import IGBlueprint.Lib.N4_1InverseStage
import IGBlueprint.Lib.N4_1FiniteCurve

/-! The inverse of the actual closed reference record is a finite
generated original-coordinate stage, with the identical directed
record under the original capacity clock. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

theorem reference_inverse_stage {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    {b : Stage} (hb : b.generated) (hW : Continuous b.W) (hW0 : b.W 0=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤b.life)
    (hηC : b.η '' Icc 0 T⊆targetInitialChart (A.wall x) φ ''
      (localCoord A.embed '' closure (points N.inner.inside))) :
    let C := localCoord A.embed '' closure (points N.inner.inside)
    let f := targetInitialChart (A.wall x) φ
    ∃ (g : ℂ → ℂ) (a : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0),
      a.generated ∧ Continuous a.W ∧ a.W 0=0 ∧ 0<S ∧ a.life=S ∧
      (∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) ∧
      s 0=0 ∧ s T=S ∧ ContinuousOn s (Icc 0 T) ∧ StrictMonoOn s (Icc 0 T) ∧
      (∀ t∈Icc 0 T, a.η (s t)=g (b.η t) ∧ g (b.η t)∈C ∧ f (g (b.η t))=b.η t) ∧
      a.path=Curve.ofFun (fun u => pt (g (b.η ((T:ℝ)*u).toNNReal))) := by
  intro C f
  obtain ⟨ha,hlr,hra,hC,hCH,hfillC,hzero,hCU,hclear⟩ :=
    launch_initial_chart_data hN hA hx hL hLi hRi hRx
  obtain ⟨hηc,hη0,hη,hmono⟩ := reference_closed_trace hb hW hW0 hT hTl
  let η := fun r : ℝ => b.η r.toNNReal
  have hηC' : MapsTo η (Icc 0 (T:ℝ)) (f '' C) := fun r hr =>
    hηC ⟨r.toNNReal,⟨bot_le,Real.toNNReal_le_iff_le_coe.2 hr.2⟩,rfl⟩
  obtain ⟨g,W,s,hWc,hWzero,hζc,hζ0,hζC,hback,hs0,hsm,hsc,hshull⟩ :=
    inverse_trace_driver hC hCH hfillC hzero ha hlr hra hE hφ hclear hCU
      (NNReal.coe_pos.2 hT) hη hηc hη0 hηC' hmono
  have hζH : MapsTo (g ∘ η) (Icc 0 (T:ℝ)) Hbar := fun t ht => hCH (hζC ht)
  obtain ⟨a,hgen,hAc,hA0,hpos,hl,hfr,hηeq,hWeq⟩ :=
    stage_of_real_clock hT hζc hζ0 hζH hWc hWzero hs0 hsm hsc hshull
  let S := (s T).toNNReal
  let σ := fun t : ℝ≥0 => (s t).toNNReal
  have hσc : ContinuousOn σ (Icc 0 T) := continuous_real_toNNReal.comp_continuousOn
    (hsc.comp NNReal.continuous_coe.continuousOn (fun t ht => ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩))
  have hσ0 : σ 0=0 := by simp [σ,hs0]
  have hσT : σ T=S := rfl
  have hσm : StrictMonoOn σ (Icc 0 T) := by
    intro u hu v hv huv
    have hU : (u:ℝ)∈Icc 0 (T:ℝ) := ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hu.2⟩
    have hV : (v:ℝ)∈Icc 0 (T:ℝ) := ⟨v.coe_nonneg,NNReal.coe_le_coe.2 hv.2⟩
    have hnon : ∀ t∈Icc 0 (T:ℝ), 0 ≤ s t := fun t ht =>
      hs0 ▸ hsm.monotoneOn ⟨le_rfl,T.coe_nonneg⟩ ht ht.1
    change (s u).toNNReal < (s v).toNNReal
    rw [←NNReal.coe_lt_coe,Real.coe_toNNReal _ (hnon u hU),Real.coe_toNNReal _ (hnon v hV)]
    exact hsm hU hV (NNReal.coe_lt_coe.2 huv)
  have hζ' : ContinuousOn (fun t : ℝ≥0 => g (b.η t)) (Icc 0 T) := by
    have hm : MapsTo (fun t : ℝ≥0 => (t:ℝ)) (Icc 0 T) (Icc 0 (T:ℝ)) :=
      fun t ht => ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩
    have h := hζc.comp NNReal.continuous_coe.continuousOn hm
    simpa [η,Function.comp_def] using h
  have hηeq' (t : ℝ≥0) (ht : t∈Icc 0 T) : a.η (σ t)=g (b.η t) := by
    simpa [η,σ,Function.comp_def] using hηeq t ht
  have hS : 0<S := ENNReal.coe_pos.1 (hl ▸ hpos)
  refine ⟨g,a,S,σ,hgen,hAc,hA0,hS,hl,hfr,hσ0,hσT,hσc,hσm,?_,?_⟩
  · intro t ht
    have ht' : (t:ℝ)∈Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩
    exact ⟨hηeq' t ht,by simpa only [η,Function.comp_apply,Real.toNNReal_coe] using hζC ht',
      by simpa [η] using hback t ht'⟩
  · exact finite_stage_path_of_clock hgen hS hl hT hσc hσm.monotoneOn hσ0 hσT hζ' hηeq'

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reference_inverse_stage
