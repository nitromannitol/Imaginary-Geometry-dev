import IGBlueprint.Lib.N27_5CutoffCarrier
import IGBlueprint.Lib.N28_3BoundaryCutoffs

/-! A genuine local real collar admits normalized product cutoffs
flat on any smaller rectangular observation. The dyadic starting
scale is chosen from the actual available collar height. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Function
open scoped ENNReal ContDiff Real

namespace IGBlueprint.Lib.N27_5StripCutoff
open N28_3 N27_5CutoffCarrier

/-- Choose an integer dyadic starting scale and a fixed product
cutoff on the rescaled open strip. -/
theorem exists_strip_cutoff {U : Window} {x r e a R δ : ℝ}
    (hr : 0<r) (he : 0<e) (ha : 0<a) (haR : a<R) (hδ : 0<δ)
    (hU : ∀ z : ℂ,|z.re-x|<r+e → 0<z.im → z.im<δ → z∈points U) :
    ∃ C : LocalCutoff U,∃ c>0,
      (∀ z : ℂ, |z.re-x|≤r → a≤z.im → z.im≤R → z∈points C.V ∧ C.ζ z=c) := by
  have hR : 0<R := ha.trans haR
  let O : Set ℂ := {z | |z.re-x|<r+e ∧ 0<z.im ∧ z.im<2*R+1}
  have hO : IsOpen O :=
    (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  let V := win O
  have hV : points V=O := hO.interior_eq
  have hVH : V≤hWin := by
    intro z hz
    change z∈points V at hz
    rw [hV] at hz
    exact hz.2.1
  let b : ContDiffBump x := ⟨r,r+e/2,hr,by linarith⟩
  let B : ContDiffBump R := ⟨R-a/2,R-a/4,by linarith,by linarith⟩
  let ψ := b.normed volume
  let η := B.normed volume
  let f (z : ℂ) := ψ z.re*η z.im
  let S := {z : ℂ | z.re∈closedBall x (r+e/2) ∧ z.im∈closedBall R (R-a/4)}
  have hSc : IsCompact S := by
    change IsCompact (Complex.equivRealProdCLM ⁻¹' (closedBall x (r+e/2) ×ˢ closedBall R (R-a/4)))
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))
  have hsup : Function.support f⊆S := by
    intro z hz
    have hψs : z.re∈Function.support ψ := fun h=>hz (by simp [f,h])
    have hηs : z.im∈Function.support η := fun h=>hz (by simp [f,h])
    rw [show Function.support ψ=ball x (r+e/2) from b.support_normed_eq] at hψs
    rw [show Function.support η=ball R (R-a/4) from B.support_normed_eq] at hηs
    exact ⟨ball_subset_closedBall hψs,ball_subset_closedBall hηs⟩
  have hts : tsupport f⊆S := closure_minimal hsup hSc.isClosed
  have hSO : S⊆points V := by
    intro z hz
    have hrz := hz.1
    have hiz := hz.2
    rw [mem_closedBall,Real.dist_eq] at hrz
    rw [mem_closedBall,Real.dist_eq,abs_le] at hiz
    rw [hV]
    exact ⟨hrz.trans_lt (by linarith),by linarith [hiz.1],by linarith [hiz.2]⟩
  let ζ : Test V := ⟨f,
    (b.contDiff_normed.comp Complex.reCLM.contDiff).mul (B.contDiff_normed.comp Complex.imCLM.contDiff),
    hSc.of_isClosed_subset isClosed_closure hts,hts.trans hSO⟩
  have hlim : Tendsto (fun n : ℕ=>(2*R+1)*((1/2:ℝ)^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).const_mul (2*R+1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hδ))
  have hGeo (n : ℕ) : (verticalScale ((2:ℝ)^(n+N)) (by positivity)) ⁻¹' points V⊆points U := by
    intro z hz
    let d := (2:ℝ)^(n+N)
    have hd : 0<d := by dsimp [d];positivity
    change verticalScale d hd.ne' z∈points V at hz
    rw [hV] at hz
    change |(verticalScale d hd.ne' z).re-x|<r+e ∧
      0<(verticalScale d hd.ne' z).im ∧ (verticalScale d hd.ne' z).im<2*R+1 at hz
    rw [verticalScale_re,verticalScale_im] at hz
    apply hU z hz.1 (pos_of_mul_pos_right hz.2.1 hd.le)
    have hsmall : (2*R+1)*d⁻¹<δ := by
      dsimp [d]
      rw [←inv_pow,show (2:ℝ)⁻¹=1/2 by norm_num]
      exact hN (n+N) (by omega)
    have hi := mul_lt_mul_of_pos_left hz.2.2 (inv_pos.2 hd)
    rw [←mul_assoc,inv_mul_cancel₀ hd.ne',one_mul] at hi
    exact hi.trans (by simpa only [mul_comm] using hsmall)
  obtain ⟨M,hM⟩ := (b.continuous_normed (μ:=volume)).bounded_above_of_compact_support (b.hasCompactSupport_normed (μ:=volume))
  let C : LocalCutoff U :=
    ⟨V,hVH,N,hGeo,ζ,ψ,η,M,2*R,b.continuous_normed,B.continuous_normed,
      b.nonneg_normed,B.nonneg_normed,b.integral_normed,B.integral_normed,
      fun y=>(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM y),by positivity,
      fun y hy=>by
        have hy' : y∈Function.support η := hy
        rw [show Function.support η=ball R (R-a/4) from B.support_normed_eq,mem_ball,Real.dist_eq,abs_lt] at hy'
        exact ⟨by linarith [hy'.1],by linarith [hy'.2]⟩,fun _=>rfl⟩
  let c := (∫ u,b u)⁻¹*(∫ u,B u)⁻¹
  have hb : 0<∫ u,b u := b.integral_pos (μ:=volume)
  have hB : 0<∫ u,B u := B.integral_pos (μ:=volume)
  refine ⟨C,c,by positivity,fun z hz ha' hR'=>?_⟩
  have hz₁ : z.re∈closedBall x r := by rwa [mem_closedBall,Real.dist_eq]
  have hz₂ : z.im∈closedBall R (R-a/2) := by
    rw [mem_closedBall,Real.dist_eq,abs_le]
    constructor <;> linarith
  refine ⟨?_,?_⟩
  · change z∈points V
    rw [hV]
    exact ⟨hz.trans_lt (by linarith),ha.trans_le ha',by linarith⟩
  · change ψ z.re*η z.im=c
    unfold ψ η c ContDiffBump.normed
    rw [b.one_of_mem_closedBall hz₁,B.one_of_mem_closedBall hz₂]
    simp only [one_div]

end IGBlueprint.Lib.N27_5StripCutoff

#print axioms IGBlueprint.Lib.N27_5StripCutoff.exists_strip_cutoff
