import IGBlueprint.Lib.N3_2CombinedFieldBounds
import IGBlueprint.Lib.N3_2RetargetActualEntrance
import InteractingSLE.Spec.ZhanGT4.DualSeedFusedScale

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4

/-- Restrict a jointly regular box to a smaller time interval. -/
theorem image_box_time_mono {F : FrozenLogField} {b c b' c' y ρ K : ℝ}
    (h : IsLogField F.val F.dx F.dxx F.dxxx F.dt b c y ρ K) (hsub : Icc b' c'⊆Icc b c) :
    IsLogField F.val F.dx F.dxx F.dxxx F.dt b' c' y ρ K := by
  have hset : Icc b' c'×ˢ{x : ℝ| |x-y|<3*ρ}⊆Icc b c×ˢ{x : ℝ| |x-y|<3*ρ} :=
    fun p hp=>⟨hsub hp.1,hp.2⟩
  exact ⟨h.pos,h.Knonneg,fun t ht=>h.dx t (hsub ht),fun t ht=>h.dxx t (hsub ht),
    fun t ht=>h.dxxx t (hsub ht),fun t ht x hx=>(h.dt t (hsub ht) x hx).mono hsub,
    h.cont.mono hset,h.contX.mono hset,h.contXX.mono hset,h.contT.mono hset,
    fun t ht=>h.bound t (hsub ht)⟩

/-- Uniform local boxes for the composed target-normalized image.
The actual protected target gap stays positive in a smaller free
spatial interval around the source driver. -/
theorem combined_protected_box {R K d M : ℝ} (hR : 0<R) (hK : 0≤K) (hd : 0<d) (hM : K≤M) :
    ∃ r>0,∃ C≥0,∀ {F : FrozenLogField} {W α β O α' β' O' : ℝ→ℝ} {e S : ℝ}
      (hW : ContinuousOn W (Icc e S))
      (hα : ContinuousOn α (Icc e S)) (hβ : ContinuousOn β (Icc e S)) (hO : ContinuousOn O (Icc e S))
      (hα' : ContinuousOn α' (Icc e S)) (hβ' : ContinuousOn β' (Icc e S)) (hO' : ContinuousOn O' (Icc e S))
      (hdα : ∀ t∈Icc e S,HasDerivWithinAt α (α' t) (Icc e S) t)
      (hdβ : ∀ t∈Icc e S,HasDerivWithinAt β (β' t) (Icc e S) t)
      (hdO : ∀ t∈Icc e S,HasDerivWithinAt O (O' t) (Icc e S) t)
      (hGap : ∀ t∈Icc e S,d≤O t-F.val t (W t))
      (hBound : ∀ t∈Icc e S,|α t|≤M ∧ |β t|≤M ∧ |O t|≤M ∧ |α' t|≤M ∧ |β' t|≤M ∧ |O' t|≤M)
      (hBoxes : ∀ t∈Icc e S,∃ b c,Icc b c⊆Icc e S ∧ Icc b c∈𝓝[Icc e S] t ∧ t∈Icc b c ∧
        IsLogField F.val F.dx F.dxx F.dxxx F.dt b c (W t) R K),
      let H := combinedRetargetField F α β O α' β' O'
      ∀ t∈Icc e S,∃ b c,Icc b c∈𝓝[Icc e S] t ∧ t∈Icc b c ∧
        IsLogField H.val H.dx H.dxx H.dxxx H.dt b c (W t) r C := by
  let r := min (R/2) (d/(16*(K+1)))
  have hr : 0<r := lt_min (half_pos hR) (div_pos hd (by positivity))
  have hrR : r≤R/2 := min_le_left _ _
  have hrd : 4*r*K≤d/2 := by
    have he := min_le_right (R/2) (d/(16*(K+1)))
    have hh := (le_div_iff₀ (show 0<16*(K+1) by positivity)).1 he
    nlinarith [mul_nonneg hr.le hK]
  obtain ⟨C,hC,hbound⟩ := combined_field_uniform_bound (half_pos hd) (hK.trans hM)
  refine ⟨r,hr,C,hC,?_⟩
  intro F W α β O α' β' O' e S hW hα hβ hO hα' hβ' hO' hdα hdβ hdO hGap hBound hBoxes H t ht
  obtain ⟨b,c,hbcI,hbcn,htbc,hF⟩ := hBoxes t ht
  obtain ⟨η,hη,hηnear⟩ := Metric.mem_nhdsWithin_iff.1
    ((hW t ht).preimage_mem_nhdsWithin (ball_mem_nhds (W t) hr))
  let b' := max b (t-η/2)
  let c' := min c (t+η/2)
  have hsub : Icc b' c'⊆Icc b c := fun s hs=>⟨(le_max_left _ _).trans hs.1,hs.2.trans (min_le_left _ _)⟩
  have hI := hsub.trans hbcI
  have ht' : t∈Icc b' c' := ⟨max_le htbc.1 (by linarith),le_min htbc.2 (by linarith)⟩
  have hn : Icc b' c'∈𝓝[Icc e S] t := by
    refine mem_of_superset (inter_mem hbcn (nhdsWithin_le_nhds (ball_mem_nhds t (half_pos hη)))) ?_
    intro s hs
    have hh := mem_ball.1 hs.2
    rw [Real.dist_eq,abs_lt] at hh
    exact ⟨max_le hs.1.1 (by linarith),le_min hs.1.2 (by linarith)⟩
  have hnear (s : ℝ) (hs : s∈Icc b' c') : |W s-W t|<r := by
    have hst : s∈ball t η∩Icc e S := by
      refine ⟨?_,hI hs⟩
      rw [mem_ball,Real.dist_eq,abs_lt]
      have hl := (le_max_right b (t-η/2)).trans hs.1
      have hu := hs.2.trans (min_le_right c (t+η/2))
      constructor <;> linarith
    simpa [mem_ball,Real.dist_eq] using hηnear hst
  have hf := (image_box_time_mono hF hsub).mono_radius hr (by linarith)
  have hGap' (s : ℝ) (hs : s∈Icc b' c') (x : ℝ) (hx : |x-W t|<3*r) : d/2≤O s-F.val s x := by
    let J := {z : ℝ| |z-W t|<3*R}
    have hJ : Convex ℝ J := by
      have he : J=ball (W t) (3*R) := by ext z;simp [J,mem_ball,Real.dist_eq]
      rw [he];exact convex_ball _ _
    have hx' : x∈J := hx.trans_le (by linarith)
    have hw' : W s∈J := (hnear s hs).trans (by linarith)
    have hL := hJ.norm_image_sub_le_of_norm_deriv_le (f:=F.val s)
      (fun z hz=>(hF.dx s (hsub hs) z hz).differentiableAt)
      (fun z hz=>by rw [(hF.dx s (hsub hs) z hz).deriv,Real.norm_eq_abs];exact (hF.bound s (hsub hs) z hz).2.1)
      hw' hx'
    simp only [Real.norm_eq_abs] at hL
    have hdist : |x-W s|≤4*r := by
      have hh := abs_add_le (x-W t) (W t-W s)
      rw [show x-W t+(W t-W s)=x-W s by ring,abs_sub_comm (W t)] at hh
      linarith [hnear s hs]
    have hL' := hL.trans (mul_le_mul_of_nonneg_left hdist hK)
    have hgap := hGap s (hI hs)
    linarith [(abs_le.1 hL').2]
  refine ⟨b',c',hn,ht',combined_retarget_field_box hf (hα.mono hI) (hβ.mono hI) (hO.mono hI)
    (hα'.mono hI) (hβ'.mono hI) (hO'.mono hI)
    (fun s hs=>(hdα s (hI hs)).mono hI) (fun s hs=>(hdβ s (hI hs)).mono hI) (fun s hs=>(hdO s (hI hs)).mono hI)
    (fun s hs x hx=>((half_pos hd).trans_le (hGap' s hs x hx)).ne') hC ?_⟩
  intro s hs x hx
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩:=hf.bound s hs x hx
  obtain ⟨h₅,h₆,h₇,h₈,h₉,h₁₀⟩:=hBound s (hI hs)
  exact hbound (hGap' s hs x hx) (h₀.trans hM) (h₁.trans hM) (h₂.trans hM) (h₃.trans hM) (h₄.trans hM)
    h₅ h₆ h₇ h₈ h₉ h₁₀

end IGBlueprint.Lib.N3_2
