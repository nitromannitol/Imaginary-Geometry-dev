import IGBlueprint.Lib.N25_6PostCapActual
import IGBlueprint.Lib.N25_6FarAnchor

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper ConformalImage

/-- Far normalization fixes the numerator logarithm on any connected
low exterior strip meeting the far region. -/
theorem numerator_log_on_low_strip {E : Set ℂ} (hE : IsHPHull E) {k : ℂ→ℂ}
    (hk : IsMapOut E k) {a : ℂ} (ha : a∈H\E)
    {R : ℝ} {L : ℂ→ℂ} (hLc : ContinuousOn L (H\E))
    (hLe : ∀ z∈H\E,Complex.exp (L z)=dslope k a z)
    (hFar : EqOn L (fun z=>Complex.log ((reflectMapOut k z-k a)/(z-a)))
      (H\closedBall (0:ℂ) R))
    {S : Set ℂ} (hSc : IsPreconnected S) (hSD : S⊆H\E)
    (hLow : ∀ z∈S,z.im<a.im∧z.im<(k a).im)
    {z₀ : ℂ} (hz₀ : z₀∈S) (hzFar : R<‖z₀‖) :
    EqOn L (fun z=>Complex.log (I*(k z-k a))-Complex.log (I*(z-a))) S := by
  let f (z : ℂ) := I*(k z-k a)
  let g (z : ℂ) := I*(z-a)
  have hfr (z : ℂ) (hz : z∈S) : 0<(f z).re := by
    have h := (hk.im_le hE (hSD hz)).trans_lt (hLow z hz).2
    simpa [f,Complex.mul_re,Complex.sub_im] using sub_pos.2 h
  have hgr (z : ℂ) (hz : z∈S) : 0<(g z).re := by
    simpa [g,Complex.mul_re,Complex.sub_im] using sub_pos.2 (hLow z hz).1
  have hf : ContinuousOn f S := continuousOn_const.mul ((hk.1.1.continuousOn.mono hSD).sub continuousOn_const)
  have hg : ContinuousOn g S := (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hfLog : ContinuousOn (fun z=>Complex.log (f z)) S := fun z hz=>
    (continuousAt_clog (Or.inl (hfr z hz))).comp_continuousWithinAt (hf z hz)
  have hgLog : ContinuousOn (fun z=>Complex.log (g z)) S := fun z hz=>
    (continuousAt_clog (Or.inl (hgr z hz))).comp_continuousWithinAt (hg z hz)
  have hratio (z : ℂ) : f z/g z=(k z-k a)/(z-a) := by
    dsimp [f,g];rw [mul_div_mul_left _ _ Complex.I_ne_zero]
  have hne (z : ℂ) (hz : z∈S) : z≠a := fun h=>by rw [h] at hz;exact (lt_irrefl _ (hLow a hz).1)
  apply log_difference_of_anchor hSc hz₀ (hLc.mono hSD) hfLog hgLog
  · intro z hz
    rw [hratio,hLe z (hSD hz),dslope_of_ne _ (hne z hz),slope_def_field]
  · intro z hz
    exact Complex.exp_log (fun h=>by have hp:=hfr z hz;rw [h] at hp;simp at hp)
  · intro z hz
    exact Complex.exp_log (fun h=>by have hp:=hgr z hz;rw [h] at hp;simp at hp)
  · rw [hFar ⟨(hSD hz₀).1,by simpa [mem_closedBall_zero_iff,not_le] using hzFar⟩,
      ]
    dsimp only
    rw [reflectMapOut_of_pos k (hSD hz₀).1,←hratio,log_div_of_re_pos (hfr z₀ hz₀) (hgr z₀ hz₀)]

/-- The far left and far right low strips can start at any real
location whose exterior half-plane is uniformly disjoint from the hull. -/
theorem right_low_strip {E : Set ℂ} (hE : IsHPHull E) {k : ℂ→ℂ}
    (hk : IsMapOut E k) {a : ℂ} (ha : a∈H\E)
    {R c ε : ℝ} (hε : 0<ε) (hc : ∀ z∈E,c<z.re→ε≤z.im)
    {L : ℂ→ℂ} (hLc : ContinuousOn L (H\E))
    (hLe : ∀ z∈H\E,Complex.exp (L z)=dslope k a z)
    (hFar : EqOn L (fun z=>Complex.log ((reflectMapOut k z-k a)/(z-a)))
      (H\closedBall (0:ℂ) R))
    (hεa : ε<a.im) (hεk : ε<(k a).im) :
    EqOn L (fun z=>Complex.log (I*(k z-k a))-Complex.log (I*(z-a)))
      {z : ℂ | c<z.re∧0<z.im∧z.im<ε} := by
  let S : Set ℂ := {z : ℂ | c<z.re∧0<z.im∧z.im<ε}
  have hSc : IsPreconnected S := by
    change IsPreconnected ({z : ℂ | c<z.re}∩({z : ℂ | 0<z.im}∩{z : ℂ | z.im<ε}))
    exact ((convex_halfSpace_re_gt c).inter
      ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt ε))).isPreconnected
  have hSD : S⊆H\E := fun z hz=>⟨hz.2.1,fun he=>(not_le_of_gt hz.2.2) (hc z he hz.1)⟩
  let z₀ : ℂ := ((|R|+|c|+1:ℝ):ℂ)+(ε/2:ℝ)*I
  have hz₀ : z₀∈S := by
    have hre : z₀.re=|R|+|c|+1 := by simp [z₀,Complex.mul_re]
    have him : z₀.im=ε/2 := by simp [z₀,Complex.mul_im]
    show c<z₀.re∧0<z₀.im∧z₀.im<ε
    rw [hre,him]
    exact ⟨by linarith [le_abs_self c,abs_nonneg R],by linarith,by linarith⟩
  have hzFar : R<‖z₀‖ := by
    apply lt_of_lt_of_le _ (Complex.re_le_norm _)
    simp [z₀,Complex.mul_re]
    linarith [le_abs_self R,abs_nonneg c]
  exact numerator_log_on_low_strip hE hk ha hLc hLe hFar hSc hSD
    (fun z hz=>⟨hz.2.2.trans hεa,hz.2.2.trans hεk⟩) hz₀ hzFar

theorem left_low_strip {E : Set ℂ} (hE : IsHPHull E) {k : ℂ→ℂ}
    (hk : IsMapOut E k) {a : ℂ} (ha : a∈H\E)
    {R c ε : ℝ} (hε : 0<ε) (hc : ∀ z∈E,z.re<c→ε≤z.im)
    {L : ℂ→ℂ} (hLc : ContinuousOn L (H\E))
    (hLe : ∀ z∈H\E,Complex.exp (L z)=dslope k a z)
    (hFar : EqOn L (fun z=>Complex.log ((reflectMapOut k z-k a)/(z-a)))
      (H\closedBall (0:ℂ) R))
    (hεa : ε<a.im) (hεk : ε<(k a).im) :
    EqOn L (fun z=>Complex.log (I*(k z-k a))-Complex.log (I*(z-a)))
      {z : ℂ | z.re<c∧0<z.im∧z.im<ε} := by
  let S : Set ℂ := {z : ℂ | z.re<c∧0<z.im∧z.im<ε}
  have hSc : IsPreconnected S := by
    change IsPreconnected ({z : ℂ | z.re<c}∩({z : ℂ | 0<z.im}∩{z : ℂ | z.im<ε}))
    exact ((convex_halfSpace_re_lt c).inter
      ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt ε))).isPreconnected
  have hSD : S⊆H\E := fun z hz=>⟨hz.2.1,fun he=>(not_le_of_gt hz.2.2) (hc z he hz.1)⟩
  let z₀ : ℂ := ((- (|R|+|c|+1):ℝ):ℂ)+(ε/2:ℝ)*I
  have hz₀ : z₀∈S := by
    have hre : z₀.re= -(|R|+|c|+1) := by simp [z₀,Complex.mul_re] <;> ring
    have him : z₀.im=ε/2 := by simp [z₀,Complex.mul_im]
    show z₀.re<c∧0<z₀.im∧z₀.im<ε
    rw [hre,him]
    exact ⟨by linarith [neg_abs_le c,abs_nonneg R],by linarith,by linarith⟩
  have hzFar : R<‖z₀‖ := by
    have h := Complex.abs_re_le_norm z₀
    have hre : z₀.re= -(|R|+|c|+1) := by simp [z₀,Complex.mul_re] <;> ring
    have hr : z₀.re < 0 := by rw [hre];linarith [abs_nonneg R,abs_nonneg c]
    rw [abs_of_neg hr,hre] at h
    linarith [le_abs_self R,abs_nonneg c]
  exact numerator_log_on_low_strip hE hk ha hLc hLe hFar hSc hSD
    (fun z hz=>⟨hz.2.2.trans hεa,hz.2.2.trans hεk⟩) hz₀ hzFar

end IGBlueprint.Lib.N25_6
