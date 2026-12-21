import IGBlueprint.Lib.N3_2ZhanVLog

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open InteractingSLE.ZhanGT4
open QuantumZipper (IsForwardSol fwdMap)
namespace IGBlueprint.Lib.N3_2

/-- Actual Euler factor jets in the protected two-hull geometry. The
original force drift is held fixed in the time derivative and enters
later in the full drifted generator. -/
theorem intermediateV_actual_jets {W W' a : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T : ℝ}
    (h : OwnData W K φ T a W') {b c y r : ℝ} (hJ : Icc b c⊆Icc 0 T)
    (hdisj : ∀ t∈Icc b c,Disjoint (Metric.ball (y:ℂ) (2*r)) ((fun z=>fwdMap W t z+W t) '' K))
    (hWm : ∀ t∈Icc b c,(W t:ℂ)∈Metric.ball (y:ℂ) r)
    (hq0 : ∀ t∈Icc b c,∀ z∈Metric.ball (y:ℂ) r,dslope (ownExt W W' a φ t) (W t) z≠0)
    {t : ℝ} (ht : t∈Icc b c) {V : ℝ→ℝ}
    (hV : HasDerivWithinAt V (2/(V t-W t)) (Icc 0 T) t)
    {ρ η : ℝ} (hρ : 0<ρ) (hη : 0<η)
    (hclear : ∀ s∈Icc (max 0 (t-η)) (min T (t+η)),
      Disjoint (Metric.ball (V t:ℂ) ρ) ((fun z=>fwdMap W s z+W s) '' K))
    (hVW : V t≠W t) (hVF : (ownExt W W' a φ t (V t)).re≠W' (a t))
    {ζ ζ₀ : ℝ} {z z₀ : ℝ→ℂ} (hz : IsForwardSol W' ζ (a T) z)
    (hz₀ : IsForwardSol W' ζ₀ (a T) z₀) (hζ : ζ₀≠ζ)
    (hOB : frzImg W' a ζ₀ t≠(ownExt W W' a φ t (V t)).re)
    (hBC : (ownExt W W' a φ t (V t)).re≠frzImg W' a ζ t)
    {k weight : ℝ} (hk : 0<k) (hk4 : k<4) (hw : 0≤weight)
    (hR : intermediateCross (frzA W W' a φ 0 t) (ownExt W W' a φ t (V t)).re
      (frzImg W' a ζ t) (frzImg W' a ζ₀ t)∈Ioo (0:ℝ) 1) :
    let A (s x : ℝ) := (ownExt W W' a φ s x).re
    let B := fun s=>(ownExt W W' a φ s (V s)).re
    let C := frzImg W' a ζ
    let O := frzImg W' a ζ₀
    let R (s x : ℝ) := intermediateCross (A s x) (B s) (C s) (O s)
    let E (s x : ℝ) := Real.log (intermediateV k weight (R s x))
    let p := frzA W W' a φ 1 t/(A t (W t)-B t)
    let q := frzA W W' a φ 1 t/(A t (W t)-C t)
    let u := frzA W W' a φ 2 t/frzA W W' a φ 1 t
    let v := frzA W W' a φ 1 t/(A t (W t)-O t)
    let g := intermediateG k weight (R t (W t))
    ∃ vx vxx vt : ℝ,HasDerivAt (E t) vx (W t) ∧
      HasDerivAt (deriv (E t)) vxx (W t) ∧ HasDerivWithinAt (fun s=>E s (W t)) vt (Icc b c) t ∧
      vx=g*(p-q)/k ∧ vt+k/2*(vxx+vx^2)= -g*(p-q)/k*((3-k/2)*(u-2*v))-
        weight*(k-4-weight)/(2*k)*(p-q)^2 := by
  intro A B C O R E p q u v g
  have hA0 : A t (W t)=frzA W W' a φ 0 t := rfl
  have hAB : A t (W t)≠B t := by rw [hA0,h.frzA_zero (hJ ht)];exact hVF.symm
  have hAC : A t (W t)≠C t := by rw [hA0];exact (sub_ne_zero.mp (h.frzImg_sub_ne_zero hz (hJ ht))).symm
  have hAO : A t (W t)≠O t := by rw [hA0];exact (sub_ne_zero.mp (h.frzImg_sub_ne_zero hz₀ (hJ ht))).symm
  have hA1 := (h.frzA_one_pos (hJ ht)).ne'
  obtain ⟨hs,hs2⟩ := intermediate_cross_space h hJ hdisj ht (hWm t ht) hAB hAC hOB
  have hs2' : HasDerivAt (deriv (R t))
      (R t (W t)*((p-q)^2+u*(p-q)-(p^2-q^2))) (W t) := by
    apply hs2.congr_deriv
    dsimp [p,q,u,R,A,B,C]
    field_simp [hA1,sub_ne_zero.mpr hAB,sub_ne_zero.mpr hAC] <;> ring
  have ht' := intermediate_cross_time h hJ hdisj hWm hq0 ht hV hρ hη hclear hVW hVF hz hz₀ hζ hOB
  have ht'' : HasDerivWithinAt (fun s=>R s (W t))
      (R t (W t)*(0*(p-q)-3*u*(p-q)+2*(p^2-q^2)+2*v*(p-q))) (Icc b c) t := by
    simpa only [zero_mul,zero_sub] using ht'
  have hId := intermediate_cross_identity (a₁:=frzA W W' a φ 1 t) hAB hAC hAO hOB hBC
  have hLoc : ∀ᶠ x in 𝓝 (W t),DifferentiableAt ℝ (R t) x := by
    have hAd (x : ℝ) (hx : (x:ℂ)∈Metric.ball (y:ℂ) r) : DifferentiableAt ℝ (A t) x :=
      (h.hasDerivAt_re_iterDeriv_box hJ hdisj ht hx 0).differentiableAt
    have hc := (hAd _ (hWm t ht)).continuousAt
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hWm t ht)),
      hc.eventually_ne hAB,hc.eventually_ne hAC] with x hx hxb hxc
    exact (intermediate_cross_space h hJ hdisj ht hx hxb hxc hOB).1.differentiableAt
  obtain ⟨a₁,a₂,a₃,ha₁,ha₂,ha₃,hx,hg⟩ := intermediateV_log_jets hk hk4 hw hR hId rfl rfl hs hs2' ht'' hLoc
  exact ⟨a₁,a₂,a₃,ha₁,ha₂,ha₃,hx,by simpa only [zero_sub] using hg⟩

end IGBlueprint.Lib.N3_2
