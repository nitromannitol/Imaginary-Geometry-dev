
/-- The Brownian derivative of the survivor observable is the negative
Poisson kernel at the image. -/
theorem diskObservable_partialSnd (a : CircleWord) {q : ℝ} (hq : 0<q) (b C : ℝ)
    {p : DiskCoord a × ℝ} (hp : ‖diskCoordZ p‖<1) :
    partialSnd (diskObservable a q b C) p=-(radQ (diskCoordZ p*cis (-diskCoordW q p))).re := by
  have hd := (diskObservable_contDiffAt a q b C hp).differentiableAt (by norm_num)
  apply partialSnd_eq_of_hasDerivAt hd
  have hw : HasDerivAt (fun u : ℝ => diskCoordW q (p.1,u)) (Real.sqrt q) p.2 := by
    unfold diskCoordW
    simpa only [one_mul,mul_one,id_eq] using ((hasDerivAt_id p.2).const_mul (Real.sqrt q)).const_add p.1.1
  have ha := diskAngleTerm_hasDerivAt_curve (ρ := 2) hq hw (hasDerivAt_const p.2 (diskCoordZ p)) hp
  let K := ∑ i : a.Idx,diskAngleTerm q (a.ρ i) (p.1.2.1 i) (diskCoordZ p)+
    ((a.strength q:ℂ)+(b:ℂ)*I)*p.1.2.2.2.1-(chi q:ℂ)*p.1.2.2.2.2
  have h := (imCLM.hasFDerivAt.comp_hasDerivAt p.2 (ha.add_const K)).const_add C
  have hnoise := diskAngleTerm_driver_noise hq (diskCoordZ p*cis (-diskCoordW q p))
  have he : (fun u : ℝ => diskObservable a q b C (p.1,u)) =
      fun u => C+(diskAngleTerm q 2 (diskCoordW q (p.1,u)) (diskCoordZ p)+K).im := by
    funext u
    unfold diskObservable K diskCoordZ
    congr 1
    congr 1
    ring
  rw [he]
  refine h.congr_deriv ?_
  simp only [mul_zero,add_zero,imCLM_apply]
  rw [mul_comm _ (Real.sqrt q:ℂ)]
  exact hnoise

/-- Second Brownian derivative is the actual angular variance correction. -/
theorem diskObservable_partialSndSnd (a : CircleWord) {q : ℝ} (hq : 0<q) (b C : ℝ)
    {p : DiskCoord a × ℝ} (hp : ‖diskCoordZ p‖<1) :
    partialSndSnd (diskObservable a q b C) p=
      (-(Real.sqrt q:ℂ)*(diskCoordZ p*cis (-diskCoordW q p))*(2/(1-diskCoordZ p*cis (-diskCoordW q p))^2)).im := by
  have hF := (diskObservable_contDiffAt a q b C hp).of_le (show (2:WithTop ℕ∞)≤3 by norm_num)
  let x (u : ℝ) := diskCoordZ p*cis (-diskCoordW q (p.1,u))
  have hEq : ∀ᶠ u in 𝓝 p.2,partialSnd (diskObservable a q b C) (p.1,u)=-(radQ (x u)).re :=
    Eventually.of_forall fun u => diskObservable_partialSnd a hq b C (p := (p.1,u)) hp
  apply partialSndSnd_eq_of_hasDerivAt hF hEq
  have hw : HasDerivAt (fun u : ℝ => diskCoordW q (p.1,u)) (Real.sqrt q) p.2 := by
    unfold diskCoordW
    simpa only [one_mul,mul_one,id_eq] using ((hasDerivAt_id p.2).const_mul (Real.sqrt q)).const_add p.1.1
  have hx : HasDerivAt x ((Real.sqrt q:ℂ)*(-I*x p.2)) p.2 := by
    have h := ((hasDerivAt_cis_neg (diskCoordW q p)).scomp p.2 hw).const_mul (diskCoordZ p)
    refine h.congr_deriv ?_
    simp only [Complex.real_smul,x]
    ring
  have hx1 : x p.2≠1 := by
    have hh : ‖x p.2‖<1 := by simpa only [x,norm_mul,norm_cis,mul_one] using hp
    intro he
    rw [he,norm_one] at hh
    exact lt_irrefl _ hh
  have hr := ((radQ_hasDerivAt hx1).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt p.2 hx
  have h := (reCLM.hasFDerivAt.comp_hasDerivAt p.2 hr).neg
  refine h.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,reCLM_apply]
  have he : ((Real.sqrt q:ℂ)*(-I*x p.2))*(2/(1-x p.2)^2)=
      -I*((Real.sqrt q:ℂ)*x p.2*(2/(1-x p.2)^2)) := by ring
  rw [he,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,neg_zero,zero_mul,zero_sub,neg_mul,one_mul,neg_neg]
  simp only [neg_mul,Complex.neg_im,x]
