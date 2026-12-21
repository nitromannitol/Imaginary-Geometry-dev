
/-- The finite-variation derivative in an arbitrary coordinate direction. -/
theorem diskObservable_partialFst (a : CircleWord) {q : ℝ} (hq : 0<q) (b C : ℝ)
    {p : DiskCoord a × ℝ} (hp : ‖diskCoordZ p‖<1) (v : DiskCoord a) :
    partialFst (diskObservable a q b C) p v=
      ((-I*((2/(2*Real.sqrt q):ℝ):ℂ)*radQ (diskCoordZ p*cis (-diskCoordW q p)))*(v.1:ℂ)+
      (((2/Real.sqrt q:ℝ):ℂ)*cis (-diskCoordW q p)/(1-diskCoordZ p*cis (-diskCoordW q p)))*v.2.2.1+
      (∑ i : a.Idx,((-I*((a.ρ i/(2*Real.sqrt q):ℝ):ℂ)*radQ (diskCoordZ p*cis (-p.1.2.1 i)))*(v.2.1 i:ℂ)+
        (((a.ρ i/Real.sqrt q:ℝ):ℂ)*cis (-p.1.2.1 i)/(1-diskCoordZ p*cis (-p.1.2.1 i)))*v.2.2.1))+
      ((a.strength q:ℂ)+(b:ℂ)*I)*v.2.2.2.1-(chi q:ℂ)*v.2.2.2.2).im := by
  apply partialFst_eq_of_hasDerivAt ((diskObservable_contDiffAt a q b C hp).differentiableAt (by norm_num))
  let w (u : ℝ) := diskCoordW q p+u*v.1
  let z (u : ℝ) := diskCoordZ p+u • v.2.2.1
  let V (i : a.Idx) (u : ℝ) := p.1.2.1 i+u*v.2.1 i
  have hw : HasDerivAt w v.1 0 := by simpa [w] using ((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add (diskCoordW q p)
  have hz : HasDerivAt z v.2.2.1 0 := by simpa [z] using ((hasDerivAt_id (0:ℝ)).smul_const v.2.2.1).const_add (diskCoordZ p)
  have hV (i : a.Idx) : HasDerivAt (V i) (v.2.1 i) 0 := by
    simpa [V] using ((hasDerivAt_id (0:ℝ)).mul_const (v.2.1 i)).const_add (p.1.2.1 i)
  have hD : ‖z 0‖<1 := by simpa [z] using hp
  have hA := diskAngleTerm_hasDerivAt_curve (ρ := 2) hq hw hz hD
  have hS := HasDerivAt.sum (u := Finset.univ) fun i _ => diskAngleTerm_hasDerivAt_curve (ρ := a.ρ i) hq (hV i) hz hD
  have hR := (((hasDerivAt_id (0:ℝ)).smul_const v.2.2.2.1).const_add p.1.2.2.2.1).const_mul
    ((a.strength q:ℂ)+(b:ℂ)*I)
  have hL := (((hasDerivAt_id (0:ℝ)).smul_const v.2.2.2.2).const_add p.1.2.2.2.2).const_mul (chi q:ℂ)
  have h := (imCLM.hasFDerivAt.comp_hasDerivAt 0 (((hA.add hS).add hR).sub hL)).const_add C
  have he : (fun t : ℝ => diskObservable a q b C (p.1+t • v,p.2)) =
      fun t : ℝ => C+(diskAngleTerm q 2 (w t) (z t)+∑ i : a.Idx,diskAngleTerm q (a.ρ i) (V i t) (z t)+
        ((a.strength q:ℂ)+(b:ℂ)*I)*(p.1.2.2.2.1+t • v.2.2.2.1)-(chi q:ℂ)*(p.1.2.2.2.2+t • v.2.2.2.2)).im := by
    funext t
    have hW : diskCoordW q (p.1+t • v,p.2)=w t := by simp [diskCoordW,w];ring
    simp only [diskObservable,hW,diskCoordZ,z,V,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  simpa only [w,z,V,zero_mul,zero_smul,add_zero,imCLM_apply,Function.comp_apply,Pi.add_apply,Pi.sub_apply,Finset.sum_apply,id_eq,one_smul] using h
