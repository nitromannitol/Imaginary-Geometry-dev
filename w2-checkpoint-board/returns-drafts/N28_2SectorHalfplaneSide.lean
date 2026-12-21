import IGBlueprint.Lib.N28_2SectorDiameterPhase
import IGBlueprint.Lib.N6_3Nest

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N28_2

/-- The positive orientation expressed by a real PairLift fixes
which side of the real axis an entire open halfdisk maps to, once
a small real boundary diameter has a known strict direction.
The corresponding weak inequality persists on the closed
halfdisk, in particular at the other incident real arm. -/
theorem sector_halfplane_side {r : ℝ} (hr : 0<r)
    {G : ℂ→ℂ} {L : ℂ→ℂ→ℝ} (hGc : ContinuousOn G (closure (halfDisk r)))
    (hGi : InjOn G (closure (halfDisk r))) (hL : PairLift (closure (halfDisk r)) G L)
    (hOff : ∀ z∈halfDisk r,(G z).im≠0)
    {q δ : ℝ} (hδ : 0<δ) (hBound : |q|+δ<r)
    {g : ℝ→ℝ} (hG : ∀ t∈Icc (q-δ) (q+δ),G t=(g t:ℂ))
    (e : Side) (hMono : StrictMonoOn (fun t=>e.sign*g t) (Icc (q-δ) (q+δ))) :
    (∀ z∈halfDisk r,0<e.sign*(G z).im) ∧
      ∀ z∈closure (halfDisk r),0≤e.sign*(G z).im := by
  let U := halfDisk r
  let K := closure U
  have hKreal (t : ℝ) (ht : t∈Icc (q-δ) (q+δ)) : (t:ℂ)∈K := by
    apply N6_3Nest.cdisk_sub_closure hr
    constructor
    · simp
    · rw [Complex.norm_real,Real.norm_eq_abs]
      have h := abs_le.2 (show -δ≤t-q ∧ t-q≤δ from ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      calc
        |t| = |q+(t-q)| := by congr 1;ring
        _ ≤ |q|+|t-q| := abs_add_le _ _
        _ ≤ r := by linarith
  have hPre : IsPreconnected U :=
    ((convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_ball _ _)).isPreconnected
  let P := {z : ℂ|0<z.im}
  let N := {z : ℂ|z.im<0}
  have hImSub : G '' U⊆P∪N := by
    rintro _ ⟨z,hz,rfl⟩
    exact (lt_or_gt_of_ne (hOff z hz)).symm
  have hPreG := hPre.image G (hGc.mono subset_closure)
  have hPo : IsOpen P := isOpen_lt continuous_const Complex.continuous_im
  have hNo : IsOpen N := isOpen_lt Complex.continuous_im continuous_const
  have hDis : Disjoint P N := disjoint_left.2 (fun _ hp hn=>lt_asymm hp hn)
  have hSign : ∃ d : Side,∀ z∈U,0<d.sign*(G z).im := by
    by_cases hp : (G '' U∩P).Nonempty
    · have h := hPreG.subset_left_of_subset_union hPo hNo hDis hImSub hp
      exact ⟨Side.right,fun z hz=>by simpa [Side.sign] using h (mem_image_of_mem _ hz)⟩
    · refine ⟨Side.left,fun z hz=>?_⟩
      have hzN := (hImSub (mem_image_of_mem _ hz)).resolve_left (fun h=>hp ⟨G z,mem_image_of_mem _ hz,h⟩)
      simpa [Side.sign] using hzN
  obtain ⟨d,hD⟩ := hSign
  have hClosed (z : ℂ) (hz : z∈K) : 0≤d.sign*(G z).im := by
    have hC := ((Complex.continuous_im.comp_continuousOn hGc).const_mul d.sign) z hz
    have hMem := (hC.mono subset_closure).mem_closure_image hz
    exact closure_minimal (show (fun z=>d.sign*(G z).im) '' U⊆Ici 0 from by
      rintro _ ⟨x,hx,rfl⟩;exact (hD x hx).le) isClosed_Ici hMem
  let a := fun t : ℝ=>(q:ℂ)+(δ:ℂ)*cis (Real.pi*(1-t))
  have haC : ContinuousOn a (Icc 0 1) := by
    apply Continuous.continuousOn
    unfold a cis
    fun_prop
  have haNorm (t : ℝ) : ‖a t-(q:ℂ)‖=δ := by
    simp [a,norm_mul,Complex.norm_real,abs_of_pos hδ,norm_cis]
  have haIm (t : ℝ) (ht : t∈Icc 0 1) : 0≤(a t-(q:ℂ)).im := by
    have hAngle : Real.pi*(1-t)∈Icc 0 Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le (by linarith [ht.2]),by nlinarith [ht.1,Real.pi_pos]⟩
    simp only [a,add_sub_cancel_left,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    have hSin : (cis (Real.pi*(1-t))).im=Real.sin (Real.pi*(1-t)) := by simp [cis,Complex.mul_re,Complex.mul_im,Complex.exp_im]
    rw [hSin]
    exact mul_nonneg hδ.le (Real.sin_nonneg_of_mem_Icc hAngle)
  have haK : MapsTo a (Icc 0 1) K := by
    intro t ht
    apply N6_3Nest.cdisk_sub_closure hr
    constructor
    · simpa [Complex.sub_im] using haIm t ht
    · calc
        ‖a t‖ = ‖(q:ℂ)+(a t-(q:ℂ))‖ := by congr 1;ring
        _ ≤ ‖(q:ℂ)‖+‖a t-(q:ℂ)‖ := norm_add_le _ _
        _ ≤ r := by rw [Complex.norm_real,Real.norm_eq_abs,haNorm];exact hBound.le
  have haNe (t : ℝ) (_ : t∈Icc 0 1) : a t≠(q:ℂ) := by
    intro he
    have h := haNorm t
    rw [he,sub_self,norm_zero] at h
    linarith
  have ha0 : a 0=(q-δ:ℝ) := by simp [a,cis,Complex.exp_pi_mul_I];ring
  have ha1 : a 1=(q+δ:ℝ) := by simp [a,cis]
  have hq : (q:ℂ)∈K := hKreal q ⟨by linarith,by linarith⟩
  have hMono' : StrictMonoOn g (Icc (q-δ) (q+δ)) ∨
      StrictAntiOn g (Icc (q-δ) (q+δ)) := by
    cases e
    · exact Or.inr (fun a ha b hb hab=>by have h:=hMono ha hb hab;simpa [Side.sign] using h)
    · exact Or.inl (fun a ha b hb hab=>by have h:=hMono ha hb hab;simpa [Side.sign] using h)
  have hPhase := sector_diameter_phase hL hδ hKreal hG hMono'
  have hLend : L (q:ℂ) (a 0)=L (q:ℂ) (a 1) := by rwa [ha0,ha1]
  have hqIm : (G q).im=0 := by rw [hG q ⟨by linarith,by linarith⟩];simp
  have hSide (t : ℝ) (ht : t∈Icc 0 1) : 0≤d.sign*(G (a t)-G q).im := by
    rw [Complex.sub_im,hqIm,sub_zero]
    exact hClosed _ (haK ht)
  have hA0 : a 0-(q:ℂ)=((-δ:ℝ):ℂ) := by rw [ha0];push_cast;ring
  have hA1 : a 1-(q:ℂ)=(δ:ℂ) := by rw [ha1];push_cast;ring
  have hG0 : G (a 0)-G q=((g (q-δ)-g q:ℝ):ℂ) := by
    rw [ha0,hG _ ⟨le_rfl,by linarith⟩,hG q ⟨by linarith,by linarith⟩,Complex.ofReal_sub]
  have hG1 : G (a 1)-G q=((g (q+δ)-g q:ℝ):ℂ) := by
    rw [ha1,hG _ ⟨by linarith,le_rfl⟩,hG q ⟨by linarith,by linarith⟩,Complex.ofReal_sub]
  have hLR := hMono (show q-δ∈Icc (q-δ) (q+δ) from ⟨le_rfl,by linarith⟩)
    (show q∈Icc (q-δ) (q+δ) from ⟨by linarith,by linarith⟩) (sub_lt_self _ hδ)
  have hRR := hMono (show q∈Icc (q-δ) (q+δ) from ⟨by linarith,by linarith⟩)
    (show q+δ∈Icc (q-δ) (q+δ) from ⟨by linarith,le_rfl⟩) (lt_add_of_pos_right _ hδ)
  have hOpp : (g (q-δ)-g q)*(g (q+δ)-g q)<0 := by
    cases e <;> simp [Side.sign] at hLR hRR
    · exact mul_neg_of_pos_of_neg (sub_pos.2 hLR) (sub_neg.2 hRR)
    · exact mul_neg_of_neg_of_pos (sub_neg.2 hLR) (sub_pos.2 hRR)
  obtain ⟨hRight,hLeft⟩ := sector_orientation_from_arc hGc hGi hL hq haC haK haNe haIm
    (neg_lt_zero.2 hδ) hδ hA0 hA1 hLend d hSide hG0 hG1 hOpp
  have he : d=e := by
    cases e
    · exact hLeft.1 (by simpa [Side.sign,sub_neg] using hRR)
    · exact hRight.1 (by simpa [Side.sign,sub_pos] using hRR)
  simpa [he] using And.intro hD hClosed

end IGBlueprint.Lib.N28_2
