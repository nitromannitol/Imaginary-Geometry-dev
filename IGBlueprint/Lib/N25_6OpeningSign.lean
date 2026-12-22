import IGBlueprint.Lib.N29_1OpeningMeanBase
import IGBlueprint.Lib.N21_3GapPhysical
import IGBlueprint.Lib.N20_2Mirror

set_option autoImplicit false
noncomputable section
open Set Complex
open scoped Real ComplexConjugate
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

private theorem cis_difference (a b : ℝ) :
    cis a - cis b =
      cis ((a+b)/2) * (2 * I * (Real.sin ((a-b)/2) : ℂ)) := by
  let m := (a+b)/2
  let u := (a-b)/2
  have ha : a=m+u := by dsimp [m,u];ring
  have hb : b=m+(-u) := by dsimp [m,u];ring
  have h : cis u-cis (-u)=2*I*(Real.sin u:ℂ) := by
    rw [N21_3.cis_eq_trig,N21_3.cis_eq_trig]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.sin_ofReal_re] <;> ring
  change cis a-cis b=cis m*(2*I*(Real.sin u:ℂ))
  rw [ha,hb,N21_2.cis_add,N21_2.cis_add,←mul_sub,h]

/-- The marked circle gap determines the strict side of its real image.
This calculation uses only the Möbius opening and the half-angle identity,
independently of the general ordered-word construction. -/
theorem reciprocal_location_sign {w v ρ : ℝ} {z : ℂ} {R x : ℝ}
    (hv : (PlaneTurn.before w v ρ z R x).valid)
    (hd : (PlaneTurn.before w v ρ z R x).a.gap (0:Fin 1) ∈ Ioo 0 fullTurn) :
    let o:=PlaneTurn.before w v ρ z R x
    (o.a.gap (0:Fin 1)<o.pivot → 0<o.location (0:Fin 1)) ∧
    (o.pivot<o.a.gap (0:Fin 1) → o.location (0:Fin 1)<0) ∧
    o.a.gap (0:Fin 1)≠o.pivot := by
  intro o
  let d:=o.a.gap (0:Fin 1)
  let p:=o.pivot
  have hz : 0<z.im := by linarith [hv.2.1,hv.2.2.1]
  have hz0 : z≠0 := fun h=>by simp [h] at hz
  obtain ⟨hp,hP⟩:=N29_1.opening_pivot_spec w v ρ z R x hz
  change p∈Ioo 0 fullTurn at hp
  change cis (w+p)=o.poleImage at hP
  have hd' : d∈Ioo 0 fullTurn:=hd
  have hV : cis (w+d)=cis v := by
    have he : w+d=v+2*π*((1:ℤ):ℝ) := by
      change w+(v+2*π*((1:ℤ):ℝ)-w)=_
      ring
    rw [he,N21_2.cis_add,N21_2.cis_int,mul_one]
  have hvP : cis v≠o.poleImage := hv.2.2.2.1 (0:Fin 1)
  have hdp : d≠p := by
    intro h
    apply hvP
    rw [←hV,h]
    exact hP
  have hw0 : cis w≠0:=Complex.exp_ne_zero _
  have hstar : star z=z*cis p := by
    rw [N21_2.cis_add] at hP
    change cis w*cis p=cis w*star z/z at hP
    have h' : cis w*cis p=cis w*(star z/z) := by rwa [mul_div_assoc] at hP
    have h'' := mul_left_cancel₀ hw0 h'
    exact ((eq_div_iff hz0).1 h'').symm.trans (mul_comm _ _)
  let C:=z*cis (p/2)
  have hC : conj C=C := by
    change conj (z*cis (p/2))=z*cis (p/2)
    rw [map_mul,←N20_2.cis_neg_eq_conj]
    change star z*cis (-(p/2))=z*cis (p/2)
    rw [hstar,mul_assoc,←N21_2.cis_add,show p+ -(p/2)=p/2 by ring]
  have hCi : C.im=0 := by
    have h:=congrArg Complex.im hC
    rw [Complex.conj_im] at h
    linarith
  have hCr : (C.re:ℂ)=C := Complex.ext (by simp) (by simp [hCi])
  have hZ : z=(C.re:ℂ)*cis (-(p/2)) := by
    rw [hCr]
    change z=(z*cis (p/2))*cis (-(p/2))
    rw [mul_assoc,←N21_2.cis_add,show p/2+ -(p/2)=0 by ring]
    simp [cis]
  have hpHalf : 0<Real.sin (p/2) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> unfold fullTurn at hp <;> linarith [hp.1,hp.2]
  have hNegative : C.re<0 := by
    have h:=congrArg Complex.im hZ
    rw [N21_3.cis_eq_trig] at h
    simp [Complex.mul_im,Real.sin_neg] at h
    by_contra! hn
    have hm:=mul_nonneg hn hpHalf.le
    nlinarith
  have hden : cis d-cis p≠0 := by
    intro h
    apply hvP
    rw [←hV,←hP,N21_2.cis_add,N21_2.cis_add,sub_eq_zero.1 h]
  have hdenW : cis w*cis d-cis w*cis p≠0 := by
    rw [←mul_sub]
    exact mul_ne_zero hw0 hden
  have hInv : o.inv (cis v)=z*cis p*(cis d-1)/(cis d-cis p) := by
    unfold Opening.inv
    rw [←hV,←hP,N21_2.cis_add,N21_2.cis_add,hstar]
    apply (div_eq_div_iff hdenW hden).2
    ring
  have hNum : cis d-1=cis (d/2)*(2*I*(Real.sin (d/2):ℂ)) := by
    simpa [cis,Complex.exp_zero] using cis_difference d 0
  have hSin : Real.sin ((d-p)/2)≠0 := by
    intro h
    apply hden
    rw [cis_difference,h]
    simp
  have hFactor : z*cis p*cis (d/2)=(C.re:ℂ)*cis ((d+p)/2) := by
    rw [hCr]
    change z*cis p*cis (d/2)=(z*cis (p/2))*cis ((d+p)/2)
    simp only [mul_assoc,←N21_2.cis_add]
    congr 2
    ring
  have hResult : o.inv (cis v)=
      ((C.re*Real.sin (d/2)/Real.sin ((d-p)/2):ℝ):ℂ) := by
    rw [hInv,Complex.ofReal_div,Complex.ofReal_mul]
    apply (div_eq_div_iff hden (Complex.ofReal_ne_zero.2 hSin)).2
    rw [hNum,cis_difference d p]
    calc
      _ = (z*cis p*cis (d/2)) * (2*I*(Real.sin (d/2):ℂ)) * (Real.sin ((d-p)/2):ℂ) := by ring
      _ = _ := by rw [hFactor];ring
  have hLoc : o.location (0:Fin 1)=C.re*Real.sin (d/2)/Real.sin ((d-p)/2) := by
    change (o.inv (cis v)).re=_
    rw [hResult,Complex.ofReal_re]
  have hSinD : 0<Real.sin (d/2) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> unfold fullTurn at hd' <;> linarith [hd'.1,hd'.2]
  have hTop : C.re*Real.sin (d/2)<0:=mul_neg_of_neg_of_pos hNegative hSinD
  refine ⟨?_,?_,hdp⟩
  · intro h
    rw [hLoc]
    exact div_pos_of_neg_of_neg hTop (Real.sin_neg_of_neg_of_neg_pi_lt
      (by linarith) (by unfold fullTurn at hp;linarith [hp.2,hd'.1]))
  · intro h
    rw [hLoc]
    exact div_neg_of_neg_of_pos hTop (Real.sin_pos_of_pos_of_lt_pi
      (by linarith) (by unfold fullTurn at hd';linarith [hd'.2,hp.1]))

end IGBlueprint.Lib.N25_6
