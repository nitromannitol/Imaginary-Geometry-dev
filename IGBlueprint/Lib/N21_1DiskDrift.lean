import IGBlueprint.Lib.N21_1Drift

set_option autoImplicit false
noncomputable section

open Complex Set
open scoped Real

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N21_1

/-- A force factor at a noncontact mark, in the complex radial drift.
The two terms come respectively from motion of the image point and
from the paired driver and mark angular increments. -/
theorem radial_force_drift (x : ℂ) (θ : ℝ) (hx : x≠1)
    (hy : cis θ*x≠1) (hs : cis θ≠1) :
    radQ x*(cis θ*x/(1-cis θ*x)+1/2)+
      I*(Real.cot (θ/2):ℂ)*(radQ (cis θ*x)-radQ x)/2=1/2 := by
  have h1 : 1-cis θ*x≠0 := sub_ne_zero.2 hy.symm
  have he : cis θ*x/(1-cis θ*x)+1/2=radQ (cis θ*x)/2 := by
    unfold radQ
    field_simp
    ring
  rw [he,I_cot_half θ hs]
  have hh := radQ_bracket x (cis θ) hx hy hs
  linear_combination hh/2

/-- The variance correction and the driver factor together give the
constant real contribution of the driving angle. -/
theorem radial_driver_drift (x : ℂ) (hx : x≠1) :
    radQ x*(2*x/(1-x)+1)-2*x*(2/(1-x)^2)=1 := by
  have h1 : 1-x≠0 := sub_ne_zero.2 hx.symm
  have he : 2*x/(1-x)+1=radQ x := by unfold radQ;field_simp;ring
  rw [he,← pow_two]
  exact radQ_sq_sub x hx

/-- The full complex drift of the survivor mean's analytic expression.
Here `x = g(z) exp(-i w)` and `y_i = x exp(i(w-v_i))`. The drift of the
image map, the driving and marked angles, the Itô correction and both
normalized logarithms are included. -/
def diskComplexDrift (a : CircleWord) (q b : ℝ) (x : ℂ) : ℂ :=
  let s : ℂ := Real.sqrt q
  let y (i : a.Idx) := cis (a.w-a.v i)*x
  let c (i : a.Idx) : ℂ := Real.cot ((a.w-a.v i)/2)
  (-I)*radQ x*(s*b+(∑ i,a.ρ i*c i)/2)/s+
    (∑ i : a.Idx,I*a.ρ i*c i*radQ (y i))/(2*s)+
    2/s*x/(1-x)*radQ x+
    (∑ i : a.Idx,a.ρ i*y i/(1-y i))*radQ x/s-
    s/2*x*(2/(1-x)^2)+
    ((a.strength q:ℂ)+I*b)*radQ x-(chi q:ℂ)*(radQ x+x*(2/(1-x)^2))

/-- The complex drift is real. Its imaginary part, which is the actual
survivor mean drift, vanishes for every signed force word, including
zero total and all noncontact configurations. -/
theorem diskComplexDrift_eq {a : CircleWord} {q b : ℝ} (hq : 0<q) {x : ℂ}
    (hx : x≠1) (hy : ∀ i : a.Idx,cis (a.w-a.v i)*x≠1)
    (hs : ∀ i : a.Idx,cis (a.w-a.v i)≠1) :
    diskComplexDrift a q b x = (1+(a.total:ℂ)/2)/(Real.sqrt q:ℂ) := by
  let s : ℂ := Real.sqrt q
  let y (i : a.Idx) := cis (a.w-a.v i)*x
  let c (i : a.Idx) : ℂ := Real.cot ((a.w-a.v i)/2)
  have hsn : s≠0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hq)
  have hχ : (chi q:ℂ)=2/s-s/2 := by simp only [chi,QuantumZipper.chiC,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,s]
  have hα : (a.strength q:ℂ)=(chi q:ℂ)+(2+(a.total:ℂ))/(2*s) := by
    simp only [CircleWord.strength,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,s]
  have hsum : (a.total:ℂ)=∑ i : a.Idx,(a.ρ i:ℂ) := by simp [CircleWord.total]
  have hh : (∑ i : a.Idx,(a.ρ i:ℂ)*(radQ x*(y i/(1-y i)+1/2)+
      I*c i*(radQ (y i)-radQ x)/2))=(a.total:ℂ)/2 := by
    simp_rw [show ∀ i : a.Idx,radQ x*(y i/(1-y i)+1/2)+I*c i*(radQ (y i)-radQ x)/2=1/2 from
      fun i => radial_force_drift x (a.w-a.v i) hx (hy i) (hs i)]
    rw [hsum,← Finset.sum_mul]
    ring
  have hd := radial_driver_drift x hx
  change -I*radQ x*(s*b+(∑ i : a.Idx,(a.ρ i:ℂ)*c i)/2)/s+
    (∑ i : a.Idx,I*a.ρ i*c i*radQ (y i))/(2*s)+2/s*x/(1-x)*radQ x+
    (∑ i : a.Idx,a.ρ i*y i/(1-y i))*radQ x/s-s/2*x*(2/(1-x)^2)+
    ((a.strength q:ℂ)+I*b)*radQ x-(chi q:ℂ)*(radQ x+x*(2/(1-x)^2)) = (1+(a.total:ℂ)/2)/s
  rw [hα,hχ]
  have he : (∑ i : a.Idx,(a.ρ i:ℂ)*(radQ x*(y i/(1-y i)+1/2)+I*c i*(radQ (y i)-radQ x)/2))=
      (∑ i : a.Idx,a.ρ i*y i/(1-y i))*radQ x+(a.total:ℂ)*radQ x/2+
      (∑ i : a.Idx,I*a.ρ i*c i*radQ (y i))/2-I*radQ x*(∑ i : a.Idx,a.ρ i*c i)/2 := by
    rw [hsum]
    simp only [Finset.sum_mul,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hh
  calc
    _ = (radQ x*(2*x/(1-x)+1)-2*x*(2/(1-x)^2))/s +
        ((∑ i : a.Idx,a.ρ i*y i/(1-y i))*radQ x+(a.total:ℂ)*radQ x/2+
          (∑ i : a.Idx,I*a.ρ i*c i*radQ (y i))/2-I*radQ x*(∑ i : a.Idx,a.ρ i*c i)/2)/s := by
      field_simp [hsn,sub_ne_zero.2 hx.symm]
      ring
    _ = _ := by rw [hd,hh];ring

end IGBlueprint.Lib.N21_1Pair
