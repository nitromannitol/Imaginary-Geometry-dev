import IGBlueprint.Lib.N69_2FinCht
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N63_1FinLvt
import IGBlueprint.Lib.N72_10Fin

/-!
# Node 69.2: the field of a copy

`fld_eq`: the inward field of a copy, read with the lift `argV`, is `fldV`. `fld_out`: its outward form is the field of the slit in the coordinate of the copy.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N59_2Fin (hf)

variable {a : Arrival} {i : ℕ} {Ψ : SphereMap} {u : ℂ} {S : Curve} {l : ℝ} {K : ℝ} {g : HField}

theorem Conf_comp {f g : ℂ → ℂ} (hf : Conf f) (hg : Conf g) : Conf (f ∘ g) :=
  ⟨hf.hol.comp hg.hol hg.maps, hf.inj.comp hg.inj hg.maps, hf.maps.comp hg.maps⟩

/-- The outward field in the coordinate of a copy. -/
def outV (a : Arrival) (i : ℕ) : HField := coordField hWin (localCoord (Rm a i)) (alp a i) (chi a.k) a.unzipped

theorem fldV_eq : fldV a i = signedIn a.k (shift (outV a i) (-(a.θ * chi a.k))) := rfl

section Fld

variable (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0)
include hz hg

theorem beta_cont : ContinuousOn (fun z => a.stem.hydroArg (localCoord (Rm a i) z) + alp a i z) H := (slit_arg hz hg).1

/-- The outward field without the angle. -/
theorem out_plain : shift (outV a i) (-(a.θ * chi a.k)) = pullAdd hWin (hf a.stem ∘ localCoord (Rm a i))
    (fun z => -chi a.k * (a.stem.hydroArg (localCoord (Rm a i) z) + alp a i z)) a.h := by
  have c1 := hf_conf hz
  have c2 := mob_conf (Rm_mob hg)
  have hA := (N63_6Fin.slit_lift hz).1.1
  have h0 : a.unzipped = shift (pullAdd hWin (hf a.stem) (fun z => -chi a.k * a.stem.hydroArg z) a.h) (a.θ * chi a.k) := by
    have h1 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := hf a.stem) (g := fun z => -chi a.k * a.stem.hydroArg z)
      (g' := fun z => -chi a.k * a.stem.hydroArg z) c1.hol c1.inj c1.maps (continuousOn_const.mul hA) (a.θ * chi a.k) 0 (fun z _ => by simp) a.h
    rw [sub_zero] at h1; exact h1
  have h2 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := localCoord (Rm a i)) (g := fun z => -chi a.k * alp a i z)
    (g' := fun z => -chi a.k * alp a i z) c2.hol c2.inj c2.maps (continuousOn_const.mul (alp_lift hg).1) (a.θ * chi a.k) 0 (fun z _ => by simp)
    (pullAdd hWin (hf a.stem) (fun z => -chi a.k * a.stem.hydroArg z) a.h)
  have h3 : outV a i = shift (pullAdd hWin (localCoord (Rm a i)) (fun z => -chi a.k * alp a i z)
      (pullAdd hWin (hf a.stem) (fun z => -chi a.k * a.stem.hydroArg z) a.h)) (a.θ * chi a.k) := by
    unfold outV coordField; rw [h0, h2, sub_zero]
  have h4 := N42_1Fin.Conf.pullAdd_comp (a := fun z => -chi a.k * a.stem.hydroArg z) (b := fun z => -chi a.k * alp a i z) c1 c2 (continuousOn_const.mul hA)
    (continuousOn_const.mul (alp_lift hg).1) a.h
  rw [h3, h4]
  rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  exact N42_1Fin.pullAdd_congr (fun _ _ => rfl) (fun z _ => by ring) _

end Fld

/-- **The outward form of the field of a copy.** -/
theorem fld_out (hk : a.k = dual K) : shift (centeredOut a.k (fldV a i)) (a.θ * chi a.k) = outV a i := by
  rw [fldV_eq, hk, N63_1Fin.out_in, N25_2Pin.shift_shift, neg_add_cancel, N25_2Pin.shift_zero]

/-- **The inward field of a copy.** -/
theorem fld_eq (hK : 0 < K) (hk : a.k = dual K) (hh : a.h = centeredOut (dual K) g) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0)
    (hU : Unfold u a S l Ψ) : coordField hWin (localCoord (coverIn u ∘ chtV a i Ψ)) (argV a i) (chi K) g = fldV a i := by
  have hJ := N43_3Fin.conf_J
  set G := hf a.stem ∘ localCoord (Rm a i) with hG
  have cG : Conf G := Conf_comp (hf_conf hz) (mob_conf (Rm_mob hg))
  have hβ := beta_cont hz hg
  set β := fun z => a.stem.hydroArg (localCoord (Rm a i) z) + alp a i z with hβ'
  have harg : ContinuousOn Complex.arg H := fun z hz => (Complex.continuousAt_arg (.inr (show 0 < z.im from hz).ne')).continuousWithinAt
  have b1 : ContinuousOn (fun z : ℂ => chi a.k * (2 * z.arg - π)) H := continuousOn_const.mul ((continuousOn_const.mul harg).sub continuousOn_const)
  have b2 : ContinuousOn (fun z : ℂ => chi a.k * (π - 2 * z.arg)) H := continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul harg))
  have b3 : ContinuousOn (fun z => -chi a.k * β z) H := continuousOn_const.mul hβ
  have e1 : shift (outV a i) (-(a.θ * chi a.k)) = pullAdd hWin ((fun z : ℂ => -z⁻¹) ∘ G) (fun z => chi a.k * (2 * (G z).arg - π) + -chi a.k * β z) (-g) := by
    rw [out_plain hz hg, hh, ← hk]
    exact N42_1Fin.Conf.pullAdd_comp hJ cG b1 b3 (-g)
  have cJ := Conf_comp hJ cG
  have b4 : ContinuousOn (fun z => chi a.k * (2 * (G z).arg - π) + -chi a.k * β z) H := (b1.comp cG.hol.continuousOn cG.maps).add b3
  have e2 := N34_5FinDsk.pull_neg (U := hWin) (V := hWin) (b := fun z => chi a.k * (2 * (G z).arg - π) + -chi a.k * β z) cJ.hol cJ.inj cJ.maps b4 g
  have b5 : ContinuousOn (fun z => -(chi a.k * (2 * (G z).arg - π) + -chi a.k * β z)) H := b4.neg
  rw [fldV_eq]
  unfold signedIn
  rw [e1, e2, neg_neg, N42_1Fin.Conf.pullAdd_comp cJ hJ b5 b2]
  unfold coordField
  have hF : EqOn (localCoord (coverIn u ∘ chtV a i Ψ)) (((fun z : ℂ => -z⁻¹) ∘ G) ∘ fun z : ℂ => -z⁻¹) H := fun z hz' => cht_coord hz hg hU hz'
  refine N42_1Fin.pullAdd_congr hF (fun z _ => ?_) g
  have h3 : chi a.k = -chi K := by rw [hk]; exact N72_10Fin.chi_neg_dual hK
  rw [h3]
  unfold argV
  simp only [hβ', hG, Function.comp_apply]
  ring

end IGBlueprint.Lib.N69_2Fin
