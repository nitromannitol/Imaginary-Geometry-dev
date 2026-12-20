import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace IGBlueprint.Lib.N59_2

/-- Through order three, derivatives of the Jacobian-weighted composition
are bounded by the sum of derivatives of the original test. The map and
weight bounds need hold only at the evaluation point. -/
theorem weighted_comp_derivative_le {g f w : ℂ→ℂ} {U : Set ℂ} {x : ℂ}
    (hU : IsOpen U) (hx : x∈U) (hg : ContDiff ℝ 3 g)
    (hf : ContDiffOn ℝ 3 f U) (hw : ContDiffOn ℝ 3 w U)
    {D : ℝ} (hD : 1≤D) (hfD : ∀ j : ℕ, 1≤j → j≤3 → ‖iteratedFDeriv ℝ j f x‖≤D)
    (hwD : ∀ j : ℕ, j≤3 → ‖iteratedFDeriv ℝ j w x‖≤D)
    {n : ℕ} (hn : n≤3) :
    ‖iteratedFDeriv ℝ n (fun y => w y*g (f y)) x‖ ≤
      48*D^4*∑ j : Fin 4, ‖iteratedFDeriv ℝ j.val g (f x)‖ := by
  let C := ∑ j : Fin 4, ‖iteratedFDeriv ℝ j.val g (f x)‖
  have hC : 0≤C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hD0 : 0≤D := le_trans zero_le_one hD
  have hdiffF : ContDiffAt ℝ 3 f x := hf.contDiffAt (hU.mem_nhds hx)
  have hdiffW : ContDiffAt ℝ 3 w x := hw.contDiffAt (hU.mem_nhds hx)
  have hEq (v : ℂ→ℂ) (j : ℕ) (hj : j≤3) (hv : ContDiffAt ℝ 3 v x) :
      iteratedFDerivWithin ℝ j v U x = iteratedFDeriv ℝ j v x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn (hv.of_le (by exact_mod_cast hj)) hx
  have hcomp (j : ℕ) (hj : j≤3) :
      ‖iteratedFDeriv ℝ j (g ∘ f) x‖≤6*D^3*C := by
    have ha := norm_iteratedFDerivWithin_comp_le hg.contDiffOn hf (N:=3)
      (n:=j) (t:=univ) (by exact_mod_cast hj) uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hx
      (C:=C) (D:=D)
      (fun i hi => by
        rw [iteratedFDerivWithin_univ]
        exact Finset.single_le_sum (f:=fun j : Fin 4 => ‖iteratedFDeriv ℝ j.val g (f x)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ ⟨i,by omega⟩))
      (fun i hi hij => by
        rw [hEq f i (hij.trans hj) hdiffF]
        exact (hfD i hi (hij.trans hj)).trans (by simpa using pow_le_pow_right₀ hD hi))
    rw [hEq (g∘f) j hj (hg.contDiffAt.comp x hdiffF)] at ha
    have hfac : (j.factorial:ℝ)≤6 := by exact_mod_cast (Nat.factorial_le hj)
    have hpow := pow_le_pow_right₀ hD hj
    calc
      _ ≤ (j.factorial:ℝ)*C*D^j := ha
      _ ≤ 6*C*D^3 := mul_le_mul (mul_le_mul_of_nonneg_right hfac hC) hpow (by positivity) (by positivity)
      _ = _ := by ring
  have hmult := norm_iteratedFDerivWithin_mul_le hw (hg.contDiffOn.comp hf (mapsTo_univ _ _))
    hU.uniqueDiffOn hx (n:=n) (by exact_mod_cast hn : (n:ℕ∞ω)≤3)
  rw [hEq _ n hn (hdiffW.mul (hg.contDiffAt.comp x hdiffF))] at hmult
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*‖iteratedFDerivWithin ℝ i w U x‖*
      ‖iteratedFDerivWithin ℝ (n-i) (g∘f) U x‖ := hmult
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*D*(6*D^3*C) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i≤3 := by have := Finset.mem_range.1 hi; omega
      have hj : n-i≤3 := by omega
      rw [hEq w i hi' hdiffW,hEq (g∘f) (n-i) hj (hg.contDiffAt.comp x hdiffF)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hwD i hi') (by positivity))
        (hcomp (n-i) hj) (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^n*D*(6*D^3*C) := by
      rw [←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _ := by
      have hpow : (2:ℝ)^n≤8 := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) hn)
      calc _ ≤ 8*D*(6*D^3*C) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hD0) (by positivity)
           _ = _ := by ring

end IGBlueprint.Lib.N59_2
