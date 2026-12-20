import IGBlueprint.Lib.SemimartExit

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N21_3
open Semimart

theorem abs_at_capped_hit {Ω : Type} {B : ℝ≥0 → Ω → ℝ}
    (hBc : ∀ x,Continuous fun t=>B t x) (hB0 : ∀ x,B 0 x=0)
    {R : ℝ} (hR : 0<R) (T : ℝ≥0) (t : ℝ≥0) (x : Ω) :
    |B (min t (hitTime (fun t x=>B t x/R) T x)) x|≤R := by
  let Y (t : ℝ≥0) (x : Ω) := B t x/R
  let τ := hitTime Y T x
  have hc (x : Ω) : Continuous fun t=>Y t x := (hBc x).div_const _
  have hpre (u : ℝ≥0) (hu : u<τ) : |B u x|≤R := by
    have hh := abs_lt_of_lt_hitTime hc (T:=T) (ω:=x) hu
    change |B u x/R|<1 at hh
    rw [abs_div,abs_of_pos hR,div_lt_iff₀ hR,one_mul] at hh
    exact hh.le
  change |B (min t τ) x|≤R
  by_cases hτ : τ=0
  · simp [hτ,hB0,hR.le]
  · have hs : IsClosed {u : ℝ≥0| |B u x|≤R} := isClosed_le (hBc x).abs continuous_const
    have hsub : Iio τ ⊆ {u : ℝ≥0| |B u x|≤R} := fun u hu=>hpre u hu
    have hh := (closure_minimal hsub hs : closure (Iio τ) ⊆ _)
    rw [closure_Iio' (show (Iio τ).Nonempty from ⟨0,pos_iff_ne_zero.2 hτ⟩)] at hh
    exact hh (mem_Iic.2 (min_le_right _ _))

theorem hitTime_eq_cap_of_bound {Ω : Type} {B : ℝ≥0 → Ω → ℝ}
    (hBc : ∀ x,Continuous fun t=>B t x) {R : ℝ} (hR : 0<R)
    (T : ℝ≥0) (x : Ω) (hb : ∀ t≤T,|B t x|<R) :
    hitTime (fun t x=>B t x/R) T x=T := by
  let Y (t : ℝ≥0) (x : Ω) := B t x/R
  have hc (x : Ω) : Continuous fun t=>Y t x := (hBc x).div_const _
  have hn : ¬ MathFin.exitTime Y 1 x ≤ (T:WithTop ℝ≥0) := by
    intro he
    obtain ⟨u,hu,hab⟩ := (MathFin.exitTime_le_iff hc 1 T x).1 he
    have hh := hb u hu.2
    have hab' : 1≤|Y u x| := by exact_mod_cast hab
    change 1≤|B u x/R| at hab'
    rw [abs_div,abs_of_pos hR,le_div_iff₀ hR,one_mul] at hab'
    exact (not_le.2 hh) hab'
  apply WithTop.coe_injective
  rw [coe_hitTime]
  exact min_eq_right (le_of_lt (lt_of_not_ge hn))

end IGBlueprint.Lib.N21_3
