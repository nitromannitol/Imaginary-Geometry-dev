import IGBlueprint.Lib.N66_1FinRArm

/-!
# Node 66.1, `ReadStep`: one number of turns on each excursion

`RidAt`: near the time `t` the bank `J` has the heights of the colour `s` with `n` turns in the cover, and side charts. `RidAt.unique`: the number is
determined. `rid_const`: on a connected set of times there is one number.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib

variable {k : ℝ} {u : ℂ} {h : HField} {J : Curve} {a : ℝ → ℝ → ℝ} {s : Side} {t : ℝ} {n m : ℤ}

/-- Heights with `n` turns near the time `t`. -/
def RidAt (k : ℝ) (u : ℂ) (h : HField) (J : Curve) (a : ℝ → ℝ → ℝ) (s : Side) (n : ℤ) (t : ℝ) : Prop :=
  ∀ᶠ r in 𝓝 t, Cbk k u h (reoff (cp J a) (offs k s n)) r ∧ Sided H (cp J a) r

theorem offs_inj (hk : flowing k) (e : offs k s n = offs k s m) : n = m := by
  have h1 := N62_8Fin.chi_pos hk
  unfold offs at e
  have h2 : ((n : ℝ) - m) * (2 * π * chi k) = 0 := by linarith
  have h3 : (2 * π * chi k) ≠ 0 := by positivity
  have h4 := (mul_eq_zero.1 h2).resolve_right h3
  exact_mod_cast sub_eq_zero.1 h4

theorem RidAt.unique (hk : flowing k) (h1 : RidAt k u h J a s n t) (h2 : RidAt k u h J a s m t) : n = m :=
  offs_inj (s := s) hk (h1.self_of_nhds.1.off_eq h2.self_of_nhds.1 h1.self_of_nhds.2)

theorem rid_const (hk : flowing k) {I : Set ℝ} (hI : IsPreconnected I) (hne : I.Nonempty) (hr : ∀ t ∈ I, ∃ n, RidAt k u h J a s n t) :
    ∃ n, ∀ t ∈ I, RidAt k u h J a s n t := by
  classical
  choose! N hN using hr
  have hc : ContinuousOn N I := fun t ht => by
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => N t) continuousWithinAt_const ?_ rfl
    have h1 := (hN t ht).eventually_nhds
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with r hr hrI
    exact (hN r hrI).unique hk hr
  obtain ⟨t₀, ht₀⟩ := hne
  refine ⟨N t₀, fun t ht => ?_⟩
  have := hI.constant hc ht ht₀
  rw [← this]; exact hN t ht

end IGBlueprint.Lib.N66_1Fin
