import IGBlueprint.Lib.N72_8FinTsdMap

/-!
# Node 72.8, `SideStep`: the argument of the transition is 0 on the diameter

`Std.arg_turn`: by reflection the argument has a limit in `2π ℤ` at each point of the diameter. `Std.arg_zero`: **the limit is 0**, because it is 0 on the positive side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tsd

open IGBlueprint IGBlueprint.Lib

/-- The argument of the transition. -/
def bg (p : Pocket) (Γ : ℂ → ℂ) (a : ℂ → ℝ) (z : ℂ) : ℝ := a z - p.arg (iv p (Γ z))

namespace Std

variable {p : Pocket} {C : Curve} {Γ : ℂ → ℂ} {a : ℂ → ℝ} {r : ℝ} (S : Std p C Γ a r)
include S

theorem arg_turn {x : ℝ} (hx : x ∈ Ioo (-r) r) : ∃ n : ℤ, Tendsto (bg p Γ a) (𝓝[H] (x : ℂ)) (𝓝 (n * (2 * π))) := by
  obtain ⟨ε, hε, h1⟩ := S.near_dom x hx
  obtain ⟨ρ, hρ, hρε, h2, h3⟩ : ∃ ρ > 0, ρ < ε ∧ -r ≤ x - ρ ∧ x + ρ ≤ r := by
    obtain ⟨ρ, a1, a2⟩ := exists_between (show 0 < min ε (min (x + r) (r - x)) from lt_min hε (lt_min (by linarith [hx.1]) (by linarith [hx.2])))
    have a3 := a2.trans_le (min_le_right _ _)
    exact ⟨ρ, a1, a2.trans_le (min_le_left _ _), by linarith [a3.trans_le (min_le_left _ _)], by linarith [a3.trans_le (min_le_right _ _)]⟩
  set D := wd p Γ r ∪ Complex.ofReal '' Ioo (-r) r with hD
  have m1 : ∀ z ∈ halfDisk ρ, z + x ∈ wd p Γ r := fun z hz => h1 ⟨by have h : 0 < z.im := hz.1; show 0 < (z + x).im; simpa using h, by
    have h4 : ‖z‖ < ρ := by simpa using hz.2
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact h4.trans hρε⟩
  have m2 : ∀ y ∈ Ioo (-ρ) ρ, ((y : ℂ) + x) ∈ Complex.ofReal '' Ioo (-r) r := fun y hy => ⟨y + x, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by push_cast; ring⟩
  have m3 : ∀ z ∈ N62_8Fin.base ρ, z + x ∈ D := fun z hz => by
    rcases hz.1.eq_or_lt with h0 | h0
    · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h0])
      have h4 : ‖z‖ < ρ := hz.2
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h4
      rw [e]; exact Or.inr (m2 _ h4)
    · exact Or.inl (m1 z ⟨h0, by simpa using hz.2⟩)
  have tc : Continuous fun z : ℂ => z + x := by fun_prop
  set Ξ : ℂ → ℂ := fun z => (iv p ∘ Γ) (z + x) with hΞ
  have hlift : Lift (halfDisk ρ) Ξ fun z => bg p Γ a (z + x) := ⟨S.tr_lift.1.comp tc.continuousOn m1, fun z hz => by
    rw [hΞ, deriv_comp_add_const]; exact S.tr_lift.2 _ (m1 z hz)⟩
  obtain ⟨G, δ, n, hδ, hδr, hG, -, hGd, -, key⟩ := N66_1Fin.wall_core N66_1Fin.plate_id (Ξ := Ξ) (α := fun z => bg p Γ a (z + x)) hρ
    (S.tr_cont.comp tc.continuousOn m3) (S.tr_diff.comp (by fun_prop) m1)
    (fun z hz z' hz' e => add_right_cancel (S.tr_inj (Or.inl (m1 z hz)) (Or.inl (m1 z' hz')) e))
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, S.tr_maps (m1 z hz), rfl⟩)
    (fun y hy => by
      rintro ⟨z, hz, e⟩
      obtain ⟨y', hy', e'⟩ := m2 y hy
      have h5 : 0 < z.im := hz
      rw [show z = Ξ y from e, hΞ] at h5
      simp only [Function.comp, ← e'] at h5
      rw [(S.real_val hy').1] at h5; exact lt_irrefl _ h5) hlift
  refine ⟨n, ?_⟩
  have h6 : Tendsto (fun z => bg p Γ a (z + x)) (𝓝[halfDisk δ] ((0 : ℝ) : ℂ)) (𝓝 (0 + (0 + n * (2 * π)))) :=
    (((N66_1Fin.arg_lim hδ hG hGd).add_const (n * (2 * π))).const_add 0).congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (key z hz).symm)
  rw [zero_add, zero_add] at h6
  have h7 : Tendsto (fun z : ℂ => z - x) (𝓝[H] (x : ℂ)) (𝓝[halfDisk δ] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun z : ℂ => z - x := by fun_prop
      have h8 := this.tendsto (x : ℂ)
      rw [sub_self] at h8
      rw [Complex.ofReal_zero]; exact h8.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hδ)] with z hz hz'
      exact ⟨by have h : 0 < z.im := hz; show 0 < (z - x).im; simpa using h, by rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hz'⟩
  refine (h6.comp h7).congr fun z => ?_
  simp [Function.comp]

theorem arg_pos {x : ℝ} (hx : x ∈ Ioo 0 r) : Tendsto (bg p Γ a) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hxr : x ∈ Ioo (-r) r := ⟨by linarith [hx.1, S.rad], hx.2⟩
  obtain ⟨ε, hε, h1⟩ := S.near_dom x hxr
  obtain ⟨h2, h3, -⟩ := S.real_val hxr
  have e : (iv p ∘ Γ) x = (((iv p (Γ x)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using h2)
  have h4 : ∀ᶠ z in 𝓝[H] (x : ℂ), z ∈ wd p Γ r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hε)] with z hz hz' using h1 ⟨hz, hz'⟩
  have h5 : Tendsto (iv p ∘ Γ) (𝓝[H] (x : ℂ)) (𝓝[H] (((iv p (Γ x)).re : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h4.mono fun z hz => S.tr_maps hz⟩
    have h6 := (S.tr_cont x (Or.inr ⟨x, hxr, rfl⟩)).tendsto
    rw [e] at h6
    exact h6.mono_left (nhdsWithin_le_of_mem (h4.mono fun z hz => Or.inl hz))
  have h7 : (iv p (Γ x)).re ∈ p.side.ray := by rw [S.K.side]; show 0 < (1 : ℝ) * _; linarith [h3.1 hx.1]
  have h8 := (S.arg0 x hx).sub ((S.K.hp.2.2.2.2.2.2.2.2.2.2 _ h7).comp h5)
  rw [sub_zero] at h8
  exact h8

/-- **The argument tends to 0 at each point of the diameter.** -/
theorem arg_zero {x : ℝ} (hx : x ∈ Ioo (-r) r) : Tendsto (bg p Γ a) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hr := S.rad
  set L : ℝ → ℝ := fun x => extendFrom H (bg p Γ a) (x : ℂ) with hL
  have hv : ∀ {x : ℝ} {c : ℝ}, Tendsto (bg p Γ a) (𝓝[H] (x : ℂ)) (𝓝 c) → L x = c := fun h => extendFrom_eq real_cl h
  have hc : ContinuousOn L (Ioo (-r) r) := by
    have h1 : ContinuousOn (extendFrom H (bg p Γ a)) (Complex.ofReal '' Ioo (-r) r) := by
      refine continuousOn_extendFrom (by rintro _ ⟨x, -, rfl⟩; exact real_cl) ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := S.arg_turn hx
      exact ⟨_, hn⟩
    exact h1.comp Complex.continuous_ofReal.continuousOn (mapsTo_image _ _)
  obtain ⟨n, hn⟩ := S.arg_turn hx
  have hp : r / 2 ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have h0 : L (r / 2) = 0 := hv (S.arg_pos ⟨by linarith, by linarith⟩)
  suffices n = 0 by rw [this] at hn; simpa using hn
  by_contra hne
  -- a value between would be taken
  have hI : (L '' Ioo (-r) r).OrdConnected := (isPreconnected_Ioo.image L hc).ordConnected
  have m0 : (0 : ℝ) ∈ L '' Ioo (-r) r := ⟨_, hp, h0⟩
  have mn : (n : ℝ) * (2 * π) ∈ L '' Ioo (-r) r := ⟨x, hx, hv hn⟩
  have bad : ∀ s : ℝ, |s| = π → s ∉ L '' Ioo (-r) r := by
    rintro s hs ⟨y, hy, e⟩
    obtain ⟨m, hm⟩ := S.arg_turn hy
    rw [hv hm] at e
    rw [← e, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hs
    have h2 : |(m : ℝ)| * 2 = 1 := by
      have := Real.pi_pos
      have h3 : (|(m : ℝ)| * 2 - 1) * π = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · exact absurd h this.ne'
    have h4 : |m| * 2 = 1 := by exact_mod_cast h2
    omega
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne hne with h | h
  · have h5 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    exact bad (-π) (by rw [abs_neg, abs_of_pos hπ]) (hI.out mn m0 ⟨by nlinarith, by linarith⟩)
  · have h5 : (1 : ℝ) ≤ n := by exact_mod_cast h
    exact bad π (abs_of_pos hπ) (hI.out m0 mn ⟨hπ.le, by nlinarith⟩)

end Std

end IGBlueprint.Lib.N72_8Fin.Tsd
