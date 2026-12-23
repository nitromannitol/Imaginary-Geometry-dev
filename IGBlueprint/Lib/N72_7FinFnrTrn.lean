import IGBlueprint.Lib.N72_7FinFnrEmb
import IGBlueprint.Lib.N72_7FinFnrLap
import IGBlueprint.Lib.N4_6PositiveReal

/-!
# Node 72.7, `GlueStep`: the turn of the lifted chart on the free line

`exists_tw2`: the joint argument of the increments of `em`, without injectivity on the line. `line_mm`: at a point of the line near which `em` is real and increasing, the turn `mm`
goes to `0`, not to another multiple of a full turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N4_2 (dd)
open IGBlueprint.Lib.N72_6Fin (dd_ne dd_same dd_mul up_sub conv_H conv_Hbar)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_cont em_diff em_exp em_near em_nonneg em_pos em_bij em_off)
open QuantumZipper (H Hbar)

/-- The pairs with different values, and the inner pairs. -/
def Ps (F : ℂ → ℂ) : Set (ℂ × ℂ) := {p | 0 ≤ p.1.im ∧ 0 ≤ p.2.im ∧ (F p.1 ≠ F p.2 ∨ (0 < p.1.im ∧ 0 < p.2.im))}

variable {W : Angle} {T : ℝ≥0} (g : AllGen W)
include g

theorem exists_tw2 : ∃ M : ℂ × ℂ → ℝ, ContinuousOn M (Ps (em W T)) ∧ (∀ p ∈ Ps (em W T), ArgOf (M p) (dd (em W T) p.1 p.2)) ∧ (∀ z ∈ H, M (z, z) = mm W T z) ∧
    ∃ R : ℝ, ∀ z w : ℂ, (z, w) ∈ Ps (em W T) → R < ‖w - z‖ → |M (z, w)| < π / 2 := by
  obtain ⟨Y, hY, hh⟩ := mm_high (T := T) g
  obtain ⟨C, hC⟩ := em_near (T := T) g
  set z₀ : ℂ := ((Y + 1 : ℝ) : ℂ) * Complex.I with hz₀
  have e0 : z₀.im = Y + 1 := by simp [hz₀]
  have h0 : z₀ ∈ H := show (0 : ℝ) < z₀.im by rw [e0]; linarith
  have h0' : (0 : ℝ) < z₀.im := h0
  have hSP : Ps (em W T) ⊆ Pr := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.elim (fun h => Or.inl fun e => h (by rw [e])) fun h => Or.inr h.1⟩
  have hin : ∀ {z w : ℂ}, 0 < z.im → 0 < w.im → (z, w) ∈ Ps (em W T) := fun h1 h2 => ⟨le_of_lt h1, le_of_lt h2, Or.inr ⟨h1, h2⟩⟩
  have hstar : ∀ p ∈ Ps (em W T), ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • (z₀, z₀) + s • p ∈ Ps (em W T) := fun p hp s hs => by
    rcases hs.2.lt_or_eq with h1 | h1
    · have e : ∀ u : ℂ, ((1 - s) • z₀ + s • u).im = (1 - s) * z₀.im + s * u.im := fun u => by simp
      have h2 : 0 < (1 - s) * z₀.im := mul_pos (by linarith) h0'
      refine hin (z := (1 - s) • z₀ + s • p.1) (w := (1 - s) • z₀ + s • p.2) ?_ ?_
      · rw [e]; have := mul_nonneg hs.1 hp.1; linarith
      · rw [e]; have := mul_nonneg hs.1 hp.2.1; linarith
    · rw [h1, sub_self, zero_smul, one_smul, zero_add]; exact hp
  have hnz : ∀ p ∈ Ps (em W T), dd (em W T) p.1 p.2 ≠ 0 := fun p hp => by
    by_cases e : p.1 = p.2
    · have h1 : 0 < p.1.im := hp.2.2.elim (fun h => absurd (by rw [e]) h) fun h => h.1
      rw [← e, dd_same]; exact em_nz g h1
    · rw [dd_ne e]
      refine div_ne_zero (sub_ne_zero.2 fun h1 => ?_) (sub_ne_zero.2 (Ne.symm e))
      exact hp.2.2.elim (fun h => h h1.symm) fun h => e ((em_bij g).injOn (show p.1 ∈ H from h.1) (show p.2 ∈ H from h.2) h1.symm)
  have hc := (dd_cont (em_cont (T := T) g) (em_diff g)).mono hSP
  obtain ⟨M, m1, m2, m3⟩ := exists_star (f := fun p : ℂ × ℂ => dd (em W T) p.1 p.2) hstar hc hnz (hin h0' h0') (a₀ := mm W T z₀) (by
    dsimp only; rw [dd_same]; exact mm_arg g h0)
  have hdg : ∀ z ∈ H, M (z, z) = mm W T z := fun z hz =>
    N5_3LiftBase.arg_lifts_eqOn (D := H) conv_H.isPreconnected (f := deriv (em W T)) (a := fun w => M (w, w)) (b := mm W T)
      (m1.comp (f := fun w : ℂ => (w, w)) (by fun_prop) fun w hw => hin hw hw) (mm_cont g)
      (fun z hz => by have := m3 (z, z) (hin hz hz); dsimp only at this; rwa [dd_same] at this) (fun z hz => mm_arg g hz) h0 m2 hz
  refine ⟨M, m1, m3, hdg, C, fun z w hzw hd => ?_⟩
  -- high pairs
  set N : Set ℂ := {z | Y < z.im} with hN
  have hNo : IsOpen N := isOpen_lt continuous_const Complex.continuous_im
  have hNc : Convex ℝ N := convex_halfSpace_im_gt Y
  have hNH : N ⊆ H := fun z hz => show (0 : ℝ) < z.im from hY.trans hz
  have hNP : N ×ˢ N ⊆ Ps (em W T) := fun p hp => hin (hNH hp.1) (hNH hp.2)
  have b1 : ∀ p ∈ N ×ˢ N, |M p| < π / 2 := small_on (hNc.prod hNc).isPreconnected (m1.mono hNP) (fun p hp => m3 p (hNP hp))
    (fun p hp => N72_7Fin.dd_pos hNc hNo ((em_diff g).mono hNH) (fun z hz => (hh z hz).2) hp.1 hp.2) (p₀ := (z₀, z₀)) ⟨by show Y < z₀.im; rw [e0]; linarith, by show Y < z₀.im; rw [e0]; linarith⟩
    (by rw [m2]; exact (hh z₀ (by rw [e0]; linarith)).1)
  have b2 : ∀ z ∈ Hbar, ∀ w ∈ Hbar, z ≠ w → ‖dd (em W T) z w - 2 * π‖ ≤ 2 * C / ‖w - z‖ := fun z hz w hw hne => by
    have hs : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have e : dd (em W T) z w - 2 * π = ((em W T w - 2 * π * w) - (em W T z - 2 * π * z)) / (w - z) := by rw [dd_ne hne]; field_simp; ring
    rw [e, norm_div]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith [hC z hz, hC w hw])
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have hz : (0 : ℝ) ≤ z.im := hzw.1
  have hw : (0 : ℝ) ≤ w.im := hzw.2.1
  have hne : z ≠ w := fun e => by rw [e, sub_self, norm_zero] at hd; linarith
  set r : ℝ → ℂ × ℂ := fun τ => (z + τ * Complex.I, w + τ * Complex.I) with hr
  have im1 : ∀ (u : ℂ) (τ : ℝ), (u + τ * Complex.I).im = u.im + τ := fun u τ => by simp
  have hrP : ∀ τ : ℝ, 0 ≤ τ → r τ ∈ Ps (em W T) := fun τ hτ => by
    rcases hτ.eq_or_lt with h | h
    · rw [← h]; simpa [hr] using hzw
    · exact hin (by rw [im1]; linarith) (by rw [im1]; linarith)
  have hcr : Continuous r := by unfold r; fun_prop
  have h1 := small_on (C := Ici (0 : ℝ)) isPreconnected_Ici (M := fun τ => M (r τ)) (f := fun τ => dd (em W T) (r τ).1 (r τ).2) (m1.comp hcr.continuousOn fun τ hτ => hrP τ hτ)
    (fun τ hτ => m3 _ (hrP τ hτ)) (fun τ hτ => by
      have h2 := b2 _ (hrP τ hτ).1 _ (hrP τ hτ).2.1 fun e => hne (add_right_cancel e)
      have h3 : (r τ).2 - (r τ).1 = w - z := by simp [hr]
      rw [h3] at h2
      have h4 : 2 * C / ‖w - z‖ < 2 * π := by
        rw [div_lt_iff₀ (hC0.trans_lt hd)]
        nlinarith [Real.pi_gt_three, hC0.trans_lt hd]
      have h5 := (Complex.abs_re_le_norm _).trans_lt (h2.trans_lt h4)
      rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.sub_re, Complex.ofReal_re] at h5
      linarith [(abs_lt.1 h5).1]) (p₀ := Y + 1) (show (0 : ℝ) ≤ Y + 1 by linarith) (b1 _ ⟨by show Y < (z + ((Y + 1 : ℝ) : ℂ) * Complex.I).im; rw [im1]; linarith,
        by show Y < (w + ((Y + 1 : ℝ) : ℂ) * Complex.I).im; rw [im1]; linarith⟩) 0 (le_refl (0 : ℝ))
  simpa [hr] using h1

/-- Two points of the line with real values in the same order: the joint argument is `0`. -/
theorem pair_zero {M : ℂ × ℂ → ℝ} (m1 : ContinuousOn M (Ps (em W T))) (m2 : ∀ p ∈ Ps (em W T), ArgOf (M p) (dd (em W T) p.1 p.2)) {R : ℝ}
    (m4 : ∀ z w : ℂ, (z, w) ∈ Ps (em W T) → R < ‖w - z‖ → |M (z, w)| < π / 2) {a b α β : ℝ} (hab : a < b) (hαβ : α < β) (ea : em W T a = α) (eb : em W T b = β) :
    M (a, b) = 0 := by
  have hp := Real.pi_pos
  have hup : ∀ {w : ℂ}, 0 ≤ w.im → 0 ≤ (em W T w - α).im := fun {w} hw => by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact (N23_1.radialCoverInv_spec g.cont (g.gen0 T)).2.2.1 (em_nonneg (θ := W) (T := T) hw)
  set Q : Set ℂ := insert (b : ℂ) H with hQ
  have hQ0 : ∀ w ∈ Q, 0 ≤ w.im ∧ w ≠ a ∧ em W T w ≠ α := fun w hw => by
    rcases hw with rfl | hw
    · exact ⟨by simp, by exact_mod_cast hab.ne', by rw [eb]; exact_mod_cast hαβ.ne'⟩
    · refine ⟨le_of_lt hw, fun e => ?_, by rw [← ea]; exact em_off g hw a⟩
      have h1 : (0 : ℝ) < w.im := hw
      rw [e, Complex.ofReal_im] at h1; exact lt_irrefl _ h1
  have hQc : IsPreconnected Q := by
    refine conv_H.isPreconnected.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    exact N72_3Fin.Lap.real_adh b
  have hQP : ∀ w ∈ Q, ((a : ℂ), w) ∈ Ps (em W T) := fun w hw => ⟨by simp, (hQ0 w hw).1, Or.inl (by show em W T a ≠ em W T w; rw [ea]; exact (hQ0 w hw).2.2.symm)⟩
  have c1 : ContinuousOn (fun w : ℂ => (em W T w - α).arg - (w - a).arg) Q :=
    ((N53_3Fin.Ba.argc_cont (S := {z | 0 ≤ z.im ∧ z ≠ 0}) (fun _ h => h.1) fun _ h => h.2).comp (((em_cont g).mono fun w hw => (hQ0 w hw).1).sub continuousOn_const)
      fun w hw => ⟨hup (hQ0 w hw).1, sub_ne_zero.2 (hQ0 w hw).2.2⟩).sub
    ((N53_3Fin.Ba.argc_cont (S := {z | 0 ≤ z.im ∧ z ≠ 0}) (fun _ h => h.1) fun _ h => h.2).comp (continuousOn_id.sub continuousOn_const)
      fun w hw => ⟨by simpa using (hQ0 w hw).1, sub_ne_zero.2 (hQ0 w hw).2.1⟩)
  have c2 : ∀ w ∈ Q, ArgOf ((em W T w - α).arg - (w - a).arg) (dd (em W T) a w) := fun w hw => by
    rw [dd_ne (hQ0 w hw).2.1.symm, ea]
    have h1 := aarg (sub_ne_zero.2 (hQ0 w hw).2.2)
    have h2 := aarg (sub_ne_zero.2 (hQ0 w hw).2.1)
    refine ⟨div_ne_zero h1.1 h2.1, ?_⟩
    have e1 : cis ((em W T w - α).arg - (w - a).arg) = cis (em W T w - α).arg / cis (w - a).arg := by
      unfold cis; rw [← Complex.exp_sub]; congr 1; push_cast; ring
    rw [e1, norm_div, Complex.ofReal_div, div_mul_div_comm, ← h1.2, ← h2.2]
  -- far up
  set w₀ : ℂ := a + ((|R| + 1 : ℝ) : ℂ) * Complex.I with hw₀
  have hR : (0 : ℝ) < |R| + 1 := by positivity
  have hw₀H : w₀ ∈ H := show (0 : ℝ) < w₀.im by simp [hw₀]; positivity
  have hd : w₀ - a = ((|R| + 1 : ℝ) : ℂ) * Complex.I := by rw [hw₀]; ring
  have k1 : |M (a, w₀)| < π / 2 := m4 _ _ (hQP w₀ (Or.inr hw₀H)) (by
    rw [hd, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]; linarith [le_abs_self R])
  have k2 : (w₀ - a).arg = π / 2 := by rw [hd, Complex.arg_real_mul _ hR, Complex.arg_I]
  have k3 := arg_up (hup (le_of_lt hw₀H))
  have k4 : M (a, w₀) = (em W T w₀ - α).arg - (w₀ - a).arg := arg_same (m2 _ (hQP w₀ (Or.inr hw₀H))) (c2 w₀ (Or.inr hw₀H)) (by
    rw [k2]; have := abs_lt.1 k1; rw [abs_lt]; constructor <;> linarith [k3.1, k3.2])
  have k5 := N5_3LiftBase.arg_lifts_eqOn hQc (f := fun w => dd (em W T) a w) (a := fun w => M (a, w)) (b := fun w : ℂ => (em W T w - α).arg - (w - a).arg)
    (m1.comp (f := fun w : ℂ => ((a : ℂ), w)) (by fun_prop) hQP) c1 (fun w hw => m2 _ (hQP w hw)) c2 (Or.inr hw₀H) k4 (Or.inl rfl)
  dsimp only at k5
  rw [k5, eb, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.arg_ofReal_of_nonneg (by linarith), Complex.arg_ofReal_of_nonneg (by linarith), sub_zero]

/-- **The turn goes to `0` on the free line.** -/
theorem line_mm {l r : ℝ} {ν : ℝ → ℝ} (hν : StrictMonoOn ν (Ioo l r)) (he : ∀ θ ∈ Ioo l r, em W T θ = ν θ) {c : ℝ} (hc : c ∈ Ioo l r) :
    Tendsto (mm W T) (𝓝[H] (c : ℂ)) (𝓝 0) := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 isOpen_Ioo c hc
  have sp := N23_1.radialCoverInv_spec g.cont (g.gen0 T)
  have hup : MapsTo (em W T) H H := fun z hz => sp.2.2.2.1 (em_pos.2 hz)
  obtain ⟨d, hd, hl⟩ := InteractingSLE.Sec7.R5Lift.exists_pos_tendsto_deriv_of_reflect' (g := em W T) (x := c) hρ ((em_diff g).mono inter_subset_left)
    ((em_cont g).mono inter_subset_left) (fun z hz h => by
      have ez : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
      have : z.re ∈ Ioo l r := hb (by rw [ez, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hz; exact hz)
      rw [ez, he _ this, Complex.ofReal_im]) (hup.mono_left inter_subset_left) ((em_bij g).injOn.mono inter_subset_left)
  have hre : ∀ᶠ z in 𝓝[H] (c : ℂ), 0 < (deriv (em W T) z).re := ((Complex.continuous_re.tendsto _).comp hl).eventually (lt_mem_nhds (by simpa using hd))
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 hre
  obtain ⟨M, m1, m2, m3, R, m4⟩ := exists_tw2 (T := T) g
  set N : Set ℂ := ball (c : ℂ) ε ∩ H with hN
  have hNo : IsOpen N := isOpen_ball.inter N59_2Fin.isOpen_uh
  have hNc : Convex ℝ N := (convex_ball _ _).inter conv_H
  have hNP : N ×ˢ N ⊆ Ps (em W T) := fun p hp => ⟨le_of_lt hp.1.2, le_of_lt hp.2.2, Or.inr ⟨hp.1.2, hp.2.2⟩⟩
  -- two points of the line
  set κ := min ε ρ / 2 with hκ
  have hκ0 : 0 < κ := half_pos (lt_min hε hρ)
  have k1 : κ < ε := by have := min_le_left ε ρ; linarith
  have k2 : κ < ρ := by have := min_le_right ε ρ; linarith
  have i1 : c ∈ Ioo l r := hc
  have i2 : c + κ ∈ Ioo l r := hb (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hκ0]; exact k2)
  have h2 := pair_zero g m1 m2 m4 (show c < c + κ by linarith) (hν i1 i2 (by linarith)) (he _ i1) (he _ i2)
  have hpP : (((c : ℝ) : ℂ), ((c + κ : ℝ) : ℂ)) ∈ Ps (em W T) := ⟨by simp, by simp, Or.inl (by
    show em W T (c : ℂ) ≠ em W T ((c + κ : ℝ) : ℂ); rw [he _ i1, he _ i2]; exact_mod_cast (hν i1 i2 (by linarith)).ne)⟩
  set u : ℝ → ℂ × ℂ := fun τ => ((c : ℂ) + τ * Complex.I, ((c + κ : ℝ) : ℂ) + τ * Complex.I) with hu
  have hu0 : u 0 = (((c : ℝ) : ℂ), ((c + κ : ℝ) : ℂ)) := by simp [hu]
  have hut : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := (show Continuous u by unfold u; fun_prop).continuousAt.continuousWithinAt
  have huN : ∀ᶠ τ in 𝓝[>] (0 : ℝ), u τ ∈ N ×ˢ N := by
    have a1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), u τ ∈ ball (c : ℂ) ε ×ˢ ball (c : ℂ) ε := hut.eventually ((isOpen_ball.prod isOpen_ball).mem_nhds (by
      rw [hu0]; exact ⟨mem_ball_self hε, by rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hκ0]; exact k1⟩))
    filter_upwards [a1, self_mem_nhdsWithin] with τ h3 h4
    have h4' : (0 : ℝ) < τ := h4
    exact ⟨⟨h3.1, show (0 : ℝ) < ((c : ℂ) + τ * Complex.I).im by simpa using h4'⟩, ⟨h3.2, show (0 : ℝ) < (((c + κ : ℝ) : ℂ) + τ * Complex.I).im by simpa using h4'⟩⟩
  have hMt : Tendsto (fun τ => M (u τ)) (𝓝[>] 0) (𝓝 0) := by
    have h3 := (m1 _ hpP).tendsto
    rw [h2] at h3
    exact h3.comp (tendsto_nhdsWithin_iff.2 ⟨by rw [← hu0]; exact hut, huN.mono fun τ h => hNP h⟩)
  obtain ⟨τ, h3, h4⟩ := (huN.and (hMt.eventually (Ioo_mem_nhds (show -(π / 2) < 0 by linarith [Real.pi_pos]) (show 0 < π / 2 by linarith [Real.pi_pos])))).exists
  have h5 : ∀ p ∈ N ×ˢ N, |M p| < π / 2 := small_on (hNc.prod hNc).isPreconnected (m1.mono hNP) (fun p hp => m2 p (hNP hp))
    (fun p hp => N72_7Fin.dd_pos hNc hNo ((em_diff g).mono inter_subset_right) (fun z hz => h1 hz) hp.1 hp.2) h3 (abs_lt.2 h4)
  have h6 : Tendsto (fun z => (deriv (em W T) z).arg) (𝓝[H] (c : ℂ)) (𝓝 0) := by
    have := (Complex.continuousAt_arg (x := (d : ℂ)) (Complex.ofReal_mem_slitPlane.2 hd)).tendsto.comp hl
    rwa [Complex.arg_ofReal_of_nonneg hd.le] at this
  refine h6.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (c : ℂ) hε), self_mem_nhdsWithin] with z hz hzH
  have h7 := h5 (z, z) ⟨⟨hz, hzH⟩, ⟨hz, hzH⟩⟩
  rw [m3 z hzH] at h7
  exact (argOf_small (mm_arg g hzH) h7).symm

end IGBlueprint.Lib.N72_7Fin.Fnr
