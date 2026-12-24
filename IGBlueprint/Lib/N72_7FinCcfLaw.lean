import IGBlueprint.Lib.N72_7FinCcfCut
import IGBlueprint.Lib.N63_3FinLnd

/-!
# Node 72.7, `CcpField`: the law near the corner

`law_jump`: let the arc about `A` have the marks of the word `c` only over its centre, with the value `L` on the left and `R` on the right. Then the opposite of the field of `c`,
read in the chart `phc`, has on the half disc of radius `2` a law which is absolutely continuous with respect to the law of the two values.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ccf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_6Fin (up_sub)
open IGBlueprint.Lib.N72_7Fin.Abf
open IGBlueprint.Lib.N72_4Fin.Pex (mm harm_cont law_add)
open IGBlueprint.Lib.N63_3Fin (two two_valid two_bhe two_word)

variable {c : CircleWord} {q C A ρ k : ℝ}

/-! ### The argument on the circle -/

theorem tm_cis (A θ : ℝ) : tm A (cis θ) = (1 - cis (θ - A)).arg := by
  unfold tm; rw [N72_0Fin.Loj.cis_mul', sub_eq_add_neg θ A]

theorem tm_hi {θ : ℝ} (h : θ ∈ Ioo A (A + 2 * π)) : tm A (cis θ) = (θ - A) / 2 - π / 2 := by
  rw [tm_cis, N21_1.arg_one_sub_cis ⟨by linarith [h.1], by linarith [h.2]⟩]

theorem tm_lo {θ : ℝ} (h : θ ∈ Ioo (A - 2 * π) A) : tm A (cis θ) = (θ - A) / 2 + π / 2 := by
  have e : cis (θ - A) = cis (θ - A + 2 * π) := by
    rw [← N72_0Fin.Loj.cis_mul']
    have : cis (2 * π) = 1 := by unfold cis; push_cast; exact Complex.exp_two_pi_mul_I
    rw [this, mul_one]
  rw [tm_cis, e, N21_1.arg_one_sub_cis ⟨by linarith [h.1], by linarith [h.2]⟩]; ring

theorem cis_ne {θ : ℝ} (h : |θ - A| < 2 * π) (h0 : θ ≠ A) : cis θ ≠ cis A := fun e => by
  have hpi := Real.pi_pos
  have h2 := abs_lt.1 h
  have e1 : cis (θ - A) = 1 := by
    rw [sub_eq_add_neg, ← N72_0Fin.Loj.cis_mul', e, N72_0Fin.Loj.cis_mul']; simp [cis]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (show Complex.exp _ = 1 from e1)
  have e2 : θ - A = n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have h3 : |(n : ℝ)| < 1 := by
    rw [e2, abs_mul, abs_of_pos (show 0 < 2 * π by linarith)] at h
    exact lt_of_mul_lt_mul_right (by linarith) (show 0 ≤ 2 * π by linarith)
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [h4] at e2; push_cast at e2
  exact h0 (by linarith)

/-- **The two values at the corner.** -/
theorem sides (hρ : 0 < ρ) (hπ : ρ ≤ π) {f : ℝ → ℝ} (hf : ContinuousAt f A) {κ L R : ℝ} (hl : ∀ θ ∈ Ioo (A - ρ) A, f θ - κ * tm A (cis θ) = L)
    (hr : ∀ θ ∈ Ioo A (A + ρ), f θ - κ * tm A (cis θ) = R) : L = f A - κ * (π / 2) ∧ R = f A + κ * (π / 2) := by
  have hpi := Real.pi_pos
  constructor
  · have h1 : Tendsto (fun θ => f θ - κ * ((θ - A) / 2 + π / 2)) (𝓝[<] A) (𝓝 (f A - κ * ((A - A) / 2 + π / 2))) :=
      (hf.sub (by fun_prop : ContinuousAt (fun θ => κ * ((θ - A) / 2 + π / 2)) A)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun θ => f θ - κ * ((θ - A) / 2 + π / 2)) (𝓝[<] A) (𝓝 L) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show A - ρ < A by linarith)] with θ hθ
      rw [← hl θ hθ, tm_lo ⟨by linarith [hθ.1], hθ.2⟩]
    rw [tendsto_nhds_unique h2 h1]; ring
  · have h1 : Tendsto (fun θ => f θ - κ * ((θ - A) / 2 - π / 2)) (𝓝[>] A) (𝓝 (f A - κ * ((A - A) / 2 - π / 2))) :=
      (hf.sub (by fun_prop : ContinuousAt (fun θ => κ * ((θ - A) / 2 - π / 2)) A)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun θ => f θ - κ * ((θ - A) / 2 - π / 2)) (𝓝[>] A) (𝓝 R) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show A < A + ρ by linarith)] with θ hθ
      rw [← hr θ hθ, tm_hi ⟨hθ.1, by linarith [hθ.2]⟩]
    rw [tendsto_nhds_unique h2 h1]; ring

theorem tm_at {v : ℝ} {ζ : ℂ} (h : 1 - ζ * cis (-v) ∈ Complex.slitPlane) : ContinuousAt (tm v) ζ :=
  ContinuousAt.comp (g := Complex.arg) (f := fun ζ : ℂ => 1 - ζ * cis (-v)) (Complex.continuousAt_arg h) (by fun_prop)

/-! ### The chart on the real line -/

theorem mo_lt {z : ℂ} (h : ‖z‖ < 5 / 2) : ‖mo z‖ < 1 / 4 := (mo_small h (by norm_num)).trans (by norm_num)

/-- The angle of the point `t` of the line. -/
def ang (A ρ t : ℝ) : ℝ := A + ρ * (mu (mo t)).re

theorem ang_spec (hρ : 0 < ρ) {t : ℝ} (ht : |t| < 5 / 2) : (mu (mo t)).im = 0 ∧ phc A ρ t = cis (ang A ρ t) ∧ ang A ρ t ∈ Ioo (A - ρ) (A + ρ) ∧
    (t < 0 → ang A ρ t < A) ∧ (0 < t → A < ang A ρ t) ∧ ang A ρ 0 = A := by
  have h0 : |t / (16 - 2 * t)| < 1 / 2 := by
    have := mo_lt (z := (t : ℂ)) (by rwa [Complex.norm_real])
    rw [mo_real, Complex.norm_real] at this
    exact lt_trans this (by norm_num)
  have hd : 0 < 16 - 2 * t := by linarith [(abs_lt.1 ht).2]
  obtain ⟨h1, h2⟩ := mu_real h0
  obtain ⟨-, h3, h4⟩ := mu_sign h0
  have e0 : ang A ρ 0 = A := by
    unfold ang
    have := (mu_sign (t := 0) (by norm_num)).1
    have h5 : mu ((0 : ℝ) : ℂ) = 0 := by
      rw [← Abt.me_mu (by simp) (by simp)]; unfold Abt.me; simp
    rw [mo_real, zero_div, h5]; simp
  refine ⟨by rw [mo_real]; exact h1, ?_, ?_, fun h => ?_, fun h => ?_, e0⟩
  · unfold phc ang; rw [mo_real]; exact ph_cis h1
  · unfold ang; rw [mo_real]
    have := abs_lt.1 h2
    exact ⟨by nlinarith, by nlinarith⟩
  · unfold ang; rw [mo_real]; have := h3 (div_neg_of_neg_of_pos h hd); nlinarith
  · unfold ang; rw [mo_real]; have := h4 (div_pos h hd); nlinarith

theorem up_8 {t : ℝ} (ht : |t| < 5 / 2) : (t : ℂ) ∈ {z : ℂ | 0 ≤ z.im} ∩ {8}ᶜ := ⟨by simp, fun e => by
  have : t = 8 := by exact_mod_cast (mem_singleton_iff.1 e)
  rw [this] at ht; norm_num [abs_lt] at ht⟩

theorem mu_mo_cont : ContinuousOn (fun z => mu (mo z)) ({z | 0 ≤ z.im} ∩ {8}ᶜ) := mu_cont.comp (mo_cont.mono inter_subset_right) fun _ hz => mo_up hz.1

theorem phc_cont : ContinuousOn (phc A ρ) ({z | 0 ≤ z.im} ∩ {8}ᶜ) := ph_cont.comp (mo_cont.mono inter_subset_right) fun _ hz => mo_up hz.1

theorem twc_real {t : ℝ} (ht : |t| < 5 / 2) : twc A ρ t = π / 2 + ang A ρ t ∧ Tendsto (twc A ρ) (𝓝[H] (t : ℂ)) (𝓝 (π / 2 + ang A ρ t)) := by
  have hn : ‖mo (t : ℂ)‖ < 1 / 2 := (mo_lt (by rwa [Complex.norm_real])).trans (by norm_num)
  have h0 : |t / (16 - 2 * t)| < 1 / 2 := by rwa [mo_real, Complex.norm_real] at hn
  have hd : 0 < 16 - 2 * t := by linarith [(abs_lt.1 ht).2]
  have e1 : (16 - 2 * (t : ℂ)) = ((16 - 2 * t : ℝ) : ℂ) := by push_cast; rfl
  have e2 : am t = 0 := by unfold am; rw [e1, Complex.arg_ofReal_of_nonneg hd.le]; simp
  have e : twc A ρ t = π / 2 + ang A ρ t := by
    unfold twc ang; rw [e2, add_zero, mo_real]; exact ta_real h0
  refine ⟨e, ?_⟩
  rw [← e]
  have h8 := up_8 ht
  have h1 : ContinuousWithinAt (fun z => ta A ρ (mo z)) ({z | 0 ≤ z.im} ∩ {8}ᶜ) (t : ℂ) :=
    (ta_at (mo_up h8.1) (mu_lt (mo_up h8.1) hn)).comp ((mo_cont _ h8.2).mono inter_subset_right) fun _ hz => mo_up hz.1
  have h2 : ContinuousAt am (t : ℂ) := am_at (by rw [e1]; exact Complex.ofReal_mem_slitPlane.2 hd)
  exact (h1.mono up_ne).tendsto.add (h2.tendsto.mono_left nhdsWithin_le_nhds)

theorem phc_bank (hρ : 0 < ρ) (hπ : ρ ≤ π) : bankChart (points dWin) (5 / 2) (phc A ρ) := by
  refine ⟨by norm_num, phc_diff.mono inter_subset_left, (phc_inj hρ hπ).mono inter_subset_left, fun z hz => by rw [N46_1Noise.dpts]; exact phc_D hρ hz.1,
    fun x hx L hL hLc => ?_⟩
  have hx' := abs_lt.2 hx
  have h1 : phc A ρ x ∈ Lᶜ := fun h => by
    have h2 := hL h
    rw [N46_1Noise.dpts, (ang_spec hρ hx').2.1] at h2
    exact absurd (mem_ball_zero_iff.1 h2) (by rw [cis_unit]; exact lt_irrefl _)
  exact ((phc_cont _ (up_8 hx')).mono fun v hv => up_ne hv.1).eventually_mem (hLc.isClosed.isOpen_compl.mem_nhds h1)

/-! ### The mean at the boundary -/

/-- **A function with a jump at the corner has the two boundary values.** -/
theorem lim_two (hρ : 0 < ρ) (hπ : ρ ≤ π) {f : ℝ → ℝ} (hf : ContinuousAt f A) {κ L R : ℝ} (hl : ∀ θ ∈ Ioo (A - ρ) A, f θ - κ * tm A (cis θ) = L)
    (hr : ∀ θ ∈ Ioo A (A + ρ), f θ - κ * tm A (cis θ) = R) {F : ℂ → ℝ} {t : ℝ} (ht : |t| < 5 / 2) (hF : Tendsto F (𝓝[H] (t : ℂ)) (𝓝 (f (ang A ρ t)))) :
    Tendsto (fun u => F u - κ * tm A (phc A ρ u) - ((L - R) / π * u.arg + R)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hpi := Real.pi_pos
  obtain ⟨-, s2, s3, s4, s5, s6⟩ := ang_spec (A := A) hρ ht
  rcases eq_or_ne t 0 with h0 | h0
  · subst h0
    rw [s6, Complex.ofReal_zero] at hF
    obtain ⟨e1, e2⟩ := sides hρ hπ hf hl hr
    have h1 := (hF.sub ((corner_arg (A := A) hρ).const_mul κ)).sub_const R
    have e3 : f A - κ * -(π / 2) - R = 0 := by rw [e2]; ring
    rw [e3] at h1
    rw [Complex.ofReal_zero]
    refine h1.congr fun u => ?_
    have e4 : (L - R) / π = -κ := by rw [e1, e2]; field_simp; ring
    rw [e4]; ring
  · have hs : 1 - phc A ρ t * cis (-A) ∈ Complex.slitPlane := by
      rw [s2]
      refine slit_of (cis_unit _).le (cis_ne (abs_lt.2 ⟨by linarith [s3.1], by linarith [s3.2]⟩) ?_)
      rcases lt_or_gt_of_ne h0 with h | h
      · exact (s4 h).ne
      · exact (s5 h).ne'
    have h1 : Tendsto (fun u => tm A (phc A ρ u)) (𝓝[H] (t : ℂ)) (𝓝 (tm A (phc A ρ t))) := (tm_at hs).tendsto.comp ((phc_cont _ (up_8 ht)).mono up_ne)
    have h2 := (two_bhe L R).2.2 t (by simpa [two] using h0)
    have h3 := (hF.sub (h1.const_mul κ)).sub h2
    rw [s2] at h3
    have e : f (ang A ρ t) - κ * tm A (cis (ang A ρ t)) - (two L R).value t = 0 := by
      show _ - (if t < 0 then L else R) = 0
      rcases lt_or_gt_of_ne h0 with h | h
      · rw [ite_eq_left h, hl _ ⟨s3.1, s4 h⟩, sub_self]
      · rw [ite_eq_right (not_lt.2 h.le), hr _ ⟨s5 h, s3.2⟩, sub_self]
    rw [e] at h3
    exact h3

theorem two_field {k : ℝ} (hk : 0 < k) (L R : ℝ) : ((two L R).word k 0 0).field k = (two L R).law :=
  N15_6.gffLaw_congr fun _ hx => (two_word hk hx).trans
    (N5_3Fin.ext_unique (Finset.finite_toSet _) (Finset.finite_toSet _) (N25_6Fin.mean_spec (two_valid L R)) (two_bhe L R) finite_empty (fun _ _ => rfl) hx).symm

end IGBlueprint.Lib.N72_7Fin.Ccf
