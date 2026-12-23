import IGBlueprint.Lib.N34_5FinChDefs
import IGBlueprint.Lib.N34_5FinSamLvl
import IGBlueprint.Lib.RadialLog

/-!
# Node 34.5, `DriveStep`: transition maps

`Tr φ h`: a conformal map of the unit disk into itself with `φ 0 = 0` and `φ' 0 = exp (-h)`. It is `z exp (-h Q z)`, where `Q` has a
positive real part and `Q 0 = 1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

/-- A normalized conformal map of the unit disk into itself with the derivative `exp (-h)` at the origin. -/
structure Tr (φ : ℂ → ℂ) (h : ℝ) : Prop where
  diff : DifferentiableOn ℂ φ D
  inj : InjOn φ D
  maps : MapsTo φ D D
  zero : φ 0 = 0
  der : deriv φ 0 = (Real.exp (-h) : ℂ)

theorem zero_mem_D : (0 : ℂ) ∈ D := mem_ball_self one_pos

theorem mem_D {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := mem_ball_zero_iff

theorem isOpen_D : IsOpen D := isOpen_ball

theorem exists_tr {U V : Window} {s t : ℝ} {F G : SphereMap} (h' : normalizedDisk U s F) (h : normalizedDisk V t G)
    (hUV : points V ⊆ points U) : ∃ φ, Tr φ (t - s) ∧ ∀ z ∈ D, localCoord G z = localCoord F (φ z) := by
  obtain ⟨u, hd, hi, hu⟩ := N30_1FinKoebe.bdry_chart h'.1 (chart_diff h) (chart_inj h)
    fun z hz => mem_image_of_mem pt (hUV (chart_val h hz).1)
  have h0 : (0 : ℂ) ∈ D := zero_mem_D
  have hn : D ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hm : MapsTo u D D := fun z hz => mem_ball_zero_iff.2 (hu z hz).1
  have u0 : u 0 = 0 := by
    refine OnePoint.coe_injective (h'.1.2.2.1.injOn (mem_image_of_mem pt (hm h0)) (mem_image_of_mem pt h0) ?_)
    rw [(hu 0 h0).2, ← (chart_val h h0).2, h.2.1]
    exact h'.2.1.symm
  have he : ∀ z ∈ D, localCoord G z = localCoord F (u z) := fun z hz => by
    show _ = value (F (pt (u z)))
    rw [(hu z hz).2]; rfl
  refine ⟨u, ⟨hd, hi, hm, u0, ?_⟩, he⟩
  have h1 : localCoord F ∘ u =ᶠ[𝓝 0] localCoord G := by
    filter_upwards [hn] with z hz using (he z hz).symm
  have h2 : HasDerivAt u (deriv u 0) 0 := (hd.differentiableAt hn).hasDerivAt
  have h3 : HasDerivAt (localCoord F) (Real.exp (-s) : ℂ) (u 0) := by
    rw [u0, ← h'.2.2]
    exact ((chart_diff h').differentiableAt hn).hasDerivAt
  have h4 : (Real.exp (-s) : ℂ) * deriv u 0 = (Real.exp (-t) : ℂ) := by
    rw [← (h3.comp 0 h2).deriv, h1.deriv_eq, h.2.2]
  have h5 : (Real.exp (-s) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  refine mul_left_cancel₀ h5 (h4.trans ?_)
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

variable {φ : ℂ → ℂ} {h : ℝ}

theorem Tr.norm_le (T : Tr φ h) {z : ℂ} (hz : z ∈ D) : ‖φ z‖ ≤ ‖z‖ :=
  Complex.norm_le_norm_of_mapsTo_ball T.diff (fun z hz => ball_subset_closedBall (T.maps hz)) T.zero (mem_D.1 hz)

theorem Tr.exists_q (T : Tr φ h) (hh : 0 < h) : ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q D ∧ Q 0 = 1 ∧ (∀ z ∈ D, 0 ≤ (Q z).re) ∧
    ∀ z ∈ D, φ z = z * Complex.exp (-(h * Q z)) := by
  have hn : D ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hqd : DifferentiableOn ℂ (dslope φ 0) D := (Complex.differentiableOn_dslope hn).2 T.diff
  have hz : ∀ z ∈ D, φ z = z * dslope φ 0 z := fun z _ => by
    have := sub_smul_dslope φ 0 z
    rw [T.zero, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hq1 : ∀ z ∈ D, ‖dslope φ 0 z‖ ≤ 1 := fun z hz => by
    have := Complex.norm_dslope_le_div_of_mapsTo_ball (f := φ) (c := 0) (R₁ := 1) (R₂ := 1) T.diff
      (by rw [T.zero]; exact fun z hz => ball_subset_closedBall (T.maps hz)) hz
    simpa using this
  have hq0 : ∀ z ∈ D, dslope φ 0 z ≠ 0 := fun z hzD => by
    rcases eq_or_ne z 0 with rfl | hne
    · rw [dslope_same, T.der]; exact_mod_cast (Real.exp_pos _).ne'
    · intro h0
      have h1 := hz z hzD
      rw [h0, mul_zero, ← T.zero] at h1
      exact hne (T.inj hzD zero_mem_D h1)
  obtain ⟨f, hfc, hfe⟩ := Complex.exists_continuousOn_eqOn_exp_comp isSimplyConnected_D isOpen_D hqd.continuousOn (by
    rintro ⟨z, hz, h0⟩
    exact hq0 z hz h0)
  have hfe' : ∀ z ∈ D, Complex.exp (f z) = dslope φ 0 z := fun z hz => hfe hz
  have hfd : DifferentiableOn ℂ f D := fun z hz => (differentiableAt_of_exp_eq isOpen_D hqd hfc hfe' hz).differentiableWithinAt
  have hf0 : Complex.exp (f 0) = Complex.exp ((-h : ℝ) : ℂ) := by
    rw [hfe' 0 zero_mem_D, dslope_same, T.der, Complex.ofReal_exp]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hf0
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  refine ⟨fun z => -(f z - n * (2 * π * Complex.I)) / h, ((hfd.sub_const _).neg).div_const _, ?_, fun z hz => ?_, fun z hz' => ?_⟩
  · show -(f 0 - n * (2 * π * Complex.I)) / h = 1
    rw [hn, add_sub_cancel_right, Complex.ofReal_neg, neg_neg, div_self hh']
  · have h1 : ‖Complex.exp (f z)‖ ≤ 1 := by rw [hfe' z hz]; exact hq1 z hz
    rw [Complex.norm_exp, Real.exp_le_one_iff] at h1
    rw [Complex.div_ofReal_re]
    refine div_nonneg ?_ hh.le
    simpa using h1
  · rw [hz z hz', ← hfe' z hz']
    congr 1
    rw [mul_div_cancel₀ _ hh', neg_neg, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- The bound of a function with a positive real part. -/
theorem q_bound {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q D) (h0 : Q 0 = 1) (hre : ∀ z ∈ D, 0 ≤ (Q z).re) {z : ℂ} (hz : z ∈ D) :
    ‖Q z‖ ≤ 6 / (1 - ‖z‖) := by
  have h1 := mem_D.1 hz
  have h2 := herglotz_bound hQ h0 hre (p := z) (ρ := (1 - ‖z‖) / 3) (by linarith) (fun ε _ => ⟨‖z‖ + 2 * ((1 - ‖z‖) / 3), by linarith, fun ξ _ h3 h4 => by
    have := norm_sub_norm_le ξ z
    linarith⟩) hz (by rw [sub_self, norm_zero]; linarith)
  refine h2.trans (le_of_eq ?_)
  field_simp
  norm_num

theorem Tr.sub_le (T : Tr φ h) (hh : 0 < h) {z : ℂ} (hz : z ∈ D) (h1 : h * (6 / (1 - ‖z‖)) ≤ 1) :
    ‖φ z - z‖ ≤ 2 * (h * (6 / (1 - ‖z‖))) := by
  obtain ⟨Q, h2, h3, h4, h5⟩ := T.exists_q hh
  have h6 := q_bound h2 h3 h4 hz
  have h7 : ‖-((h : ℂ) * Q z)‖ ≤ h * (6 / (1 - ‖z‖)) := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left h6 hh.le
  rw [h5 z hz, show z * Complex.exp (-(h * Q z)) - z = z * (Complex.exp (-(h * Q z)) - 1) by ring, norm_mul]
  have h8 := Complex.norm_exp_sub_one_le (h7.trans h1)
  have h9 := mem_D.1 hz
  nlinarith [norm_nonneg z, norm_nonneg (Complex.exp (-(h * Q z)) - 1)]

end IGBlueprint.Lib.N34_5Fin
