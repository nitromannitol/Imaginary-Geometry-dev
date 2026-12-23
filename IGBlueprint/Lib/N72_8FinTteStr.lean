import LQGMetric.Complex.JordanMapCurve
import IGBlueprint.Lib.N37_4FinBdd

/-!
# Node 72.8, `TubeExists`: the starlike domain

`Str A ε`: the points `z` with `‖z‖ + ε d(z, A) < 1`, for a closed set `A` of the unit circle. It is starlike, its closure meets the circle in `A` only, and its frontier is a Jordan
curve. `star_map`: the closed disc is mapped onto its closure.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Tsn.Tte

/-- The gauge of the domain. -/
def sg (A : Set ℂ) (ε : ℝ) (z : ℂ) : ℝ := ‖z‖ + ε * infDist z A

/-- The starlike domain. -/
def Str (A : Set ℂ) (ε : ℝ) : Set ℂ := {z | sg A ε z < 1}

variable {A : Set ℂ} {ε : ℝ}

theorem sg_cont (A : Set ℂ) (ε : ℝ) : Continuous (sg A ε) := continuous_norm.add (continuous_const.mul (continuous_infDist_pt A))

theorem str_open (A : Set ℂ) (ε : ℝ) : IsOpen (Str A ε) := isOpen_lt (sg_cont A ε) continuous_const

theorem norm_le_sg (hε : 0 < ε) (z : ℂ) : ‖z‖ ≤ sg A ε z := le_add_of_nonneg_right (mul_nonneg hε.le infDist_nonneg)

/-- The gauge grows along the rays. -/
theorem sg_ray (hε : 0 < ε) (hε1 : ε < 1) {z : ℂ} (hz : z ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : sg A ε ((s : ℂ) * z) < sg A ε ((t : ℂ) * z) := by
  have h1 := infDist_le_infDist_add_dist (s := A) (x := (s : ℂ) * z) (y := (t : ℂ) * z)
  have h2 : dist ((s : ℂ) * z) ((t : ℂ) * z) = (t - s) * ‖z‖ := by
    rw [dist_comm, dist_eq_norm, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h3 : ‖(s : ℂ) * z‖ = s * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  have h4 : ‖(t : ℂ) * z‖ = t * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h5 : 0 < (t - s) * ‖z‖ := mul_pos (by linarith) (norm_pos_iff.2 hz)
  rw [h2] at h1
  unfold sg; rw [h3, h4]
  nlinarith

theorem sg_zero (hne : A.Nonempty) (hs : A ⊆ sphere 0 1) : sg A ε 0 = ε := by
  obtain ⟨a, ha⟩ := hne
  have h1 : infDist (0 : ℂ) A = 1 := by
    refine le_antisymm ?_ ((le_infDist ⟨a, ha⟩).2 fun y hy => ?_)
    · have := infDist_le_dist_of_mem (x := (0 : ℂ)) ha
      rwa [dist_comm, mem_sphere.1 (hs ha)] at this
    · rw [dist_comm, mem_sphere.1 (hs hy)]
  unfold sg; rw [h1, norm_zero, zero_add, mul_one]

/-- Each ray meets the frontier. -/
theorem exists_ray (hne : A.Nonempty) (hs : A ⊆ sphere 0 1) (hε1 : ε < 1) {z : ℂ} (hz : 1 ≤ sg A ε z) : ∃ t ∈ Ioc (0 : ℝ) 1, sg A ε ((t : ℂ) * z) = 1 := by
  have h1 : ContinuousOn (fun t : ℝ => sg A ε ((t : ℂ) * z)) (Icc 0 1) := ((sg_cont A ε).comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  obtain ⟨t, ht, h2⟩ := intermediate_value_Icc zero_le_one h1 (show (1 : ℝ) ∈ Icc _ _ from ⟨by simp [sg_zero hne hs, hε1.le], by simpa using hz⟩)
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => ?_, ht.2⟩, h2⟩
  rw [← h] at h2
  simp [sg_zero hne hs] at h2
  linarith

theorem str_star (hε : 0 < ε) (hε1 : ε < 1) {z : ℂ} (hz : z ∈ Str A ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * z ∈ Str A ε := by
  by_cases h0 : z = 0
  · rw [h0, mul_zero]; rw [h0] at hz; exact hz
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h, Complex.ofReal_one, one_mul]; exact hz
  · have := sg_ray (A := A) hε hε1 h0 ht.1 h
    rw [Complex.ofReal_one, one_mul] at this
    exact this.trans hz

theorem str_frontier (hne : A.Nonempty) (hs : A ⊆ sphere 0 1) (hε : 0 < ε) (hε1 : ε < 1) : frontier (Str A ε) = {z | sg A ε z = 1} := by
  refine Subset.antisymm (frontier_lt_subset_eq (sg_cont A ε) continuous_const) fun z hz => ?_
  have hz : sg A ε z = 1 := hz
  have h0 : z ≠ 0 := fun h => by rw [h, sg_zero hne hs] at hz; linarith
  rw [(str_open A ε).frontier_eq]
  refine ⟨?_, fun h => absurd hz (ne_of_lt h)⟩
  have h1 : Tendsto (fun t : ℝ => (t : ℂ) * z) (𝓝[<] 1) (𝓝 z) := by
    have : Tendsto (fun t : ℝ => (t : ℂ) * z) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * z)) := (Complex.continuous_ofReal.mul continuous_const).tendsto 1
    rw [Complex.ofReal_one, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  have := sg_ray (A := A) hε hε1 h0 ht.1.le ht.2
  rw [Complex.ofReal_one, one_mul, hz] at this
  exact this

/-- The frontier is a Jordan curve. -/
theorem str_jordan (hne : A.Nonempty) (hs : A ⊆ sphere 0 1) (hε : 0 < ε) (hε1 : ε < 1) : LQGMetric.JordanMap.IsJordanCurve (frontier (Str A ε)) := by
  rw [str_frontier hne hs hε hε1]
  set Γ := {z | sg A ε z = 1} with hΓ
  have hΓc : IsCompact Γ := by
    refine isCompact_of_isClosed_isBounded (isClosed_eq (sg_cont A ε) continuous_const) (isBounded_closedBall.subset (?_ : Γ ⊆ closedBall 0 1))
    intro z hz
    exact mem_closedBall_zero_iff.2 ((norm_le_sg hε z).trans (le_of_eq hz))
  have hn0 : ∀ z ∈ Γ, z ≠ 0 := fun z hz h => by rw [h] at hz; have : sg A ε 0 = 1 := hz; rw [sg_zero hne hs] at this; linarith
  set π₀ : ℂ → ℂ := fun z => ((‖z‖⁻¹ : ℝ) : ℂ) * z with hπ
  have hπc : ContinuousOn π₀ Γ := fun z hz => by
    refine ContinuousAt.continuousWithinAt ?_
    exact (Complex.continuous_ofReal.continuousAt.comp (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 (hn0 z hz)))).mul continuousAt_id
  have hπs : MapsTo π₀ Γ (sphere 0 1) := fun z hz => by
    rw [mem_sphere_zero_iff_norm, hπ]; dsimp only
    rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hn0 z hz))]
  have hback : ∀ z ∈ Γ, z = ((‖z‖ : ℝ) : ℂ) * π₀ z := fun z hz => by
    rw [hπ]; dsimp only
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hn0 z hz)), Complex.ofReal_one, one_mul]
  have hπi : InjOn π₀ Γ := by
    have key : ∀ z ∈ Γ, ∀ w ∈ Γ, π₀ z = π₀ w → ¬ ‖z‖ < ‖w‖ := fun z hz w hw e h => by
      have h1 := sg_ray (A := A) hε hε1 (z := π₀ z) (fun h => by have := hback z hz; rw [h, mul_zero] at this; exact hn0 z hz this) (norm_nonneg z) h
      rw [← hback z hz, e, ← hback w hw] at h1
      rw [show sg A ε z = 1 from hz, show sg A ε w = 1 from hw] at h1
      exact lt_irrefl _ h1
    intro z hz w hw e
    have : ‖z‖ = ‖w‖ := le_antisymm (not_lt.1 (key w hw z hz e.symm)) (not_lt.1 (key z hz w hw e))
    rw [hback z hz, hback w hw, this, e]
  have hπo : SurjOn π₀ Γ (sphere 0 1) := fun ζ hζ => by
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
    obtain ⟨t, ht, h1⟩ := exists_ray hne hs hε1 (z := ζ) (hζ1 ▸ norm_le_sg hε ζ)
    refine ⟨(t : ℂ) * ζ, h1, ?_⟩
    have : ‖(t : ℂ) * ζ‖ = t := by rw [norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    show ((‖(t : ℂ) * ζ‖⁻¹ : ℝ) : ℂ) * ((t : ℂ) * ζ) = ζ
    rw [this, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.1.ne', Complex.ofReal_one, one_mul]
  have hb : BijOn π₀ Γ (sphere 0 1) := ⟨hπs, hπi, hπo⟩
  have hinv := hb.surjOn.rightInvOn_invFunOn
  have hm : MapsTo (Function.invFunOn π₀ Γ) (sphere 0 1) Γ := hb.surjOn.mapsTo_invFunOn
  refine ⟨Function.invFunOn π₀ Γ, ?_, fun x hx y hy e => by rw [← hinv hx, ← hinv hy, e], ?_⟩
  · refine continuousOn_iff_isClosed.2 fun T hT => ⟨π₀ '' (Γ ∩ T), ((hΓc.inter_right hT).image_of_continuousOn (hπc.mono inter_subset_left)).isClosed, ?_⟩
    ext ζ; constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨_, ⟨hm h2, h1⟩, hinv h2⟩, h2⟩
    · rintro ⟨⟨z, ⟨hz, hzT⟩, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      show Function.invFunOn π₀ Γ (π₀ z) ∈ T
      rwa [hπi (hm h2) hz (hinv h2)]
  · refine Subset.antisymm ?_ fun z hz => ⟨π₀ z, hπs hz, hπi (hm (hπs hz)) hz (hinv (hπs hz))⟩
    rintro _ ⟨ζ, hζ, rfl⟩; exact hm hζ

/-- **The map of the closed disc onto the closed starlike domain.** -/
theorem star_map (hne : A.Nonempty) (hs : A ⊆ sphere 0 1) (hε : 0 < ε) (hε1 : ε < 1) : ∃ φ : ℂ → ℂ, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
    DifferentiableOn ℂ φ (ball 0 1) ∧ φ '' ball 0 1 = Str A ε ∧ φ '' sphere 0 1 = {z | sg A ε z = 1} := by
  have h0 : (0 : ℂ) ∈ Str A ε := by show sg A ε 0 < 1; rw [sg_zero hne hs]; exact hε1
  have hc : IsPreconnected (Str A ε) := by
    refine isPreconnected_of_forall 0 fun z hz => ⟨(fun t : ℝ => (t : ℂ) * z) '' Icc 0 1, ?_, ⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩,
      isPreconnected_Icc.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn⟩
    rintro _ ⟨t, ht, rfl⟩; exact str_star hε hε1 hz ht
  obtain ⟨φ, h1, h2, h3, -, h4, h5⟩ := LQGMetric.JordanMap.jm_jordan_closedDisc_extension' (str_open A ε) hc h0
    (isBounded_ball.subset (fun z hz => mem_ball_zero_iff.2 ((norm_le_sg hε z).trans_lt hz) : Str A ε ⊆ ball 0 1)) (fun a ha hb => by
      have ha0 : a ≠ 0 := fun h => ha (h ▸ h0)
      have h6 : (fun t : ℝ => (t : ℂ) * a) '' Ici 1 ⊆ connectedComponentIn (Str A ε)ᶜ a := by
        refine (isPreconnected_Ici.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn).subset_connectedComponentIn ⟨1, self_mem_Ici, by simp⟩ ?_
        rintro _ ⟨t, ht, rfl⟩ hm
        have ht : 1 ≤ t := ht
        have hm : (t : ℂ) * a ∈ Str A ε := hm
        refine ha ?_
        have := str_star hε hε1 hm (t := t⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ ht⟩
        rwa [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith), Complex.ofReal_one, one_mul] at this
      obtain ⟨C, hC⟩ := (hb.subset h6).exists_norm_le
      have hn := norm_pos_iff.2 ha0
      have h8 : 0 ≤ |C| / ‖a‖ := by positivity
      have h7 : ‖((1 + |C| / ‖a‖ : ℝ) : ℂ) * a‖ ≤ C := hC _ ⟨1 + |C| / ‖a‖, mem_Ici.2 (by linarith), rfl⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul, div_mul_cancel₀ _ hn.ne', one_mul] at h7
      linarith [le_abs_self C]) (str_jordan hne hs hε hε1)
  exact ⟨φ, h1, h2, h3, h4, h5.trans (str_frontier hne hs hε hε1)⟩

end IGBlueprint.Lib.N72_8Fin.Tsn.Tte
