import IGBlueprint.Lib.N20_2GapE

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Lemma force: no collision when `κ ≥ e²/4`

IG.tex 8688-8691: "For `ρ ≥ q/2 - 2` the scale is infinite at both ends and `τ = ∞`." Here the
observable is `h(y) = -log sin(y/2) - (m/2κ) y + π|m|/κ ≥ 0`. Its gap generator is
`(e²/8 - κ/2)/sin²(y/2) + κ/2 + m²/(2κ) ≤ κ/2 + m²/(2κ)` when `e² ≤ 4κ`
(`gen_hNC_le`). So `h(X)` is almost surely bounded on bounded intervals before the first
collision, while it tends to `∞` at a collision: almost surely the gap never leaves `(0, 2π)`
(`LbHyp.ae_noCollision`). -/

namespace IGBlueprint.Lib.N20_2

open InteractingSLE IGBlueprint.Lib.LbHit

/-- The observable. -/
def hNC (κ m y : ℝ) : ℝ := -Real.log (Real.sin (y / 2)) - m / (2 * κ) * y + π * |m| / κ

/-- Its derivative. -/
def h1NC (κ m y : ℝ) : ℝ := -(Real.cot (y / 2) / 2) - m / (2 * κ)

/-- Its second derivative. -/
def h2NC (y : ℝ) : ℝ := 1 / (4 * Real.sin (y / 2) ^ 2)

theorem contDiffOn_hNC (κ m : ℝ) : ContDiffOn ℝ 3 (hNC κ m) (Ioo 0 (2 * π)) := by
  intro y hy
  have hs := sin_half_pos hy
  have h1 : ContDiffAt ℝ 3 (fun y : ℝ => Real.sin (y / 2)) y :=
    Real.contDiff_sin.contDiffAt.comp y (by fun_prop)
  have hl := (Real.contDiffAt_log.2 (ne_of_gt hs)).comp y h1
  have h2 : ContDiffAt ℝ 3 (fun y : ℝ => -(m / (2 * κ)) * y + π * |m| / κ) y := by fun_prop
  refine (hl.neg.add h2).contDiffWithinAt.congr (fun z _ => ?_) ?_
  · simp only [hNC, Function.comp]; ring
  · simp only [hNC, Function.comp]; ring

theorem hasDerivAt_hNC (κ m : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) :
    HasDerivAt (hNC κ m) (h1NC κ m y) y := by
  have h1 := NmGen.hasDerivAt_log_sin_half (sin_half_pos hy)
  have h2 := ((hasDerivAt_id y).const_mul (m / (2 * κ)))
  have := (h1.sub h2).add_const (π * |m| / κ)
  refine this.congr_deriv ?_
  simp only [h1NC]; ring

theorem hasDerivAt_h1NC (κ m : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) :
    HasDerivAt (h1NC κ m) (h2NC y) y := by
  have h1 := GapContraction.hasDerivAt_cot_half (ne_of_gt (sin_half_pos hy))
  have := (h1.div_const 2).neg.sub_const (m / (2 * κ))
  refine this.congr_deriv ?_
  simp only [h2NC]
  have hs := sin_half_pos hy
  field_simp
  ring

/-- `-log sin(y/2) ≤ hNC`. -/
theorem neg_log_le_hNC {κ m y : ℝ} (hκ : 0 < κ) (hy : y ∈ Ioo 0 (2 * π)) :
    -Real.log (Real.sin (y / 2)) ≤ hNC κ m y := by
  unfold hNC
  have hb : |m / (2 * κ) * y| ≤ π * |m| / κ := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * κ), abs_of_pos hy.1]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hκ]
    have := mul_le_mul_of_nonneg_left hy.2.le (mul_nonneg (abs_nonneg m) hκ.le)
    nlinarith
  have := le_abs_self (m / (2 * κ) * y)
  linarith

theorem hNC_nonneg {κ m y : ℝ} (hκ : 0 < κ) (hy : y ∈ Ioo 0 (2 * π)) : 0 ≤ hNC κ m y := by
  refine le_trans ?_ (neg_log_le_hNC hκ hy)
  have hs := sin_half_pos hy
  have := Real.log_nonpos hs.le (Real.sin_le_one _)
  linarith

/-- **The generator bound.** -/
theorem gen_hNC_le {κ m e : ℝ} (hκ : 0 < κ) (he : e ^ 2 ≤ 4 * κ) {y : ℝ}
    (hy : y ∈ Ioo 0 (2 * π)) :
    h1NC κ m y * (κ * Real.cot (y / 2) - m) + e ^ 2 / 2 * h2NC y -
      0 * (1 / (2 * Real.sin (y / 2) ^ 2)) * hNC κ m y ≤ κ / 2 + m ^ 2 / (2 * κ) := by
  have hs := sin_half_pos hy
  set c := Real.cot (y / 2) with hc
  set s := Real.sin (y / 2) with hsdef
  have hc2 : c ^ 2 = 1 / s ^ 2 - 1 := by
    rw [hc, Real.cot_eq_cos_div_sin, div_pow, ← hsdef]
    have := Real.sin_sq_add_cos_sq (y / 2)
    rw [← hsdef] at this
    field_simp
    linarith
  have e1 : h1NC κ m y * (κ * c - m) + e ^ 2 / 2 * h2NC y -
      0 * (1 / (2 * s ^ 2)) * hNC κ m y =
      (e ^ 2 / 8 - κ / 2) * (1 / s ^ 2) + κ / 2 + m ^ 2 / (2 * κ) := by
    simp only [h1NC, h2NC, ← hc, ← hsdef]
    have : -(c / 2) - m / (2 * κ) = -(c / 2) - m / (2 * κ) := rfl
    have e2 : (-(c / 2) - m / (2 * κ)) * (κ * c - m) = -(κ / 2) * c ^ 2 + m ^ 2 / (2 * κ) := by
      field_simp; ring
    rw [e2, hc2]
    field_simp
    ring
  rw [e1]
  have : (e ^ 2 / 8 - κ / 2) * (1 / s ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

theorem obsHyp_hNC {κ m e : ℝ} (hκ : 0 < κ) (he : e ^ 2 ≤ 4 * κ) :
    LbHyp.ObsHyp κ m e 0 (κ / 2 + m ^ 2 / (2 * κ)) (hNC κ m) (h1NC κ m) h2NC where
  hC := contDiffOn_hNC κ m
  hd1 := fun _ hy => hasDerivAt_hNC κ m hy
  hd2 := fun _ hy => hasDerivAt_h1NC κ m hy
  hh0 := fun _ hy => hNC_nonneg hκ hy
  hν := le_rfl
  hC₀ := by positivity
  hgen := fun _ hy => gen_hNC_le hκ he hy

end IGBlueprint.Lib.N20_2

namespace IGBlueprint.Lib.LbHit.LbHyp

open InteractingSLE IGBlueprint.Lib.N20_2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {G : Set Ω}

variable (hH : LbHyp 𝓗 P κ m e x X B G)
include hH

/-- **No collision when `κ ≥ e²/4`.** -/
theorem ae_noCollision [IsProbabilityMeasure P] (hκ : 0 < κ) (he : e ^ 2 ≤ 4 * κ)
    (hx : x ∈ Ioo 0 (2 * π)) : ∀ᵐ ω ∂P, ω ∈ G → ∀ t, X t ω ∈ Ioo 0 (2 * π) := by
  have hO := obsHyp_hNC (m := m) hκ he
  have hall : ∀ᵐ ω ∂P, ∀ N : ℕ, ω ∈ G → ∃ Y : ℝ, ∀ t ≤ (N : ℝ≥0),
      (∀ u ≤ t, X u ω ∈ Ioo 0 (2 * π)) →
        Real.exp (-(0 * Atr X t ω)) * hNC κ m (X t ω) < Y := by
    rw [ae_all_iff]
    intro N
    refine hH.ae_bdd hO hx N (J := N) ?_
    simp
  filter_upwards [hall] with ω hω hG t
  by_contra hnot
  set S := {u : ℝ≥0 | X u ω ∉ Ioo 0 (2 * π)} with hSdef
  have hSc : IsClosed S := (isOpen_Ioo.preimage (hH.hXc ω)).isClosed_compl
  have hSne : S.Nonempty := ⟨t, hnot⟩
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hSc.csInf_mem hSne (OrderBot.bddBelow S)
  have hbefore : ∀ u < τ, X u ω ∈ Ioo 0 (2 * π) := fun u hu => by
    by_contra h
    exact absurd (csInf_le (OrderBot.bddBelow S) h) (not_le.2 hu)
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne zero_le fun h0 => ?_
    have : X 0 ω ∈ Ioo 0 (2 * π) := by rw [hH.X_zero' hG]; exact hx
    rw [← h0] at hτS
    exact hτS this
  have hsin0 : Real.sin (X τ ω / 2) = 0 := by
    have hI := hH.hXI ω τ
    rcases eq_or_lt_of_le hI.1 with h | h
    · rw [← h]; simp
    · rcases eq_or_lt_of_le hI.2 with h' | h'
      · rw [h', show 2 * π / 2 = π by ring, Real.sin_pi]
      · exact absurd ⟨h, h'⟩ hτS
  obtain ⟨N, hN⟩ := exists_nat_ge τ
  obtain ⟨Y, hY⟩ := hω N hG
  have htend : Tendsto (fun u : ℝ≥0 => Real.sin (X u ω / 2)) (𝓝[<] τ) (𝓝 0) := by
    rw [← hsin0]
    exact ((Real.continuous_sin.comp ((hH.hXc ω).div_const 2)).tendsto τ).mono_left
      nhdsWithin_le_nhds
  haveI : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ0⟩
  obtain ⟨u, hu1, hu2⟩ := ((htend.eventually (gt_mem_nhds (Real.exp_pos (-Y)))).and
    self_mem_nhdsWithin).exists
  have hu : u < τ := hu2
  have hXu := hbefore u hu
  have hlt := hY u (hu.le.trans hN) fun v hv => hbefore v (lt_of_le_of_lt hv hu)
  rw [zero_mul, neg_zero, Real.exp_zero, one_mul] at hlt
  have hs := sin_half_pos hXu
  have hlog : Real.log (Real.sin (X u ω / 2)) < -Y := by
    have := Real.log_lt_log hs hu1
    rwa [Real.log_exp] at this
  have := neg_log_le_hNC (m := m) hκ hXu
  linarith

end IGBlueprint.Lib.LbHit.LbHyp
