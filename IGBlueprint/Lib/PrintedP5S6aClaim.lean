import IGBlueprint.Lib.PrintedP5S6aPsi

/-!
# IG IV, Theorem 1.7: two rays with a common arc

The mean of a ray which runs through a simple arc, minus the reference field of the arc, has the boundary
values `κ₀ + m P` on the right of the arc and `κ₀ - 2λ + m P` on the left, with one integer `m`. So two
such rays differ by one integer multiple of `P` on both sides.

In the exterior disk of the ray the difference is a sum of the harmonic function of the marks and of the
imaginary parts of two logarithms. On each side the harmonic function has two floors, which are read from
the order of the driver, the force point and the two points over an arc point. The integer of the
logarithm is the same on the two sides because the loop made of the future of the ray does not wind
around the base of the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (puncDisc)

/-! ## The harmonic function of the marks on the circle -/

theorem cis_mul_cis_neg (t w : ℝ) : cis t * cis (-w) = cis (t - w) := by
  unfold cis
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem arg_one_sub_cis {x : ℝ} (hx : cis x ≠ 1) :
    (1 - cis x).arg = (x - 2 * π * ⌊x / (2 * π)⌋ - π) / 2 := by
  set n := ⌊x / (2 * π)⌋ with hn
  set y := x - 2 * π * n with hy
  have h2π : 0 < 2 * π := by positivity
  have hcis : cis y = cis x := by
    have := cis_add_int x (-n)
    rw [← this, hy]
    congr 1
    push_cast
    ring
  have h1 : (n : ℝ) ≤ x / (2 * π) := Int.floor_le _
  have h2 : x / (2 * π) < n + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ h2π] at h1
  rw [div_lt_iff₀ h2π] at h2
  have hy0 : 0 ≤ y := by rw [hy]; linarith
  have hy1 : y < 2 * π := by rw [hy]; linarith
  have hy2 : y ≠ 0 := fun h => hx (by rw [← hcis, h]; simp [cis])
  have hy3 : 0 < y := lt_of_le_of_ne hy0 hy2.symm
  have hs : 0 < Real.sin (y / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hform : 1 - cis y = ((2 * Real.sin (y / 2) : ℝ) : ℂ) *
      (Complex.cos (((y - π) / 2 : ℝ) : ℂ) + Complex.sin (((y - π) / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (y - π) / 2 = y / 2 - π / 2 by ring, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    have h3 : cis y = (Real.cos y : ℂ) + (Real.sin y : ℂ) * I := by
      unfold cis
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h4 : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
      have := Real.cos_two_mul (y / 2)
      rw [show 2 * (y / 2) = y by ring] at this
      rw [this, Real.cos_sq']
      ring
    have h5 : Real.sin y = 2 * Real.sin (y / 2) * Real.cos (y / 2) := by
      have := Real.sin_two_mul (y / 2)
      rwa [show 2 * (y / 2) = y by ring] at this
    rw [h3, h4, h5]
    push_cast
    ring
  rw [← hcis, hform, Complex.arg_mul_cos_add_sin_mul_I (by positivity)
    ⟨by linarith, by linarith [Real.pi_pos]⟩]

theorem one_sub_mem_slit {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : 1 - z ∈ slitPlane := by
  refine Or.inl ?_
  have h2 : z.re ≤ 1 := (Complex.re_le_norm z).trans hz.le
  have h3 : z.re ≠ 1 := fun h => by
    have h4 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    rw [h] at h4
    have h5 : z.im = 0 := mul_self_eq_zero.1 (by linarith)
    exact h1 (Complex.ext (by simpa using h) (by simpa using h5))
  rw [Complex.sub_re, Complex.one_re]
  exact sub_pos.2 (lt_of_le_of_ne h2 h3)

theorem harmonic_word (w v ρ q C : ℝ) (z : ℂ) :
    (CircleWord.reciprocal w v ρ).harmonic q C z = C - (w + ρ * v / 2) / Real.sqrt q -
      2 / Real.sqrt q * (1 - z * cis (-w)).arg - ρ / Real.sqrt q * (1 - z * cis (-v)).arg := by
  have h : ∀ f : (CircleWord.reciprocal w v ρ).Idx → ℝ, ∑ i, f i = f ⟨0, Nat.zero_lt_one⟩ :=
    fun f => Fin.sum_univ_one f
  unfold CircleWord.harmonic
  rw [h, h]
  rfl

theorem harmonic_cis {w v ρ q C t : ℝ} (hw : cis t ≠ cis w) (hv : cis t ≠ cis v) :
    (CircleWord.reciprocal w v ρ).harmonic q C (cis t) =
      C - (t - π) * ((2 + ρ) / (2 * Real.sqrt q)) +
        2 * (π / Real.sqrt q) * ⌊(t - w) / (2 * π)⌋ +
        ρ * (π / Real.sqrt q) * ⌊(t - v) / (2 * π)⌋ := by
  have h : ∀ x : ℝ, cis t ≠ cis x → cis (t - x) ≠ 1 := by
    intro x hx h1
    refine hx ?_
    rw [← cis_mul_cis_neg] at h1
    have h2 : cis (-x) * cis x = 1 := by
      rw [mul_comm, cis_mul_cis_neg, sub_self]
      simp [cis]
    calc cis t = cis t * (cis (-x) * cis x) := by rw [h2, mul_one]
      _ = cis x := by rw [← mul_assoc, h1, one_mul]
  rw [harmonic_word, cis_mul_cis_neg, cis_mul_cis_neg, arg_one_sub_cis (h w hw),
    arg_one_sub_cis (h v hv)]
  ring

/-! ## The points of the two sides -/

/-- The circle of the arc with the two points over an inner point of the arc. -/
structure SidePts (arc : ℝ → ℂ) (τ₀ : ℝ) where
  φ : ℝ → ℝ
  θ₀ : ℝ
  θ₁ : ℝ
  θL : ℝ
  θR : ℝ
  lt01 : θ₀ < θ₁
  lt1 : θ₁ < θ₀ + 2 * π
  cont : Continuous φ
  per : ∀ (u : ℝ) (m : ℤ), φ (u + m * (2 * π)) = φ u
  mem : ∀ u, φ u ∈ Icc (0 : ℝ) 1
  F_eq : ∀ u, F (baseArc arc) (cis u) = arc (φ u) - arc 0
  mono : StrictMonoOn φ (Icc θ₀ θ₁)
  anti : StrictAntiOn φ (Icc θ₁ (θ₀ + 2 * π))
  L : θL ∈ Ioo θ₀ θ₁
  R : θR ∈ Ioo θ₁ (θ₀ + 2 * π)
  φL : φ θL = τ₀
  φR : φ θR = τ₀

theorem exists_sidePts {arc : ℝ → ℂ} (h : ArcData arc) {τ₀ : ℝ} (hτ : τ₀ ∈ Ioo (0 : ℝ) 1) :
    Nonempty (SidePts arc τ₀) := by
  obtain ⟨θ₀, θ₁, φ, h01, h1, hc, hper, hmem, hF, h0, h1', hm, ha⟩ := ArcData.circle_param h
  obtain ⟨θL, hL, hφL⟩ := intermediate_value_Ioo h01.le hc.continuousOn
    (show τ₀ ∈ Ioo (φ θ₀) (φ θ₁) by rw [h0, h1']; exact hτ)
  have h2 : φ (θ₀ + 2 * π) = 0 := by
    have := hper θ₀ 1
    rw [Int.cast_one, one_mul] at this
    rw [this, h0]
  obtain ⟨θR, hR, hφR⟩ := intermediate_value_Ioo' h1.le hc.continuousOn
    (show τ₀ ∈ Ioo (φ (θ₀ + 2 * π)) (φ θ₁) by rw [h2, h1']; exact hτ)
  exact ⟨⟨φ, θ₀, θ₁, θL, θR, h01, h1, hc, hper, hmem, hF, hm, ha, hL, hR, hφL, hφR⟩⟩

theorem SidePts.preimage {arc : ℝ → ℂ} {τ₀ : ℝ} (P : SidePts arc τ₀) {xL xR τ u : ℝ}
    (hL : xL ∈ Icc P.θ₀ P.θ₁) (hR : xR ∈ Icc P.θ₁ (P.θ₀ + 2 * π)) (hφL : P.φ xL = τ)
    (hφR : P.φ xR = τ) (hu : P.φ u = τ) : cis u = cis xL ∨ cis u = cis xR := by
  have h2π : 0 < 2 * π := by positivity
  set n := ⌊(u - P.θ₀) / (2 * π)⌋ with hn
  set u' := u + ((-n : ℤ) : ℝ) * (2 * π) with hu'
  have h1 : (n : ℝ) ≤ (u - P.θ₀) / (2 * π) := Int.floor_le _
  have h2 : (u - P.θ₀) / (2 * π) < n + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ h2π] at h1
  rw [div_lt_iff₀ h2π] at h2
  have h3 : P.θ₀ ≤ u' := by rw [hu']; push_cast; linarith
  have h4 : u' ≤ P.θ₀ + 2 * π := by rw [hu']; push_cast; linarith
  have h5 : cis u' = cis u := cis_add_int u (-n)
  have h6 : P.φ u' = τ := by rw [hu', P.per, hu]
  rcases le_total u' P.θ₁ with h7 | h7
  · left
    rw [← h5, P.mono.injOn ⟨h3, h7⟩ hL (h6.trans hφL.symm)]
  · right
    rw [← h5, P.anti.injOn ⟨h7, h4⟩ hR (h6.trans hφR.symm)]

theorem SidePts.nearby {arc : ℝ → ℂ} (h : ArcData arc) {τ₀ : ℝ} (hτ : τ₀ ∈ Ioo (0 : ℝ) 1)
    (P : SidePts arc τ₀) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∃ δ ∈ Ioc 0 ρ, ∀ τ ∈ Icc (0 : ℝ) 1, arc τ ∈ ball (arc τ₀) δ → τ ∈ Ioo (0 : ℝ) 1 ∧
      (∃ w ∈ Ioo (-r) r, P.φ (P.θL + w) = τ ∧ P.θL + w ∈ Ioo P.θ₀ P.θ₁) ∧
      (∃ w ∈ Ioo (-r) r, P.φ (P.θR + w) = τ ∧ P.θR + w ∈ Ioo P.θ₁ (P.θ₀ + 2 * π)) := by
  obtain ⟨r', hr', hr'r, hL1, hL2, hR1, hR2⟩ : ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ P.θ₀ < P.θL - r' ∧
      P.θL + r' < P.θ₁ ∧ P.θ₁ < P.θR - r' ∧ P.θR + r' < P.θ₀ + 2 * π := by
    have h1 := P.L.1
    have h2 := P.L.2
    have h3 := P.R.1
    have h4 := P.R.2
    have hm : 0 < min r (min (min (P.θL - P.θ₀) (P.θ₁ - P.θL))
        (min (P.θR - P.θ₁) (P.θ₀ + 2 * π - P.θR))) := by
      refine lt_min hr (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) <;> linarith
    set m := min r (min (min (P.θL - P.θ₀) (P.θ₁ - P.θL))
        (min (P.θR - P.θ₁) (P.θ₀ + 2 * π - P.θR))) with hm'
    have e1 : m ≤ r := min_le_left _ _
    have e2 : m ≤ P.θL - P.θ₀ :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have e3 : m ≤ P.θ₁ - P.θL :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have e4 : m ≤ P.θR - P.θ₁ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have e5 : m ≤ P.θ₀ + 2 * π - P.θR :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨m / 2, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have a1 : P.φ (P.θL - r') < τ₀ :=
    (P.mono ⟨hL1.le, by linarith [P.L.2]⟩ ⟨P.L.1.le, P.L.2.le⟩ (by linarith)).trans_eq P.φL
  have a2 : τ₀ < P.φ (P.θL + r') :=
    P.φL.symm.trans_lt (P.mono ⟨P.L.1.le, P.L.2.le⟩ ⟨by linarith [P.L.1], hL2.le⟩ (by linarith))
  have a3 : τ₀ < P.φ (P.θR - r') :=
    P.φR.symm.trans_lt (P.anti ⟨hR1.le, by linarith [P.R.2]⟩ ⟨P.R.1.le, P.R.2.le⟩ (by linarith))
  have a4 : P.φ (P.θR + r') < τ₀ :=
    (P.anti ⟨P.R.1.le, P.R.2.le⟩ ⟨by linarith [P.R.1], hR2.le⟩ (by linarith)).trans_eq P.φR
  obtain ⟨η, hη, e1, e2, e3, e4, e5, e6⟩ : ∃ η : ℝ, 0 < η ∧ P.φ (P.θL - r') ≤ τ₀ - η ∧
      τ₀ + η ≤ P.φ (P.θL + r') ∧ τ₀ + η ≤ P.φ (P.θR - r') ∧ P.φ (P.θR + r') ≤ τ₀ - η ∧
      η ≤ τ₀ ∧ η ≤ 1 - τ₀ := by
    refine ⟨min (min (min (τ₀ - P.φ (P.θL - r')) (P.φ (P.θL + r') - τ₀))
      (min (P.φ (P.θR - r') - τ₀) (τ₀ - P.φ (P.θR + r')))) (min τ₀ (1 - τ₀)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hτ.1
      have := hτ.2
      refine lt_min (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) (lt_min ?_ ?_) <;> linarith
    · have := (min_le_left _ (min τ₀ (1 - τ₀))).trans ((min_le_left _ (min
        (P.φ (P.θR - r') - τ₀) (τ₀ - P.φ (P.θR + r')))).trans
        (min_le_left (τ₀ - P.φ (P.θL - r')) (P.φ (P.θL + r') - τ₀)))
      linarith
    · have := (min_le_left _ (min τ₀ (1 - τ₀))).trans ((min_le_left _ (min
        (P.φ (P.θR - r') - τ₀) (τ₀ - P.φ (P.θR + r')))).trans
        (min_le_right (τ₀ - P.φ (P.θL - r')) (P.φ (P.θL + r') - τ₀)))
      linarith
    · have := (min_le_left _ (min τ₀ (1 - τ₀))).trans ((min_le_right (min
        (τ₀ - P.φ (P.θL - r')) (P.φ (P.θL + r') - τ₀)) _).trans
        (min_le_left (P.φ (P.θR - r') - τ₀) (τ₀ - P.φ (P.θR + r'))))
      linarith
    · have := (min_le_left _ (min τ₀ (1 - τ₀))).trans ((min_le_right (min
        (τ₀ - P.φ (P.θL - r')) (P.φ (P.θL + r') - τ₀)) _).trans
        (min_le_right (P.φ (P.θR - r') - τ₀) (τ₀ - P.φ (P.θR + r'))))
      linarith
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  set K' : Set ℂ := arc '' (Icc 0 1 \ Ioo (τ₀ - η) (τ₀ + η)) with hK'
  have hK'c : IsClosed K' :=
    ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (h.cont.mono sdiff_subset)).isClosed
  have hx : arc τ₀ ∈ K'ᶜ := by
    rintro ⟨τ, ⟨hτ1, hτ2⟩, he⟩
    have := h.inj hτ1 ⟨hτ.1.le, hτ.2.le⟩ he
    exact hτ2 (by rw [this]; exact ⟨by linarith, by linarith⟩)
  obtain ⟨δ, hδ, hδK⟩ := Metric.isOpen_iff.1 hK'c.isOpen_compl _ hx
  refine ⟨min δ ρ, ⟨lt_min hδ hρ, min_le_right _ _⟩, fun τ hτI hτb => ?_⟩
  have hτη : τ ∈ Ioo (τ₀ - η) (τ₀ + η) := by
    by_contra hc
    exact hδK (ball_subset_ball (min_le_left _ _) hτb) ⟨τ, ⟨hτI, hc⟩, rfl⟩
  refine ⟨⟨by linarith [hτη.1], by linarith [hτη.2]⟩, ?_, ?_⟩
  · obtain ⟨x, hx1, hx2⟩ := intermediate_value_Ioo (show P.θL - r' ≤ P.θL + r' by linarith)
      P.cont.continuousOn (show τ ∈ Ioo (P.φ (P.θL - r')) (P.φ (P.θL + r')) from
        ⟨by linarith [hτη.1], by linarith [hτη.2]⟩)
    have e : P.θL + (x - P.θL) = x := by ring
    refine ⟨x - P.θL, ⟨by linarith [hx1.1], by linarith [hx1.2]⟩, by rw [e, hx2], ?_⟩
    rw [e]
    exact ⟨hL1.trans hx1.1, hx1.2.trans hL2⟩
  · obtain ⟨x, hx1, hx2⟩ := intermediate_value_Ioo' (show P.θR - r' ≤ P.θR + r' by linarith)
      P.cont.continuousOn (show τ ∈ Ioo (P.φ (P.θR + r')) (P.φ (P.θR - r')) from
        ⟨by linarith [hτη.1], by linarith [hτη.2]⟩)
    have e : P.θR + (x - P.θR) = x := by ring
    refine ⟨x - P.θR, ⟨by linarith [hx1.1], by linarith [hx1.2]⟩, by rw [e, hx2], ?_⟩
    rw [e]
    exact ⟨hR1.trans hx1.1, hx1.2.trans hR2⟩

/-! ## The loop does not wind -/

/-- `Γ - z` has a continuous logarithm which closes up. -/
def Unwound (Γ : ℝ → ℂ) (a b : ℝ) (z : ℂ) : Prop :=
  ∃ l : ℝ → ℂ, ContinuousOn l (Icc a b) ∧ (∀ t ∈ Icc a b, Complex.exp (l t) = Γ t - z) ∧ l a = l b

section Loop

variable {Γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hΓ : ContinuousOn Γ (Icc a b)) (hcl : Γ a = Γ b)
include hab hΓ hcl

omit hab in
theorem unwound_near {z z' : ℂ} {d : ℝ} (hd : ∀ t ∈ Icc a b, d ≤ ‖Γ t - z‖) (hz : ‖z' - z‖ < d) :
    Unwound Γ a b z ↔ Unwound Γ a b z' := by
  have hd0 : 0 < d := (norm_nonneg _).trans_lt hz
  have hne : ∀ t ∈ Icc a b, Γ t - z ≠ 0 := fun t ht =>
    norm_pos_iff.1 (hd0.trans_le (hd t ht))
  set m : ℝ → ℂ := fun t => Complex.log (1 - (z' - z) / (Γ t - z)) with hm
  have hlt : ∀ t ∈ Icc a b, ‖(z' - z) / (Γ t - z)‖ < 1 := by
    intro t ht
    rw [norm_div, div_lt_one (hd0.trans_le (hd t ht))]
    exact hz.trans_le (hd t ht)
  have hsl : ∀ t ∈ Icc a b, 1 - (z' - z) / (Γ t - z) ∈ slitPlane := by
    intro t ht
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact hlt t ht)
  have hmc : ContinuousOn m (Icc a b) :=
    (continuousOn_const.sub (continuousOn_const.div (hΓ.sub continuousOn_const) hne)).clog hsl
  have hme : ∀ t ∈ Icc a b, Complex.exp (m t) * (Γ t - z) = Γ t - z' := by
    intro t ht
    have h1 := hne t ht
    rw [hm]
    simp only
    rw [Complex.exp_log (slitPlane_ne_zero (hsl t ht))]
    field_simp
    ring
  have hmab : m a = m b := by rw [hm]; simp only [hcl]
  constructor
  · rintro ⟨l, hl, he, hlab⟩
    refine ⟨fun t => m t + l t, hmc.add hl, fun t ht => ?_, by simp only [hmab, hlab]⟩
    rw [Complex.exp_add, he t ht, hme t ht]
  · rintro ⟨l, hl, he, hlab⟩
    refine ⟨fun t => l t - m t, hl.sub hmc, fun t ht => ?_, by simp only [hmab, hlab]⟩
    rw [Complex.exp_sub, he t ht, ← hme t ht, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

theorem unwound_far : ∃ M : ℝ, ∀ z : ℂ, M < ‖z‖ → Unwound Γ a b z := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΓ
  refine ⟨M, fun z hz => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hM0.trans_lt hz)
  have hsl : ∀ t ∈ Icc a b, 1 - Γ t / z ∈ slitPlane := by
    intro t ht
    rw [sub_eq_add_neg]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_neg, norm_div, div_lt_one (hM0.trans_lt hz)]
    exact (hM t ht).trans_lt hz
  refine ⟨fun t => Complex.log (-z) + Complex.log (1 - Γ t / z), ?_, fun t ht => ?_, ?_⟩
  · exact continuousOn_const.add ((continuousOn_const.sub (hΓ.div_const z)).clog hsl)
  · rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hz0),
      Complex.exp_log (slitPlane_ne_zero (hsl t ht))]
    field_simp
    ring
  · simp only [hcl]

theorem unwound_preconnected {S : Set ℂ} (hS : IsPreconnected S)
    (hdis : ∀ z ∈ S, z ∉ Γ '' Icc a b) {z₀ : ℂ} (h0 : z₀ ∈ S) (hu : Unwound Γ a b z₀) :
    ∀ z ∈ S, Unwound Γ a b z := by
  set C := Γ '' Icc a b with hC
  have hCc : IsClosed C := (isCompact_Icc.image_of_continuousOn hΓ).isClosed
  have hCne : C.Nonempty := ⟨Γ a, mem_image_of_mem _ ⟨le_rfl, hab⟩⟩
  have hd : ∀ z ∈ S, 0 < infDist z C := fun z hz => (hCc.notMem_iff_infDist_pos hCne).1 (hdis z hz)
  have hbd : ∀ z : ℂ, ∀ t ∈ Icc a b, infDist z C ≤ ‖Γ t - z‖ := fun z t ht => by
    rw [← dist_eq_norm, dist_comm]
    exact infDist_le_dist_of_mem (mem_image_of_mem _ ht)
  set U := ⋃ z ∈ {z | z ∈ S ∧ Unwound Γ a b z}, ball z (infDist z C / 2) with hU
  set V := ⋃ z ∈ {z | z ∈ S ∧ ¬Unwound Γ a b z}, ball z (infDist z C / 2) with hV
  have hUo : IsOpen U := isOpen_biUnion fun _ _ => isOpen_ball
  have hVo : IsOpen V := isOpen_biUnion fun _ _ => isOpen_ball
  have hcov : S ⊆ U ∪ V := by
    intro z hz
    have hm : z ∈ ball z (infDist z C / 2) := mem_ball_self (half_pos (hd z hz))
    by_cases hc : Unwound Γ a b z
    · exact Or.inl (mem_biUnion (show z ∈ {z | z ∈ S ∧ Unwound Γ a b z} from ⟨hz, hc⟩) hm)
    · exact Or.inr (mem_biUnion (show z ∈ {z | z ∈ S ∧ ¬Unwound Γ a b z} from ⟨hz, hc⟩) hm)
  have hdisj : Disjoint U V := by
    rw [disjoint_left]
    intro y hyU hyV
    obtain ⟨z1, ⟨hz1, hu1⟩, hy1⟩ := mem_iUnion₂.1 hyU
    obtain ⟨z2, ⟨hz2, hu2⟩, hy2⟩ := mem_iUnion₂.1 hyV
    rw [mem_ball] at hy1 hy2
    have h12 : dist z1 z2 < (infDist z1 C + infDist z2 C) / 2 := by
      have := dist_triangle_left z1 z2 y
      linarith
    refine hu2 ?_
    rcases le_total (infDist z2 C) (infDist z1 C) with h | h
    · refine (unwound_near hΓ hcl (hbd z1) ?_).1 hu1
      rw [← dist_eq_norm, dist_comm]
      linarith
    · refine (unwound_near hΓ hcl (hbd z2) ?_).2 hu1
      rw [← dist_eq_norm]
      linarith
  have h0U : (S ∩ U).Nonempty := ⟨z₀, h0, mem_biUnion
    (show z₀ ∈ {z | z ∈ S ∧ Unwound Γ a b z} from ⟨h0, hu⟩) (mem_ball_self (half_pos (hd _ h0)))⟩
  have hsub := hS.subset_left_of_subset_union hUo hVo hdisj hcov h0U
  intro z hz
  by_contra hc
  exact disjoint_left.1 hdisj (hsub hz) (mem_biUnion
    (show z ∈ {z | z ∈ S ∧ ¬Unwound Γ a b z} from ⟨hz, hc⟩) (mem_ball_self (half_pos (hd z hz))))

end Loop

theorem subset_or_of_split {P Q S : Set ℂ} {x : ℂ} (hS : IsPreconnected S) (hsub : S ⊆ P ∪ Q)
    (hP : closure P ⊆ P ∪ {x}) (hQ : closure Q ⊆ Q ∪ {x}) (hx : x ∉ S) (hd : Disjoint P Q) :
    S ⊆ P ∨ S ⊆ Q := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨a, haS, haP⟩ := not_subset.1 hc.1
  obtain ⟨b, hbS, hbQ⟩ := not_subset.1 hc.2
  have haQ : a ∈ Q := (hsub haS).resolve_left haP
  have hbP : b ∈ P := (hsub hbS).resolve_right hbQ
  have h1 : ∀ z ∈ S, z ∈ P → z ∉ closure Q := fun z hz hzP hzc => by
    rcases hQ hzc with h | h
    · exact disjoint_left.1 hd hzP h
    · exact hx (by rw [← mem_singleton_iff.1 h]; exact hz)
  have h2 : ∀ z ∈ S, z ∈ Q → z ∉ closure P := fun z hz hzQ hzc => by
    rcases hP hzc with h | h
    · exact disjoint_left.1 hd h hzQ
    · exact hx (by rw [← mem_singleton_iff.1 h]; exact hz)
  obtain ⟨z, hz, hz1, hz2⟩ := hS (closure Q)ᶜ (closure P)ᶜ isClosed_closure.isOpen_compl
    isClosed_closure.isOpen_compl
    (fun z hz => (hsub hz).imp (fun h => h1 z hz h) (fun h => h2 z hz h))
    ⟨b, hbS, h1 b hbS hbP⟩ ⟨a, haS, h2 a haS haQ⟩
  rcases hsub hz with h | h
  · exact hz2 (subset_closure h)
  · exact hz1 (subset_closure h)

/-! ## One ray -/

/-- **One ray.** The integer `m` is the same on the two sides. The limits are taken along any filter
whose points come to the side in the exterior disk of the arc. -/
theorem ray_sides {k : ℝ} (hk : 0 < k) {arc : ℝ → ℂ} (h : ArcData arc) {τ₀ : ℝ}
    (hτ : τ₀ ∈ Ioo (0 : ℝ) 1) (P : SidePts arc τ₀) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : arc 0 ∉ closedBall (arc τ₀) ρ) (h1 : arc 1 ∉ closedBall (arc τ₀) ρ)
    {θ : ℂ → ℝ} (hθ : ContinuousOn θ (ball (arc τ₀) ρ))
    (hθa : ∀ z ∈ ball (arc τ₀) ρ, ArgOf (θ z) (z - arc 0))
    {e : PlaneRay} {T : ℝ} {q : ℂ} (he : ArcRay e T q arc (arc τ₀) ρ) :
    ∃ m : ℤ, ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Ioo (-r) r, ∀ (l : Filter ℂ) (g : ℂ → ℂ),
      (∀ᶠ z in l, g z ∈ ball (arc τ₀) ρ \ arc '' Icc 0 1) →
      (Tendsto (fun z => J (baseArc arc) (g z - arc 0)) l (𝓝 (cis (P.θL + w))) →
        Tendsto (fun z => e.mean (Seed.flow k 0 0) T (g z - q) -
          arcField k (arc '' Icc 0 1) (arc 0) θ (g z)) l
          (𝓝 ((Seed.flow k 0 0).C - 2 * lam k + m * period k))) ∧
      (Tendsto (fun z => J (baseArc arc) (g z - arc 0)) l (𝓝 (cis (P.θR + w))) →
        Tendsto (fun z => e.mean (Seed.flow k 0 0) T (g z - q) -
          arcField k (arc '' Icc 0 1) (arc 0) θ (g z)) l
          (𝓝 ((Seed.flow k 0 0).C + m * period k))) := by
  have h2π : 0 < 2 * π := by positivity
  obtain ⟨s, hS⟩ := split_trace h hτ hρ h0 h1 he
  obtain ⟨hc, ⟨u, t, hut, htT, hinj, hu0, ht1, himg⟩, hnear, hfree⟩ := he
  have hg := hc.1
  set K := e.trace T with hKdef
  have hK : Hull K := hull_trace hg le_rfl
  obtain ⟨-, hex, hjc⟩ := Hull.ray_eq (e := e) (K := K) (by rw [capOf_trace hg le_rfl])
  rw [capOf_trace hg le_rfl] at hex hjc
  have hcap : capOf K = T := capOf_trace hg le_rfl
  -- the arc lies in the trace
  have hq : ∀ z ∈ arc '' Icc 0 1, z - q ∈ K := by
    intro z hz
    rw [← himg] at hz
    obtain ⟨σ, hσ, rfl⟩ := hz
    rw [add_sub_cancel_right]
    exact mem_insert_of_mem _ (mem_image_of_mem _ (hσ.2.trans htT))
  have hF1 : ∀ z ∈ ball (arc τ₀) ρ, z ∉ arc '' Icc 0 1 → z - q ∈ ext K := by
    intro z hz hz'
    have := hfree z ⟨hz, hz'⟩
    rwa [hex] at this
  obtain ⟨N, hNd, hN0, hNe⟩ := exists_log_beta h hK hq
  obtain ⟨Λ, hΛd, hΛ0, hΛe⟩ := exists_log_psi h hK hq
  have hsub : (puncDisc : Set ℂ) ⊆ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (mem_punc.1 hz).1
  have hNc : ContinuousOn N (puncDisc : Set ℂ) := hNd.continuousOn.mono hsub
  have hΛc : ContinuousOn Λ (puncDisc : Set ℂ) := hΛd.continuousOn.mono hsub
  set b : ℂ := arc 0 - q with hb
  set x' : ℂ := arc τ₀ - q with hx'
  set W : ℝ := -e.U T with hW
  set V : ℝ := -(e.U T + e.X T) with hV
  set C : ℝ := (Seed.flow k 0 0).C with hC
  -- the constants
  have hlam : lam k = π / Real.sqrt k := rfl
  have hchi : chi k = 2 / Real.sqrt k - Real.sqrt k / 2 := rfl
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hsk2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.le
  have hρ' : (Seed.flow k 0 0).ρ = 2 - k := by simp [Seed.flow]
  have hrel : (2 + (2 - k)) / (2 * Real.sqrt k) = chi k := by
    rw [hchi]
    field_simp
    linear_combination hsk2
  have ha' : (Seed.flow k 0 0).a = 2 * chi k := by
    have h1 : (Seed.flow k 0 0).A = 0 := by
      rw [Seed.A, Seed.r, Seed.σ, hρ']
      show (2 - k + 2) * lam k / fullTurn - chi k = 0
      rw [← hrel, hlam, show fullTurn = 2 * π from rfl]
      field_simp
      ring
    rw [Seed.a, h1, add_zero]
    rfl
  have hper : period k = 2 * π * chi k := rfl
  -- the formula in the exterior disk
  set Δ : ℂ → ℝ := fun y => e.mean (Seed.flow k 0 0) T (F K y) -
    arcField k (arc '' Icc 0 1) (arc 0) θ (F K y + q) with hΔ
  have hFq : ∀ y ∈ (puncDisc : Set ℂ), F K y + q ∉ arc '' Icc 0 1 := fun y hy hc' => by
    have h2 := hq _ hc'
    rw [add_sub_cancel_right] at h2
    exact Hull.ext_disjoint (hK.F_mem hy) h2
  have hform : ∀ y ∈ (puncDisc : Set ℂ), Δ y =
      (CircleWord.reciprocal W V (2 - k)).harmonic k C y - π * chi k +
        chi k * ((N y).im + (Λ y).im - θ (F K y + q)) := by
    obtain ⟨-, -, hAd, hAt, -⟩ := p5_S6a_arc arc h.cont h.inj
    obtain ⟨hQd, hQt, hQe⟩ := IGBlueprint.Lib.N21_3.extLog_Q_spec (e := e) (s := T)
      (hg.2.2.2 T le_rfl).2.1.1
    obtain ⟨hLd, hLt, hLe⟩ := IGBlueprint.Lib.N21_3.extLog_L_spec (e := e) (s := T)
      (hg.2.2.2 T le_rfl).2.1.1
    set Q := e.extLog T (fun x => x * e.jCoord T x / Real.exp T) with hQ
    set Lf := e.extLog T (fun x => -x ^ 2 * deriv (e.jCoord T) x / Real.exp T) with hLf
    set A := arcLog (arc '' Icc 0 1) (arc 0) with hA
    set M : ℂ → ℂ := fun y => 2 * Q (F K y) - Lf (F K y) - A (F K y + q) - N y - Λ y with hM
    have hmapsE : MapsTo (F K) (puncDisc : Set ℂ) (e.exterior T) := fun y hy => by
      rw [hex]; exact hK.F_mem hy
    have hFc : ContinuousOn (F K) (puncDisc : Set ℂ) := hK.F_diff.continuousOn
    have hMc : ContinuousOn M (puncDisc : Set ℂ) := by
      refine ((((continuousOn_const.mul (hQd.continuousOn.comp hFc hmapsE)).sub
        (hLd.continuousOn.comp hFc hmapsE)).sub ?_).sub hNc).sub hΛc
      exact hAd.continuousOn.comp (hFc.add continuousOn_const) fun y hy => hFq y hy
    have hM1 : ∀ y ∈ (puncDisc : Set ℂ), Complex.exp (M y) = 1 := by
      intro y hy
      obtain ⟨hy1, hy0⟩ := mem_punc.1 hy
      have hFy : F K y ∈ e.exterior T := hmapsE hy
      have hj : e.jCoord T (F K y) = y := by rw [hjc]; exact hK.J_F hy
      have hj' : deriv (e.jCoord T) (F K y) = (deriv (F K) y)⁻¹ := by
        rw [hjc, (hK.J_deriv (hK.F_mem hy)).deriv, hK.J_F hy]
      have hpm : psi arc K q y ∈ (puncDisc : Set ℂ) := psi_mem h hK hq hy
      have hsubm : F K y - b ∈ ext (baseArc arc) := F_sub_mem h hK hq hy
      have hArc : Complex.exp (A (F K y + q)) =
          -(psi arc K q y * deriv (F (baseArc arc)) (psi arc K q y)) / (F K y - b) := by
        have h3 := (p5_S6a_arc arc h.cont h.inj).2.2.2.2 _ (hFq y hy)
        rw [ArcData.arcCoord_eq h, ArcData.deriv_arcCoord h] at h3
        rw [hA, h3]
        have h4 : F K y + q - arc 0 = F K y - b := by rw [hb]; ring
        have h5 : deriv (J (baseArc arc)) (F K y - b) =
            (deriv (F (baseArc arc)) (psi arc K q y))⁻¹ :=
          (h.hull.J_deriv hsubm).deriv
        rw [h4, h5, show J (baseArc arc) (F K y - b) = psi arc K q y from rfl]
        rw [div_mul_eq_div_div, div_inv_eq_mul]
        ring
      have hpsi' : deriv (psih arc K q) y =
          (deriv (F (baseArc arc)) (psi arc K q y))⁻¹ * deriv (F K) y := by
        have h3 : psih arc K q =ᶠ[𝓝 y] psi arc K q := by
          filter_upwards [(puncDisc.isOpen).mem_nhds hy] with z hz
          exact psih_of_ne hz
        have h4 : HasDerivAt (F K) (deriv (F K) y) y :=
          (hK.F_diff.differentiableAt (puncDisc.isOpen.mem_nhds hy)).hasDerivAt
        have h5 := (h.hull.J_deriv hsubm).comp y (h4.sub_const b)
        rw [h3.deriv_eq]
        exact h5.deriv
      have hd1 : deriv (F K) y ≠ 0 := hK.deriv_F_ne hy
      have hd2 : deriv (F (baseArc arc)) (psi arc K q y) ≠ 0 := h.hull.deriv_F_ne hpm
      have hp0 : psi arc K q y ≠ 0 := (mem_punc.1 hpm).2
      have hFb : F K y - b ≠ 0 := fun hz => by
        refine Hull.ext_disjoint hsubm ?_
        rw [hz]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, sub_self _⟩
      have hF0 : F K y ≠ 0 := fun hz => by
        refine Hull.ext_disjoint (hK.F_mem hy) ?_
        rw [hz]
        exact mem_insert _ _
      have hexp : Complex.exp (T : ℂ) ≠ 0 := Complex.exp_ne_zero _
      have h2Q : Complex.exp (2 * Q (F K y)) = (F K y * y / Real.exp T) ^ 2 := by
        rw [two_mul, Complex.exp_add, hQe _ hFy, hj, sq]
      rw [hM]
      simp only
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, h2Q, hLe _ hFy, hArc,
        hNe y hy, hΛe y hy, hj', hpsi', psih_of_ne hy, hcap]
      rw [Complex.ofReal_exp]
      field_simp
    have hMt : Tendsto M (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) := by
      have hFt := tendsto_F_zero hK
      have hN' : Tendsto N (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) := by
        have := (hNd.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).tendsto
        rw [hN0] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hΛ' : Tendsto Λ (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) := by
        have := (hΛd.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).tendsto
        rw [hΛ0] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hAq : Tendsto (fun y => A (F K y + q)) (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) :=
        hAt.comp (Tendsto.comp (show Tendsto (fun z : ℂ => z + q) (cocompact ℂ) (cocompact ℂ) from
          (Homeomorph.addRight q).map_cocompact.le) hFt)
      have := ((((hQt.comp hFt).const_mul 2).sub (hLt.comp hFt)).sub hAq).sub hN' |>.sub hΛ'
      simpa using this
    have hne : (𝓝[(puncDisc : Set ℂ)] (0 : ℂ)).NeBot := by
      rw [nhds_punc]; infer_instance
    have hM0 : ∀ y ∈ (puncDisc : Set ℂ), M y = 0 := by
      intro y hy
      have h3 : Tendsto M (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 (M y)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact const_of_exp_eq_one isPreconnected_punc hMc hM1 hy hz
      exact tendsto_nhds_unique h3 hMt
    intro y hy
    have hFy : F K y ∈ e.exterior T := hmapsE hy
    have hj : e.jCoord T (F K y) = y := by rw [hjc]; exact hK.J_F hy
    have hmean : e.mean (Seed.flow k 0 0) T (F K y) =
        (CircleWord.reciprocal W V (2 - k)).harmonic k C y +
          (2 * chi k * (Q (F K y)).im - chi k * (Lf (F K y)).im - π * chi k) := by
      have h3 : (e.lifted (2 - k) T) = CircleWord.reciprocal W V (2 - k) := rfl
      rw [PlaneRay.mean, ite_eq_left hFy, PlaneRay.extMean, hj, hρ', h3, PlaneRay.chartTerm, ← hQ,
        ← hLf, ha', show (Seed.flow k 0 0).b = 0 from rfl,
        show (Seed.flow k 0 0).σ = chi k from rfl, show (Seed.flow k 0 0).q = k from rfl, ← hC]
      ring
    have him := congrArg Complex.im (hM0 y hy)
    simp only [hM, Complex.sub_im, Complex.zero_im] at him
    rw [show (2 * Q (F K y)).im = 2 * (Q (F K y)).im by
      rw [two_mul, Complex.add_im, two_mul]] at him
    simp only [hΔ]
    rw [hmean, arcField, ← hA]
    linear_combination (chi k) * him
  -- the boundary value at a point of a side
  set Vt : ℝ → ℝ := fun t =>
    (CircleWord.reciprocal W V (2 - k)).harmonic k C (cis t) - π * chi k +
      chi k * ((cN N (cis t)).im - θ (F K (cis t) + q)) with hVt
  have hVtp : ∀ t t' : ℝ, cis t = cis t' → Vt t = Vt t' := fun t t' h => by
    simp only [hVt, h]
  have hside : ∀ (θS a c : ℝ), θS ∈ Ioo a c → InjOn P.φ (Icc a c) → P.φ θS = τ₀ →
      ∃ (r : ℝ) (θT : ℝ → ℝ) (r₀ : ℝ), 0 < r ∧ r ≤ r₀ ∧
        ContinuousOn θT (Ioo (-r) r) ∧ StrictMonoOn θT (Ioo (-r) r) ∧
        ∀ w ∈ Ioo (-r) r, θS + w ∈ Ioo a c ∧ arc (P.φ (θS + w)) ∈ ball (arc τ₀) ρ ∧
          Tendsto (fun z => J K (arcSide arc θS z - q)) (𝓝[halfDisk r₀] (w : ℂ))
            (𝓝 (cis (θT w))) ∧
          F K (cis (θT w)) = arc (P.φ (θS + w)) - q ∧
          Tendsto (psi arc K q) (𝓝[(puncDisc : Set ℂ)] cis (θT w)) (𝓝 (cis (θS + w))) ∧
          (cis (θT w) ≠ cis W → cis (θT w) ≠ cis V →
            Tendsto Δ (𝓝[(puncDisc : Set ℂ)] cis (θT w)) (𝓝 (Vt (θT w)))) := by
    intro θS a c hθS hm hφS
    have h0x : arcSide arc θS 0 = arc τ₀ := by
      have := arcSide_real P.F_eq θS 0
      simp only [Complex.ofReal_zero, add_zero] at this
      rw [this, hφS]
    obtain ⟨R, hR, hRI, hfc, hfi, hfd, hfm⟩ := exists_sideChart h P.F_eq P.mem hθS hm hρ
    have hm' : ∀ z ∈ halfDisk R, arcSide arc θS z - q ∈ ext K := fun z hz => by
      obtain ⟨h3, h4⟩ := hfm hz
      rw [h0x] at h3
      exact hF1 _ h3 h4
    obtain ⟨θT, A, hθc, hθm, hlim, -⟩ :=
      hull_side hK (f := arcSide arc θS) (c := q) hR hfc (hfi.mono subset_closure) hfd hm'
        fun y _ => by
          rw [arcSide_real P.F_eq]
          exact hq _ (mem_image_of_mem _ (P.mem _))
    have hcont : Continuous fun w : ℝ => arc (P.φ (θS + w)) :=
      h.cont.comp_continuous (P.cont.comp (continuous_const.add continuous_id)) fun _ => P.mem _
    have hev : ∀ᶠ w : ℝ in 𝓝 0, arc (P.φ (θS + w)) ∈ ball (arc τ₀) ρ := by
      refine hcont.tendsto 0 (isOpen_ball.mem_nhds ?_)
      rw [add_zero, hφS]
      exact mem_ball_self hρ
    obtain ⟨r1, hr1, hr1b⟩ := Metric.eventually_nhds_iff_ball.1 hev
    set r := min r1 R with hr
    have hr0 : 0 < r := lt_min hr1 hR
    have hrR : r ≤ R := min_le_right _ _
    have hsubI : Ioo (-r) r ⊆ Ioo (-R) R := Ioo_subset_Ioo (neg_le_neg hrR) hrR
    refine ⟨r, θT, R, hr0, hrR, hθc.mono hsubI, hθm.mono hsubI, fun w hw => ?_⟩
    have hwR := hsubI hw
    have hwb : arc (P.φ (θS + w)) ∈ ball (arc τ₀) ρ := by
      refine hr1b w (mem_ball_zero_iff.2 ?_)
      rw [Real.norm_eq_abs, abs_lt]
      have h3 : r ≤ r1 := min_le_left _ _
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hw1 := (hlim w hwR).1
    have hw2 : F K (cis (θT w)) = arc (P.φ (θS + w)) - q := by
      rw [(hlim w hwR).2, arcSide_real P.F_eq]
    obtain ⟨t', Ψ, ε, d, r', hε, hε2, hd, hr', hl', hFt, hΨd, hΨe, hΨa, hΨ'⟩ :=
      side_core h hK hq P.F_eq P.mem (hRI w hwR) hm hF1 hwb
    have htt : cis t' = cis (θT w) := by
      have h3 : Tendsto (fun z : ℂ => z + w) (𝓝[halfDisk r'] 0) (𝓝[halfDisk R] (w : ℂ)) := by
        have h4 : Tendsto (fun z : ℂ => z + w) (𝓝[halfDisk r'] 0) (𝓝 (w : ℂ)) := by
          have : Tendsto (fun z : ℂ => z + w) (𝓝 0) (𝓝 (0 + (w : ℂ))) :=
            tendsto_id.add_const _
          rw [zero_add] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine tendsto_nhdsWithin_iff.2 ⟨h4, ?_⟩
        have h5 : ‖(w : ℂ)‖ < R := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact hwR
        filter_upwards [self_mem_nhdsWithin, h4.norm.eventually_lt_const h5] with z hz hz'
        refine mem_halfDisk'.2 ⟨?_, hz'⟩
        simpa using (mem_halfDisk'.1 hz).1
      have h6 : Tendsto (fun z => J K (arcSide arc (θS + w) z - q)) (𝓝[halfDisk r'] 0)
          (𝓝 (cis (θT w))) := by
        refine (hw1.comp h3).congr fun z => ?_
        show J K (arcSide arc θS (z + w) - q) = J K (arcSide arc (θS + w) z - q)
        rw [show arcSide arc θS (z + w) = arcSide arc (θS + w) z by
          unfold arcSide
          rw [Complex.ofReal_add]
          ring_nf]
      have : (𝓝[halfDisk r'] ((0 : ℝ) : ℂ)).NeBot :=
        neBot_halfDisk' ⟨neg_lt_zero.2 hr', hr'⟩
      rw [Complex.ofReal_zero] at this
      exact tendsto_nhds_unique hl' h6
    rw [htt] at hFt hΨd hΨe hΨa hΨ'
    set a' := cis (θT w) with ha'def
    have ha1 : ‖a'‖ = 1 := norm_cis' _
    have haε : a' ∈ ball a' ε := mem_ball_self hε
    have hΨc : ContinuousAt Ψ a' := hΨd.continuousOn.continuousAt (isOpen_ball.mem_nhds haε)
    have hpsit : Tendsto (psi arc K q) (𝓝[(puncDisc : Set ℂ)] a') (𝓝 (cis (θS + w))) := by
      rw [← hΨa]
      refine (hΨc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds haε)] with y hy hy'
      exact hΨe ⟨hy, hy'⟩
    refine ⟨hRI w hwR, hwb, hw1, hw2, hpsit, fun haW haV => ?_⟩
    have hFab : F K a' ≠ b := by
      rw [hw2]
      intro hc'
      have h3 : arc (P.φ (θS + w)) = arc 0 := sub_left_inj.1 hc'
      rw [h3] at hwb
      exact h0 (ball_subset_closedBall hwb)
    obtain ⟨-, hNt, -⟩ := exists_boundary_N hK hNc hNe ha1 hFab
    have hFa : F K a' + q = arc (P.φ (θS + w)) := by rw [hw2, sub_add_cancel]
    have hFct : Tendsto (fun y => F K y + q) (𝓝[(puncDisc : Set ℂ)] a') (𝓝 (F K a' + q)) := by
      have h3 : ContinuousWithinAt (F K) (closedBall 0 1 \ {0}) a' := by
        refine hK.F_cont a' ⟨mem_closedBall_zero_iff.2 ha1.le, fun h4 => ?_⟩
        rw [mem_singleton_iff.1 h4, norm_zero] at ha1
        exact zero_ne_one ha1
      refine (h3.mono_left (nhdsWithin_mono _ fun y hy => ?_)).add_const q
      exact ⟨mem_closedBall_zero_iff.2 (mem_punc.1 hy).1.le, (mem_punc.1 hy).2⟩
    have hθt : Tendsto (fun y => θ (F K y + q)) (𝓝[(puncDisc : Set ℂ)] a')
        (𝓝 (θ (F K a' + q))) :=
      (hθ.continuousAt (isOpen_ball.mem_nhds (by rw [hFa]; exact hwb))).tendsto.comp hFct
    -- the logarithm of `psi` has a real boundary value
    have hΛt : Tendsto (fun y => (Λ y).im) (𝓝[(puncDisc : Set ℂ)] a') (𝓝 0) := by
      have hΨ0 : Ψ a' ≠ 0 := by
        rw [hΨa]
        exact Complex.exp_ne_zero _
      obtain ⟨ε1, hε1, hε1b⟩ := Metric.eventually_nhds_iff_ball.1 (hΨc.eventually_ne hΨ0)
      set ε' := min ε1 ε with hε'
      have hε'0 : 0 < ε' := lt_min hε1 hε
      have hε'ε : ε' ≤ ε := min_le_right _ _
      have hε'2 : ε' ≤ 1 / 2 := hε'ε.trans hε2
      have hne' : ∀ y ∈ ball a' ε', Ψ y ≠ 0 := fun y hy =>
        hε1b y (ball_subset_ball (min_le_left _ _) hy)
      set Pf : ℂ → ℂ := fun y => y * deriv Ψ y / Ψ y with hPf
      have hPc : ContinuousOn Pf (closedBall 0 1 ∩ ball a' ε') := by
        have h3 : ContinuousOn Pf (ball a' ε') :=
          (continuousOn_id.mul ((hΨd.deriv isOpen_ball).continuousOn.mono
            (ball_subset_ball hε'ε))).div (hΨd.continuousOn.mono (ball_subset_ball hε'ε)) hne'
        exact h3.mono inter_subset_right
      have hPa : Pf a' = 1 / (d : ℂ) := by
        show a' * deriv Ψ a' / Ψ a' = 1 / (d : ℂ)
        rw [hΨ', div_right_comm, div_self hΨ0]
      have hPa0 : Pf a' ≠ 0 := by
        rw [hPa]
        exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.2 hd.ne')
      have hPΛ : ∀ y ∈ (puncDisc : Set ℂ) ∩ ball a' ε', Complex.exp (Λ y) = Pf y := by
        intro y hy
        have hyε : y ∈ ball a' ε := ball_subset_ball hε'ε hy.2
        have h3 : psih arc K q =ᶠ[𝓝 y] Ψ := by
          filter_upwards [(puncDisc.isOpen.inter isOpen_ball).mem_nhds
            (show y ∈ (puncDisc : Set ℂ) ∩ ball a' ε from ⟨hy.1, hyε⟩)] with z hz
          rw [psih_of_ne hz.1]
          exact (hΨe hz).symm
        rw [hΛe y hy.1, h3.deriv_eq, h3.eq_of_nhds]
      obtain ⟨c0, hc0, δ1, hδ1, hδ1ε, -, hΛeq⟩ :=
        exists_boundary_log ha1 hε'0 hPc hPa0 hΛc hPΛ
      have hΛT : Tendsto Λ (𝓝[(puncDisc : Set ℂ)] a') (𝓝 c0) :=
        tendsto_boundary_log ha1 hδ1 hδ1ε hPc hPa0 hΛeq
      -- the radial limit
      set g : ℂ → ℂ := fun y => if ‖y‖ < 1 then psih arc K q y else Ψ y with hgdef
      have hg1 : EqOn g (psih arc K q) (ball 0 1) := fun y hy => ite_eq_left (mem_ball_zero_iff.1 hy)
      have hg2 : EqOn g Ψ (ball a' ε') := by
        intro y hy
        by_cases hy1 : y ∈ ball (0 : ℂ) 1
        · have hy0 : y ≠ 0 := fun h3 => by
            have := mem_ball.1 hy
            rw [h3, dist_zero_left, ha1] at this
            linarith
          have hyp : y ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨mem_ball_zero_iff.1 hy1, hy0⟩
          rw [hg1 hy1, psih_of_ne hyp]
          exact (hΨe ⟨hyp, ball_subset_ball hε'ε hy⟩).symm
        · exact ite_eq_right (mt mem_ball_zero_iff.2 hy1)
      have hga : g a' = Ψ a' := hg2 (mem_ball_self hε'0)
      have hdg1 : ∀ y ∈ ball (0 : ℂ) 1, deriv g y = deriv (psih arc K q) y := fun y hy =>
        (hg1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)).deriv_eq
      have hdg2 : deriv g a' = deriv Ψ a' :=
        (hg2.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε'0))).deriv_eq
      have hrn : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ) * a'‖ = r := fun r hr => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, ha1, mul_one]
      have hrb : ∀ r : ℝ, 0 ≤ r → r < 1 → (r : ℂ) * a' ∈ ball (0 : ℂ) 1 := fun r hr hr1 =>
        mem_ball_zero_iff.2 (by rw [hrn r hr]; exact hr1)
      have hlt : ∀ r ∈ Ico (0 : ℝ) 1, ‖g ((r : ℂ) * a')‖ < 1 := fun r hr => by
        rw [hg1 (hrb r hr.1 hr.2)]
        exact mem_ball_zero_iff.1 (psih_maps h hK hq (hrb r hr.1 hr.2))
      have hg1n : ‖g a'‖ = 1 := by rw [hga, hΨa, norm_cis']
      have hgd : DifferentiableOn ℂ g (ball 0 1 ∪ ball a' ε') := by
        intro y hy
        refine DifferentiableAt.differentiableWithinAt ?_
        rcases hy with hy | hy
        · exact ((psih_diff h hK hq).differentiableAt
            (isOpen_ball.mem_nhds hy)).congr_of_eventuallyEq
            (hg1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy))
        · exact (hΨd.differentiableAt (isOpen_ball.mem_nhds
            (ball_subset_ball hε'ε hy))).congr_of_eventuallyEq
            (hg2.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy))
      have hseg : ∀ r ∈ Icc (0 : ℝ) 1, (r : ℂ) * a' ∈ ball (0 : ℂ) 1 ∪ ball a' ε' := by
        intro r hr
        rcases lt_or_eq_of_le hr.2 with h3 | h3
        · exact Or.inl (hrb r hr.1 h3)
        · refine Or.inr ?_
          rw [h3, Complex.ofReal_one, one_mul]
          exact mem_ball_self hε'0
      have hgi : InjOn (fun r : ℝ => g ((r : ℂ) * a')) (Icc 0 1) := by
        intro r1 hr1 r2 hr2 h12
        simp only at h12
        have h3 : ∀ r ∈ Icc (0 : ℝ) 1, r = 1 → ‖g ((r : ℂ) * a')‖ = 1 := fun r _ h => by
          rw [h, Complex.ofReal_one, one_mul, hg1n]
        rcases lt_or_eq_of_le hr1.2 with h4 | h4 <;> rcases lt_or_eq_of_le hr2.2 with h5 | h5
        · rw [hg1 (hrb r1 hr1.1 h4), hg1 (hrb r2 hr2.1 h5)] at h12
          have h6 := psih_inj h hK hq (hrb r1 hr1.1 h4) (hrb r2 hr2.1 h5) h12
          have h7 := congrArg norm h6
          rwa [hrn r1 hr1.1, hrn r2 hr2.1] at h7
        · have h6 := hlt r1 ⟨hr1.1, h4⟩
          rw [h12, h3 r2 hr2 h5] at h6
          exact absurd h6 (lt_irrefl _)
        · have h6 := hlt r2 ⟨hr2.1, h5⟩
          rw [← h12, h3 r1 hr1 h4] at h6
          exact absurd h6 (lt_irrefl _)
        · rw [h4, h5]
      have hgd' : ∀ r ∈ Icc (0 : ℝ) 1, deriv g ((r : ℂ) * a') ≠ 0 := by
        intro r hr
        rcases lt_or_eq_of_le hr.2 with h3 | h3
        · rw [hdg1 _ (hrb r hr.1 h3)]
          exact psih_deriv_ne h hK hq (hrb r hr.1 h3)
        · rw [h3, Complex.ofReal_one, one_mul, hdg2]
          intro h4
          rw [h4, mul_zero] at hΨ'
          exact (div_ne_zero hΨ0 (Complex.ofReal_ne_zero.2 hd.ne')) hΨ'.symm
      have hpos : a' * deriv g a' = ((d⁻¹ : ℝ) : ℂ) * g a' := by
        rw [hdg2, hga, hΨ', Complex.ofReal_inv, div_eq_inv_mul]
      have ha0 : a' ≠ 0 := norm_pos_iff.1 (by rw [ha1]; exact one_pos)
      have hrp : ∀ r ∈ Ioo (0 : ℝ) 1, (r : ℂ) * a' ∈ (puncDisc : Set ℂ) := fun r hr =>
        mem_punc.2 ⟨mem_ball_zero_iff.1 (hrb r hr.1.le hr.2),
          mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') ha0⟩
      have hmulc : Continuous fun r : ℝ => (r : ℂ) * a' :=
        Complex.continuous_ofReal.mul continuous_const
      obtain ⟨m0, hm0, hm0t⟩ := secant_lemma (g := g) (Λ := Λ) (a := a')
        (N := ball 0 1 ∪ ball a' ε') (isOpen_ball.union isOpen_ball) hgd hseg
        (by rw [hg1 (mem_ball_self one_pos)]; exact ite_eq_left rfl) hlt hg1n hgi hgd' ha0
        (inv_pos.2 hd) hpos
        (hΛc.comp hmulc.continuousOn fun r hr => hrp r hr)
        (by
          have h3 : Tendsto (fun r : ℝ => (r : ℂ) * a') (𝓝[>] 0) (𝓝 0) := by
            have h4 := hmulc.tendsto 0
            rw [Complex.ofReal_zero, zero_mul] at h4
            exact h4.mono_left nhdsWithin_le_nhds
          have h5 := (hΛd.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).tendsto
          rw [hΛ0] at h5
          exact h5.comp h3)
        (fun r hr => by
          have h3 := hrb r hr.1.le hr.2
          rw [hΛe _ (hrp r hr), hdg1 _ h3, hg1 h3])
      have h7 : Tendsto (fun r : ℝ => (r : ℂ) * a') (𝓝[<] 1) (𝓝[(puncDisc : Set ℂ)] a') := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h4 := hmulc.tendsto 1
          rw [Complex.ofReal_one, one_mul] at h4
          exact h4.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
          exact hrp r hr
      have h8 : m0 = c0 := tendsto_nhds_unique hm0t (hΛT.comp h7)
      have h9 := (Complex.continuous_im.tendsto c0).comp hΛT
      rwa [← h8, hm0] at h9
    -- all together
    have hharm : Tendsto (fun y => (CircleWord.reciprocal W V (2 - k)).harmonic k C y)
        (𝓝[(puncDisc : Set ℂ)] a')
        (𝓝 ((CircleWord.reciprocal W V (2 - k)).harmonic k C a')) := by
      have harg : ∀ x : ℝ, a' ≠ cis x →
          ContinuousAt (fun y : ℂ => (1 - y * cis (-x)).arg) a' := by
        intro x hx
        have h3 : 1 - a' * cis (-x) ∈ slitPlane := by
          refine one_sub_mem_slit (by rw [norm_mul, ha1, norm_cis', mul_one]) fun h4 => hx ?_
          have h5 : cis (-x) * cis x = 1 := by
            rw [mul_comm, cis_mul_cis_neg, sub_self]
            simp [cis]
          calc a' = a' * (cis (-x) * cis x) := by rw [h5, mul_one]
            _ = cis x := by rw [← mul_assoc, h4, one_mul]
        have h6 : ContinuousAt (fun y : ℂ => 1 - y * cis (-x)) a' := by fun_prop
        exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg h3) h6
      have h3 : ContinuousAt (fun y => (CircleWord.reciprocal W V (2 - k)).harmonic k C y) a' := by
        simp only [harmonic_word]
        exact (continuousAt_const.sub (continuousAt_const.mul (harg W haW))).sub
          (continuousAt_const.mul (harg V haV))
      exact h3.tendsto.mono_left nhdsWithin_le_nhds
    have hsum := (hharm.sub_const (π * chi k)).add
      (((((Complex.continuous_im.tendsto _).comp hNt).add hΛt).sub hθt).const_mul (chi k))
    have hval : (CircleWord.reciprocal W V (2 - k)).harmonic k C a' - π * chi k +
        chi k * ((cN N a').im + 0 - θ (F K a' + q)) = Vt (θT w) := by
      rw [add_zero]
    rw [hval] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hform y hy).symm
  -- the two sides
  have hLi : InjOn P.φ (Icc P.θ₀ P.θ₁) := P.mono.injOn
  have hRi : InjOn P.φ (Icc P.θ₁ (P.θ₀ + 2 * π)) := P.anti.injOn
  obtain ⟨rL, θTL, r0L, hrL, hrL0, hcL, hmL, hL⟩ := hside P.θL _ _ P.L hLi P.φL
  obtain ⟨rR, θTR, r0R, hrR, hrR0, hcR, hmR, hR⟩ := hside P.θR _ _ P.R hRi P.φR
  have h0L : (0 : ℝ) ∈ Ioo (-rL) rL := ⟨neg_lt_zero.2 hrL, hrL⟩
  have h0R : (0 : ℝ) ∈ Ioo (-rR) rR := ⟨neg_lt_zero.2 hrR, hrR⟩
  set αL := θTL 0 with hαL
  set m' : ℤ := -⌊(θTR 0 - αL) / (2 * π)⌋ with hm'
  set αR := θTR 0 + m' * (2 * π) with hαR
  have hcisR : cis αR = cis (θTR 0) := cis_add_int _ _
  have hαRl : αL ≤ αR := by
    have h3 : (⌊(θTR 0 - αL) / (2 * π)⌋ : ℝ) ≤ (θTR 0 - αL) / (2 * π) := Int.floor_le _
    rw [le_div_iff₀ h2π] at h3
    rw [hαR, hm']
    push_cast
    linarith
  have hαRu : αR < αL + 2 * π := by
    have h3 : (θTR 0 - αL) / (2 * π) < ⌊(θTR 0 - αL) / (2 * π)⌋ + 1 := Int.lt_floor_add_one _
    rw [div_lt_iff₀ h2π] at h3
    rw [hαR, hm']
    push_cast
    linarith
  have haL : F K (cis αL) = x' := by
    rw [(hL 0 h0L).2.2.2.1, add_zero, P.φL]
  have haR : F K (cis αR) = x' := by
    rw [hcisR, (hR 0 h0R).2.2.2.1, add_zero, P.φR]
  have hane : cis αL ≠ cis αR := by
    intro hc'
    have h3 := (hL 0 h0L).2.2.2.2.1
    have h4 := (hR 0 h0R).2.2.2.2.1
    rw [add_zero, ← hαL] at h3
    rw [add_zero, ← hcisR, ← hc'] at h4
    have := neBot_punc (norm_cis' αL)
    have h5 := tendsto_nhds_unique h3 h4
    have h6 := cis_inj_near (x := P.θL) (y := P.θR) (by
      rw [abs_lt]
      exact ⟨by linarith [P.L.1, P.R.2], by linarith [P.L.2, P.R.1, Real.pi_pos]⟩) h5
    linarith [P.L.2, P.R.1]
  have hαlt : αL < αR := lt_of_le_of_ne hαRl fun h => hane (by rw [h])
  set Pp := insert 0 (e.η '' Iio s) with hPp
  set Fu := e.η '' Ioc s T with hFu
  have hx'P : x' ∉ Pp := hS.past_not_mem
  have hx'F : x' ∉ Fu := hS.future_not_mem
  have hsplit : K = Pp ∪ {x'} ∪ Fu := hS.split
  have hKx : K \ {x'} = Pp ∪ Fu := by
    rw [hsplit]
    ext z
    constructor
    · rintro ⟨(h3 | h3) | h3, h4⟩
      · exact Or.inl h3
      · exact absurd h3 h4
      · exact Or.inr h3
    · rintro (h3 | h3)
      · exact ⟨Or.inl (Or.inl h3), fun h4 => hx'P (by rwa [← mem_singleton_iff.1 h4])⟩
      · exact ⟨Or.inr h3, fun h4 => hx'F (by rwa [← mem_singleton_iff.1 h4])⟩
  have hPF : Disjoint Pp Fu := by
    rw [disjoint_left]
    intro z hzP hzF
    have h3 : IsPreconnected (K \ {x'}) := by
      rw [hKx]
      exact IsPreconnected.union z hzP hzF hS.past_conn hS.future_conn
    exact hane (circle_fibre_one hK h3 (norm_cis' _) (norm_cis' _) haL haR)
  -- the arc before and after the point
  have hsu : s ∈ Icc u t := by
    have h3 : arc τ₀ ∈ (fun s => e.η s + q) '' Icc u t := by
      rw [himg]
      exact mem_image_of_mem _ ⟨hτ.1.le, hτ.2.le⟩
    obtain ⟨σ, hσ, hσe⟩ := h3
    have hσx : e.η σ = x' := by
      rw [hx', ← hσe]
      ring
    rcases lt_trichotomy σ s with h4 | h4 | h4
    · exact absurd (show x' ∈ Pp from mem_insert_of_mem _ ⟨σ, h4, hσx⟩) hx'P
    · rwa [h4] at hσ
    · exact absurd (show x' ∈ Fu from ⟨σ, ⟨h4, hσ.2.trans htT⟩, hσx⟩) hx'F
  have harcK : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ τ₀ → arc τ - q ∈ K \ {x'} := by
    intro τ hτ' hne
    refine ⟨hq _ (mem_image_of_mem _ hτ'), fun h3 => hne ?_⟩
    exact h.inj hτ' ⟨hτ.1.le, hτ.2.le⟩ (sub_left_inj.1 (mem_singleton_iff.1 h3))
  have hqc : ContinuousOn (fun τ => arc τ - q) (Icc 0 1) := h.cont.sub continuousOn_const
  have hend : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ τ₀ → ∀ σ, e.η σ + q = arc τ → σ ≠ s := by
    intro τ hτ' hne σ hσ h3
    rw [h3, hS.eta] at hσ
    exact hne (h.inj hτ' ⟨hτ.1.le, hτ.2.le⟩ (by rw [← hσ]; ring))
  have harcF : ∀ τ ∈ Ioc τ₀ 1, arc τ - q ∈ Fu := by
    have h3 : (fun τ => arc τ - q) '' Ioc τ₀ 1 ⊆ Pp ∨ (fun τ => arc τ - q) '' Ioc τ₀ 1 ⊆ Fu := by
      have h4 : Ioc τ₀ 1 ⊆ Icc (0 : ℝ) 1 := fun τ h => ⟨hτ.1.le.trans h.1.le, h.2⟩
      refine subset_or_of_split (x := x') (isPreconnected_Ioc.image _ (hqc.mono h4)) ?_
        hS.past_closure hS.future_closure ?_ hPF
      · rintro _ ⟨τ, h5, rfl⟩
        rw [← hKx]
        exact harcK τ (h4 h5) h5.1.ne'
      · rintro ⟨τ, h5, h6⟩
        exact (harcK τ (h4 h5) h5.1.ne').2 h6
    have h5 : arc 1 - q ∈ Fu := by
      have h6 : t ≠ s := hend 1 ⟨zero_le_one, le_rfl⟩ hτ.2.ne' t ht1
      exact ⟨t, ⟨lt_of_le_of_ne hsu.2 h6.symm, htT⟩, by rw [← ht1]; ring⟩
    rcases h3 with h3 | h3
    · exact absurd h5 (disjoint_left.1 hPF (h3 (mem_image_of_mem _ ⟨hτ.2, le_rfl⟩)))
    · exact fun τ h => h3 (mem_image_of_mem _ h)
  have harcP : ∀ τ ∈ Ico 0 τ₀, arc τ - q ∈ Pp := by
    have h3 : (fun τ => arc τ - q) '' Ico 0 τ₀ ⊆ Pp ∨ (fun τ => arc τ - q) '' Ico 0 τ₀ ⊆ Fu := by
      have h4 : Ico 0 τ₀ ⊆ Icc (0 : ℝ) 1 := fun τ h => ⟨h.1, h.2.le.trans hτ.2.le⟩
      refine subset_or_of_split (x := x') (isPreconnected_Ico.image _ (hqc.mono h4)) ?_
        hS.past_closure hS.future_closure ?_ hPF
      · rintro _ ⟨τ, h5, rfl⟩
        rw [← hKx]
        exact harcK τ (h4 h5) h5.2.ne
      · rintro ⟨τ, h5, h6⟩
        exact (harcK τ (h4 h5) h5.2.ne).2 h6
    have h5 : arc 0 - q ∈ Pp := by
      have h6 : u ≠ s := hend 0 ⟨le_rfl, zero_le_one⟩ hτ.1.ne u hu0
      refine mem_insert_of_mem _ ⟨u, lt_of_le_of_ne hsu.1 h6, ?_⟩
      rw [← hu0]
      ring
    rcases h3 with h3 | h3
    · exact fun τ h => h3 (mem_image_of_mem _ h)
    · exact absurd (h3 (mem_image_of_mem _ ⟨le_rfl, hτ.1⟩)) (disjoint_left.1 hPF h5)
  -- the two arcs of the circle
  have hcisF : Continuous fun t => F K (cis t) := by
    refine hK.F_cont.comp_continuous continuous_cis' fun t => ⟨?_, fun h3 => ?_⟩
    · exact mem_closedBall_zero_iff.2 (norm_cis' t).le
    · have h4 := norm_cis' t
      rw [mem_singleton_iff.1 h3, norm_zero] at h4
      exact zero_ne_one h4
  have harc2 : ∀ x y : ℝ, αL ≤ x → y ≤ αL + 2 * π → (∀ t ∈ Ioo x y, cis t ≠ cis αL) →
      (∀ t ∈ Ioo x y, cis t ≠ cis αR) →
      (fun t => F K (cis t)) '' Ioo x y ⊆ Pp ∨ (fun t => F K (cis t)) '' Ioo x y ⊆ Fu := by
    intro x y hx hy hnL hnR
    have hmem : ∀ t ∈ Ioo x y, F K (cis t) ∈ K \ {x'} := by
      intro t ht
      refine ⟨hK.F_circle (norm_cis' t), fun h3 => ?_⟩
      exact circle_fibre_two hK hS.past_conn hS.future_conn hKx (norm_cis' αL) (norm_cis' αR)
        (norm_cis' t) haL haR (mem_singleton_iff.1 h3) hane (hnL t ht).symm (hnR t ht).symm
    refine subset_or_of_split (x := x') (isPreconnected_Ioo.image _ hcisF.continuousOn) ?_
      hS.past_closure hS.future_closure ?_ hPF
    · rintro _ ⟨t, ht, rfl⟩
      rw [← hKx]
      exact hmem t ht
    · rintro ⟨t, ht, h3⟩
      exact (hmem t ht).2 h3
  have hne1 : ∀ t α : ℝ, t ≠ α → |t - α| < 2 * π → cis t ≠ cis α := fun t α h1 h2 h3 =>
    h1 (cis_inj_near h2 h3)
  have h1F : (fun t => F K (cis t)) '' Ioo αL αR ⊆ Fu := by
    have h3 := harc2 αL αR le_rfl hαRu.le
      (fun t ht => hne1 t αL ht.1.ne' (by
        rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (fun t ht => hne1 t αR ht.2.ne (by
        rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    -- a point of the left side just after `αL`
    obtain ⟨y, hy1, hy2, hy3⟩ : ∃ y : ℝ, 0 < y ∧ y ∈ Ioo (-rL) rL ∧ θTL y < αR := by
      have h4 : ContinuousAt θTL 0 := hcL.continuousAt (Ioo_mem_nhds h0L.1 h0L.2)
      have h5 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y ∧ y ∈ Ioo (-rL) rL ∧ θTL y < αR := by
        refine (eventually_mem_nhdsWithin.mono fun _ h => h).and (Eventually.and ?_ ?_)
        · exact mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h0L.1 h0L.2)
        · exact nhdsWithin_le_nhds (h4.eventually_lt_const hαlt)
      exact h5.exists
    have h6 : F K (cis (θTL y)) ∈ Fu := by
      rw [(hL y hy2).2.2.2.1]
      refine harcF _ ⟨?_, (P.mem _).2⟩
      exact P.φL.symm.trans_lt (P.mono ⟨P.L.1.le, P.L.2.le⟩
        ⟨(hL y hy2).1.1.le, (hL y hy2).1.2.le⟩ (lt_add_of_pos_right _ hy1))
    rcases h3 with h3 | h3
    · exact absurd h6 (disjoint_left.1 hPF (h3 ⟨θTL y, ⟨hmL h0L hy2 hy1, hy3⟩, rfl⟩))
    · exact h3
  have h2P : (fun t => F K (cis t)) '' Ioo αR (αL + 2 * π) ⊆ Pp := by
    have hcisL : cis (αL + 2 * π) = cis αL := by
      have := cis_add_int αL 1
      rwa [Int.cast_one, one_mul] at this
    have h3 := harc2 αR (αL + 2 * π) hαRl le_rfl
      (fun t ht => by
        rw [← hcisL]
        exact hne1 t _ ht.2.ne (by
          rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (fun t ht => hne1 t αR ht.1.ne' (by
        rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    obtain ⟨y, hy1, hy2, hy3⟩ : ∃ y : ℝ, y < 0 ∧ y ∈ Ioo (-rL) rL ∧ αR < θTL y + 2 * π := by
      have h4 : ContinuousAt θTL 0 := hcL.continuousAt (Ioo_mem_nhds h0L.1 h0L.2)
      have h5 : ∀ᶠ y in 𝓝[<] (0 : ℝ), y < 0 ∧ y ∈ Ioo (-rL) rL ∧ αR < θTL y + 2 * π := by
        refine (eventually_mem_nhdsWithin.mono fun _ h => h).and (Eventually.and ?_ ?_)
        · exact mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h0L.1 h0L.2)
        · exact nhdsWithin_le_nhds ((h4.add_const (2 * π)).eventually_const_lt hαRu)
      exact h5.exists
    have h6 : F K (cis (θTL y + 2 * π)) ∈ Pp := by
      have h7 : cis (θTL y + 2 * π) = cis (θTL y) := by
        have := cis_add_int (θTL y) 1
        rwa [Int.cast_one, one_mul] at this
      rw [h7, (hL y hy2).2.2.2.1]
      refine harcP _ ⟨(P.mem _).1, ?_⟩
      exact (P.mono ⟨(hL y hy2).1.1.le, (hL y hy2).1.2.le⟩ ⟨P.L.1.le, P.L.2.le⟩
        (add_lt_of_neg_right _ hy1)).trans_eq P.φL
    rcases h3 with h3 | h3
    · exact h3
    · exact absurd h6 (disjoint_right.1 hPF (h3 ⟨_, ⟨hy3, by
        have h8 : θTL y < αL := hmL hy2 h0L hy1
        linarith⟩, rfl⟩))
  -- the driver and the force point
  have hplace : ∀ z : ℝ, F K (cis z) ≠ x' → ∃ n : ℤ, z + n * (2 * π) ∈ Ioo αL (αL + 2 * π) ∧
      z + n * (2 * π) ≠ αR := by
    intro z hz
    set n : ℤ := -⌊(z - αL) / (2 * π)⌋ with hn
    have h3 : (⌊(z - αL) / (2 * π)⌋ : ℝ) ≤ (z - αL) / (2 * π) := Int.floor_le _
    have h4 : (z - αL) / (2 * π) < ⌊(z - αL) / (2 * π)⌋ + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ h2π] at h3
    rw [div_lt_iff₀ h2π] at h4
    have h5 : αL ≤ z + n * (2 * π) := by rw [hn]; push_cast; linarith
    have h6 : z + n * (2 * π) < αL + 2 * π := by rw [hn]; push_cast; linarith
    have h7 : cis (z + n * (2 * π)) = cis z := cis_add_int z n
    refine ⟨n, ⟨lt_of_le_of_ne h5 fun h => hz ?_, h6⟩, fun h => hz ?_⟩
    · rw [← h7, ← h, haL]
    · rw [← h7, h, haR]
  have htip : F K (cis W) ∈ Fu := hS.tip
  have hforce : F K (cis V) ∈ Pp := hS.force
  obtain ⟨kW, hW1, hW2⟩ := hplace W fun h => hx'F (h ▸ htip)
  obtain ⟨kV, hV1, hV2⟩ := hplace V fun h => hx'P (h ▸ hforce)
  have hWa : W + kW * (2 * π) ∈ Ioo αL αR := by
    refine ⟨hW1.1, lt_of_not_ge fun h3 => ?_⟩
    have h4 := h2P ⟨_, ⟨lt_of_le_of_ne h3 hW2.symm, hW1.2⟩, rfl⟩
    simp only [cis_add_int] at h4
    exact disjoint_left.1 hPF h4 htip
  have hVa : V + kV * (2 * π) ∈ Ioo αR (αL + 2 * π) := by
    refine ⟨lt_of_not_ge fun h3 => ?_, hV1.2⟩
    have h4 := h1F ⟨_, ⟨hV1.1, lt_of_le_of_ne h3 hV2⟩, rfl⟩
    simp only [cis_add_int] at h4
    exact disjoint_left.1 hPF hforce h4
  have hkk : kV = kW + 1 := by
    have hX : e.X T ∈ Icc 0 (2 * π) := (hg.2.2.2 T le_rfl).1
    have hVW : V = W - e.X T := by rw [hV, hW]; ring
    have h3 : 0 < ((kV - kW : ℤ) : ℝ) * (2 * π) - e.X T := by
      push_cast
      linarith [hWa.2, hVa.1]
    have h4 : ((kV - kW : ℤ) : ℝ) * (2 * π) - e.X T < 2 * π := by
      push_cast
      linarith [hWa.1, hVa.2]
    have h5 : (0 : ℝ) < ((kV - kW : ℤ) : ℝ) :=
      pos_of_mul_pos_left (lt_of_le_of_lt hX.1 (sub_pos.1 h3)) h2π.le
    have h6 : ((kV - kW : ℤ) : ℝ) < 2 := by
      refine lt_of_mul_lt_mul_right ?_ h2π.le
      linarith [hX.2]
    have h7 : (0 : ℤ) < kV - kW := by exact_mod_cast h5
    have h8 : kV - kW < 2 := by exact_mod_cast h6
    omega
  have hfl : ∀ (α z : ℝ) (n m : ℤ), α - (z + n * (2 * π)) ∈ Ico (((m - n : ℤ) : ℝ) * (2 * π))
      (((m - n : ℤ) : ℝ) * (2 * π) + 2 * π) → ⌊(α - z) / (2 * π)⌋ = m := by
    intro α z n m h
    rw [Int.floor_eq_iff, le_div_iff₀ h2π, div_lt_iff₀ h2π]
    obtain ⟨h1, h2⟩ := h
    push_cast at h1 h2
    constructor <;> linarith
  have hfWL : ⌊(αL - W) / (2 * π)⌋ = kW - 1 := by
    refine hfl αL W kW (kW - 1) ?_
    rw [show kW - 1 - kW = -1 by ring]
    push_cast
    exact ⟨by linarith [hWa.2], by linarith [hWa.1]⟩
  have hfWR : ⌊(αR - W) / (2 * π)⌋ = kW := by
    refine hfl αR W kW kW ?_
    rw [sub_self]
    push_cast
    exact ⟨by linarith [hWa.2], by linarith [hWa.1]⟩
  have hfVL : ⌊(αL - V) / (2 * π)⌋ = kW := by
    refine hfl αL V kV kW ?_
    rw [show kW - kV = -1 by omega]
    push_cast
    exact ⟨by linarith [hVa.2], by linarith [hVa.1]⟩
  have hfVR : ⌊(αR - V) / (2 * π)⌋ = kW := by
    refine hfl αR V kV kW ?_
    rw [show kW - kV = -1 by omega]
    push_cast
    exact ⟨by linarith [hVa.2], by linarith [hVa.1]⟩
  -- the integer of the logarithm
  have hFαb : ∀ α : ℝ, F K (cis α) = x' → F K (cis α) ≠ b := by
    intro α hα h3
    rw [hα] at h3
    have h4 : arc τ₀ = arc 0 := sub_left_inj.1 h3
    rw [← h4] at h0
    exact h0 (mem_closedBall_self hρ.le)
  have hbP : b ∈ Pp := by
    have := harcP 0 ⟨le_rfl, hτ.1⟩
    exact this
  have hj : ∀ t : ℝ, F K (cis t) ≠ b → F K (cis t) + q ∈ ball (arc τ₀) ρ →
      ∃ j : ℤ, (cN N (cis t)).im - θ (F K (cis t) + q) - t = 2 * π * j := by
    intro t htb htm
    obtain ⟨h3, -, -⟩ := exists_boundary_N hK hNc hNe (norm_cis' t) htb
    set z := F K (cis t) with hz
    set y := θ (z + q) with hy
    have h4 := (hθa _ htm).2
    have h5 : z + q - arc 0 = z - b := by rw [hb]; ring
    rw [h5] at h4
    have hzb : z - b ≠ 0 := sub_ne_zero.2 htb
    have h6 : Complex.exp (cN N (cis t) - (y : ℂ) * I - (t : ℂ) * I) =
        ((‖z - b‖ / Real.exp T : ℝ) : ℂ) := by
      have h7 : (z - b) / cis y = (‖z - b‖ : ℂ) := by
        rw [div_eq_iff (show cis y ≠ 0 from Complex.exp_ne_zero _)]
        exact h4
      rw [Complex.exp_sub, Complex.exp_sub, h3, hcap,
        show Complex.exp ((y : ℂ) * I) = cis y from rfl,
        show Complex.exp ((t : ℂ) * I) = cis t from rfl, Complex.ofReal_div, ← h7]
      field_simp [show cis t ≠ 0 from Complex.exp_ne_zero _]
    have h8 : 0 < ‖z - b‖ / Real.exp T := div_pos (norm_pos_iff.2 hzb) (Real.exp_pos _)
    have h9 : Complex.exp (cN N (cis t) - (y : ℂ) * I - (t : ℂ) * I -
        (Real.log (‖z - b‖ / Real.exp T) : ℂ)) = 1 := by
      rw [Complex.exp_sub, h6, ← Complex.ofReal_exp, Real.exp_log h8,
        div_self (Complex.ofReal_ne_zero.2 h8.ne')]
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h9
    refine ⟨j, ?_⟩
    have := congrArg Complex.im hj
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, zero_mul, Complex.re_ofNat, Complex.im_ofNat] at this
    linarith
  have hαm : ∀ α : ℝ, F K (cis α) = x' → F K (cis α) + q ∈ ball (arc τ₀) ρ := by
    intro α hα
    rw [hα, hx', sub_add_cancel]
    exact mem_ball_self hρ
  obtain ⟨jL, hjL⟩ := hj αL (hFαb _ haL) (hαm _ haL)
  obtain ⟨jR, hjR⟩ := hj αR (hFαb _ haR) (hαm _ haR)
  have hjj : jR = jL := by
    set Γ : ℝ → ℂ := fun t => F K (cis t) with hΓ
    have hΓc : ContinuousOn Γ (Icc αL αR) := hcisF.continuousOn
    have hΓe : Γ αL = Γ αR := by simp only [hΓ, haL, haR]
    have hΓmem : ∀ t ∈ Icc αL αR, Γ t = x' ∨ Γ t ∈ Fu := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h3 | h3
      · exact Or.inl (by simp only [hΓ, ← h3, haL])
      rcases eq_or_lt_of_le ht.2 with h4 | h4
      · exact Or.inl (by simp only [hΓ, h4, haR])
      exact Or.inr (h1F ⟨t, ⟨h3, h4⟩, rfl⟩)
    have hdisP : ∀ z ∈ Pp, z ∉ Γ '' Icc αL αR := by
      rintro z hz ⟨t, ht, rfl⟩
      rcases hΓmem t ht with h3 | h3
      · exact hx'P (h3 ▸ hz)
      · exact disjoint_left.1 hPF hz h3
    have hdisE : ∀ z ∈ ext K, z ∉ Γ '' Icc αL αR := by
      rintro z hz ⟨t, -, rfl⟩
      exact Hull.ext_disjoint hz (hK.F_circle (norm_cis' t))
    have hext : ∀ z ∈ ext K, Unwound Γ αL αR z := by
      have h3 : IsPreconnected (ext K) := by
        rw [← hK.F_image]
        exact isPreconnected_punc.image _ hK.F_diff.continuousOn
      obtain ⟨M, hM⟩ := unwound_far hαlt.le hΓc hΓe
      have h4 : (𝓝[(puncDisc : Set ℂ)] (0 : ℂ)).NeBot := by
        rw [nhds_punc]; infer_instance
      have h5 := tendsto_norm_cocompact_atTop.comp (tendsto_F_zero hK)
      obtain ⟨y, hy1, hy2⟩ := ((h5.eventually_gt_atTop M).and self_mem_nhdsWithin).exists
      exact unwound_preconnected hαlt.le hΓc hΓe h3 hdisE (hK.F_mem hy2) (hM _ hy1)
    have hPu : ∀ z ∈ Pp, Unwound Γ αL αR z := by
      set β := (αR + αL + 2 * π) / 2 with hβ
      set p := F K (cis β) with hp
      have hpP : p ∈ Pp := h2P ⟨β, ⟨by rw [hβ]; linarith, by rw [hβ]; linarith⟩, rfl⟩
      have hCc : IsClosed (Γ '' Icc αL αR) := (isCompact_Icc.image_of_continuousOn hΓc).isClosed
      have hCne : (Γ '' Icc αL αR).Nonempty := ⟨Γ αL, mem_image_of_mem _ ⟨le_rfl, hαlt.le⟩⟩
      have hd : 0 < infDist p (Γ '' Icc αL αR) :=
        (hCc.notMem_iff_infDist_pos hCne).1 (hdisP p hpP)
      obtain ⟨z, hz, hzp⟩ : ∃ z ∈ ext K, ‖z - p‖ < infDist p (Γ '' Icc αL αR) := by
        have h3 := neBot_punc (norm_cis' β)
        have h4 : Tendsto (F K) (𝓝[(puncDisc : Set ℂ)] cis β) (𝓝 p) := by
          have h5 : ContinuousWithinAt (F K) (closedBall 0 1 \ {0}) (cis β) := by
            refine hK.F_cont _ ⟨mem_closedBall_zero_iff.2 (norm_cis' β).le, fun h6 => ?_⟩
            have h7 := norm_cis' β
            rw [mem_singleton_iff.1 h6, norm_zero] at h7
            exact zero_ne_one h7
          refine h5.mono_left (nhdsWithin_mono _ fun y hy => ?_)
          exact ⟨mem_closedBall_zero_iff.2 (mem_punc.1 hy).1.le, (mem_punc.1 hy).2⟩
        obtain ⟨y, hy1, hy2⟩ := ((h4.eventually (ball_mem_nhds p hd)).and
          self_mem_nhdsWithin).exists
        exact ⟨F K y, hK.F_mem hy2, by rwa [← dist_eq_norm]⟩
      have hpu : Unwound Γ αL αR p := by
        refine (unwound_near hΓc hΓe (z := p) (z' := z)
          (d := infDist p (Γ '' Icc αL αR)) (fun t ht => ?_) hzp).2 (hext z hz)
        rw [← dist_eq_norm, dist_comm]
        exact infDist_le_dist_of_mem (mem_image_of_mem _ ht)
      exact unwound_preconnected hαlt.le hΓc hΓe hS.past_conn hdisP hpP hpu
    obtain ⟨l, hlc, hle, hlab⟩ := hPu b hbP
    set Lg : ℝ → ℂ := fun t => cN N (cis t) - (t : ℂ) * I with hLg
    have hΓb : ∀ t ∈ Icc αL αR, Γ t ≠ b := by
      intro t ht h3
      exact hdisP b hbP ⟨t, ht, h3⟩
    have hLgc : ContinuousOn Lg (Icc αL αR) := by
      intro t ht
      refine ContinuousWithinAt.sub ?_ (by fun_prop)
      obtain ⟨-, -, h3⟩ := exists_boundary_N hK hNc hNe (norm_cis' t) (hΓb t ht)
      exact h3.comp continuous_cis'.continuousWithinAt fun y _ =>
        mem_sphere_zero_iff_norm.2 (norm_cis' y)
    have h3 : ∀ t ∈ Icc αL αR, Complex.exp (Lg t - l t + (T : ℂ)) = 1 := by
      intro t ht
      obtain ⟨h4, -, -⟩ := exists_boundary_N hK hNc hNe (norm_cis' t) (hΓb t ht)
      have h5 : Γ t - b ≠ 0 := sub_ne_zero.2 (hΓb t ht)
      rw [hLg]
      simp only
      rw [Complex.exp_add, Complex.exp_sub, Complex.exp_sub, h4, hle t ht, hcap,
        show Complex.exp ((t : ℂ) * I) = cis t from rfl, Complex.ofReal_exp]
      simp only [hΓ] at h5 ⊢
      field_simp [show cis t ≠ 0 from Complex.exp_ne_zero _]
    have h6 := const_of_exp_eq_one isPreconnected_Icc ((hLgc.sub hlc).add continuousOn_const) h3
      (left_mem_Icc.2 hαlt.le) (right_mem_Icc.2 hαlt.le)
    have h7 : Lg αL = Lg αR := by
      simp only [Pi.add_apply, Pi.sub_apply] at h6
      rw [hlab] at h6
      linear_combination h6
    have h8 := congrArg Complex.im h7
    simp only [hLg, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at h8
    have h9 : F K (cis αL) + q = F K (cis αR) + q := by rw [haL, haR]
    rw [h9] at hjL
    have h10 : 2 * π * (jR : ℝ) = 2 * π * jL := by linarith
    exact_mod_cast mul_left_cancel₀ h2π.ne' h10
  -- the values
  have haway : ∀ α : ℝ, F K (cis α) = x' → cis α ≠ cis W ∧ cis α ≠ cis V := by
    intro α hα
    constructor
    · intro h3
      rw [h3] at hα
      exact hx'F (hα ▸ htip)
    · intro h3
      rw [h3] at hα
      exact hx'P (hα ▸ hforce)
  have hrel2 : (2 + (2 - k)) * lam k = 2 * π * chi k := by
    rw [← hrel, hlam]
    field_simp
  have hVform : ∀ (α : ℝ) (j : ℤ), F K (cis α) = x' →
      (cN N (cis α)).im - θ (F K (cis α) + q) - α = 2 * π * j →
      Vt α = C + 2 * lam k * ⌊(α - W) / (2 * π)⌋ + (2 - k) * lam k * ⌊(α - V) / (2 * π)⌋ +
        2 * π * chi k * j := by
    intro α j hα hjα
    obtain ⟨h3, h4⟩ := haway α hα
    simp only [hVt]
    rw [harmonic_cis h3 h4, hrel, ← hlam]
    linear_combination (chi k) * hjα
  set m : ℤ := kW + jL with hm
  have hVL : Vt αL = C - 2 * lam k + m * period k := by
    rw [hVform αL jL haL hjL, hfWL, hfVL, hper, hm]
    push_cast
    linear_combination (kW : ℝ) * hrel2
  have hVR : Vt αR = C + m * period k := by
    rw [hVform αR jR haR hjR, hfWR, hfVR, hper, hm, hjj]
    push_cast
    linear_combination (kW : ℝ) * hrel2
  -- the values are constant near the two points
  have hconst : ∀ α : ℝ, F K (cis α) = x' → ∀ᶠ t in 𝓝 α, Vt t = Vt α := by
    intro α hα
    obtain ⟨h3, h4⟩ := haway α hα
    have hFb := hFαb α hα
    have hFm := hαm α hα
    have e1 : ∀ᶠ t in 𝓝 α, F K (cis t) ≠ b := (hcisF.tendsto α).eventually_ne hFb
    have e2 : ∀ᶠ t in 𝓝 α, F K (cis t) + q ∈ ball (arc τ₀) ρ :=
      ((hcisF.add continuous_const).tendsto α) (isOpen_ball.mem_nhds hFm)
    have e3 : ∀ᶠ t in 𝓝 α, cis t ≠ cis W := (continuous_cis'.tendsto α).eventually_ne h3
    have e4 : ∀ᶠ t in 𝓝 α, cis t ≠ cis V := (continuous_cis'.tendsto α).eventually_ne h4
    have hfloor : ∀ z : ℝ, cis α ≠ cis z →
        ∀ᶠ t in 𝓝 α, ⌊(t - z) / (2 * π)⌋ = ⌊(α - z) / (2 * π)⌋ := by
      intro z hz
      set n := ⌊(α - z) / (2 * π)⌋ with hn
      have h5 : (n : ℝ) < (α - z) / (2 * π) := by
        refine lt_of_le_of_ne (Int.floor_le _) fun h6 => hz ?_
        rw [eq_div_iff h2π.ne'] at h6
        have h7 : α = z + n * (2 * π) := by linarith
        rw [h7, cis_add_int]
      have h8 : (α - z) / (2 * π) < n + 1 := Int.lt_floor_add_one _
      have h9 : ContinuousAt (fun t : ℝ => (t - z) / (2 * π)) α := by fun_prop
      filter_upwards [h9.eventually_const_lt h5, h9.eventually_lt_const h8] with t ht1 ht2
      exact Int.floor_eq_iff.2 ⟨ht1.le, ht2⟩
    set gf : ℝ → ℝ := fun t => (cN N (cis t)).im - θ (F K (cis t) + q) - t with hgf
    have hgc : ContinuousAt gf α := by
      obtain ⟨-, -, h5⟩ := exists_boundary_N hK hNc hNe (norm_cis' α) hFb
      have h6 : ContinuousAt (fun t => cN N (cis t)) α := by
        rw [← continuousWithinAt_univ]
        exact h5.comp continuous_cis'.continuousWithinAt fun y _ =>
          mem_sphere_zero_iff_norm.2 (norm_cis' y)
      have h7 : ContinuousAt (fun t => θ (F K (cis t) + q)) α :=
        ContinuousAt.comp (g := θ) (hθ.continuousAt (isOpen_ball.mem_nhds hFm))
          (hcisF.add continuous_const).continuousAt
      exact ((Complex.continuous_im.continuousAt.comp h6).sub h7).sub continuousAt_id
    have e5 : ∀ᶠ t in 𝓝 α, gf t ∈ ball (gf α) (2 * π) := hgc.tendsto (ball_mem_nhds _ h2π)
    filter_upwards [e1, e2, e3, e4, e5, hfloor W h3, hfloor V h4] with t t1 t2 t3 t4 t5 t6 t7
    obtain ⟨j1, hj1⟩ := hj t t1 t2
    obtain ⟨j2, hj2⟩ := hj α hFb hFm
    have h10 : j1 = j2 := by
      rw [mem_ball, Real.dist_eq] at t5
      simp only [hgf, hj1, hj2] at t5
      rw [← mul_sub, abs_mul, abs_of_pos h2π] at t5
      have h11 : |(j1 : ℝ) - j2| < 1 :=
        lt_of_mul_lt_mul_left (by rwa [mul_one]) h2π.le
      have h12 : |j1 - j2| < 1 := by exact_mod_cast h11
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h12)
    have h13 : gf t = gf α := by simp only [hgf, hj1, hj2, h10]
    simp only [hgf] at h13
    simp only [hVt]
    rw [harmonic_cis t3 t4, harmonic_cis h3 h4, t6, t7, hrel]
    linear_combination (chi k) * h13
  -- the limits
  have hlimit : ∀ (θS w t' L r0 : ℝ) (l : Filter ℂ) (g : ℂ → ℂ), |w| < r0 →
      Tendsto (fun z => J K (arcSide arc θS z - q)) (𝓝[halfDisk r0] (w : ℂ)) (𝓝 (cis t')) →
      Tendsto Δ (𝓝[(puncDisc : Set ℂ)] cis t') (𝓝 L) →
      (∀ᶠ z in l, g z ∈ ball (arc τ₀) ρ \ arc '' Icc 0 1) →
      Tendsto (fun z => J (baseArc arc) (g z - arc 0)) l (𝓝 (cis (θS + w))) →
      Tendsto (fun z => e.mean (Seed.flow k 0 0) T (g z - q) -
        arcField k (arc '' Icc 0 1) (arc 0) θ (g z)) l (𝓝 L) := by
    intro θS w t' L r0 l g hw hlim hΔt hgm hvt
    set v : ℂ → ℂ := fun z => J (baseArc arc) (g z - arc 0) with hv
    set z' : ℂ → ℂ := fun z => (w : ℂ) - I * Complex.log (v z * cis (-(θS + w))) with hz'
    have h1c : cis (θS + w) * cis (-(θS + w)) = 1 := by
      rw [cis_mul_cis_neg, sub_self]
      simp [cis]
    have h3 : Tendsto (fun z => v z * cis (-(θS + w))) l (𝓝 1) := by
      rw [← h1c]
      exact hvt.mul_const _
    have h4 : Tendsto z' l (𝓝 (w : ℂ)) := by
      have h5 := h3.clog (show (1 : ℂ) ∈ slitPlane from one_mem_slitPlane)
      rw [Complex.log_one] at h5
      have h6 := (h5.const_mul I).const_sub (w : ℂ)
      rwa [mul_zero, sub_zero] at h6
    have hvp : ∀ᶠ z in l, v z ∈ (puncDisc : Set ℂ) ∧ arcSide arc θS (z' z) = g z ∧
        0 < (z' z).im ∧ g z - q ∈ ext K := by
      filter_upwards [hgm] with z hz
      have h5 : g z - arc 0 ∈ ext (baseArc arc) := h.mem_ext hz.2
      have h6 : v z ∈ (puncDisc : Set ℂ) := h.hull.J_mem h5
      obtain ⟨h7, h8⟩ := mem_punc.1 h6
      have h9 : v z * cis (-(θS + w)) ≠ 0 := mul_ne_zero h8 (Complex.exp_ne_zero _)
      have h10 : Complex.exp (((θS : ℂ) + z' z) * I) = v z := by
        have e1 : ((θS : ℂ) + z' z) * I =
            ((θS + w : ℝ) : ℂ) * I + Complex.log (v z * cis (-(θS + w))) := by
          rw [hz']
          push_cast
          linear_combination (-Complex.log (v z * cis (-(θS + w)))) * Complex.I_mul_I
        rw [e1, Complex.exp_add, Complex.exp_log h9,
          show Complex.exp (((θS + w : ℝ) : ℂ) * I) = cis (θS + w) from rfl, mul_left_comm, h1c,
          mul_one]
      refine ⟨h6, ?_, ?_, hF1 _ hz.1 hz.2⟩
      · rw [arcSide, h10, hv]
        simp only
        rw [h.hull.F_J h5, sub_add_cancel]
      · have h11 : (z' z).im = -Real.log ‖v z‖ := by
          rw [hz']
          simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            zero_mul, one_mul, zero_add, zero_sub, Complex.log_re, norm_mul, norm_cis', mul_one]
        rw [h11]
        exact neg_pos.2 (Real.log_neg (norm_pos_iff.2 h8) h7)
    have h5 : Tendsto z' l (𝓝[halfDisk r0] (w : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h4, ?_⟩
      have h6 : ‖(w : ℂ)‖ < r0 := by rwa [Complex.norm_real, Real.norm_eq_abs]
      filter_upwards [hvp, h4.norm.eventually_lt_const h6] with z hz hzn
      exact mem_halfDisk'.2 ⟨hz.2.2.1, hzn⟩
    have h7 : Tendsto (fun z => J K (g z - q)) l (𝓝[(puncDisc : Set ℂ)] cis t') := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hlim.comp h5).congr' ?_, ?_⟩
      · filter_upwards [hvp] with z hz
        show J K (arcSide arc θS (z' z) - q) = J K (g z - q)
        rw [hz.2.1]
      · filter_upwards [hvp] with z hz
        exact hK.J_mem hz.2.2.2
    refine (hΔt.comp h7).congr' ?_
    filter_upwards [hvp] with z hz
    simp only [Function.comp_apply, hΔ]
    rw [hK.F_J hz.2.2.2, sub_add_cancel]
  -- conclusion
  have hfin : ∀ (θS r r0 : ℝ) (θT : ℝ → ℝ) (α L : ℝ), 0 < r → r ≤ r0 → ContinuousOn θT (Ioo (-r) r) →
      cis (θT 0) = cis α → F K (cis α) = x' → Vt α = L →
      (∀ w ∈ Ioo (-r) r,
        Tendsto (fun z => J K (arcSide arc θS z - q)) (𝓝[halfDisk r0] (w : ℂ))
          (𝓝 (cis (θT w))) ∧
        (cis (θT w) ≠ cis W → cis (θT w) ≠ cis V →
          Tendsto Δ (𝓝[(puncDisc : Set ℂ)] cis (θT w)) (𝓝 (Vt (θT w))))) →
      ∀ᶠ w in 𝓝 (0 : ℝ), ∀ (l : Filter ℂ) (g : ℂ → ℂ),
        (∀ᶠ z in l, g z ∈ ball (arc τ₀) ρ \ arc '' Icc 0 1) →
        Tendsto (fun z => J (baseArc arc) (g z - arc 0)) l (𝓝 (cis (θS + w))) →
        Tendsto (fun z => e.mean (Seed.flow k 0 0) T (g z - q) -
          arcField k (arc '' Icc 0 1) (arc 0) θ (g z)) l (𝓝 L) := by
    intro θS r r0 θT α L hr hr0 hcT h0α hFα hVα hdata
    have h0I : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr, hr⟩
    have hTc : ContinuousAt θT 0 := hcT.continuousAt (Ioo_mem_nhds h0I.1 h0I.2)
    -- a representative of `α` near `θT 0`
    have hsh : ∀ w : ℝ, cis (θT w) = cis (θT w + (α - θT 0)) := by
      intro w
      have h3 : cis (α - θT 0) = 1 := by
        rw [← cis_mul_cis_neg, ← h0α, cis_mul_cis_neg, sub_self]
        simp [cis]
      have h4 : cis (θT w + (α - θT 0)) = cis (θT w) * cis (α - θT 0) := by
        unfold cis
        rw [← Complex.exp_add, Complex.ofReal_add, add_mul]
      rw [h4, h3, mul_one]
    have hsT : Tendsto (fun w => θT w + (α - θT 0)) (𝓝 0) (𝓝 α) := by
      have := hTc.tendsto.add_const (α - θT 0)
      rwa [add_sub_cancel] at this
    have e1 : ∀ᶠ w in 𝓝 (0 : ℝ), Vt (θT w) = L := by
      filter_upwards [hsT.eventually (hconst α hFα)] with w hw
      rw [hVtp _ _ (hsh w), hw, hVα]
    obtain ⟨h3, h4⟩ := haway α hFα
    have hcc : Tendsto (fun w => cis (θT w)) (𝓝 0) (𝓝 (cis α)) := by
      rw [← h0α]
      exact continuous_cis'.continuousAt.tendsto.comp hTc.tendsto
    filter_upwards [e1, hcc.eventually_ne h3, hcc.eventually_ne h4,
      (Ioo_mem_nhds h0I.1 h0I.2 : Ioo (-r) r ∈ 𝓝 (0 : ℝ))] with w w1 w2 w3 w4
    intro l g hgm hvt
    refine hlimit θS w (θT w) L r0 l g ?_ (hdata w w4).1 ?_ hgm hvt
    · exact (abs_lt.2 w4).trans_le hr0
    · rw [← w1]
      exact (hdata w w4).2 w2 w3
  have eL := hfin P.θL rL r0L θTL αL (C - 2 * lam k + m * period k) hrL hrL0 hcL rfl haL hVL
    fun w hw => ⟨(hL w hw).2.2.1, (hL w hw).2.2.2.2.2⟩
  have eR := hfin P.θR rR r0R θTR αR (C + m * period k) hrR hrR0 hcR hcisR.symm haR hVR
    fun w hw => ⟨(hR w hw).2.2.1, (hR w hw).2.2.2.2.2⟩
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 (eL.and eR)
  refine ⟨m, r, hr, fun w hw l g hgm => ?_⟩
  have hwb : w ∈ ball (0 : ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    exact hw
  exact ⟨fun hvt => (hrb w hwb).1 l g hgm hvt, fun hvt => (hrb w hwb).2 l g hgm hvt⟩

/-! ## The claim for one ray -/

/-- **The claim for one ray.** -/
theorem p5_S6a_claim (k : ℝ) (hk : 0 < k) (hk4 : k < 4) :
    ∃ κ₀ : ℝ, ∀ arc : ℝ → ℂ, ContinuousOn arc (Icc 0 1) → InjOn arc (Icc 0 1) →
      ∀ τ₀ ∈ Ioo (0 : ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      arc 0 ∉ Metric.closedBall (arc τ₀) ρ → arc 1 ∉ Metric.closedBall (arc τ₀) ρ →
      ∀ θ : ℂ → ℝ, ContinuousOn θ (Metric.ball (arc τ₀) ρ) →
      (∀ z ∈ Metric.ball (arc τ₀) ρ, ArgOf (θ z) (z - arc 0)) →
      ∀ (e : PlaneRay) (T : ℝ) (q : ℂ), ArcRay e T q arc (arc τ₀) ρ →
      ∃ m : ℤ, ∃ δ ∈ Ioc 0 ρ,
        ∀ (f : ℂ → ℂ) (R : ℝ) (s : ℝ → ℝ), 0 < R →
          ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
          DifferentiableOn ℂ f (halfDisk R) →
          MapsTo f (halfDisk R) (Metric.ball (arc τ₀) δ \ arc '' Icc 0 1) →
          (∀ y ∈ Ioo (-R) R, s y ∈ Icc (0 : ℝ) 1 ∧ f y = arc (s y)) →
          ∀ y ∈ Ioo (-R) R, f y ∈ Metric.ball (arc τ₀) δ →
            let D := fun z => e.mean (Seed.flow k 0 0) T (f z - q) -
              arcField k (arc '' Icc 0 1) (arc 0) θ (f z)
            (StrictMonoOn s (Ioo (-R) R) →
              Tendsto D (𝓝[halfDisk R] (y : ℂ)) (𝓝 (κ₀ - 2 * lam k + m * period k))) ∧
            (StrictAntiOn s (Ioo (-R) R) →
              Tendsto D (𝓝[halfDisk R] (y : ℂ)) (𝓝 (κ₀ + m * period k))) := by
  have _ := hk4
  refine ⟨(Seed.flow k 0 0).C, fun arc hc hi τ₀ hτ ρ hρ h0 h1 θ hθ hθa e T q he => ?_⟩
  have h : ArcData arc := ⟨hc, hi⟩
  obtain ⟨P⟩ := exists_sidePts h hτ
  obtain ⟨m, r, hr, hray⟩ := ray_sides hk h hτ P hρ h0 h1 hθ hθa he
  obtain ⟨δ, hδ, hnear⟩ := SidePts.nearby h hτ P hr hρ
  refine ⟨m, δ, hδ, fun f R s hR hfc hfi hfd hfm hfs y₀ hy₀ hfy => ?_⟩
  intro D
  have hm' : ∀ z ∈ halfDisk R, f z - arc 0 ∈ ext (baseArc arc) := fun z hz =>
    h.mem_ext (hfm hz).2
  obtain ⟨θu, A, hθc, hθm, hlim, -⟩ :=
    hull_side h.hull (f := f) (c := arc 0) hR hfc (hfi.mono subset_closure) hfd hm' fun y hy => by
      rw [(hfs y hy).2]
      exact ArcData.sub_mem_base.2 (mem_image_of_mem _ (hfs y hy).1)
  have hφ : ∀ y ∈ Ioo (-R) R, P.φ (θu y) = s y := by
    intro y hy
    have h3 := (hlim y hy).2
    rw [P.F_eq, (hfs y hy).2] at h3
    exact h.inj (P.mem _) (hfs y hy).1 (sub_left_inj.1 h3)
  have hgm : ∀ᶠ z in 𝓝[halfDisk R] (y₀ : ℂ), f z ∈ ball (arc τ₀) ρ \ arc '' Icc 0 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ⟨ball_subset_ball hδ.2 (hfm hz).1, (hfm hz).2⟩
  have hsδ : arc (s y₀) ∈ ball (arc τ₀) δ := by rwa [← (hfs y₀ hy₀).2]
  obtain ⟨-, ⟨wL, hwL, hφL, hIL⟩, ⟨wR, hwR, hφR, hIR⟩⟩ := hnear _ (hfs y₀ hy₀).1 hsδ
  have hpre := P.preimage (u := θu y₀) (Ioo_subset_Icc_self hIL) (Ioo_subset_Icc_self hIR) hφL hφR
    (hφ y₀ hy₀)
  have hv : Tendsto (fun z => J (baseArc arc) (f z - arc 0)) (𝓝[halfDisk R] (y₀ : ℂ))
      (𝓝 (cis (θu y₀))) := (hlim y₀ hy₀).1
  -- the side is read from the direction of `s`
  have hshift : ∀ x : ℝ, cis (θu y₀) = cis x → ∀ a c : ℝ, x ∈ Ioo a c →
      ∃ n : ℤ, θu y₀ = x + n * (2 * π) ∧ ∃ y₁ ∈ Ioo (-R) R, y₀ < y₁ ∧
        θu y₁ - n * (2 * π) ∈ Ioo x c := by
    intro x hx a c hxI
    have h3 : Complex.exp ((θu y₀ : ℂ) * I) = Complex.exp ((x : ℂ) * I) := hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    have h4 : θu y₀ = x + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    refine ⟨n, h4, ?_⟩
    have h5 : ContinuousAt θu y₀ := hθc.continuousAt (Ioo_mem_nhds hy₀.1 hy₀.2)
    have h6 : ∀ᶠ y₁ in 𝓝[>] y₀, y₁ ∈ Ioo (-R) R ∧ y₀ < y₁ ∧ θu y₁ - n * (2 * π) < c := by
      refine Eventually.and ?_ ((eventually_mem_nhdsWithin.mono fun _ h => h).and ?_)
      · exact mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hy₀.1 hy₀.2)
      · refine nhdsWithin_le_nhds ((h5.sub continuousAt_const).eventually_lt_const ?_)
        show θu y₀ - n * (2 * π) < c
        rw [h4, add_sub_cancel_right]
        exact hxI.2
    obtain ⟨y₁, hy1, hy2, hy3⟩ := h6.exists
    have h7 := hθm hy₀ hy1 hy2
    exact ⟨y₁, hy1, hy2, by linarith, hy3⟩
  have hper : ∀ (y : ℝ) (n : ℤ), y ∈ Ioo (-R) R → P.φ (θu y - n * (2 * π)) = s y := by
    intro y n hy
    have h3 := P.per (θu y) (-n)
    rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h3
    rw [h3, hφ y hy]
  refine ⟨fun hsm => ?_, fun hsa => ?_⟩
  · have h3 : cis (θu y₀) = cis (P.θL + wL) := by
      rcases hpre with h3 | h3
      · exact h3
      obtain ⟨n, hn, y₁, hy1, hlt, hI⟩ := hshift _ h3 _ _ hIR
      have h4 := P.anti (Ioo_subset_Icc_self hIR) ⟨(hIR.1.trans hI.1).le, hI.2.le⟩ hI.1
      rw [hper y₁ n hy1, hφR] at h4
      exact absurd (hsm hy₀ hy1 hlt) (not_lt.2 h4.le)
    rw [h3] at hv
    exact (hray wL hwL _ f hgm).1 hv
  · have h3 : cis (θu y₀) = cis (P.θR + wR) := by
      rcases hpre with h3 | h3
      swap
      · exact h3
      obtain ⟨n, hn, y₁, hy1, hlt, hI⟩ := hshift _ h3 _ _ hIL
      have h4 := P.mono (Ioo_subset_Icc_self hIL) ⟨(hIL.1.trans hI.1).le, hI.2.le⟩ hI.1
      rw [hper y₁ n hy1, hφL] at h4
      exact absurd (hsa hy₀ hy1 hlt) (not_lt.2 h4.le)
    rw [h3] at hv
    exact (hray wR hwR _ f hgm).2 hv

/-! ## Two rays -/

/-- A continuous branch of `arg (z - a)` on a disk which does not reach `a`. -/
theorem exists_arg_ball {a x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (ha : a ∉ closedBall x ρ) :
    ∃ θ : ℂ → ℝ, ContinuousOn θ (ball x ρ) ∧ ∀ z ∈ ball x ρ, ArgOf (θ z) (z - a) := by
  have hxa : ρ < ‖x - a‖ := by
    rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at ha
    exact ha
  have hx0 : x - a ≠ 0 := norm_pos_iff.1 (hρ.trans hxa)
  have hsl : ∀ z ∈ ball x ρ, (z - a) / (x - a) ∈ slitPlane := by
    intro z hz
    have h1 : (z - a) / (x - a) = 1 + (z - x) / (x - a) := by
      field_simp
      ring
    rw [h1]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one (hρ.trans hxa)]
    rw [mem_ball, dist_eq_norm] at hz
    exact hz.trans hxa
  refine ⟨fun z => (x - a).arg + ((z - a) / (x - a)).arg, ?_, fun z hz => ?_⟩
  · refine continuousOn_const.add fun z hz => ?_
    have h1 : ContinuousAt (fun z : ℂ => (z - a) / (x - a)) z := by fun_prop
    exact (ContinuousAt.comp (g := Complex.arg) (f := fun z : ℂ => (z - a) / (x - a))
      (Complex.continuousAt_arg (hsl z hz)) h1).continuousWithinAt
  · have h0 : (z - a) / (x - a) ≠ 0 := slitPlane_ne_zero (hsl z hz)
    have hza : z - a ≠ 0 := (div_ne_zero_iff.1 h0).1
    refine ⟨hza, ?_⟩
    have h1 : ‖z - a‖ = ‖x - a‖ * ‖(z - a) / (x - a)‖ := by
      rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hx0)]
    have h2 : cis ((x - a).arg + ((z - a) / (x - a)).arg) =
        cis (x - a).arg * cis ((z - a) / (x - a)).arg := by
      unfold cis
      rw [← Complex.exp_add, Complex.ofReal_add, add_mul]
    have h3 : (‖x - a‖ : ℂ) * cis (x - a).arg = x - a := Complex.norm_mul_exp_arg_mul_I _
    have h4 : (‖(z - a) / (x - a)‖ : ℂ) * cis ((z - a) / (x - a)).arg = (z - a) / (x - a) :=
      Complex.norm_mul_exp_arg_mul_I _
    rw [h1, h2, Complex.ofReal_mul, mul_mul_mul_comm, h3, h4, mul_div_cancel₀ _ hx0]

/-- **S6a.** Two rays with a common arc: one integer for both sides. -/
theorem p5_S6a (k : ℝ) (hk : 0 < k) (hk4 : k < 4)
    (arc : ℝ → ℂ) (hc : ContinuousOn arc (Icc 0 1)) (hi : InjOn arc (Icc 0 1))
    (τ₀ : ℝ) (hτ : τ₀ ∈ Ioo (0 : ℝ) 1) (ρ : ℝ) (hρ : 0 < ρ)
    (h0 : arc 0 ∉ Metric.closedBall (arc τ₀) ρ) (h1 : arc 1 ∉ Metric.closedBall (arc τ₀) ρ)
    (e₁ e₂ : PlaneRay) (T₁ T₂ : ℝ) (q₁ q₂ : ℂ)
    (he₁ : ArcRay e₁ T₁ q₁ arc (arc τ₀) ρ) (he₂ : ArcRay e₂ T₂ q₂ arc (arc τ₀) ρ) :
    ∃ n : ℤ, ∃ δ ∈ Ioc 0 ρ, ∀ y ∈ arc '' Icc 0 1 ∩ Metric.ball (arc τ₀) δ,
      Tendsto (fun z => e₁.mean (Seed.flow k 0 0) T₁ (z - q₁) -
          e₂.mean (Seed.flow k 0 0) T₂ (z - q₂))
        (𝓝[Metric.ball (arc τ₀) δ \ arc '' Icc 0 1] y) (𝓝 (n * period k)) := by
  have _ := hk4
  have h : ArcData arc := ⟨hc, hi⟩
  obtain ⟨P⟩ := exists_sidePts h hτ
  obtain ⟨θ, hθ, hθa⟩ := exists_arg_ball hρ h0
  obtain ⟨m₁, r₁, hr₁, hray₁⟩ := ray_sides hk h hτ P hρ h0 h1 hθ hθa he₁
  obtain ⟨m₂, r₂, hr₂, hray₂⟩ := ray_sides hk h hτ P hρ h0 h1 hθ hθa he₂
  obtain ⟨δ, hδ, hnear⟩ := SidePts.nearby h hτ P (lt_min hr₁ hr₂) hρ
  refine ⟨m₁ - m₂, δ, hδ, fun y hy => ?_⟩
  obtain ⟨⟨τ, hτI, rfl⟩, hyb⟩ := hy
  obtain ⟨hτo, ⟨wL, hwL, hφL, hIL⟩, ⟨wR, hwR, hφR, hIR⟩⟩ := hnear _ hτI hyb
  have hsub : ∀ {w : ℝ}, w ∈ Ioo (-min r₁ r₂) (min r₁ r₂) →
      w ∈ Ioo (-r₁) r₁ ∧ w ∈ Ioo (-r₂) r₂ := by
    intro w hw
    have e1 := min_le_left r₁ r₂
    have e2 := min_le_right r₁ r₂
    exact ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
  set l := 𝓝[ball (arc τ₀) δ \ arc '' Icc 0 1] (arc τ) with hl
  set v : ℂ → ℂ := fun z => J (baseArc arc) (z - arc 0) with hv
  have hmem : ∀ᶠ z in l, z ∈ ball (arc τ₀) δ \ arc '' Icc 0 1 := self_mem_nhdsWithin
  have hgm : ∀ᶠ z in l, id z ∈ ball (arc τ₀) ρ \ arc '' Icc 0 1 :=
    hmem.mono fun z hz => ⟨ball_subset_ball hδ.2 hz.1, hz.2⟩
  -- near `y` the chart of the arc comes to one of the two points over `y`
  have hsup : Tendsto v l (𝓝 (cis (P.θL + wL)) ⊔ 𝓝 (cis (P.θR + wR))) := by
    rw [tendsto_iff_ultrafilter]
    intro U hU
    have hvp : ∀ᶠ z in (U : Filter ℂ), v z ∈ (puncDisc : Set ℂ) ∧
        F (baseArc arc) (v z) = z - arc 0 := by
      filter_upwards [hU hmem] with z hz
      have h3 : z - arc 0 ∈ ext (baseArc arc) := h.mem_ext hz.2
      exact ⟨h.hull.J_mem h3, h.hull.F_J h3⟩
    obtain ⟨a, ha, hUa⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (U.map v) (by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      filter_upwards [hvp] with z hz
      exact mem_closedBall_zero_iff.2 (mem_punc.1 hz.1).1.le)
    have hUa' : Tendsto v U (𝓝 a) := by rwa [Ultrafilter.coe_map] at hUa
    have hzy : Tendsto (fun z => z - arc 0) U (𝓝 (arc τ - arc 0)) := by
      have h3 : (U : Filter ℂ) ≤ 𝓝 (arc τ) := hU.trans nhdsWithin_le_nhds
      exact Tendsto.sub_const (tendsto_id'.2 h3) _
    have ha0 : a ≠ 0 := by
      intro h3
      have h4 : Tendsto v U (𝓝[(puncDisc : Set ℂ)] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨h3 ▸ hUa', hvp.mono fun z hz => hz.1⟩
      have h5 : Tendsto (fun z => ‖z - arc 0‖) U atTop := by
        refine (tendsto_norm_cocompact_atTop.comp ((tendsto_F_zero h.hull).comp h4)).congr' ?_
        filter_upwards [hvp] with z hz
        simp only [Function.comp_apply, hz.2]
      exact not_tendsto_atTop_of_tendsto_nhds hzy.norm h5
    have h4 : Tendsto v U (𝓝[closedBall 0 1 \ {0}] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hUa', hvp.mono fun z hz =>
        ⟨mem_closedBall_zero_iff.2 (mem_punc.1 hz.1).1.le, (mem_punc.1 hz.1).2⟩⟩
    have h5 : F (baseArc arc) a = arc τ - arc 0 := by
      have h6 := (h.hull.F_cont a ⟨ha, ha0⟩).tendsto.comp h4
      have h7 : Tendsto (fun z => F (baseArc arc) (v z)) U (𝓝 (arc τ - arc 0)) := by
        refine hzy.congr' ?_
        filter_upwards [hvp] with z hz
        exact hz.2.symm
      exact tendsto_nhds_unique h6 h7
    have ha1 : ‖a‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 ha) (not_lt.1 fun h6 => ?_)
      have h7 := h.hull.F_mem (mem_punc.2 ⟨h6, ha0⟩)
      rw [h5] at h7
      exact Hull.ext_disjoint h7 (ArcData.sub_mem_base.2 (mem_image_of_mem _ hτI))
    have h8 : P.φ a.arg = τ := by
      have h9 := P.F_eq a.arg
      rw [cis_arg_of_norm ha1, h5] at h9
      exact h.inj (P.mem _) hτI (sub_left_inj.1 h9.symm)
    have h10 := P.preimage (u := a.arg) (Ioo_subset_Icc_self hIL) (Ioo_subset_Icc_self hIR) hφL hφR h8
    rw [cis_arg_of_norm ha1] at h10
    rcases h10 with h10 | h10
    · exact (h10 ▸ hUa').mono_right le_sup_left
    · exact (h10 ▸ hUa').mono_right le_sup_right
  set lL := l ⊓ comap v (𝓝 (cis (P.θL + wL))) with hlL
  set lR := l ⊓ comap v (𝓝 (cis (P.θR + wR))) with hlR
  have hle : l ≤ lL ⊔ lR := by
    have h3 := tendsto_iff_comap.1 hsup
    rw [comap_sup] at h3
    rw [hlL, hlR, ← inf_sup_left]
    exact le_inf le_rfl h3
  have hfin : ∀ (l' : Filter ℂ) (c₁ c₂ : ℝ), c₁ - c₂ = ((m₁ - m₂ : ℤ) : ℝ) * period k →
      Tendsto (fun z => e₁.mean (Seed.flow k 0 0) T₁ (z - q₁) -
        arcField k (arc '' Icc 0 1) (arc 0) θ z) l' (𝓝 c₁) →
      Tendsto (fun z => e₂.mean (Seed.flow k 0 0) T₂ (z - q₂) -
        arcField k (arc '' Icc 0 1) (arc 0) θ z) l' (𝓝 c₂) →
      Tendsto (fun z => e₁.mean (Seed.flow k 0 0) T₁ (z - q₁) -
        e₂.mean (Seed.flow k 0 0) T₂ (z - q₂)) l' (𝓝 (((m₁ - m₂ : ℤ) : ℝ) * period k)) := by
    intro l' c₁ c₂ hcc t1 t2
    rw [← hcc]
    exact (t1.sub t2).congr fun z => sub_sub_sub_cancel_right _ _ _
  refine Tendsto.mono_left (Tendsto.sup ?_ ?_) hle
  · have hg : ∀ᶠ z in lL, id z ∈ ball (arc τ₀) ρ \ arc '' Icc 0 1 :=
      hgm.filter_mono inf_le_left
    have hvt : Tendsto (fun z => J (baseArc arc) (id z - arc 0)) lL (𝓝 (cis (P.θL + wL))) :=
      tendsto_comap.mono_left inf_le_right
    refine hfin lL _ _ ?_ ((hray₁ wL (hsub hwL).1 lL id hg).1 hvt)
      ((hray₂ wL (hsub hwL).2 lL id hg).1 hvt)
    push_cast
    ring
  · have hg : ∀ᶠ z in lR, id z ∈ ball (arc τ₀) ρ \ arc '' Icc 0 1 :=
      hgm.filter_mono inf_le_left
    have hvt : Tendsto (fun z => J (baseArc arc) (id z - arc 0)) lR (𝓝 (cis (P.θR + wR))) :=
      tendsto_comap.mono_left inf_le_right
    refine hfin lR _ _ ?_ ((hray₁ wR (hsub hwR).1 lR id hg).2 hvt)
      ((hray₂ wR (hsub hwR).2 lR id hg).2 hvt)
    push_cast
    ring

end IGBlueprint.PrintedP5
