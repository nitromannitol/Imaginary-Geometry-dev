import IGBlueprint.Lib.N27_4FinPlate
import IGBlueprint.Lib.N5_3LiftDivide

/-!
# Node 27.4: the measurable first-contact chart is a plate

`contact_outer`, `contact_plate`, `contact_small`: the inverse chart of a first contact maps onto the
unbounded domain, it is a plate for the opposite of the canonical lift, and this lift is small far
away. `Outer.tame`: hence it is tame at every far real point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint InteractingSLE InteractingSLE.Restart
open QuantumZipper (Hbar)

theorem contact_outer {η₁ η₂ : ℝ≥0 → ℂ} {s₀ t₀ : ℝ≥0} {φ ψ : ℂ → ℂ} {l : ℂ → ℝ}
    (hC : IsFirstContactChart η₁ s₀ η₂ t₀ φ ψ l) (hK : IsClosed (prefixSet η₁ s₀ η₂ t₀)) :
    Outer ψ (prefixSet η₁ s₀ η₂ t₀) := by
  obtain ⟨-, h1, -, h3, -, -, h6, h7, -, h9, -⟩ := hC
  rw [activeDomain_eq hK] at h1 h3
  exact ⟨h1, h6, h7, h3, h9⟩

variable {Ω : Type} [MeasurableSpace Ω] {d : PairData Ω} {ω : Ω}

/-- The argument of the derivative of the inverse chart. -/
def backArg (d : PairData Ω) (ω : Ω) (w : ℂ) : ℝ := -d.lift ω (d.inv ω w)

theorem contact_outer' (hd : d.IsMeasGood) (hω : ω ∈ d.E) : Outer (d.inv ω) (d.K ω) := by
  have hK := (hd.isCompact_K ω).isClosed
  rw [PairData.K_of_mem hω] at hK ⊢
  exact contact_outer (hd.isFirstContactChart hω).2 hK

theorem contact_plate (hd : d.IsMeasGood) (hω : ω ∈ d.E) : Plate (d.inv ω) (backArg d ω) := by
  have hO := contact_outer' hd hω
  have hC := (hd.isFirstContactChart hω).2
  have hK := (hd.isCompact_K ω).isClosed
  have hD : activeDomain (d.η₁ ω) (d.s₀ ω) (d.η₂ ω) (d.t₀ ω) = QuantumZipper.H \ fillH (d.K ω) := by
    rw [PairData.K_of_mem hω] at hK ⊢; exact activeDomain_eq hK
  obtain ⟨h0, h1, h2, -, h4, h5, -⟩ := hC
  have hDo : IsOpen (QuantumZipper.H \ fillH (d.K ω)) := (hd.isHPHull ω).isOpen
  have hH := QuantumZipper.isOpen_H
  refine ⟨hO.cont, hO.hol, hO.bij.injOn, fun z hz => (hO.bij.mapsTo hz).1, hO.far, ?_, ?_⟩
  · exact (h4.comp hO.hol.continuousOn h1.mapsTo).neg
  · intro w hw
    have hz : d.inv ω w ∈ activeDomain (d.η₁ ω) (d.s₀ ω) (d.η₂ ω) (d.t₀ ω) := h1.mapsTo hw
    have e1 : HasDerivAt (d.inv ω) (deriv (d.inv ω) w) w :=
      ((hO.hol w hw).differentiableAt (hH.mem_nhds hw)).hasDerivAt
    have e2 : HasDerivAt (d.fwd ω) (deriv (d.fwd ω) (d.inv ω w)) (d.inv ω w) :=
      ((h0.2.1 _ hz).differentiableAt ((hD ▸ hDo).mem_nhds hz)).hasDerivAt
    have e3 : HasDerivAt (fun v => d.fwd ω (d.inv ω v)) 1 w := by
      refine (hasDerivAt_id w).congr_of_eventuallyEq ?_
      filter_upwards [hH.mem_nhds hw] with v hv using h2 v hv
    have e4 : deriv (d.fwd ω) (d.inv ω w) * deriv (d.inv ω) w = 1 := (e2.comp w e1).unique e3
    have hne : deriv (d.fwd ω) (d.inv ω w) ≠ 0 := left_ne_zero_of_mul_eq_one e4
    have a1 : ArgOf (d.lift ω (d.inv ω w)) (deriv (d.fwd ω) (d.inv ω w)) := by
      refine ⟨hne, ?_⟩
      have := h5 _ hz
      rwa [mul_comm Complex.I] at this
    have a2 := N5_3LiftDivide.argOf_quotient (by refine ⟨one_ne_zero, ?_⟩; unfold cis; simp : ArgOf 0 1) a1
    rw [zero_sub, one_div, ← eq_inv_of_mul_eq_one_right e4] at a2
    exact a2

theorem contact_small (hd : d.IsMeasGood) (hω : ω ∈ d.E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ w ∈ QuantumZipper.H, R < ‖w‖ → |backArg d ω w| < δ := by
  have hA := hd.isHPHull ω
  have hO := contact_outer' hd hω
  have h1 := N29_4Fin.canon_tendsto_zero hA (ConformalImage.isMapOut_mapOut hA)
    (isCanonicalDerivLog_canonDerivLog hA)
  rw [Metric.tendsto_nhds, ← Metric.cobounded_eq_cocompact] at h1
  have h2 := h1 δ hδ
  rw [eventually_inf_principal] at h2
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h2
  obtain ⟨M, hM⟩ := hO.near
  refine ⟨R + M, fun w hw hwR => ?_⟩
  have h3 := norm_sub_norm_le w (d.inv ω w)
  rw [norm_sub_rev] at h3
  have h4 : R ≤ ‖d.inv ω w‖ := by
    linarith [hM w (show (0:ℝ) ≤ w.im from (show (0:ℝ) < w.im from hw).le)]
  have h5 := hR h4 (hO.bij.mapsTo hw)
  rw [dist_zero_right] at h5
  show |-(canonDerivLog (fillH (d.K ω)) (d.inv ω w)).im| < δ
  rw [abs_neg]
  exact (Complex.abs_im_le_norm _).trans_lt h5

/-- Tame at far real points. -/
theorem far_tame {ψ : ℂ → ℂ} {α : ℂ → ℝ} {e : Side} {Γ Δ : ℝ≥0 → ℂ} {s₀ t₀ : ℝ≥0} {xa xb : ℝ}
    (hP : Plate ψ α) (h : Banked ψ (glue (back Δ t₀ xb e.sign) (back Γ s₀ xa (-e.sign))))
    (hΓ0 : Γ 0 = xa) (hΔ0 : Δ 0 = xb) (hΓc : ContinuousOn Γ (Icc 0 s₀)) (hΔc : ContinuousOn Δ (Icc 0 t₀))
    {δ : ℝ} (hs : ∃ R : ℝ, ∀ w ∈ QuantumZipper.H, R < ‖w‖ → |α w| < δ) :
    ∃ R : ℝ, ∀ x : ℝ, R < |x| → Tame ψ α x δ := by
  obtain ⟨R, hR⟩ := hs
  obtain ⟨C, hC⟩ := (((isCompact_Icc.image_of_continuousOn hΓc).union
    (isCompact_Icc.image_of_continuousOn hΔc)).isBounded).subset_closedBall 0
  have h1 : ∀ᶠ x : ℝ in cocompact ℝ, C < ‖ψ x‖ := by
    have h2 : Tendsto (fun x : ℝ => (x : ℂ)) (cocompact ℝ) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall real_mem_Hbar)⟩
      rw [← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_norm_cocompact_atTop.congr fun x => (Complex.norm_real x).symm
    exact (hP.far.comp h2).eventually (eventually_gt_atTop C)
  rw [← Metric.cobounded_eq_cocompact] at h1
  obtain ⟨R', -, hR'⟩ := (hasBasis_cobounded_norm (E := ℝ)).eventually_iff.1 h1
  refine ⟨max R R', fun x hx => ⟨?_, ?_⟩⟩
  · have h3 : ∀ᶠ t : ℝ in 𝓝 x, R' < |t| :=
      continuous_abs.continuousAt.eventually (lt_mem_nhds ((le_max_right _ _).trans_lt hx))
    filter_upwards [h3] with t ht
    have h4 : C < ‖ψ t‖ := hR' ht.le
    have h5 : ∀ z ∈ Γ '' Icc 0 s₀ ∪ Δ '' Icc 0 t₀, ψ t ≠ z := fun z hz he => by
      have := mem_closedBall_zero_iff.1 (hC hz)
      rw [← he] at this
      linarith
    obtain ⟨u, hu⟩ := h.bd t
    rcases le_or_gt u 0 with h6 | h6
    · rw [glue_neg h6] at hu
      rcases le_or_gt (-u) s₀ with h7 | h7
      · rw [back_le h7] at hu
        exact absurd hu.symm (h5 _ (Or.inl ⟨_, ⟨bot_le, by rw [Real.toNNReal_le_iff_le_coe]; linarith⟩, rfl⟩))
      · rw [← hu, back_ge hΓ0 h7.le, Complex.ofReal_im]
    · rw [glue_pos h6] at hu
      rcases le_or_gt u t₀ with h7 | h7
      · rw [back_le h7] at hu
        exact absurd hu.symm (h5 _ (Or.inr ⟨_, ⟨bot_le, by rw [Real.toNNReal_le_iff_le_coe]; linarith⟩, rfl⟩))
      · rw [← hu, back_ge hΔ0 h7.le, Complex.ofReal_im]
  · have h3 : ∀ᶠ z in 𝓝 (x : ℂ), R < ‖z‖ :=
      continuous_norm.continuousAt.eventually (lt_mem_nhds (by
        show R < ‖(x : ℂ)‖
        rw [Complex.norm_real]; exact (le_max_left _ _).trans_lt hx))
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with z h4 h5 using hR z h5 h4

/-- The clock of the outer chart runs forward on the side `e`. -/
theorem outer_clock {ψ : ℂ → ℂ} {e : Side} {Γ Δ : ℝ≥0 → ℂ} {s₀ t₀ : ℝ≥0} {xa xb : ℝ} {K : Set ℂ}
    (hO : Outer ψ K) (h : Banked ψ (glue (back Δ t₀ xb e.sign) (back Γ s₀ xa (-e.sign))))
    (hΓ0 : Γ 0 = xa) (hΓc : ContinuousOn Γ (Icc 0 s₀)) (h0 : ψ 0 = Δ t₀) (hm : Γ s₀ = Δ t₀) :
    ∃ V : ℝ ≃o ℝ, V 0 = 0 ∧ ∀ t : ℝ, ψ ((e.sign * t : ℝ) : ℂ) =
      glue (back Δ t₀ xb e.sign) (back Γ s₀ xa (-e.sign)) (V t) := by
  have he : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
  refine Banked.clock h (by rw [h0, glue_neg le_rfl, neg_zero, back_zero, hm]) ?_
  obtain ⟨M, hM⟩ := hO.near
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := s₀)).exists_bound_of_continuousOn hΓc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, bot_le⟩)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using real_mem_Hbar 0))
  set t : ℝ := M + C + |xa| + 1 with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨u, hu⟩ := h.bd (e.sign * t)
  refine ⟨t, ht0, u, ?_, hu.symm⟩
  by_contra hcon
  have hu0 : u ≤ 0 := not_lt.1 hcon
  have h1 := hM ((e.sign * t : ℝ) : ℂ) (real_mem_Hbar _)
  have h2 : |e.sign * (ψ ((e.sign * t : ℝ) : ℂ)).re - t| ≤ M := by
    have h3 := (Complex.abs_re_le_norm _).trans h1
    rw [Complex.sub_re, Complex.ofReal_re] at h3
    rcases he with h4 | h4 <;> rw [h4] at h3 ⊢
    · simpa using h3
    · rw [show -1 * (ψ ((-1 * t : ℝ) : ℂ)).re - t = -((ψ ((-1 * t : ℝ) : ℂ)).re - -1 * t) by ring,
        abs_neg]
      exact h3
  have h3 : t - M ≤ e.sign * (ψ ((e.sign * t : ℝ) : ℂ)).re := by
    have := (abs_le.1 h2).1; linarith
  rw [← hu, glue_neg hu0] at h3
  rcases le_or_gt (-u) s₀ with h7 | h7
  · rw [back_le h7] at h3
    have h5 := (Complex.abs_re_le_norm _).trans (hC (s₀ - -u).toNNReal
      ⟨bot_le, by rw [Real.toNNReal_le_iff_le_coe]; linarith⟩)
    have h6 : e.sign * (Γ (s₀ - -u).toNNReal).re ≤ |(Γ (s₀ - -u).toNNReal).re| := by
      rcases he with h4 | h4 <;> rw [h4]
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
    linarith [abs_nonneg xa]
  · rw [back_ge hΓ0 h7.le, Complex.ofReal_re] at h3
    have h5 : e.sign * (xa + -e.sign * (-u - s₀)) = e.sign * xa - (-u - s₀) := by
      rcases he with h4 | h4 <;> rw [h4] <;> ring
    rw [h5] at h3
    have h6 : e.sign * xa ≤ |xa| := by
      rcases he with h4 | h4 <;> rw [h4]
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
    linarith

end IGBlueprint.Lib.N27_4Fin
