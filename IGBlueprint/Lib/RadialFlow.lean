import IGBlueprint.Radial
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib

/-! Basic facts on the radial Loewner flow of `IGBlueprint.Radial`:
the vector field `ζ ↦ ζ (1 + ζ c)/(1 - ζ c)` is Lipschitz on every
smaller closed disk, solutions of `DiskSol` are unique forward and
backward, `radialMap` is the endpoint of any solution and `radialInv`
inverts it on the radial domain. -/

theorem norm_cis (u : ℝ) : ‖cis u‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I u

theorem radQ_field_lipschitz (c : ℂ) (hc : ‖c‖ = 1) {ρ : ℝ} (hρ : ρ < 1) :
    LipschitzOnWith (Real.toNNReal (1 + 2 / ((1 - ρ) * (1 - ρ))))
      (fun ζ : ℂ => ζ * radQ (ζ * c)) (closedBall 0 ρ) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rw [mem_closedBall_zero_iff] at ha hb
  have hpos : 0 < 1 - ρ := by linarith
  have hp : 1 - ρ ≤ ‖1 - a * c‖ := by
    have := norm_sub_norm_le (1 : ℂ) (a * c)
    rw [norm_one, norm_mul, hc, mul_one] at this
    linarith
  have hq : 1 - ρ ≤ ‖1 - b * c‖ := by
    have := norm_sub_norm_le (1 : ℂ) (b * c)
    rw [norm_one, norm_mul, hc, mul_one] at this
    linarith
  have hp0 : (1 : ℂ) - a * c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    linarith
  have hq0 : (1 : ℂ) - b * c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hq
    linarith
  have key : a * radQ (a * c) - b * radQ (b * c) =
      (a - b) * (2 / ((1 - a * c) * (1 - b * c)) - 1) := by
    unfold radQ
    rw [mul_div_assoc', mul_div_assoc', div_sub_div _ _ hp0 hq0,
      div_sub_one (mul_ne_zero hp0 hq0), mul_div_assoc']
    congr 1
    ring
  have hK : (0 : ℝ) ≤ 1 + 2 / ((1 - ρ) * (1 - ρ)) := by
    have := div_nonneg (zero_le_two (α := ℝ)) (mul_self_nonneg (1 - ρ))
    linarith
  rw [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm]
  show ‖a * radQ (a * c) - b * radQ (b * c)‖ ≤ _
  rw [key, norm_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc ‖2 / ((1 - a * c) * (1 - b * c)) - 1‖
      ≤ ‖2 / ((1 - a * c) * (1 - b * c))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 / (‖1 - a * c‖ * ‖1 - b * c‖) + 1 := by simp [norm_div, norm_mul]
    _ ≤ 2 / ((1 - ρ) * (1 - ρ)) + 1 := by
        have := div_le_div_of_nonneg_left (zero_le_two (α := ℝ)) (mul_pos hpos hpos)
          (mul_le_mul hp hq hpos.le (norm_nonneg _))
        linarith
    _ = 1 + 2 / ((1 - ρ) * (1 - ρ)) := by ring

variable {W : Angle} {T : ℝ≥0}

theorem diskSol_continuousOn {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y) :
    ContinuousOn y (Icc 0 (T : ℝ)) :=
  fun u hu => (h.2.2 u hu).continuousWithinAt

theorem diskSol_bound {z₁ z₂ : ℂ} {y₁ y₂ : ℝ → ℂ} (h₁ : DiskSol W T z₁ y₁)
    (h₂ : DiskSol W T z₂ y₂) :
    ∃ ρ < 1, ∀ u ∈ Icc (0 : ℝ) T, ‖y₁ u‖ ≤ ρ ∧ ‖y₂ u‖ ≤ ρ := by
  obtain ⟨u₁, hu₁, hmax₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 T.coe_nonneg⟩
    (ContinuousOn.norm (diskSol_continuousOn h₁))
  obtain ⟨u₂, hu₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 T.coe_nonneg⟩
    (ContinuousOn.norm (diskSol_continuousOn h₂))
  have h1 : y₁ u₁ ∈ Metric.ball (0 : ℂ) 1 := h₁.2.1 hu₁
  have h2 : y₂ u₂ ∈ Metric.ball (0 : ℂ) 1 := h₂.2.1 hu₂
  refine ⟨max ‖y₁ u₁‖ ‖y₂ u₂‖, max_lt (mem_ball_zero_iff.1 h1) (mem_ball_zero_iff.1 h2),
    fun u hu => ⟨le_trans (hmax₁ hu) (le_max_left _ _), le_trans (hmax₂ hu) (le_max_right _ _)⟩⟩

/-- The radial field at time `r`. -/
def radField (W : Angle) (r : ℝ) (ζ : ℂ) : ℂ := ζ * radQ (ζ * cis (-W r.toNNReal))

theorem diskSol_hasDerivWithinAt_Ici {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y) :
    ∀ r ∈ Ico (0 : ℝ) T, HasDerivWithinAt y (radField W r (y r)) (Ici r) r :=
  fun r hr => (h.2.2 r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem hr)

/-- Forward uniqueness. -/
theorem diskSol_unique {z : ℂ} {y₁ y₂ : ℝ → ℂ} (h₁ : DiskSol W T z y₁)
    (h₂ : DiskSol W T z y₂) : EqOn y₁ y₂ (Icc 0 (T : ℝ)) := by
  obtain ⟨ρ, hρ, hb⟩ := diskSol_bound h₁ h₂
  intro u hu
  have := dist_le_of_trajectories_ODE_of_mem (v := radField W)
    (s := fun _ => closedBall (0 : ℂ) ρ)
    (fun r _ => radQ_field_lipschitz (cis (-W r.toNNReal)) (norm_cis _) hρ)
    (diskSol_continuousOn h₁) (diskSol_hasDerivWithinAt_Ici h₁)
    (fun r hr => mem_closedBall_zero_iff.2 (hb r (Ico_subset_Icc_self hr)).1)
    (diskSol_continuousOn h₂) (diskSol_hasDerivWithinAt_Ici h₂)
    (fun r hr => mem_closedBall_zero_iff.2 (hb r (Ico_subset_Icc_self hr)).2)
    (δ := 0) (by rw [h₁.1, h₂.1, dist_self]) u hu
  rw [zero_mul] at this
  exact dist_le_zero.1 this

/-- `radialMap` is the endpoint of any solution. -/
theorem radialMap_eq {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y) :
    radialMap W T z = y T :=
  diskSol_unique (Classical.epsilon_spec ⟨y, h⟩) h ⟨T.coe_nonneg, le_rfl⟩

/-- Backward uniqueness: solutions with the same endpoint coincide. -/
theorem diskSol_inj {z₁ z₂ : ℂ} {y₁ y₂ : ℝ → ℂ} (h₁ : DiskSol W T z₁ y₁)
    (h₂ : DiskSol W T z₂ y₂) (hT : y₁ T = y₂ T) : EqOn y₁ y₂ (Icc 0 (T : ℝ)) := by
  obtain ⟨ρ, hρ, hb⟩ := diskSol_bound h₁ h₂
  have hmaps : MapsTo (fun r : ℝ => (T : ℝ) - r) (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ)) :=
    fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  let v' : ℝ → ℂ → ℂ := fun r ζ => -radField W ((T : ℝ) - r) ζ
  have hlip : ∀ r, LipschitzOnWith (Real.toNNReal (1 + 2 / ((1 - ρ) * (1 - ρ))))
      (v' r) (closedBall 0 ρ) := by
    intro r
    have hl := radQ_field_lipschitz (cis (-W ((T : ℝ) - r).toNNReal)) (norm_cis _) hρ
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    show dist (-radField W ((T : ℝ) - r) a) (-radField W ((T : ℝ) - r) b) ≤ _
    rw [dist_neg_neg]
    exact hl.dist_le_mul a ha b hb
  have hder : ∀ {z : ℂ} {y : ℝ → ℂ}, DiskSol W T z y → ∀ r ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (y ∘ fun r : ℝ => (T : ℝ) - r) (v' r ((y ∘ fun r : ℝ => (T : ℝ) - r) r))
        (Ici r) r := by
    intro z y h r hr
    have hmem : (T : ℝ) - r ∈ Icc 0 (T : ℝ) := hmaps (Ico_subset_Icc_self hr)
    have hh : HasDerivWithinAt (fun r : ℝ => (T : ℝ) - r) (-1) (Icc 0 (T : ℝ)) r :=
      ((hasDerivAt_id r).const_sub (T : ℝ)).hasDerivWithinAt
    have := (h.2.2 _ hmem).scomp r hh hmaps
    refine (this.congr_deriv ?_).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)
    rw [neg_one_smul]
    rfl
  have hcont : ∀ {z : ℂ} {y : ℝ → ℂ}, DiskSol W T z y →
      ContinuousOn (y ∘ fun r : ℝ => (T : ℝ) - r) (Icc 0 (T : ℝ)) :=
    fun h => (diskSol_continuousOn h).comp (continuousOn_const.sub continuousOn_id) hmaps
  have key := dist_le_of_trajectories_ODE_of_mem (v := v')
    (s := fun _ => closedBall (0 : ℂ) ρ) (fun r _ => hlip r)
    (hcont h₁) (hder h₁)
    (fun r hr => mem_closedBall_zero_iff.2 (hb _ (hmaps (Ico_subset_Icc_self hr))).1)
    (hcont h₂) (hder h₂)
    (fun r hr => mem_closedBall_zero_iff.2 (hb _ (hmaps (Ico_subset_Icc_self hr))).2)
    (δ := 0) (by
      show dist (y₁ ((T : ℝ) - 0)) (y₂ ((T : ℝ) - 0)) ≤ 0
      rw [sub_zero, hT, dist_self])
  intro u hu
  have := key ((T : ℝ) - u) (hmaps hu)
  rw [zero_mul] at this
  have h3 := dist_le_zero.1 this
  simpa only [Function.comp, sub_sub_cancel] using h3

theorem radialMap_mem {z : ℂ} (hz : z ∈ radialDomain W T) : radialMap W T z ∈ D := by
  obtain ⟨y, hy⟩ := hz
  rw [radialMap_eq hy]
  exact hy.2.1 ⟨T.coe_nonneg, le_rfl⟩

/-- `radialInv` inverts `radialMap` on the radial domain. -/
theorem radialInv_radialMap {z : ℂ} (hz : z ∈ radialDomain W T) :
    radialInv W T (radialMap W T z) = z := by
  have hv := radialMap_mem hz
  obtain ⟨y, hy⟩ := hz
  obtain ⟨⟨y', hy'⟩, heq⟩ := Classical.epsilon_spec
    (p := fun z' => z' ∈ radialDomain W T ∧ radialMap W T z' = radialMap W T z)
    ⟨z, ⟨y, hy⟩, rfl⟩
  unfold radialInv
  dsimp only
  rw [if_pos hv]
  have h1 := radialMap_eq hy'
  have h2 := radialMap_eq hy
  have := diskSol_inj hy' hy (by rw [← h1, ← h2, heq]) (left_mem_Icc.2 T.coe_nonneg)
  rw [← hy'.1, ← hy.1]
  exact this

/-! ### Backward existence

Every point of the disk is the time-`T` image of a solution, for a
continuous driver. Forward in time the modulus is nondecreasing, so the
backward flow stays in the closed disk of the endpoint's modulus, and
short Picard–Lindelöf steps glue. -/

section Backward

open ODE

/-- Picard–Lindelöf, keeping the containment of the solution in the ball. -/
theorem pl_exists_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : E} {a r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧ (∀ t, α t ∈ closedBall x₀ a) ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t := by
  obtain ⟨α, hα⟩ := FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, by rw [FunSpace.compProj_val, ← hα, FunSpace.next_apply₀],
    fun t => α.compProj_mem_closedBall hf.mul_max_le, fun t ht => ?_⟩
  apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hf.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]

/-- A solution of the radial equation on `[a, b]` inside the disk. -/
def SolOn (W : Angle) (a b : ℝ) (y : ℝ → ℂ) : Prop :=
  ∀ r ∈ Icc a b, y r ∈ D ∧ HasDerivWithinAt y (radField W r (y r)) (Icc a b) r

theorem re_radQ_nonneg {ξ : ℂ} (h : ‖ξ‖ < 1) : 0 ≤ (radQ ξ).re := by
  unfold radQ
  rw [Complex.div_re, ← add_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  have h2 : ξ.re * ξ.re + ξ.im * ξ.im < 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    nlinarith [norm_nonneg ξ]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im]
  nlinarith

theorem inner_radField_nonneg (W : Angle) (r : ℝ) {ζ : ℂ} (h : ‖ζ‖ < 1) :
    0 ≤ inner ℝ ζ (radField W r ζ) := by
  rw [Complex.inner]
  unfold radField
  rw [mul_right_comm, Complex.mul_conj, Complex.re_ofReal_mul]
  apply mul_nonneg (Complex.normSq_nonneg _)
  apply re_radQ_nonneg
  rw [norm_mul, norm_cis, mul_one]
  exact h

theorem SolOn.norm_mono {a b : ℝ} {y : ℝ → ℂ} (h : SolOn W a b y) :
    MonotoneOn (fun r => ‖y r‖) (Icc a b) := by
  have hsq : MonotoneOn (fun r => ‖y r‖ ^ 2) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun r hr => ((h r hr).2.continuousWithinAt.norm.pow 2))
    · intro r hr
      rw [interior_Icc] at hr ⊢
      exact ((h r (Ioo_subset_Icc_self hr)).2.norm_sq).mono Ioo_subset_Icc_self
    · intro r hr
      rw [interior_Icc] at hr
      have hD : y r ∈ Metric.ball (0 : ℂ) 1 := (h r (Ioo_subset_Icc_self hr)).1
      have := inner_radField_nonneg W r (mem_ball_zero_iff.1 hD)
      linarith
  intro p hp q hq hpq
  have := hsq hp hq hpq
  simp only at this ⊢
  nlinarith [norm_nonneg (y p), norm_nonneg (y q)]

theorem hasDerivWithinAt_glue {f g : ℝ → ℂ} {a m b x : ℝ} {v : ℂ} (hx : x ∈ Icc a b)
    (ham : a ≤ m) (hmb : m ≤ b)
    (hf : x ≤ m → HasDerivWithinAt f v (Icc a m) x)
    (hg : m ≤ x → HasDerivWithinAt g v (Icc m b) x) (hfg : f m = g m) :
    HasDerivWithinAt (fun r => if r ≤ m then f r else g r) v (Icc a b) x := by
  rcases lt_trichotomy x m with hxm | rfl | hxm
  · have h1 : Icc a m ∈ 𝓝[Icc a b] x :=
      mem_nhdsWithin.2 ⟨Iio m, isOpen_Iio, hxm, fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩⟩
    refine ((hf hxm.le).mono_of_mem_nhdsWithin h1).congr_of_eventuallyEq ?_ (if_pos hxm.le)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxm)] with y hy
    exact if_pos (le_of_lt hy)
  · have h1 : HasDerivWithinAt (fun r => if r ≤ x then f r else g r) v (Icc a x) x :=
      (hf le_rfl).congr (fun y hy => if_pos hy.2) (if_pos le_rfl)
    have h2 : HasDerivWithinAt (fun r => if r ≤ x then f r else g r) v (Icc x b) x :=
      (hg le_rfl).congr (fun y hy => by
        by_cases hyx : y ≤ x
        · have : y = x := le_antisymm hyx hy.1
          rw [if_pos hyx, this, hfg]
        · exact if_neg hyx) (by rw [if_pos le_rfl, hfg])
    have := h1.union h2
    rwa [Icc_union_Icc_eq_Icc ham hmb] at this
  · have h1 : Icc m b ∈ 𝓝[Icc a b] x :=
      mem_nhdsWithin.2 ⟨Ioi m, isOpen_Ioi, hxm, fun y hy => ⟨le_of_lt hy.1, hy.2.2⟩⟩
    refine ((hg hxm.le).mono_of_mem_nhdsWithin h1).congr_of_eventuallyEq ?_
      (if_neg (not_le.2 hxm))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hxm)] with y hy
    exact if_neg (not_le.2 hy)

theorem step_exists (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {ρ₀ : ℝ} (hρ1 : ρ₀ < 1) :
    ∃ h > 0, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ h → ∀ ζ : ℂ, ‖ζ‖ ≤ ρ₀ →
      ∃ y : ℝ → ℂ, y b = ζ ∧ SolOn W a b y := by
  obtain ⟨ρ₁, hρ₁e⟩ : ∃ ρ₁ : ℝ, ρ₁ = (1 + ρ₀) / 2 := ⟨_, rfl⟩
  obtain ⟨arad, harade⟩ : ∃ r : ℝ, r = (1 - ρ₀) / 2 := ⟨_, rfl⟩
  have hρ₁ : ρ₁ < 1 := by rw [hρ₁e]; linarith
  have harad : 0 < arad := by rw [harade]; linarith
  have hsum : ρ₀ + arad = ρ₁ := by rw [hρ₁e, harade]; ring
  obtain ⟨Lv, hLve⟩ : ∃ L : ℝ, L = 2 / (1 - ρ₁) := ⟨_, rfl⟩
  have hLv : 0 < Lv := by rw [hLve]; exact div_pos two_pos (by linarith)
  refine ⟨arad / Lv, div_pos harad hLv, ?_⟩
  intro a b ha hab hb hba ζ hζ
  have hsub : Icc a b ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc ha hb
  have hball : ∀ x ∈ closedBall ζ arad, ‖x‖ ≤ ρ₁ := fun x hx => by
    have := norm_sub_norm_le x ζ
    rw [mem_closedBall, dist_eq_norm] at hx
    linarith
  have hne : ∀ t : ℝ, ∀ x ∈ closedBall ζ arad, (1 : ℂ) - x * cis (-W t.toNNReal) ≠ 0 := by
    intro t x hx h
    have := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, norm_cis, mul_one] at this
    linarith [hball x hx]
  have hcis : ContinuousOn (fun t : ℝ => cis (-W t.toNNReal)) (Icc a b) := by
    unfold cis
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (hW.mono hsub).neg).mul continuousOn_const)
  have hPL : IsPicardLindelof (radField W) (tmin := a) (tmax := b) ⟨b, hab, le_rfl⟩ ζ
      ⟨arad, harad.le⟩ 0 ⟨Lv, hLv.le⟩ (Real.toNNReal (1 + 2 / ((1 - ρ₁) * (1 - ρ₁)))) :=
    { lipschitzOnWith := fun t _ =>
        (radQ_field_lipschitz (cis (-W t.toNNReal)) (norm_cis _) hρ₁).mono
          (fun x hx => mem_closedBall_zero_iff.2 (hball x hx))
      continuousOn := fun x hx => by
        show ContinuousOn (fun t : ℝ => x * ((1 + x * cis (-W t.toNNReal)) /
          (1 - x * cis (-W t.toNNReal)))) (Icc a b)
        exact continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul hcis)).div
          (continuousOn_const.sub (continuousOn_const.mul hcis)) (fun t _ => hne t x hx))
      norm_le := fun t _ x hx => by
        show ‖x * ((1 + x * cis (-W t.toNNReal)) / (1 - x * cis (-W t.toNNReal)))‖ ≤ Lv
        rw [norm_mul, norm_div]
        have h1 : ‖x‖ ≤ 1 := (hball x hx).trans hρ₁.le
        have h2 : ‖1 + x * cis (-W t.toNNReal)‖ ≤ 2 := by
          calc ‖1 + x * cis (-W t.toNNReal)‖ ≤ ‖(1 : ℂ)‖ + ‖x * cis (-W t.toNNReal)‖ :=
                norm_add_le _ _
            _ ≤ 2 := by rw [norm_one, norm_mul, norm_cis, mul_one]; linarith
        have h3 : 1 - ρ₁ ≤ ‖1 - x * cis (-W t.toNNReal)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (x * cis (-W t.toNNReal))
          rw [norm_one, norm_mul, norm_cis, mul_one] at this
          linarith [hball x hx]
        have hq := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 2) h2 (by linarith) h3
        rw [hLve]
        calc ‖x‖ * (‖1 + x * cis (-W t.toNNReal)‖ / ‖1 - x * cis (-W t.toNNReal)‖)
            ≤ 1 * (2 / (1 - ρ₁)) :=
              mul_le_mul h1 hq (div_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
          _ = 2 / (1 - ρ₁) := one_mul _
      mul_max_le := by
        show Lv * max (b - b) (b - a) ≤ arad - 0
        rw [sub_self, max_eq_right (by linarith : (0 : ℝ) ≤ b - a), sub_zero]
        calc Lv * (b - a) ≤ Lv * (arad / Lv) := mul_le_mul_of_nonneg_left hba hLv.le
          _ = arad := by field_simp }
  obtain ⟨α, hα0, hαball, hαder⟩ := pl_exists_mem hPL (mem_closedBall_self (NNReal.coe_nonneg _))
  refine ⟨α, hα0, fun r hr => ⟨?_, hαder r hr⟩⟩
  have := hball _ (hαball r)
  show α r ∈ Metric.ball (0 : ℂ) 1
  exact mem_ball_zero_iff.2 (by linarith)

theorem backward_exists (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {z : ℂ} (hz : z ∈ D) : ∃ y : ℝ → ℂ, y T = z ∧ SolOn W 0 T y := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 (show z ∈ Metric.ball (0 : ℂ) 1 from hz)
  obtain ⟨h, hh, hstep⟩ := step_exists hW hz'
  have hT := T.coe_nonneg
  have key : ∀ n : ℕ, ∃ y : ℝ → ℂ, y T = z ∧ SolOn W (max 0 ((T : ℝ) - n * h)) T y := by
    intro n
    induction n with
    | zero =>
      obtain ⟨y, hy0, hy⟩ := hstep T T hT le_rfl le_rfl (by simp; exact hh.le) z le_rfl
      have : max 0 ((T : ℝ) - ((0 : ℕ) : ℝ) * h) = T := by simp [hT]
      rw [this]
      exact ⟨y, hy0, hy⟩
    | succ n ih =>
      obtain ⟨y, hyT, hy⟩ := ih
      obtain ⟨m, hme⟩ : ∃ m : ℝ, m = max 0 ((T : ℝ) - n * h) := ⟨_, rfl⟩
      obtain ⟨a, hae⟩ : ∃ a : ℝ, a = max 0 ((T : ℝ) - ((n + 1 : ℕ) : ℝ) * h) := ⟨_, rfl⟩
      rw [← hme] at hy
      rw [← hae]
      have hcast : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have ha0 : 0 ≤ a := by rw [hae]; exact le_max_left _ _
      have ham : a ≤ m := by
        rw [hae, hme, hcast]
        exact max_le_max le_rfl (by nlinarith)
      have hmT : m ≤ T := by
        rw [hme]
        exact max_le hT (by nlinarith)
      have hmh : m - a ≤ h := by
        rw [hae, hme, hcast]
        rcases le_total ((T : ℝ) - (n + 1) * h) 0 with h1 | h1
        · rw [max_eq_left h1]
          have := max_le (by linarith : (0 : ℝ) ≤ h) (by nlinarith : (T : ℝ) - n * h ≤ h)
          linarith
        · rw [max_eq_right h1, max_eq_right (by nlinarith : (0 : ℝ) ≤ (T : ℝ) - n * h)]
          nlinarith
      have hnorm : ‖y m‖ ≤ ‖z‖ := by
        rw [← hyT]
        exact SolOn.norm_mono hy ⟨le_rfl, hmT⟩ ⟨hmT, le_rfl⟩ hmT
      obtain ⟨y₂, hy₂m, hy₂⟩ := hstep a m ha0 ham hmT hmh (y m) hnorm
      have hYy : ∀ r, m ≤ r → (if r ≤ m then y₂ r else y r) = y r := by
        intro r hr
        by_cases hrm : r ≤ m
        · rw [if_pos hrm, le_antisymm hrm hr, hy₂m]
        · exact if_neg hrm
      refine ⟨fun r => if r ≤ m then y₂ r else y r, ?_, ?_⟩
      · show (if (T : ℝ) ≤ m then y₂ T else y T) = z
        rw [hYy T hmT, hyT]
      · intro r hr
        refine ⟨?_, ?_⟩
        · by_cases hrm : r ≤ m
          · show (if r ≤ m then y₂ r else y r) ∈ D
            rw [if_pos hrm]
            exact (hy₂ r ⟨hr.1, hrm⟩).1
          · show (if r ≤ m then y₂ r else y r) ∈ D
            rw [if_neg hrm]
            exact (hy r ⟨(not_le.1 hrm).le, hr.2⟩).1
        · apply hasDerivWithinAt_glue hr ham hmT
          · intro hrm
            show HasDerivWithinAt y₂ (radField W r (if r ≤ m then y₂ r else y r)) (Icc a m) r
            rw [if_pos hrm]
            exact (hy₂ r ⟨hr.1, hrm⟩).2
          · intro hrm
            show HasDerivWithinAt y (radField W r (if r ≤ m then y₂ r else y r)) (Icc m T) r
            rw [hYy r hrm]
            exact (hy r ⟨hrm, hr.2⟩).2
          · rw [hy₂m]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (T : ℝ) / h ≤ n := ⟨⌈(T : ℝ) / h⌉₊, Nat.le_ceil _⟩
  obtain ⟨y, hyT, hy⟩ := key n
  have : max 0 ((T : ℝ) - n * h) = 0 := by
    apply max_eq_left
    rw [div_le_iff₀ hh] at hn
    linarith
  rw [this] at hy
  exact ⟨y, hyT, hy⟩

theorem diskSol_of_solOn {y : ℝ → ℂ} (h : SolOn W 0 T y) : DiskSol W T (y 0) y :=
  ⟨rfl, fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩

/-- On the disk, `radialInv` is a genuine preimage under `radialMap`. -/
theorem radialInv_spec (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {z : ℂ} (hz : z ∈ D) :
    radialInv W T z ∈ radialDomain W T ∧ radialMap W T (radialInv W T z) = z := by
  obtain ⟨y, hyT, hy⟩ := backward_exists hW hz
  have hd : DiskSol W T (y 0) y := diskSol_of_solOn hy
  have spec := Classical.epsilon_spec
    (p := fun z' => z' ∈ radialDomain W T ∧ radialMap W T z' = z)
    ⟨y 0, ⟨y, hd⟩, by rw [radialMap_eq hd, hyT]⟩
  unfold radialInv
  dsimp only
  rw [if_pos hz]
  exact spec

end Backward

end IGBlueprint.Lib
