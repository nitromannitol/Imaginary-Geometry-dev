import IGBlueprint.Lib.N30_1FinKoebeDefs
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
# Cauchy integrals over the image of a circle and Cauchy's theorem inside one ring

`CT b h s z = ∮ h ζ / (b ζ - z)` over `|ζ| = s`. It is holomorphic off the curve and vanishes at
infinity (`ct_diff`, `ct_zero`); the difference of two radii at a point of the ring between them is
the residue (`ct_jump`). Gluing the two integrals of `goalInner` gives an entire function which
vanishes at infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

/-- The Cauchy integral of `h` over the image under `b` of the circle of radius `s`. -/
def CT (b h : ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ := ∮ ζ in C(0, s), h ζ / (b ζ - z)

theorem isOpen_ann (a b : ℝ) : IsOpen (Ann a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem sphere_sub_ann {q s : ℝ} (h1 : 1 < s) (h2 : s < q) : sphere (0 : ℂ) s ⊆ Ann 1 q := by
  intro ζ hζ
  rw [mem_sphere_zero_iff_norm] at hζ
  exact ⟨by rw [hζ]; exact h1, by rw [hζ]; exact h2⟩

theorem ct_diff {b h : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (hb : ContinuousOn b (sphere 0 s))
    (hh : ContinuousOn h (sphere 0 s)) {z : ℂ} (hz : z ∉ b '' sphere 0 s) :
    DifferentiableAt ℂ (CT b h s) z := by
  have hK : IsCompact (b '' sphere (0 : ℂ) s) := (isCompact_sphere _ _).image_of_continuousOn hb
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl z hz
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) s).exists_bound_of_continuousOn hh
  have hm : ∀ θ, circleMap 0 s θ ∈ sphere (0 : ℂ) s := fun θ => circleMap_mem_sphere _ hs.le θ
  have hlow : ∀ x ∈ ball z (e / 2), ∀ θ, e / 2 ≤ ‖b (circleMap 0 s θ) - x‖ := by
    intro x hx θ
    by_contra hc
    push Not at hc
    refine hball (a := b (circleMap 0 s θ)) ?_ ⟨_, hm θ, rfl⟩
    rw [mem_ball] at hx ⊢
    calc dist (b (circleMap 0 s θ)) z ≤ dist (b (circleMap 0 s θ)) x + dist x z :=
          dist_triangle _ _ _
      _ < e / 2 + e / 2 := by rw [dist_eq_norm]; exact add_lt_add hc hx
      _ = e := by ring
  have hne : ∀ x ∈ ball z (e / 2), ∀ θ, b (circleMap 0 s θ) - x ≠ 0 := fun x hx θ h0 => by
    have := hlow x hx θ
    rw [h0, norm_zero] at this
    linarith
  have cb : Continuous fun θ => b (circleMap 0 s θ) := hb.comp_continuous (continuous_circleMap _ _) hm
  have ch : Continuous fun θ => h (circleMap 0 s θ) := hh.comp_continuous (continuous_circleMap _ _) hm
  have cd : Continuous fun θ => deriv (circleMap 0 s) θ := by
    simp only [deriv_circleMap]
    exact (continuous_circleMap _ _).mul continuous_const
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := MeasureTheory.volume) (a := 0) (b := 2 * π) (x₀ := z)
    (F := fun x θ => deriv (circleMap 0 s) θ • (h (circleMap 0 s θ) / (b (circleMap 0 s θ) - x)))
    (F' := fun x θ => deriv (circleMap 0 s) θ •
      (h (circleMap 0 s θ) / (b (circleMap 0 s θ) - x) ^ 2))
    (bound := fun _ => s * (M / (e / 2) ^ 2)) (ball_mem_nhds z (half_pos he)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2.differentiableAt
  · filter_upwards [ball_mem_nhds z (half_pos he)] with x hx
    exact (cd.smul (ch.div (cb.sub continuous_const) (hne x hx))).aestronglyMeasurable
  · exact (cd.smul (ch.div (cb.sub continuous_const)
      (hne z (mem_ball_self (half_pos he))))).intervalIntegrable _ _
  · exact (cd.smul (ch.div ((cb.sub continuous_const).pow 2) fun θ =>
      pow_ne_zero 2 (hne z (mem_ball_self (half_pos he)) θ))).aestronglyMeasurable
  · refine Eventually.of_forall fun θ _ x hx => ?_
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hm θ))
    rw [norm_smul, norm_div, norm_pow, deriv_circleMap, norm_mul, norm_I, mul_one,
      norm_circleMap_zero, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ hM0 (hM _ (hm θ)) (by positivity)
      (pow_le_pow_left₀ (half_pos he).le (hlow x hx θ) 2)) hs.le
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun θ _ x hx => ?_
    have h1 : HasDerivAt (fun x => b (circleMap 0 s θ) - x) (-1) x :=
      (hasDerivAt_id x).const_sub _
    have h2 := (h1.inv (hne x hx θ)).const_mul (h (circleMap 0 s θ))
    have h3 := h2.const_smul (deriv (circleMap 0 s) θ)
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [smul_eq_mul]; ring
    · exact Eventually.of_forall fun y => by simp [div_eq_mul_inv]

theorem ct_zero {b h : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (hb : ContinuousOn b (sphere 0 s))
    (hh : ContinuousOn h (sphere 0 s)) :
    Tendsto (CT b h s) (Bornology.cobounded ℂ) (𝓝 0) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) s).exists_bound_of_continuousOn hh
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) s).exists_bound_of_continuousOn hb
  have hM0 : 0 ≤ M := by
    refine (norm_nonneg _).trans (hM (s : ℂ) ?_)
    simp [abs_of_pos hs]
  have hlim : Tendsto (fun z : ℂ => 2 * π * s * (M / (‖z‖ - B))) (Bornology.cobounded ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => ‖z‖ - B) (Bornology.cobounded ℂ) atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop
    simpa using (h1.const_div_atTop M).const_mul (2 * π * s)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop B] with z hz
  refine circleIntegral.norm_integral_le_of_norm_le_const hs.le fun ζ hζ => ?_
  rw [norm_div]
  refine div_le_div₀ hM0 (hM ζ hζ) (sub_pos.2 hz) ?_
  rw [norm_sub_rev]
  exact (sub_le_sub_left (hB ζ hζ) _).trans (norm_sub_norm_le _ _)

/-- `z · CT b h s z → - ∮ h`. -/
theorem ct_mul {b h : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (hb : ContinuousOn b (sphere 0 s))
    (hh : ContinuousOn h (sphere 0 s)) :
    Tendsto (fun z => z * CT b h s z) (Bornology.cobounded ℂ) (𝓝 (-∮ ζ in C(0, s), h ζ)) := by
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) s).exists_bound_of_continuousOn hb
  have h1 := (ct_zero hs hb (h := fun ζ => h ζ * b ζ) (hh.mul hb)).sub_const (∮ ζ in C(0, s), h ζ)
  rw [zero_sub] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop B] with z hz
  have hne : ∀ ζ ∈ sphere (0 : ℂ) s, b ζ - z ≠ 0 := fun ζ hζ h0 => by
    rw [sub_eq_zero] at h0
    exact absurd (hB ζ hζ) (by rw [h0]; exact not_le.2 hz)
  have hc : ContinuousOn (fun ζ => b ζ - z) (sphere 0 s) := hb.sub continuousOn_const
  unfold CT
  have hci : CircleIntegrable (fun ζ => h ζ * b ζ / (b ζ - z)) 0 s :=
    ((hh.mul hb).div hc hne).circleIntegrable hs.le
  rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub hci
    (hh.circleIntegrable hs.le)]
  refine circleIntegral.integral_congr hs.le fun ζ hζ => ?_
  have := hne ζ hζ
  field_simp
  ring

theorem circle_indep {q s t : ℝ} {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (Ann 1 q)) (h1 : 1 < s)
    (h2 : s ≤ t) (h3 : t < q) : (∮ ζ in C(0, t), k ζ) = ∮ ζ in C(0, s), k ζ := by
  have hsub : closedBall (0 : ℂ) t \ ball 0 s ⊆ Ann 1 q := by
    rintro ζ ⟨ha, hb⟩
    rw [mem_closedBall_zero_iff] at ha
    rw [mem_ball_zero_iff, not_lt] at hb
    exact ⟨h1.trans_le hb, ha.trans_lt h3⟩
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable (by linarith) h2
    countable_empty (hk.continuousOn.mono hsub) fun z hz => ?_
  exact hk.differentiableAt ((isOpen_ann _ _).mem_nhds
    (hsub ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩))

/-- **The jump of the Cauchy integral** is the residue at the point of the ring. -/
theorem ct_jump {q s t : ℝ} {a g : ℂ → ℂ} (ha : DifferentiableOn ℂ a (Ann 1 q))
    (hi : InjOn a (Ann 1 q)) (hg : DifferentiableOn ℂ g (Ann 1 q)) (h1 : 1 < s) (h3 : t < q)
    {ξ : ℂ} (hξ : s < ‖ξ‖) (hξ' : ‖ξ‖ < t) :
    CT a (fun ζ => g ζ * deriv a ζ) t (a ξ) - CT a (fun ζ => g ζ * deriv a ζ) s (a ξ) =
      2 * π * I * g ξ := by
  have hU := isOpen_ann 1 q
  have hm : ξ ∈ Ann 1 q := ⟨h1.trans hξ, hξ'.trans h3⟩
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hst : s ≤ t := by linarith
  have hsl : DifferentiableOn ℂ (dslope a ξ) (Ann 1 q) :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hm)).2 ha
  have hsl0 : ∀ ζ ∈ Ann 1 q, dslope a ξ ζ ≠ 0 := by
    intro ζ hζ
    by_cases h : ζ = ξ
    · subst h
      rw [dslope_same]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn hU ha hi hζ
    · rw [dslope_of_ne _ h, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun e => h (hi hζ hm e)) (sub_ne_zero.2 h)
  set k : ℂ → ℂ := fun ζ => g ζ * deriv a ζ / dslope a ξ ζ with hk
  have hkd : DifferentiableOn ℂ k (Ann 1 q) := (hg.mul (ha.deriv hU)).div hsl hsl0
  have hkξ : k ξ = g ξ := by
    simp only [hk, dslope_same]
    exact mul_div_cancel_right₀ _ (QuantumZipper.CA.deriv_ne_zero_of_injOn hU ha hi hm)
  have hkd' : DifferentiableOn ℂ (dslope k ξ) (Ann 1 q) :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hm)).2 hkd
  have hsplit : ∀ r, 1 < r → r < q → r ≠ ‖ξ‖ → CT a (fun ζ => g ζ * deriv a ζ) r (a ξ) =
      (∮ ζ in C(0, r), dslope k ξ ζ) + g ξ * ∮ ζ in C(0, r), (ζ - ξ)⁻¹ := by
    intro r hr hr' hne
    have hr0 : 0 ≤ r := by linarith
    have hsub := sphere_sub_ann hr hr'
    have hn : ∀ ζ ∈ sphere (0 : ℂ) r, ζ ≠ ξ := by
      rintro ζ hζ rfl
      exact hne (mem_sphere_zero_iff_norm.1 hζ).symm
    have hci : ContinuousOn (fun ζ => (ζ - ξ)⁻¹) (sphere (0 : ℂ) r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => sub_ne_zero.2 (hn ζ hζ)
    have hci' : CircleIntegrable (fun ζ => g ξ * (ζ - ξ)⁻¹) 0 r :=
      (continuousOn_const.mul hci).circleIntegrable hr0
    unfold CT
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_add
      ((hkd'.continuousOn.mono hsub).circleIntegrable hr0) hci']
    refine circleIntegral.integral_congr hr0 fun ζ hζ => ?_
    have h0 : ζ - ξ ≠ 0 := sub_ne_zero.2 (hn ζ hζ)
    have h4 : a ζ - a ξ ≠ 0 := sub_ne_zero.2 fun e => hn ζ hζ (hi (hsub hζ) hm e)
    simp only [dslope_of_ne _ (hn ζ hζ), slope_def_field, hkξ]
    simp only [hk, dslope_of_ne _ (hn ζ hζ), slope_def_field]
    field_simp
    ring
  rw [hsplit t (by linarith) h3 hξ'.ne', hsplit s h1 (by linarith) hξ.ne,
    circle_indep hkd' h1 hst h3, circleIntegral.integral_sub_inv_of_mem_ball
      (by rwa [mem_ball_zero_iff])]
  have h0 : (∮ ζ in C(0, s), (ζ - ξ)⁻¹) = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hs0.le countable_empty
      ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => ?_) fun ζ hζ => ?_
    · refine sub_ne_zero.2 ?_
      rintro rfl
      exact absurd (mem_closedBall_zero_iff.1 hζ) (not_le.2 hξ)
    · refine (differentiableAt_id.sub_const ξ).inv (sub_ne_zero.2 ?_)
      rintro rfl
      exact absurd (mem_ball_zero_iff.1 hζ.1) (not_lt.2 hξ.le)
  rw [h0]
  ring

/-- An entire function with limit `0` at infinity vanishes. -/
theorem entire_zero {W : ℂ → ℂ} (hW : Differentiable ℂ W)
    (h0 : Tendsto W (Bornology.cobounded ℂ) (𝓝 0)) (z : ℂ) : W z = 0 := by
  refine hW.apply_eq_of_tendsto_cocompact z ?_
  rwa [← Metric.cobounded_eq_cocompact]

/-- The part of the ring outside `|ζ| = s`, together with the outside of the ring, is the
complement of the closed part. -/
theorem Ring.mem_or {K : Set ℂ} {s t : ℝ} {a : ℂ → ℂ} (h2 : s < t) (z : ℂ) :
    z ∉ K ∪ a '' {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s} ∨ z ∈ K ∪ a '' Ann 1 t := by
  by_cases h : z ∈ K ∪ a '' {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s}
  · right
    exact h.imp id fun ⟨ζ, hζ, e⟩ => ⟨ζ, ⟨hζ.1, hζ.2.trans_lt h2⟩, e⟩
  · exact Or.inl h

/-- The curve `|ζ| = s` lies in the closed part `s` of the ring and not in the open part. -/
theorem Ring.curve {K : Set ℂ} {q s : ℝ} {a : ℂ → ℂ} (hR : Ring K q a) (h1 : 1 < s) (h2 : s < q)
    {z : ℂ} (hz : z ∈ a '' sphere 0 s) :
    z ∈ K ∪ a '' {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s} ∧ z ∉ K ∪ a '' Ann 1 s := by
  obtain ⟨ζ, hζ, rfl⟩ := hz
  have hm := sphere_sub_ann h1 h2 hζ
  rw [mem_sphere_zero_iff_norm] at hζ
  refine ⟨Or.inr ⟨ζ, ⟨hm.1, hζ.le⟩, rfl⟩, ?_⟩
  rintro (h | ⟨η, hη, e⟩)
  · exact disjoint_left.1 hR.disj ⟨ζ, hm, rfl⟩ h
  · have := hR.inj ⟨hη.1, hη.2.trans h2⟩ hm e
    rw [this] at hη
    exact absurd hη.2 (by rw [hζ]; exact lt_irrefl _)

/-- A point of the open part `t` and outside the closed part `s` is `a ξ` with `s < |ξ| < t`. -/
theorem Ring.between {K : Set ℂ} {s t : ℝ} {a : ℂ → ℂ} {z : ℂ}
    (h1 : z ∉ K ∪ a '' {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s}) (h2 : z ∈ K ∪ a '' Ann 1 t) :
    ∃ ξ, s < ‖ξ‖ ∧ ‖ξ‖ < t ∧ a ξ = z ∧ 1 < ‖ξ‖ := by
  rcases h2 with h | ⟨ξ, hξ, e⟩
  · exact absurd (Or.inl h) h1
  · refine ⟨ξ, ?_, hξ.2, e, hξ.1⟩
    by_contra hc
    exact h1 (Or.inr ⟨ξ, ⟨hξ.1, not_lt.1 hc⟩, e⟩)

/-- **Cauchy's formula inside one ring**, on both sides of the curve. -/
theorem Ring.cauchy {K : Set ℂ} {q s t : ℝ} {a : ℂ → ℂ} (hR : Ring K q a) (h1 : 1 < s) (h2 : s < t)
    (h3 : t < q) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (K ∪ a '' Ann 1 q)) :
    (∀ z ∉ K ∪ a '' {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s}, CT a (fun ζ => F (a ζ) * deriv a ζ) s z = 0) ∧
    ∀ z ∈ K ∪ a '' Ann 1 t, CT a (fun ζ => F (a ζ) * deriv a ζ) t z = 2 * π * I * F z := by
  classical
  have hU := isOpen_ann 1 q
  have hFa : DifferentiableOn ℂ (fun ζ => F (a ζ)) (Ann 1 q) :=
    hF.comp hR.diff fun ζ hζ => Or.inr ⟨ζ, hζ, rfl⟩
  have hh : ContinuousOn (fun ζ => F (a ζ) * deriv a ζ) (Ann 1 q) :=
    (hFa.mul (hR.diff.deriv hU)).continuousOn
  have hs := sphere_sub_ann h1 (h2.trans h3)
  have ht := sphere_sub_ann (h1.trans h2) h3
  set P := CT a (fun ζ => F (a ζ) * deriv a ζ) s
  set Q := CT a (fun ζ => F (a ζ) * deriv a ζ) t
  set E := K ∪ a '' {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s}
  set O := K ∪ a '' Ann 1 t
  have hOo : IsOpen O := hR.opn t (h1.trans h2) h3.le
  have hEc : IsCompact E := hR.cpt s h1 (h2.trans h3)
  have hOq : O ⊆ K ∪ a '' Ann 1 q :=
    union_subset_union_right _ (image_mono fun ζ hζ => ⟨hζ.1, hζ.2.trans h3⟩)
  have hov : ∀ z ∉ E, z ∈ O → Q z - 2 * π * I * F z = P z := by
    intro z hz hz'
    obtain ⟨ξ, hξ, hξ', rfl, -⟩ := Ring.between hz hz'
    have := ct_jump hR.diff hR.inj hFa h1 h3 hξ hξ'
    simp only [P, Q]
    linear_combination this
  let W : ℂ → ℂ := fun z => if z ∈ O then Q z - 2 * π * I * F z else P z
  have hWO : ∀ z ∈ O, W z = Q z - 2 * π * I * F z := fun z hz => ite_eq_left hz
  have hWE : ∀ z ∉ E, W z = P z := fun z hz => by
    by_cases h : z ∈ O
    · rw [hWO z h, hov z hz h]
    · exact ite_eq_right h
  have hWd : Differentiable ℂ W := by
    intro z
    rcases Ring.mem_or (K := K) (a := a) h2 z with h | h
    · refine DifferentiableAt.congr_of_eventuallyEq (ct_diff (by linarith)
        (hR.diff.continuousOn.mono hs) (hh.mono hs) fun hc =>
          h (hR.curve h1 (h2.trans h3) hc).1) ?_
      filter_upwards [hEc.isClosed.isOpen_compl.mem_nhds h] with y hy using hWE y hy
    · refine DifferentiableAt.congr_of_eventuallyEq ((ct_diff (by linarith)
        (hR.diff.continuousOn.mono ht) (hh.mono ht) fun hc =>
          (hR.curve (h1.trans h2) h3 hc).2 h).sub
        ((hF.differentiableAt ?_).const_mul (2 * π * I))) ?_
      · exact mem_of_superset (hOo.mem_nhds h) hOq
      · filter_upwards [hOo.mem_nhds h] with y hy using hWO y hy
  have hW0 := entire_zero hWd ?_
  · exact ⟨fun z hz => (hWE z hz).symm.trans (hW0 z), fun z hz =>
      sub_eq_zero.1 ((hWO z hz).symm.trans (hW0 z))⟩
  · refine (ct_zero (by linarith) (hR.diff.continuousOn.mono hs) (hh.mono hs)).congr' ?_
    have hb : Eᶜ ∈ Bornology.cobounded ℂ := Bornology.isBounded_def.1 hEc.isBounded
    filter_upwards [hb] with z hz using (hWE z hz).symm

theorem goalInner : GoalInner := by
  intro K q a hq hR s h1 h2
  obtain ⟨t, h3, h4⟩ := exists_between h2
  obtain ⟨r, h5, h6⟩ := exists_between h1
  have h1F : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) (K ∪ a '' Ann 1 q) :=
    differentiableOn_const _
  refine ⟨fun F hF => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · -- apply Cauchy's formula to `F w * (w - a ξ)` at a point `a ξ` of the ring
    obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, ‖ξ‖ = (r : ℝ) := ⟨r, by simp; linarith⟩
    have hm : a ξ ∈ K ∪ a '' Ann 1 s := Or.inr ⟨ξ, ⟨by rwa [hξ], by rwa [hξ]⟩, rfl⟩
    have hF' : DifferentiableOn ℂ (fun w => F w * (w - a ξ)) (K ∪ a '' Ann 1 q) :=
      hF.mul (differentiableOn_id.sub_const (a ξ))
    have := (hR.cauchy h5 h6 h2 hF').2 (a ξ) hm
    rw [sub_self, mul_zero, mul_zero] at this
    refine Eq.trans ?_ this
    refine circleIntegral.integral_congr (by linarith) fun ζ hζ => ?_
    have h0 : a ζ - a ξ ≠ 0 := by
      intro e
      rw [sub_eq_zero] at e
      exact (hR.curve h1 h2 ⟨ζ, hζ, rfl⟩).2 (e ▸ hm)
    field_simp
  · have := (hR.cauchy h5 h6 h2 h1F).2 w (Or.inl hw)
    simpa [CT] using this
  · have := (hR.cauchy h1 h3 h4 h1F).1 w hw
    simpa [CT] using this

end IGBlueprint.Lib.N30_1FinKoebe
