import IGBlueprint.Lib.N79_1FedCrtTop

/-!
# `CopyRoot` of node 79.1: the sides of the turns

`clash`: two proper curves along one turn of the path have the same sides near the contact. `on_curve`: near a contact the points of the path are on the proper curve
along it. `all_turns`: only finitely many turns of the path come near a point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1FedCrt

open IGBlueprint IGBlueprint.Lib.N79_1Fed InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1RulBas (Along back near_sides off_down lift_line)
open IGBlueprint.Lib.N79_1RulSty (off_up)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N29_1 (ProperLine)

attribute [-instance] curveTopology

variable {A : Curve} {R : ℝ} {W : ℂ} {j k : ℤ} {t : ℝ}

theorem back_neg (ζ : ℂ) : back 0 (-Complex.I * ζ) = ζ := by
  unfold back; push_cast; linear_combination (-ζ) * Complex.I_mul_I

theorem pull {w : ℂ} {Q : ℂ → Prop} (h : ∀ᶠ z in 𝓝 w, Q z) : ∀ᶠ ζ in 𝓝 (back 0 w), Q (-Complex.I * ζ) := by
  have h1 : Continuous fun ζ : ℂ => -Complex.I * ζ := by fun_prop
  have h2 := h1.tendsto (back 0 w)
  have h3 : -Complex.I * back 0 w = w := by unfold back; push_cast; linear_combination (-w) * Complex.I_mul_I
  rw [h3] at h2
  exact h2.eventually h

/-- **Two proper curves along one line** have the same sides near the common point. -/
theorem clash {f : ℝ → ℂ} {γ γ' : ℝ≥0 → ℂ} {u₀ : ℝ} {ν ν' : ℝ → ℝ≥0} (hf : ProperLine f) (h : Along f γ u₀ 0 ν) (h' : Along f γ' u₀ 0 ν') :
    ∀ᶠ ζ in 𝓝 (back 0 (f u₀)), (ζ ∈ rightSide γ → ζ ∉ closedLeftSide γ') ∧ (ζ ∈ leftSide γ → ζ ∉ closedRightSide γ') := by
  obtain ⟨F, -, hl, hr, O, hO, hs⟩ := near_sides hf h
  have hs' : ∀ᶠ z in 𝓝 (f u₀), (0 < (F (back 0 z)).im ↔ z ∈ N29_1.upSet f) ∧ ((F (back 0 z)).im < 0 ↔ z ∈ N29_1.downSet f) := by
    filter_upwards [hO] with z hz using hs z hz
  filter_upwards [pull hs', pull (off_down hf h'), pull (off_up hf h')] with ζ m1 m2 m3
  rw [back_neg] at m1 m2 m3
  exact ⟨fun h1 h2 => m2 h2 (m1.2.1 (hr _ h1)), fun h1 h2 => m3 h2 (m1.1.1 (hl _ h1))⟩

/-- Near a contact the points of the path are on the proper curve along it. -/
theorem on_curve (g : Graph R A W) (hA : A.Simple) (ht : t ∈ Ioo (0:ℝ) 1) {γ : ℝ≥0 → ℂ} {ν : ℝ → ℝ≥0} (h : Along (deck (-j) ∘ ext A) γ t 0 ν) :
    ∀ᶠ ζ in 𝓝 (low A j t), N79_1FedPsd.lift j ζ ∈ A.run '' Icc 0 1 → ζ ∈ range γ := by
  obtain ⟨O, hO, -, hr⟩ := h.mono
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  filter_upwards [near_time hA ht' (lift_cont j) ((low_lift g ht').2 rfl) hO] with ζ m1
  rintro ⟨u, hu, e⟩
  have h1 := hr u (m1 u hu e)
  rw [← (low_lift g hu).1 e]
  exact ⟨_, h1.symm⟩

/-- **Only finitely many turns of the path come near a point.** -/
theorem all_turns (g : Graph R A W) {T : ℝ} (hT : T ≤ 1) {Q : ℂ → Prop} {z₀ : ℂ} (h : ∀ j : ℤ, ∀ᶠ ζ in 𝓝 z₀, N79_1FedPsd.lift j ζ ∈ A.run '' Icc 0 T → Q ζ) :
    ∀ᶠ ζ in 𝓝 z₀, ∀ j : ℤ, N79_1FedPsd.lift j ζ ∈ A.run '' Icc 0 T → Q ζ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (g.proper.cont.continuousOn (s := Icc (0:ℝ) 1))
  set C : ℝ := ‖z₀‖ + 1 + B with hC
  have hfin : {j : ℤ | |(j:ℝ)| ≤ C}.Finite := by
    refine (finite_Icc (-⌈C⌉) ⌈C⌉).subset fun j hj => ?_
    have h1 := abs_le.1 (show |(j:ℝ)| ≤ C from hj)
    have h2 := Int.le_ceil C
    constructor
    · have : (-⌈C⌉ : ℝ) ≤ j := by linarith
      exact_mod_cast this
    · have : (j : ℝ) ≤ ⌈C⌉ := by linarith
      exact_mod_cast this
  filter_upwards [(eventually_all_finite hfin).2 fun j _ => h j, ball_mem_nhds z₀ one_pos] with ζ m1 m2 j hj
  refine m1 j ?_ hj
  obtain ⟨u, hu, e⟩ := hj
  have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans hT⟩
  have h1 := (low_lift g hu1).1 e
  rw [low_eq] at h1
  have h2 : (((fullTurn * j : ℝ)) : ℂ) = ζ - Complex.I * ext A u := by rw [← h1]; ring
  have h3 : |fullTurn * (j:ℝ)| ≤ ‖ζ‖ + ‖ext A u‖ := by
    have h4 := norm_sub_le ζ (Complex.I * ext A u)
    rwa [← h2, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul] at h4
  have h5 : ‖ζ‖ ≤ ‖z₀‖ + 1 := by
    have h6 := norm_add_le (ζ - z₀) z₀
    rw [sub_add_cancel] at h6
    have := mem_ball_iff_norm.1 m2
    linarith
  have h7 : (1:ℝ) ≤ fullTurn := by have := Real.pi_gt_three; show (1:ℝ) ≤ 2 * π; linarith
  show |(j:ℝ)| ≤ C
  rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < fullTurn)] at h3
  have := hB u hu1
  nlinarith [abs_nonneg (j:ℝ)]

/-- A turn which does not reach the point has a positive distance. -/
theorem no_turn {T : ℝ} {z₀ : ℂ} (h : N79_1FedPsd.lift j z₀ ∉ A.run '' Icc 0 T) (Q : ℂ → Prop) :
    ∀ᶠ ζ in 𝓝 z₀, N79_1FedPsd.lift j ζ ∈ A.run '' Icc 0 T → Q ζ := by
  have hcl : IsClosed (A.run '' Icc 0 T) := (isCompact_Icc.image (N17_2Window.continuous_run A)).isClosed
  filter_upwards [(hcl.isOpen_compl.preimage (lift_cont j)).mem_nhds h] with ζ m1 m2 using absurd m2 m1

end IGBlueprint.Lib.N79_1FedCrt
