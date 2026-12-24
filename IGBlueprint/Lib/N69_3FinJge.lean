import IGBlueprint.Lib.N69_3FinJfb
import IGBlueprint.Lib.N42_1FinWorks
import IGBlueprint.Lib.N62_6FinQRd
import IGBlueprint.Lib.N44_2FinVlr

/-!
# Node 69.3, `JunctStep`: the chart of a stage near infinity

`farC_of`: the chart of a stage of a run is a chart near infinity (`FarC`). `stage_far`: with the field of the stage. `FarC.mir`: the mirrored chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate FarTame)
open IGBlueprint.Lib.N42_1Fin (Geo Path)
open IGBlueprint.Lib.N43_3Fin (flip)
open QuantumZipper (Hbar)

variable {C : SphereMap} {f : ℂ → ℂ} {θ : ℂ → ℝ} {q : Curve} {R : ℝ}

/-- The far part of the upper half-plane is connected. -/
theorem far_conn (M : ℝ) (hM : 0 < M) : IsPreconnected {z : ℂ | z ∈ H ∧ M < ‖z‖} := by
  have h1 : IsPreconnected (H ∩ ball (0:ℂ) M⁻¹) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have h2 := h1.image (fun z : ℂ => -z⁻¹) (ContinuousOn.neg (continuousOn_inv₀.mono fun z hz h0 => by
    have : 0 < z.im := hz.1
    rw [h0] at this; exact lt_irrefl _ this))
  convert h2 using 1
  ext z
  constructor
  · rintro ⟨h3, h4⟩
    refine ⟨-z⁻¹, ⟨N67_1Fin.inv_up h3, ?_⟩, by simp⟩
    rw [mem_ball_zero_iff, norm_neg, norm_inv]; exact inv_strictAnti₀ hM h4
  · rintro ⟨w, ⟨h3, h4⟩, rfl⟩
    refine ⟨N67_1Fin.inv_up h3, ?_⟩
    rw [mem_ball_zero_iff] at h4
    have h5 : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => by
      have : 0 < w.im := h3
      rw [h0] at this; exact lt_irrefl _ this
    show M < ‖-w⁻¹‖
    rw [norm_neg, norm_inv]; exact (lt_inv_comm₀ h5 hM).1 h4

/-- **The chart of a stage near infinity.** -/
theorem farC_of (hG : Geo C q) (heq : ∀ z ∈ Hbar, C (pt z) = pt (f z)) (hp : Plate f θ) (ht : ∀ e, FarTame e f θ) : FarC C f θ := by
  have hqc : IsCompact q.trace := (N9_8.isClosed_trace q).isCompact
  -- the trace is bounded
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, B < ‖z‖ → pt z ∉ q.trace := by
    have h1 : q.traceᶜ ∈ 𝓝 pole := (N9_8.isClosed_trace q).isOpen_compl.mem_nhds hG.fin
    obtain ⟨K, ⟨hK1, hK2⟩, hK3⟩ := (OnePoint.hasBasis_nhds_infty (X := ℂ)).mem_iff.1 h1
    obtain ⟨B, hB⟩ := hK2.isBounded.exists_norm_le
    refine ⟨max B 1, lt_max_of_lt_right one_pos, fun z hz h => ?_⟩
    refine hK3 (Or.inl ⟨z, fun h2 => ?_, rfl⟩) h
    exact absurd (hB z h2) (not_le.2 ((le_max_left _ _).trans_lt hz))
  -- far points have far images
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ Hbar, R ≤ ‖z‖ → B < ‖f z‖ := by
    have h1 := hp.far.eventually (eventually_gt_atTop B)
    rw [eventually_inf_principal] at h1
    obtain ⟨R, hR⟩ := (hasBasis_cobounded_norm.eventually_iff).1 h1
    exact ⟨max R 1, lt_max_of_lt_right one_pos, fun z hz h => hR.2 (show R ≤ ‖z‖ from (le_max_left _ _).trans h) hz⟩
  have hvis : ∀ s : Side, ∀ v : ℝ, R ≤ s.sign * v → v ∈ s.ray ∧ C (realPt v) ∉ q.trace := fun s v hv => by
    have h1 : v ∈ s.ray := lt_of_lt_of_le hR0 hv
    have h2 : (v:ℂ) ∈ Hbar := by show 0 ≤ (v:ℂ).im; simp
    refine ⟨h1, ?_⟩
    rw [show C (realPt v) = pt (f v) from heq _ h2]
    refine hB _ (hR _ h2 ?_)
    rw [Complex.norm_real]
    refine hv.trans ((le_abs_self _).trans_eq ?_)
    rw [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul]; rfl
  refine ⟨hG.cont, hG.inf, heq, hp, ht, ⟨R, hR0, hG.inj_seen.mono ?_, fun s v hv => ?_⟩, ?_⟩
  · rintro p (h | ⟨z, hz, rfl, h1⟩)
    · exact Or.inr (Or.inl h)
    · rcases (show 0 ≤ z.im from hz).eq_or_lt with h2 | h2
      · have h7 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [← h2]; simp)
        have h8 : ‖z‖ = |z.re| := by rw [h7, Complex.norm_real]; simp
        obtain ⟨s, hs⟩ : ∃ s : Side, R ≤ s.sign * z.re := by
          rcases le_total 0 z.re with h9 | h9
          · exact ⟨.right, by rw [h8, abs_of_nonneg h9] at h1; show R ≤ (1:ℝ) * _; rwa [one_mul]⟩
          · exact ⟨.left, by rw [h8, abs_of_nonpos h9] at h1; show R ≤ (-1:ℝ) * _; rwa [neg_one_mul]⟩
        obtain ⟨h3, h4⟩ := hvis s _ hs
        have h5 : pt z = realPt z.re := congrArg pt h7
        exact Or.inr (Or.inr (Or.inr ⟨s, z.re, h3, h5, by rw [h5]; exact h4⟩))
      · exact Or.inl ⟨z, h2, rfl⟩
  · obtain ⟨h1, h2⟩ := hvis s v hv
    obtain ⟨y, hy, h3⟩ := (hG.bd s v h1).resolve_left h2
    exact ⟨y, hy, h3.symm⟩
  · -- far points are images
    have hcl : IsClosed (C '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn hG.cont).isClosed
    have hop : IsOpen (f '' H) := by
      rcases (hp.hol.analyticOnNhd QuantumZipper.isOpen_H).is_constant_or_isOpen (convex_halfSpace_im_gt 0).isPreconnected with ⟨w, hw⟩ | h
      · exfalso
        have h1 : Complex.I ∈ H := by show 0 < Complex.I.im; simp
        have h2 : 2 * Complex.I ∈ H := by show 0 < (2 * Complex.I).im; simp
        have h3 := hp.inj h1 h2 ((hw _ h1).trans (hw _ h2).symm)
        have h4 := congrArg Complex.im h3
        simp at h4
      · exact h _ subset_rfl QuantumZipper.isOpen_H
    have hint : ∀ z ∈ H, B < ‖z‖ → ∃ w ∈ H, f w = z := by
      have hne : ({z : ℂ | z ∈ H ∧ B < ‖z‖} ∩ f '' H).Nonempty := by
        have h2 : ((R:ℂ) * Complex.I) ∈ H := by show 0 < ((R:ℂ) * Complex.I).im; simpa using hR0
        refine ⟨f (R * Complex.I), ⟨hp.up h2, hR _ (le_of_lt (show 0 < ((R:ℂ) * Complex.I).im from h2)) ?_⟩, _, h2, rfl⟩
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact le_abs_self _
      have hsub : {z : ℂ | z ∈ H ∧ B < ‖z‖} ⊆ f '' H := by
        refine (far_conn B hB0).subset_of_closure_inter_subset hop hne ?_
        rintro z ⟨h1, h2, h3⟩
        have h4 : pt z ∈ C '' closure half := by
          refine hcl.closure_subset_iff.2 ?_ (image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, h1, rfl⟩ : pt z ∈ closure (pt '' (f '' H)))
          rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨pt w, subset_closure ⟨w, hw, rfl⟩, heq w (le_of_lt (show 0 < w.im from hw))⟩
        obtain ⟨p, hp1, hp2⟩ := h4
        rcases N7_3Fin.closed_cases hp1 with ⟨w, hw, rfl⟩ | rfl | ⟨x, rfl⟩
        · exact ⟨w, hw, OnePoint.coe_injective ((heq w (le_of_lt (show 0 < w.im from hw))).symm.trans hp2)⟩
        · rw [hG.inf] at hp2; exact absurd hp2.symm (OnePoint.coe_ne_infty _)
        · exfalso
          have h5 : pt z ∉ q.trace := hB z h3
          by_cases hx : x = 0
          · subst hx
            rw [show realPt 0 = pt 0 from rfl, hG.tip] at hp2
            exact h5 (hp2 ▸ N7_3Fin.finish_mem q)
          · obtain ⟨s, hs⟩ := N19_2.exists_side hx
            rcases hG.bd s x hs with h6 | ⟨y, -, h6⟩
            · exact h5 (hp2 ▸ h6)
            · exact N7_3Fin.realPt_not_half y (by rw [← h6, hp2]; exact ⟨z, h2, rfl⟩)
      exact fun z hz h => hsub ⟨hz, h⟩
    refine ⟨B, fun z hz h => ?_⟩
    have h1 : pt z ∈ closure (pt '' {z : ℂ | z ∈ H ∧ B < ‖z‖}) := by
      refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, ?_, rfl⟩
      have h2 : z ∈ closure H := by show z ∈ closure QuantumZipper.H; rw [N27_4Fin.closure_upper]; exact hz
      have h3 := (isOpen_lt continuous_const continuous_norm).closure_inter (s := H) (t := {z : ℂ | B < ‖z‖}) ⟨h2, h⟩
      exact h3
    refine hcl.closure_subset_iff.2 ?_ h1
    rintro _ ⟨w, ⟨hw, h2⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hint w hw h2
    exact ⟨pt x, subset_closure ⟨x, hx, rfl⟩, heq x (le_of_lt (show 0 < x.im from hx))⟩

end IGBlueprint.Lib.N69_3Fin
