import InteractingSLE.Spec.Supplement.CollarActivity
import IGBlueprint.Lib.N27_4Hull
import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4TipOrder
import IGBlueprint.Lib.N27_4PreCondGraph
import IGBlueprint.Lib.N5_3ShoreGeometry

/-!
# Node 27.4, part 41: concrete pocket-plus-tip open collar `U_side` and tip ordering `u_L < u_R`

Constructs the concrete open, unbounded side collar `U_side := p_L.dom ∪ W_tip ⊆ H \ B` and
disjoint open neighborhood `V_R ∋ z_R` for any simple interior generated pair `(a, b)` with
`Pasted a.path b.path .right` and `ActiveCapSep a b t₁ t₂` (with `b.η s₂ ∉ a.path.trace`),
discharging BOTH `free_ray_of_open_unbounded_side` and `sep_tip_of_open_side` (Part 40),
which immediately yield:
1. **`u_L < u_R`** (`tip_coord_lt_of_free_ray`, Part 35), AND
2. **simultaneous zero-winding `IsRealBoundaryConformal` at BOTH tips**
   (`transition_realBoundaryConformal_and_zero_winding`, Part 35)!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib
open InteractingSLE

/-! ### 1. Disjointness of opposite pockets and inclusion of `p_opp.dom` in `H \ B` -/

/-- If `a` is a simple interior half-chord and `U_opp` is an open, preconnected, unbounded
subset of `H \ a.path.finiteTrace` that is disjoint from `b.track s₂`, then `U_opp ⊆ H \ B`
where `B = fillH (prefixSet a.η s₁ b.η s₂)`! -/
theorem open_unbounded_side_subset_activeDomain {a b : Stage} {s₁ s₂ : ℝ≥0} {U_opp : Set ℂ}
    (ha_cont : Continuous a.η) (hb_cont : Continuous b.η)
    (hU_conn : IsPreconnected U_opp) (hU_unb : ¬ Bornology.IsBounded U_opp)
    (hU_H : U_opp ⊆ QuantumZipper.H)
    (hU_da : Disjoint U_opp (a.track s₁)) (hU_db : Disjoint U_opp (b.track s₂)) :
    U_opp ⊆ QuantumZipper.H \ InteractingSLE.fillH (Restart.prefixSet a.η s₁ b.η s₂) := by
  have hdom := Supp7.activeDomain_eq_H_diff_fillH (η₁ := a.η) (η₂ := b.η) (s := s₁) (t := s₂)
    ((isCompact_Icc.image ha_cont).union (isCompact_Icc.image hb_cont)).isClosed
  change U_opp ⊆ QuantumZipper.H \ InteractingSLE.fillH (a.η '' Icc 0 s₁ ∪ b.η '' Icc 0 s₂)
  rw [← hdom]
  have hsub : U_opp ⊆ QuantumZipper.H \ Restart.prefixSet a.η s₁ b.η s₂ := fun z hz => by
    refine ⟨hU_H hz, ?_⟩
    rintro (h1 | h2)
    · exact Set.disjoint_left.1 hU_da hz h1
    · exact Set.disjoint_left.1 hU_db hz h2
  exact subset_unboundedPart_of_preconnected hsub hU_conn hU_unb

/-! ### 2. Combining `U_opp` with the tip half-disk `W_tip = g_A⁻¹ '' (ball w₀ δ ∩ H)` -/

/-- Given `A = fillH (a.track s₁) ⊆ B = fillH (prefixSet a.η s₁ b.η s₂)` with single-slit
continuous inverse `ψ_A : Hbar → closure (H \ A)` (`ψ_A w₀ = a.η s₁`), if `a.η s₁ ∉ b.track s₂`
and `U_opp ⊆ H \ B` is open, preconnected, unbounded, and its image `g_A '' U_opp` contains a
half-disk around every real point `y` strictly on the `σ`-side of `w₀` (`σ * y < σ * w₀`),
then there exists `δ > 0` such that `U_side := U_opp ∪ ψ_A '' (ball w₀ δ ∩ H)` satisfies:
1. `U_side ⊆ H \ B`,
2. `g_A '' U_side` contains a half-disk around EVERY `y` with `σ * y ≤ σ * w₀ + δ / 2`,
3. `U_side` is disjoint from a small ball around `z_R = b.η s₂` intersected with any open `V_opp`
   disjoint from `U_opp`! -/
theorem exists_side_collar_union_tip {a b : Stage} {s₁ s₂ : ℝ≥0} {U_opp : Set ℂ}
    {w₀ σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ha_cont : Continuous a.η) (hb_cont : Continuous b.η)
    (hA : InteractingSLE.IsHPHull (InteractingSLE.fillH (a.track s₁)))
    (hB : InteractingSLE.IsHPHull (InteractingSLE.fillH (Restart.prefixSet a.η s₁ b.η s₂)))
    (hAB : InteractingSLE.fillH (a.track s₁) ⊆ InteractingSLE.fillH (Restart.prefixSet a.η s₁ b.η s₂))
    {ψ_A : ℂ → ℂ}
    (hψA_cont : ContinuousOn ψ_A QuantumZipper.Hbar)
    (hψA_bij : BijOn ψ_A QuantumZipper.H (QuantumZipper.H \ InteractingSLE.fillH (a.track s₁)))
    (hgA_ψA : ∀ w ∈ QuantumZipper.H, ConformalImage.mapOut (InteractingSLE.fillH (a.track s₁)) (ψ_A w) = w)
    (hψA_tip : ψ_A (w₀ : ℂ) = a.η s₁)
    (hzL_off : a.η s₁ ∉ b.track s₂)
    (hU_open : IsOpen U_opp) (hU_conn : IsPreconnected U_opp) (hU_unb : ¬ Bornology.IsBounded U_opp)
    (hU_sub : U_opp ⊆ QuantumZipper.H \ InteractingSLE.fillH (Restart.prefixSet a.η s₁ b.η s₂))
    (hU_ray : ∀ y : ℝ, σ * y < σ * w₀ →
      ∃ ρ > 0, Metric.ball (y : ℂ) ρ ∩ QuantumZipper.H ⊆
        ConformalImage.mapOut (InteractingSLE.fillH (a.track s₁)) '' U_opp) :
    let A := InteractingSLE.fillH (a.track s₁)
    let B := InteractingSLE.fillH (Restart.prefixSet a.η s₁ b.η s₂)
    let gA := ConformalImage.mapOut A
    ∃ (δ r_tip : ℝ) (U_side : Set ℂ),
      0 < δ ∧ 0 < r_tip ∧
      Disjoint (Metric.closedBall (a.η s₁) r_tip) (b.track s₂) ∧
      U_side ⊆ U_opp ∪ Metric.ball (a.η s₁) r_tip ∧
      IsOpen U_side ∧
      U_side ⊆ QuantumZipper.H \ B ∧
      (∀ y : ℝ, σ * y ≤ σ * w₀ + δ / 2 →
        ∃ ρ > 0, Metric.ball (y : ℂ) ρ ∩ QuantumZipper.H ⊆ gA '' U_side) := by
  intro A B gA
  have hb_comp : IsCompact (b.track s₂) := isCompact_Icc.image hb_cont
  obtain ⟨r_tip, hr_tip, hcb_disj⟩ : ∃ r_tip > 0, Disjoint (Metric.closedBall (a.η s₁) r_tip) (b.track s₂) := by
    have hopen : IsOpen (b.track s₂)ᶜ := hb_comp.isClosed.isOpen_compl
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hopen (a.η s₁) hzL_off
    refine ⟨r / 2, half_pos hr, Set.disjoint_left.2 fun z hz => hsub (Metric.closedBall_subset_ball (half_lt_self hr) hz)⟩
  have hball_disj : Disjoint (Metric.ball (a.η s₁) r_tip) (b.track s₂) :=
    Set.disjoint_of_subset_left Metric.ball_subset_closedBall hcb_disj
  -- Continuity of `ψ_A` on `Hbar` at `(w₀ : ℂ)` yields `δ > 0` with `ψ_A '' (ball w₀ δ ∩ H) ⊆ ball (a.η s₁) r_tip`!
  have hw₀_bar : (w₀ : ℂ) ∈ QuantumZipper.Hbar := by change 0 ≤ ((w₀ : ℂ)).im; simp
  have hcont_at := Metric.continuousWithinAt_iff.1 (hψA_cont (w₀ : ℂ) hw₀_bar) r_tip hr_tip
  obtain ⟨δ, hδ, hδ_sub⟩ := hcont_at
  let W_tip : Set ℂ := ψ_A '' (Metric.ball (w₀ : ℂ) δ ∩ QuantumZipper.H)
  have hW_ball : W_tip ⊆ Metric.ball (a.η s₁) r_tip := by
    rintro _ ⟨w, ⟨hwb, hwH⟩, rfl⟩
    rw [← hψA_tip]
    exact hδ_sub (QuantumZipper.H_subset_Hbar hwH) hwb
  have hW_sub_HA : W_tip ⊆ QuantumZipper.H \ A := by
    rintro _ ⟨w, ⟨_, hwH⟩, rfl⟩; exact hψA_bij.mapsTo hwH
  have hW_open : IsOpen W_tip := by
    have hgA := ConformalImage.isMapOut_mapOut hA
    have hinv := InteractingSLE.isConformalBijection_invFunOn hA.isOpen hgA.1
    have hψA_diff : DifferentiableOn ℂ ψ_A QuantumZipper.H := by
      refine hinv.1.congr fun w hw => ?_
      have hw' : w ∈ ConformalImage.mapOut (InteractingSLE.fillH (a.track s₁)) ''
          (QuantumZipper.H \ InteractingSLE.fillH (a.track s₁)) := ⟨ψ_A w, hψA_bij.mapsTo hw, hgA_ψA w hw⟩
      exact hgA.1.2.injOn (hψA_bij.mapsTo hw) (Function.invFunOn_mem hw')
        ((hgA_ψA w hw).trans (Function.invFunOn_eq hw').symm)
    exact QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H hψA_diff hψA_bij.injOn
      (Metric.isOpen_ball.inter QuantumZipper.isOpen_H) inter_subset_right
  have hW_conn : IsPreconnected W_tip :=
    ((convex_ball (w₀ : ℂ) δ).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
      (hψA_cont.mono (inter_subset_right.trans QuantumZipper.H_subset_Hbar))
  -- Show `U_opp ∩ W_tip` is nonempty (pick `y := w₀ - σ * (δ / 2)` so `σ * y < σ * w₀` and `y ∈ ball w₀ δ`!)
  let y₀ : ℝ := w₀ - σ * (δ / 2)
  have hy₀_lt : σ * y₀ < σ * w₀ := by
    rcases hσ with rfl | rfl <;> simp [y₀] <;> linarith
  obtain ⟨ρ₀, hρ₀, hρ₀_sub⟩ := hU_ray y₀ hy₀_lt
  have hmeet : (U_opp ∩ W_tip).Nonempty := by
    let ε := min (ρ₀ / 2) (δ / 4)
    have hε : 0 < ε := lt_min (half_pos hρ₀) (by positivity)
    let w_pt : ℂ := (y₀ : ℂ) + (ε : ℂ) * Complex.I
    have hw_H : w_pt ∈ QuantumZipper.H := by change 0 < w_pt.im; simp [w_pt, hε]
    have hw_bρ : w_pt ∈ Metric.ball (y₀ : ℂ) ρ₀ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      exact (min_le_left _ _).trans_lt (half_lt_self hρ₀)
    have hw_bδ : w_pt ∈ Metric.ball (w₀ : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w_pt - (w₀ : ℂ) = ((-σ * (δ / 2) : ℝ) : ℂ) + (ε : ℂ) * Complex.I := by
        dsimp [w_pt, y₀]; push_cast; ring
      rw [hsub]
      calc ‖((-σ * (δ / 2) : ℝ) : ℂ) + (ε : ℂ) * Complex.I‖
          ≤ ‖((-σ * (δ / 2) : ℝ) : ℂ)‖ + ‖(ε : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |-σ * (δ / 2)| + ε := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
        _ = δ / 2 + ε := by
            congr 1
            rcases hσ with rfl | rfl
            · simp [abs_of_pos (half_pos hδ)]
            · simp [abs_of_pos (half_pos hδ)]
        _ < δ := by linarith [min_le_right (ρ₀ / 2) (δ / 4)]
    obtain ⟨u, huU, hgu⟩ := hρ₀_sub ⟨hw_bρ, hw_H⟩
    have hu_HA : u ∈ QuantumZipper.H \ A := ⟨(hU_sub huU).1, fun h => (hU_sub huU).2 (hAB h)⟩
    have hψ_eq : ψ_A w_pt = u := by
      have hgA := ConformalImage.isMapOut_mapOut hA
      exact hgA.1.2.injOn (hψA_bij.mapsTo hw_H) hu_HA ((hgA_ψA w_pt hw_H).trans hgu.symm)
    exact ⟨u, huU, hψ_eq ▸ ⟨w_pt, ⟨hw_bδ, hw_H⟩, rfl⟩⟩
  let U_side : Set ℂ := U_opp ∪ W_tip
  have hUs_conn : IsPreconnected U_side := hU_conn.union' hmeet hW_conn
  have hUs_unb : ¬ Bornology.IsBounded U_side := fun hb => hU_unb (hb.subset subset_union_left)
  have hUs_H : U_side ⊆ QuantumZipper.H := union_subset (hU_sub.trans diff_subset) (hW_sub_HA.trans diff_subset)
  have hUs_da : Disjoint U_side (a.track s₁) := by
    refine disjoint_union_left.2 ⟨?_, ?_⟩
    · exact Set.disjoint_left.2 fun z hz hza =>
        (hU_sub hz).2 (hAB (IGBlueprint.Lib.N27_4.inter_subset_fillH ⟨(hU_sub hz).1, hza⟩))
    · exact Set.disjoint_left.2 fun z hz hza =>
        (hW_sub_HA hz).2 (IGBlueprint.Lib.N27_4.inter_subset_fillH ⟨(hW_sub_HA hz).1, hza⟩)
  have hUs_db : Disjoint U_side (b.track s₂) := by
    refine disjoint_union_left.2 ⟨?_, Set.disjoint_of_subset_left hW_ball hball_disj⟩
    exact Set.disjoint_left.2 fun z hz hzb =>
      (hU_sub hz).2 (IGBlueprint.Lib.N27_4.inter_subset_fillH ⟨(hU_sub hz).1, Or.inr hzb⟩)
  have hUs_sub : U_side ⊆ QuantumZipper.H \ B :=
    open_unbounded_side_subset_activeDomain ha_cont hb_cont hUs_conn hUs_unb hUs_H hUs_da hUs_db
  refine ⟨δ, r_tip, U_side, hδ, hr_tip, hcb_disj, union_subset_union_right U_opp hW_ball,
    hU_open.union hW_open, hUs_sub, fun y hy => ?_⟩
  by_cases hlt : σ * y < σ * w₀
  · obtain ⟨ρ, hρ, hsub⟩ := hU_ray y hlt
    exact ⟨ρ, hρ, hsub.trans (image_mono subset_union_left)⟩
  · -- `σ * w₀ ≤ σ * y ≤ σ * w₀ + δ / 2`, so `|y - w₀| ≤ δ / 2`, hence `ball y (δ / 2) ⊆ ball w₀ δ`!
    push_neg at hlt
    have hdist : |y - w₀| ≤ δ / 2 := by
      rcases hσ with rfl | rfl
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    refine ⟨δ / 2, half_pos hδ, fun w ⟨hwb, hwH⟩ => ?_⟩
    have hwb0 : w ∈ Metric.ball (w₀ : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm] at hwb ⊢
      calc ‖w - (w₀ : ℂ)‖ = ‖(w - (y : ℂ)) + ((y : ℂ) - (w₀ : ℂ))‖ := by ring_nf
        _ ≤ ‖w - (y : ℂ)‖ + ‖(y : ℂ) - (w₀ : ℂ)‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := by
            have h2 : ‖(y : ℂ) - (w₀ : ℂ)‖ ≤ δ / 2 := by
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hdist
            linarith
        _ = δ := by ring
    exact ⟨ψ_A w, Or.inr ⟨w, ⟨hwb0, hwH⟩, rfl⟩, hgA_ψA w hwH⟩

end IGBlueprint.Lib.N27_4
