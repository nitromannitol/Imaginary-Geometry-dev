import IGBlueprint.Lib.N27_4Hull
import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4TipOrder
import IGBlueprint.Lib.N27_4PreCondGraph
import IGBlueprint.Lib.N27_4SideCollar
import IGBlueprint.Lib.N27_4PocketRay
import IGBlueprint.Lib.N27_4SingleSlitHull
import IGBlueprint.Lib.N27_4SingleTipLimit
import IGBlueprint.Lib.N27_4BridgeCorridor

/-!
# Node 27.4, part 44: unified two-slit chain (`u_L < u_R` and simultaneous zero-winding at both tips)

Connects Parts 22, 28, 29, 34, 35, 40, 41, 42, 43 into a single sorry-free theorem
`twoSlit_order_and_zero_winding` proving simultaneously for ANY simple interior generated pair
`(S_L, S_R)` with `ActiveCapSep S_L S_R t_L t_R` and opposite unbounded side pockets `U_L, U_R`:
1. **`u_L < u_R`** (strict real tip order under `ConformalImage.mapOut (fillH (prefixSet S_L s_L S_R s_R))`),
2. **Simultaneous `R16.IsRealBoundaryConformal` + zero winding** for BOTH transitions
   `τ_L = g_L ∘ f₀ - w_L` (at `x_min = min g.x g.y`) AND `τ_R = g_R ∘ f₀ - w_R` (at `x_max = max g.x g.y`)
   using the **SAME** positive affine map `aff(u_L, u_R)` (`a_aff = (u_R - u_L) / (x_max - x_min) > 0`),
   `f₀ := ψ ∘ aff`, and `a₀ := -(canonDerivLog B ∘ f₀).im`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib
open InteractingSLE

/-- Helper: for any simple interior generated stage `a` with `a.life = ⊤`, the future tail
`a.η '' Ioi s₁` lies entirely inside `H \ fillH (a.track s₁)`. -/
theorem tail_subset_compl_fillH {a : Stage} {s₁ : ℝ≥0}
    (hga : a.generated) (hWa : Continuous a.W) (h0a : a.W 0 = 0) (hla : a.life = ⊤)
    (hsa : a.path.Simple) (hha : halfChord a.path) (hinta : MapsTo a.path.run (Ioo 0 1) half) :
    ∀ t : ℝ≥0, s₁ < t → a.η t ∈ QuantumZipper.H \ InteractingSLE.fillH (a.track s₁) := by
  have heta_inj := eta_injective_of_simple hga hWa h0a hla hsa
  have hcont : Continuous a.η := N2_5.continuous_eta_of_generated hga
  have hsub_off : a.η '' Ioi s₁ ⊆ QuantumZipper.H \ a.track s₁ := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨eta_mem_H_of_pos hga hWa h0a hla hsa hha hinta (zero_le.trans_lt ht), ?_⟩
    rintro ⟨r, hr, heq⟩
    exact (hr.2.trans_lt ht).ne (heta_inj heq)
  have hconn : IsPreconnected (a.η '' Ioi s₁) :=
    isPreconnected_Ioi.image _ hcont.continuousOn
  have hunb : ¬ Bornology.IsBounded (a.η '' Ioi s₁) := not_isBounded_eta_Ioi hga hla s₁
  have hunb_sub := subset_unboundedPart_of_preconnected hsub_off hconn hunb
  have hcl : IsClosed (a.track s₁) := (isCompact_Icc.image hcont).isClosed
  intro t ht
  exact (HalfPlaneSep.mem_H_diff_fillH_of_isClosed hcl).2 (hunb_sub ⟨t, ht, rfl⟩)

/-- **End-to-end deterministic two-slit geometry**:
Given simple interior generated `(S_L, S_R)` with `ActiveCapSep S_L S_R t_L t_R`, canonical
two-tip chart `(u_L, u_R, ψ)` from `exists_twoSlit_retChart_both`, single-slit continuous
inverses `(ψ_L, w_L)` and `(ψ_R, w_R)`, and open unbounded opposite pockets `U_L` (left of `S_L`,
disjoint from `S_R.track s_R` and an open `V_R ∋ S_R.η s_R`) and `U_R` (right of `S_R`, disjoint
from `S_L.track s_L`):
1. **`u_L < u_R`** (`tip_coord_lt_of_free_ray`),
2. For `x_min < x_max`, `a_aff := (u_R - u_L) / (x_max - x_min) > 0`, `b_aff := u_L - a_aff * x_min`,
   `f₀ z := ψ (a_aff * z + b_aff)`, BOTH transition maps `τ_L = g_L ∘ f₀ - w_L` (at `x_min`) and
   `τ_R = g_R ∘ f₀ - w_R` (at `x_max`) are `R16.IsRealBoundaryConformal` AND their canonical
   derivative-argument sums tend to **`0`** on the entire tip collars around `x_min` and `x_max`! -/
theorem twoSlit_order_and_zero_winding
    {S_L S_R : Stage} {t_L t_R : ℚ} {x_min x_max : ℝ} (hxmin : x_min < x_max)
    (hgaL : S_L.generated) (hWL : Continuous S_L.W) (h0L : S_L.W 0 = 0) (hlL : S_L.life = ⊤)
    (hsaL : S_L.path.Simple) (hhL : halfChord S_L.path) (hintL : MapsTo S_L.path.run (Ioo 0 1) half)
    (hgaR : S_R.generated) (hWR : Continuous S_R.W) (h0R : S_R.W 0 = 0) (hlR : S_R.life = ⊤)
    (hsaR : S_R.path.Simple) (hhR : halfChord S_R.path) (hintR : MapsTo S_R.path.run (Ioo 0 1) half)
    (hsep : ActiveCapSep S_L S_R t_L t_R)
    -- Two-slit chart `(u_L, u_R, ψ)` from `exists_twoSlit_retChart_both`:
    {u_L u_R : ℝ} {ψ : ℂ → ℂ}
    (hψ_maps : MapsTo ψ QuantumZipper.H
      (QuantumZipper.H \ InteractingSLE.fillH (Restart.prefixSet S_L.η (t_L : ℝ).toNNReal S_R.η (t_R : ℝ).toNNReal)))
    (hgB_ψ : ∀ w ∈ QuantumZipper.H,
      ConformalImage.mapOut (InteractingSLE.fillH (Restart.prefixSet S_L.η (t_L : ℝ).toNNReal S_R.η (t_R : ℝ).toNNReal)) (ψ w) = w)
    (hψ_lim_R : Tendsto ψ (𝓝[QuantumZipper.H] (u_R : ℂ)) (𝓝 (S_R.η (t_R : ℝ).toNNReal)))
    -- Single-slit charts `(ψ_L, w_L)` for `S_L` and `(ψ_R, w_R)` for `S_R`:
    {w_L w_R : ℝ} {ψ_L ψ_R : ℂ → ℂ}
    (hψL_cont : ContinuousOn ψ_L QuantumZipper.Hbar)
    (hψL_bij : BijOn ψ_L QuantumZipper.H (QuantumZipper.H \ InteractingSLE.fillH (S_L.track (t_L : ℝ).toNNReal)))
    (hgL_ψL : ∀ w ∈ QuantumZipper.H, ConformalImage.mapOut (InteractingSLE.fillH (S_L.track (t_L : ℝ).toNNReal)) (ψ_L w) = w)
    (hψL_tip : ψ_L (w_L : ℂ) = S_L.η (t_L : ℝ).toNNReal)
    (hgL_lim : Tendsto (ConformalImage.mapOut (InteractingSLE.fillH (S_L.track (t_L : ℝ).toNNReal)))
      (𝓝[QuantumZipper.H \ InteractingSLE.fillH (S_L.track (t_L : ℝ).toNNReal)] (S_L.η (t_L : ℝ).toNNReal)) (𝓝 (w_L : ℂ)))
    (hψR_cont : ContinuousOn ψ_R QuantumZipper.Hbar)
    (hψR_bij : BijOn ψ_R QuantumZipper.H (QuantumZipper.H \ InteractingSLE.fillH (S_R.track (t_R : ℝ).toNNReal)))
    (hgR_ψR : ∀ w ∈ QuantumZipper.H, ConformalImage.mapOut (InteractingSLE.fillH (S_R.track (t_R : ℝ).toNNReal)) (ψ_R w) = w)
    (hψR_tip : ψ_R (w_R : ℂ) = S_R.η (t_R : ℝ).toNNReal)
    (hgR_lim : Tendsto (ConformalImage.mapOut (InteractingSLE.fillH (S_R.track (t_R : ℝ).toNNReal)))
      (𝓝[QuantumZipper.H \ InteractingSLE.fillH (S_R.track (t_R : ℝ).toNNReal)] (S_R.η (t_R : ℝ).toNNReal)) (𝓝 (w_R : ℂ)))
    -- `bv` identifications at the two tips:
    (huL_bv : N29_3R.bv (ConformalImage.mapOut (ConformalImage.mapOut (InteractingSLE.fillH (S_L.track (t_L : ℝ).toNNReal)) ''
      (InteractingSLE.fillH (Restart.prefixSet S_L.η (t_L : ℝ).toNNReal S_R.η (t_R : ℝ).toNNReal) \
       InteractingSLE.fillH (S_L.track (t_L : ℝ).toNNReal)))) w_L = (u_L : ℂ))
    (huR_bv : N29_3R.bv (ConformalImage.mapOut (ConformalImage.mapOut (InteractingSLE.fillH (S_R.track (t_R : ℝ).toNNReal)) ''
      (InteractingSLE.fillH (Restart.prefixSet S_L.η (t_L : ℝ).toNNReal S_R.η (t_R : ℝ).toNNReal) \
       InteractingSLE.fillH (S_R.track (t_R : ℝ).toNNReal)))) w_R = (u_R : ℂ))
    -- Opposite open unbounded pockets `U_L` (left of `S_L`), `V_R` (open nbhd of `S_R.η s_R` disjoint from `U_L`),
    -- and `U_R` (right of `S_R`), plus unboundedness of complement components:
    {U_L V_R U_R : Set ℂ}
    (hUL_open : IsOpen U_L) (hUL_comp : IsComp (QuantumZipper.H \ S_L.path.finiteTrace) U_L)
    (hUL_unb : ¬ Bornology.IsBounded U_L) (hUL_disjR : Disjoint U_L (S_R.track (t_R : ℝ).toNNReal))
    (hUL_far : ∀ R : ℝ, ∃ x_far r_far : ℝ, (1 : ℝ) * x_far < -R ∧ 0 < r_far ∧
      Metric.ball (x_far : ℂ) r_far ∩ QuantumZipper.H ⊆ U_L)
    (hVR_open : IsOpen V_R) (hVR_mem : S_R.η (t_R : ℝ).toNNReal ∈ V_R) (hdisj_UV : Disjoint U_L V_R)
    (hUR_open : IsOpen U_R) (hUR_comp : IsComp (QuantumZipper.H \ S_R.path.finiteTrace) U_R)
    (hUR_unb : ¬ Bornology.IsBounded U_R) (hUR_disjL : Disjoint U_R (S_L.track (t_L : ℝ).toNNReal))
    (hUR_far : ∀ R : ℝ, ∃ x_far r_far : ℝ, (-1 : ℝ) * x_far < -R ∧ 0 < r_far ∧
      Metric.ball (x_far : ℂ) r_far ∩ QuantumZipper.H ⊆ U_R)
    (hcomps_L : ∀ z ∈ QuantumZipper.H \ S_L.path.finiteTrace,
      ∃ C : Set ℂ, z ∈ C ∧ C ⊆ QuantumZipper.H \ S_L.path.finiteTrace ∧ IsPreconnected C ∧ ¬ Bornology.IsBounded C)
    (hcomps_R : ∀ z ∈ QuantumZipper.H \ S_R.path.finiteTrace,
      ∃ C : Set ℂ, z ∈ C ∧ C ⊆ QuantumZipper.H \ S_R.path.finiteTrace ∧ IsPreconnected C ∧ ¬ Bornology.IsBounded C) :
    let s_L := (t_L : ℝ).toNNReal
    let s_R := (t_R : ℝ).toNNReal
    let A_L := InteractingSLE.fillH (S_L.track s_L)
    let A_R := InteractingSLE.fillH (S_R.track s_R)
    let B := InteractingSLE.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)
    let a_aff := (u_R - u_L) / (x_max - x_min)
    let b_aff := u_L - a_aff * x_min
    let f₀ : ℂ → ℂ := fun z => ψ ((a_aff : ℂ) * z + (b_aff : ℂ))
    u_L < u_R ∧
    ∃ δ > 0,
      (∃ τL_ext : ℂ → ℂ, EqOn τL_ext (fun z => ConformalImage.mapOut A_L (f₀ z) - (w_L : ℂ)) QuantumZipper.H ∧
        R16.IsRealBoundaryConformal τL_ext x_min δ ∧ τL_ext (x_min : ℂ) = 0) ∧
      (∀ t ∈ Ioo (x_min - δ) (x_min + δ),
        Tendsto (fun z => (InteractingSLE.Restart.canonDerivLog A_L (f₀ z)).im - (InteractingSLE.Restart.canonDerivLog B (f₀ z)).im)
          (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0)) ∧
      (∃ τR_ext : ℂ → ℂ, EqOn τR_ext (fun z => ConformalImage.mapOut A_R (f₀ z) - (w_R : ℂ)) QuantumZipper.H ∧
        R16.IsRealBoundaryConformal τR_ext x_max δ ∧ τR_ext (x_max : ℂ) = 0) ∧
      (∀ t ∈ Ioo (x_max - δ) (x_max + δ),
        Tendsto (fun z => (InteractingSLE.Restart.canonDerivLog A_R (f₀ z)).im - (InteractingSLE.Restart.canonDerivLog B (f₀ z)).im)
          (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0)) := by
  intro s_L s_R A_L A_R B a_aff b_aff f₀
  have h0L_eta : S_L.η 0 = 0 := hgaL.1.1
  have h0R_eta : S_R.η 0 = 0 := hgaR.1.1
  have hcL : Continuous S_L.η := N2_5.continuous_eta_of_generated hgaL
  have hcR : Continuous S_R.η := N2_5.continuous_eta_of_generated hgaR
  have hUL_conn : IsPreconnected U_L := by
    obtain ⟨z, -, h⟩ := hUL_comp
    rw [h]
    exact isPreconnected_connectedComponentIn
  have hUL_sub : U_L ⊆ QuantumZipper.H \ S_L.path.finiteTrace := by
    obtain ⟨z, -, h⟩ := hUL_comp
    rw [h]
    exact connectedComponentIn_subset _ _
  have hUR_conn : IsPreconnected U_R := by
    obtain ⟨z, -, h⟩ := hUR_comp
    rw [h]
    exact isPreconnected_connectedComponentIn
  have hUR_sub : U_R ⊆ QuantumZipper.H \ S_R.path.finiteTrace := by
    obtain ⟨z, -, h⟩ := hUR_comp
    rw [h]
    exact connectedComponentIn_subset _ _
  have hAL : InteractingSLE.IsHPHull A_L := N29_3.isHPHull hcL h0L_eta s_L
  have hAR : InteractingSLE.IsHPHull A_R := N29_3.isHPHull hcR h0R_eta s_R
  have hB : InteractingSLE.IsHPHull B := InteractingSLE.RLC.G8Det.isHPHull_jointHull hcL hcR h0L_eta h0R_eta s_L s_R
  have hcomm_B : B = InteractingSLE.fillH (Restart.prefixSet S_R.η s_R S_L.η s_L) :=
    fillH_prefixSet_comm S_L.η S_R.η s_L s_R
  have hALB : A_L ⊆ B := InteractingSLE.fillH_mono (fun z hz => Or.inl hz)
  have hARB : A_R ⊆ B := InteractingSLE.fillH_mono (fun z hz => Or.inr hz)
  have htrL := fillH_track_and_tail_iff (s₁ := s_L) hgaL hWL h0L hlL hhL.2.1 hcomps_L
  have htrR := fillH_track_and_tail_iff (s₁ := s_R) hgaR hWR h0R hlR hhR.2.1 hcomps_R
  have htailL_in := tail_subset_compl_fillH (s₁ := s_L) hgaL hWL h0L hlL hsaL hhL hintL
  have htailR_in := tail_subset_compl_fillH (s₁ := s_R) hgaR hWR h0R hlR hsaR hhR hintR
  -- Step 1: Left side (`σ = 1`) collar for `S_L`, yielding left-ray freedom of `E_L` AND `u_L < u_R`!
  have hUL_sub_B : U_L ⊆ QuantumZipper.H \ B := by
    refine open_unbounded_side_subset_activeDomain hcL hcR hUL_conn hUL_unb
      (hUL_sub.trans diff_subset) ?_ hUL_disjR
    exact Set.disjoint_left.2 fun z hzU hztr =>
      (hUL_sub hzU).2 (htrL.1 (IGBlueprint.Lib.N27_4.inter_subset_fillH ⟨(hUL_sub hzU).1, hztr⟩))
  have hUL_far_img := exists_far_point_in_pocket_image (w₀ := w_L) (σ := (1 : ℝ)) (Or.inl rfl) hAL hUL_far
  have hUL_ray : ∀ y : ℝ, (1 : ℝ) * y < (1 : ℝ) * w_L →
      ∃ ρ > 0, Metric.ball (y : ℂ) ρ ∩ QuantumZipper.H ⊆ ConformalImage.mapOut A_L '' U_L :=
    pocket_ray_halfDisk_collar (σ := (1 : ℝ)) (Or.inl rfl) hAL hUL_comp htrL
      (fun y hy => notMem_closure_mapped_tail hgaL hWL h0L hlL hsaL hhL hAL hgL_lim htailL_in
        (by linarith))
      hUL_far_img
  obtain ⟨δL, r_tipL, U_sideL, hδL, hr_tipL, hcb_disjL, hUsL_sub_union, hUsL_open, hUsL_subB, hUsL_coll⟩ :=
    exists_side_collar_union_tip (σ := (1 : ℝ)) (Or.inl rfl) hcL hcR hAL hB hALB
      hψL_cont hψL_bij hgL_ψL hψL_tip hsep.2.2.2.2.1 hUL_open hUL_conn hUL_unb hUL_sub_B hUL_ray
  have hfree_EL : ∀ y : ℝ, (1 : ℝ) * y ≤ (1 : ℝ) * w_L + δL / 2 →
      ∃ ρ > 0, Disjoint (Metric.ball (y : ℂ) ρ) (ConformalImage.mapOut A_L '' (B \ A_L)) :=
    free_ray_of_open_unbounded_side hAL hB hALB hUsL_open hUsL_subB (half_pos hδL) (Or.inl rfl) hUsL_coll
  -- Build open `V_R' := V_R ∩ (closedBall (S_L.η s_L) r_tipL)ᶜ` containing `S_R.η s_R` and disjoint from `U_sideL`!
  let V_R' : Set ℂ := V_R ∩ (Metric.closedBall (S_L.η s_L) r_tipL)ᶜ
  have hVR'_open : IsOpen V_R' := hVR_open.inter Metric.isClosed_closedBall.isOpen_compl
  have hVR'_mem : S_R.η s_R ∈ V_R' :=
    ⟨hVR_mem, Set.disjoint_right.1 hcb_disjL ⟨s_R, ⟨zero_le, le_rfl⟩, rfl⟩⟩
  have hdisj_UsL_VR' : Disjoint U_sideL V_R' := by
    refine Set.disjoint_left.2 fun z hzUs hzV => ?_
    rcases hUsL_sub_union hzUs with hzU | hzb
    · exact Set.disjoint_left.1 hdisj_UV hzU hzV.1
    · exact hzV.2 (Metric.ball_subset_closedBall hzb)
  have hsep_R : ∀ x ≤ w_L + (δL / 2) / 2,
      ¬ Tendsto (fun w => ConformalImage.mapOut A_L (ψ w)) (𝓝[QuantumZipper.H] (u_R : ℂ)) (𝓝 (x : ℂ)) :=
    fun x hx => sep_tip_of_open_side hAL hB hALB hUsL_subB hVR'_open hdisj_UsL_VR' hVR'_mem
      hψ_maps hψ_lim_R hUsL_coll x (by linarith)
  have huL_lt_uR : u_L < u_R :=
    tip_coord_lt_of_free_ray hAL hB hALB (half_pos hδL) hψ_maps hgB_ψ
      (fun x hx => hfree_EL x (by linarith)) huL_bv hsep_R
  -- Step 2: Right side (`σ = -1`) collar for `S_R`, yielding right-ray freedom of `E_R`!
  have hUR_sub_B : U_R ⊆ QuantumZipper.H \ B := by
    rw [hcomm_B]
    refine open_unbounded_side_subset_activeDomain hcR hcL hUR_conn hUR_unb
      (hUR_sub.trans diff_subset) ?_ hUR_disjL
    exact Set.disjoint_left.2 fun z hzU hztr =>
      (hUR_sub hzU).2 (htrR.1 (IGBlueprint.Lib.N27_4.inter_subset_fillH ⟨(hUR_sub hzU).1, hztr⟩))
  have hUR_far_img := exists_far_point_in_pocket_image (w₀ := w_R) (σ := (-1 : ℝ)) (Or.inr rfl) hAR hUR_far
  have hUR_ray : ∀ y : ℝ, (-1 : ℝ) * y < (-1 : ℝ) * w_R →
      ∃ ρ > 0, Metric.ball (y : ℂ) ρ ∩ QuantumZipper.H ⊆ ConformalImage.mapOut A_R '' U_R :=
    pocket_ray_halfDisk_collar (σ := (-1 : ℝ)) (Or.inr rfl) hAR hUR_comp htrR
      (fun y hy => notMem_closure_mapped_tail hgaR hWR h0R hlR hsaR hhR hAR hgR_lim htailR_in
        (by linarith))
      hUR_far_img
  have hB' : InteractingSLE.IsHPHull (InteractingSLE.fillH (Restart.prefixSet S_R.η s_R S_L.η s_L)) := by
    rw [← hcomm_B]
    exact hB
  have hARB' : A_R ⊆ InteractingSLE.fillH (Restart.prefixSet S_R.η s_R S_L.η s_L) := by
    rw [← hcomm_B]
    exact hARB
  have hUR_sub_B' : U_R ⊆
      QuantumZipper.H \ InteractingSLE.fillH (Restart.prefixSet S_R.η s_R S_L.η s_L) := by
    rw [← hcomm_B]
    exact hUR_sub_B
  obtain ⟨δR, _, U_sideR, hδR, _, _, _, hUsR_open, hUsR_subB', hUsR_coll⟩ :=
    exists_side_collar_union_tip (σ := (-1 : ℝ)) (Or.inr rfl) hcR hcL hAR
      hB' hARB'
      hψR_cont hψR_bij hgR_ψR hψR_tip hsep.2.2.2.2.2.1 hUR_open hUR_conn hUR_unb
      hUR_sub_B' hUR_ray
  have hUsR_subB : U_sideR ⊆ QuantumZipper.H \ B := by
    rw [hcomm_B]
    exact hUsR_subB'
  have hfree_ER : ∀ y : ℝ, (-1 : ℝ) * y ≤ (-1 : ℝ) * w_R + δR / 2 →
      ∃ ρ > 0, Disjoint (Metric.ball (y : ℂ) ρ) (ConformalImage.mapOut A_R '' (B \ A_R)) :=
    free_ray_of_open_unbounded_side hAR hB hARB hUsR_open hUsR_subB (half_pos hδR) (Or.inr rfl) hUsR_coll
  -- Step 3: Simultaneous `IsRealBoundaryConformal` + zero winding at BOTH `x_min` and `x_max`!
  have ha_aff_pos : 0 < a_aff := div_pos (sub_pos.2 huL_lt_uR) (sub_pos.2 hxmin)
  have haff_L : a_aff * x_min + b_aff = u_L := by dsimp [b_aff]; ring
  have haff_R : a_aff * x_max + b_aff = u_R := by
    have hne : x_max - x_min ≠ 0 := sub_ne_zero.2 hxmin.ne'
    dsimp [a_aff, b_aff]; field_simp [hne]; ring
  obtain ⟨δ1, hδ1, hτL_ext, hθL⟩ :=
    transition_realBoundaryConformal_and_zero_winding hAL hB hALB ha_aff_pos (half_pos hδL) haff_L
      hψ_maps hgB_ψ ⟨(1 : ℝ), Or.inl rfl, hfree_EL⟩ huL_bv
  obtain ⟨δ2, hδ2, hτR_ext, hθR⟩ :=
    transition_realBoundaryConformal_and_zero_winding hAR hB hARB ha_aff_pos (half_pos hδR) haff_R
      hψ_maps hgB_ψ ⟨(-1 : ℝ), Or.inr rfl, hfree_ER⟩ huR_bv
  let δ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  have hle1 : δ ≤ δ1 := min_le_left _ _
  have hle2 : δ ≤ δ2 := min_le_right _ _
  obtain ⟨τL_ext, hτL_eq, hτL_rbc, hτL_0⟩ := hτL_ext
  obtain ⟨τR_ext, hτR_eq, hτR_rbc, hτR_0⟩ := hτR_ext
  refine ⟨huL_lt_uR, δ, hδ, ?_, ?_, ?_, ?_⟩
  · refine ⟨τL_ext, hτL_eq, ?_, hτL_0⟩
    exact ⟨hτL_rbc.1.mono (inter_subset_inter_right _ (Metric.ball_subset_ball hle1)),
      hτL_rbc.2.1.mono (inter_subset_inter_right _ (Metric.ball_subset_ball hle1)),
      fun z hz hzim => hτL_rbc.2.2.1 z (Metric.ball_subset_ball hle1 hz) hzim,
      fun z hz => hτL_rbc.2.2.2.1 ⟨hz.1, Metric.ball_subset_ball hle1 hz.2⟩,
      hτL_rbc.2.2.2.2.mono (inter_subset_inter_right _ (Metric.ball_subset_ball hle1))⟩
  · exact fun t ht => hθL t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · refine ⟨τR_ext, hτR_eq, ?_, hτR_0⟩
    exact ⟨hτR_rbc.1.mono (inter_subset_inter_right _ (Metric.ball_subset_ball hle2)),
      hτR_rbc.2.1.mono (inter_subset_inter_right _ (Metric.ball_subset_ball hle2)),
      fun z hz hzim => hτR_rbc.2.2.1 z (Metric.ball_subset_ball hle2 hz) hzim,
      fun z hz => hτR_rbc.2.2.2.1 ⟨hz.1, Metric.ball_subset_ball hle2 hz.2⟩,
      hτR_rbc.2.2.2.2.mono (inter_subset_inter_right _ (Metric.ball_subset_ball hle2))⟩
  · exact fun t ht => hθR t ⟨by linarith [ht.1], by linarith [ht.2]⟩

end IGBlueprint.Lib.N27_4
