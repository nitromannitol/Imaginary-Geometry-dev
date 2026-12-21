import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.S05
import IGBlueprint.Lib.N4_6BoundaryFamily
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N4_1Rec
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N17_2Moves
import IGBlueprint.Lib.N27_4TwoSlitAC
import IGBlueprint.Lib.N27_4TwoSlitACHelpers
import IGBlueprint.Lib.N27_4RefCorridorAux
import IGBlueprint.Lib.N27_4RefCorridor
import IGBlueprint.Lib.N27_4CaptureLift
import IGBlueprint.Lib.N27_4CorridorCaps
import IGBlueprint.Lib.N27_4Caps
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4DiskChartActual
import IGBlueprint.Lib.N27_4FiberDisint
import IGBlueprint.Lib.N27_4LocalRef
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_4LocalRecGeom
import IGBlueprint.Lib.N27_4StoppedAc
import IGBlueprint.Lib.N27_4LocalRecCover

/-!
# Node 27.4, part 54b-0: concrete local-disk `RecordCap` construction and transfer helpers
for `N27_4RefTransfer`

Supplies all concrete leaf theorems consumed by `N27_4RefTransfer.lean`:
* `LocalRecSpec`: countable rational tuple `(D, u, q_inc, q_scale, n_cal)` on `p.obsWin`.
* `f0_eq_of_equal_tracks`: equal past tracks imply equal `(A_u, A_L, A_R)`, hence equal `f₀` on `H`.
* `ae_gate_monoSubPassage_and_noSub`: concrete `MonoSubPassage` and no-common-subarc on `g.steps.law`.
* `corridor_agreement_bundle_of_mono`: discharges all four agreement legs of `corridor_data_of_mixture`
  via `MonoSubPassage.recordCap_segment_reparam` and `corridor_agreement_of_monoSubPassage`.
* `build_localRecCap_family_and_ac`: constructs `(B_obs, R_obs, seg_obs)` over `LocalRecSpec p`
  purely from `(Ψ w, w)` via `rotMobiusDiskToH` / `ConformalImage.mapOut` / `canonDerivLog`,
  proving `hB_m`, `hseg_m` (via `N4_6FieldRandom.measurable_pullAdd_family`), `hseg_eq`,
  `href_ac` (via `n5_3` + countable `landingStopN` + `reword_word_one_eq_self` + `(n4_1 k hk.1).1`
  on `N6_3Nest.semiNest 1`), `href_valid`, and `href_cov`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 1. `f0_eq_of_equal_tracks` -/

/-- Equal past tracks on `E_cor_m` imply equal `(A_u, A_L, A_R)`, hence equal `f₀` on `H`. -/
theorem f0_eq_of_equal_tracks {k : ℝ} {d : ℝ} {s_L s_R : ℝ≥0}
    {E_cor_m : Set HField} {A_L A_R A_u : HField → Window} {f₀ : HField → ℂ → ℂ}
    (hEcor_det : ∀ h₁ h₂ : HField, h₁ ∈ E_cor_m → h₂ ∈ E_cor_m →
      A_u h₁ = A_u h₂ → A_L h₁ = A_L h₂ → A_R h₁ = A_R h₂ → EqOn (f₀ h₁) (f₀ h₂) H)
    (hAu_eq : A_u = fun h => leaveOpen hWin ![A_L h, A_R h])
    (hAL_eq : ∀ h ∈ E_cor_m, points (A_L h) = H \ (H ∩ (N62_4.uniformStageGraph ((k, refWordL k d), h)).track s_L))
    (hAR_eq : ∀ h ∈ E_cor_m, points (A_R h) = H \ (H ∩ (N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))).track s_R))
    {h₁ h₂ : HField} (h1 : h₁ ∈ E_cor_m) (h2 : h₂ ∈ E_cor_m)
    (htrL : (N62_4.uniformStageGraph ((k, refWordL k d), h₁)).track s_L =
      (N62_4.uniformStageGraph ((k, refWordL k d), h₂)).track s_L)
    (htrR : (N62_4.uniformStageGraph ((k, refWordR k d), shift h₁ (-d))).track s_R =
      (N62_4.uniformStageGraph ((k, refWordR k d), shift h₂ (-d))).track s_R) :
    EqOn (f₀ h₁) (f₀ h₂) H := by
  have hAL : A_L h₁ = A_L h₂ := by
    apply Window.ext; rw [hAL_eq h₁ h1, hAL_eq h₂ h2, htrL]
  have hAR : A_R h₁ = A_R h₂ := by
    apply Window.ext; rw [hAR_eq h₁ h1, hAR_eq h₂ h2, htrR]
  have hAu : A_u h₁ = A_u h₂ := by rw [hAu_eq, hAL, hAR]
  exact hEcor_det h₁ h₂ h1 h2 hAu hAL hAR

/-! ### 2. `ae_ref_corridor_noSub`, `ae_gate_monoSubPassage_and_noSub`, and `corridor_agreement_bundle_of_mono` -/

/-- Almost surely on `P_ref.restrict E_cor_m`, `(Ψ (T_p h)).1` and `(Ψ (T_p h)).2` share no
nondegenerate rational subinterval (conformal transport of `ae_noCommonSubarc_refPair`). -/
theorem ae_ref_corridor_noSub {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (t_L t_R : ℚ) (htL : 0 < (t_L : ℝ)) (htR : 0 < (t_R : ℝ))
    {E_cor_m : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ} {uL_of uR_of : HField → ℝ}
    (p : CorridorNestSpec g δ_col) {Ψ : Fld p.obsWin → Curve × Curve}
    (hEcor_geom : ∀ᵐ h ∂((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m,
      let d := e.sign * g.height k
      let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
      let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
      let s_L := (t_L : ℝ).toNNReal
      let s_R := (t_R : ℝ).toNNReal
      let B := Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)
      let x_min := e.select g.y g.x
      let x_max := e.select g.x g.y
      ActiveCapSep S_L S_R t_L t_R ∧
      ConformalImage.IsHPHull B ∧ uL_of h < uR_of h ∧
      (∀ w ∈ H, ConformalImage.mapOut B (f₀ h w) =
        (((uR_of h - uL_of h) / (x_max - x_min) : ℝ) : ℂ) * w +
          ((uL_of h - ((uR_of h - uL_of h) / (x_max - x_min)) * x_min : ℝ) : ℂ)) ∧
      DifferentiableOn ℂ (f₀ h) H ∧ BijOn (f₀ h) H (H \ B) ∧
      Lift H (f₀ h) (a₀ h) ∧
      (∀ w ∈ H, a₀ h w = -(RLC.G8Det.Late.canonDerivLog B (f₀ h w)).im) ∧
      S_L.generated ∧ Continuous S_L.W ∧ S_L.W 0 = 0 ∧ S_L.life = ⊤ ∧
      S_L.path.Simple ∧ halfChord S_L.path ∧ MapsTo S_L.path.run (Ioo 0 1) half ∧
      S_R.generated ∧ Continuous S_R.W ∧ S_R.W 0 = 0 ∧ S_R.life = ⊤ ∧
      S_R.path.Simple ∧ halfChord S_R.path ∧ MapsTo S_R.path.run (Ioo 0 1) half ∧
      Pasted S_L.path S_R.path .right ∧ Pasted S_R.path S_L.path .left)
    (hΨ_ref : ∀ᵐ h ∂((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m,
      let d := e.sign * g.height k
      let c_shift := e.select (-g.β * chi k) (-d - g.β * chi k)
      let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
      let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
      let T_p := coordField p.obsWin (f₀ h) (a₀ h) (chi k) (shift h c_shift)
      ∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
        let s_L := (t_L : ℝ).toNNReal
        let s_R := (t_R : ℝ).toNNReal
        let S_x := e.select S_R S_L
        let S_y := e.select S_L S_R
        let s_x := e.select s_R s_L
        let s_y := e.select s_L s_R
        let w_x := e.select (refWordR k d) (refWordL k d)
        let w_y := e.select (refWordL k d) (refWordR k d)
        let Bx := postCutLaunch w_x S_x s_x (f₀ h) f_ext (a₀ h) g.x
        let By := postCutLaunch w_y S_y s_y (f₀ h) f_ext (a₀ h) g.y
        f_ext (g.x : ℂ) = S_x.η s_x ∧ f_ext (g.y : ℂ) = S_y.η s_y ∧
        Bx.valid p.nx.toNest ∧ By.valid p.ny.toNest ∧
        (Ψ T_p).1 = (Bx.segment p.nx.toNest (S_x.liftedFuture s_x)).map (translate g.x) ∧
        (Ψ T_p).2 = (By.segment p.ny.toNest (S_y.liftedFuture s_y)).map (translate g.y)) :
    ∀ᵐ h ∂((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m,
      let w := coordField p.obsWin (f₀ h) (a₀ h) (chi k)
        (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k)))
      ∀ (q₁ q₂ : ℚ), 0 < (q₁ : ℝ) → (q₁ : ℝ) < (q₂ : ℝ) → (q₂ : ℝ) < 1 →
        ∃ q : ℚ, (q₁ : ℝ) < (q : ℝ) ∧ (q : ℝ) < (q₂ : ℝ) ∧ (Ψ w).1.run q ∉ (Ψ w).2.trace := by
  have hd : 0 < e.sign * g.height k := hg.2.2
  have hxmin : e.select g.y g.x < e.select g.x g.y := by
    have h1 := hg.2.1; cases e <;> simp [Side.select, Side.sign] at h1 ⊢ <;> linarith
  have hnoArc := ae_noCommonSubarc_refPair hk hd
  filter_upwards [hEcor_geom, hΨ_ref, ae_restrict_of_ae hnoArc] with h hp hΨ ⟨hnoL, hnoR⟩
  obtain ⟨hact, hB_h, hu_lt, hmo_f₀, hf₀_d, hf₀_bij, ha₀_l, ha₀_eq,
    hgaL, hWL, h0L, hlL, hsaL, hhL, hintL, hgaR, hWR, h0R, hlR, hsaR, hhR, hintR, hLR, hRL⟩ := hp
  obtain ⟨f_ext, hfext_c, hfext_eq, hfext_x, hfext_y, hBx_v, hBy_v, hΨ1, hΨ2⟩ := hΨ
  let d := e.sign * g.height k
  let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
  let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
  let s_L := (t_L : ℝ).toNNReal
  let s_R := (t_R : ℝ).toNNReal
  let S_x := e.select S_R S_L
  let S_y := e.select S_L S_R
  let s_x := e.select s_R s_L
  let s_y := e.select s_L s_R
  have hAaB : Restart.fillH (S_x.track s_x) ⊆ Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R) := by
    cases e with
    | left => exact Restart.fillH_mono (fun _ hu => Or.inr hu)
    | right => exact Restart.fillH_mono (fun _ hu => Or.inl hu)
  have hAbB : Restart.fillH (S_y.track s_y) ⊆ Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R) := by
    cases e with
    | left => exact Restart.fillH_mono (fun _ hu => Or.inl hu)
    | right => exact Restart.fillH_mono (fun _ hu => Or.inr hu)
  have hxab_ne : g.x ≠ g.y → f_ext (g.x : ℂ) ≠ f_ext (g.y : ℂ) := fun _ heq => by
    rw [hfext_x, hfext_y] at heq
    cases e
    · exact Set.disjoint_left.1 hact.2.2.1 ⟨eta_mem_H_of_pos hgaL hWL h0L hlL hsaL hhL hintL (Real.toNNReal_pos.2 htL),
        ⟨s_L, ⟨zero_le, le_rfl⟩, rfl⟩⟩ ⟨heq.symm ▸ eta_mem_H_of_pos hgaR hWR h0R hlR hsaR hhR hintR (Real.toNNReal_pos.2 htR),
        ⟨s_R, ⟨zero_le, le_rfl⟩, heq⟩⟩
    · exact Set.disjoint_left.1 hact.2.2.1 ⟨eta_mem_H_of_pos hgaL hWL h0L hlL hsaL hhL hintL (Real.toNNReal_pos.2 htL),
        ⟨s_L, ⟨zero_le, le_rfl⟩, rfl⟩⟩ ⟨heq ▸ eta_mem_H_of_pos hgaR hWR h0R hlR hsaR hhR hintR (Real.toNNReal_pos.2 htR),
        ⟨s_R, ⟨zero_le, le_rfl⟩, heq.symm⟩⟩
  obtain ⟨τ_a, τ_b, _, hτa_c, hτa_m, hτa_in, _, _, hτb_in, _, hfa, hfb, -, -⟩ :=
    conformal_twoSlit_secant_transport (div_pos (sub_pos.2 hu_lt) (sub_pos.2 hxmin))
      hB_h hAaB hAbB hmo_f₀ hf₀_d hf₀_bij ha₀_l ha₀_eq hfext_c hfext_eq hfext_x hfext_y hxab_ne
      hBx_v hBy_v hΨ1 hΨ2
      (by cases e <;> [exact ⟨hgaR, hWR, h0R, hlR, hsaR, hhR, hintR⟩; exact ⟨hgaL, hWL, h0L, hlL, hsaL, hhL, hintL⟩])
      (by cases e <;> [exact ⟨hgaL, hWL, h0L, hlL, hsaL, hhL, hintL⟩; exact ⟨hgaR, hWR, h0R, hlR, hsaR, hhR, hintR⟩])
      (by cases e <;> [exact Real.toNNReal_pos.2 htR; exact Real.toNNReal_pos.2 htL])
      (by cases e <;> [exact Real.toNNReal_pos.2 htL; exact Real.toNNReal_pos.2 htR])
  intro q₁ q₂ hq1 hq12 hq2
  by_contra hnot; push_neg at hnot
  -- By density of rationals and compactness of `(Ψ w).2.trace`, `(Ψ w).1.run '' Icc q₁ q₂ ⊆ (Ψ w).2.trace`,
  -- so `S_x.path.run '' Icc (τ_a q₁) (τ_a q₂) ⊆ S_y.path.trace`, contradicting `hnoL`/`hnoR`!
  let w := coordField p.obsWin (f₀ h) (a₀ h) (chi k)
    (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k)))
  have hsub_tr : (Ψ w).1.run '' Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ (Ψ w).2.trace := by
    rintro _ ⟨u, hu, rfl⟩
    have htr_cl : IsClosed (Ψ w).2.trace :=
      (isCompact_Icc.image (N17_2Window.continuous_run (Ψ w).2)).isClosed
    refine htr_cl.mem_of_tendsto ((N17_2Window.continuous_run (Ψ w).1).continuousAt.tendsto.comp
      (show Tendsto (fun n : ℕ => ((exists_rat_btwn (show max (q₁ : ℝ) (u - 1 / ((n : ℝ) + 2)) <
        min (q₂ : ℝ) (u + 1 / ((n : ℝ) + 2)) from lt_min (max_lt hq12 (by linarith [hu.1, (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))]))
          (max_lt (by linarith [hu.2, (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))]) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])))).choose : ℝ))
        atTop (𝓝 u) from by
        refine Metric.tendsto_atTop.2 fun ε hε => ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn => ?_⟩
        set hspec := (exists_rat_btwn (show max (q₁ : ℝ) (u - 1 / ((n : ℝ) + 2)) <
          min (q₂ : ℝ) (u + 1 / ((n : ℝ) + 2)) from lt_min (max_lt hq12 (by linarith [hu.1, (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))]))
            (max_lt (by linarith [hu.2, (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))]) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])))).choose_spec
        rw [Real.dist_eq, abs_lt]
        have h1 : 1 / ((n : ℝ) + 2) < ε := by
          have h2 : 1 / ε < (n : ℝ) + 2 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_add_right n 2))
          exact (div_lt_iff₀ (by positivity)).2 ((div_lt_iff₀ hε).1 h2 |>.trans_eq (mul_comm _ _))
        exact ⟨by linarith [le_max_right (q₁ : ℝ) (u - 1 / ((n : ℝ) + 2)), hspec.1],
               by linarith [min_le_right (q₂ : ℝ) (u + 1 / ((n : ℝ) + 2)), hspec.2]⟩))
      (Eventually.of_forall fun n => by
        set hspec := (exists_rat_btwn (show max (q₁ : ℝ) (u - 1 / ((n : ℝ) + 2)) <
          min (q₂ : ℝ) (u + 1 / ((n : ℝ) + 2)) from lt_min (max_lt hq12 (by linarith [hu.1, (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))]))
            (max_lt (by linarith [hu.2, (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))]) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])))).choose_spec
        exact hnot _ ((le_max_left _ _).trans_lt hspec.1) (hspec.2.trans_le (min_le_left _ _)))
  -- Pick a subinterval `[a₁, a₂] ⊆ [q₁, q₂]` (`a₁ < a₂`) that avoids the single endpoint `(Ψ w).2.run 1`!
  have hsub_avoid1 : ∃ a₁ a₂ : ℝ, (q₁ : ℝ) ≤ a₁ ∧ a₁ < a₂ ∧ a₂ ≤ (q₂ : ℝ) ∧
      ∀ u ∈ Icc a₁ a₂, (Ψ w).1.run u ≠ (Ψ w).2.run 1 := by
    let mid : ℝ := ((q₁ : ℝ) + (q₂ : ℝ)) / 2
    by_cases hhit : ∃ u ∈ Icc (q₁ : ℝ) mid, (Ψ w).1.run u = (Ψ w).2.run 1
    · obtain ⟨u₀, hu₀, hu₀_eq⟩ := hhit
      refine ⟨(mid + (q₂ : ℝ)) / 2, (q₂ : ℝ), by linarith, by linarith, le_rfl, fun u hu heq => ?_⟩
      have hu₀_in : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨hq1.trans_le hu₀.1, hu₀.2.trans_lt (by linarith)⟩
      have hu_in : u ∈ Ioo (0 : ℝ) 1 := ⟨hq1.trans_le (by linarith [hu.1]), hu.2.trans_lt hq2⟩
      have h1 := (hfa u₀ hu₀_in).2; have h2 := (hfa u hu_in).2
      have hτeq : τ_a u₀ = τ_a u := by
        have hSx_s : S_x.path.Simple := by cases e <;> [exact hsaR; exact hsaL]
        have hval_eq : value ((Ψ w).1.run u₀) = value ((Ψ w).1.run u) := congrArg value (hu₀_eq.trans heq.symm)
        have hSx_fin1 : S_x.path.run (τ_a u₀) ≠ pole := by
          obtain ⟨z, _, hz⟩ := (by cases e <;> [exact hintR; exact hintL] : MapsTo S_x.path.run (Ioo 0 1) half) (hτa_in u₀ ⟨hu₀_in.1.le, hu₀_in.2⟩)
          rw [← hz]; exact OnePoint.coe_ne_infty z
        have hSx_fin2 : S_x.path.run (τ_a u) ≠ pole := by
          obtain ⟨z, _, hz⟩ := (by cases e <;> [exact hintR; exact hintL] : MapsTo S_x.path.run (Ioo 0 1) half) (hτa_in u ⟨hu_in.1.le, hu_in.2⟩)
          rw [← hz]; exact OnePoint.coe_ne_infty z
        apply hSx_s ⟨(hτa_in u₀ ⟨hu₀_in.1.le, hu₀_in.2⟩).1.le, (hτa_in u₀ ⟨hu₀_in.1.le, hu₀_in.2⟩).2.le⟩
          ⟨(hτa_in u ⟨hu_in.1.le, hu_in.2⟩).1.le, (hτa_in u ⟨hu_in.1.le, hu_in.2⟩).2.le⟩
        rw [← N74_1Full.pt_value hSx_fin1, ← N74_1Full.pt_value hSx_fin2]
        exact congrArg pt (by change (boundaryPassage k g.α S_x.path).pos (τ_a u₀) = (boundaryPassage k g.α S_x.path).pos (τ_a u); rw [← h1, ← h2, hval_eq])
      have hlt := hτa_m ⟨hu₀_in.1.le, hu₀_in.2⟩ ⟨hu_in.1.le, hu_in.2⟩ (show u₀ < u by linarith [hu₀.2, hu.1])
      exact hlt.ne hτeq
    · push_neg at hhit
      exact ⟨(q₁ : ℝ), mid, le_rfl, by linarith, by linarith, hhit⟩
  obtain ⟨a₁, a₂, ha1_ge, ha12, ha2_le, havoid1⟩ := hsub_avoid1
  have hτ1_in := hτa_in a₁ ⟨hq1.le.trans ha1_ge, ha12.trans (ha2_le.trans_lt hq2)⟩
  have hτ2_in := hτa_in a₂ ⟨hq1.le.trans (ha1_ge.trans ha12.le), ha2_le.trans_lt hq2⟩
  have hτ12 : τ_a a₁ < τ_a a₂ := hτa_m ⟨hq1.le.trans ha1_ge, ha12.trans (ha2_le.trans_lt hq2)⟩
    ⟨hq1.le.trans (ha1_ge.trans ha12.le), ha2_le.trans_lt hq2⟩ ha12
  have hmiss : ∃ s ∈ Ioo (τ_a a₁) (τ_a a₂), S_x.path.run s ∉ S_y.path.trace := by
    cases e
    · exact hnoR (τ_a a₁) hτ1_in (τ_a a₂) hτ2_in hτ12
    · exact hnoL (τ_a a₁) hτ1_in (τ_a a₂) hτ2_in hτ12
  obtain ⟨s, hs, hs_not⟩ := hmiss
  obtain ⟨u, hu, hτu⟩ := intermediate_value_Icc ha12.le
    (hτa_c.mono (Icc_subset_Ico_right (ha2_le.trans_lt hq2) |>.trans (Ico_subset_Ico_left (hq1.le.trans ha1_ge)))) ⟨hs.1.le, hs.2.le⟩
  have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨hq1.trans_le (ha1_ge.trans hu.1), (hu.2.trans ha2_le).trans_lt hq2⟩
  obtain ⟨v, hv, hveq⟩ := hsub_tr ⟨u, ⟨ha1_ge.trans hu.1, hu.2.trans ha2_le⟩, rfl⟩
  have hv_pos : 0 < v := by
    by_contra hv0; push_neg at hv0
    have hvz : v = 0 := le_antisymm hv0 hv.1
    rw [hvz] at hveq
    have h2 : value ((Ψ w).2.run 0) = (g.y : ℂ) := by
      have hst_tr : ∀ c : Curve, (c.map (translate g.y)).start = translate g.y c.start := fun c =>
        start_map_of_continuousOn isCompact_univ (subset_univ _) (N5_2.continuous_translate g.y).continuousOn
      have hSy_props : S_y.generated ∧ Continuous S_y.W ∧ S_y.W 0 = 0 ∧ S_y.life = ⊤ ∧
          S_y.path.Simple ∧ halfChord S_y.path ∧ MapsTo S_y.path.run (Ioo 0 1) half := by
        cases e <;> [exact ⟨hgaL, hWL, h0L, hlL, hsaL, hhL, hintL⟩; exact ⟨hgaR, hWR, h0R, hlR, hsaR, hhR, hintR⟩]
      have hsy_pos : 0 < s_y := by cases e <;> [exact Real.toNNReal_pos.2 htL; exact Real.toNNReal_pos.2 htR]
      obtain ⟨hlf_0, hlf_cl, -⟩ := stage_liftedFuture_props hSy_props hsy_pos
      have hrun0 : (Ψ w).2.run 0 = pt (g.y : ℂ) := by
        rw [hΨ2]
        change ((By.segment p.ny.toNest (S_y.liftedFuture s_y)).map (translate g.y)).start = pt (g.y : ℂ)
        rw [hst_tr]
        unfold Launch.segment
        have htr_sub := N4_1.segment_trace_subset p.ny.toNest_valid hBy_v hlf_0 hlf_cl
        rw [start_map_of_continuousOn (N4_1.isCompact_F p.ny.toNest_valid hBy_v) htr_sub (N4_1.continuousOn_inverseOn p.ny.toNest_valid hBy_v)]
        have hth0 : ((S_y.liftedFuture s_y).through (By.embed '' p.ny.toNest.inner.edge.trace)).start = pt 0 := by
          unfold Curve.through; rw [N4_5B.part_eq, N4_3Rep.start_ofRaw]; simp [N4_5B.partP, ← Curve.start, hlf_0]
        have h0_out : pt 0 ∈ closure (onSphere p.ny.toNest.outer.inside) :=
          N4_1.closure_inner_subset p.ny.toNest_valid (N4_1.realPt_mem_closure p.ny.toNest_valid.1 ⟨p.ny.toNest_valid.1.1.le, p.ny.toNest_valid.1.2.1.le⟩)
        have hInv0 : InverseOn By.embed (closure (onSphere p.ny.toNest.outer.inside)) (pt 0) = pt 0 := by
          rw [← hBy_v.2.1]
          have hs := Classical.epsilon_spec (show ∃ y, y ∈ closure (onSphere p.ny.toNest.outer.inside) ∧
            By.embed y = By.embed (pt 0) from ⟨pt 0, h0_out, rfl⟩)
          exact hBy_v.2.2.2.1 hs.1 h0_out hs.2
        rw [hth0, hInv0]; simp [translate, OnePoint.map]
      rw [hrun0]; rfl
    have hH : value ((Ψ w).1.run u) ∈ H := (hfa u hu_oo).1
    rw [← hveq, h2] at hH; simp [H] at hH
  have hv_lt1 : v < 1 := lt_of_le_of_ne hv.2 fun hv1 => havoid1 u hu (hv1 ▸ hveq.symm)
  have hfb_v := hfb v ⟨hv_pos, hv_lt1⟩
  have hfa_u := hfa u hu_oo
  have hval_eq : value ((Ψ w).1.run u) = value ((Ψ w).2.run v) := congrArg value hveq.symm
  have hpt_eq : S_x.path.run s = S_y.path.run (τ_b v) := by
    have hSx_fin : S_x.path.run s ≠ pole := by
      obtain ⟨z, _, hz⟩ := (by cases e <;> [exact hintR; exact hintL] : MapsTo S_x.path.run (Ioo 0 1) half)
        ⟨hτ1_in.1.trans hs.1, hs.2.trans hτ2_in.2⟩
      rw [← hz]; exact OnePoint.coe_ne_infty z
    have hSy_fin : S_y.path.run (τ_b v) ≠ pole := by
      obtain ⟨z, _, hz⟩ := (by cases e <;> [exact hintL; exact hintR] : MapsTo S_y.path.run (Ioo 0 1) half)
        (hτb_in v ⟨hv_pos.le, hv_lt1⟩)
      rw [← hz]; exact OnePoint.coe_ne_infty z
    rw [← N74_1Full.pt_value hSx_fin, ← N74_1Full.pt_value hSy_fin]
    exact congrArg pt (by
      change (boundaryPassage k g.α S_x.path).pos s = (boundaryPassage k g.β S_y.path).pos (τ_b v)
      rw [← hτu, ← hfa_u.2, hval_eq, hfb_v.2])
  exact hs_not ⟨τ_b v, ⟨(hτb_in v ⟨hv_pos.le, hv_lt1⟩).1.le, (hτb_in v ⟨hv_pos.le, hv_lt1⟩).2.le⟩, hpt_eq.symm⟩

/-! ### 3. `ae_gate_monoSubPassage_and_noSub` & `corridor_agreement_bundle_of_mono` -/

/-- Produces `MonoSubPassage` reparameterizations `(φ₁, ψ₁, T₁)` and `(φ₂, ψ₂, T₂)` on `g.steps.law`
together with `capture_lt_firstTime_edge`, curve continuity/injectivity, and the no-common-subarc
property transferred from `P_ref.restrict E_cor_m` via `hac_p`! -/
theorem ae_gate_monoSubPassage_and_noSub {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (p : CorridorNestSpec g δ_col)
    {E_cor_m : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {Ψ : Fld p.obsWin → Curve × Curve} (hΨ_m : Measurable Ψ)
    (hΨ_g : ∀ᵐ h ∂g.steps.law,
      (Ψ (restrictField p.obsWin h)).1 =
        (((g.steps.line k g.x g.α h).map (translate (-g.x))).through p.nx.toNest.inner.edge.trace).map (translate g.x) ∧
      (Ψ (restrictField p.obsWin h)).2 =
        (((g.steps.line k g.y g.β h).map (translate (-g.y))).through p.ny.toNest.inner.edge.trace).map (translate g.y))
    (hTp_aem : AEMeasurable (fun h => coordField p.obsWin (f₀ h) (a₀ h) (chi k)
        (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k))))
      (((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m))
    (hac_p : (g.steps.law.map (restrictField p.obsWin)) ≪
      (((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m).map
        (fun h => coordField p.obsWin (f₀ h) (a₀ h) (chi k)
          (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k)))))
    (hEcor_noSub : ∀ᵐ h ∂((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m,
      let w := coordField p.obsWin (f₀ h) (a₀ h) (chi k)
        (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k)))
      ∀ (q₁ q₂ : ℚ), 0 < (q₁ : ℝ) → (q₁ : ℝ) < (q₂ : ℝ) → (q₂ : ℝ) < 1 →
        ∃ q : ℚ, (q₁ : ℝ) < (q : ℝ) ∧ (q : ℝ) < (q₂ : ℝ) ∧ (Ψ w).1.run q ∉ (Ψ w).2.trace) :
    ∀ᵐ h ∂g.steps.law,
      let a' := boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1
      let b' := boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2
      ∃ φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ, ∃ T₁ T₂ : ℝ,
        MonoSubPassage a' (g.first k h) φ₁ ψ₁ T₁ ∧
        MonoSubPassage b' (g.second k h) φ₂ ψ₂ T₂ ∧
        (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q → q.1 < T₁ ∧ q.2 < T₂) ∧
        ContinuousOn (g.second k h).pos (Ico 0 1) ∧ InjOn (g.second k h).pos (Ico 0 1) ∧
        ContinuousOn (g.first k h).pos (Ioo 0 1) ∧
        (∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ → ∃ u ∈ Ioo u₁ u₂, a'.pos u ∉ b'.pos '' Icc 0 1) := by
  let S_noSub : Set (Fld p.obsWin) :=
    ⋂ (q₁ : ℚ) (q₂ : ℚ) (_ : 0 < (q₁ : ℝ) ∧ (q₁ : ℝ) < (q₂ : ℝ) ∧ (q₂ : ℝ) < 1),
      ⋃ (q : ℚ) (_ : (q₁ : ℝ) < (q : ℝ) ∧ (q : ℝ) < (q₂ : ℝ)),
        {w | (Ψ w).1.run q ∉ (Ψ w).2.trace}
  have hS_noSub_m : MeasurableSet S_noSub := by
    refine MeasurableSet.iInter fun q₁ => MeasurableSet.iInter fun q₂ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_
    have hmem_m : MeasurableSet {w : Fld p.obsWin | (Ψ w).1.run q ∈ (Ψ w).2.trace} := by
      have heq : {w : Fld p.obsWin | (Ψ w).1.run q ∈ (Ψ w).2.trace} =
          ⋂ j : ℕ, ⋃ (r : ℚ) (_ : (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1),
            {w | CurveBorel.sdist ((Ψ w).2.run r) ((Ψ w).1.run q) < 1 / ((j : ℝ) + 1)} := by
        ext w; simp only [mem_setOf_eq, mem_iInter, mem_iUnion]; constructor
        · rintro ⟨t, ht, hteq⟩ j
          have hcs : Continuous (fun s : ℝ => CurveBorel.sdist ((Ψ w).2.run s) ((Ψ w).1.run q)) :=
            N17_2Moves.continuous_sdist.comp ((N17_2Window.continuous_run (Ψ w).2).prodMk continuous_const)
          obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1 hcs.continuousAt (1 / ((j : ℝ) + 1)) (by positivity)
          obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max 0 (t - δ / 2) < min 1 (t + δ / 2) from
            lt_min (max_lt zero_lt_one (by linarith [ht.2])) (max_lt (by linarith [ht.1]) (by linarith)))
          refine ⟨r, ⟨(le_max_left _ _).trans hr1.le, hr2.le.trans (min_le_left _ _)⟩, ?_⟩
          have hd := hδ_sub (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (0 : ℝ) (t - δ / 2)], by linarith [min_le_right (1 : ℝ) (t + δ / 2)]⟩)
          rw [hteq, CurveBorel.sdist_self, Real.dist_eq, sub_zero, abs_of_nonneg (CurveBorel.sdist_nonneg _ _)] at hd
          exact hd
        · intro hall
          choose r_j hrj_in hrj_d using fun j => by obtain ⟨r, hr, hd⟩ := hall j; exact ⟨r, hr, hd⟩
          obtain ⟨t, ht_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hrj_in
          have hlim1 := N17_2Moves.tendsto_sdist ((N17_2Window.continuous_run (Ψ w).2).continuousAt.tendsto.comp hφ_lim) tendsto_const_nhds
          have hlim2 : Tendsto (fun j => CurveBorel.sdist ((Ψ w).2.run (r_j (φ j))) ((Ψ w).1.run q)) atTop (𝓝 0) :=
            squeeze_zero (fun _ => CurveBorel.sdist_nonneg _ _)
              (fun j => (hrj_d (φ j)).le.trans (one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le j) 1)))
              tendsto_one_div_add_atTop_nhds_zero_nat
          exact ⟨t, ht_in, CurveBorel.eq_of_sdist_zero (tendsto_nhds_unique hlim1 hlim2)⟩
      rw [heq]
      exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
        measurableSet_lt (N17_2Moves.continuous_sdist.measurable.comp
          (((N1_1.measurable_run r).comp (measurable_snd.comp hΨ_m)).prodMk
            ((N1_1.measurable_run q).comp (measurable_fst.comp hΨ_m)))) measurable_const
    exact hmem_m.compl
  have hnoSub_ref : ∀ᵐ w ∂(((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m).map
      (fun h => coordField p.obsWin (f₀ h) (a₀ h) (chi k)
        (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k)))), w ∈ S_noSub := by
    refine (Measure.ae_map_iff hTp_aem hS_noSub_m).2 ?_
    filter_upwards [hEcor_noSub] with h hh
    simp only [S_noSub, mem_iInter, mem_iUnion, mem_setOf_eq]
    intro q₁ q₂ ⟨h1, h12, h2⟩
    obtain ⟨q, hq1, hq2, hqnot⟩ := hh q₁ q₂ h1 h12 h2
    exact ⟨q, ⟨hq1, hq2⟩, hqnot⟩
  have hnoSub_g : ∀ᵐ h ∂g.steps.law, restrictField p.obsWin h ∈ S_noSub :=
    ae_of_ae_map (N25_2.measurable_restrictField p.obsWin_sub_H).aemeasurable (hac_p.ae_le hnoSub_ref)
  have hgx_sim := ae_steps_line_simple hk hg.1.1 g.x g.α (freeAt_word_ready hk.1 hg.1.1 hg.1.2.2.1)
  have hgy_sim := ae_steps_line_simple hk hg.1.1 g.y g.β (freeAt_word_ready hk.1 hg.1.1 hg.1.2.2.2)
  filter_upwards [hΨ_g, hgx_sim, hgy_sim, hnoSub_g] with h ⟨hΨ1, hΨ2⟩ hcx hcy hno
  obtain ⟨hcx_s, hcx_0, hcx_1, hcx_H, hcx_fin⟩ := hcx
  obtain ⟨hcy_s, hcy_0, hcy_1, hcy_H, hcy_fin⟩ := hcy
  obtain ⟨φ₁, ψ₁, T₁, hM₁, hT₁_eq⟩ :=
    monoSubPassage_of_through_translate (k := k) (θ := g.α) p.nx hcx_s hcx_0 hcx_1 hcx_H hcx_fin
  obtain ⟨φ₂, ψ₂, T₂, hM₂, hT₂_eq⟩ :=
    monoSubPassage_of_through_translate (k := k) (θ := g.β) p.ny hcy_s hcy_0 hcy_1 hcy_H hcy_fin
  refine ⟨φ₁, ψ₁, φ₂, ψ₂, T₁, T₂, hΨ1.symm ▸ hM₁, hΨ2.symm ▸ hM₂, ?_,
    continuousOn_boundaryPassage_pos hcy_fin, injOn_boundaryPassage_pos hcy_s hcy_fin,
    (continuousOn_boundaryPassage_pos hcx_fin).mono Ioo_subset_Ico_self, ?_⟩
  · intro q hq hcap
    refine ⟨hT₁_eq ▸ capture_lt_firstTime_edge p.nx hcx_s hcx_0 hcx_1 hcx_H hq.1.1 hq.1.2.1 hcap.1,
            hT₂_eq ▸ capture_lt_firstTime_edge p.ny hcy_s hcy_0 hcy_1 hcy_H hq.2.1.1 hq.2.1.2.1 hcap.2⟩
  · intro u₁ hu₁ u₂ hu₂ hu12
    obtain ⟨q₁, hq1a, hq1b⟩ := exists_rat_btwn (show u₁ < (u₁ + u₂) / 2 from by linarith)
    obtain ⟨q₂, hq2a, hq2b⟩ := exists_rat_btwn (show (u₁ + u₂) / 2 < u₂ from by linarith)
    simp only [S_noSub, mem_iInter, mem_iUnion, mem_setOf_eq] at hno
    obtain ⟨q, ⟨hq1, hq2⟩, hqnot⟩ := hno q₁ q₂ ⟨hu₁.1.trans hq1a, hq1b.trans hq2a, hq2b.trans hu₂.2⟩
    refine ⟨(q : ℝ), ⟨hq1a.trans hq1, hq2.trans hq2b⟩, ?_⟩
    rintro ⟨v, hv, hveq⟩
    apply hqnot
    have hq_oo : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hu₁.1.trans (hq1a.trans hq1), (hq2.trans hq2b).trans hu₂.2⟩
    have hfin1 : (Ψ (restrictField p.obsWin h)).1.run q ≠ pole := by
      have h1 := (hΨ1.symm ▸ hM₁).hpos q ⟨hq_oo.1.le, hq_oo.2.le⟩
      intro hp'; rw [boundaryPassage] at h1; simp only [Function.comp_apply, hp'] at h1
      have hH := hcx_H ⟨((hΨ1.symm ▸ hM₁).φ_mem_Ioo hq_oo).1, (hΨ1.symm ▸ hM₁).φ_lt_one hq_oo.1.le hq_oo.2⟩
      obtain ⟨z, hzH, hze⟩ := hH; rw [boundaryPassage] at h1; simp only [Function.comp_apply, hze] at h1
      have : (0 : ℂ) = z := h1; rw [← this] at hzH; simp [H] at hzH
    have hfin2 : (Ψ (restrictField p.obsWin h)).2.run v ≠ pole := by
      rcases eq_or_lt_of_le hv.2 with rfl | hv1
      · intro hp'; rw [boundaryPassage] at hveq; simp only [Function.comp_apply, hp'] at hveq
        have h1 := (hΨ1.symm ▸ hM₁).hpos q ⟨hq_oo.1.le, hq_oo.2.le⟩
        have hH := hcx_H ⟨((hΨ1.symm ▸ hM₁).φ_mem_Ioo hq_oo).1, (hΨ1.symm ▸ hM₁).φ_lt_one hq_oo.1.le hq_oo.2⟩
        obtain ⟨z, hzH, hze⟩ := hH; rw [boundaryPassage] at h1; simp only [Function.comp_apply, hze] at h1
        have : z = 0 := h1.symm.trans hveq.symm; rw [this] at hzH; simp [H] at hzH
      · have h2 := (hΨ2.symm ▸ hM₂).hpos v ⟨hv.1, hv.2⟩
        intro hp'; rw [boundaryPassage] at h2; simp only [Function.comp_apply, hp'] at h2
        rcases eq_or_lt_of_le hv.1 with rfl | hv0
        · rw [(hΨ2.symm ▸ hM₂).hφ0] at h2
          have h1 := (hΨ1.symm ▸ hM₁).hpos q ⟨hq_oo.1.le, hq_oo.2.le⟩
          have hH := hcx_H ⟨((hΨ1.symm ▸ hM₁).φ_mem_Ioo hq_oo).1, (hΨ1.symm ▸ hM₁).φ_lt_one hq_oo.1.le hq_oo.2⟩
          obtain ⟨z, hzH, hze⟩ := hH; rw [boundaryPassage] at h1; simp only [Function.comp_apply, hze] at h1
          have hz0 : z = (g.y : ℂ) := by
            rw [← h1, ← hveq]; simp [boundaryPassage, h2, hcy_0, realPt]
          rw [hz0] at hzH; simp [H] at hzH
        · have hH := hcy_H ⟨((hΨ2.symm ▸ hM₂).φ_mem_Ioo ⟨hv0, hv1⟩).1, (hΨ2.symm ▸ hM₂).φ_lt_one hv.1 hv1⟩
          obtain ⟨z, hzH, hze⟩ := hH; rw [boundaryPassage] at h2; simp only [Function.comp_apply, hze] at h2
          have : (0 : ℂ) = z := h2; rw [← this] at hzH; simp [H] at hzH
    refine ⟨v, hv, ?_⟩
    rw [← N74_1Full.pt_value hfin1, ← N74_1Full.pt_value hfin2]
    exact congrArg pt hveq

/-- Discharges ALL FOUR agreement legs (`hseg_g`, `hagree_valid`, `hagree_cov`, `hagree_order`)
of `N27_4CorridorCaps.corridor_data_of_mixture` using ONE canonical `(φ₁_of h, φ₂_of h)` chosen
from `hmono_g`! -/
theorem corridor_agreement_bundle_of_mono {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (p : CorridorNestSpec g δ_col)
    {Ψ : Fld p.obsWin → Curve × Curve}
    (B_obs : LocalRecSpec p → Set (Fld p.obsWin))
    (R_obs : LocalRecSpec p → Fld p.obsWin → RecordCap)
    (seg_obs : LocalRecSpec p → Fld p.obsWin → Curve × Fld (hCap 2))
    (hB_m : ∀ j, MeasurableSet (B_obs j))
    (hseg_eq : ∀ j w, w ∈ B_obs j →
      (R_obs j w).valid e (boundaryPassage k g.α (Ψ w).1) (boundaryPassage k g.β (Ψ w).2) →
      MapsTo (R_obs j w).chart.f (points (hCap 2)) (points p.obsWin) ∧
      (R_obs j w).incoming ∈ unitInterval ∧ (R_obs j w).finish ∈ unitInterval ∧
      seg_obs j w = ((R_obs j w).segment (boundaryPassage k g.β (Ψ w).2),
        coordField (hCap 2) (R_obs j w).chart.f (R_obs j w).arg (chi k) (shift w (g.β * chi k))))
    (hval_g : ∀ j, ∀ᵐ h ∂g.steps.law.restrict (restrictField p.obsWin ⁻¹' B_obs j),
      (R_obs j (restrictField p.obsWin h)).valid e
        (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1)
        (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2))
    (hmono_g : ∀ᵐ h ∂g.steps.law,
      let a' := boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1
      let b' := boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2
      ∃ φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ, ∃ T₁ T₂ : ℝ,
        MonoSubPassage a' (g.first k h) φ₁ ψ₁ T₁ ∧
        MonoSubPassage b' (g.second k h) φ₂ ψ₂ T₂ ∧
        (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q → q.1 < T₁ ∧ q.2 < T₂) ∧
        ContinuousOn (g.second k h).pos (Ico 0 1) ∧ InjOn (g.second k h).pos (Ico 0 1) ∧
        ContinuousOn (g.first k h).pos (Ioo 0 1) ∧
        (∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ → ∃ u ∈ Ioo u₁ u₂, a'.pos u ∉ b'.pos '' Icc 0 1)) :
    ∃ R_lift : LocalRecSpec p → HField → RecordCap,
      (∀ j, ∀ᵐ h ∂g.steps.law.restrict (restrictField p.obsWin ⁻¹' B_obs j),
        seg_obs j (restrictField p.obsWin h) = ((R_lift j h).segment (g.second k h), (R_lift j h).field k g.β h)) ∧
      (∀ j, ∀ᵐ h ∂g.steps.law.restrict (restrictField p.obsWin ⁻¹' B_obs j),
        (R_obs j (restrictField p.obsWin h)).valid e (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1)
            (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2) →
          (R_lift j h).valid e (g.first k h) (g.second k h)) ∧
      (∀ᵐ h ∂g.steps.law,
        (∀ j, restrictField p.obsWin h ∈ B_obs j →
          (R_obs j (restrictField p.obsWin h)).valid e (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1)
            (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2)) →
        (∀ q ∈ (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1).gateContacts
            (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2),
          p.captures (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1)
            (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2) q →
          ∃ j, restrictField p.obsWin h ∈ B_obs j ∧
            (R_obs j (restrictField p.obsWin h)).covers (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1)
              (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2) q.1 q.2) →
        ∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q →
          ∃ j, restrictField p.obsWin h ∈ B_obs j ∧ (R_lift j h).covers (g.first k h) (g.second k h) q.1 q.2) ∧
      (∀ K : ℕ → Set ℂ, ∀ᵐ h ∂g.steps.law,
        ((∀ q ∈ (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1).gateContacts
              (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2),
            p.captures (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1)
              (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2) q →
            (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1).onSide
              (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2) q.1 q.2 e ∧
            (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1).signed
              (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2) k q.1 q.2 e (g.height k) ∧
            (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1).noCommonNear
              (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2) q.1 q.2 ∧
            (∀ n, ¬ (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1).returning q.1 (K n) ∧
              ¬ (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2).returning q.2 (K n))) ∧
          (∀ q₁ ∈ (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1).gateContacts
              (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2),
            ∀ q₂ ∈ (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1).gateContacts
              (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2),
            p.captures (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1)
              (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2) q₁ →
            p.captures (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1)
              (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2) q₂ →
            (q₁.1 ≤ q₂.1 ↔ q₁.2 ≤ q₂.2))) →
        (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q →
            (g.first k h).onSide (g.second k h) q.1 q.2 e ∧
            (g.first k h).signed (g.second k h) k q.1 q.2 e (g.height k) ∧
            (g.first k h).noCommonNear (g.second k h) q.1 q.2 ∧
            (∀ n, ¬ (g.first k h).returning q.1 (K n) ∧ ¬ (g.second k h).returning q.2 (K n))) ∧
          (∀ q₁ ∈ (g.first k h).gateContacts (g.second k h),
            ∀ q₂ ∈ (g.first k h).gateContacts (g.second k h),
            p.captures (g.first k h) (g.second k h) q₁ →
            p.captures (g.first k h) (g.second k h) q₂ →
            (q₁.1 ≤ q₂.1 ↔ q₁.2 ≤ q₂.2))) := by
  have hπ_m := N25_2.measurable_restrictField p.obsWin_sub_H
  let P_m : HField → Prop := fun h =>
    let a' := boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1
    let b' := boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2
    ∃ φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ, ∃ T₁ T₂ : ℝ,
      MonoSubPassage a' (g.first k h) φ₁ ψ₁ T₁ ∧
      MonoSubPassage b' (g.second k h) φ₂ ψ₂ T₂ ∧
      (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q → q.1 < T₁ ∧ q.2 < T₂) ∧
      ContinuousOn (g.second k h).pos (Ico 0 1) ∧ InjOn (g.second k h).pos (Ico 0 1) ∧
      ContinuousOn (g.first k h).pos (Ioo 0 1) ∧
      (∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ → ∃ u ∈ Ioo u₁ u₂, a'.pos u ∉ b'.pos '' Icc 0 1)
  let φ₁_of : HField → ℝ → ℝ := fun h => if hex : P_m h then hex.choose else id
  let φ₂_of : HField → ℝ → ℝ := fun h => if hex : P_m h then hex.choose_spec.choose_spec.choose else id
  let R_lift : LocalRecSpec p → HField → RecordCap := fun j h =>
    (R_obs j (restrictField p.obsWin h)).reparamTimes (φ₁_of h) (φ₂_of h)
  refine ⟨R_lift, fun j => ?_, fun j => ?_, ?_, fun K => ?_⟩
  · filter_upwards [ae_restrict_mem (hπ_m (hB_m j)), ae_restrict_of_ae hmono_g, hval_g j] with h hB hex hval
    have hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hφ1 : φ₁_of h = hex.choose := dif_pos hex
    have hφ2 : φ₂_of h = hex.choose_spec.choose_spec.choose := dif_pos hex
    obtain ⟨hmaps, hinc, hfin, hseg⟩ := hseg_eq j (restrictField p.obsWin h) hB hval
    simp only [R_lift, hφ1, hφ2, hseg]
    apply Prod.ext
    · exact (hspec.2.1.recordCap_segment_reparam (R_obs j (restrictField p.obsWin h)) hinc hfin).symm
    · unfold RecordCap.field RecordCap.reparamTimes
      exact (coordField_congr_restrict p.obsWin_sub_H hmaps (fun _ _ => rfl) (fun _ _ => rfl)
        (g.β * chi k) h).symm
  · filter_upwards [ae_restrict_of_ae hmono_g] with h hex hval
    have hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hφ1 : φ₁_of h = hex.choose := dif_pos hex
    have hφ2 : φ₂_of h = hex.choose_spec.choose_spec.choose := dif_pos hex
    simp only [R_lift, hφ1, hφ2]
    exact (corridor_agreement_of_monoSubPassage p hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
      hspec.2.2.2.2.1 hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2).1 _ hval
  · filter_upwards [hmono_g] with h hex hBval hcov
    have hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hφ1 : φ₁_of h = hex.choose := dif_pos hex
    have hφ2 : φ₂_of h = hex.choose_spec.choose_spec.choose := dif_pos hex
    have hres := (corridor_agreement_of_monoSubPassage p hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
      hspec.2.2.2.2.1 hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2).2.1
      (fun j => restrictField p.obsWin h ∈ B_obs j) (fun j => R_obs j (restrictField p.obsWin h)) hBval hcov
    intro q hq hcap
    obtain ⟨j, hjB, hjcov⟩ := hres q hq hcap
    exact ⟨j, hjB, by simpa only [R_lift, hφ1, hφ2] using hjcov⟩
  · filter_upwards [hmono_g] with h hex hord
    have hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    exact (corridor_agreement_of_monoSubPassage p hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
      hspec.2.2.2.2.1 hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2).2.2 K hord

/-! ### 4. Concrete countable local-disk `RecordCap` family `(B_obs, R_obs, seg_obs)` and `href_ac` -/

/-- Builds `(B_obs, R_obs, seg_obs)` over `LocalRecSpec p` purely on `Fld p.obsWin` from `(Ψ w, w)`,
and proves `hB_m`, `hseg_m`, `hseg_eq`, `href_ac`, `href_valid`, and `href_cov` on `P_ref.restrict E_cor_m`
using `N27_4LocalRecMeas` (`localRec_Bobs`/`localRec_Robs`/`localRec_segObs`),
`N27_4StoppedAc` (`ae_stopped_corridor_valid_and_ac`), and `N27_4LocalRecCover` (`exists_localRecSpec_covering_contact`)! -/
theorem build_localRecCap_family_and_ac {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (p : CorridorNestSpec g δ_col)
    {E_cor_m : Set HField} (hEcor_m : MeasurableSet E_cor_m)
    {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {Ψ : Fld p.obsWin → Curve × Curve} (hΨ_m : Measurable Ψ)
    (hTp_aem : AEMeasurable (fun h : HField =>
      coordField p.obsWin (f₀ h) (a₀ h) (chi k)
        (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k))))
      (((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m))
    (hfib_slice_all : ∀ (j : LocalRecSpec p) (S_null : Set (Curve × Fld (hCap 2))),
      MeasurableSet S_null →
      localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)) S_null = 0 →
      ∀ᵐ h ∂(((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m),
        let T_p := coordField p.obsWin (f₀ h) (a₀ h) (chi k)
          (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k)))
        T_p ∈ localRec_Bobs Ψ e j →
        ∃ (q_x : ℚ) (x_q : ℝ) (f₀' f₀Inv Φ_q Φ_qInv : ℂ → ℂ) (a₀' α_q : ℂ → ℝ) (U_q : Set ℂ)
          (h_B h_q : HField) (Q_q : Stage),
          let d := e.sign * g.height k
          let w_q := stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)
          let N := N6_3Nest.semiNest 1
          let castCap : Fld N.middle.inside → Fld (hCap 2) := fun u =>
            (show N.middle.inside = hCap 2 by change hCap (2 * 1) = hCap 2; norm_num) ▸ u
          (T_p = coordField p.obsWin f₀' a₀' (chi k) h_B) ∧
          (1 < e.opp.sign * x_q) ∧
          (Q_q.generated ∧ Continuous Q_q.W ∧ Q_q.W 0 = 0 ∧ Q_q.life = ⊤ ∧
            SimpleStage Q_q ∧
            (∀ r : ℝ≥0, 0 < r → (Q_q.η r).im = 0 → 1 < e.opp.sign * (Q_q.η r).re)) ∧
          (∀ (τ_rec : ℝ≥0) (L_tr : Launch) (x_q' : ℝ),
            Q_q.landingEnd w_q e.opp (d / lam k - 2) τ_rec →
            L_tr.word = Q_q.reword w_q τ_rec →
            L_tr.word = stoppedSxWord e.opp 0 x_q' (d / lam k - 2) →
            0 < e.opp.sign * x_q' →
            L_tr.valid N →
            L_tr.wall 0 = 0 →
            (∀ x ∈ Ioo N.outer.l N.outer.r, |L_tr.wall x| < |x_q'|) →
            (∀ x ∈ Ioo N.outer.l N.outer.r,
              Tendsto L_tr.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)) →
            DifferentiableOn ℂ (localCoord L_tr.embed) (Metric.ball 0 4) →
            (∀ z ∈ halfDisk 4, Φ_q (f₀' (localRec_F Ψ j T_p z)) ∈ (N37_3.lchart Q_q.toDrive.realDriver τ_rec).dom ∧
              localCoord L_tr.embed z = (N37_3.lchart Q_q.toDrive.realDriver τ_rec).1 (Φ_q (f₀' (localRec_F Ψ j T_p z)))) →
            (∀ z ∈ halfDisk 2, L_tr.arg z = vertDerivArgLift (deriv (localCoord L_tr.embed)) z) →
            (L_tr.segment N (Q_q.liftedFuture τ_rec),
             castCap (L_tr.localField N k (Q_q.active k h_q τ_rec))) ∉ S_null) ∧
          (∃ (τ_rec : ℝ≥0) (L_tr : Launch) (x_q' : ℝ),
            Q_q.landingEnd w_q e.opp (d / lam k - 2) τ_rec ∧
            L_tr.word = Q_q.reword w_q τ_rec ∧
            L_tr.word = stoppedSxWord e.opp 0 x_q' (d / lam k - 2) ∧
            0 < e.opp.sign * x_q' ∧
            L_tr.valid N ∧
            L_tr.wall 0 = 0 ∧
            (∀ x ∈ Ioo N.outer.l N.outer.r, |L_tr.wall x| < |x_q'|) ∧
            (∀ x ∈ Ioo N.outer.l N.outer.r,
              Tendsto L_tr.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)) ∧
            DifferentiableOn ℂ (localCoord L_tr.embed) (Metric.ball 0 4) ∧
            (∀ z ∈ halfDisk 4, Φ_q (f₀' (localRec_F Ψ j T_p z)) ∈ (N37_3.lchart Q_q.toDrive.realDriver τ_rec).dom ∧
              localCoord L_tr.embed z = (N37_3.lchart Q_q.toDrive.realDriver τ_rec).1 (Φ_q (f₀' (localRec_F Ψ j T_p z)))) ∧
            (∀ z ∈ halfDisk 2, L_tr.arg z = vertDerivArgLift (deriv (localCoord L_tr.embed)) z) ∧
            (localRec_Robs Ψ j T_p).valid e (boundaryPassage k g.α (Ψ T_p).1) (boundaryPassage k g.β (Ψ T_p).2) ∧
            localRec_segObs Ψ e k j T_p =
              (L_tr.segment N (Q_q.liftedFuture τ_rec),
               castCap (L_tr.localField N k (Q_q.active k h_q τ_rec)))))
    (href_cov_in : ∀ᵐ h ∂(((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m),
      let T_p := coordField p.obsWin (f₀ h) (a₀ h) (chi k)
        (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k)))
      let a := boundaryPassage k g.α (Ψ T_p).1
      let b := boundaryPassage k g.β (Ψ T_p).2
      ∀ q ∈ a.gateContacts b, p.captures a b q →
        ∃ j : LocalRecSpec p, T_p ∈ localRec_Bobs Ψ e j ∧ (localRec_Robs Ψ j T_p).covers a b q.1 q.2) :
    let d := e.sign * g.height k
    let c_shift := e.select (-g.β * chi k) (-d - g.β * chi k)
    let P_ref := (refWordL k d).field k
    let T_p : HField → Fld p.obsWin := fun h => coordField p.obsWin (f₀ h) (a₀ h) (chi k) (shift h c_shift)
    ∃ (B_obs : LocalRecSpec p → Set (Fld p.obsWin))
      (R_obs : LocalRecSpec p → Fld p.obsWin → RecordCap)
      (seg_obs : LocalRecSpec p → Fld p.obsWin → Curve × Fld (hCap 2)),
      (∀ j, MeasurableSet (B_obs j)) ∧
      (∀ j, Measurable (seg_obs j)) ∧
      (∀ j w, w ∈ B_obs j →
        (R_obs j w).valid e (boundaryPassage k g.α (Ψ w).1) (boundaryPassage k g.β (Ψ w).2) →
        MapsTo (R_obs j w).chart.f (points (hCap 2)) (points p.obsWin) ∧
        (R_obs j w).incoming ∈ unitInterval ∧ (R_obs j w).finish ∈ unitInterval ∧
        seg_obs j w = ((R_obs j w).segment (boundaryPassage k g.β (Ψ w).2),
          coordField (hCap 2) (R_obs j w).chart.f (R_obs j w).arg (chi k) (shift w (g.β * chi k)))) ∧
      (∀ j,
        ((P_ref.restrict (E_cor_m ∩ T_p ⁻¹' B_obs j)).map (seg_obs j ∘ T_p)) ≪
          localReference k (Word.one e.opp 0 (d / lam k - 2))) ∧
      (∀ j, ∀ᵐ h ∂P_ref.restrict E_cor_m,
        T_p h ∈ B_obs j →
          (R_obs j (T_p h)).valid e (boundaryPassage k g.α (Ψ (T_p h)).1) (boundaryPassage k g.β (Ψ (T_p h)).2)) ∧
      (∀ᵐ h ∂P_ref.restrict E_cor_m,
        let a := boundaryPassage k g.α (Ψ (T_p h)).1
        let b := boundaryPassage k g.β (Ψ (T_p h)).2
        ∀ q ∈ a.gateContacts b, p.captures a b q →
          ∃ j, T_p h ∈ B_obs j ∧ (R_obs j (T_p h)).covers a b q.1 q.2) := by
  intro d c_shift P_ref T_p
  refine ⟨localRec_Bobs Ψ e, localRec_Robs Ψ, localRec_segObs Ψ e k,
    fun j => measurableSet_localRec_Bobs Ψ hΨ_m e j,
    fun j => measurable_localRec_segObs Ψ hΨ_m e k j,
    fun j w hw hval => localRec_segObs_eq Ψ e k j hw hval,
    fun j => (ae_stopped_corridor_valid_and_ac hk hg p Ψ hΨ_m j hEcor_m hTp_aem (hfib_slice_all j)).2,
    fun j => (ae_stopped_corridor_valid_and_ac hk hg p Ψ hΨ_m j hEcor_m hTp_aem (hfib_slice_all j)).1,
    href_cov_in⟩

end IGBlueprint.Lib.N27_4
