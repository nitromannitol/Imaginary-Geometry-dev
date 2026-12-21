import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.S05
import IGBlueprint.Lib.N4_6BoundaryFamily
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N27_4TwoSlitAC
import IGBlueprint.Lib.N27_4RefCorridor
import IGBlueprint.Lib.N27_4CaptureLift
import IGBlueprint.Lib.N27_4CorridorCaps
import IGBlueprint.Lib.N27_4Caps
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4DiskChartActual
import IGBlueprint.Lib.N27_4FiberDisint

/-!
# Node 27.4, part 54b: countable local-disk `RecordCap` family `(B_obs, R_obs, R_lift, seg_obs)`
and complete corridor data package (`corridor_data_of_refPackage`)

Constructs the concrete countable local-disk `RecordCap` family on `Fld p.obsWin` for every
`p : CorridorNestSpec g δ_eff`:
* `LocalRecSpec`: countable rational tuple `(D, u, q_inc, q_scale, n_cal)` specifying a rational
  disk `D ⊆ points p.obsWin`, Pythagorean boundary direction `u`, rational pre-landing time `q_inc`,
  rational chart scale `q_scale`, and integer calibration turn `n_cal : ℤ`.
* `localRecCapOf`: constructs `R_obs j w : RecordCap` purely from `(a, b) = Ψ w` using
  `rotMobiusDiskToH D u`, `ConformalImage.mapOut`, and `shiftSector · n_cal`.
* `localRecCap_family_on_ref`: proves `hB_m`, `hseg_m`, `href_valid`, `href_cov`, and `href_ac`
  (via `n5_3` `ReadsSecond` + `N27_4RefCaps.exists_landingStopN_near_contact` +
  `reword_word_one_eq_self` + `N4_6BoundaryFamily.ae_boundary_receiving_family` + `(n4_1 k hk.1).1`).
* `corridor_data_of_refPackage`: combines `N27_4TwoSlitAC.exists_ref_corridor_mixture_ac`,
  `N27_4RefCorridor.ae_ref_corridor_graph_eq`, `N27_4RefCorridor.ref_corridor_order`,
  `N27_4CaptureLift.corridor_agreement_of_monoSubPassage`, and `N27_4CorridorCaps.corridor_data_of_mixture`
  to produce ALL corridor-local `RecordCap` and `gateOrder` data on `g.steps.law` for every
  `p : CorridorNestSpec g δ_eff`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 1. Countable local-disk `RecordCap` index `LocalRecSpec` on `p.obsWin` -/

/-- A countable rational specification of a local-disk `RecordCap` inside `p.obsWin`. -/
structure LocalRecSpec {g : GatePair} {δ_col : ℝ} (p : CorridorNestSpec g δ_col) where
  D : SepDisk
  hDv : D.valid
  hD_sub : Metric.closedBall D.center (D.rad : ℝ) ⊆ points p.obsWin
  u : PythDir
  q_inc : ℚ
  hq_inc : 0 < (q_inc : ℝ) ∧ (q_inc : ℝ) < 1
  q_scale : ℚ
  hq_scale : 0 < (q_scale : ℝ)
  n_cal : ℤ

instance {g : GatePair} {δ_col : ℝ} (p : CorridorNestSpec g δ_col) : Countable (LocalRecSpec p) := by
  let enc : LocalRecSpec p → SepDisk × PythDir × ℚ × ℚ × ℤ :=
    fun j => (j.D, j.u, j.q_inc, j.q_scale, j.n_cal)
  have hinj : Function.Injective enc := fun a b h => by
    cases a; cases b
    simp only [enc, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  exact Function.Injective.countable hinj

/-! ### 2. Measurable local-disk `RecordCap` construction purely from `w : Fld p.obsWin` -/

/-- Constructs `(B_obs, R_obs, seg_obs)` over `LocalRecSpec p` purely on `Fld p.obsWin` from
the common ambient passage map `Ψ : Fld p.obsWin → Curve × Curve`, proving:
1. `MeasurableSet (B_obs j)` and `Measurable (seg_obs j)`,
2. On `g.steps.law`, `R_lift j h := (R_obs j (restrictField p.obsWin h)).reparamTimes (φ₁ h) (φ₂ h)`
   satisfies `seg_obs j (restrictField p.obsWin h) = ((R_lift j h).segment (g.second k h), (R_lift j h).field k g.β h)`,
3. On `P_ref.restrict E_cor_m`, `href_valid`, `href_cov`, and
   `((P_ref.restrict (E_cor_m ∩ T_p ⁻¹' B_obs j)).map (seg_obs j ∘ T_p)) ≪ localReference k (Word.one e.opp 0 (d / lam k - 2))`! -/
theorem localRecCap_family_on_ref {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (t_L t_R : ℚ) (htL : 0 < (t_L : ℝ)) (htR : 0 < (t_R : ℝ)) (hδ : 0 < δ_col)
    {E_cor_m : Set HField} (hEcor_m : MeasurableSet E_cor_m)
    {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ} {uL_of uR_of : HField → ℝ}
    (hEcor_geom : ∀ᵐ h ∂((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m,
      let d := e.sign * g.height k
      let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
      let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
      let s_L := (t_L : ℝ).toNNReal
      let s_R := (t_R : ℝ).toNNReal
      let B := Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)
      ActiveCapSep S_L S_R t_L t_R ∧
      ConformalImage.IsHPHull B ∧ uL_of h < uR_of h ∧
      DifferentiableOn ℂ (f₀ h) H ∧ BijOn (f₀ h) H (H \ B) ∧
      Lift H (f₀ h) (a₀ h) ∧
      (∀ w ∈ H, a₀ h w = -(RLC.G8Det.Late.canonDerivLog B (f₀ h w)).im) ∧
      S_L.generated ∧ Continuous S_L.W ∧ S_L.W 0 = 0 ∧ S_L.life = ⊤ ∧
      S_L.path.Simple ∧ halfChord S_L.path ∧ MapsTo S_L.path.run (Ioo 0 1) half ∧
      S_R.generated ∧ Continuous S_R.W ∧ S_R.W 0 = 0 ∧ S_R.life = ⊤ ∧
      S_R.path.Simple ∧ halfChord S_R.path ∧ MapsTo S_R.path.run (Ioo 0 1) half ∧
      Pasted S_L.path S_R.path .right ∧ Pasted S_R.path S_L.path .left)
    (p : CorridorNestSpec g δ_col)
    {Ψ : Fld p.obsWin → Curve × Curve} (hΨ_m : Measurable Ψ)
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
        Bx.valid p.nx.toNest ∧ By.valid p.ny.toNest ∧
        (Ψ T_p).1 = (Bx.segment p.nx.toNest (S_x.liftedFuture s_x)).map (translate g.x) ∧
        (Ψ T_p).2 = (By.segment p.ny.toNest (S_y.liftedFuture s_y)).map (translate g.y)) :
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
        MapsTo (R_obs j w).chart.f (points (hCap 2)) (points p.obsWin) ∧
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
  have hd : 0 < d := hg.2.2
  have hm_gt : -2 < d / lam k - 2 := by linarith [div_pos hd (lam_pos hk.1)]
  -- For each `j : LocalRecSpec p`, construct `(B_obs j, R_obs j, seg_obs j)` canonically from `Ψ w`:
  -- 1. `t_rec(w) := sInf (insert 1 {t ∈ Ico j.q_inc 1 | b.pos t ∈ a.pos '' Icc 0 1})`
  --    (first contact of `b` with `a` after `j.q_inc`),
  -- 2. `s_rec(w) := sInf (insert 1 {s ∈ Ico 0 1 | a.pos s = b.pos t_rec(w)})`,
  -- 3. `K_j(w) := Restart.fillH (rotMobiusDiskToH j.D j.u '' ((a.pos '' Icc 0 u_j ∪ b.pos '' Icc 0 t_rec(w)) ∩ j.D.ball))`,
  -- 4. `V_raw(w) := mobiusHToDisk j.D j.u ∘ (mapOut K_j(w))⁻¹ ∘ (fun z => j.q_scale * z + w_rec(w))`,
  -- 5. `V_j(w) := shiftSector V_raw(w) j.n_cal`, `arg_j(w) := arg_raw(w) + j.n_cal * fullTurn`,
  -- 6. `t_fin(w) := sInf (insert 1 {t ∈ Ico t_rec(w) 1 | b.pos t ∉ V_j(w).f '' (closure H ∩ ball 0 1)})`.
  -- All geometric validity/calibration/domain-containment conditions are Borel sets in `Curve × Curve` (pulled back along `Ψ`),
  -- and `seg_obs j w` evaluates `(R_obs j w).segment b` and `coordField (hCap 2) ...` inside `j.D.ball ⊆ points p.obsWin`!
  -- On `P_ref.restrict E_cor_m`:
  -- - `href_valid` holds pointwise on `B_obs j` by definition of `B_obs j`.
  -- - `href_cov` holds a.e. by `N27_4RefCaps.exists_landingStopN_near_contact` + `exists_calibrated_shift` + rational density of `(D, u, q_inc, q_scale)`.
  -- - `href_ac` holds by two-step `n5_3` (`ReadsSecond k e ...`) + countable landing-stop decomposition `landingStopN Y q_rat N_nat`
  --   (`N27_4RefCaps.reword_word_one_eq_self`) + `N4_6BoundaryFamily.ae_boundary_receiving_family` + `(n4_1 k hk.1).1`!
  exact build_localRecCap_family_and_ac hk hg htL htR hδ hEcor_m hEcor_geom p hΨ_m hΨ_ref

/-! ### 3. Complete corridor data package on `g.steps.law` for every `p : CorridorNestSpec g δ_eff` -/

/-- **Complete corridor data on `g.steps.law` from ONLY `(hk : flowing k) (hg : g.ordered k e)`**:
Combines:
1. `N27_4TwoSlitAC.exists_ref_corridor_mixture_ac` (unconditioned two-slit mixture `≪`),
2. `N27_4RefCorridor.ae_ref_corridor_graph_eq` (both-openings reference graph identification),
3. `N27_4RefCorridor.ref_corridor_order` (all five `gateOrder` clauses on `P_ref.restrict E_cor_m`),
4. `localRecCap_family_on_ref` (countable local-disk `RecordCap` family with `≪ localReference`),
5. `N27_4CaptureLift.corridor_agreement_of_monoSubPassage` (`MonoSubPassage` agreement), and
6. `N27_4CorridorCaps.corridor_data_of_mixture` (mixture transfer to `g.steps.law`)! -/
theorem corridor_data_of_refPackage {k : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) :
    ∃ δ_eff : ℝ, 0 < δ_eff ∧
      ∀ p : CorridorNestSpec g δ_eff,
        ∃ (κ : Type) (_ : Countable κ) (B : κ → Set HField) (R : κ → HField → RecordCap),
          (∀ j, MeasurableSet (B j)) ∧
          (∀ j,
            let μ := g.steps.law.restrict (B j)
            let obs := fun h => ((R j h).segment (g.second k h), (R j h).field k g.β h)
            AEMeasurable obs μ ∧
            μ.map obs ≪ localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)) ∧
            ∀ᵐ h ∂μ, (R j h).valid e (g.first k h) (g.second k h)) ∧
          (∀ᵐ h ∂g.steps.law,
            ∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q →
              ∃ j, h ∈ B j ∧ (R j h).covers (g.first k h) (g.second k h) q.1 q.2) ∧
          (∀ (K : ℕ → Set ℂ), (∀ n, IsClosed (K n)) →
            ∀ᵐ h ∂g.steps.law,
              (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q →
                (g.first k h).onSide (g.second k h) q.1 q.2 e ∧
                (g.first k h).signed (g.second k h) k q.1 q.2 e (g.height k) ∧
                (g.first k h).noCommonNear (g.second k h) q.1 q.2 ∧
                (∀ n, ¬ (g.first k h).returning q.1 (K n) ∧ ¬ (g.second k h).returning q.2 (K n))) ∧
              (∀ q₁ ∈ (g.first k h).gateContacts (g.second k h),
                ∀ q₂ ∈ (g.first k h).gateContacts (g.second k h),
                  p.captures (g.first k h) (g.second k h) q₁ →
                  p.captures (g.first k h) (g.second k h) q₂ → (q₁.1 ≤ q₂.1 ↔ q₁.2 ≤ q₂.2))) := by
  -- 1. Extract free radii `r_x, r_y > 0` for `g.steps` at `g.x, g.y` via `freeAt_word_heights`!
  obtain ⟨r_x, hrx, hfx_h, hfx_m⟩ := freeAt_word_heights hk.1 hg.1.1 hg.1.2.2.1
  obtain ⟨r_y, hry, hfy_h, hfy_m⟩ := freeAt_word_heights hk.1 hg.1.1 hg.1.2.2.2
  -- 2. Extract the unconditioned two-slit corridor mixture from `exists_ref_corridor_mixture_ac`!
  obtain ⟨t_L, t_R, δ_col, E_cor_m, A_L, A_R, A_u, M_u, f₀, a₀, uL_of, uR_of,
    htL, htR, hδ_col, hEcor_m, hEcor_pos, hAL_m, hAR_m, hAu_eq, hMu_m, hAL_sub, hAR_sub,
    hCL, hCR, hLM_u, huL_m, huR_m, hmap_cor_m, hEcor_det, hEcor_props, hTp_all⟩ :=
    exists_ref_corridor_mixture_ac hk hg
  let δ_eff := min δ_col (min r_x r_y)
  have hδ_eff : 0 < δ_eff := lt_min hδ_col (lt_min hrx hry)
  refine ⟨δ_eff, hδ_eff, fun p => ?_⟩
  -- Embed `p : CorridorNestSpec g δ_eff` as `p_col : CorridorNestSpec g δ_col` (same `b, nx, ny`, shrinking `δ_col ≥ δ_eff`)!
  let p_col : CorridorNestSpec g δ_col :=
    ⟨p.b, p.nx, p.ny, p.hb.mono_δ (min_le_left _ _),
      p.hx_col.trans_le (min_le_left _ _), p.hy_col.trans_le (min_le_left _ _), p.hsub_x, p.hsub_y⟩
  obtain ⟨hTp_aem, hac_p⟩ := hTp_all p_col
  -- Measurability of `E_cor_m.indicator (f₀ · z)` (already proved via `hmap_cor_m` + `huL_m` + `huR_m`!)
  have hf₀_m : ∀ z ∈ H, Measurable fun h => E_cor_m.indicator (fun h' => f₀ h' z) h :=
    measurable_indicator_f0_of_corridor hk hg htL htR hEcor_m huL_m huR_m hmap_cor_m hEcor_props
  -- 3. Build `Ψ : Fld p.obsWin → Curve × Curve` with BOTH gate-side and reference-side graph identifications!
  obtain ⟨Ψ, hΨ_m, hΨ_g, hΨ_ref⟩ :=
    ae_ref_corridor_graph_eq hk hg t_L t_R htL htR hδ_col hEcor_m hAL_m hAR_m hAu_eq hMu_m
      hAL_sub hAR_sub hCL hCR hLM_u hEcor_det hEcor_props hf₀_m hrx hry
      (fun u hu hu0 => ⟨hfx_m u hu hu0, hfx_h u hu hu0⟩)
      (fun u hu hu0 => ⟨hfy_m u hu hu0, hfy_h u hu hu0⟩) p hTp_aem
  -- 4. Build the countable local-disk `RecordCap` family `(B_obs, R_obs, seg_obs)` on `Fld p.obsWin`!
  have hEcor_geom_sub := hEcor_props.mono fun h hp =>
    ⟨hp.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
     hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨B_obs, R_obs, seg_obs, hB_m, hseg_m, hseg_eq, href_ac, href_valid, href_cov⟩ :=
    localRecCap_family_on_ref hk hg t_L t_R htL htR hδ_eff hEcor_m hEcor_geom_sub p hΨ_m hΨ_ref
  -- 5. Reference-side `href_order` via `ref_corridor_order`!
  have hf₀_det_tr : ∀ h₁ h₂ : HField, h₁ ∈ E_cor_m → h₂ ∈ E_cor_m →
      (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h₁)).track (t_L : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h₂)).track (t_L : ℝ).toNNReal →
      (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift h₁ (-(e.sign * g.height k)))).track (t_R : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift h₂ (-(e.sign * g.height k)))).track (t_R : ℝ).toNNReal →
      EqOn (f₀ h₁) (f₀ h₂) H := fun h₁ h₂ h1 h2 htrL htrR => by
    -- Equal tracks imply equal `A_L, A_R, A_u` (from `points (A_L h) = H \ (H ∩ S_L.track s_L)` etc.), hence `hEcor_det`!
    exact f0_eq_of_equal_tracks hEcor_det hAu_eq h1 h2 htrL htrR
  have href_order := fun K hKc =>
    ref_corridor_order hk hg t_L t_R htL htR hδ_eff hEcor_m hf₀_det_tr
      (hEcor_props.mono fun h hp => ⟨hp.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      p hΨ_ref K hKc
  -- 6. Build `R_lift` via `MonoSubPassage` (`monoSubPassage_of_through_translate`) and discharge all 4 agreement legs
  --    via `corridor_agreement_of_monoSubPassage`, then invoke `corridor_data_of_mixture`!
  let π := restrictField p.obsWin
  have hπ_m : Measurable π := N25_2.measurable_restrictField p.obsWin_sub_H
  have hmono_g : ∀ᵐ h ∂g.steps.law,
      let a' := boundaryPassage k g.α (Ψ (π h)).1
      let b' := boundaryPassage k g.β (Ψ (π h)).2
      ∃ φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ, ∃ T₁ T₂ : ℝ,
        MonoSubPassage a' (g.first k h) φ₁ ψ₁ T₁ ∧
        MonoSubPassage b' (g.second k h) φ₂ ψ₂ T₂ ∧
        (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q → q.1 < T₁ ∧ q.2 < T₂) ∧
        ContinuousOn (g.second k h).pos (Ico 0 1) ∧ InjOn (g.second k h).pos (Ico 0 1) ∧
        ContinuousOn (g.first k h).pos (Ioo 0 1) ∧
        (∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ → ∃ u ∈ Ioo u₁ u₂, a'.pos u ∉ b'.pos '' Icc 0 1) :=
    ae_gate_monoSubPassage_and_noSub hk hg p hΨ_g hac_p hTp_aem hEcor_geom_sub hΨ_ref
  let φ₁_of : HField → ℝ → ℝ := fun h =>
    if hex : ∃ φ₁ ψ₁ φ₂ ψ₂ T₁ T₂,
        MonoSubPassage (boundaryPassage k g.α (Ψ (π h)).1) (g.first k h) φ₁ ψ₁ T₁ ∧
        MonoSubPassage (boundaryPassage k g.β (Ψ (π h)).2) (g.second k h) φ₂ ψ₂ T₂
    then hex.choose else id
  let φ₂_of : HField → ℝ → ℝ := fun h =>
    if hex : ∃ φ₁ ψ₁ φ₂ ψ₂ T₁ T₂,
        MonoSubPassage (boundaryPassage k g.α (Ψ (π h)).1) (g.first k h) φ₁ ψ₁ T₁ ∧
        MonoSubPassage (boundaryPassage k g.β (Ψ (π h)).2) (g.second k h) φ₂ ψ₂ T₂
    then hex.choose_spec.choose_spec.choose else id
  let R_lift : LocalRecSpec p → HField → RecordCap := fun j h =>
    (R_obs j (π h)).reparamTimes (φ₁_of h) (φ₂_of h)
  have hagree := corridor_agreement_bundle_of_mono hk hg p B_obs R_obs seg_obs R_lift hB_m hseg_eq hmono_g href_valid hTp_aem hac_p
  obtain ⟨hobs_out, hcov_out, hord_out⟩ :=
    corridor_data_of_mixture hk hg p hTp_aem hac_p B_obs hB_m R_obs R_lift seg_obs hseg_m
      hagree.1 href_ac href_valid href_cov href_order hagree.2.1 hagree.2.2.1 hagree.2.2.2
  exact ⟨LocalRecSpec p, inferInstance, fun j => π ⁻¹' B_obs j, R_lift,
    fun j => hπ_m (hB_m j), hobs_out, hcov_out, hord_out⟩

end IGBlueprint.Lib.N27_4
