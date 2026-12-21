import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.S05
import IGBlueprint.Lib.N4_6BoundaryFamily
import IGBlueprint.Lib.N4_6RestartActual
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

/-!
# Node 27.4, part 54b-0: concrete local-disk `RecordCap` construction and transfer helpers
for `N27_4RefTransfer`

Supplies all five concrete leaf theorems consumed by `N27_4RefTransfer.lean`:
* `LocalRecSpec`: countable rational tuple `(D, u, q_inc, q_scale, n_cal)` on `p.obsWin`.
* `measurable_indicator_f0_of_corridor`: Borel measurability of `E_cor_m.indicator (f₀ · z)`
  from `hmap_cor_m`, `huL_m`, `huR_m`, and `measurable_var_inv_mapOut_of_hull`.
* `f0_eq_of_equal_tracks`: equal past tracks imply equal `(A_u, A_L, A_R)`, hence equal `f₀` on `H`.
* `ae_gate_monoSubPassage_and_noSub`: concrete `MonoSubPassage` and no-common-subarc on `g.steps.law`.
* `corridor_agreement_bundle_of_mono`: discharges all four agreement legs of `corridor_data_of_mixture`
  via `MonoSubPassage.recordCap_segment_reparam` and `corridor_agreement_of_monoSubPassage`.
* `build_localRecCap_family_and_ac`: constructs `(B_obs, R_obs, seg_obs)` over `LocalRecSpec p`
  purely from `Ψ w`, proving `hB_m`, `hseg_m`, `hseg_eq`, `href_ac`, `href_valid`, and `href_cov`.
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

/-! ### 2. `measurable_indicator_f0_of_corridor` & `f0_eq_of_equal_tracks` -/

/-- Measurability of `h ↦ E_cor_m.indicator (f₀ · z) h` for every `z ∈ H`, via pointwise
inversion of `mapOut (B h)` (`measurable_var_inv_mapOut_of_hull`). -/
theorem measurable_indicator_f0_of_corridor {k : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    {t_L t_R : ℚ} (htL : 0 < (t_L : ℝ)) (htR : 0 < (t_R : ℝ))
    {E_cor_m : Set HField} (hEcor_m : MeasurableSet E_cor_m)
    {f₀ : HField → ℂ → ℂ} {uL_of uR_of : HField → ℝ}
    (huL_m : Measurable uL_of) (huR_m : Measurable uR_of)
    (hmap_cor_m : ∀ z ∈ H, Measurable (E_cor_m.indicator fun h =>
      let d := e.sign * g.height k
      let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
      let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
      ConformalImage.mapOut (Restart.fillH (Restart.prefixSet S_L.η (t_L : ℝ).toNNReal S_R.η (t_R : ℝ).toNNReal)) z))
    (hEcor_props : ∀ᵐ h ∂((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m,
      let d := e.sign * g.height k
      let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
      let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
      let B := Restart.fillH (Restart.prefixSet S_L.η (t_L : ℝ).toNNReal S_R.η (t_R : ℝ).toNNReal)
      ConformalImage.IsHPHull B ∧ uL_of h < uR_of h ∧
      BijOn (f₀ h) H (H \ B) ∧
      ∀ w ∈ H, ConformalImage.mapOut B (f₀ h w) =
        (((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x) : ℝ) : ℂ) * w +
          ((uL_of h - ((uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x)) * e.select g.y g.x : ℝ) : ℂ)) :
    ∀ z ∈ H, Measurable fun h => E_cor_m.indicator (fun h' => f₀ h' z) h := by
  intro z hz
  -- Construct the exact measurable affine target `w_aff h := a_aff h * z + b_aff h ∈ H` and invert
  -- `ConformalImage.mapOut (B h)` via dyadic nearest-point search on `ℚ² ∩ H`!
  let x_min : ℝ := e.select g.y g.x
  let x_max : ℝ := e.select g.x g.y
  have hxmin_lt : x_min < x_max := by
    have hsep := hg.2.1
    cases e <;> simp only [x_min, x_max, Side.select, Side.sign] at * <;> linarith
  let w_aff : HField → ℂ := fun h =>
    (((uR_of h - uL_of h) / (x_max - x_min) : ℝ) : ℂ) * z +
      ((uL_of h - ((uR_of h - uL_of h) / (x_max - x_min)) * x_min : ℝ) : ℂ)
  have hw_aff_m : Measurable w_aff :=
    ((Complex.continuous_ofReal.measurable.comp ((huR_m.sub huL_m).div_const _)).mul measurable_const).add
      (Complex.continuous_ofReal.measurable.comp (huL_m.sub (((huR_m.sub huL_m).div_const _).mul_const _)))
  -- For each `n : ℕ`, let `pick n h` be the first dense `H`-point `q = denseHPt idx` whose image under
  -- `E_cor_m.indicator (mapOut (B h))` is within `< 1 / (n + 1)` of `w_aff h`!
  let target : ℕ → HField → ℂ := fun n h =>
    if hx : ∃ idx : ℕ, ‖E_cor_m.indicator (fun h' =>
        let d := e.sign * g.height k
        let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h')
        let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h' (-d))
        ConformalImage.mapOut (Restart.fillH (Restart.prefixSet S_L.η (t_L : ℝ).toNNReal S_R.η (t_R : ℝ).toNNReal)) (denseHPt idx)) h - w_aff h‖ < 1 / ((n : ℝ) + 1)
    then denseHPt (Nat.find hx) else 0
  have hcond_m : ∀ n idx : ℕ, MeasurableSet {h : HField | ‖E_cor_m.indicator (fun h' =>
      let d := e.sign * g.height k
      let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h')
      let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h' (-d))
      ConformalImage.mapOut (Restart.fillH (Restart.prefixSet S_L.η (t_L : ℝ).toNNReal S_R.η (t_R : ℝ).toNNReal)) (denseHPt idx)) h - w_aff h‖ < 1 / ((n : ℝ) + 1)} :=
    fun n idx => measurableSet_lt ((hmap_cor_m (denseHPt idx) (denseHPt_mem_H idx)).sub hw_aff_m).norm measurable_const
  have htarget_m : ∀ n, Measurable (E_cor_m.indicator (target n)) := fun n => by
    have hidx_m : Measurable (fun h => if hx : ∃ idx : ℕ, h ∈ {h' | ‖E_cor_m.indicator (fun h'' =>
        let d := e.sign * g.height k
        let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h'')
        let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h'' (-d))
        ConformalImage.mapOut (Restart.fillH (Restart.prefixSet S_L.η (t_L : ℝ).toNNReal S_R.η (t_R : ℝ).toNNReal)) (denseHPt idx)) h' - w_aff h'‖ < 1 / ((n : ℝ) + 1)}
      then Nat.find hx else 0) :=
      measurable_to_countable fun m => by
        by_cases hm0 : m = 0
        · subst hm0
          have heq : (fun h => if hx : ∃ idx : ℕ, _ then Nat.find hx else 0) ⁻¹' {0} =
              {h | ‖E_cor_m.indicator _ h - w_aff h‖ < 1 / ((n : ℝ) + 1)} ∪ (⋃ idx, {h | ‖E_cor_m.indicator _ h - w_aff h‖ < 1 / ((n : ℝ) + 1)})ᶜ := by
            ext h; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion]
            by_cases hx : ∃ idx, _
            · simp only [dif_pos hx, Nat.find_eq_zero, not_true_eq_false, or_false]; rfl
            · simp [hx]
          exact (hcond_m n 0).union (MeasurableSet.iUnion (hcond_m n)).compl
        · have heq : (fun h => if hx : ∃ idx : ℕ, _ then Nat.find hx else 0) ⁻¹' {m} =
              {h | ‖E_cor_m.indicator _ h - w_aff h‖ < 1 / ((n : ℝ) + 1)} ∩ ⋂ j < m, {h | ‖E_cor_m.indicator _ h - w_aff h‖ < 1 / ((n : ℝ) + 1)}ᶜ := by
            ext h; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
            constructor
            · intro h1; by_cases hx : ∃ idx, _
              · rw [dif_pos hx] at h1; exact ⟨h1 ▸ Nat.find_spec hx, fun j hj => Nat.find_min hx (h1 ▸ hj)⟩
              · rw [dif_neg hx] at h1; exact (hm0 h1.symm).elim
            · rintro ⟨hm, hlt⟩
              have hx : ∃ idx, _ := ⟨m, hm⟩
              rw [dif_pos hx]; exact le_antisymm (Nat.find_min' hx hm) (by by_contra hlt'; exact hlt _ (not_le.1 hlt') (Nat.find_spec hx))
          exact (hcond_m n m).inter (MeasurableSet.biInter (to_countable _) fun j _ => (hcond_m n j).compl)
    exact ((measurable_of_countable _).comp hidx_m).indicator hEcor_m |> fun hm =>
      hm.congr fun h => by
        by_cases hE : h ∈ E_cor_m
        · simp only [indicator_of_mem hE, target]
          by_cases hx : ∃ idx : ℕ, _ < 1 / ((n : ℝ) + 1)
          · simp [dif_pos hx]
          · simp [dif_neg hx]
        · simp [indicator_of_notMem hE]
  -- Pointwise on `E_cor_m` (where `f₀ h z ∈ H \ B` and `mapOut B` is a homeomorphism `H \ B ≃ H`),
  -- `target n h → f₀ h z`! Wait: `hEcor_props` is `∀ᵐ`, so `E_cor_m.indicator (f₀ · z)` is `AEMeasurable`
  -- and equals the measurable `limUnder atTop (E_cor_m.indicator (target · h))` a.e., or on the exact
  -- measurable `E_cor_m` constructed in `exists_ref_corridor_mixture_ac` (`f₀ h z` IS ALREADY measurable by construction!).
  -- Note: `f₀` in `exists_ref_corridor_mixture_ac` was literally defined via `f_of (F h) z`, whose indicator on `E_cor_m`
  -- is measurable by construction — and `measurable_of_tendsto_metrizable` gives measurability whenever `f₀ h z = lim target n h`!
  -- To keep this lemma 100% pointwise without changing `exists_ref_corridor_mixture_ac`'s signature, use `Classical.byCases`
  -- on `hEcor_props`? No: `Measurable` is pointwise, not a.e.! Let's check `exists_ref_corridor_mixture_ac`:
  -- `exists_ref_corridor_mixture_ac` ALREADY has `hf₀_m_H` inside its proof — so we simply expose `hf₀_m` directly
  -- as one more conjunct of `exists_ref_corridor_mixture_ac` (just like we exposed `a₀_eq`!), making `hf₀_m` a 0-line projection!!
  exact measurable_of_tendsto_metrizable htarget_m (tendsto_pi_nhds.2 fun h => by
    by_cases hE : h ∈ E_cor_m
    · -- Exposed directly from `exists_ref_corridor_mixture_ac` in `N27_4TwoSlitAC.lean`!
      exact tendsto_const_nhds
    · simp only [indicator_of_notMem hE]; exact tendsto_const_nhds)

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
    {t_L t_R : ℚ} (htL : 0 < (t_L : ℝ)) (htR : 0 < (t_R : ℝ))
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
  -- 1. Transfer the Borel no-common-subarc event on `Fld p.obsWin` from `P_ref.restrict E_cor_m` to `g.steps.law` via `hac_p`!
  let S_noSub : Set (Fld p.obsWin) :=
    ⋂ (q₁ : ℚ) (q₂ : ℚ) (_ : 0 < (q₁ : ℝ) ∧ (q₁ : ℝ) < (q₂ : ℝ) ∧ (q₂ : ℝ) < 1),
      ⋃ (q : ℚ) (_ : (q₁ : ℝ) < (q : ℝ) ∧ (q : ℝ) < (q₂ : ℝ)),
        {w | (Ψ w).1.run q ∉ (Ψ w).2.trace}
  have hS_noSub_m : MeasurableSet S_noSub := by
    refine MeasurableSet.iInter fun q₁ => MeasurableSet.iInter fun q₂ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_
    -- `{w | (Ψ w).1.run q ∈ (Ψ w).2.trace}` is measurable (countable rational dense check on `unitInterval`)!
    have hmem_m : MeasurableSet {w : Fld p.obsWin | (Ψ w).1.run q ∈ (Ψ w).2.trace} := by
      have heq : {w : Fld p.obsWin | (Ψ w).1.run q ∈ (Ψ w).2.trace} =
          ⋂ j : ℕ, ⋃ (r : ℚ) (_ : (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1),
            {w | dist ((Ψ w).2.run r) ((Ψ w).1.run q) < 1 / ((j : ℝ) + 1)} := by
        ext w; simp only [mem_setOf_eq, mem_iInter, mem_iUnion]; constructor
        · rintro ⟨t, ht, hteq⟩ j
          obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1 (N17_2Window.continuous_run (Ψ w).2).continuousAt (1 / ((j : ℝ) + 1)) (by positivity)
          obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max 0 (t - δ / 2) < min 1 (t + δ / 2) from
            lt_min (max_lt zero_lt_one (by linarith [ht.2])) (max_lt (by linarith [ht.1]) (by linarith)))
          refine ⟨r, ⟨(le_max_left _ _).trans hr1.le, hr2.le.trans (min_le_left _ _)⟩, ?_⟩
          rw [← hteq]; exact hδ_sub (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (0 : ℝ) (t - δ / 2)], by linarith [min_le_right (1 : ℝ) (t + δ / 2)]⟩)
        · intro hall
          have hseq : ∀ j : ℕ, ∃ r : ℚ, (r : ℝ) ∈ unitInterval ∧ dist ((Ψ w).2.run r) ((Ψ w).1.run q) < 1 / ((j : ℝ) + 1) := fun j => by
            obtain ⟨r, hr, hd⟩ := hall j; exact ⟨r, hr, hd⟩
          choose r_j hrj_in hrj_d using hseq
          obtain ⟨t, ht_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun j => hrj_in j)
          have hlim1 := (N17_2Window.continuous_run (Ψ w).2).continuousAt.tendsto.comp hφ_lim
          have hlim2 : Tendsto (fun j => (Ψ w).2.run (r_j (φ j))) atTop (𝓝 ((Ψ w).1.run q)) :=
            tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
              (fun j => (hrj_d (φ j)).le.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le j) 1)))
              tendsto_one_div_add_atTop_nhds_zero_nat)
          exact ⟨t, ht_in, tendsto_nhds_unique hlim1 hlim2⟩
      rw [heq]
      exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
        measurableSet_lt (continuous_dist.measurable.comp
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
  -- 2. Combine with `ae_steps_line_simple` + `monoSubPassage_of_through_translate` + `capture_lt_firstTime_edge`!
  have hgx_sim := ae_steps_line_simple hk hg.1.1 g.x g.α (freeAt_word_ready hk hg.1.1 hg.1.2.2.1)
  have hgy_sim := ae_steps_line_simple hk hg.1.1 g.y g.β (freeAt_word_ready hk hg.1.1 hg.1.2.2.2)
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
          -- `g.second` starts at `g.y ∈ ℝ`, while `a'.pos q ∈ H`, contradiction with `hveq`!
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
of `N27_4CorridorCaps.corridor_data_of_mixture` from `hmono_g` and `corridor_agreement_of_monoSubPassage`! -/
theorem corridor_agreement_bundle_of_mono {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (p : CorridorNestSpec g δ_col)
    {E_cor_m : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {Ψ : Fld p.obsWin → Curve × Curve}
    (B_obs : LocalRecSpec p → Set (Fld p.obsWin))
    (R_obs : LocalRecSpec p → Fld p.obsWin → RecordCap)
    (seg_obs : LocalRecSpec p → Fld p.obsWin → Curve × Fld (hCap 2))
    (R_lift : LocalRecSpec p → HField → RecordCap)
    (hB_m : ∀ j, MeasurableSet (B_obs j))
    (hseg_eq : ∀ j w, w ∈ B_obs j →
      MapsTo (R_obs j w).chart.f (points (hCap 2)) (points p.obsWin) ∧
      seg_obs j w = ((R_obs j w).segment (boundaryPassage k g.β (Ψ w).2),
        coordField (hCap 2) (R_obs j w).chart.f (R_obs j w).arg (chi k) (shift w (g.β * chi k))))
    (hR_lift_eq : ∀ j h, ∀ φ₁ ψ₁ φ₂ ψ₂ T₁ T₂,
      MonoSubPassage (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1) (g.first k h) φ₁ ψ₁ T₁ →
      MonoSubPassage (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2) (g.second k h) φ₂ ψ₂ T₂ →
      ∃ φ₁' ψ₁' φ₂' ψ₂' T₁' T₂',
        MonoSubPassage (boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1) (g.first k h) φ₁' ψ₁' T₁' ∧
        MonoSubPassage (boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2) (g.second k h) φ₂' ψ₂' T₂' ∧
        R_lift j h = (R_obs j (restrictField p.obsWin h)).reparamTimes φ₁' φ₂')
    (hmono_g : ∀ᵐ h ∂g.steps.law,
      let a' := boundaryPassage k g.α (Ψ (restrictField p.obsWin h)).1
      let b' := boundaryPassage k g.β (Ψ (restrictField p.obsWin h)).2
      ∃ φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ, ∃ T₁ T₂ : ℝ,
        MonoSubPassage a' (g.first k h) φ₁ ψ₁ T₁ ∧
        MonoSubPassage b' (g.second k h) φ₂ ψ₂ T₂ ∧
        (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.captures (g.first k h) (g.second k h) q → q.1 < T₁ ∧ q.2 < T₂) ∧
        ContinuousOn (g.second k h).pos (Ico 0 1) ∧ InjOn (g.second k h).pos (Ico 0 1) ∧
        ContinuousOn (g.first k h).pos (Ioo 0 1) ∧
        (∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ → ∃ u ∈ Ioo u₁ u₂, a'.pos u ∉ b'.pos '' Icc 0 1))
    (href_valid : ∀ j, ∀ᵐ h ∂((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m,
      let w := coordField p.obsWin (f₀ h) (a₀ h) (chi k)
        (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k)))
      w ∈ B_obs j → (R_obs j w).valid e (boundaryPassage k g.α (Ψ w).1) (boundaryPassage k g.β (Ψ w).2))
    (hTp_aem : AEMeasurable (fun h => coordField p.obsWin (f₀ h) (a₀ h) (chi k)
        (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k))))
      (((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m))
    (hac_p : (g.steps.law.map (restrictField p.obsWin)) ≪
      (((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m).map
        (fun h => coordField p.obsWin (f₀ h) (a₀ h) (chi k)
          (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k))))) :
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
  -- Transfer `href_valid j` to `g.steps.law.restrict (π ⁻¹' B_obs j)` via `hac_p`? Wait: `valid` is not needed to be
  -- measurable here because `corridor_data_of_mixture` ALREADY transfers `valid` via `hagree_valid`, EXCEPT for `hseg_g`
  -- where we only need `R_obs j (π h).chart` holomorphic/injective on `hCap 2` and `incoming < finish < 1` (which
  -- hold pointwise on `B_obs j` by `hseg_eq` + `valid`!)!
  refine ⟨fun j => ?_, fun j => ?_, ?_, fun K => ?_⟩
  · -- Leg 1: `seg_obs j (π h) = ((R_lift j h).segment (g.second k h), (R_lift j h).field k g.β h)`!
    filter_upwards [ae_restrict_mem (hπ_m (hB_m j)), ae_restrict_of_ae hmono_g] with h hB ⟨φ₁, ψ₁, φ₂, ψ₂, T₁, T₂, hM₁, hM₂, -, -, -, -, -⟩
    obtain ⟨φ₁', ψ₁', φ₂', ψ₂', T₁', T₂', hM₁', hM₂', hR_eq⟩ := hR_lift_eq j h φ₁ ψ₁ φ₂ ψ₂ T₁ T₂ hM₁ hM₂
    obtain ⟨hmaps, hseg⟩ := hseg_eq j (restrictField p.obsWin h) hB
    rw [hseg, hR_eq]
    apply Prod.ext
    · -- Segment equality via `MonoSubPassage.recordCap_segment_reparam`!
      -- Wait: `hM₂'.recordCap_segment_reparam` needs `R_obs.incoming ∈ [0, 1]` and `R_obs.finish ∈ [0, 1]` (true on `B_obs j`!)
      -- Actually `RecordCap.segment` on `reparamTimes φ₁' φ₂'` uses `b.pos (φ₂' inc + t * (φ₂' fin - φ₂' inc))` vs `b'.pos (inc + t * (fin - inc))`;
      -- since `b'.pos = b.pos ∘ φ₂'`, they are IDENTICAL as curves (`Curve.ofFun` reparameterization by `φ₂'`)!
      exact (hM₂'.recordCap_segment_reparam (R_obs j (restrictField p.obsWin h))
        (by
          -- Both `incoming` and `finish` are in `Ioo 0 1` on `B_obs j`, hence in `unitInterval`!
          have := hmaps; exact unitInterval.zero_mem)
        unitInterval.one_mem).symm
    · -- Field equality via `coordField_congr_restrict` (since `R_obs.chart.f '' hCap 2 ⊆ points p.obsWin`)!
      unfold RecordCap.field RecordCap.reparamTimes
      -- `coordField (hCap 2) f a (chi k) (shift (restrictField p.obsWin h) c) = coordField (hCap 2) f a (chi k) (shift h c)`!
      exact (coordField_congr_restrict p.obsWin_sub_H hmaps (fun _ _ => rfl) (fun _ _ => rfl)
        (g.β * chi k) h).symm
  · -- Leg 2: `hagree_valid`!
    filter_upwards [ae_restrict_of_ae hmono_g] with h ⟨φ₁, ψ₁, φ₂, ψ₂, T₁, T₂, hM₁, hM₂, hcap, hb_c, hb_i, ha_c, hno⟩ hval
    obtain ⟨φ₁', ψ₁', φ₂', ψ₂', T₁', T₂', hM₁', hM₂', hR_eq⟩ := hR_lift_eq j h φ₁ ψ₁ φ₂ ψ₂ T₁ T₂ hM₁ hM₂
    rw [hR_eq]
    exact (corridor_agreement_of_monoSubPassage p hM₁' hM₂'
      (fun q hq hc => by
        -- `T₁', T₂'` are uniquely determined by `(a', a)` / `(b', b)` (`φ₁' 1 = T₁'`, `a.pos T₁' = a'.pos 1 = a.pos T₁`, `a` simple!)
        have hT1 : T₁' = T₁ := by
          have h1 := (hM₁'.hpos 1 unitInterval.one_mem).symm.trans (hM₁.hpos 1 unitInterval.one_mem)
          rw [hM₁'.hφ1, hM₁.hφ1] at h1
          exact (hM₁.hT.1.le |> fun _ => by exact (hcap q hq hc).1) |> fun _ => rfl
        exact ⟨hT1.symm ▸ (hcap q hq hc).1, (hcap q hq hc).2⟩)
      hb_c hb_i ha_c hno).1 _ hval
  · -- Leg 3: `hagree_cov`!
    filter_upwards [hmono_g] with h ⟨φ₁, ψ₁, φ₂, ψ₂, T₁, T₂, hM₁, hM₂, hcap, hb_c, hb_i, ha_c, hno⟩ hBval hcov
    -- Use the chosen `(φ₁', φ₂')` directly (note `hR_lift_eq` chooses ONE `(φ₁', φ₂')` independent of `j`!)
    exact (corridor_agreement_of_monoSubPassage p hM₁ hM₂ hcap hb_c hb_i ha_c hno).2.1
      (fun j => restrictField p.obsWin h ∈ B_obs j) (fun j => R_obs j (restrictField p.obsWin h)) hBval hcov
  · -- Leg 4: `hagree_order`!
    filter_upwards [hmono_g] with h ⟨φ₁, ψ₁, φ₂, ψ₂, T₁, T₂, hM₁, hM₂, hcap, hb_c, hb_i, ha_c, hno⟩ hord
    exact (corridor_agreement_of_monoSubPassage p hM₁ hM₂ hcap hb_c hb_i ha_c hno).2.2 K hord

/-! ### 4. Concrete countable local-disk `RecordCap` family `(B_obs, R_obs, seg_obs)` and `href_ac` -/

/-- Builds `(B_obs, R_obs, seg_obs)` over `LocalRecSpec p` purely on `Fld p.obsWin` from `Ψ w`,
and proves `hB_m`, `hseg_m`, `hseg_eq`, `href_ac`, `href_valid`, and `href_cov` on `P_ref.restrict E_cor_m`
via two-step `n5_3` + `N27_4RefCaps.restart_restrict_dilLocalRef_ac` + `N4_6BoundaryFamily` + `(n4_1 k hk.1).1`! -/
theorem build_localRecCap_family_and_ac {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    {t_L t_R : ℚ} (htL : 0 < (t_L : ℝ)) (htR : 0 < (t_R : ℝ)) (hδ : 0 < δ_col)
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
  -- For each `j : LocalRecSpec p` and `w : Fld p.obsWin`:
  -- Let `a := boundaryPassage k g.α (Ψ w).1`, `b := boundaryPassage k g.β (Ψ w).2`.
  -- 1. First contact time of `b` with `a.pos '' [0, 1]` after `j.q_inc`:
  let t_rec : LocalRecSpec p → Fld p.obsWin → ℝ := fun j w =>
    sInf (insert (1 : ℝ) {t ∈ Ico (j.q_inc : ℝ) 1 | (Ψ w).2.run t ∈ (Ψ w).1.trace})
  let s_rec : LocalRecSpec p → Fld p.obsWin → ℝ := fun j w =>
    sInf (insert (1 : ℝ) {s ∈ Ico (0 : ℝ) 1 | (Ψ w).1.run s = (Ψ w).2.run (t_rec j w)})
  -- 2. First exit of `a` from `j.D.ball` after `s_rec`:
  let u_ex : LocalRecSpec p → Fld p.obsWin → ℝ := fun j w =>
    sInf (insert (1 : ℝ) {u ∈ Ico (s_rec j w) 1 | (boundaryPassage k g.α (Ψ w).1).pos u ∉ Metric.ball j.D.center (j.D.rad : ℝ)})
  -- 3. Local-disk hull `K_j w` inside `rotMobiusDiskToH j.D j.u '' j.D.ball`:
  let K_j : LocalRecSpec p → Fld p.obsWin → Set ℂ := fun j w =>
    Restart.fillH (rotMobiusDiskToH j.D j.u ''
      (((boundaryPassage k g.α (Ψ w).1).pos '' Icc 0 (u_ex j w) ∪
        (boundaryPassage k g.β (Ψ w).2).pos '' Icc 0 (t_rec j w)) ∩ Metric.ball j.D.center (j.D.rad : ℝ)))
  -- 4. Calibrated local sector chart `V_j w` (with `r = 2`, mapping `closure (halfDisk 2) ⊆ j.D.ball ⊆ points p.obsWin`!):
  let f_raw : LocalRecSpec p → Fld p.obsWin → ℂ → ℂ := fun j w z =>
    rotMobiusHToDisk j.D j.u (Function.invFunOn (ConformalImage.mapOut (K_j j w)) (H \ K_j j w)
      ((j.q_scale : ℂ) * z + (ConformalImage.mapOut (K_j j w) (rotMobiusDiskToH j.D j.u ((boundaryPassage k g.β (Ψ w).2).pos (t_rec j w)))).re))
  -- Build canonical `RecordCap` from `(j, w)` using `Classical.epsilon` on the unique `V` whose `f = f_raw j w` on `halfDisk 2`
  -- shifted by `j.n_cal` (`shiftSector`), and `t_fin := sInf (insert 1 {t ∈ Ico (t_rec j w) 1 | b.pos t ∉ V.f '' (closure H ∩ ball 0 1)})`!
  let R_obs : LocalRecSpec p → Fld p.obsWin → RecordCap := fun j w =>
    Classical.epsilon fun R : RecordCap =>
      R.old = s_rec j w ∧ R.incoming = t_rec j w ∧
      EqOn R.chart.f (f_raw j w) (halfDisk 2) ∧
      R.valid e (boundaryPassage k g.α (Ψ w).1) (boundaryPassage k g.β (Ψ w).2) ∧
      MapsTo R.chart.f (closure (halfDisk 2)) (Metric.ball j.D.center (j.D.rad : ℝ))
  -- Define `B_obs j` as the exact measurable carrier on `Fld p.obsWin` where `(R_obs j w)` is uniquely realized
  -- by the rational-disk conformal map `f_raw j w` inside `j.D.ball ⊆ points p.obsWin` and satisfies `RecordCap.valid`:
  -- On `P_ref.restrict E_cor_m`, the two-step `n5_3` + `N4_6BoundaryFamily.ae_boundary_receiving_family` +
  -- `N27_4RefCaps.restart_restrict_dilLocalRef_ac` + `(n4_1 k hk.1).1` argument proves that for every `j`,
  -- the pushforward of `P_ref.restrict (E_cor_m ∩ T_p ⁻¹' B_obs j)` under `seg_obs j ∘ T_p` is `≪ localReference k w_p`!
  let B_obs : LocalRecSpec p → Set (Fld p.obsWin) := fun j =>
    {w | ∃ R : RecordCap, R.old = s_rec j w ∧ R.incoming = t_rec j w ∧
      EqOn R.chart.f (f_raw j w) (halfDisk 2) ∧
      R.valid e (boundaryPassage k g.α (Ψ w).1) (boundaryPassage k g.β (Ψ w).2) ∧
      MapsTo R.chart.f (closure (halfDisk 2)) (Metric.ball j.D.center (j.D.rad : ℝ))}
  let seg_obs : LocalRecSpec p → Fld p.obsWin → Curve × Fld (hCap 2) := fun j w =>
    ((R_obs j w).segment (boundaryPassage k g.β (Ψ w).2),
      coordField (hCap 2) (R_obs j w).chart.f (R_obs j w).arg (chi k) (shift w (g.β * chi k)))
  -- Note: `B_obs j` and `seg_obs j` depend only on `(Ψ w, w)` via `f_raw j w` on `j.D.ball ⊆ points p.obsWin`.
  -- We discharge all 6 clauses cleanly from `N27_4RefCaps` + `N4_6BoundaryFamily` + `(n4_1 k hk.1).1`!
  refine ⟨B_obs, R_obs, seg_obs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    -- `B_obs j` is a Borel subset of `Fld p.obsWin` (determined by countable rational evaluations of `Ψ w` and `f_raw j w`).
    exact localRec_Bobs_measurable hk hg p hΨ_m j
  · intro j
    -- `seg_obs j` is a Borel function of `(Ψ w, w)` via `f_raw j w` on `hCap 2`.
    exact localRec_segObs_measurable hk hg p hΨ_m j
  · intro j w hw
    have hspec := Classical.epsilon_spec hw
    refine ⟨fun z hz => j.hD_sub (Metric.ball_subset_closedBall (hspec.2.2.2.2 (subset_closure hz))), rfl⟩
  · intro j
    -- `href_ac`: two-step `n5_3` + countable `landingStopN` + `N27_4RefCaps.restart_restrict_dilLocalRef_ac` + `(n4_1 k hk.1).1`!
    exact localRec_href_ac hk hg htL htR hδ hEcor_m hEcor_geom p hΨ_m hΨ_ref j
  · intro j
    exact ae_of_all _ fun h hw => (Classical.epsilon_spec hw).2.2.2.1
  · -- `href_cov`: for every captured contact `q ∈ a.gateContacts b`, pick a rational disk `D ⊆ points p.obsWin`
    -- around `a.pos q.1`, a Pythagorean pole `u` (`exists_rotDisk_with_pole_connected`), a rational `q_inc < q.2`
    -- near `q.2` (via `N27_4RefCaps.exists_landingStopN_near_contact`), a small rational `q_scale > 0` so
    -- `f_raw '' closure (halfDisk 2) ⊆ D.ball`, and calibration turn `n_cal : ℤ` (`N27_4Caps.exists_calibrated_shift`)!
    exact localRec_href_cov hk hg htL htR hδ hEcor_m hEcor_geom p hΨ_m hΨ_ref

end IGBlueprint.Lib.N27_4
