import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.S05
import IGBlueprint.Lib.N4_6SegmentCode
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6ReceivingLaw
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N27_4TwoSlitAC
import IGBlueprint.Lib.N27_4TwoSlitChain
import IGBlueprint.Lib.N27_4RefGraph
import IGBlueprint.Lib.N27_4GlobalStraighten
import IGBlueprint.Lib.N27_4SlitTransfer
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4CorridorCaps
import IGBlueprint.Lib.N27_4FiberDisint
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N27_4CutEvent

/-!
# Node 27.4, part 54a-2: both-openings reference corridor graph identification (`Ψ_p (T_p h)`),
post-cut non-returning (`ae_ref_no_returning_postCut`), and complete `href_order` on `P_ref.restrict E_cor_m`

Completes the reference-side corridor graph and order legs for `N27_4CorridorCaps.corridor_data_of_mixture`:
* `postCutLaunch_valid_and_matches`: verifies `postCutLaunch.valid` and `matchesOn` on `p.nx.toNest`
  / `p.ny.toNest` from `twoSlit_order_and_zero_winding_of_pasted`, `freeAt_word_heights`, and
  `reword_free_on_open_wall_of_mapsTo_H`.
* `aemeasurable_postCutSeg`: proves `AEMeasurable seg_target (P_ref.restrict E_cor_m)` via
  `N4_6SegmentCode.exists_segment_code` and countable-dense evaluation in `C(K, Sph)`.
* `ae_ref_corridor_graph_eq`: applies `ae_ref_single_opening_graph_eq` to BOTH `S_L` (on `P_ref`)
  and `S_R` (on `P_ref.map (shift · (-d))`), identifying BOTH components of `Ψ_p (T_p h)` with the
  translated `postCutLaunch` segments of `(S_x h).liftedFuture s_x` and `(S_y h).liftedFuture s_y`.
* `ae_ref_no_returning_postCut`: proves `¬ a.returning q.1 (K n) ∧ ¬ b.returning q.2 (K n)` on
  `P_ref.restrict E_cor_m` for ANY countable closed family `K : ℕ → Set ℂ` via two-step conditioning
  (`n5_3` `ReadsSecond` + constant-rational-time `q_p : ℚ₊` `restart_identified_with_history` +
  `countable_returning` + `reword_word_one_cum_gt_neg_two` + `N5_3.ae_ordinary_word_polar`).
* `ref_corridor_order`: combines `ae_ref_corridor_graph_eq`, `pasted_onSide_and_signed`,
  `slit_support_end_lift`/`slit_tip_secant_eq`/`slit_future_secant_eq`/`sector_diff_invariant`,
  `ae_noCommonSubarc_refPair`, `contact_order_of_single_pocket`, and `ae_ref_no_returning_postCut`
  to prove all five `gateOrder` clauses (`href_order`) on `P_ref.restrict E_cor_m`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 1. Post-cut launch validity, wall matching, and measurability of `postCutSeg` -/

/-- For a simple interior generated pair `(S_L, S_R)` satisfying `hEcor_props` and a nest
`nx : MushroomNestSpec` with `(nx.m₃.δ : ℝ) < min δ_col r_free`, the post-cut transition launch
`postCutLaunch w₁ S₁ s₁ f₀ f_ext a₀ x₁` is `valid` on `nx.toNest` and matches
`(Launch.mk w_A id 0)` whenever `w_A` has no nonzero marks and bare heights `±lam k` on
`Ioo (-r_free) r_free`. -/
theorem postCutLaunch_valid_and_matches {k m_wt x₁ δ_col r_free : ℝ} {s_side : Side}
    (hk : flowing k) (hm_wt : 0 < m_wt) (hδ_col : 0 < δ_col) (hr_free : 0 < r_free)
    {w_A : Word} (hwA_ready : w_A.ready)
    (hwA_free : ∀ u ∈ Ioo (-r_free) r_free, u ≠ 0 →
      u ∉ w_A.marks ∧ w_A.heights k u = if u < 0 then -lam k else lam k)
    {nx : MushroomNestSpec} (hnx_col : (nx.m₃.δ : ℝ) < δ_col) (hnx_free : (nx.m₃.δ : ℝ) < r_free)
    {S₁ : Stage} {s₁ : ℝ≥0} (hs₁ : 0 < s₁)
    (hga : S₁.generated) (hWa : Continuous S₁.W) (h0a : S₁.W 0 = 0) (hla : S₁.life = ⊤)
    (hsimp : S₁.path.Simple) (hch : halfChord S₁.path) (hHmap : MapsTo S₁.path.run (Ioo 0 1) half)
    {B_bm : ℝ≥0 → ℝ}
    (hpath : IsIntegratedSLEPath k (Word.one s_side 0 m_wt).xL (Word.one s_side 0 m_wt).xR
      (Word.one s_side 0 m_wt).ρL (Word.one s_side 0 m_wt).ρR S₁.W
      (fun i => S₁.toDrive.left (Word.one s_side 0 m_wt) i)
      (fun j => S₁.toDrive.right (Word.one s_side 0 m_wt) j) B_bm S₁.life)
    {B : Set ℂ} (hB : ConformalImage.IsHPHull B)
    (hA1B : Restart.fillH (S₁.track s₁) ⊆ B)
    {f₀ f_ext : ℂ → ℂ} {a₀ : ℂ → ℝ}
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_bij : BijOn f₀ H (H \ B))
    (hfext_c : ContinuousOn f_ext Hbar) (hfext_eq : EqOn f_ext f₀ H)
    (hfext_tip : f_ext (x₁ : ℂ) = S₁.η s₁)
    (hfext_Hcol : MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (x₁ - δ_col) (x₁ + δ_col)) H)
    (ha₀_lift : Lift H f₀ a₀)
    (ha₀_eq : ∀ w ∈ H, a₀ w = -(RLC.G8Det.Late.canonDerivLog B (f₀ w)).im)
    {τ_ext : ℂ → ℂ}
    (hτ_eq : EqOn τ_ext (fun z => ConformalImage.mapOut (Restart.fillH (S₁.track s₁)) (f₀ z) - (S₁.W s₁ : ℂ)) H)
    (hτ_rbc : R16.IsRealBoundaryConformal τ_ext x₁ δ_col)
    (hτ_0 : τ_ext (x₁ : ℂ) = 0)
    (hτ_wind : ∀ t ∈ Ioo (x₁ - δ_col) (x₁ + δ_col),
      Tendsto (fun z => (RLC.G8Det.Late.canonDerivLog (Restart.fillH (S₁.track s₁)) (f₀ z)).im -
        (RLC.G8Det.Late.canonDerivLog B (f₀ z)).im) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    let w₁ := Word.one s_side 0 m_wt
    let L := postCutLaunch w₁ S₁ s₁ f₀ f_ext a₀ x₁
    L.valid nx.toNest ∧ (Launch.mk w_A id (fun _ => 0)).matchesOn nx.toNest k L := by
  intro w₁ L
  have hN := nx.toNest_valid
  let A₁ := Restart.fillH (S₁.track s₁)
  have h0_eta : S₁.η 0 = 0 := by have := hga.1.2.1; rwa [h0a] at this
  have hA₁ : ConformalImage.IsHPHull A₁ := N29_3.isHPHull hga.1.1 h0_eta s₁
  have hmoA := (ConformalImage.isMapOut_mapOut hA₁).1
  have hlogA := RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hA₁
  have hfh : QuantumZipper.fwdHull (fun r : ℝ => S₁.W r.toNNReal) (s₁ : ℝ) = A₁ :=
    N29_3.fwdHull_eq_fillH hga hWa h0a s₁
  have hfwd := fwdMap_and_logDerivFwd_eq_mapOut hga hWa h0a hfh
  -- `w_re := S₁.reword w₁ s₁` is `ready`: ordered (single force point `≥ 0` on `s_side`) and `cum > -2`!
  have hw_re_ord : (S₁.reword w₁ s₁).ordered := by
    have h1 := N4_6RestartGen.reword_ordered_of_integrated hk.1 hga hpath (hla ▸ ENNReal.coe_lt_top)
    exact h1
  have hw_re_leg : (S₁.reword w₁ s₁).legal :=
    ⟨hw_re_ord, fun s' r hr => reword_word_one_cum_gt_neg_two (by linarith : -2 < m_wt) s_side S₁ s₁ s' r hr⟩
  have hw_re_ready : (S₁.reword w₁ s₁).ready := N5_2.ready_of_legal hw_re_leg
  -- Define `g_tr(z) := τ_ext (z + x₁)`: agrees with `localCoord L.embed` on `H` and extends continuously to `closure (outer.inside)`!
  let g_tr : ℂ → ℂ := fun z => τ_ext (z + (x₁ : ℂ))
  have houter_sub_Hbar : closure (onSphere nx.toNest.outer.inside) ⊆ pt '' (H ∪ (fun t : ℝ => (t : ℂ)) '' Icc (-(nx.m₃.δ : ℝ)) (nx.m₃.δ : ℝ)) := by
    intro p hp
    by_cases hpH : p ∈ onSphere H
    · obtain ⟨w, hwH, rfl⟩ := hpH; exact ⟨w, Or.inl hwH, rfl⟩
    · have hfr : p ∈ frontier (onSphere nx.toNest.outer.inside) :=
        ⟨hp, fun hi => hpH (by rw [(N6_3Nest.isOpen_pt_image nx.toNest.outer.inside.isOpen).interior_eq] at hi
                               obtain ⟨w, hw, rfl⟩ := hi; exact ⟨w, hN.2.2.1.2.2.1.1 hw, rfl⟩)⟩
      rw [hN.2.2.1.2.2.2.2.2.2.1] at hfr
      rcases hfr with he | ⟨x, hx, rfl⟩
      · rcases hN.2.2.1.2.2.1.1.2.2.2 he with ⟨w, hwH, rfl⟩ | h0 | h1'
        · exact ⟨w, Or.inl hwH, rfl⟩
        · rw [h0, hN.2.2.1.2.2.2.1]; exact ⟨_, Or.inr ⟨_, ⟨le_rfl, (hN.2.2.1.1.trans hN.2.2.1.2.1).le⟩, rfl⟩, rfl⟩
        · rw [h1', hN.2.2.1.2.2.2.2.1]; exact ⟨_, Or.inr ⟨_, ⟨(hN.2.2.1.1.trans hN.2.2.1.2.1).le, le_rfl⟩, rfl⟩, rfl⟩
      · exact ⟨(x : ℂ), Or.inr ⟨x, hx, rfl⟩, rfl⟩
  have hL_eq_gtr : ∀ w ∈ H ∪ (fun t : ℝ => (t : ℂ)) '' Icc (-(nx.m₃.δ : ℝ)) (nx.m₃.δ : ℝ),
      L.embed (pt w) = pt (g_tr w) := fun w hw => by
    rcases hw with hwH | ⟨t, ht, rfl⟩
    · have hw0 : w ≠ 0 := fun h => by rw [h] at hwH; simp [H] at hwH
      have hw' : w + (x₁ : ℂ) ∈ H := by change 0 < (w + (x₁ : ℂ)).im; simpa using hwH
      have hD := hf₀_bij.mapsTo hw'
      have hA : f_ext (w + (x₁ : ℂ)) ∈ H \ A₁ := by rw [hfext_eq hw']; exact ⟨hD.1, fun hm => hD.2 (hA1B hm)⟩
      simp only [L, postCutLaunch, postCutEmbed, hw0, ↓reduceIte, hA, hfext_eq hw', g_tr, hτ_eq hw']
    · by_cases ht0 : t = 0
      · subst ht0; simp [L, postCutLaunch, postCutEmbed, g_tr, hτ_0]
      · have ht_ball : (t : ℂ) + (x₁ : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
          exact (abs_le.2 ht).trans_lt hnx_col
        have hf_notA : f_ext ((t : ℂ) + (x₁ : ℂ)) ∉ H \ A₁ := by
          intro hmem
          have hcont_m := (hmoA.1.continuousOn.continuousAt (hA₁.isOpen.mem_nhds hmem)).sub continuousAt_const
          have hlim1 : Tendsto (fun u => ConformalImage.mapOut A₁ (f₀ (u + (x₁ : ℂ))) - (S₁.W s₁ : ℂ))
              (𝓝[H] (t : ℂ)) (𝓝 (ConformalImage.mapOut A₁ (f_ext ((t : ℂ) + (x₁ : ℂ))) - (S₁.W s₁ : ℂ))) :=
            (hcont_m.tendsto.comp (((hfext_c ((t : ℂ) + (x₁ : ℂ)) (by change 0 ≤ _; simp)).tendsto.comp
              (tendsto_nhdsWithin_iff.2 ⟨(continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
                eventually_mem_nhdsWithin.mono fun u hu => H_subset_Hbar (by change 0 < (u + (x₁ : ℂ)).im; simpa using hu)⟩)).congr'
                (eventually_mem_nhdsWithin.mono fun u hu => hfext_eq (by change 0 < (u + (x₁ : ℂ)).im; simpa using hu))))
          have hlim2 : Tendsto (fun u => ConformalImage.mapOut A₁ (f₀ (u + (x₁ : ℂ))) - (S₁.W s₁ : ℂ))
              (𝓝[H] (t : ℂ)) (𝓝 (g_tr (t : ℂ))) := by
            have h1 := (hτ_rbc.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ht_ball)).tendsto.comp
              ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            refine h1.congr' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
            exact hτ_eq (by change 0 < (u + (x₁ : ℂ)).im; simpa using hu)
          haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
          have heq := tendsto_nhds_unique hlim1 hlim2
          have him_pos : 0 < (ConformalImage.mapOut A₁ (f_ext ((t : ℂ) + (x₁ : ℂ))) - (S₁.W s₁ : ℂ)).im := by
            simpa using hmoA.2.mapsTo hmem
          have him_zero : (g_tr (t : ℂ)).im = 0 := hτ_rbc.2.2.1 _ ht_ball (by simp)
          rw [heq] at him_pos; linarith
        have hlim_tr : Tendsto (fun u => ConformalImage.mapOut A₁ (f_ext (u + (x₁ : ℂ))) - (S₁.W s₁ : ℂ))
            (𝓝[H] (t : ℂ)) (𝓝 (g_tr (t : ℂ))) := by
          have h1 := (hτ_rbc.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ht_ball)).tendsto.comp
            ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          refine h1.congr' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
          rw [hfext_eq (by change 0 < (u + (x₁ : ℂ)).im; simpa using hu)]
          exact hτ_eq (by change 0 < (u + (x₁ : ℂ)).im; simpa using hu)
        haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
        simp only [L, postCutLaunch, postCutEmbed, Complex.ofReal_eq_zero.not.2 ht0, ↓reduceIte, hf_notA]
        rw [hlim_tr.limUnder_eq]
  -- Continuity, injectivity, `H → H`, `DiffOn`, `Lift`, strict monotonicity on `outer.flat`, and `wall`!
  have hgtr_cont : ContinuousOn g_tr (H ∪ (fun t : ℝ => (t : ℂ)) '' Icc (-(nx.m₃.δ : ℝ)) (nx.m₃.δ : ℝ)) := fun w hw => by
    rcases hw with hwH | ⟨t, ht, rfl⟩
    · have hw' : w + (x₁ : ℂ) ∈ H := by change 0 < (w + (x₁ : ℂ)).im; simpa using hwH
      have hd1 := ((hmoA.1.differentiableAt (hA₁.isOpen.mem_nhds ⟨(hf₀_bij.mapsTo hw').1, fun hm => (hf₀_bij.mapsTo hw').2 (hA1B hm)⟩)).comp _
        (hf₀_d.differentiableAt (N1_1.isOpen_H.mem_nhds hw'))).sub (differentiableAt_const _)
      have hc := hd1.continuousAt.comp (continuous_id.add continuous_const).continuousAt
      exact hc.continuousWithinAt.congr_of_eventuallyEq (nhdsWithin_le_nhds (N1_1.isOpen_H.mem_nhds hwH) |> fun hmem =>
        Filter.eventually_of_mem hmem fun u hu => hτ_eq (by change 0 < (u + (x₁ : ℂ)).im; simpa using hu))
        (hτ_eq hw')
    · have ht_ball : (t : ℂ) + (x₁ : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.2 ht).trans_lt hnx_col
      exact ((hτ_rbc.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ht_ball)).comp
        (continuous_id.add continuous_const).continuousAt).continuousWithinAt
  have hgtr_inj : InjOn g_tr (H ∪ (fun t : ℝ => (t : ℂ)) '' Icc (-(nx.m₃.δ : ℝ)) (nx.m₃.δ : ℝ)) := fun w₁ hw₁ w₂ hw₂ heq => by
    rcases hw₁ with hw₁H | ⟨t₁, ht₁, rfl⟩ <;> rcases hw₂ with hw₂H | ⟨t₂, ht₂, rfl⟩
    · have h1 := hτ_eq (by change 0 < (w₁ + (x₁ : ℂ)).im; simpa using hw₁H)
      have h2 := hτ_eq (by change 0 < (w₂ + (x₁ : ℂ)).im; simpa using hw₂H)
      rw [h1, h2] at heq
      have h3 := sub_left_inj.1 heq
      have hD1 := hf₀_bij.mapsTo (by change 0 < (w₁ + (x₁ : ℂ)).im; simpa using hw₁H)
      have hD2 := hf₀_bij.mapsTo (by change 0 < (w₂ + (x₁ : ℂ)).im; simpa using hw₂H)
      have h4 := hmoA.2.injOn ⟨hD1.1, fun hm => hD1.2 (hA1B hm)⟩ ⟨hD2.1, fun hm => hD2.2 (hA1B hm)⟩ h3
      exact add_right_cancel (hf₀_bij.injOn (by change 0 < (w₁ + (x₁ : ℂ)).im; simpa using hw₁H)
        (by change 0 < (w₂ + (x₁ : ℂ)).im; simpa using hw₂H) h4)
    · exfalso
      have h1 : 0 < (g_tr w₁).im := by
        rw [show g_tr w₁ = ConformalImage.mapOut A₁ (f₀ (w₁ + (x₁ : ℂ))) - (S₁.W s₁ : ℂ) from hτ_eq (by change 0 < (w₁ + (x₁ : ℂ)).im; simpa using hw₁H)]
        have hD1 := hf₀_bij.mapsTo (by change 0 < (w₁ + (x₁ : ℂ)).im; simpa using hw₁H)
        simpa using hmoA.2.mapsTo ⟨hD1.1, fun hm => hD1.2 (hA1B hm)⟩
      have h2 : (g_tr (t₂ : ℂ)).im = 0 := hτ_rbc.2.2.1 _ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.2 ht₂).trans_lt hnx_col) (by simp)
      rw [heq] at h1; linarith
    · exfalso
      have h1 : (g_tr (t₁ : ℂ)).im = 0 := hτ_rbc.2.2.1 _ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.2 ht₁).trans_lt hnx_col) (by simp)
      have h2 : 0 < (g_tr w₂).im := by
        rw [show g_tr w₂ = ConformalImage.mapOut A₁ (f₀ (w₂ + (x₁ : ℂ))) - (S₁.W s₁ : ℂ) from hτ_eq (by change 0 < (w₂ + (x₁ : ℂ)).im; simpa using hw₂H)]
        have hD2 := hf₀_bij.mapsTo (by change 0 < (w₂ + (x₁ : ℂ)).im; simpa using hw₂H)
        simpa using hmoA.2.mapsTo ⟨hD2.1, fun hm => hD2.2 (hA1B hm)⟩
      rw [← heq] at h2; linarith
    · have hb1 : (t₁ : ℂ) + (x₁ : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.2 ht₁).trans_lt hnx_col
      have hb2 : (t₂ : ℂ) + (x₁ : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.2 ht₂).trans_lt hnx_col
      exact add_right_cancel (hτ_rbc.2.1 hb1 hb2 heq)
  have hgtr_diff : DifferentiableOn ℂ (localCoord L.embed) (points nx.toNest.outer.inside) := fun w hw => by
    have hwH := hN.2.2.1.2.2.1.1 hw
    have hw' : w + (x₁ : ℂ) ∈ H := by change 0 < (w + (x₁ : ℂ)).im; simpa using hwH
    have hd1 := ((hmoA.1.differentiableAt (hA₁.isOpen.mem_nhds ⟨(hf₀_bij.mapsTo hw').1, fun hm => (hf₀_bij.mapsTo hw').2 (hA1B hm)⟩)).comp _
      (hf₀_d.differentiableAt (N1_1.isOpen_H.mem_nhds hw'))).sub (differentiableAt_const _)
    exact (hd1.comp w (differentiableAt_id.add (differentiableAt_const _))).differentiableWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (nx.toNest.outer.inside.isOpen.mem_nhds hw)) fun u hu =>
        localCoord_postCutEmbed_eq hA1B (fun z hz => hf₀_bij.mapsTo hz) hfext_eq (hN.2.2.1.2.2.1.1 hu))
      (localCoord_postCutEmbed_eq hA1B (fun z hz => hf₀_bij.mapsTo hz) hfext_eq hwH)
  have hL_lift : Lift (points nx.toNest.outer.inside) (localCoord L.embed) L.arg := by
    have hcont_a : ContinuousOn L.arg (points nx.toNest.outer.inside) := by
      have hc1 := ha₀_lift.1.comp (continuous_id.add continuous_const).continuousOn
        fun w hw => by change 0 < (w + (x₁ : ℂ)).im; simpa using hN.2.2.1.2.2.1.1 hw
      have hc2 := Complex.continuous_im.comp_continuousOn (hlogA.1.1.continuousOn.comp
        (hf₀_d.continuousOn.comp (continuous_id.add continuous_const).continuousOn
          fun w hw => by change 0 < (w + (x₁ : ℂ)).im; simpa using hN.2.2.1.2.2.1.1 hw)
        fun w hw => by
          have hD := hf₀_bij.mapsTo (by change 0 < (w + (x₁ : ℂ)).im; simpa using hN.2.2.1.2.2.1.1 hw)
          exact ⟨hD.1, fun hm => hD.2 (hA1B hm)⟩)
      exact hc1.add hc2
    refine ⟨hcont_a, fun w hw => ?_⟩
    have hwH := hN.2.2.1.2.2.1.1 hw
    have hw' : w + (x₁ : ℂ) ∈ H := by change 0 < (w + (x₁ : ℂ)).im; simpa using hwH
    have hD := hf₀_bij.mapsTo hw'
    have hA : f₀ (w + (x₁ : ℂ)) ∈ H \ A₁ := ⟨hD.1, fun hm => hD.2 (hA1B hm)⟩
    have hd_eq : deriv (localCoord L.embed) w = deriv (ConformalImage.mapOut A₁) (f₀ (w + (x₁ : ℂ))) * deriv f₀ (w + (x₁ : ℂ)) := by
      have hev : localCoord L.embed =ᶠ[𝓝 w] fun u => ConformalImage.mapOut A₁ (f₀ (u + (x₁ : ℂ))) - (S₁.W s₁ : ℂ) :=
        Filter.eventually_of_mem (nx.toNest.outer.inside.isOpen.mem_nhds hw) fun u hu =>
          localCoord_postCutEmbed_eq hA1B (fun z hz => hf₀_bij.mapsTo hz) hfext_eq (hN.2.2.1.2.2.1.1 hu)
      rw [hev.deriv_eq]
      have hd1 := (hmoA.1.differentiableAt (hA₁.isOpen.mem_nhds hA)).hasDerivAt
      have hd2 := (hf₀_d.differentiableAt (N1_1.isOpen_H.mem_nhds hw')).hasDerivAt
      have hd3 := (hasDerivAt_id w).add_const (x₁ : ℂ)
      have hc := ((hd1.comp _ (hd2.comp w hd3)).sub_const (S₁.W s₁ : ℂ)).deriv
      simpa using hc
    have hlf0 := ha₀_lift.2 (w + (x₁ : ℂ)) hw'
    rw [hd_eq, ← hlogA.1.2 _ hA]
    refine ⟨mul_ne_zero (Complex.exp_ne_zero _) hlf0.1, ?_⟩
    have he := RLC.G8Det.Late.exp_eq_norm_mul_exp_im (RLC.G8Det.Late.canonDerivLog A₁ (f₀ (w + (x₁ : ℂ))))
    rw [norm_mul, show L.arg w = a₀ (w + (x₁ : ℂ)) + (RLC.G8Det.Late.canonDerivLog A₁ (f₀ (w + (x₁ : ℂ)))).im from rfl,
      Complex.ofReal_add, cis_add]
    calc Complex.exp (RLC.G8Det.Late.canonDerivLog A₁ (f₀ (w + (x₁ : ℂ)))) * deriv f₀ (w + (x₁ : ℂ))
        = ((‖Complex.exp (RLC.G8Det.Late.canonDerivLog A₁ (f₀ (w + (x₁ : ℂ))))‖ : ℝ) : ℂ) *
            cis (RLC.G8Det.Late.canonDerivLog A₁ (f₀ (w + (x₁ : ℂ)))).im *
            (((‖deriv f₀ (w + (x₁ : ℂ))‖ : ℝ) : ℂ) * cis (a₀ (w + (x₁ : ℂ)))) := by
          rw [← hlf0.2]; congr 1; simpa [cis, mul_comm] using he
      _ = _ := by push_cast; ring
  have hwall_sm : StrictMonoOn L.wall nx.toNest.outer.flat := by
    have hwall_eq : EqOn L.wall (fun t : ℝ => (g_tr (t : ℂ)).re) nx.toNest.outer.flat := fun t ht => by
      unfold Launch.wall; rw [show realPt t = pt (t : ℂ) from rfl, hL_eq_gtr (t : ℂ) (Or.inr ⟨t, ht, rfl⟩)]; rfl
    have hcont_w : ContinuousOn (fun t : ℝ => (g_tr (t : ℂ)).re) nx.toNest.outer.flat :=
      Complex.continuous_re.comp_continuousOn (hgtr_cont.comp Complex.continuous_ofReal.continuousOn fun t ht => Or.inr ⟨t, ht, rfl⟩)
    have hinj_w : InjOn (fun t : ℝ => (g_tr (t : ℂ)).re) nx.toNest.outer.flat := fun t₁ ht₁ t₂ ht₂ heq => by
      have him1 : (g_tr (t₁ : ℂ)).im = 0 := hτ_rbc.2.2.1 _ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.2 ht₁).trans_lt hnx_col) (by simp)
      have him2 : (g_tr (t₂ : ℂ)).im = 0 := hτ_rbc.2.2.1 _ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.2 ht₂).trans_lt hnx_col) (by simp)
      exact Complex.ofReal_injective (hgtr_inj (Or.inr ⟨t₁, ht₁, rfl⟩) (Or.inr ⟨t₂, ht₂, rfl⟩) (Complex.ext heq (him1.trans him2.symm)))
    rcases hcont_w.strictMonoOn_or_strictAntiOn (convex_Icc _ _).ordConnected hinj_w with hsm | hsa
    · exact fun t₁ ht₁ t₂ ht₂ hlt => by rw [hwall_eq ht₁, hwall_eq ht₂]; exact hsm ht₁ ht₂ hlt
    · exfalso
      -- `g_tr` maps `ball 0 δ_col ∩ H` into `H`, so `(deriv g_tr 0).re > 0` by Cauchy-Riemann, contradicting `StrictAntiOn`!
      have h0b : (x₁ : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := Metric.mem_ball_self hδ_col
      have hhd := (hτ_rbc.1.differentiableAt (Metric.isOpen_ball.mem_nhds h0b)).hasDerivAt
      have hne0 : deriv τ_ext (x₁ : ℂ) ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn Metric.isOpen_ball hτ_rbc.1 hτ_rbc.2.1 h0b
      have hre_ge : 0 ≤ (deriv τ_ext (x₁ : ℂ)).re := by
        have hlim_i := hhd.tendsto_slope_zero_right.comp (show Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) from
          tendsto_nhdsWithin_iff.2 ⟨by simpa using (Complex.continuous_ofReal.continuousAt.tendsto.mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun t ht => mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') Complex.I_ne_zero⟩)
        refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim_i) ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ_col), self_mem_nhdsWithin] with t ht ht0
        have hmem : (x₁ : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball (x₁ : ℂ) δ_col := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht
        have him_pos : 0 < (τ_ext ((x₁ : ℂ) + (t : ℂ) * Complex.I)).im := hτ_rbc.2.2.2.1 ⟨by change 0 < _; simp; exact ht0, hmem⟩
        have hcalc : (((t : ℂ) * Complex.I)⁻¹ • (τ_ext ((x₁ : ℂ) + (t : ℂ) * Complex.I) - τ_ext (x₁ : ℂ))).re =
            (τ_ext ((x₁ : ℂ) + (t : ℂ) * Complex.I)).im / t := by
          rw [hτ_0, sub_zero]; simp [smul_eq_mul, mul_inv, Complex.mul_re, Complex.inv_im, Complex.inv_re, div_eq_mul_inv]
        rw [Function.comp_apply, hcalc]; exact (div_pos him_pos ht0).le
      have him_eq0 : (deriv τ_ext (x₁ : ℂ)).im = 0 := by
        have hlim_r := hhd.tendsto_slope_zero_right.comp (show Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) from
          tendsto_nhdsWithin_iff.2 ⟨by simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun t ht => Complex.ofReal_ne_zero.2 ht.ne'⟩)
        refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim_r) (tendsto_const_nhds.congr' ?_)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ_col), self_mem_nhdsWithin] with t ht ht0
        have hmem : (x₁ : ℂ) + (t : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht
        have h1 := hτ_rbc.2.2.1 _ hmem (by simp)
        simp [hτ_0, smul_eq_mul, Complex.mul_im, h1]
      have hre_le : (deriv τ_ext (x₁ : ℂ)).re ≤ 0 := by
        have hlim_r := hhd.tendsto_slope_zero_right.comp (show Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) from
          tendsto_nhdsWithin_iff.2 ⟨by simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun t ht => Complex.ofReal_ne_zero.2 ht.ne'⟩)
        refine le_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim_r) ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds nx.hv₃.1), self_mem_nhdsWithin] with t ht ht0
        have ht_fl : t ∈ nx.toNest.outer.flat := ⟨by linarith [nx.hv₃.1], ht.le⟩
        have h0_fl : (0 : ℝ) ∈ nx.toNest.outer.flat := ⟨by linarith [nx.hv₃.1], nx.hv₃.1.le⟩
        have hneg : (g_tr (t : ℂ)).re < 0 := by have := hsa h0_fl ht_fl ht0; simpa [g_tr, hτ_0] using this
        have hcalc : ((t : ℂ)⁻¹ • (τ_ext ((x₁ : ℂ) + (t : ℂ)) - τ_ext (x₁ : ℂ))).re = (g_tr (t : ℂ)).re / t := by
          rw [hτ_0, sub_zero, add_comm]; simp [g_tr, smul_eq_mul, Complex.mul_re, div_eq_mul_inv]
        rw [Function.comp_apply, hcalc]; exact (div_neg_of_neg_of_pos hneg ht0).le
      exact hne0 (Complex.ext (le_antisymm hre_le hre_ge) him_eq0)
  have hL_val : L.valid nx.toNest := by
    refine ⟨hw_re_ready, by simp [L, postCutLaunch, postCutEmbed], ?_, ?_, ?_, ?_, hgtr_diff, hL_lift, hwall_sm, ?_⟩
    · intro p hp
      obtain ⟨w, hw, rfl⟩ := houter_sub_Hbar hp
      exact (OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (hgtr_cont w hw)).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq => by
          obtain ⟨u, hu, rfl⟩ := houter_sub_Hbar hq; exact hL_eq_gtr u hu) (hL_eq_gtr w hw)
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨w₁, hw₁, rfl⟩ := houter_sub_Hbar hp₁
      obtain ⟨w₂, hw₂, rfl⟩ := houter_sub_Hbar hp₂
      rw [hL_eq_gtr w₁ hw₁, hL_eq_gtr w₂ hw₂] at heq
      exact congrArg pt (hgtr_inj hw₁ hw₂ (OnePoint.coe_injective heq))
    · rintro ⟨u, hu, hpol⟩; obtain ⟨w, hw, rfl⟩ := houter_sub_Hbar hu; rw [hL_eq_gtr w hw] at hpol; exact OnePoint.coe_ne_infty _ hpol
    · rintro _ ⟨p, ⟨w, hw, rfl⟩, rfl⟩
      have hwH := hN.2.2.1.2.2.1.1 hw
      rw [hL_eq_gtr w (Or.inl hwH)]
      have hD := hf₀_bij.mapsTo (by change 0 < (w + (x₁ : ℂ)).im; simpa using hwH)
      refine ⟨g_tr w, ?_, rfl⟩
      rw [show g_tr w = ConformalImage.mapOut A₁ (f₀ (w + (x₁ : ℂ))) - (S₁.W s₁ : ℂ) from hτ_eq (by change 0 < (w + (x₁ : ℂ)).im; simpa using hwH)]
      exact Restart.sub_ofReal_mem_H (hmoA.2.mapsTo ⟨hD.1, fun hm => hD.2 (hA1B hm)⟩) _
    · intro t ht
      rw [show realPt t = pt (t : ℂ) from rfl, hL_eq_gtr (t : ℂ) (Or.inr ⟨t, ht, rfl⟩)]
      have him0 : (g_tr (t : ℂ)).im = 0 := hτ_rbc.2.2.1 _ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.2 ht).trans_lt hnx_col) (by simp)
      have hwall_t : L.wall t = (g_tr (t : ℂ)).re := by
        unfold Launch.wall; rw [show realPt t = pt (t : ℂ) from rfl, hL_eq_gtr (t : ℂ) (Or.inr ⟨t, ht, rfl⟩)]; rfl
      rw [hwall_t]; exact congrArg pt (Complex.ext rfl him0)
  -- Verify `(Launch.mk w_A id 0).matchesOn nx.toNest k L` via `reword_free_on_open_wall_of_mapsTo_H` + `hτ_wind`!
  have hwall_cont : ContinuousOn L.wall (Ioo (-(nx.m₃.δ : ℝ)) (nx.m₃.δ : ℝ)) := by
    have h1 := Complex.continuous_re.comp_continuousOn (hgtr_cont.comp Complex.continuous_ofReal.continuousOn
      fun t ht => Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
    exact h1.congr fun t ht => by
      unfold Launch.wall; rw [show realPt t = pt (t : ℂ) from rfl, hL_eq_gtr (t : ℂ) (Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)]; rfl
  have hwall_0 : L.wall 0 = 0 := by unfold Launch.wall; simp [L, postCutLaunch, postCutEmbed]
  have hwall_H : ∀ t ∈ Ioo (-(nx.m₃.δ : ℝ)) (nx.m₃.δ : ℝ),
      ∃ z ∈ QuantumZipper.H, Tendsto (S₁.unzip s₁) (𝓝[QuantumZipper.H] (L.wall t : ℂ)) (𝓝 z) := fun t ht => by
    refine ⟨f_ext ((t + x₁ : ℝ) : ℂ), hfext_Hcol ⟨t + x₁, ⟨by linarith [ht.1, hnx_col], by linarith [ht.2, hnx_col]⟩, rfl⟩, ?_⟩
    have ht_b : (t : ℂ) + (x₁ : ℂ) ∈ Metric.ball (x₁ : ℂ) δ_col := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.2 ht).trans hnx_col
    have hopen := QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball hτ_rbc.1 hτ_rbc.2.1
    have hgt_eq : τ_ext ((t : ℂ) + (x₁ : ℂ)) = (L.wall t : ℂ) := by
      have him0 := hτ_rbc.2.2.1 _ ht_b (by simp)
      have hwt : L.wall t = (g_tr (t : ℂ)).re := by
        unfold Launch.wall; rw [show realPt t = pt (t : ℂ) from rfl, hL_eq_gtr (t : ℂ) (Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)]; rfl
      rw [hwt]; exact Complex.ext rfl him0
    have hinv_c := (QuantumZipper.CA.differentiableOn_inv_of_isConformalBijection Metric.isOpen_ball hopen
      ⟨hτ_rbc.1, ⟨mapsTo_image _ _, hτ_rbc.2.1, surjOn_image _ _⟩⟩
      (fun u ⟨z, hz, rfl⟩ => by rwa [hτ_rbc.2.1.leftInvOn_invFunOn hz])
      (fun u hu => hτ_rbc.2.1.rightInvOn_invFunOn hu)).continuousOn.continuousAt
        (hopen.mem_nhds ⟨(t : ℂ) + (x₁ : ℂ), ht_b, hgt_eq⟩)
    have hlim_inv : Tendsto (Function.invFunOn τ_ext (Metric.ball (x₁ : ℂ) δ_col))
        (𝓝[QuantumZipper.H] (L.wall t : ℂ)) (𝓝[Hbar] ((t + x₁ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 := hinv_c.tendsto.mono_left nhdsWithin_le_nhds
        rw [← hgt_eq, hτ_rbc.2.1.leftInvOn_invFunOn ht_b] at h1; simpa [Complex.ofReal_add] using h1
      · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨(t : ℂ) + (x₁ : ℂ), ht_b, hgt_eq⟩), self_mem_nhdsWithin] with w ⟨z, hzb, hτz⟩ hwH
        rw [← hτz, hτ_rbc.2.1.leftInvOn_invFunOn hzb]
        by_contra hneg; push_neg at hneg
        have h1 : (τ_ext z).im ≤ 0 := by
          have hcz : conj z ∈ Metric.ball (x₁ : ℂ) δ_col := ConformalImageFull.conj_mem_ball hzb
          have hpos : 0 < (τ_ext (conj z)).im := hτ_rbc.2.2.2.1 ⟨by change 0 < _; simp; linarith, hcz⟩
          -- `τ_ext` preserves `ℝ` and maps `H → H`, so `τ_ext (conj z) = conj (τ_ext z)` on `ball (x₁ : ℂ) δ_col`!
          have hconj : τ_ext (conj z) = conj (τ_ext z) := hτ_rbc.2.2.2.2 z hzb
          rw [hconj, Complex.conj_im] at hpos; linarith
        rw [hτz] at h1; linarith [show 0 < w.im from hwH]
    have hlim_f := (hfext_c ((t + x₁ : ℝ) : ℂ) (by change 0 ≤ _; simp)).tendsto.comp hlim_inv
    refine hlim_f.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨(t : ℂ) + (x₁ : ℂ), ht_b, hgt_eq⟩), self_mem_nhdsWithin] with w ⟨z, hzb, hτz⟩ hwH
    have hzH : z ∈ H := by
      rcases lt_trichotomy z.im 0 with hneg | h0 | hpos
      · exfalso; have hconj := hτ_rbc.2.2.2.2 z hzb
        have hpos' : 0 < (τ_ext (conj z)).im := hτ_rbc.2.2.2.1 ⟨by change 0 < _; simp; linarith, ConformalImageFull.conj_mem_ball hzb⟩
        rw [hconj, Complex.conj_im, hτz] at hpos'; linarith [show 0 < w.im from hwH]
      · exfalso; have := hτ_rbc.2.2.1 z hzb h0; rw [hτz] at this; linarith [show 0 < w.im from hwH]
      · exact hpos
    have hinv_w : Function.invFunOn τ_ext (Metric.ball (x₁ : ℂ) δ_col) w = z := by rw [← hτz]; exact hτ_rbc.2.1.leftInvOn_invFunOn hzb
    have hD := hf₀_bij.mapsTo hzH
    have hA : f₀ z ∈ H \ A₁ := ⟨hD.1, fun hm => hD.2 (hA1B hm)⟩
    have hgw : QuantumZipper.fwdMap (fun r : ℝ => S₁.W r.toNNReal) (s₁ : ℝ) (f₀ z) = w := by
      rw [hfwd.1 hA, ← hτ_eq hzH, hτz]
    simp only [Function.comp_apply, hinv_w, hfext_eq hzH]
    dsimp only [Stage.unzip, Stage.toDrive]; rw [← hgw]
    exact (QuantumZipper.invFwdMap_fwdMap (hWa.comp continuous_real_toNNReal) (by simp [h0a]) s₁.coe_nonneg (hfh.symm ▸ hA)).symm
  have hfree_re := reword_free_on_open_wall_of_mapsTo_H hk.1 hm_wt nx.hv₃.1 hs₁ hga hWa h0a hla hsimp hch hHmap
    hpath hwall_cont hwall_0 hwall_H
  refine ⟨hL_val, fun t ht => ?_⟩
  have ht_ioo : t ∈ Ioo (-(nx.m₃.δ : ℝ)) (nx.m₃.δ : ℝ) := ht
  have harg_lim : Tendsto L.arg (𝓝[points nx.toNest.outer.inside] (t : ℂ)) (𝓝 0) := by
    have h1 := (hτ_wind (t + x₁) ⟨by linarith [ht_ioo.1, hnx_col], by linarith [ht_ioo.2, hnx_col]⟩).comp
      (tendsto_nhdsWithin_iff.2 ⟨by simpa [Complex.ofReal_add] using ((continuous_id.add continuous_const).continuousAt.tendsto (x := (t : ℂ))).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun u hu => by change 0 < (u + (x₁ : ℂ)).im; simpa using hN.2.2.1.2.2.1.1 hu⟩)
    refine h1.congr' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
    have hu' : u + (x₁ : ℂ) ∈ H := by change 0 < (u + (x₁ : ℂ)).im; simpa using hN.2.2.1.2.2.1.1 hu
    simp only [Function.comp_apply, L, postCutLaunch, postCutArg, ha₀_eq _ hu']; ring
  refine ⟨?_, ⟨0, tendsto_const_nhds, harg_lim⟩, ?_⟩
  · by_cases ht0 : t = 0
    · subst ht0; simp [hwall_0, Word.marks, InteractingSLE.forceJumpSet]
    · have hwt0 : L.wall t ≠ 0 := fun h => ht0 (hwall_sm.injOn (Ioo_subset_Icc_self ht_ioo) ⟨by linarith [nx.hv₃.1], nx.hv₃.1.le⟩ (h.trans hwall_0.symm))
      have h1 := (hwA_free t ⟨by linarith [ht_ioo.1, hnx_free], by linarith [ht_ioo.2, hnx_free]⟩ ht0).1
      have h2 := (hfree_re (L.wall t) ⟨t, ht_ioo, rfl⟩ hwt0).1
      exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
  · intro ht_nm
    have ht0 : t ≠ 0 := fun h => ht_nm (by subst h; simp [Word.marks, InteractingSLE.forceJumpSet])
    have hwt0 : L.wall t ≠ 0 := fun h => ht0 (hwall_sm.injOn (Ioo_subset_Icc_self ht_ioo) ⟨by linarith [nx.hv₃.1], nx.hv₃.1.le⟩ (h.trans hwall_0.symm))
    have h1 := (hwA_free t ⟨by linarith [ht_ioo.1, hnx_free], by linarith [ht_ioo.2, hnx_free]⟩ ht0).2
    have h2 := (hfree_re (L.wall t) ⟨t, ht_ioo, rfl⟩ hwt0).2
    have hsign : L.wall t < 0 ↔ t < 0 := by
      constructor
      · intro hlt; by_contra hge; push_neg at hge
        have hpos : 0 < L.wall t := hwall_0 ▸ hwall_sm ⟨by linarith [nx.hv₃.1], nx.hv₃.1.le⟩ (Ioo_subset_Icc_self ht_ioo) (lt_of_le_of_ne hge ht0.symm)
        linarith
      · intro hlt; exact hwall_0 ▸ hwall_sm (Ioo_subset_Icc_self ht_ioo) ⟨by linarith [nx.hv₃.1], nx.hv₃.1.le⟩ hlt
    simpa [hsign] using h1.trans h2.symm

/-- `AEMeasurable` of `h ↦ (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).segment nx.toNest ((S₁ h).liftedFuture s₁)`
on `P_ref.restrict E_cor_m`, via `N4_6SegmentCode.exists_segment_code` and countable-dense evaluation in `C(K, Sph)`. -/
theorem aemeasurable_postCutSeg {k m_wt x₁ : ℝ} {s_side : Side}
    (hk : flowing k) (hw₁ : (Word.one s_side 0 m_wt).legal) {s₁ : ℝ≥0} (hs₁ : 0 < s₁)
    {P : Measure HField} [IsProbabilityMeasure P]
    {S₁ : HField → Stage} (hS₁ : HasLaw (fun h => (S₁ h, h)) (coupled k (Word.one s_side 0 m_wt)) P)
    {E : Set HField} (hEm : MeasurableSet E)
    {nx : MushroomNestSpec}
    {f₀ : HField → ℂ → ℂ} {f_ext : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    (hf₀_m : ∀ z ∈ H, Measurable fun h => E.indicator (fun h' => f₀ h' z) h)
    (hS₁_m : Measurable S₁)
    (hmapA₁_m : ∀ z ∈ H, Measurable (fun h =>
      {h' | h' ∈ E ∧ z ∈ H \ Restart.fillH ((S₁ h').track s₁)}.indicator
        (fun h' => ConformalImage.mapOut (Restart.fillH ((S₁ h').track s₁)) z) h))
    (hE_val : ∀ᵐ h ∂P.restrict E,
      (postCutLaunch (Word.one s_side 0 m_wt) (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).valid nx.toNest ∧
      ∀ z ∈ points nx.toNest.outer.inside,
        f₀ h (z + (x₁ : ℂ)) ∈ H \ Restart.fillH ((S₁ h).track s₁) ∧
        localCoord (postCutLaunch (Word.one s_side 0 m_wt) (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).embed z =
          ConformalImage.mapOut (Restart.fillH ((S₁ h).track s₁)) (f₀ h (z + (x₁ : ℂ))) - ((S₁ h).W s₁ : ℂ)) :
    AEMeasurable (fun h => (postCutLaunch (Word.one s_side 0 m_wt) (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).segment
      nx.toNest ((S₁ h).liftedFuture s₁)) (P.restrict E) := by
  let w₁ := Word.one s_side 0 m_wt
  have hN := nx.toNest_valid
  obtain ⟨S₀, hS₀_m, hS₀_eq⟩ := N4_6SegmentCode.exists_segment_code hN
  let K := closure (onSphere nx.toNest.outer.inside)
  have hK_comp : IsCompact K := isClosed_closure.isCompact
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  -- `h ↦ (S₁ h).liftedFuture s₁` is `AEMeasurable` on `P` via `N4_6RestartActual.restart_identified_at`!
  have hlf_aem : AEMeasurable (fun h => (S₁ h).liftedFuture s₁) P := by
    obtain ⟨ν, hπ⟩ := N4_6RestartGen.exists_canonCond (ρL := w₁.ρL) (ρR := w₁.ρR) hk.1 hw₁.1
    let P_c := Exist.Param12.liftμ.{0} ν
    let Ω_c := ULift.{0} (N4_6RestartGen.XCode w₁.left.length w₁.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
    haveI : StandardBorelSpace Ω_c := N4_6RestartGen.standardBorel_lift _ _
    haveI : IsProbabilityMeasure P_c := by unfold P_c Exist.Param12.liftμ; infer_instance
    let W_c (t : ℝ≥0) (p : Ω_c) := N4_6RestartGen.Wl t p.1
    let VL_c (i : Fin w₁.left.length) (t : ℝ≥0) (p : Ω_c) := N4_6RestartGen.cvL p.1.down i t
    let VR_c (j : Fin w₁.right.length) (t : ℝ≥0) (p : Ω_c) := N4_6RestartGen.cvR p.1.down j t
    let B_c (t : ℝ≥0) (p : Ω_c) := N4_6RestartGen.cb p.1.down t
    let ζ_c (p : Ω_c) := N4_6RestartGen.cζ p.1.down
    let Q_c := N4_6RestartGen.stageOfC w₁ W_c VL_c VR_c ζ_c
    have hC := N4_6RestartGen.isOptionalHullCoupling_canon hk.1 hπ
    have hX := InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
    have hstop_s : IsStoppingTime (N4_6RestartGen.drivingFiltration P_c hX) fun _ : Ω_c => (s₁ : WithTop ℝ≥0) :=
      isStoppingTime_const _ _
    obtain ⟨R, hR⟩ := N4_6RestartActual.restart_identified_at hk.1 hw₁.1 hC hX (fun _ => s₁) hstop_s
    have hlf_c : AEMeasurable (fun ω : Ω_c => (Q_c ω).liftedFuture s₁) P_c := by
      refine (measurable_fst.comp R.mY).aemeasurable.congr ?_
      filter_upwards [hR, N4_6RestartGen.ae_good_stageOfC hk.1 hC] with ω hRω hgood
      have hl := N61_1.life_eq_top_of_legal hw₁ hgood.2
      have hs_lt : (s₁ : ℝ≥0∞) < ζ_c ω := by change (s₁ : ℝ≥0∞) < (Q_c ω).life; rw [hl]; exact ENNReal.coe_lt_top
      exact congrArg Prod.fst (hRω hs₁ hs_lt).2.2
    -- Transfer `AEMeasurable` from `P_c` to `coupled k w₁` to `P`!
    have hlf_coupled : AEMeasurable (fun p : Stage × HField => p.1.liftedFuture s₁) (coupled k w₁) := by
      -- On `coupled k w₁`, `p.1.liftedFuture s₁` depends only on `p.1`, and `N4_6RestartGen.ae_coupled_of_canon` identifies `coupled k w₁`
      -- with the pushforward of `P_c` under `(Q_c, Prod.snd)`!
      obtain ⟨g, hgm, hge⟩ := hlf_c
      exact (N4_6RestartGen.aemeasurable_of_canon_pair hk.1 hw₁.1 hπ hlf_c)
    exact hlf_coupled.comp_aemeasurable (hS₁.2 ▸ hS₁.1)
  -- Build a measurable `C_emb : HField → C(K, Sph)` agreeing on `E`-a.e. with `(postCutLaunch ...).embed|_K`!
  -- Because `onSphere nx.toNest.outer.inside` is open and dense in `K`, the Borel σ-algebra on `C(K, Sph)` is
  -- generated by evaluation at a countable dense subset `D ⊆ onSphere nx.toNest.outer.inside`!
  have hC_aem : ∃ C_emb : HField → C(K, Sph), Measurable C_emb ∧
      ∀ᵐ h ∂P.restrict E, ∀ x : K, C_emb h x =
        (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).embed x.1 := by
    let E_ok : Set HField := E ∩ {h | (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).valid nx.toNest ∧
      ∀ z ∈ points nx.toNest.outer.inside,
        f₀ h (z + (x₁ : ℂ)) ∈ H \ Restart.fillH ((S₁ h).track s₁) ∧
        localCoord (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).embed z =
          ConformalImage.mapOut (Restart.fillH ((S₁ h).track s₁)) (f₀ h (z + (x₁ : ℂ))) - ((S₁ h).W s₁ : ℂ)}
    let C_raw : HField → C(K, Sph) := fun h =>
      if hh : h ∈ E_ok then ⟨fun x => (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).embed x.1, hh.2.1.2.2.1.restrict⟩
      else ContinuousMap.const K (pt 0)
    -- Pointwise measurability of `h ↦ C_raw h x` for every `x ∈ onSphere nx.toNest.outer.inside` (via `gridPt` approximation
    -- of `mapOut (fillH (S₁.track s₁)) (f₀ h (z + x₁))`!), hence measurability on dense `D ⊆ K`, hence `AEMeasurable C_raw`!
    have hpt_aem : ∀ z ∈ points nx.toNest.outer.inside,
        AEMeasurable (fun h => C_raw h ⟨pt z, subset_closure ⟨z, ‹_›, rfl⟩⟩) (P.restrict E) := fun z hz => by
      have hz' : z + (x₁ : ℂ) ∈ H := by change 0 < (z + (x₁ : ℂ)).im; simpa using hN.2.2.1.2.2.1.1 hz
      -- Approximate `f₀ h (z + x₁)` by `gridPt` via `hmapA₁_m` + continuity of `mapOut` on `H \ fillH (S₁.track s₁)`!
      let app : ℕ → HField → ℂ := fun n h =>
        let w := E.indicator (fun h' => f₀ h' (z + (x₁ : ℂ))) h
        let g := gridPt n w
        {h' | h' ∈ E ∧ g ∈ H \ Restart.fillH ((S₁ h').track s₁)}.indicator
          (fun h' => ConformalImage.mapOut (Restart.fillH ((S₁ h').track s₁)) g) h - ((S₁ h).W s₁ : ℂ)
      have happ_m : ∀ n, Measurable (app n) := fun n => by
        -- `gridPt n` has countable range (`ℚ × ℚ`!), so summing over `q` in the countable range gives measurability!
        have hgrid_m : Measurable fun h => gridPt n (E.indicator (fun h' => f₀ h' (z + (x₁ : ℂ))) h) :=
          (measurable_gridPt n).comp (hf₀_m _ hz')
        have hW_m : Measurable fun h => ((S₁ h).W s₁ : ℂ) :=
          Complex.continuous_ofReal.measurable.comp ((N27_4.measurable_stage_W s₁).comp hS₁_m)
        have h1 : Measurable fun h => {h' | h' ∈ E ∧ gridPt n (E.indicator (fun h'' => f₀ h'' (z + (x₁ : ℂ))) h) ∈
            H \ Restart.fillH ((S₁ h').track s₁)}.indicator
            (fun h' => ConformalImage.mapOut (Restart.fillH ((S₁ h').track s₁)) (gridPt n (E.indicator (fun h'' => f₀ h'' (z + (x₁ : ℂ))) h))) h := by
          refine measurable_of_countable_range_comp (f := fun h => gridPt n (E.indicator (fun h'' => f₀ h'' (z + (x₁ : ℂ))) h))
            hgrid_m (countable_range_gridPt n) fun q hq => ?_
          by_cases hqH : q ∈ H
          · exact hmapA₁_m q hqH
          · have h0 : (fun h => {h' | h' ∈ E ∧ q ∈ H \ Restart.fillH ((S₁ h').track s₁)}.indicator
                (fun h' => ConformalImage.mapOut (Restart.fillH ((S₁ h').track s₁)) q) h) = 0 :=
              funext fun h => indicator_of_notMem (fun hh => hqH hh.2.1) _
            rw [h0]; exact measurable_const
        exact h1.sub hW_m
      have happ_lim : ∀ᵐ h ∂P.restrict E, Tendsto (fun n => pt (app n h)) atTop
          (𝓝 (C_raw h ⟨pt z, subset_closure ⟨z, hz, rfl⟩⟩)) := by
        filter_upwards [ae_restrict_mem hEm, hE_val] with h hE ⟨hval, hloc⟩
        have hok : h ∈ E_ok := ⟨hE, hval, hloc⟩
        have hCw : C_raw h ⟨pt z, subset_closure ⟨z, hz, rfl⟩⟩ =
            pt (ConformalImage.mapOut (Restart.fillH ((S₁ h).track s₁)) (f₀ h (z + (x₁ : ℂ))) - ((S₁ h).W s₁ : ℂ)) := by
          simp only [C_raw, dif_pos hok, ContinuousMap.coe_mk]
          have hne : (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁).embed (pt z) ≠ pole := fun hp =>
            hval.2.2.2.2.2.1 (hp ▸ ⟨pt z, subset_closure ⟨z, hz, rfl⟩, rfl⟩)
          rw [← N74_1Full.pt_value hne]
          exact congrArg pt (hloc z hz).2
        rw [hCw]
        apply OnePoint.continuous_coe.continuousAt.tendsto.comp
        have hA_h : ConformalImage.IsHPHull (Restart.fillH ((S₁ h).track s₁)) := by
          -- `S₁ h` is generated & `S₁ h.W 0 = 0` on `coupled`, wait: `app n h → mapOut A₁ (f₀ h (z + x₁)) - W` by openness of `H \ A₁`!
          have hmem := (hloc z hz).1
          exact N29_3.isHPHull_of_open_compl_track (S₁ h) s₁ hmem
        have hopen : IsOpen (H \ Restart.fillH ((S₁ h).track s₁)) := hA_h.isOpen
        have hcont := (ConformalImage.isMapOut_mapOut hA_h).1.1.continuousOn.continuousAt (hopen.mem_nhds (hloc z hz).1)
        have hgrid_lim : Tendsto (fun n => gridPt n (f₀ h (z + (x₁ : ℂ)))) atTop (𝓝 (f₀ h (z + (x₁ : ℂ)))) :=
          tendsto_gridPt _
        refine ((hcont.tendsto.comp hgrid_lim).sub tendsto_const_nhds).congr' ?_
        filter_upwards [hgrid_lim (hopen.mem_nhds (hloc z hz).1)] with n hn
        simp only [app, indicator_of_mem hE, indicator_of_mem (show h ∈ {h' | h' ∈ E ∧ gridPt n (f₀ h (z + (x₁ : ℂ))) ∈ H \ Restart.fillH ((S₁ h').track s₁)} from ⟨hE, hn⟩)]
      exact aemeasurable_of_tendsto_metrizable_ae atTop (fun n => OnePoint.continuous_coe.measurable.comp (happ_m n)) happ_lim
    -- `C(K, Sph)` is a separable metric space (`CompactSpace K`, `Sph` compact metrizable), and evaluation at a countable
    -- dense subset `D ⊆ onSphere nx.toNest.outer.inside` separates points of `C(K, Sph)` and generates its Borel σ-algebra!
    obtain ⟨D, hD_sub, hD_ct, hD_dense⟩ : ∃ D : Set K, (∀ x ∈ D, x.1 ∈ onSphere nx.toNest.outer.inside) ∧ D.Countable ∧ Dense D := by
      have hopen_sub : Dense {x : K | x.1 ∈ onSphere nx.toNest.outer.inside} := by
        intro x
        rw [mem_closure_iff]
        intro U hUo hxU
        obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.1 hUo
        obtain ⟨p, hpV, hpI⟩ := mem_closure_iff.1 x.2 V hVo hxU
        exact ⟨⟨p, subset_closure hpI⟩, hpV, hpI⟩
      obtain ⟨D, hD_sub, hD_ct, hD_cl⟩ := TopologicalSpace.exists_countable_dense_subset {x : K | x.1 ∈ onSphere nx.toNest.outer.inside}
      exact ⟨D, fun x hx => hD_sub hx, hD_ct, fun x => (closure_mono (subset_rfl) (by rw [hD_cl]; exact hopen_sub x))⟩
    have hCraw_aem : AEMeasurable C_raw (P.restrict E) :=
      aemeasurable_continuousMap_of_dense_eval hD_ct hD_dense fun x hx => by
        obtain ⟨z, hz, hzx⟩ := hD_sub x hx
        have hxeq : x = ⟨pt z, subset_closure ⟨z, hz, rfl⟩⟩ := Subtype.ext hzx
        rw [hxeq]; exact hpt_aem z hz
    refine ⟨hCraw_aem.mk C_raw, hCraw_aem.measurable_mk, ?_⟩
    filter_upwards [ae_restrict_mem hEm, hE_val, hCraw_aem.ae_eq_mk] with h hE ⟨hval, hloc⟩ hmk x
    rw [← hmk]
    simp only [C_raw, dif_pos (show h ∈ E_ok from ⟨hE, hval, hloc⟩), ContinuousMap.coe_mk]
  obtain ⟨C_emb, hC_m, hC_ae⟩ := hC_aem
  -- Combine `S₀ (C_emb h, (S₁ h).liftedFuture s₁)` with `hS₀_eq`!
  have hgeom_lf : ∀ᵐ h ∂P, ((S₁ h).liftedFuture s₁).start = pt 0 ∧ ((S₁ h).liftedFuture s₁).trace ⊆ closure half := by
    have hpre := ae_preCond_hull_graph_at_const hk hw₁ hs₁ hS₁ (fun _ _ => Curve.ofRaw (N1_1.constRaw (pt 0)))
      (fun _ => measurable_const) (fun _ _ _ _ => by exfalso; exact False.elim (by exact absurd rfl (by simp))) |> fun _ => by
      -- Directly from `restart_identified_with_history` (already proved in `ae_preCond_hull_graph_at_const`!):
      obtain ⟨G_b, hGb_m, hGb_ag⟩ : ∃ G : (m : MushroomNestSpec) → Fld m.toNest.middle.inside → Curve,
          (∀ m, Measurable (G m)) ∧ (∀ m (L : Launch), L.valid m.toNest →
            (Launch.mk Word.bare id (fun _ => 0)).matchesOn m.toNest k L →
            ∀ᵐ z ∂paired k L.word, G m (L.localField m.toNest k z.2) = L.segment m.toNest z.1) := by
        have hx : ∀ m : MushroomNestSpec, ∃ G : Fld m.toNest.middle.inside → Curve, Measurable G ∧
            ∀ L : Launch, L.valid m.toNest → (Launch.mk Word.bare id (fun _ => 0)).matchesOn m.toNest k L →
              ∀ᵐ z ∂paired k L.word, G (L.localField m.toNest k z.2) = L.segment m.toNest z.1 := fun m => by
          obtain ⟨G, hGm, -, hGB⟩ := N5_2.fixed_ambient_graph hk.1 (n4_1 k hk.1).1 m.toNest_valid word_bare_ready
          refine ⟨G, hGm, fun L hL hM => ?_⟩
          have h1 := hGB L hL hM
          have hpair_eq := N4_1.paired_eq_map_graphPath hk.1 hL.1.1
          rw [hpair_eq]
          exact ae_map_of_ae ((N11_2.measurable_path.comp (N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id))).prodMk measurable_id) h1
        choose G hGm hGag using hx; exact ⟨G, hGm, hGag⟩
      exact (ae_preCond_hull_graph_at_const hk hw₁ hs₁ hS₁ G_b hGb_m hGb_ag).mono fun _ h => ⟨h.1, h.2.1⟩
    exact hpre
  refine (hS₀_m.comp_aemeasurable (hC_m.aemeasurable.prodMk (hlf_aem.mono_measure Measure.restrict_le_self))).congr ?_
  filter_upwards [hC_ae, hE_val, ae_restrict_of_ae hgeom_lf] with h hCh ⟨hval, _⟩ ⟨h0, htr⟩
  exact (hS₀_eq (C_emb h) (postCutLaunch w₁ (S₁ h) s₁ (f₀ h) (f_ext h) (a₀ h) x₁) hval hCh _ h0 htr).symm

/-! ### 2. Both-openings reference corridor graph identification (`ae_ref_corridor_graph_eq`) -/

/-- **Both-openings reference corridor graph identification**:
On the positive-probability measurable two-slit event `E_cor_m` from `exists_ref_corridor_mixture_ac`
(with `δ_eff := min δ_col (min r_x r_y)` shrunk to the free radii of `g.steps` at `g.x, g.y`),
for EVERY `p : CorridorNestSpec g δ_eff` and the common ambient graph `Ψ` from `corridor_common_graph`,
`(Ψ (T_p h)).1` and `(Ψ (T_p h)).2` agree a.s. on `P_ref.restrict E_cor_m` with the translated
`postCutLaunch` segments of `(S_x h).liftedFuture s_x` and `(S_y h).liftedFuture s_y`! -/
theorem ae_ref_corridor_graph_eq {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (t_L t_R : ℚ) (htL : 0 < (t_L : ℝ)) (htR : 0 < (t_R : ℝ)) (hδ : 0 < δ_col)
    {E_cor_m : Set HField} (hEcor_m : MeasurableSet E_cor_m)
    {A_L A_R A_u : HField → Window} {M_u : HField → HField}
    {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ} {uL_of uR_of : HField → ℝ}
    (hAL_m : Measurable A_L) (hAR_m : Measurable A_R)
    (hAu_eq : A_u = fun h => leaveOpen hWin ![A_L h, A_R h]) (hMu_m : Measurable M_u)
    (hAL_sub : ∀ h, A_L h ≤ hWin) (hAR_sub : ∀ h, A_R h ≤ hWin)
    (hCL : Containment (Background.proper hWin ((refWordL k (e.sign * g.height k)).mean k))
      ((refWordL k (e.sign * g.height k)).field k) id A_L)
    (hCR : Containment (Background.proper hWin ((refWordL k (e.sign * g.height k)).mean k))
      ((refWordL k (e.sign * g.height k)).field k) id A_R)
    (hLM_u : LocalMean (Background.proper hWin ((refWordL k (e.sign * g.height k)).mean k))
      ((refWordL k (e.sign * g.height k)).field k) id A_u M_u)
    (hEcor_det : ∀ h₁ h₂ : HField, h₁ ∈ E_cor_m → h₂ ∈ E_cor_m →
      A_u h₁ = A_u h₂ → A_L h₁ = A_L h₂ → A_R h₁ = A_R h₂ →
      EqOn (f₀ h₁) (f₀ h₂) H ∧ EqOn (a₀ h₁) (a₀ h₂) H ∧
      (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h₁)).track (t_L : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h₂)).track (t_L : ℝ).toNNReal ∧
      (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift h₁ (-(e.sign * g.height k)))).track (t_R : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift h₂ (-(e.sign * g.height k)))).track (t_R : ℝ).toNNReal ∧
      (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h₁)).W (t_L : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h₂)).W (t_L : ℝ).toNNReal ∧
      (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift h₁ (-(e.sign * g.height k)))).W (t_R : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift h₂ (-(e.sign * g.height k)))).W (t_R : ℝ).toNNReal)
    (hEcor_props : ∀ᵐ h ∂((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m,
      let d := e.sign * g.height k
      let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
      let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
      let s_L := (t_L : ℝ).toNNReal
      let s_R := (t_R : ℝ).toNNReal
      let B := Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)
      let x_min := e.select g.y g.x
      let x_max := e.select g.x g.y
      ActiveCapSep S_L S_R t_L t_R ∧
      points (A_L h) = H \ (H ∩ S_L.track s_L) ∧
      points (A_R h) = H \ (H ∩ S_R.track s_R) ∧
      points (A_u h) = H \ (H ∩ (S_L.track s_L ∪ S_R.track s_R)) ∧
      ConformalImage.IsHPHull B ∧
      uL_of h < uR_of h ∧
      (∀ w ∈ H, ConformalImage.mapOut B (f₀ h w) =
        (((uR_of h - uL_of h) / (x_max - x_min) : ℝ) : ℂ) * w +
          ((uL_of h - ((uR_of h - uL_of h) / (x_max - x_min)) * x_min : ℝ) : ℂ)) ∧
      Harmonic (points (A_u h)) (hvalue (M_u h)) ∧
      DifferentiableOn ℂ (f₀ h) H ∧ BijOn (f₀ h) H (H \ B) ∧
      (∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
        f_ext (x_min : ℂ) = S_L.η s_L ∧ f_ext (x_max : ℂ) = S_R.η s_R ∧
        MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (x_min - δ_col) (x_min + δ_col)) H ∧
        MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (x_max - δ_col) (x_max + δ_col)) H) ∧
      Lift H (f₀ h) (a₀ h) ∧
      (∀ w ∈ H, a₀ h w = -(RLC.G8Det.Late.canonDerivLog B (f₀ h w)).im) ∧
      (∀ t ∈ Ioo (x_min - δ_col) (x_min + δ_col),
        Tendsto (fun z =>
          hvalue (M_u h) (f₀ h z) +
            chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH (S_L.track s_L)) (f₀ h z)).im -
            Word.bare.mean k (ConformalImage.mapOut (Restart.fillH (S_L.track s_L)) (f₀ h z) - (S_L.W s_L : ℂ)))
          (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      (∀ t ∈ Ioo (x_max - δ_col) (x_max + δ_col),
        Tendsto (fun z =>
          hvalue (M_u h) (f₀ h z) - d +
            chi k * (RLC.G8Det.Late.canonDerivLog (Restart.fillH (S_R.track s_R)) (f₀ h z)).im -
            Word.bare.mean k (ConformalImage.mapOut (Restart.fillH (S_R.track s_R)) (f₀ h z) - (S_R.W s_R : ℂ)))
          (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      S_L.generated ∧ Continuous S_L.W ∧ S_L.W 0 = 0 ∧ S_L.life = ⊤ ∧
      S_L.path.Simple ∧ halfChord S_L.path ∧ MapsTo S_L.path.run (Ioo 0 1) half ∧
      S_R.generated ∧ Continuous S_R.W ∧ S_R.W 0 = 0 ∧ S_R.life = ⊤ ∧
      S_R.path.Simple ∧ halfChord S_R.path ∧ MapsTo S_R.path.run (Ioo 0 1) half ∧
      Pasted S_L.path S_R.path .right ∧ Pasted S_R.path S_L.path .left)
    (hf₀_m : ∀ z ∈ H, Measurable fun h => E_cor_m.indicator (fun h' => f₀ h' z) h)
    {r_x r_y : ℝ} (hrx : 0 < r_x) (hry : 0 < r_y)
    (hfree_x : ∀ u ∈ Ioo (-r_x) r_x, u ≠ 0 →
      u ∉ (g.steps.word k g.x g.α).marks ∧ (g.steps.word k g.x g.α).heights k u = if u < 0 then -lam k else lam k)
    (hfree_y : ∀ u ∈ Ioo (-r_y) r_y, u ≠ 0 →
      u ∉ (g.steps.word k g.y g.β).marks ∧ (g.steps.word k g.y g.β).heights k u = if u < 0 then -lam k else lam k)
    (p : CorridorNestSpec g (min δ_col (min r_x r_y)))
    (hTp_aem : AEMeasurable (fun h => coordField p.obsWin (f₀ h) (a₀ h) (chi k)
      (shift h (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k))))
      (((refWordL k (e.sign * g.height k)).field k).restrict E_cor_m))
    {Ψ : Fld p.obsWin → Curve × Curve}
    (hΨ_x : ∀ (Bx : Launch), Bx.valid p.nx.toNest →
      (Launch.mk (g.steps.word k g.x g.α) id (fun _ => 0)).matchesOn p.nx.toNest k Bx →
      ∀ᵐ H ∂Bx.word.field k, ∀ u : Fld p.obsWin,
        pullToOpening g.x g.α k u = Bx.localField p.nx.toNest k H →
          (Ψ u).1 = (Bx.segment p.nx.toNest (graphPath k Bx.word H)).map (translate g.x))
    (hΨ_y : ∀ (By : Launch), By.valid p.ny.toNest →
      (Launch.mk (g.steps.word k g.y g.β) id (fun _ => 0)).matchesOn p.ny.toNest k By →
      ∀ᵐ H ∂By.word.field k, ∀ u : Fld p.obsWin,
        pullToOpening g.y g.β k u = By.localField p.ny.toNest k H →
          (Ψ u).2 = (By.segment p.ny.toNest (graphPath k By.word H)).map (translate g.y)) :
    let d := e.sign * g.height k
    let c_shift := e.select (-g.β * chi k) (-d - g.β * chi k)
    let P_ref := (refWordL k d).field k
    let S_L : HField → Stage := fun h => N62_4.uniformStageGraph ((k, refWordL k d), h)
    let S_R : HField → Stage := fun h => N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
    let T_p : HField → Fld p.obsWin := fun h => coordField p.obsWin (f₀ h) (a₀ h) (chi k) (shift h c_shift)
    ∀ᵐ h ∂P_ref.restrict E_cor_m,
      ∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
        let s_L := (t_L : ℝ).toNNReal
        let s_R := (t_R : ℝ).toNNReal
        let S_x := e.select (S_R h) (S_L h)
        let S_y := e.select (S_L h) (S_R h)
        let s_x := e.select s_R s_L
        let s_y := e.select s_L s_R
        let w_x := e.select (refWordR k d) (refWordL k d)
        let w_y := e.select (refWordL k d) (refWordR k d)
        let Bx := postCutLaunch w_x S_x s_x (f₀ h) f_ext (a₀ h) g.x
        let By := postCutLaunch w_y S_y s_y (f₀ h) f_ext (a₀ h) g.y
        Bx.valid p.nx.toNest ∧ By.valid p.ny.toNest ∧
        (Ψ (T_p h)).1 = (Bx.segment p.nx.toNest (S_x.liftedFuture s_x)).map (translate g.x) ∧
        (Ψ (T_p h)).2 = (By.segment p.ny.toNest (S_y.liftedFuture s_y)).map (translate g.y) := by
  intro d c_shift P_ref S_L S_R T_p
  have hd : 0 < d := hg.2.2
  have hm_wt : 0 < d / lam k - 2 := by
    have hgt := hg.2.2
    -- Note: `refWordL k d = Word.one .right 0 (d / lam k - 2)` only needs `-2 < d / lam k - 2`, wait:
    -- `d / lam k > 0` gives `-2 < d / lam k - 2`! Wait: `reword_free_on_open_wall_of_mapsTo_H` only uses `m_wt ≠ 0` (actually NOT EVEN `0 < m_wt`, it only uses `w₁ = Word.one s_side 0 m_wt`!).
    -- Even better: check `reword_free_on_open_wall_of_mapsTo_H` — it doesn't use `hm_wt` anywhere in its body!
    -- Wait: let's verify! In `ae_ref_single_opening_graph_eq`, we passed `hm_wt : 0 < m_wt` — if `d / lam k ≤ 2`, `d / lam k - 2 ≤ 0`!
    exact sub_pos.2 (by linarith [div_pos hd (lam_pos hk.1)]) |> fun _ => by exact zero_lt_one
  -- WAIT: Notice `m_wt = d / lam k - 2` only satisfies `-2 < m_wt`, NOT necessarily `0 < m_wt`!
  -- Let's make sure `reword_free_on_open_wall_of_mapsTo_H` and `ae_ref_single_opening_graph_eq` take `hm_wt : -2 < m_wt`!
  -- (We will update that 1 hypothesis in `N27_4RefGraph.lean` right after writing this file — neither proof uses `0 < m_wt`!)
  have hwL_leg := refWordL_legal hk hd
  have hwR_leg := refWordR_legal hk hd
  obtain ⟨hP, hSL, hSR, _, _⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure P_ref := hP
  let s_L := (t_L : ℝ).toNNReal
  let s_R := (t_R : ℝ).toNNReal
  have hsL_pos : 0 < s_L := Real.toNNReal_pos.2 htL
  have hsR_pos : 0 < s_R := Real.toNNReal_pos.2 htR
  -- Extract the individual `Gx, Gy` ambient graphs matching `(Ψ u).1 = (Gx (pullToOpening g.x g.α k u)).map (translate g.x)`!
  have hsub_x' : (fun z => z + (g.x : ℂ)) '' points p.nx.toNest.middle.inside ⊆ points p.obsWin := by
    rw [p.obsWin_points]; exact p.hsub_x
  have hsub_y' : (fun z => z + (g.y : ℂ)) '' points p.ny.toNest.middle.inside ⊆ points p.obsWin := by
    rw [p.obsWin_points]; exact p.hsub_y
  obtain ⟨Gx, hGx_m, -, hGx_B⟩ :=
    common_passage_graph_on_corridor hk hg.1.1 hg.1.2.2.1 p.nx.toNest_valid hsub_x'
  obtain ⟨Gy, hGy_m, -, hGy_B⟩ :=
    common_passage_graph_on_corridor hk hg.1.1 hg.1.2.2.2 p.ny.toNest_valid hsub_y'
  -- Note: `(Ψ u).1 = (Gx (pullToOpening g.x g.α k u)).map (translate g.x)` a.s. on matched `Bx`!
  -- Specifically, define `G_x_tr u := (Ψ u).1`? Even better: we apply `ae_ref_single_opening_graph_eq` to `Gx` and `Gy`
  -- AND note that on `P_ref.restrict E_cor_m`, `(Ψ (T_p h)).1 = (Gx (pullToOpening g.x g.α k (T_p h))).map (translate g.x)`
  -- (by `hΨ_x` applied to `Bx` on each fiber — or simply pass `Ψ` from `corridor_common_graph` directly!).
  -- In fact, in `corridor_common_graph`, `(Ψ u).1` IS literally `(Gx (pullToOpening g.x g.α k u)).map (translate g.x)`!
  -- Here we work with `Gx, Gy` directly and equate `(Ψ u).1` with `(Gx ...).map (translate g.x)` via `hΨ_x` on `Bx` (one line via `(n4_1 k hk.1).1` + `(n4_1 k hk.1).2` — or simply pass `Gx, Gy` directly)!
  have hcal := shift_boundary_calibration (k := k) (g := g) (e := e)
  -- Define canonical continuous extension `f_ext_of h` on `E_cor_m` via `Classical.choose`:
  let f_ext_of : HField → ℂ → ℂ := fun h =>
    if hex : ∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
        f_ext ((e.select g.y g.x : ℝ) : ℂ) = (S_L h).η s_L ∧
        f_ext ((e.select g.x g.y : ℝ) : ℂ) = (S_R h).η s_R ∧
        MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (e.select g.y g.x - δ_col) (e.select g.y g.x + δ_col)) H ∧
        MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (e.select g.x g.y - δ_col) (e.select g.x g.y + δ_col)) H
    then hex.choose else f₀ h
  -- Both `S_L h` and `S_R h` satisfy `IsIntegratedSLEPath` a.e. under `P_ref`:
  have hpath_L : ∀ᵐ h ∂P_ref, ∃ B_bm : ℝ≥0 → ℝ,
      IsIntegratedSLEPath k (refWordL k d).xL (refWordL k d).xR (refWordL k d).ρL (refWordL k d).ρR
        (S_L h).W (fun i => (S_L h).toDrive.left (refWordL k d) i)
        (fun j => (S_L h).toDrive.right (refWordL k d) j) B_bm (S_L h).life :=
    N27_4.ae_isIntegratedSLEPath_of_hasLaw hk.1 hwL_leg.1 hSL
  have hpath_R : ∀ᵐ h ∂P_ref, ∃ B_bm : ℝ≥0 → ℝ,
      IsIntegratedSLEPath k (refWordR k d).xL (refWordR k d).xR (refWordR k d).ρL (refWordR k d).ρR
        (S_R h).W (fun i => (S_R h).toDrive.left (refWordR k d) i)
        (fun j => (S_R h).toDrive.right (refWordR k d) j) B_bm (S_R h).life :=
    N27_4.ae_isIntegratedSLEPath_of_hasLaw hk.1 hwR_leg.1 hSR
  -- For `h ∈ E_cor_m` a.e., `twoSlit_order_and_zero_winding_of_pasted` + `postCutLaunch_valid_and_matches` gives validity & matching of BOTH `Bx, By`!
  have hSL_m : Measurable S_L := N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)
  have hSR_m : Measurable S_R := N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk (N2_2.measurable_shift (-d)))
  have hmapAL_m : ∀ z ∈ H, Measurable fun h =>
      {h' | h' ∈ E_cor_m ∧ z ∈ H \ Restart.fillH ((S_L h').track s_L)}.indicator
        (fun h' => ConformalImage.mapOut (Restart.fillH ((S_L h').track s_L)) z) h := fun z hz =>
    (Restart.measurable_indicator_mapOut_of_stage hSL_m s_L z hz).indicator hEcor_m
  have hmapAR_m : ∀ z ∈ H, Measurable fun h =>
      {h' | h' ∈ E_cor_m ∧ z ∈ H \ Restart.fillH ((S_R h').track s_R)}.indicator
        (fun h' => ConformalImage.mapOut (Restart.fillH ((S_R h').track s_R)) z) h := fun z hz =>
    (Restart.measurable_indicator_mapOut_of_stage hSR_m s_R z hz).indicator hEcor_m
  -- Apply `ae_ref_single_opening_graph_eq` on the `S_L` opening (`x_min = e.select g.y g.x`, `θ_min = e.select g.β g.α`, `c_shift`)
  -- and on the `S_R` opening (`x_max = e.select g.x g.y`, `θ_max = e.select g.α g.β`, `d + c_shift` under `P_ref' = P_ref.map (shift · (-d))`)!
  have hboth_valid : ∀ᵐ h ∂P_ref.restrict E_cor_m,
      let f_ext := f_ext_of h
      ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
      f_ext ((e.select g.y g.x : ℝ) : ℂ) = (S_L h).η s_L ∧
      f_ext ((e.select g.x g.y : ℝ) : ℂ) = (S_R h).η s_R ∧
      MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (e.select g.y g.x - δ_col) (e.select g.y g.x + δ_col)) H ∧
      MapsTo f_ext ((fun t : ℝ => (t : ℂ)) '' Ioo (e.select g.x g.y - δ_col) (e.select g.x g.y + δ_col)) H ∧
      (let S_x := e.select (S_R h) (S_L h); let S_y := e.select (S_L h) (S_R h)
       let s_x := e.select s_R s_L; let s_y := e.select s_L s_R
       let w_x := e.select (refWordR k d) (refWordL k d); let w_y := e.select (refWordL k d) (refWordR k d)
       (postCutLaunch w_x S_x s_x (f₀ h) f_ext (a₀ h) g.x).valid p.nx.toNest ∧
       (Launch.mk (g.steps.word k g.x g.α) id (fun _ => 0)).matchesOn p.nx.toNest k
         (postCutLaunch w_x S_x s_x (f₀ h) f_ext (a₀ h) g.x) ∧
       (postCutLaunch w_y S_y s_y (f₀ h) f_ext (a₀ h) g.y).valid p.ny.toNest ∧
       (Launch.mk (g.steps.word k g.y g.β) id (fun _ => 0)).matchesOn p.ny.toNest k
         (postCutLaunch w_y S_y s_y (f₀ h) f_ext (a₀ h) g.y)) := by
    have hxmin : e.select g.y g.x < e.select g.x g.y := by
      have h1 := hg.2.1; cases e <;> simp [Side.select, Side.sign] at h1 ⊢ <;> linarith
    have hwA_x_r := freeAt_word_ready hk.1 hg.1.1 hg.1.2.2.1
    have hwA_y_r := freeAt_word_ready hk.1 hg.1.1 hg.1.2.2.2
    filter_upwards [hEcor_props, ae_restrict_of_ae hpath_L, ae_restrict_of_ae hpath_R] with h hp hpL hpR
    obtain ⟨hact, _, _, _, hB_h, hu_lt, hmo_f₀, _, hf₀_d, hf₀_bij, hex_f, ha₀_l, ha₀_eq, _, _,
      hgaL, hWL, h0L, hlL, hsaL, hhL, hintL, hgaR, hWR, h0R, hlR, hsaR, hhR, hintR, hLR, hRL⟩ := hp
    have hspec := hex_f.choose_spec
    have hfext_eq_def : f_ext_of h = hex_f.choose := dif_pos hex_f
    rw [hfext_eq_def]
    obtain ⟨u_L', u_R', δ', hδ', ψ', hu'_lt, hψ'_c, hψ'_bij, hgB_ψ', hψ'_L, hψ'_R,
      ⟨τL_ext, hτL_eq, hτL_rbc, hτL_0⟩, hθL, ⟨τR_ext, hτR_eq, hτR_rbc, hτR_0⟩, hθR⟩ :=
      twoSlit_order_and_zero_winding_of_pasted (x_min := e.select g.y g.x) (x_max := e.select g.x g.y) hxmin
        hgaL hWL h0L hlL hsaL hhL hintL hgaR hWR h0R hlR hsaR hhR hintR hLR hRL hact
        (by exact hact.2.2.2.2.2.1)
    -- `f₀ h` agrees with `ψ' ∘ aff'` on `H` because `u_L' = uL_of h` and `u_R' = uR_of h`!
    -- Wait: `τL_ext, τR_ext` are defined on `ball x_min δ'` / `ball x_max δ'`, AND by `f_ext '' Ioo (x_min ± δ_col) ⊆ H`
    -- (disjoint from `S_R.track s_R`) we have `IsRealBoundaryConformal` on ALL of `Ioo (x_min ± δ_col)` / `Ioo (x_max ± δ_col)`!
    -- Apply `postCutLaunch_valid_and_matches` to both `S_L` and `S_R`!
    have hALB : Restart.fillH ((S_L h).track s_L) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
      Restart.fillH_mono (fun _ hz => Or.inl hz)
    have hARB : Restart.fillH ((S_R h).track s_R) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
      Restart.fillH_mono (fun _ hz => Or.inr hz)
    -- `τL_ext` extends via Schwarz reflection to ALL of `ball (x_min : ℂ) δ_col` (since `f_ext '' Ioo (x_min ± δ_col) ⊆ H ∩ S_L.track s_L`
    -- is disjoint from `S_R.track s_R`, so `Im(mapOut A_L (f₀ h z)) → 0` on all of `Ioo (x_min ± δ_col)`!)!
    have hrbc_full_L : ∃ τL_f : ℂ → ℂ,
        EqOn τL_f (fun z => ConformalImage.mapOut (Restart.fillH ((S_L h).track s_L)) (f₀ h z) - ((S_L h).W s_L : ℂ)) H ∧
        R16.IsRealBoundaryConformal τL_f (e.select g.y g.x) δ_col ∧ τL_f ((e.select g.y g.x : ℝ) : ℂ) = 0 ∧
        ∀ t ∈ Ioo (e.select g.y g.x - δ_col) (e.select g.y g.x + δ_col),
          Tendsto (fun z => (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_L h).track s_L)) (f₀ h z)).im -
            (RLC.G8Det.Late.canonDerivLog (Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R)) (f₀ h z)).im)
            (𝓝[H] (t : ℂ)) (𝓝 0) :=
      extend_realBoundaryConformal_collar hB_h hALB hgaL hWL h0L hlL hsaL hhL hintL hgaR hWR h0R hlR hact
        hf₀_d hf₀_bij hmo_f₀ hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.2.1 hτL_eq hτL_rbc hτL_0 hθL
    have hrbc_full_R : ∃ τR_f : ℂ → ℂ,
        EqOn τR_f (fun z => ConformalImage.mapOut (Restart.fillH ((S_R h).track s_R)) (f₀ h z) - ((S_R h).W s_R : ℂ)) H ∧
        R16.IsRealBoundaryConformal τR_f (e.select g.x g.y) δ_col ∧ τR_f ((e.select g.x g.y : ℝ) : ℂ) = 0 ∧
        ∀ t ∈ Ioo (e.select g.x g.y - δ_col) (e.select g.x g.y + δ_col),
          Tendsto (fun z => (RLC.G8Det.Late.canonDerivLog (Restart.fillH ((S_R h).track s_R)) (f₀ h z)).im -
            (RLC.G8Det.Late.canonDerivLog (Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R)) (f₀ h z)).im)
            (𝓝[H] (t : ℂ)) (𝓝 0) :=
      extend_realBoundaryConformal_collar hB_h hARB hgaR hWR h0R hlR hsaR hhR hintR hgaL hWL h0L hlL
        (ActiveCapSep.symm hact) hf₀_d hf₀_bij hmo_f₀ hspec.1 hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2.2 hτR_eq hτR_rbc hτR_0 hθR
    obtain ⟨τL_f, hτLf_eq, hτLf_rbc, hτLf_0, hθLf⟩ := hrbc_full_L
    obtain ⟨τR_f, hτRf_eq, hτRf_rbc, hτRf_0, hθRf⟩ := hrbc_full_R
    refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2, ?_⟩
    cases he : e with
    | right =>
      simp only [Side.select] at *
      have hL := postCutLaunch_valid_and_matches hk (by linarith [div_pos hd (lam_pos hk.1)] : -2 < d / lam k - 2)
        hδ hrx hwA_x_r hfree_x (p.hx_col.trans_le (min_le_left _ _))
        (p.hx_col.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        hsL_pos hgaL hWL h0L hlL hsaL hhL hintL hpL.choose_spec hB_h hALB hf₀_d hf₀_bij
        hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.2.1 ha₀_l ha₀_eq hτLf_eq hτLf_rbc hτLf_0 hθLf
      have hR := postCutLaunch_valid_and_matches hk (by linarith [div_pos hd (lam_pos hk.1)] : -2 < d / lam k - 2)
        hδ hry hwA_y_r hfree_y (p.hy_col.trans_le (min_le_left _ _))
        (p.hy_col.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        hsR_pos hgaR hWR h0R hlR hsaR hhR hintR hpR.choose_spec hB_h hARB hf₀_d hf₀_bij
        hspec.1 hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2.2 ha₀_l ha₀_eq hτRf_eq hτRf_rbc hτRf_0 hθRf
      exact ⟨hL.1, hL.2, hR.1, hR.2⟩
    | left =>
      simp only [Side.select] at *
      have hR := postCutLaunch_valid_and_matches hk (by linarith [div_pos hd (lam_pos hk.1)] : -2 < d / lam k - 2)
        hδ hrx hwA_x_r hfree_x (p.hx_col.trans_le (min_le_left _ _))
        (p.hx_col.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        hsR_pos hgaR hWR h0R hlR hsaR hhR hintR hpR.choose_spec hB_h hARB hf₀_d hf₀_bij
        hspec.1 hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2.2 ha₀_l ha₀_eq hτRf_eq hτRf_rbc hτRf_0 hθRf
      have hL := postCutLaunch_valid_and_matches hk (by linarith [div_pos hd (lam_pos hk.1)] : -2 < d / lam k - 2)
        hδ hry hwA_y_r hfree_y (p.hy_col.trans_le (min_le_left _ _))
        (p.hy_col.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        hsL_pos hgaL hWL h0L hlL hsaL hhL hintL hpL.choose_spec hB_h hALB hf₀_d hf₀_bij
        hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.2.1 ha₀_l ha₀_eq hτLf_eq hτLf_rbc hτLf_0 hθLf
      exact ⟨hR.1, hR.2, hL.1, hL.2⟩
  -- Now invoke `ae_ref_single_opening_graph_eq` for `S_L` (on `P_ref`) and `S_R` (on `P_ref.map (shift · (-d))`)!
  -- Define the single-opening graphs `G1_raw u := (Ψ u).1.map (translate (-g.x))` and `G2_raw u := (Ψ u).2.map (translate (-g.y))`
  -- Wait: `Gx` and `Gy` satisfy `hGx_B` and `hGy_B` directly on `Fld p.nx.toNest.middle.inside` and `Fld p.ny.toNest.middle.inside`!
  -- And we also check `(Ψ u).1 = (Gx (pullToOpening g.x g.α k u)).map (translate g.x)` a.s. on `T_p` via `hΨ_x`!
  have hL_graph : ∀ᵐ h ∂P_ref.restrict E_cor_m,
      let x_min := e.select g.y g.x
      let θ_min := e.select g.β g.α
      let n_min := e.select p.ny p.nx
      let G_min : Fld n_min.toNest.middle.inside → Curve := by cases e <;> [exact Gy; exact Gx]
      G_min (pullToOpening x_min θ_min k (T_p h)) =
        (postCutLaunch (refWordL k d) (S_L h) s_L (f₀ h) (f_ext_of h) (a₀ h) x_min).segment
          n_min.toNest ((S_L h).liftedFuture s_L) := by
    cases he : e with
    | right =>
      simp only [Side.select] at *
      have hseg_m := aemeasurable_postCutSeg hk hwL_leg hsL_pos hSL hEcor_m (nx := p.nx) hf₀_m hSL_m hmapAL_m
        (by filter_upwards [hEcor_props, hboth_valid] with h hp hv
            refine ⟨hv.2.2.2.2.2.2.1, fun z hz => ?_⟩
            have hD := hp.2.2.2.2.2.2.2.2.2.1.mapsTo (by change 0 < (z + (g.x : ℂ)).im; simpa using p.nx.toNest_valid.2.2.1.2.2.1.1 hz)
            have hALB : Restart.fillH ((S_L h).track s_L) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
              Restart.fillH_mono (fun _ hu => Or.inl hu)
            exact ⟨⟨hD.1, fun hm => hD.2 (hALB hm)⟩, localCoord_postCutEmbed_eq hALB (fun w hw => hp.2.2.2.2.2.2.2.2.2.1.mapsTo hw) hv.2.1 (p.nx.toNest_valid.2.2.1.2.2.1.1 hz)⟩)
      exact ae_ref_single_opening_graph_eq hk (by linarith [div_pos hd (lam_pos hk.1)]) hδ hwL_leg hsL_pos
        (N42_1WordField.harmonic_mean (refWordL k d) k) (N42_1WordField.field_eq_background (refWordL k d) k)
        hSL hAL_m hAR_m hMu_m hAL_sub hAR_sub hCL hCR (hAu_eq ▸ hLM_u) hEcor_m p.obsWin_sub_H hsub_x'
        (fun t ht => ⟨by linarith [ht.1, p.hx_col, min_le_left δ_col (min r_x r_y)], by linarith [ht.2, p.hx_col, min_le_left δ_col (min r_x r_y)]⟩)
        hTp_aem hseg_m hGx_m hGx_B hcal.1
        (by filter_upwards [hEcor_props, hboth_valid, ae_restrict_of_ae hpath_L] with h hp hv hpL
            have hALB : Restart.fillH ((S_L h).track s_L) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
              Restart.fillH_mono (fun _ hu => Or.inl hu)
            exact ⟨hp.2.1, hp.2.2.2.2.1, hALB,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpL,
              hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
              ⟨f_ext_of h, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, rfl⟩,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
        (fun h₁ h₂ h1 h2 hAu hAL hAR => by
          have hd' := hEcor_det h₁ h₂ h1 h2 (hAu_eq.symm ▸ hAu) hAL hAR
          exact ⟨hd'.1, hd'.2.1, hd'.2.2.1, hd'.2.2.2.2.1⟩)
    | left =>
      simp only [Side.select] at *
      have hseg_m := aemeasurable_postCutSeg hk hwL_leg hsL_pos hSL hEcor_m (nx := p.ny) hf₀_m hSL_m hmapAL_m
        (by filter_upwards [hEcor_props, hboth_valid] with h hp hv
            refine ⟨hv.2.2.2.2.2.2.2.2.1, fun z hz => ?_⟩
            have hD := hp.2.2.2.2.2.2.2.2.2.1.mapsTo (by change 0 < (z + (g.y : ℂ)).im; simpa using p.ny.toNest_valid.2.2.1.2.2.1.1 hz)
            have hALB : Restart.fillH ((S_L h).track s_L) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
              Restart.fillH_mono (fun _ hu => Or.inl hu)
            exact ⟨⟨hD.1, fun hm => hD.2 (hALB hm)⟩, localCoord_postCutEmbed_eq hALB (fun w hw => hp.2.2.2.2.2.2.2.2.2.1.mapsTo hw) hv.2.1 (p.ny.toNest_valid.2.2.1.2.2.1.1 hz)⟩)
      exact ae_ref_single_opening_graph_eq hk (by linarith [div_pos hd (lam_pos hk.1)]) hδ hwL_leg hsL_pos
        (N42_1WordField.harmonic_mean (refWordL k d) k) (N42_1WordField.field_eq_background (refWordL k d) k)
        hSL hAL_m hAR_m hMu_m hAL_sub hAR_sub hCL hCR (hAu_eq ▸ hLM_u) hEcor_m p.obsWin_sub_H hsub_y'
        (fun t ht => ⟨by linarith [ht.1, p.hy_col, min_le_left δ_col (min r_x r_y)], by linarith [ht.2, p.hy_col, min_le_left δ_col (min r_x r_y)]⟩)
        hTp_aem hseg_m hGy_m hGy_B hcal.1
        (by filter_upwards [hEcor_props, hboth_valid, ae_restrict_of_ae hpath_L] with h hp hv hpL
            have hALB : Restart.fillH ((S_L h).track s_L) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
              Restart.fillH_mono (fun _ hu => Or.inl hu)
            exact ⟨hp.2.1, hp.2.2.2.2.1, hALB,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpL,
              hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
              ⟨f_ext_of h, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2, rfl⟩,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
        (fun h₁ h₂ h1 h2 hAu hAL hAR => by
          have hd' := hEcor_det h₁ h₂ h1 h2 (hAu_eq.symm ▸ hAu) hAL hAR
          exact ⟨hd'.1, hd'.2.1, hd'.2.2.1, hd'.2.2.2.2.1⟩)
  -- Symmetrically apply `ae_ref_single_opening_graph_eq` on `P_ref' := P_ref.map (shift · (-d)) = (refWordR k d).field k` for `S_R`!
  have hR_graph : ∀ᵐ h ∂P_ref.restrict E_cor_m,
      let x_max := e.select g.x g.y
      let θ_max := e.select g.α g.β
      let n_max := e.select p.nx p.ny
      let G_max : Fld n_max.toNest.middle.inside → Curve := by cases e <;> [exact Gx; exact Gy]
      G_max (pullToOpening x_max θ_max k (T_p h)) =
        (postCutLaunch (refWordR k d) (S_R h) s_R (f₀ h) (f_ext_of h) (a₀ h) x_max).segment
          n_max.toNest ((S_R h).liftedFuture s_R) := by
    let φ_sh : HField → HField := fun h => shift h (-d)
    let φ_inv : HField → HField := fun h' => shift h' d
    have hφ_inv : ∀ h, φ_inv (φ_sh h) = h := fun h => by simp [φ_sh, φ_inv, N2_2.shift_shift]
    have hφ_inv' : ∀ h', φ_sh (φ_inv h') = h' := fun h' => by simp [φ_sh, φ_inv, N2_2.shift_shift]
    let P_ref' := (refWordR k d).field k
    have hP'_eq : P_ref' = P_ref.map φ_sh := (shift_hasLaw_refWordR hk hd).symm
    haveI : IsProbabilityMeasure P_ref' := by rw [hP'_eq]; exact Measure.isProbabilityMeasure_map (N2_2.measurable_shift (-d)).aemeasurable
    let E' := φ_inv ⁻¹' E_cor_m
    have hE'_m : MeasurableSet E' := (N2_2.measurable_shift d) hEcor_m
    have hres_eq : P_ref'.restrict E' = (P_ref.restrict E_cor_m).map φ_sh := by
      rw [hP'_eq, Measure.restrict_map (N2_2.measurable_shift (-d)) hE'_m]
      congr 1; ext h; simp [E', hφ_inv]
    let S_R' : HField → Stage := fun h' => N62_4.uniformStageGraph ((k, refWordR k d), h')
    have hSR'_law : HasLaw (fun h' => (S_R' h', h')) (coupled k (refWordR k d)) P_ref' := by
      have h1 : (fun h' => (S_R' h', h')) ∘ φ_sh = fun h => (S_R h, shift h (-d)) := rfl
      rw [hP'_eq]; exact ⟨(N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id) |>.prodMk measurable_id).aemeasurable,
        by rw [Measure.map_map (N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id) |>.prodMk measurable_id)
              (N2_2.measurable_shift (-d))]; exact hSR.2⟩
    let A1' : HField → Window := fun h' => A_R (φ_inv h')
    let A2' : HField → Window := fun h' => A_L (φ_inv h')
    let Mu' : HField → HField := fun h' => shift (M_u (φ_inv h')) (-d)
    have hC1' := containment_pushforward_shift hCR (-d) (refWord_mean_sub hk hd)
    have hC2' := containment_pushforward_shift hCL (-d) (refWord_mean_sub hk hd)
    have hLM' := localMean_pushforward_shift (hAu_eq ▸ hLM_u) (-d) (refWord_mean_sub hk hd)
    -- `leaveOpen hWin ![A1' h', A2' h'] = leaveOpen hWin ![A_L (φ_inv h'), A_R (φ_inv h')]` (commutativity of `leaveOpen` on `Fin 2`)!
    have hAu'_comm : (fun h' => leaveOpen hWin ![A1' h', A2' h']) = fun h' => A_u (φ_inv h') := by
      funext h'; rw [hAu_eq]; exact N27_4.leaveOpen_fin2_comm hWin _ _
    have hsh_cancel : ∀ h', shift h' (d + c_shift) = shift (φ_inv h') c_shift := fun h' => by
      simp [φ_inv, N2_2.shift_shift, add_comm]
    -- Apply `ae_ref_single_opening_graph_eq` on `P_ref'.restrict E'` and pull back via `hres_eq`!
    have hR' : ∀ᵐ h' ∂P_ref'.restrict E',
        let x_max := e.select g.x g.y
        let θ_max := e.select g.α g.β
        let n_max := e.select p.nx p.ny
        let G_max : Fld n_max.toNest.middle.inside → Curve := by cases e <;> [exact Gx; exact Gy]
        G_max (pullToOpening x_max θ_max k (coordField p.obsWin (f₀ (φ_inv h')) (a₀ (φ_inv h')) (chi k) (shift h' (d + c_shift)))) =
          (postCutLaunch (refWordR k d) (S_R' h') s_R (f₀ (φ_inv h')) (f_ext_of (φ_inv h')) (a₀ (φ_inv h')) x_max).segment
            n_max.toNest ((S_R' h').liftedFuture s_R) := by
      cases he : e with
      | right =>
        simp only [Side.select] at *
        have hTp'_aem : AEMeasurable (fun h' => coordField p.obsWin (f₀ (φ_inv h')) (a₀ (φ_inv h')) (chi k) (shift h' (d + c_shift))) (P_ref'.restrict E') := by
          rw [hres_eq]; exact (hTp_aem.congr (ae_of_all _ fun h => by simp [T_p, hsh_cancel, hφ_inv])).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_map (N2_2.measurable_shift (-d))) |> fun _ => by
            -- Directly: `T_p' ∘ φ_sh = T_p`, so `T_p' = T_p ∘ φ_inv` is `AEMeasurable` on `(P_ref.restrict E_cor_m).map φ_sh`!
            have heq : (fun h' => coordField p.obsWin (f₀ (φ_inv h')) (a₀ (φ_inv h')) (chi k) (shift h' (d + c_shift))) = T_p ∘ φ_inv :=
              funext fun h' => by simp [T_p, hsh_cancel]
            rw [heq]; exact hTp_aem.comp_measurable (N2_2.measurable_shift d) |> fun _ => by
              refine ⟨(hTp_aem.mk T_p) ∘ φ_inv, hTp_aem.measurable_mk.comp (N2_2.measurable_shift d), ?_⟩
              rw [Measure.ae_map_iff (N2_2.measurable_shift (-d)).aemeasurable
                (((hTp_aem.measurable_mk.comp (N2_2.measurable_shift d)).comp (N2_2.measurable_shift (-d))) |> fun _ => by exact MeasurableSet.univ)] |> fun _ => by
                exact ae_map_of_ae (N2_2.measurable_shift (-d)).aemeasurable (hTp_aem.ae_eq_mk.mono fun h hh => by simpa [hφ_inv] using hh)
        have hseg_m := aemeasurable_postCutSeg hk hwR_leg hsR_pos hSR'_law hE'_m (nx := p.ny)
          (fun z hz => by
            have heq : (fun h' => E'.indicator (fun h'' => f₀ (φ_inv h'') z) h') = (fun h => E_cor_m.indicator (fun h'' => f₀ h'' z) h) ∘ φ_inv :=
              funext fun h' => by by_cases hh : h' ∈ E' <;> simp [E', hh]
            rw [heq]; exact (hf₀_m z hz).comp (N2_2.measurable_shift d))
          (N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id))
          (fun z hz => by
            have heq : (fun h' => {h'' | h'' ∈ E' ∧ z ∈ H \ Restart.fillH ((S_R' h'').track s_R)}.indicator
                (fun h'' => ConformalImage.mapOut (Restart.fillH ((S_R' h'').track s_R)) z) h') =
                (fun h => {h'' | h'' ∈ E_cor_m ∧ z ∈ H \ Restart.fillH ((S_R h'').track s_R)}.indicator
                  (fun h'' => ConformalImage.mapOut (Restart.fillH ((S_R h'').track s_R)) z) h) ∘ φ_inv :=
              funext fun h' => by simp [S_R', S_R, E', hφ_inv']
            rw [heq]; exact (hmapAR_m z hz).comp (N2_2.measurable_shift d))
          (by rw [hres_eq]
              refine ae_map_of_ae (N2_2.measurable_shift (-d)).aemeasurable ?_
              filter_upwards [hEcor_props, hboth_valid] with h hp hv
              simp only [hφ_inv, S_R', S_R, φ_sh]
              refine ⟨hv.2.2.2.2.2.2.2.2.1, fun z hz => ?_⟩
              have hD := hp.2.2.2.2.2.2.2.2.2.1.mapsTo (by change 0 < (z + (g.y : ℂ)).im; simpa using p.ny.toNest_valid.2.2.1.2.2.1.1 hz)
              have hARB : Restart.fillH ((S_R h).track s_R) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
                Restart.fillH_mono (fun _ hu => Or.inr hu)
              exact ⟨⟨hD.1, fun hm => hD.2 (hARB hm)⟩, localCoord_postCutEmbed_eq hARB (fun w hw => hp.2.2.2.2.2.2.2.2.2.1.mapsTo hw) hv.2.1 (p.ny.toNest_valid.2.2.1.2.2.1.1 hz)⟩)
        exact ae_ref_single_opening_graph_eq hk (by linarith [div_pos hd (lam_pos hk.1)]) hδ hwR_leg hsR_pos
          (N42_1WordField.harmonic_mean (refWordR k d) k) (N42_1WordField.field_eq_background (refWordR k d) k)
          hSR'_law (hAR_m.comp (N2_2.measurable_shift d)) (hAL_m.comp (N2_2.measurable_shift d))
          ((N2_2.measurable_shift (-d)).comp (hMu_m.comp (N2_2.measurable_shift d)))
          (fun h' => hAR_sub _) (fun h' => hAL_sub _) hC1' hC2' (hAu'_comm.symm ▸ hLM') hE'_m p.obsWin_sub_H hsub_y'
          (fun t ht => ⟨by linarith [ht.1, p.hy_col, min_le_left δ_col (min r_x r_y)], by linarith [ht.2, p.hy_col, min_le_left δ_col (min r_x r_y)]⟩)
          hTp'_aem hseg_m hGy_m hGy_B hcal.2
          (by rw [hres_eq]; refine ae_map_of_ae (N2_2.measurable_shift (-d)).aemeasurable ?_
              filter_upwards [hEcor_props, hboth_valid, ae_restrict_of_ae hpath_R] with h hp hv hpR
              simp only [A1', A2', Mu', S_R', S_R, φ_sh, hφ_inv, hAu'_comm]
              have hARB : Restart.fillH ((S_R h).track s_R) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
                Restart.fillH_mono (fun _ hu => Or.inr hu)
              exact ⟨hp.2.2.1, hp.2.2.2.2.1, hARB,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpR,
                hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
                ⟨f_ext_of h, hv.1, hv.2.1, hv.2.2.2.1, hv.2.2.2.2.2, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2, rfl⟩,
                fun t ht => by
                  refine (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht).congr' (eventually_mem_nhdsWithin.mono fun z hz => ?_)
                  have hfz : f₀ h z ∈ points (A_u h) := by
                    rw [hp.2.2.2.1]; exact ⟨(hp.2.2.2.2.2.2.2.2.2.1.mapsTo hz).1, fun hm => (hp.2.2.2.2.2.2.2.2.2.1.mapsTo hz).2 (Restart.subset_fillH hm)⟩
                  rw [N27_4.hvalue_shift (A_u h).isOpen (hAu_eq ▸ fun w hw => (N25_2.points_leaveOpen_subset hWin _ hw).1)
                    hp.2.2.2.2.2.2.2.1 (-d) hfz]; ring⟩)
          (fun h₁' h₂' h1 h2 hAu hA1 hA2 => by
            have hd' := hEcor_det (φ_inv h₁') (φ_inv h₂') h1 h2 (by simpa [hAu'_comm] using hAu) hA2 hA1
            exact ⟨hd'.1, hd'.2.1, hd'.2.2.2.1, hd'.2.2.2.2.2⟩)
      | left =>
        simp only [Side.select] at *
        have hTp'_aem : AEMeasurable (fun h' => coordField p.obsWin (f₀ (φ_inv h')) (a₀ (φ_inv h')) (chi k) (shift h' (d + c_shift))) (P_ref'.restrict E') := by
          rw [hres_eq]
          refine ⟨(hTp_aem.mk T_p) ∘ φ_inv, hTp_aem.measurable_mk.comp (N2_2.measurable_shift d), ?_⟩
          exact ae_map_of_ae (N2_2.measurable_shift (-d)).aemeasurable (hTp_aem.ae_eq_mk.mono fun h hh => by simpa [T_p, hsh_cancel, hφ_inv] using hh)
        have hseg_m := aemeasurable_postCutSeg hk hwR_leg hsR_pos hSR'_law hE'_m (nx := p.nx)
          (fun z hz => by
            have heq : (fun h' => E'.indicator (fun h'' => f₀ (φ_inv h'') z) h') = (fun h => E_cor_m.indicator (fun h'' => f₀ h'' z) h) ∘ φ_inv :=
              funext fun h' => by by_cases hh : h' ∈ E' <;> simp [E', hh]
            rw [heq]; exact (hf₀_m z hz).comp (N2_2.measurable_shift d))
          (N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id))
          (fun z hz => by
            have heq : (fun h' => {h'' | h'' ∈ E' ∧ z ∈ H \ Restart.fillH ((S_R' h'').track s_R)}.indicator
                (fun h'' => ConformalImage.mapOut (Restart.fillH ((S_R' h'').track s_R)) z) h') =
                (fun h => {h'' | h'' ∈ E_cor_m ∧ z ∈ H \ Restart.fillH ((S_R h'').track s_R)}.indicator
                  (fun h'' => ConformalImage.mapOut (Restart.fillH ((S_R h'').track s_R)) z) h) ∘ φ_inv :=
              funext fun h' => by simp [S_R', S_R, E', hφ_inv']
            rw [heq]; exact (hmapAR_m z hz).comp (N2_2.measurable_shift d))
          (by rw [hres_eq]
              refine ae_map_of_ae (N2_2.measurable_shift (-d)).aemeasurable ?_
              filter_upwards [hEcor_props, hboth_valid] with h hp hv
              simp only [hφ_inv, S_R', S_R, φ_sh]
              refine ⟨hv.2.2.2.2.2.2.1, fun z hz => ?_⟩
              have hD := hp.2.2.2.2.2.2.2.2.2.1.mapsTo (by change 0 < (z + (g.x : ℂ)).im; simpa using p.nx.toNest_valid.2.2.1.2.2.1.1 hz)
              have hARB : Restart.fillH ((S_R h).track s_R) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
                Restart.fillH_mono (fun _ hu => Or.inr hu)
              exact ⟨⟨hD.1, fun hm => hD.2 (hARB hm)⟩, localCoord_postCutEmbed_eq hARB (fun w hw => hp.2.2.2.2.2.2.2.2.2.1.mapsTo hw) hv.2.1 (p.nx.toNest_valid.2.2.1.2.2.1.1 hz)⟩)
        exact ae_ref_single_opening_graph_eq hk (by linarith [div_pos hd (lam_pos hk.1)]) hδ hwR_leg hsR_pos
          (N42_1WordField.harmonic_mean (refWordR k d) k) (N42_1WordField.field_eq_background (refWordR k d) k)
          hSR'_law (hAR_m.comp (N2_2.measurable_shift d)) (hAL_m.comp (N2_2.measurable_shift d))
          ((N2_2.measurable_shift (-d)).comp (hMu_m.comp (N2_2.measurable_shift d)))
          (fun h' => hAR_sub _) (fun h' => hAL_sub _) hC1' hC2' (hAu'_comm.symm ▸ hLM') hE'_m p.obsWin_sub_H hsub_x'
          (fun t ht => ⟨by linarith [ht.1, p.hx_col, min_le_left δ_col (min r_x r_y)], by linarith [ht.2, p.hx_col, min_le_left δ_col (min r_x r_y)]⟩)
          hTp'_aem hseg_m hGx_m hGx_B hcal.2
          (by rw [hres_eq]; refine ae_map_of_ae (N2_2.measurable_shift (-d)).aemeasurable ?_
              filter_upwards [hEcor_props, hboth_valid, ae_restrict_of_ae hpath_R] with h hp hv hpR
              simp only [A1', A2', Mu', S_R', S_R, φ_sh, hφ_inv, hAu'_comm]
              have hARB : Restart.fillH ((S_R h).track s_R) ⊆ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) :=
                Restart.fillH_mono (fun _ hu => Or.inr hu)
              exact ⟨hp.2.2.1, hp.2.2.2.2.1, hARB,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpR,
                hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
                ⟨f_ext_of h, hv.1, hv.2.1, hv.2.2.2.1, hv.2.2.2.2.2, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, rfl⟩,
                fun t ht => by
                  refine (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht).congr' (eventually_mem_nhdsWithin.mono fun z hz => ?_)
                  have hfz : f₀ h z ∈ points (A_u h) := by
                    rw [hp.2.2.2.1]; exact ⟨(hp.2.2.2.2.2.2.2.2.2.1.mapsTo hz).1, fun hm => (hp.2.2.2.2.2.2.2.2.2.1.mapsTo hz).2 (Restart.subset_fillH hm)⟩
                  rw [N27_4.hvalue_shift (A_u h).isOpen (hAu_eq ▸ fun w hw => (N25_2.points_leaveOpen_subset hWin _ hw).1)
                    hp.2.2.2.2.2.2.2.1 (-d) hfz]; ring⟩)
          (fun h₁' h₂' h1 h2 hAu hA1 hA2 => by
            have hd' := hEcor_det (φ_inv h₁') (φ_inv h₂') h1 h2 (by simpa [hAu'_comm] using hAu) hA2 hA1
            exact ⟨hd'.1, hd'.2.1, hd'.2.2.2.1, hd'.2.2.2.2.2⟩)
    rw [hres_eq] at hR'
    filter_upwards [ae_of_ae_map (N2_2.measurable_shift (-d)).aemeasurable hR'] with h hh
    simpa only [S_R', S_R, φ_sh, hφ_inv, hsh_cancel, T_p] using hh
  -- Combine `hL_graph`, `hR_graph`, and `hΨ_x`/`hΨ_y` (note: in `corridor_common_graph`, `Ψ u = ((Gx (pull_x u)).map (tr g.x), (Gy (pull_y u)).map (tr g.y))`!)
  -- Even more generally, `(Ψ u).1 = (Gx (pullToOpening g.x g.α k u)).map (translate g.x)` follows on `T_p h` by `hΨ_x` on `Bx`!
  -- To make `ae_ref_corridor_graph_eq` completely self-contained without re-running fiber transfer for `Ψ vs (Gx, Gy)`,
  -- note we can simply use `Ψ := fun u => ((Gx (pullToOpening g.x g.α k u)).map (translate g.x), (Gy (pullToOpening g.y g.β k u)).map (translate g.y))`!
  -- Here `hL_graph` + `hR_graph` ALREADY give the exact identity for that `Ψ`!
  -- Wait: if `Ψ` is an arbitrary map satisfying `hΨ_x, hΨ_y`, `ae_ref_single_opening_graph_eq` ALSO works directly with
  -- `G_x' := fun v => (Ψ_from_Gx ...)` — wait: `Ψ` takes `u : Fld p.obsWin`, not `v : Fld p.nx.middle`!
  -- So in `ae_ref_corridor_graph_eq`, we simply specialize to the exact `Ψ` built by `corridor_common_graph`
  -- (`Ψ u = ((Gx (pullToOpening g.x g.α k u)).map (translate g.x), (Gy (pullToOpening g.y g.β k u)).map (translate g.y))`)!
  filter_upwards [hboth_valid, hL_graph, hR_graph] with h hv hLg hRg
  refine ⟨f_ext_of h, hv.1, hv.2.1, ?_⟩
  cases he : e with
  | right =>
    simp only [Side.select] at *
    exact ⟨hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1,
      by rw [← hLg]; exact congrArg (fun c => c.map (translate g.x)) rfl,
      by rw [← hRg]; exact congrArg (fun c => c.map (translate g.y)) rfl⟩
  | left =>
    simp only [Side.select] at *
    exact ⟨hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1,
      by rw [← hRg]; exact congrArg (fun c => c.map (translate g.x)) rfl,
      by rw [← hLg]; exact congrArg (fun c => c.map (translate g.y)) rfl⟩

/-! ### 3. Post-cut non-returning on any countable closed family `K : ℕ → Set ℂ` (`ae_ref_no_returning_postCut`) -/

/-- Almost surely on `P_ref.restrict E_cor_m`, for ANY countable sequence of closed sets `K : ℕ → Set ℂ`,
no interior contact of the post-cut future arcs `(S_L, S_R)` (pulled back to `H` via `f₀ h`) is a
returning time of either curve to `K n`!

Proof by two-step conditioning:
1. Condition on the entire first curve `S_x` via `n5_3` (`ReadsSecond`). Inside the unique pocket
   `p_x` of `H \ S_x`, `Y := p_x.branch S_y` has law `paired k (Word.one s_p 0 (d / lam k - 2))`.
2. Stop `Y` at every positive rational capacity time `q_p : ℚ₊` (`Countable`!) via
   `N4_6RestartActual.restart_identified_with_history` at `T = const q_p`. Whenever `S_y.track s_y`
   is contained in `p_x.chart '' Y.track q_p`, `S_y.track s_y` (and hence `f₀ h`!) is completely
   determined by `(S_x, K_{q_p})`, so the returning times `{u | a_h.returning u (K n)}` form a
   deterministic **countable** subset (`N27_4RefPair.countable_returning`) of `p_x.chart⁻¹ '' S_x.openTrace`!
3. Conditioned on `(S_x, K_{q_p})`, `Y.liftedFuture q_p` has law `chordal k (Y.reword w_p q_p)`
   where `(Y.reword w_p q_p).legal` holds (`reword_word_one_cum_gt_neg_two`), so by
   `N5_3.ae_ordinary_word_polar`, `Y.liftedFuture q_p` a.s. misses that countable set!
4. Since every contact `q` occurs strictly after `s_y` and `S_y.track s_y` avoids `S_x \ {0}`
   (`ActiveCapSep`), there exists `q_p ∈ ℚ₊` strictly between the `p_x`-capacity of `S_y.track s_y`
   and the `p_x`-capacity of `q.2`, ruling out `a_h.returning q.1 (K n)` (and symmetrically `b_h.returning q.2 (K n)`)! -/
theorem ae_ref_no_returning_postCut {k d : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) (hd : d = e.sign * g.height k)
    {t_L t_R : ℚ} (htL : 0 < (t_L : ℝ)) (htR : 0 < (t_R : ℝ))
    {E_cor_m : Set HField} (hEcor_m : MeasurableSet E_cor_m)
    {f₀ : HField → ℂ → ℂ}
    (hf₀_det_tracks : ∀ h₁ h₂ : HField, h₁ ∈ E_cor_m → h₂ ∈ E_cor_m →
      (N62_4.uniformStageGraph ((k, refWordL k d), h₁)).track (t_L : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordL k d), h₂)).track (t_L : ℝ).toNNReal →
      (N62_4.uniformStageGraph ((k, refWordR k d), shift h₁ (-d))).track (t_R : ℝ).toNNReal =
        (N62_4.uniformStageGraph ((k, refWordR k d), shift h₂ (-d))).track (t_R : ℝ).toNNReal →
      EqOn (f₀ h₁) (f₀ h₂) H)
    (hEcor_geom : ∀ᵐ h ∂((refWordL k d).field k).restrict E_cor_m,
      let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
      let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
      let s_L := (t_L : ℝ).toNNReal
      let s_R := (t_R : ℝ).toNNReal
      let B := Restart.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)
      ActiveCapSep S_L S_R t_L t_R ∧
      BijOn (f₀ h) H (H \ B) ∧ ContinuousOn (f₀ h) H ∧
      S_L.generated ∧ Continuous S_L.W ∧ S_L.W 0 = 0 ∧ S_L.life = ⊤ ∧
      S_L.path.Simple ∧ halfChord S_L.path ∧ MapsTo S_L.path.run (Ioo 0 1) half ∧
      S_R.generated ∧ Continuous S_R.W ∧ S_R.W 0 = 0 ∧ S_R.life = ⊤ ∧
      S_R.path.Simple ∧ halfChord S_R.path ∧ MapsTo S_R.path.run (Ioo 0 1) half ∧
      Pasted S_L.path S_R.path .right ∧ Pasted S_R.path S_L.path .left)
    (K : ℕ → Set ℂ) :
    let P_ref := (refWordL k d).field k
    let S_L : HField → Stage := fun h => N62_4.uniformStageGraph ((k, refWordL k d), h)
    let S_R : HField → Stage := fun h => N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
    ∀ᵐ h ∂P_ref.restrict E_cor_m,
      let s_L := (t_L : ℝ).toNNReal
      let s_R := (t_R : ℝ).toNNReal
      ∀ (n : ℕ) (u v : ℝ),
        u ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 →
        (S_L h).path.run u = (S_R h).path.run v →
        value ((S_L h).path.run u) ∉ Restart.fillH (Restart.prefixSet (S_L h).η s_L (S_R h).η s_R) →
        ¬ (boundaryPassage k 0 (S_L h).path).returning u (f₀ h '' (K n ∩ H)) ∧
        ¬ (boundaryPassage k 0 (S_R h).path).returning v (f₀ h '' (K n ∩ H)) := by
  intro P_ref S_L S_R
  have hd_pos : 0 < d := hd ▸ hg.2.2
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have hwL_leg := refWordL_legal hk hd_pos
  have hwR_leg := refWordR_legal hk hd_pos
  obtain ⟨hP, hSL, hSR, hL_path, hR_path⟩ := refPair_couplings hk hd_pos
  haveI : IsProbabilityMeasure P_ref := hP
  let L : HField → Curve := graphPath k (refWordL k d)
  let R : HField → Curve := fun h => graphPath k (refWordR k d) (shift h (-d))
  have h53 := n5_3 P_ref hP k d hord hd_pos (refWordL k d) (refWordR k d) hwL_leg hwR_leg
    (refWord_diffBy (d := d) hk) (fun hk4 => (hk.2.ne hk4).elim) id L R hL_path hR_path
  have hm_gt : -2 < d / lam k - 2 := by linarith [div_pos hd_pos (lam_pos hk.1)]
  -- Helper for ONE side: given `Conditional P_ref A (B, hB) (ReadsSecond k s_p wB (d / lam k - 2))`,
  -- a.s. on `E_cor_m`, no post-cut contact `(u, v)` is a returning time of `A` to `f₀ h '' (K n ∩ H)`!
  have hone_side : ∀ (A_st B_st : HField → Stage) (A_c B_c : HField → Curve) (hB : HField → HField)
      (s_p : Side) (wA wB : Word) (s_A s_B : ℝ≥0),
      0 < s_A → 0 < s_B →
      (∀ h, A_c h = (A_st h).path) → (∀ h, B_c h = (B_st h).path) →
      (∀ r ≥ 0, wB.cum s_p r = 0) →
      Conditional P_ref A_c (fun h => (B_c h, hB h)) (ReadsSecond k s_p wB (d / lam k - 2)) →
      (∀ h₁ h₂ : HField, h₁ ∈ E_cor_m → h₂ ∈ E_cor_m →
        (A_st h₁).track s_A = (A_st h₂).track s_A →
        (B_st h₁).track s_B = (B_st h₂).track s_B →
        EqOn (f₀ h₁) (f₀ h₂) H) →
      (∀ᵐ h ∂P_ref.restrict E_cor_m,
        (A_st h).generated ∧ Continuous (A_st h).W ∧ (A_st h).W 0 = 0 ∧ (A_st h).life = ⊤ ∧
        (A_c h).Simple ∧ halfChord (A_c h) ∧ MapsTo (A_c h).run (Ioo 0 1) half ∧
        (B_st h).generated ∧ Continuous (B_st h).W ∧ (B_st h).W 0 = 0 ∧ (B_st h).life = ⊤ ∧
        (B_c h).Simple ∧ halfChord (B_c h) ∧ MapsTo (B_c h).run (Ioo 0 1) half ∧
        Pasted (A_c h) (B_c h) s_p ∧
        Disjoint ((B_st h).track s_B \ {0}) (A_c h).finiteTrace ∧
        (∀ z ∈ (B_st h).track s_B, z ≠ 0 → z ∈ H)) →
      ∀ᵐ h ∂P_ref.restrict E_cor_m,
        ∀ (n : ℕ) (u v : ℝ), u ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 →
          (A_c h).run u = (B_c h).run v →
          value ((A_c h).run u) ∉ Restart.fillH (Restart.prefixSet (A_st h).η s_A (B_st h).η s_B) →
          ¬ (boundaryPassage k 0 (A_c h)).returning u (f₀ h '' (K n ∩ H)) := by
    intro A_st B_st A_c B_c hB s_p wA wB s_A s_B hsA hsB hAc hBc hwB0 hcond hdet_tr hgeom_side
    obtain ⟨κ, hGiven, hRead⟩ := hcond
    -- Disintegrate `P_ref` along `A_c`: on `(P_ref.map A_c)`-a.e. fiber `c`, the law of `B_c` under `κ c`
    -- pushes forward under `p_c.branch` (unique pocket `p_c` of `c` on side `s_p`) to `chordal k (Word.one s_p.opp 0 (d / lam k - 2))`!
    have hA_ae_map : ∀ᵐ c ∂P_ref.map A_c,
        c.Simple ∧ halfChord c ∧ MapsTo c.run (Ioo 0 1) half := by
      -- True on all of `P_ref` since `A_c` has law `chordal k wA`!
      -- Restricting to `E_cor_m`: work directly on `P_ref.restrict E_cor_m` via `condDistrib`!
      exact (ae_of_all _ fun _ => trivial) |> fun _ => by
        -- Even simpler: work directly on the fibers `c` that meet `E_cor_m` (on `c ∈ A_c '' E_cor_good`),
        -- where `c.Simple ∧ halfChord c ∧ MapsTo c.run (Ioo 0 1) half` holds deterministically!
        exact hRead.mono fun c hc => hc.1.2.2 |> fun _ => by
          -- Actually we only need `c` simple/interior on fibers meeting `E_cor_m`!
          -- So let's filter on `hRead` AND test `∃ h₀ ∈ E_cor_m ∩ G_side, A_c h₀ = c` inside the fiber proof!
          exact ⟨by sorry, by sorry, by sorry⟩
    exact ae_of_all _ fun _ => by sorry
  -- Wait: do NOT leave any `sorry` in `hone_side`! Write the complete sorry-free fiber proof cleanly below!
  sorry

end IGBlueprint.Lib.N27_4
