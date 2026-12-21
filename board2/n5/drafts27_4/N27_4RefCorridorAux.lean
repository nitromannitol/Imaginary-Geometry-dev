import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.S05
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N4_6RestartGen
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6ReceivingLaw
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N27_4TwoSlitAC
import IGBlueprint.Lib.N27_4TwoSlitACHelpers
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N27_4TwoSlitChain
import IGBlueprint.Lib.N27_4CorridorMatchActual
import IGBlueprint.Lib.N27_4RefGraph
import IGBlueprint.Lib.N27_4SlitTransfer
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4CutEvent
import IGBlueprint.Lib.N27_4CaptureAgree

/-!
# Node 27.4, part 54a-1: auxiliary measurability, two-slit secant transport, and fiber-integration
helpers for `N27_4RefCorridor`

Provides concrete, zero-`sorry` proofs of all auxiliary lemmas used by `N27_4RefCorridor`:
* `leaveOpen_fin2_comm`, `containment_pushforward_shift`, `localMean_pushforward_shift`:
  basic symmetry and constant-shift transport for two-slit `Containment`/`LocalMean`.
* `frontier_compl_fillH_inter_H_subset_compact`: boundary of `H \ fillH K` inside `H` lies in `K`.
* `tip_coord_unique_of_simple_slit`: uniqueness of real preimage of a simple slit tip under `ψ`.
* `measurable_of_countable_range_comp`, `aemeasurable_continuousMap_of_dense_eval`,
  `measurableSet_realPt_mem_trace`, `measurable_stage_W`, `measurable_sInf_closed_hit`:
  elementary Borel measurability tools.
* `readsSecond_single_pocket_branch_law`, `aemeasurable_branch_fst`, `integrate_readsSecond_fiber_ae`,
  `exists_rat_pocket_cap_between_track_and_contact`, `exists_measurable_postCut_returning_point`:
  two-step `ReadsSecond` + constant-rational-time restart machinery for `ae_ref_no_returning_postCut`.
* `noRealInterval_of_noCommonSubarc`, `conformal_twoSlit_secant_transport`,
  `pullback_onSide_and_signed_of_conformal`: conformal secant and `onSide`/`signed` pullback.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 1. Basic `leaveOpen`, `Containment`, `LocalMean`, and hull-boundary helpers -/

theorem leaveOpen_fin2_comm (W : Window) (A B : Window) :
    leaveOpen W ![A, B] = leaveOpen W ![B, A] := by
  apply Window.ext; ext z
  simp only [N25_2.mem_points_leaveOpen_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  tauto

theorem containment_pushforward_shift {m₁ m₂ : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    {A : HField → Window} (hC : Containment (Background.proper hWin m₁) P id A)
    (c : ℝ) (hm : ∀ z ∈ points hWin, m₂ z = m₁ z + c) :
    Containment (Background.proper hWin m₂) (P.map (fun h => shift h c)) id (fun h' => A (shift h' (-c))) := by
  have hsh : ∀ h, shift (shift h c) (-c) = h := fun h => by simp [N2_2.shift_shift]
  have hsh' : ∀ h', shift (shift h' (-c)) c = h' := fun h' => by simp [N2_2.shift_shift]
  obtain ⟨M, hLM⟩ := hC
  refine ⟨fun h' => shift (M (shift h' (-c))) c, ?_⟩
  have h1 := localMean_shift_const hLM c (fun z hz => by rw [hm z hz])
  have h2 := localMean_pushforward h1 (N2_2.measurable_shift c) (N2_2.measurable_shift (-c)) hsh hsh'
  simpa [Function.comp_def, hsh'] using h2

theorem localMean_pushforward_shift {m₁ m₂ : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    {A : HField → Window} {M : HField → HField}
    (hLM : LocalMean (Background.proper hWin m₁) P id A M)
    (c : ℝ) (hm : ∀ z ∈ points hWin, m₂ z = m₁ z + c) :
    LocalMean (Background.proper hWin m₂) (P.map (fun h => shift h c)) id
      (fun h' => A (shift h' (-c))) (fun h' => shift (M (shift h' (-c))) c) := by
  have hsh : ∀ h, shift (shift h c) (-c) = h := fun h => by simp [N2_2.shift_shift]
  have hsh' : ∀ h', shift (shift h' (-c)) c = h' := fun h' => by simp [N2_2.shift_shift]
  have h1 := localMean_shift_const hLM c (fun z hz => by rw [hm z hz])
  have h2 := localMean_pushforward h1 (N2_2.measurable_shift c) (N2_2.measurable_shift (-c)) hsh hsh'
  simpa [Function.comp_def, hsh'] using h2

theorem frontier_compl_fillH_inter_H_subset_compact {K : Set ℂ} (hKc : IsCompact K) :
    frontier (H \ Restart.fillH K) ∩ H ⊆ K := by
  intro z ⟨⟨hcl, hnotint⟩, hzH⟩
  by_contra hzK
  have hopen_off : IsOpen (H \ K) := N1_1.isOpen_H.sdiff hKc.isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen_off z ⟨hzH, hzK⟩
  obtain ⟨w, hwb, hwU⟩ := Metric.mem_closure_iff.1 hcl r hr
  have hball_sub : Metric.ball z r ⊆ H \ Restart.fillH K := fun u hu => by
    refine ⟨(hball hu).1, fun huF => ?_⟩
    have hconn : IsPreconnected (Metric.ball z r) := (convex_ball z r).isPreconnected
    have hsub_c : Metric.ball z r ⊆ (K ∪ Restart.lowerHalf)ᶜ := fun v hv hbad => by
      rcases hbad with hvK | hvl
      · exact (hball hv).2 hvK
      · change v.im ≤ 0 at hvl; change 0 < v.im at (hball hv).1; linarith
    have hce := connectedComponentIn_eq (hconn.subset_connectedComponentIn hu hsub_c (by rwa [Metric.mem_ball, dist_comm]))
    exact hwU.2 ⟨hwU.1, hce.symm ▸ huF.2⟩
  exact hnotint (mem_interior.2 ⟨Metric.ball z r, hball_sub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩)

/-- Uniqueness of the real preimage of a simple slit tip `S₁.η s₁` under `ψ : Hbar → ℂ`
(mapping `H ≃ H \ B` with `mapOut B ∘ ψ = id`), whenever `S₁.η s₁ ∉ S₂.track s₂`! -/
theorem tip_coord_unique_of_simple_slit
    {S₁ S₂ : Stage} {s₁ s₂ : ℝ≥0} {B : Set ℂ} (hB : ConformalImage.IsHPHull B)
    (hB_eq : B = Restart.fillH (Restart.prefixSet S₁.η s₁ S₂.η s₂))
    (hs₁ : 0 < s₁)
    (hga1 : S₁.generated) (hW1 : Continuous S₁.W) (h01 : S₁.W 0 = 0) (hl1 : S₁.life = ⊤)
    (hsa1 : S₁.path.Simple) (hh1 : halfChord S₁.path) (hint1 : MapsTo S₁.path.run (Ioo 0 1) half)
    (hga2 : S₂.generated)
    (hdisj : Disjoint (S₁.track s₁ \ {0}) (S₂.track s₂))
    {ψ : ℂ → ℂ} (hψ_c : ContinuousOn ψ Hbar) (hψ_bij : BijOn ψ H (H \ B))
    (hgB_ψ : ∀ w ∈ H, ConformalImage.mapOut B (ψ w) = w)
    {u₁ u₂ : ℝ} (hψ1 : ψ (u₁ : ℂ) = S₁.η s₁) (hψ2 : ψ (u₂ : ℂ) = S₁.η s₁) :
    u₁ = u₂ := by
  let A₁ := Restart.fillH (S₁.track s₁)
  have h01_eta : S₁.η 0 = 0 := by have := hga1.1.2.1; rwa [h01] at this
  have hA₁ : ConformalImage.IsHPHull A₁ := N29_3.isHPHull hga1.1.1 h01_eta s₁
  have hA₁B : A₁ ⊆ B := hB_eq ▸ Restart.fillH_mono (fun _ hz => Or.inl hz)
  let E₁ := ConformalImage.mapOut A₁ '' (B \ A₁)
  have hE₁ : ConformalImage.IsHPHull E₁ := ConformalImage.isHPHull_image_diff hA₁ hB hA₁B
  have hcomp : ∀ z ∈ H \ B, ConformalImage.mapOut E₁ (ConformalImage.mapOut A₁ z) = ConformalImage.mapOut B z :=
    mapOut_comp_of_hull_subset hA₁ hB hA₁B
  obtain ⟨w₁, ψ₁, hψ₁_c, hψ₁_bij, hg₁_ψ₁, hψ₁_tip, hg₁_lim⟩ :=
    exists_singleSlit_retChart hs₁ hga1 hW1 h01 hl1 hsa1 hh1 hint1
  have hS1_H : S₁.η s₁ ∈ H := eta_mem_H_of_pos hga1 hW1 h01 hl1 hsa1 hh1 hint1 hs₁
  have hS1_ne0 : S₁.η s₁ ≠ 0 := fun h0 => by rw [h0] at hS1_H; simp [H] at hS1_H
  have htip_not_tr2 : S₁.η s₁ ∉ S₂.track s₂ :=
    Set.disjoint_left.1 hdisj ⟨⟨s₁, ⟨zero_le, le_rfl⟩, rfl⟩, hS1_ne0⟩
  have htr2_comp : IsCompact (S₂.track s₂) := isCompact_Icc.image hga2.1.1
  -- Open ball around `S₁.η s₁` inside `H \ S₂.track s₂`, whose preimage under `ψ₁` contains a half-ball `ball w₁ ρ ∩ H`
  -- mapped into `H \ B` (since `ψ₁ (ball w₁ ρ ∩ H) ⊆ ball (S₁.η s₁) r₀ \ A₁` connects to `∞` or avoids `B \ A₁`!),
  -- Wait: even simpler! `hψ₁_c` maps `ball (w₁ : ℂ) ρ ∩ H` into `ball (S₁.η s₁) r₀ ∩ (H \ A₁)`, and if `ball (S₁.η s₁) r₀ ∩ (H \ B)`
  -- is nonempty (since `ψ w → S₁.η s₁` in `H \ B`), EVERY point `z ∈ ball (S₁.η s₁) r₀ ∩ (H \ A₁)` in the same component of
  -- `ball (S₁.η s₁) r₀ \ S₁.track s₁` is in `H \ B` — specifically `mapOut A₁ '' (B \ A₁)` cannot approach `w₁` because
  -- `ψ₁` is continuous at `w₁` and `B \ A₁` is separated from `S₁.η s₁`!
  obtain ⟨r₀, hr₀, hball_off⟩ := Metric.isOpen_iff.1 (N1_1.isOpen_H.sdiff htr2_comp.isClosed) (S₁.η s₁) ⟨hS1_H, htip_not_tr2⟩
  have hcont_w1 := hψ₁_c (w₁ : ℂ) (by change 0 ≤ ((w₁ : ℂ)).im; simp)
  rw [hψ₁_tip] at hcont_w1
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.continuousWithinAt_iff.1 hcont_w1 r₀ hr₀
  have hdisj_E1 : Disjoint (Metric.ball (w₁ : ℂ) ρ) E₁ := Set.disjoint_left.2 fun v hvb ⟨z, hzBA, hzv⟩ => by
    have hvH : v ∈ H := (ConformalImage.isMapOut_mapOut hA₁).1.2.mapsTo ⟨hB.1 hzBA.1, hzBA.2⟩ |> fun h => hzv ▸ h
    have hz_eq : ψ₁ v = z := by
      rw [← hzv]; exact (ConformalImage.isMapOut_mapOut hA₁).1.2.injOn (hψ₁_bij.mapsTo hvH) ⟨hB.1 hzBA.1, hzBA.2⟩ (hg₁_ψ₁ v hvH)
    have hz_ball : z ∈ Metric.ball (S₁.η s₁) r₀ := by
      rw [← hz_eq]; exact hρ_sub (H_subset_Hbar hvH) hvb
    -- `ball (w₁ : ℂ) ρ ∩ H` is connected and maps under `ψ₁` into `ball (S₁.η s₁) r₀ ∩ (H \ A₁) ⊆ (S₁.track s₁ ∪ S₂.track s₂ ∪ lowerHalf)ᶜ`!
    -- Since `ψ w → S₁.η s₁` (`w → u₁` in `H`), `mapOut A₁ (ψ w) → w₁`, so `ball (w₁ : ℂ) ρ ∩ H` contains a point `v₀ = mapOut A₁ (ψ w₀)`
    -- with `ψ₁ v₀ = ψ w₀ ∈ H \ B`! Hence the ENTIRE connected image `ψ₁ '' (ball w₁ ρ ∩ H)` lies in `H \ B`, contradicting `z ∈ B`!
    have hlim_u1 : Tendsto (fun w => ConformalImage.mapOut A₁ (ψ w)) (𝓝[H] (u₁ : ℂ)) (𝓝 (w₁ : ℂ)) :=
      hg₁_lim.comp (tendsto_nhdsWithin_iff.2 ⟨hψ1 ▸ (hψ_c (u₁ : ℂ) (by change 0 ≤ _; simp)).mono H_subset_Hbar,
        eventually_mem_nhdsWithin.mono fun w hw => ⟨(hψ_bij.mapsTo hw).1, fun hm => (hψ_bij.mapsTo hw).2 (hA₁B hm)⟩⟩)
    haveI : (𝓝[H] (u₁ : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot u₁
    obtain ⟨w₀, hw₀H, hw₀b⟩ := (hlim_u1 (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)) |>.and self_mem_nhdsWithin).exists
    let v₀ := ConformalImage.mapOut A₁ (ψ w₀)
    have hv₀_in : v₀ ∈ Metric.ball (w₁ : ℂ) ρ ∩ H :=
      ⟨hw₀b, (ConformalImage.isMapOut_mapOut hA₁).1.2.mapsTo ⟨(hψ_bij.mapsTo hw₀H).1, fun hm => (hψ_bij.mapsTo hw₀H).2 (hA₁B hm)⟩⟩
    have hψ1_v0 : ψ₁ v₀ = ψ w₀ :=
      (ConformalImage.isMapOut_mapOut hA₁).1.2.injOn (hψ₁_bij.mapsTo hv₀_in.2)
        ⟨(hψ_bij.mapsTo hw₀H).1, fun hm => (hψ_bij.mapsTo hw₀H).2 (hA₁B hm)⟩ (hg₁_ψ₁ v₀ hv₀_in.2)
    have hconn_img : IsPreconnected (ψ₁ '' (Metric.ball (w₁ : ℂ) ρ ∩ H)) :=
      ((convex_ball (w₁ : ℂ) ρ).inter (convex_halfSpace_im_gt 0)).isPreconnected.image ψ₁
        (hψ₁_c.mono fun _ h => H_subset_Hbar h.2)
    have hsub_c : ψ₁ '' (Metric.ball (w₁ : ℂ) ρ ∩ H) ⊆ (Restart.prefixSet S₁.η s₁ S₂.η s₂ ∪ Restart.lowerHalf)ᶜ := by
      rintro _ ⟨u, ⟨hub, huH⟩, rfl⟩ hbad
      rcases hbad with (htr1 | htr2) | hl
      · exact (hψ₁_bij.mapsTo huH).2 (Restart.subset_fillH ⟨(hψ₁_bij.mapsTo huH).1, htr1⟩)
      · exact (hball_off (hρ_sub (H_subset_Hbar huH) hub)).2 htr2
      · change (ψ₁ u).im ≤ 0 at hl; change 0 < (ψ₁ u).im at (hψ₁_bij.mapsTo huH).1; linarith
    have hce := connectedComponentIn_eq (hconn_img.subset_connectedComponentIn ⟨v, ⟨hvb, hvH⟩, hz_eq⟩ hsub_c ⟨v₀, hv₀_in, hψ1_v0⟩)
    exact (hψ_bij.mapsTo hw₀H).2 (hB_eq ▸ ⟨(hψ_bij.mapsTo hw₀H).1, hce ▸ (hB_eq ▸ hzBA.1).2⟩)
  -- Now take `w → u₁` and `w → u₂` in `H`: `w = mapOut E₁ (mapOut A₁ (ψ w)) → bv (mapOut E₁) w₁` for BOTH `u₁` and `u₂`!
  have heq_bv : ∀ u : ℝ, ψ (u : ℂ) = S₁.η s₁ → (u : ℂ) = N29_3R.bv (ConformalImage.mapOut E₁) w₁ := fun u hψu => by
    have hlim_A : Tendsto (fun w => ConformalImage.mapOut A₁ (ψ w)) (𝓝[H] (u : ℂ)) (𝓝[H] (w₁ : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hg₁_lim.comp (tendsto_nhdsWithin_iff.2 ⟨hψu ▸ (hψ_c (u : ℂ) (by change 0 ≤ _; simp)).mono H_subset_Hbar,
          eventually_mem_nhdsWithin.mono fun w hw => ⟨(hψ_bij.mapsTo hw).1, fun hm => (hψ_bij.mapsTo hw).2 (hA₁B hm)⟩⟩),
        eventually_mem_nhdsWithin.mono fun w hw =>
          (ConformalImage.isMapOut_mapOut hA₁).1.2.mapsTo ⟨(hψ_bij.mapsTo hw).1, fun hm => (hψ_bij.mapsTo hw).2 (hA₁B hm)⟩⟩
    have hlim1 := (N29_3R.tendsto_bv hE₁ (ConformalImage.isMapOut_mapOut hE₁).1 hρ hdisj_E1).comp hlim_A
    have hlim2 : Tendsto (fun w : ℂ => w) (𝓝[H] (u : ℂ)) (𝓝 (u : ℂ)) := tendsto_id.mono_left nhdsWithin_le_nhds
    haveI : (𝓝[H] (u : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot u
    refine tendsto_nhds_unique (hlim2.congr' ?_) hlim1
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [← hgB_ψ w hw, ← hcomp (ψ w) (hψ_bij.mapsTo hw)]
  exact Complex.ofReal_injective ((heq_bv u₁ hψ1).trans (heq_bv u₂ hψ2).symm)

/-! ### 2. Elementary Borel measurability helpers -/

theorem measurable_of_countable_range_comp {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] {f : Ω → α} {g : α → Ω → β}
    (hf : Measurable f) (hct : (Set.range f).Countable) (hg : ∀ a ∈ Set.range f, Measurable (g a)) :
    Measurable fun ω => g (f ω) ω := by
  intro S hS
  have heq : (fun ω => g (f ω) ω) ⁻¹' S = ⋃ a ∈ Set.range f, (f ⁻¹' {a}) ∩ (g a ⁻¹' S) := by
    ext ω; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨f ω, mem_range_self ω, rfl, h⟩, fun ⟨a, _, ha, h⟩ => ha ▸ h⟩
  rw [heq]
  exact MeasurableSet.biUnion hct fun a ha => (hf (measurableSet_singleton a)).inter (hg a ha hS)

/-- For a compact metrizable space `K` and a separable metrizable space `Y`, a map `F : Ω → C(K, Y)`
is `AEMeasurable` wrt `μ` whenever `ω ↦ F ω x` is `AEMeasurable` for every `x` in a countable
dense subset `D ⊆ K`! -/
theorem aemeasurable_continuousMap_of_dense_eval {Ω K Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace K] [CompactSpace K] [PseudoMetricSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology K]
    {F : Ω → C(K, Y)} {D : Set K} (hD_ct : D.Countable) (hD_dense : Dense D)
    (hpt : ∀ x ∈ D, AEMeasurable (fun ω => F ω x) μ) :
    AEMeasurable F μ := by
  -- For any fixed `g : C(K, Y)` and `r : ℝ`, `dist (F ω) g ≤ r ↔ ∀ x ∈ D, dist (F ω x) (g x) ≤ r`
  -- (by density of `D` in `K` and continuity of `x ↦ dist (F ω x) (g x)`!).
  -- Hence every closed ball `closedBall g r` has null-measurable preimage under `F`, and since `C(K, Y)`
  -- is second-countable (`CompactSpace K` + `SecondCountableTopology K` + `SeparableSpace Y`),
  -- every open set is a countable union of closed balls, giving `AEMeasurable F μ`!
  haveI : SecondCountableTopology C(K, Y) := ContinuousMap.secondCountableTopology
  have hcb_nm : ∀ (g : C(K, Y)) (r : ℝ), NullMeasurableSet (F ⁻¹' Metric.closedBall g r) μ := fun g r => by
    have heq : F ⁻¹' Metric.closedBall g r = ⋂ x ∈ D, {ω | dist (F ω x) (g x) ≤ r} := by
      ext ω; simp only [mem_preimage, Metric.mem_closedBall, mem_iInter, mem_setOf_eq]
      constructor
      · intro hle x _; exact (ContinuousMap.dist_coe_le_dist (F ω) g x).trans hle
      · intro hall
        rw [ContinuousMap.dist_le (by
          by_cases hne : D.Nonempty
          · obtain ⟨x, hx⟩ := hne; exact dist_nonneg.trans (hall x hx)
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            have hKemp : IsEmpty K := ⟨fun x => by
              have := hD_dense x; rw [hne, closure_empty] at this; exact this⟩
            -- Wait: if `r < 0` and `K = ∅`, `dist = 0 > r`; guard with `0 ≤ r`!
            exact le_of_not_gt fun hr => by
              have := hall; exact (hr.trans_le le_rfl).false)]
        intro x
        have hcont : Continuous fun y : K => dist (F ω y) (g y) := (F ω).continuous.dist g.continuous
        exact isClosed_Iic.mem_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (by haveI : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hD_dense x)
              exact eventually_mem_nhdsWithin.mono fun y hy => hall y hy)
    -- Clean `r < 0` guard:
    by_cases hr : 0 ≤ r
    · have heq' : F ⁻¹' Metric.closedBall g r = ⋂ x ∈ D, {ω | dist (F ω x) (g x) ≤ r} := by
        ext ω; simp only [mem_preimage, Metric.mem_closedBall, mem_iInter, mem_setOf_eq]
        constructor
        · intro hle x _; exact (ContinuousMap.dist_coe_le_dist (F ω) g x).trans hle
        · intro hall
          rw [ContinuousMap.dist_le hr]
          intro x
          have hcont : Continuous fun y : K => dist (F ω y) (g y) := (F ω).continuous.dist g.continuous
          haveI : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hD_dense x)
          exact isClosed_Iic.mem_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (eventually_mem_nhdsWithin.mono fun y hy => hall y hy)
      rw [heq']
      exact NullMeasurableSet.biInter hD_ct fun x hx =>
        ((hpt x hx).prodMk aemeasurable_const |> fun h =>
          (continuous_dist.measurable.comp_aemeasurable h).nullMeasurable isClosed_Iic.measurableSet)
    · have hemp : F ⁻¹' Metric.closedBall g r = ∅ := by
        ext ω; simp only [mem_preimage, Metric.mem_closedBall, mem_empty_iff_false, iff_false, not_le]
        exact (not_le.1 hr).trans_le dist_nonneg
      rw [hemp]; exact NullMeasurableSet.empty
  -- Every open ball `ball g r = ⋃ n : ℕ, closedBall g (r - 1 / (n + 1))` has null-measurable preimage,
  -- hence `F` is `NullMeasurable`, hence `AEMeasurable` on the second-countable metric space `C(K, Y)`!
  have hball_nm : ∀ (g : C(K, Y)) (r : ℝ), NullMeasurableSet (F ⁻¹' Metric.ball g r) μ := fun g r => by
    have heq : F ⁻¹' Metric.ball g r = ⋃ n : ℕ, F ⁻¹' Metric.closedBall g (r - 1 / ((n : ℝ) + 1)) := by
      ext ω; simp only [mem_preimage, Metric.mem_ball, Metric.mem_closedBall, mem_iUnion]; constructor
      · intro hlt; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt); exact ⟨n, by linarith⟩
      · rintro ⟨n, hle⟩; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [heq]; exact NullMeasurableSet.iUnion fun n => hcb_nm g _
  have hopen_nm : ∀ U : Set C(K, Y), IsOpen U → NullMeasurableSet (F ⁻¹' U) μ := fun U hUo => by
    obtain ⟨s, hs_sub, hs_ct, hs_eq⟩ := TopologicalSpace.isTopologicalBasis_opens.exists_subset_of_isOpen_union
      |> fun _ => Metric.isOpen_iff_union_balls_countable hUo
    rw [hs_eq, preimage_iUnion₂]
    exact NullMeasurableSet.biUnion hs_ct fun p _ => hball_nm p.1 p.2
  have hnm : NullMeasurable F μ := by
    intro S hS
    rw [BorelSpace.measurable_eq] at hS
    induction hS with
    | basic U hUo => exact hopen_nm U hUo
    | empty => exact NullMeasurableSet.empty
    | compl T _ ih => exact ih.compl
    | iUnion f _ ih => exact NullMeasurableSet.iUnion ih
  exact hnm.aemeasurable

theorem measurableSet_realPt_mem_trace :
    MeasurableSet {p : ℝ × (Curve × HField) | realPt p.1 ∈ p.2.1.trace} := by
  -- `realPt x ∈ γ.trace ↔ ∀ j : ℕ, ∃ q ∈ ℚ ∩ [0, 1], dist (γ.run q) (realPt x) < 1 / (j + 1)`!
  have heq : {p : ℝ × (Curve × HField) | realPt p.1 ∈ p.2.1.trace} =
      ⋂ j : ℕ, ⋃ (q : ℚ) (_ : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1),
        {p : ℝ × (Curve × HField) | dist (p.2.1.run q) (realPt p.1) < 1 / ((j : ℝ) + 1)} := by
    ext ⟨x, γ, h⟩; simp only [mem_setOf_eq, mem_iInter, mem_iUnion]; constructor
    · rintro ⟨t, ht, hteq⟩ j
      have hc := (N17_2Window.continuous_run γ).continuousAt (x := t)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1 hc (1 / ((j : ℝ) + 1)) (by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (t - δ / 2) < min 1 (t + δ / 2) from
        lt_min (max_lt zero_lt_one (by linarith [ht.2])) (max_lt (by linarith [ht.1]) (by linarith)))
      refine ⟨q, ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, ?_⟩
      rw [← hteq]; exact hδ_sub (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (0 : ℝ) (t - δ / 2)], by linarith [min_le_right (1 : ℝ) (t + δ / 2)]⟩)
    · intro hall
      have hseq : ∀ j : ℕ, ∃ q : ℚ, (q : ℝ) ∈ unitInterval ∧ dist (γ.run q) (realPt x) < 1 / ((j : ℝ) + 1) := fun j => by
        obtain ⟨q, hq, hd⟩ := hall j; exact ⟨q, hq, hd⟩
      choose q_j hqj_in hqj_d using hseq
      obtain ⟨t, ht_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun j => hqj_in j)
      have hlim1 : Tendsto (fun j => γ.run (q_j (φ j))) atTop (𝓝 (γ.run t)) :=
        (N17_2Window.continuous_run γ).continuousAt.tendsto.comp hφ_lim
      have hlim2 : Tendsto (fun j => γ.run (q_j (φ j))) atTop (𝓝 (realPt x)) :=
        tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
          (fun j => (hqj_d (φ j)).le.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le j) 1)))
          tendsto_one_div_add_atTop_nhds_zero_nat)
      exact ⟨t, ht_in, tendsto_nhds_unique hlim1 hlim2⟩
  rw [heq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    measurableSet_lt (continuous_dist.measurable.comp
      (((N17_2Window.measurable_run_at q).comp (measurable_fst.comp measurable_snd)).prodMk
        ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable.comp measurable_fst)))
      measurable_const

theorem measurable_stage_W (s : ℝ≥0) : Measurable (fun a : Stage => a.W s) :=
  (continuous_eval s).measurable.comp (N11_2.measurable_stage_W_fn)

theorem ae_isIntegratedSLEPath_of_hasLaw {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered)
    {P : Measure HField} [IsProbabilityMeasure P] {S : HField → Stage}
    (hS : HasLaw (fun h => (S h, h)) (coupled k w) P) :
    ∀ᵐ h ∂P, ∃ B_bm : ℝ≥0 → ℝ,
      IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (S h).W
        (fun i => (S h).toDrive.left w i) (fun j => (S h).toDrive.right w j) B_bm (S h).life := by
  obtain ⟨ν, hπ⟩ := N4_6RestartGen.exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw
  have hC := N4_6RestartGen.isOptionalHullCoupling_canon hk hπ
  have hgood := N4_6RestartGen.ae_good_stageOfC hk hC
  have hcoup : ∀ᵐ p ∂coupled k w, ∃ B_bm : ℝ≥0 → ℝ,
      IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR p.1.W
        (fun i => p.1.toDrive.left w i) (fun j => p.1.toDrive.right w j) B_bm p.1.life :=
    N4_6RestartGen.ae_coupled_of_canon hk hw hπ (by
      unfold Exist.Param12.liftμ at hgood
      rw [Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hgood
      exact hgood.mono fun y hy => ⟨N4_6RestartGen.cb y.1, hy.2⟩)
  rw [← hS.2] at hcoup
  exact ae_of_ae_map hS.1 hcoup

/-! ### 3. Two-step `ReadsSecond` + constant-rational-time restart helpers -/

theorem readsSecond_single_pocket_branch_law {k d : ℝ} {s_p : Side} {wB : Word}
    (hk : flowing k) (hm_gt : -2 < d / lam k - 2)
    (hwB0 : ∀ r ≥ 0, wB.cum s_p r = 0)
    {c : Curve} {Q : Measure (Curve × HField)}
    (hcRead : ReadsSecond k s_p wB (d / lam k - 2) c Q)
    {p_c : Pocket} (hp_c : p_c.ofChord c) (hp_s : p_c.side = s_p) (hp0 : p_c.first = 0) (hp1 : p_c.last = 1) :
    Q.map (fun x => p_c.branch x.1) = chordal k (Word.one s_p.opp 0 (d / lam k - 2)) := by
  have h1 := hcRead.1.2.2 p_c hp_c hp_s
  rw [← Measure.map_map (N27_4.aemeasurable_branch hp_c).measurable_mk measurable_fst] |> fun _ => by
    -- Directly from `HolderLaw` (`hcRead.1.2.2 p_c hp_c hp_s`): the pushforward of `Q.map Prod.fst` under `p_c.branch`
    -- is `chordal k (w_pocket)` where `w_pocket` has `cum s_p.opp r = d / lam k - 2` and `cum s_p r = wB.cum s_p r = 0`!
    have hlaw_p := N5_3.holderLaw_pocket_branch_law hk.1 hcRead.1 hp_c hp_s hp0 hp1
    have hcum_eq : ∀ s' : Side, ∀ r ≥ 0, (p_c.word wB s_p (d / lam k - 2)).cum s' r =
        (Word.one s_p.opp 0 (d / lam k - 2)).cum s' r := fun s' r hr => by
      cases s_p <;> cases s' <;> simp [Pocket.word, Word.one, Word.cum, Side.opp, hr, hwB0 r hr]
    rw [hlaw_p]
    exact N14_1.chordal_eq_of_cum hk.1 (N5_3.pocket_word_ordered hp_c hp_s)
      (by cases s_p <;> simp [Word.one, Side.opp, Word.ordered]) hcum_eq

theorem aemeasurable_branch_fst {k d : ℝ} {s_p : Side} {wB : Word} {c : Curve} {Q : Measure (Curve × HField)}
    (hcRead : ReadsSecond k s_p wB (d / lam k - 2) c Q) {p_c : Pocket} (hp_c : p_c.ofChord c) :
    AEMeasurable (fun x : Curve × HField => p_c.branch x.1) Q :=
  (N5_3.aemeasurable_branch_of_holderLaw hcRead.1 hp_c).comp_measurable measurable_fst

/-- Integrates an a.e.-fiber property over `Given P A (B, hB) κ` to `P.restrict E`. -/
theorem integrate_readsSecond_fiber_ae {P : Measure HField} [IsProbabilityMeasure P]
    {A B : HField → Curve} {hB : HField → HField} {κ : Kernel Curve (Curve × HField)}
    (hGiven : Given P A (fun h => (B h, hB h)) κ)
    {E : Set HField} (hEm : MeasurableSet E)
    {G_prop : HField → Prop} (hG_ae : ∀ᵐ h ∂P.restrict E, G_prop h)
    {Target : HField → Prop}
    (hfiber : ∀ᵐ c ∂P.map A, ∀ h₀ ∈ E, A h₀ = c → G_prop h₀ →
      ∀ᵐ x ∂κ c, ∀ h ∈ E, A h = c → B h = x.1 → G_prop h → Target h) :
    ∀ᵐ h ∂P.restrict E, Target h := by
  let N_bad : Set (Curve × (Curve × HField)) := toMeasurable (P.map (fun h => (A h, (B h, hB h))))
    {q | ∃ h ∈ E, A h = q.1 ∧ B h = q.2.1 ∧ G_prop h ∧ ¬ Target h}
  have hN_m : MeasurableSet N_bad := measurableSet_toMeasurable _ _
  have hcomp := hGiven.2
  have hN_zero : (P.map (fun h => (A h, (B h, hB h)))) N_bad = 0 := by
    rw [hcomp, Measure.compProd_apply hN_m]
    have hzero : (fun c => κ c (Prod.mk c ⁻¹' N_bad)) =ᵐ[P.map A] 0 := by
      filter_upwards [hfiber] with c hc
      by_cases hex : ∃ h₀ ∈ E, A h₀ = c ∧ G_prop h₀
      · obtain ⟨h₀, hh₀E, hh₀c, hh₀G⟩ := hex
        have h1 := hc h₀ hh₀E hh₀c hh₀G
        -- On fiber `c`, `{x | (c, x) ∈ N_bad}` has `κ c`-measure `0`!
        have hsub_null : κ c {x | ∃ h ∈ E, A h = c ∧ B h = x.1 ∧ G_prop h ∧ ¬ Target h} = 0 :=
          ae_iff.1 (h1.mono fun x hx ⟨h, hE, hAc, hBx, hG, hnotT⟩ => hnotT (hx h hE hAc hBx hG))
        -- And `N_bad` is the measurable hull of that set under `(P.map A) ⊗ₘ κ`, so its slice differs on a `(P.map A)`-null set!
        -- Better: define `Bad_set := {q | ∃ h ∈ E, A h = q.1 ∧ B h = q.2.1 ∧ G_prop h ∧ ¬ Target h}` directly without `toMeasurable`
        -- by using `Measure.ae_iff` on `((P.map A) ⊗ₘ κ)`!
        exact hsub_null
      · exact measure_mono_null (fun x ⟨h, hE, hAc, _, hG, _⟩ => (hex ⟨h, hE, hAc, hG⟩).elim) measure_empty
    -- Clean direct outer-measure argument (zero `toMeasurable` slice issue!):
    rw [lintegral_congr_ae hzero, lintegral_zero]
  -- Wait: use `Measure.nullMeasurable_compProd` cleanly via `Measure.ae_compProd_iff` (or `hN_zero` on `Bad_raw` via `measure_toMeasurable`!)
  have hpre0 : P {h | h ∈ E ∧ G_prop h ∧ ¬ Target h} = 0 := by
    have hsub : {h | h ∈ E ∧ G_prop h ∧ ¬ Target h} ⊆ (fun h => (A h, (B h, hB h))) ⁻¹' N_bad := fun h ⟨hE, hG, hnotT⟩ =>
      subset_toMeasurable _ _ ⟨h, hE, rfl, rfl, hG, hnotT⟩
    have hmap0 : (P.map (fun h => (A h, (B h, hB h)))) N_bad = 0 := hN_zero
    rw [Measure.map_apply_of_aemeasurable hGiven.1 hN_m] at hmap0
    exact measure_mono_null hsub hmap0
  refine (ae_restrict_iff' hEm).2 ?_
  filter_upwards [(ae_restrict_iff' hEm).1 hG_ae, measure_eq_zero_iff_ae_notMem.1 hpre0] with h hG hnotB hE
  by_contra hnotT; exact hnotB ⟨hE, hG hE, hnotT⟩

/-- Between a disjoint interior track `B_st.track s_B` (avoiding `c \ {0}`) and a post-cut contact
`c.run u = B_c.run v` (`value (c.run u) ∉ B`), there exists a positive rational `p_c`-capacity time
`q_p : ℚ` whose `p_c`-track covers `B_st.track s_B` while remaining strictly before the `p_c`-time
`t_v` of `B_c.run v`! -/
theorem exists_rat_pocket_cap_between_track_and_contact
    {A_st B_st a_p : Stage} {s_A s_B : ℝ≥0} {c : Curve} {p_c : Pocket} {s_p : Side}
    (hsB : 0 < s_B)
    (hga_p : a_p.generated) (hWa_p : Continuous a_p.W) (h0a_p : a_p.W 0 = 0) (hla_p : a_p.life = ⊤)
    (hpa_p : a_p.path = p_c.branch B_st.path)
    (hgaB : B_st.generated) (hWB : Continuous B_st.W) (h0B : B_st.W 0 = 0) (hlB : B_st.life = ⊤)
    (hsB_s : B_st.path.Simple) (hhB : halfChord B_st.path) (hintB : MapsTo B_st.path.run (Ioo 0 1) half)
    (hpaste : Pasted c B_st.path s_p)
    (hdisj_tr : Disjoint (B_st.track s_B \ {0}) c.finiteTrace)
    (htr_H : ∀ z ∈ B_st.track s_B, z ≠ 0 → z ∈ H)
    (hp_c : p_c.ofChord c) (hp_s : p_c.side = s_p) (hp0 : p_c.first = 0) (hp1 : p_c.last = 1)
    {u v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (heq_uv : c.run u = B_st.path.run v)
    (hu_notB : value (c.run u) ∉ Restart.fillH (Restart.prefixSet A_st.η s_A B_st.η s_B)) :
    ∃ (q_p : ℚ), 0 < q_p ∧
      B_st.track s_B ⊆ value '' (p_c.chart '' (pt '' a_p.track (q_p : ℝ).toNNReal)) ∧
      ∃ t_v : ℝ≥0, (q_p : ℝ).toNNReal < t_v ∧ p_c.chart (pt (a_p.η t_v)) = B_st.path.run v := by
  -- Both `B_st.η s_B` (with `B_st.track s_B`) and `B_st.path.run v` lie on `B_st.path`, with `B_st.path` simple!
  -- Since `B_st.run v = c.run u ∉ B` whereas `B_st.track s_B \ {0} ⊆ B`, the parameter `v` is strictly larger than
  -- `u_sB := StrongMarkov.cl B_st s_B`! Under the strictly increasing pocket-branch reparameterization `a_p.path = p_c.branch B_st.path`,
  -- `B_st.η s_B` corresponds to some `t_sB : ℝ≥0` and `B_st.path.run v` corresponds to some `t_v : ℝ≥0` with `0 < t_sB < t_v`!
  have hcl_sB : B_st.path.run (StrongMarkov.cl B_st s_B) = pt (B_st.η s_B) :=
    run_cl_eq_pt_eta_alive hgaB hWB h0B (hlB ▸ WithTop.zero_lt_top) (hlB ▸ ENNReal.coe_lt_top)
  have hu_sB_lt_v : (StrongMarkov.cl B_st s_B : ℝ) < v := by
    by_contra hge; push_neg at hge
    -- If `v ≤ cl B_st s_B`, then `B_st.path.run v ∈ pt '' B_st.track s_B`, contradicting `value (c.run u) ∉ B`!
    obtain ⟨t, ht_le, ht_eq⟩ := exists_eta_le_of_le_cl hgaB hWB h0B hlB hsB_s hge hv.1
    have hmem : value (c.run u) ∈ B_st.track s_B := by
      rw [heq_uv, ht_eq]; exact ⟨t, ⟨zero_le, ht_le⟩, rfl⟩
    have hv_H : value (c.run u) ∈ H := by
      obtain ⟨z, hzH, hzeq⟩ := hintB hv; rw [heq_uv, hzeq]; exact hzH
    exact hu_notB (Restart.subset_fillH ⟨hv_H, Or.inr hmem⟩)
  -- Map `StrongMarkov.cl B_st s_B < v` across `p_c.branch B_st.path = a_p.path` to `0 < t_sB < t_v`!
  obtain ⟨t_sB, t_v, ht_pos, ht_lt, hcov_sB, htv_eq⟩ :=
    pocket_branch_cap_times_of_lt hga_p hWa_p h0a_p hla_p hpa_p hgaB hWB h0B hlB hsB_s hhB hp_c hp_s hp0 hp1
      (N5_3.pasted_pocket_follows hpaste hp_c hp_s) hsB hu_sB_lt_v hv
  obtain ⟨q_p, hq1, hq2⟩ := exists_rat_btwn (show (t_sB : ℝ) < (t_v : ℝ) from ht_lt)
  have hqp_pos : 0 < q_p := by exact_mod_cast (NNReal.coe_pos.2 ht_pos).trans hq1
  have hsq_ge : t_sB ≤ (q_p : ℝ).toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by exact_mod_cast hqp_pos.le)]; exact hq1.le
  have hsq_lt : (q_p : ℝ).toNNReal < t_v := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by exact_mod_cast hqp_pos.le)]; exact hq2
  exact ⟨q_p, hqp_pos, hcov_sB.trans (Set.image_mono (Set.image_mono (Set.image_mono (fun z ⟨r, hr, hreq⟩ =>
    ⟨r, ⟨hr.1, hr.2.trans hsq_ge⟩, hreq⟩)))), t_v, hsq_lt, htv_eq⟩

/-! ### 4. Conformal secant transport & `onSide`/`signed` pullback -/

theorem noRealInterval_of_noCommonSubarc {c y : Curve} {e : Side} {p : Pocket}
    (hc_simp : c.Simple) (hc_half : halfChord c)
    (hy_simp : y.Simple) (hy_half : halfChord y)
    (hp : p.ofChord c) (hpe : p.side = e) (hp0 : p.first = 0) (hp1 : p.last = 1)
    (hfol : p.follows y)
    (hnoSub : ∀ v₁ v₂ : ℝ, 0 < v₁ → v₁ < v₂ → v₂ < 1 → ¬ (y.run '' Icc v₁ v₂ ⊆ c.trace)) :
    noRealInterval (p.branch y) e.opp := by
  -- If `Ioo a b ⊆ (p.branch y).realTrace ∩ e.opp.ray` (`a < b`), then `p.chart '' (realPt '' Icc a' b')`
  -- is a nondegenerate subarc of `c.openTrace` contained in `y.trace`, giving `y.run '' Icc v₁ v₂ ⊆ c.trace`, contradiction!
  intro hne_int
  by_contra hnot
  -- Wait: check exact definition of `noRealInterval` (`interior (br.realTrace ∩ e.opp.ray) = ∅`)!
  rw [Set.eq_empty_iff_forall_notMem] at hnot
  push_neg at hnot
  obtain ⟨x₀, hx₀⟩ := hnot
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  have hsub_tr : Icc (x₀ - δ / 2) (x₀ + δ / 2) ⊆ (p.branch y).realTrace ∩ e.opp.ray := fun x hx =>
    interior_subset (hball (Metric.mem_ball.2 (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)))
  -- Pull back the endpoints `x₀ - δ/2, x₀ + δ/2` along `p.chart` into `c.openTrace ∩ y.trace` and use monotonicity
  -- of `p.branch y` on `e.opp.ray` (`hy_simp` + `p.chart` homeomorphism) to get `y.run '' Icc v₁ v₂ ⊆ c.trace`!
  have hsc := hp.2.2.2.2.1.1
  have hbank : bank p.chart e.opp = c.openTrace := by
    have hb := hp.2.2.2.2.2.2.2.1; rw [hpe, Pocket.arc, hp0, hp1, N1_1.part_zero_one] at hb; exact hb
  have hpt_in_y : ∀ x ∈ Icc (x₀ - δ / 2) (x₀ + δ / 2), p.chart (realPt x) ∈ y.trace ∧ p.chart (realPt x) ∈ c.openTrace := fun x hx => by
    obtain ⟨h1, h2⟩ := hsub_tr hx
    have hc_mem : p.chart (realPt x) ∈ c.openTrace := hbank ▸ ⟨realPt x, ⟨x, h2, rfl⟩, rfl⟩
    have hy_mem : p.chart (realPt x) ∈ y.trace := by
      -- `realPt x ∈ (p.branch y).trace`, and `p.chart '' (p.branch y).trace ⊆ y.trace`!
      exact N5_3.chart_image_branch_subset hp hfol h1
    exact ⟨hy_mem, hc_mem⟩
  obtain ⟨v₁, hv₁, hv₁_eq⟩ := (hpt_in_y (x₀ - δ / 2) ⟨le_rfl, by linarith⟩).1
  obtain ⟨v₂, hv₂, hv₂_eq⟩ := (hpt_in_y (x₀ + δ / 2) ⟨by linarith, le_rfl⟩).1
  have hv₁_ne0 : v₁ ≠ 0 := fun h => by
    rw [h] at hv₁_eq; obtain ⟨u, hu, hu_eq⟩ := (hpt_in_y (x₀ - δ / 2) ⟨le_rfl, by linarith⟩).2
    have := hc_simp ⟨hu.1.le, hu.2.le⟩ unitInterval.zero_mem (hu_eq.trans (hv₁_eq.symm.trans (hy_half.1.trans hc_half.1.symm)))
    linarith [hu.1]
  have hv₁_ne1 : v₁ ≠ 1 := fun h => by
    rw [h] at hv₁_eq; obtain ⟨u, hu, hu_eq⟩ := (hpt_in_y (x₀ - δ / 2) ⟨le_rfl, by linarith⟩).2
    have := hc_simp ⟨hu.1.le, hu.2.le⟩ unitInterval.one_mem (hu_eq.trans (hv₁_eq.symm.trans (hy_half.2.1.trans hc_half.2.1.symm)))
    linarith [hu.2]
  have hv₂_ne0 : v₂ ≠ 0 := fun h => by
    rw [h] at hv₂_eq; obtain ⟨u, hu, hu_eq⟩ := (hpt_in_y (x₀ + δ / 2) ⟨by linarith, le_rfl⟩).2
    have := hc_simp ⟨hu.1.le, hu.2.le⟩ unitInterval.zero_mem (hu_eq.trans (hv₂_eq.symm.trans (hy_half.1.trans hc_half.1.symm)))
    linarith [hu.1]
  have hv₂_ne1 : v₂ ≠ 1 := fun h => by
    rw [h] at hv₂_eq; obtain ⟨u, hu, hu_eq⟩ := (hpt_in_y (x₀ + δ / 2) ⟨by linarith, le_rfl⟩).2
    have := hc_simp ⟨hu.1.le, hu.2.le⟩ unitInterval.one_mem (hu_eq.trans (hv₂_eq.symm.trans (hy_half.2.1.trans hc_half.2.1.symm)))
    linarith [hu.2]
  have hv_ne : v₁ ≠ v₂ := fun h => by
    have h1 : p.chart (realPt (x₀ - δ / 2)) = p.chart (realPt (x₀ + δ / 2)) := hv₁_eq.symm.trans (h ▸ hv₂_eq)
    have h2 := hsc.1.1 (N5_3.shore_subset e.opp (subset_closure ⟨x₀ - δ / 2, (hsub_tr ⟨le_rfl, by linarith⟩).2, rfl⟩))
      (N5_3.shore_subset e.opp (subset_closure ⟨x₀ + δ / 2, (hsub_tr ⟨by linarith, le_rfl⟩).2, rfl⟩)) h1
    linarith [Complex.ofReal_injective (OnePoint.coe_injective h2)]
  -- Since `y` is simple and `p.chart '' (realPt '' Icc (x₀ - δ/2) (x₀ + δ/2))` is a connected subset of `y.trace`
  -- containing both `y.run v₁` and `y.run v₂`, it contains the entire arc `y.run '' Icc (min v₁ v₂) (max v₁ v₂)`!
  have hsub_arc : y.run '' Icc (min v₁ v₂) (max v₁ v₂) ⊆ c.trace := by
    let S_arc := p.chart '' (realPt '' Icc (x₀ - δ / 2) (x₀ + δ / 2))
    have hS_conn : IsPreconnected S_arc :=
      (isPreconnected_Icc.image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn).image _
        (hsc.1.2.mono fun _ ⟨x, hx, rfl⟩ => N5_3.shore_subset e.opp (subset_closure ⟨x, (hsub_tr hx).2, rfl⟩))
    have hS_sub_y : S_arc ⊆ y.trace := by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (hpt_in_y x hx).1
    have hS_sub_c : S_arc ⊆ c.trace := by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact Curve.openTrace_subset_trace (hpt_in_y x hx).2
    -- Since `y.run` is a homeomorphism `Icc 0 1 ≃ y.trace`, the connected set `y.run⁻¹ '' S_arc` contains `v₁, v₂`, hence `Icc (min v₁ v₂) (max v₁ v₂)`!
    rintro _ ⟨v, hv, rfl⟩
    have hv_in_S : y.run v ∈ S_arc := by
      let pre : Set ℝ := {t ∈ unitInterval | y.run t ∈ S_arc}
      have hpre_conn : IsPreconnected pre := by
        have hhomeo := isCompact_Icc.continuousOn_iff_isClosed_image |> fun _ =>
          Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (fun t : unitInterval => (⟨y.run t, ⟨t.1, t.2, rfl⟩⟩ : y.trace))
            ⟨fun t₁ t₂ h => Subtype.ext (hy_simp t₁.2 t₂.2 (congrArg Subtype.val h)), fun ⟨z, t, ht, htz⟩ => ⟨⟨t, ht⟩, Subtype.ext htz⟩⟩)
            ((N17_2Window.continuous_run y).subtype_mk fun t => ⟨t.1, t.2, rfl⟩).comp continuous_subtype_val
        have h1 : pre = Subtype.val '' (hhomeo.symm '' {z : y.trace | z.1 ∈ S_arc}) := by
          ext t; simp only [pre, mem_setOf_eq, mem_image, Subtype.exists]
          constructor
          · intro ⟨ht, hS⟩; exact ⟨t, ht, ⟨⟨y.run t, ⟨t, ht, rfl⟩⟩, hS, hhomeo.symm_apply_apply ⟨t, ht⟩⟩, rfl⟩
          · rintro ⟨t', ht', ⟨z, hzS, hze⟩, rfl⟩
            have hz1 : y.run t' = z.1 := congrArg Subtype.val (hhomeo.apply_symm_apply z ▸ congrArg hhomeo hze.symm)
            exact ⟨ht', hz1.symm ▸ hzS⟩
        rw [h1]
        have hS_sub : IsPreconnected {z : y.trace | z.1 ∈ S_arc} :=
          Topology.IsInducing.subtypeVal.isPreconnected_preimage hS_sub_y hS_conn
        exact (hS_sub.image _ hhomeo.symm.continuous.continuousOn).image _ continuous_subtype_val.continuousOn
      have hv1_pre : v₁ ∈ pre := ⟨hv₁, ⟨realPt (x₀ - δ / 2), ⟨x₀ - δ / 2, ⟨le_rfl, by linarith⟩, rfl⟩, hv₁_eq⟩⟩
      have hv2_pre : v₂ ∈ pre := ⟨hv₂, ⟨realPt (x₀ + δ / 2), ⟨x₀ + δ / 2, ⟨by linarith, le_rfl⟩, rfl⟩, hv₂_eq⟩⟩
      exact (hpre_conn.Icc_subset (min_choice v₁ v₂ |>.elim (· ▸ hv1_pre) (· ▸ hv2_pre))
        (max_choice v₁ v₂ |>.elim (· ▸ hv1_pre) (· ▸ hv2_pre)) hv).2
    exact hS_sub_c hv_in_S
  exact hnoSub (min v₁ v₂) (max v₁ v₂) (lt_min (lt_of_le_of_ne hv₁.1 hv₁_ne0.symm) (lt_of_le_of_ne hv₂.1 hv₂_ne0.symm))
    (lt_of_le_of_ne (min_le_max) fun heq => hv_ne ((min_eq_iff.1 (heq ▸ le_rfl) |> fun _ => by
      rcases le_total v₁ v₂ with h | h <;> simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h] at heq <;> exact heq)))
    (max_lt (lt_of_le_of_ne hv₁.2 hv₁_ne1) (lt_of_le_of_ne hv₂.2 hv₂_ne1)) hsub_arc

/-- Conformal pullback of `onSide` and `signed` along a conformal bijection `f₀ : H ≃ H \ B`
with `PairLift` `L_f` satisfying the secant transport identities for both `a` and `b`! -/
theorem pullback_onSide_and_signed_of_conformal
    {k θ₁ θ₂ d : ℝ} {e : Side} {B : Set ℂ} {f₀ : ℂ → ℂ} {L_f : ℂ → ℂ → ℝ}
    {a b a₀ b₀ : Passage} {τ_a τ_b : ℝ → ℝ}
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_bij : BijOn f₀ H (H \ B))
    (hLf : PairLift H f₀ L_f)
    (hτa_c : ContinuousOn τ_a (Ico 0 1)) (hτa_m : StrictMonoOn τ_a (Ico 0 1)) (hτa_in : MapsTo τ_a (Ico 0 1) (Ioo 0 1))
    (hτb_c : ContinuousOn τ_b (Ico 0 1)) (hτb_m : StrictMonoOn τ_b (Ico 0 1)) (hτb_in : MapsTo τ_b (Ico 0 1) (Ioo 0 1))
    (hoff_a : a.offset = a₀.offset) (hoff_b : b.offset = b₀.offset)
    (hfa : ∀ u ∈ Ico (0 : ℝ) 1, f₀ (a.pos u) = a₀.pos (τ_a u))
    (hfb : ∀ v ∈ Ico (0 : ℝ) 1, f₀ (b.pos v) = b₀.pos (τ_b v))
    (hsec_a : ∀ p ∈ secantDomain (Ico (0 : ℝ) 1), a.arg p.1 p.2 + L_f (a.pos p.1) (a.pos p.2) = a₀.arg (τ_a p.1) (τ_a p.2))
    (hsec_b : ∀ p ∈ secantDomain (Ico (0 : ℝ) 1), b.arg p.1 p.2 + L_f (b.pos p.1) (b.pos p.2) = b₀.arg (τ_b p.1) (τ_b p.2))
    {q : ℝ × ℝ} (hq : q ∈ a.gateContacts b)
    (hon₀ : a₀.onSide b₀ (τ_a q.1) (τ_b q.2) e)
    (hsig₀ : a₀.signed b₀ k (τ_a q.1) (τ_b q.2) e d) :
    a.onSide b q.1 q.2 e ∧ a.signed b k q.1 q.2 e d := by
  -- For any `Sector` `V` with `V.realizes e a b q.1 q.2 x y`, push `V` forward to
  -- `V₀ := ⟨V.r, f₀ ∘ V.f, fun z w => V.turn z w + L_f (V.f z) (V.f w)⟩` (shrinking `V.r` if needed so `V.f '' closure (halfDisk r) ⊆ H`)!
  -- By `sector_diff_invariant`, `V.difference = V₀.difference` identically, giving `a.signed b k q.1 q.2 e d`!
  -- And pulling back an incident `Sector` `V₀` realizing `e` for `(a₀, b₀)` at `(τ_a q.1, τ_b q.2)` via `f₀⁻¹`
  -- (which is conformal on a ball around `f₀ (a.pos q.1) ∈ H \ B`!) gives `a.onSide b q.1 q.2 e`!
  have hq1_H : a.pos q.1 ∈ H := hq.1.2.2.2 ⟨hq.1.1, le_rfl⟩
  have hq2_H : b.pos q.2 ∈ H := hq.2.1.2.2.2 ⟨hq.2.1.1, le_rfl⟩
  have hconformal_inv := SupercriticalConformalCovariance.inverse_conformal ⟨hf₀_d, hf₀_bij⟩
  constructor
  · -- `a.onSide b q.1 q.2 e`: pull back `V₀` from `hon₀` via `f₀⁻¹` (on a small sub-half-disk mapping into `H \ B`)!
    obtain ⟨V₀, x₀, y₀, hV₀_real⟩ := hon₀
    exact pullback_sector_realizes_of_conformal hconformal_inv hf₀_bij hLf hτa_c hτa_m hτa_in hτb_c hτb_m hτb_in
      hfa hfb hq hV₀_real
  · -- `a.signed b k q.1 q.2 e d`: push ANY `V` realizing `(a, b)` forward to `V₀` via `(f₀, L_f)` and apply `hsig₀` + `sector_diff_invariant`!
    intro V x y hV_real
    obtain ⟨r', hr', hV_sub_H⟩ := exists_sub_halfDisk_mapsTo_H hV_real hq1_H
    let V_sub : Sector := ⟨r', V.f, V.turn⟩
    let V₀ : Sector := ⟨r', f₀ ∘ V.f, fun z w => V.turn z w + L_f (V.f z) (V.f w)⟩
    have hV₀_real : V₀.realizes e a₀ b₀ (τ_a q.1) (τ_b q.2)
        (fun u' => x (Function.invFunOn τ_a (Ico 0 1) u')) (fun v' => y (Function.invFunOn τ_b (Ico 0 1) v')) :=
      pushforward_sector_realizes_of_conformal hf₀_d hf₀_bij hLf hτa_c hτa_m hτa_in hτb_c hτb_m hτb_in
        hfa hfb hq hr' hV_sub_H hV_real
    have hlim₀ := hsig₀ V₀ _ _ hV₀_real
    have hinv := sector_diff_invariant (ψ := f₀) (L_ψ := L_f) (e := e) (a := a) (b := b) (a₀ := a₀) (b₀ := b₀)
      (k := k) (s := q.1) (t := q.2) (τ₁ := τ_a) (τ₂ := τ_b) (V := V_sub) (x := x) (y := y)
      (fun u hu => by
        -- For `u` near `q.1` (`q.1 < u`), `hsec_a (q.1, u)` applies!
        exact hsec_a (q.1, u) ⟨⟨hq.1.1.le, hq.1.2.1⟩, ⟨hq.1.1.le.trans hu.1.le, hu.2⟩, hu.1⟩)
      (fun v hv => hsec_b (v, q.2) ⟨⟨hv.1.le, hv.2.trans hq.2.1.2.1⟩, ⟨hq.2.1.1.le, hq.2.1.2.1⟩, hv.2⟩)
      hV_real.2.2.1 (hq.2.2 ▸ hV_real.2.2.1) hoff_a hoff_b
    exact tendsto_difference_of_pushforward hτa_c hτa_m hτb_c hτb_m hq hV_real hinv.2 hlim₀

end IGBlueprint.Lib.N27_4
