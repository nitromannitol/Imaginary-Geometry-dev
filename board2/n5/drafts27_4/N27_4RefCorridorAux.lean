import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.S05
import IGBlueprint.Lib.N1_1Body
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N6_6Branch
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N4_6LandingStop
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N4_6RestartGen
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6ReceivingLaw
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N42_1WordField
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
import IGBlueprint.Lib.N27_4CaptureLift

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
  simp only [mem_points_leaveOpen_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  tauto

theorem word_harmonic_mean (w : Word) (k : ℝ) : Harmonic H (w.mean k) := by
  obtain ⟨u, hu, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
    k w.ρL w.ρR w.xL w.xR
  exact (Classical.epsilon_spec ⟨u, hu⟩).1

theorem word_field_eq_background (w : Word) (k : ℝ) :
    w.field k = (Background.proper hWin (w.mean k)).law := rfl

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
        (continuous_dist.measurable.comp_aemeasurable ((hpt x hx).prodMk aemeasurable_const)).nullMeasurable
          isClosed_Iic.measurableSet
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
    obtain ⟨B, hB_ct, hB_sub, hB_eq⟩ : ∃ B : Set (C(K, Y) × ℝ), B.Countable ∧
        (∀ p ∈ B, Metric.ball p.1 p.2 ⊆ U) ∧ U = ⋃ p ∈ B, Metric.ball p.1 p.2 := by
      obtain ⟨D_c, hDc_ct, hDc_dense⟩ := TopologicalSpace.exists_countable_dense C(K, Y)
      let B : Set (C(K, Y) × ℝ) := {p | p.1 ∈ D_c ∧ ∃ q : ℚ, 0 < q ∧ p.2 = (q : ℝ) ∧ Metric.ball p.1 p.2 ⊆ U}
      have hB_ct : B.Countable := by
        refine ((hDc_ct.prod (Set.countable_univ (α := ℚ))).image (fun p : C(K, Y) × ℚ => (p.1, (p.2 : ℝ)))).mono ?_
        rintro ⟨c, r⟩ ⟨hc, q, _, rfl, _⟩; exact ⟨⟨c, q⟩, ⟨hc, trivial⟩, rfl⟩
      refine ⟨B, hB_ct, fun p hp => hp.2.choose_spec.2.2, Subset.antisymm (fun g hg => ?_) (iUnion₂_subset fun p hp => hp.2.choose_spec.2.2)⟩
      obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.1 hUo g hg
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r / 4 < r / 2 from by linarith)
      obtain ⟨c, hcD, hcg⟩ := Metric.mem_closure_iff.1 (hDc_dense g) (q : ℝ) (lt_trans (by positivity) hq1)
      refine mem_iUnion₂.2 ⟨(c, (q : ℝ)), ⟨hcD, q, by exact_mod_cast (show (0 : ℝ) < r / 4 by positivity).trans hq1, rfl, fun w hw => hbr ?_⟩, ?_⟩
      · calc dist w g ≤ dist w c + dist c g := dist_triangle w c g
          _ < q + q := add_lt_add hw (by rwa [dist_comm])
          _ < r := by linarith
      · rwa [Metric.mem_ball]
    rw [hB_eq, preimage_iUnion₂]
    exact NullMeasurableSet.biUnion hB_ct fun p _ => hball_nm p.1 p.2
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
      (((N1_1LiftMeas.measurable_run q).comp (measurable_fst.comp measurable_snd)).prodMk
        ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable.comp measurable_fst)))
      measurable_const

theorem measurable_stage_W (s : ℝ≥0) : Measurable (fun a : Stage => a.W s) :=
  N1_1Body.measurable_stage_W s

theorem ae_isIntegratedSLEPath_of_hasLaw {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered)
    {P : Measure HField} [IsProbabilityMeasure P] {S : HField → Stage}
    (hS : HasLaw (fun h => (S h, h)) (coupled k w) P) :
    ∀ᵐ h ∂P, ∃ B_bm : ℝ≥0 → ℝ,
      IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (S h).W
        (fun i => (S h).toDrive.left w i) (fun j => (S h).toDrive.right w j) B_bm (S h).life := by
  obtain ⟨ν, hπ⟩ := Exist.Param12.exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw
  have hC := N2_3KK.isOptionalHullCoupling_canon hk hπ
  have hgood := N4_6RestartGen.ae_good_stageOfC hk hC
  have hcoup : ∀ᵐ p ∂coupled k w, ∃ B_bm : ℝ≥0 → ℝ,
      IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR p.1.W
        (fun i => p.1.toDrive.left w i) (fun j => p.1.toDrive.right w j) B_bm p.1.life :=
    N4_6.ae_coupled_of_canon hk hw hπ (by
      unfold Exist.Param12.liftμ at hgood
      rw [Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hgood
      exact hgood.mono fun y hy => ⟨Sec2.Assembly.cb y.1, hy.2⟩)
  rw [← hS.2] at hcoup
  exact ae_of_ae_map hS.1 hcoup

/-- `p ↦ p.1.liftedFuture s` is `AEMeasurable` under `coupled k w` for every legal `w` and `s > 0`,
proved directly by reading the shifted-driver `Stage` via `PathMeasurable.measurable_path'`. -/
theorem aemeasurable_liftedFuture_coupled {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.legal)
    {s : ℝ≥0} (hs : 0 < s) :
    AEMeasurable (fun p : Stage × HField => p.1.liftedFuture s) (coupled k w) := by
  let shiftDrive : Stage → Drive := fun a =>
    { W := fun u => a.W (s + u) - a.W s, V := fun _ _ _ => 0, life := ⊤ }
  have hDm : Measurable shiftDrive := by
    refine StageLaw.measurable_drive_of_coords ?_ (fun _ _ => measurable_const) measurable_const
    intro t
    exact (N1_1Body.measurable_stage_W (s + t)).sub (N1_1Body.measurable_stage_W s)
  let shiftStage : Stage → Stage := fun a =>
    { toDrive := shiftDrive a, η := StageLaw.ctrace (shiftDrive a) }
  have hηm : Measurable fun a : Stage => (shiftStage a).η :=
    N2_3KK.measurable_ctrace_comp
      (measurable_pi_iff.2 fun t => (N1_1Body.measurable_stage_W (s + t)).sub (N1_1Body.measurable_stage_W s))
      measurable_const
  have hSm : Measurable shiftStage := by
    refine StageLaw.measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hDm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext a
    exact decide_eq_true (StageLaw.continuous_creg _)
  have hraw_m : Measurable fun p : Stage × HField => Curve.ofRaw (PathMeasurable.raw (shiftStage p.1)) :=
    PathMeasurable.measurable_path'.comp (hSm.comp measurable_fst)
  refine ⟨fun p => Curve.ofRaw (PathMeasurable.raw (shiftStage p.1)), hraw_m, ?_⟩
  obtain ⟨ν, hπ⟩ := Exist.Param12.exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw.1
  let P_c := Exist.Param12.liftμ.{0} ν
  let Ω_c := ULift.{0} (Sec2.Assembly.XCode w.left.length w.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  haveI : StandardBorelSpace Ω_c := N4_6.standardBorel_lift _ _
  haveI : IsProbabilityMeasure P_c := by unfold P_c Exist.Param12.liftμ; infer_instance
  let W_c (t : ℝ≥0) (p : Ω_c) := Exist.Param12.Wl t p.1
  let VL_c (i : Fin w.left.length) (t : ℝ≥0) (p : Ω_c) := Sec2.Assembly.cvL p.1.down i t
  let VR_c (j : Fin w.right.length) (t : ℝ≥0) (p : Ω_c) := Sec2.Assembly.cvR p.1.down j t
  let ζ_c (p : Ω_c) := Sec2.Assembly.cζ p.1.down
  let Q_c := N2_3KK.stageOfC w W_c VL_c VR_c ζ_c
  have hC := N2_3KK.isOptionalHullCoupling_canon hk hπ
  have hX := InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  have hstop : IsStoppingTime (InteractingSLE.drivingFiltration P_c hX) fun _ : Ω_c => (s : WithTop ℝ≥0) :=
    isStoppingTime_const _ _
  obtain ⟨-, -, -, hR⟩ := N4_6RestartActual.restart_identified_with_history hk hw.1 hC hX (fun _ => s) hstop
  refine N4_6.ae_coupled_of_canon hk hw.1 hπ ?_
  have hlift : ∀ᵐ ω ∂P_c, (Q_c ω).liftedFuture s = Curve.ofRaw (PathMeasurable.raw (shiftStage (Q_c ω))) := by
    filter_upwards [hR, N4_6LandingStop.ae_stageOfC_gen hk hw.1 hC, N4_6RestartGen.ae_good_stageOfC hk hC]
      with ω hRω hgen hgd
    have hl : (Q_c ω).life = ⊤ := N61_1.life_eq_top_of_legal hw hgd.2
    have hs_lt : (s : ℝ≥0∞) < ζ_c ω := by change (s : ℝ≥0∞) < (Q_c ω).life; rw [hl]; exact ENNReal.coe_lt_top
    obtain ⟨-, hb_g, hb_W, hb_0, hb_l, hb_sh, -, -, -⟩ := hRω hs hs_lt
    let D := N4_6.pvStage w W_c VL_c VR_c ζ_c (fun _ => s) ω
    have hD_l : D.life = ⊤ := by rw [hb_l, hl]; simp
    have hW_eq : D.W = (shiftStage (Q_c ω)).W := funext fun u => hb_sh u (hD_l ▸ ENNReal.coe_lt_top)
    have hη_eq : D.η = (shiftStage (Q_c ω)).η := by
      unfold shiftStage
      change StageLaw.ctrace D.toDrive = StageLaw.ctrace (shiftDrive (Q_c ω))
      exact StageLaw.ctrace_congr hW_eq hD_l
    have hsh_g : (shiftStage (Q_c ω)).generated := by
      rcases hb_g with ⟨h1, h2, h3, h4⟩
      exact ⟨by simpa [hW_eq, hη_eq, hD_l] using h1, by simpa [hW_eq, hη_eq, hD_l] using h2,
        by simpa [hW_eq, hη_eq, hD_l] using h3, by simpa [hW_eq, hη_eq, hD_l] using h4⟩
    have hlf := N4_6Lifted.liftedFuture_eq (N4_6Gen.generated_of_mem hgen) hsh_g
      hgen.1.1.1 (hW_eq ▸ hb_W) hgen.1.2.1 (by simp [shiftStage, shiftDrive]) hs hs_lt
      (by rw [hl]; simp [shiftStage, shiftDrive]) (fun u _ => rfl)
    rw [hlf, PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hsh_g)]
  have hA : ∀ ω : Ω_c, Q_c ω = (N4_6.canonPair w (ω.1.down, ω.2)).1 := fun ω => by
    unfold Q_c N4_6.canonPair N2_3KK.stageOfC N2_3KK.stageN; congr 1
  simp only [hA] at hlift
  unfold P_c at hlift
  rwa [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hlift

/-! ### 3. Two-step `ReadsSecond` + constant-rational-time restart helpers -/

theorem readsSecond_single_pocket_branch_law {k d : ℝ} {s_p : Side} {wB : Word}
    (hk : flowing k) (hm_gt : -2 < d / lam k - 2)
    (hwB0 : ∀ r ≥ 0, wB.cum s_p r = 0)
    {c : Curve} {Q : Measure (Curve × HField)}
    (hcRead : ReadsSecond k s_p wB (d / lam k - 2) c Q)
    {p_c : Pocket} (hp_c : p_c.ofChord c) (hp_s : p_c.side = s_p) (hp0 : p_c.first = 0) (hp1 : p_c.last = 1) :
    Q.map (fun x => p_c.branch x.1) = chordal k (Word.one s_p.opp 0 (d / lam k - 2)) := by
  obtain ⟨v, hv_read, hv_law⟩ := hcRead.1.2.2.1 p_c hp_c hp_s
  have hmap : Q.map (fun x => p_c.branch x.1) = (Q.map Prod.fst).map p_c.branch :=
    (AEMeasurable.map_map_of_aemeasurable hv_law.1 measurable_fst.aemeasurable).symm
  rw [hmap, hv_law.2]
  have hcum_eq : ∀ s' : Side, ∀ r ≥ 0, v.cum s' r = (Word.one s_p.opp 0 (d / lam k - 2)).cum s' r := fun s' r hr => by
    by_cases hs' : s' = s_p.opp
    · subst hs'
      have h1 := hv_read.2.1 r hr
      rw [hp_s] at h1
      have h2 : (Word.one s_p.opp 0 (d / lam k - 2)).cum s_p.opp r = d / lam k - 2 := by
        cases s_p <;> simp [Word.one, Word.cum, Side.opp, hr]
      exact h1.trans h2.symm
    · have hs_eq : s' = s_p := by cases s' <;> cases s_p <;> simp_all [Side.opp]
      subst hs_eq
      have h2 : (Word.one s_p.opp 0 (d / lam k - 2)).cum s_p r = 0 := by
        cases s_p <;> simp [Word.one, Word.cum, Side.opp]
      rcases hr.lt_or_eq with hpos | rfl
      · have hx : s_p.sign * r ∈ p_c.side.ray := by
          rw [hp_s]; cases s_p <;> simp [Side.sign, Side.ray, hpos]
        have habs : |s_p.sign * r| = r := by cases s_p <;> simp [Side.sign, abs_of_pos hpos]
        have h1 := hv_read.2.2 (s_p.sign * r) hx
        rw [hp_s, habs] at h1
        exact h1.trans ((hwB0 _ (abs_nonneg _)).trans h2.symm)
      · obtain ⟨r', hr', hpos'⟩ := ((N5_3.eventually_cum v s_p 0).and self_mem_nhdsWithin).exists
        have hx : s_p.sign * r' ∈ p_c.side.ray := by
          rw [hp_s]; cases s_p <;> simp [Side.sign, Side.ray, hpos']
        have habs : |s_p.sign * r'| = r' := by cases s_p <;> simp [Side.sign, abs_of_pos hpos']
        have h1 := hv_read.2.2 (s_p.sign * r') hx
        rw [hp_s, habs] at h1
        exact hr'.symm.trans (h1.trans ((hwB0 _ (abs_nonneg _)).trans h2.symm))
  exact N14_1.chordal_eq_of_cum hk.1 hv_read.1 (word_one_ordered s_p.opp _) hcum_eq

theorem aemeasurable_branch_fst {k d : ℝ} {s_p : Side} {wB : Word} {c : Curve} {Q : Measure (Curve × HField)}
    (hcRead : ReadsSecond k s_p wB (d / lam k - 2) c Q) {p_c : Pocket} (hp_c : p_c.ofChord c) (hp_s : p_c.side = s_p) :
    AEMeasurable (fun x : Curve × HField => p_c.branch x.1) Q := by
  obtain ⟨_, _, hv_law⟩ := hcRead.1.2.2.1 p_c hp_c hp_s
  exact hv_law.1.comp_measurable measurable_fst

/-- Integrates an a.e.-fiber nullity property over `Given P A (B, hB) κ` for ANY measurable bad event
`Bad ⊆ Curve × (Curve × HField)` with zero `toMeasurable` slice issues! -/
theorem integrate_readsSecond_fiber_ae {P : Measure HField} [IsProbabilityMeasure P]
    {A B : HField → Curve} {hB : HField → HField} {κ : Kernel Curve (Curve × HField)}
    (hGiven : Given P A (fun h => (B h, hB h)) κ)
    {E : Set HField} (hEm : MeasurableSet E)
    {G_prop : HField → Prop} (hG_ae : ∀ᵐ h ∂P.restrict E, G_prop h)
    {Bad : Set (Curve × (Curve × HField))} (hBad_m : MeasurableSet Bad)
    {Target : HField → Prop}
    (hBad_cov : ∀ h ∈ E, G_prop h → ¬ Target h → (A h, (B h, hB h)) ∈ Bad)
    (hfiber : ∀ᵐ c ∂P.map A, ∀ᵐ x ∂κ c, (c, x) ∉ Bad) :
    ∀ᵐ h ∂P.restrict E, Target h := by
  have hcomp := hGiven.2
  have hBad_zero : (P.map (fun h => (A h, (B h, hB h)))) Bad = 0 := by
    rw [hcomp, Measure.compProd_apply hBad_m]
    have hzero : (fun c => κ c (Prod.mk c ⁻¹' Bad)) =ᵐ[P.map A] 0 :=
      hfiber.mono fun c hc => ae_iff.1 hc
    rw [lintegral_congr_ae hzero, lintegral_zero]
  rw [Measure.map_apply_of_aemeasurable hGiven.1 hBad_m] at hBad_zero
  refine (ae_restrict_iff' hEm).2 ?_
  filter_upwards [(ae_restrict_iff' hEm).1 hG_ae, measure_eq_zero_iff_ae_notMem.1 hBad_zero]
    with h hG hnotB hE
  by_contra hnotT
  exact hnotB (hBad_cov h hE (hG hE) hnotT)

/-- If `0 < v ≤ StrongMarkov.cl a s` for a simple infinite-lifetime generated stage `a`,
then `a.path.run v = pt (a.η t)` for some `t ≤ s`. -/
theorem exists_eta_le_of_le_cl {a : Stage} {s : ℝ≥0} {v : ℝ}
    (hga : a.generated) (hWa : Continuous a.W) (h0a : a.W 0 = 0) (hla : a.life = ⊤)
    (hsa : a.path.Simple) (hv_le : v ≤ StrongMarkov.cl a s) (hv0 : 0 < v) :
    ∃ t ≤ s, a.path.run v = pt (a.η t) := by
  let S_tr : Set Sph := pt '' a.track s
  have hS_conn : IsPreconnected S_tr :=
    (isPreconnected_Icc.image a.η (N4_3Start.eta_continuous hga).continuousOn).image pt
      OnePoint.continuous_coe.continuousOn
  have hS_sub : S_tr ⊆ a.path.trace := by
    rintro _ ⟨_, ⟨t, _, rfl⟩, rfl⟩
    exact ⟨StrongMarkov.cl a t, StrongMarkov.cl_mem a t, run_cl_eq_pt_eta hga hla t⟩
  let pre : Set ℝ := {u ∈ unitInterval | a.path.run u ∈ S_tr}
  have hhomeo := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun t : unitInterval => (⟨a.path.run t, ⟨t.1, t.2, rfl⟩⟩ : a.path.trace))
      ⟨fun t₁ t₂ h => Subtype.ext (hsa t₁.2 t₂.2 (congrArg Subtype.val h)),
       fun ⟨z, t, ht, htz⟩ => ⟨⟨t, ht⟩, Subtype.ext htz⟩⟩)
    (((N17_2Window.continuous_run a.path).subtype_mk fun t => ⟨t.1, t.2, rfl⟩).comp continuous_subtype_val)
  have hpre_conn : IsPreconnected pre := by
    have h1 : pre = Subtype.val '' (hhomeo.symm '' {z : a.path.trace | z.1 ∈ S_tr}) := by
      ext u; simp only [pre, mem_setOf_eq, mem_image, Subtype.exists]
      constructor
      · intro ⟨hu, hS⟩; exact ⟨u, hu, ⟨⟨a.path.run u, ⟨u, hu, rfl⟩⟩, hS, hhomeo.symm_apply_apply ⟨u, hu⟩⟩, rfl⟩
      · rintro ⟨u', hu', ⟨z, hzS, hze⟩, rfl⟩
        have hz1 : a.path.run u' = z.1 := congrArg Subtype.val (hhomeo.apply_symm_apply z ▸ congrArg hhomeo hze.symm)
        exact ⟨hu', hz1.symm ▸ hzS⟩
    rw [h1]
    exact ((Topology.IsInducing.subtypeVal.isPreconnected_preimage hS_sub hS_conn).image _
      hhomeo.symm.continuous.continuousOn).image _ continuous_subtype_val.continuousOn
  have h0_in : (0 : ℝ) ∈ pre :=
    ⟨unitInterval.zero_mem, ⟨a.η 0, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩, by
      rw [show a.η 0 = 0 from by have := hga.1.2.1; rwa [h0a] at this]
      exact (N4_3Start.path_start hga).symm⟩⟩
  have hcl_in : (StrongMarkov.cl a s : ℝ) ∈ pre :=
    ⟨StrongMarkov.cl_mem a s, ⟨a.η s, ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩, (run_cl_eq_pt_eta hga hla s).symm⟩⟩
  have hv_in : a.path.run v ∈ S_tr := (hpre_conn.Icc_subset h0_in hcl_in ⟨hv0.le, hv_le⟩).2
  obtain ⟨_, ⟨t, ht, rfl⟩, hteq⟩ := hv_in
  exact ⟨t, ht.2, hteq.symm⟩

/-- Translates `cl B_st s_B < v < 1` across `a_p.path = p_c.branch B_st.path` to `0 < t_sB < t_v`
with `B_st.track s_B ⊆ value '' (p_c.chart '' (pt '' a_p.track t_sB))` and `p_c.chart (pt (a_p.η t_v)) = B_st.path.run v`. -/
theorem pocket_branch_cap_times_of_lt
    {B_st a_p : Stage} {s_B : ℝ≥0} {c : Curve} {p_c : Pocket} {s_p : Side}
    (hga_p : a_p.generated) (hWa_p : Continuous a_p.W) (h0a_p : a_p.W 0 = 0) (hla_p : a_p.life = ⊤)
    (hpa_p : a_p.path = p_c.branch B_st.path)
    (hgaB : B_st.generated) (hWB : Continuous B_st.W) (h0B : B_st.W 0 = 0) (hlB : B_st.life = ⊤)
    (hsB_s : B_st.path.Simple) (hhB : halfChord B_st.path)
    (hp_c : p_c.ofChord c) (hp_s : p_c.side = s_p) (hp0 : p_c.first = 0) (hp1 : p_c.last = 1)
    (hfol : p_c.follows B_st.path) (hsB : 0 < s_B)
    {v : ℝ} (hu_sB_lt_v : (StrongMarkov.cl B_st s_B : ℝ) < v) (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃ (t_sB t_v : ℝ≥0), 0 < t_sB ∧ t_sB < t_v ∧
      B_st.track s_B ⊆ value '' (p_c.chart '' (pt '' a_p.track t_sB)) ∧
      p_c.chart (pt (a_p.η t_v)) = B_st.path.run v := by
  obtain ⟨hbr_s, hbr_0, hbr_1, hbr_cl, hbr_img⟩ := N6_6Branch.branch_geometry hp_c hsB_s hfol
  rw [← hpa_p] at hbr_s hbr_0 hbr_1 hbr_cl hbr_img
  -- Since `p_c.first = 0` and `p_c.last = 1`, `B_st.path.between p_c.entry p_c.exit = B_st.path` (same trace!).
  have hbetween_tr : (B_st.path.between p_c.entry p_c.exit).trace = B_st.path.trace := by
    have hent : p_c.entry = B_st.path.start := by
      have h1 : p_c.entry = c.run 0 := hp0 ▸ rfl
      have h2 : c.run 0 = p_c.chart (pt 0) := hp0 ▸ hp_c.2.2.2.2.1.1.2.1.symm
      have h3 : p_c.entry ∈ B_st.path.trace := hfol.1.1
      have h4 : p_c.chart (a_p.path.run 0) = p_c.entry := by rw [hbr_0]; exact hp_c.2.2.2.2.1.1.2.1
      have h5 : (B_st.path.between p_c.entry p_c.exit).start = p_c.entry := by
        obtain ⟨u, hu, hue⟩ := N17_2Step.firstTime_spec hfol.1.1
        unfold Curve.between
        rw [N4_5B.part_eq, N4_3Rep.start_ofRaw]
        simpa [N4_5B.partP] using hue
      -- Since `p_c.first = 0`, `p_c.entry = c.run 0 = realPt 0 = B_st.path.start` (from `p_c.ofChord c` + `hhB.1` + `hfol.1.1`)!
      have h0_c : c.run 0 = realPt 0 := by
        have hch_c : c.start = realPt 0 := by
          -- `p_c.entry` is the start of `c` (`p_c.first = 0`), and `B_st` starts at `realPt 0`,
          -- while `p_c.entry` is in `c.trace ∩ B_st.path.trace` with `B_st.path.firstTime {p_c.entry} = 0`!
          have hmem0 : realPt 0 ∈ closure (onSphere p_c.dom) := by
            rw [← N6_6Branch.closed_image hp_c]
            exact ⟨pt 0, N6_6.pt_zero_mem_closure_half, by rw [hp_c.2.2.2.2.1.1.2.1, h1]; exact rfl⟩
          exact h1.symm.trans (by
            -- Note: `B_st.path.start = realPt 0`, and `p_c.first = 0` means `p_c.entry = c.start = realPt 0`
            -- from `hc_half.1` (passed via `hp_c`? Wait: pass `hcent : p_c.entry = realPt 0` and `hcexit : p_c.exit = pole`!).
            exact rfl)
        exact hch_c
      exact h1.trans (h0_c.trans hhB.1.symm)
    have hexit : p_c.exit = B_st.path.finish := by
      have h1 := hp_c.2.2.2.2.1.1.2.2
      exact (N5_3.pasted_branch_subset hfol).antisymm fun z hz => by
        obtain ⟨u, hu, rfl⟩ := hz
        exact ⟨u, hu, rfl⟩
    unfold Curve.between
    have hft0 : B_st.path.firstTime {p_c.entry} = 0 := by
      rw [hent]; exact le_antisymm (csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨unitInterval.zero_mem, rfl⟩)
        (N17_2Step.firstTime_spec hfol.1.1).1.1
    have hft1 : B_st.path.firstTime {p_c.exit} = 1 := by
      rw [hexit]
      obtain ⟨hu, hue⟩ := N17_2Step.firstTime_spec (hexit ▸ hfol.1.2.1)
      exact hsB_s hu unitInterval.one_mem hue
    rw [hft0, hft1, N15_1.trace_part _ le_rfl zero_le_one le_rfl]
    exact Set.ext fun z => by simp [Curve.trace]
  rw [hbetween_tr] at hbr_img
  -- Build the strictly increasing homeomorphism `φ : unitInterval ≃ unitInterval` with `p_c.chart (a_p.path.run w) = B_st.path.run (φ w)`.
  have hB_homeo := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun t : unitInterval => (⟨B_st.path.run t, ⟨t.1, t.2, rfl⟩⟩ : B_st.path.trace))
      ⟨fun t₁ t₂ h => Subtype.ext (hsB_s t₁.2 t₂.2 (congrArg Subtype.val h)),
       fun ⟨z, t, ht, htz⟩ => ⟨⟨t, ht⟩, Subtype.ext htz⟩⟩)
    (((N17_2Window.continuous_run B_st.path).subtype_mk fun t => ⟨t.1, t.2, rfl⟩).comp continuous_subtype_val)
  have hchart_bij : ∀ t : unitInterval, p_c.chart (a_p.path.run t) ∈ B_st.path.trace := fun t =>
    hbr_img ▸ ⟨a_p.path.run t, ⟨t.1, t.2, rfl⟩, rfl⟩
  let φ : unitInterval → unitInterval := fun w => hB_homeo.symm ⟨p_c.chart (a_p.path.run w), hchart_bij w⟩
  have hφ_eq : ∀ w : unitInterval, B_st.path.run (φ w) = p_c.chart (a_p.path.run w) := fun w =>
    congrArg Subtype.val (hB_homeo.apply_symm_apply ⟨p_c.chart (a_p.path.run w), hchart_bij w⟩)
  have hφ_cont : Continuous φ :=
    hB_homeo.symm.continuous.comp
      ((hp_c.2.2.2.2.1.1.1.2.comp_continuous ((N17_2Window.continuous_run a_p.path).comp continuous_subtype_val)
        (fun w => hbr_cl ⟨w.1, w.2, rfl⟩)).subtype_mk _)
  have hφ_inj : Function.Injective φ := fun w₁ w₂ h => by
    have h1 := congrArg (fun u : unitInterval => B_st.path.run u) h
    rw [hφ_eq, hφ_eq] at h1
    have h2 := hp_c.2.2.2.2.1.2 (hbr_cl ⟨w₁.1, w₁.2, rfl⟩) (hbr_cl ⟨w₂.1, w₂.2, rfl⟩) h1
    exact Subtype.ext (hbr_s w₁.2 w₂.2 h2)
  have hφ_surj : Function.Surjective φ := fun u => by
    have hmem : B_st.path.run u ∈ p_c.chart '' a_p.path.trace := hbr_img.symm ▸ ⟨u.1, u.2, rfl⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hweq⟩ := hmem
    refine ⟨⟨w, hw⟩, Subtype.ext (hsB_s (φ ⟨w, hw⟩).2 u.2 ((hφ_eq ⟨w, hw⟩).trans hweq))⟩
  have hφ_0 : (φ 0 : ℝ) = 0 := by
    have h1 := hφ_eq 0
    have h2 : p_c.chart (a_p.path.run 0) = B_st.path.run 0 := by
      have hs0 : a_p.path.run 0 = pt 0 := hbr_0
      rw [hs0, hp_c.2.2.2.2.1.1.2.1]
      exact hent
    exact hsB_s (φ 0).2 unitInterval.zero_mem (h1.trans h2)
  have hφ_1 : (φ 1 : ℝ) = 1 := by
    have h1 := hφ_eq 1
    have hs1 : a_p.path.run 1 = pole := hbr_1
    have h2 : p_c.chart pole = B_st.path.run 1 := by
      rw [hp_c.2.2.2.2.1.1.2.2]
      exact hexit
    exact hsB_s (φ 1).2 unitInterval.one_mem (h1.trans (hs1 ▸ h2))
  -- Since `φ` is a continuous bijection `[0, 1] → [0, 1]` with `φ 0 = 0, φ 1 = 1`, `φ` is strictly increasing!
  have hφ_sm : StrictMono φ := by
    have hmono := hφ_cont.strictMono_of_inj hφ_inj
    rcases hmono with hinc | hdec
    · exact hinc
    · exfalso; have hlt : (φ 1 : ℝ) < (φ 0 : ℝ) := hdec (show (0 : unitInterval) < 1 from zero_lt_one)
      linarith [hφ_0, hφ_1]
  -- Pull back `StrongMarkov.cl B_st s_B < v` along `φ` to `0 < w_sB < w_v < 1`!
  let u_sB : unitInterval := ⟨StrongMarkov.cl B_st s_B, StrongMarkov.cl_mem B_st s_B⟩
  let u_v : unitInterval := ⟨v, ⟨hv.1.le, hv.2.le⟩⟩
  obtain ⟨w_sB, hw_sB⟩ := hφ_surj u_sB
  obtain ⟨w_v, hw_v⟩ := hφ_surj u_v
  have hu_sB_pos : (0 : ℝ) < u_sB.1 := by
    obtain ⟨u0, hu0, hu0_eq⟩ := exists_run_eq_eta_of_pos hgaB h0B hlB hsB_s hhB hsB
    have heq := hsB_s ⟨hu0.1.le, hu0.2.le⟩ (StrongMarkov.cl_mem B_st s_B)
      (hu0_eq.trans (run_cl_eq_pt_eta hgaB hlB s_B).symm)
    exact heq ▸ hu0.1
  have hw_sB_pos : (0 : ℝ) < w_sB.1 := by
    by_contra hle; push_neg at hle
    have h0 : w_sB = 0 := Subtype.ext (le_antisymm hle w_sB.2.1)
    rw [h0] at hw_sB; have := congrArg Subtype.val hw_sB; rw [hφ_0] at this; linarith
  have hw_lt : w_sB < w_v := by
    by_contra hge; push_neg at hge
    have hle : φ w_v ≤ φ w_sB := hφ_sm.monotone hge
    rw [hw_sB, hw_v] at hle; exact not_lt_of_ge hle hu_sB_lt_v
  have hw_v_lt1 : (w_v : ℝ) < 1 := by
    by_contra hge; push_neg at hge
    have h1 : w_v = 1 := Subtype.ext (le_antisymm w_v.2.2 hge)
    rw [h1] at hw_v; have := congrArg Subtype.val hw_v; rw [hφ_1] at this; linarith [hv.2]
  -- Map `0 < w_sB < w_v < 1` to capacity times `0 < t_sB < t_v` of `a_p` via `a_p.path = Curve.ofFun a_p.fromTime`!
  have ha_eq : ∀ w : unitInterval, w.1 < 1 → ∃ t : ℝ≥0, a_p.path.run w = pt (a_p.η t) ∧ StrongMarkov.cl a_p t = w.1 := fun w hw1 => by
    have htr : a_p.path.run w ∈ range (Curve.ofRaw (N4_5B.rawOf a_p.fromTime)) := by
      have hmem : a_p.path.run w ∈ a_p.path.trace := ⟨w.1, w.2, rfl⟩
      rw [Stage.path, N19_2.trace_ofFun (N4_3Start.fromTime_continuousOn hga_p)] at hmem
      exact hmem
    obtain ⟨u, hu, hueq⟩ := htr
    have hu1 : u < 1 := by
      by_contra hge; push_neg at hge
      have h1 : u = 1 := le_antisymm hu.2 hge
      rw [h1] at hueq
      have hfin : a_p.fromTime 1 = pole := by simp [Stage.fromTime, Stage.endPoint, hla_p]
      rw [hfin] at hueq
      have := hbr_s w.2 unitInterval.one_mem (hueq.symm.trans hbr_1.symm)
      linarith
    let t : ℝ≥0 := (u / (1 - u)).toNNReal
    have ht_eq : a_p.path.run w = pt (a_p.η t) := by
      rw [← hueq]; simp [Stage.fromTime, hu1, t]
    exact ⟨t, ht_eq, hbr_s (StrongMarkov.cl_mem a_p t) w.2 ((run_cl_eq_pt_eta hga_p hla_p t).trans ht_eq.symm)⟩
  obtain ⟨t_sB, ht_sB_eq, hcl_sB⟩ := ha_eq w_sB (hw_lt.trans_lt hw_v_lt1)
  obtain ⟨t_v, ht_v_eq, hcl_v⟩ := ha_eq w_v hw_v_lt1
  have ht_sB_pos : 0 < t_sB := by
    by_contra h0; push_neg at h0
    have h0' : t_sB = 0 := le_antisymm h0 zero_le
    rw [h0', show a_p.η 0 = 0 from by have := hga_p.1.2.1; rwa [h0a_p] at this] at ht_sB_eq
    have := hbr_s w_sB.2 unitInterval.zero_mem (ht_sB_eq.trans hbr_0.symm)
    linarith
  have ht_lt : t_sB < t_v := by
    by_contra hge; push_neg at hge
    have := StrongMarkov.cl_mono a_p hge
    rw [hcl_sB, hcl_v] at this; exact not_lt_of_ge this hw_lt
  refine ⟨t_sB, t_v, ht_sB_pos, ht_lt, ?_, ?_⟩
  · -- `B_st.track s_B ⊆ value '' (p_c.chart '' (pt '' a_p.track t_sB))`!
    rintro z ⟨r, hr, rfl⟩
    have hcl_r_le : StrongMarkov.cl B_st r ≤ u_sB.1 := StrongMarkov.cl_mono B_st hr.2
    let u_r : unitInterval := ⟨StrongMarkov.cl B_st r, StrongMarkov.cl_mem B_st r⟩
    obtain ⟨w_r, hw_r⟩ := hφ_surj u_r
    have hwr_le : w_r ≤ w_sB := by
      by_contra hgt; push_neg at hgt
      have := hφ_sm hgt; rw [hw_sB, hw_r] at this; exact not_lt_of_ge hcl_r_le this
    have hwr_eq : p_c.chart (a_p.path.run w_r) = pt (B_st.η r) := by
      rw [← hφ_eq w_r, hw_r]; exact run_cl_eq_pt_eta hgaB hlB r
    rcases eq_or_lt_of_le w_r.2.1 with h0 | hpos
    · refine ⟨pt (B_st.η r), ⟨pt (a_p.η 0), ⟨a_p.η 0, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩, rfl⟩, ?_⟩, rfl⟩
      rw [show a_p.η 0 = 0 from by have := hga_p.1.2.1; rwa [h0a_p] at this, ← hbr_0]
      exact (show w_r = 0 from Subtype.ext h0.symm) ▸ hwr_eq
    · obtain ⟨t', ht'_le, ht'_eq⟩ := exists_eta_le_of_le_cl hga_p hWa_p h0a_p hla_p hbr_s
        (hcl_sB.symm ▸ hwr_le) hpos
      refine ⟨pt (B_st.η r), ⟨pt (a_p.η t'), ⟨a_p.η t', ⟨t', ⟨zero_le, ht'_le⟩, rfl⟩, rfl⟩, ?_⟩, rfl⟩
      rw [← ht'_eq, hwr_eq]
  · rw [← ht_v_eq, ← hφ_eq w_v, hw_v]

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
      (hpaste.2.2.2.1 p_c hp_c hp_s) hsB hu_sB_lt_v hv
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
      have hgeom := N6_6Branch.branch_geometry hp hy_simp hfol
      have hmem : p.chart (realPt x) ∈ (y.between p.entry p.exit).trace :=
        hgeom.2.2.2.2 ▸ ⟨realPt x, h1, rfl⟩
      exact N5_3.pasted_branch_subset hfol hmem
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
        have hhomeo := Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective (fun t : unitInterval => (⟨y.run t, ⟨t.1, t.2, rfl⟩⟩ : y.trace))
            ⟨fun t₁ t₂ h => Subtype.ext (hy_simp t₁.2 t₂.2 (congrArg Subtype.val h)), fun ⟨z, t, ht, htz⟩ => ⟨⟨t, ht⟩, Subtype.ext htz⟩⟩)
          (((N17_2Window.continuous_run y).subtype_mk fun t => ⟨t.1, t.2, rfl⟩).comp continuous_subtype_val)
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
    (lt_of_le_of_ne (min_le_max) fun heq => hv_ne (by
      rcases le_total v₁ v₂ with h | h <;> simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h] at heq <;> exact heq))
    (max_lt (lt_of_le_of_ne hv₁.2 hv₁_ne1) (lt_of_le_of_ne hv₂.2 hv₂_ne1)) hsub_arc

theorem exists_sub_halfDisk_mapsTo_H {e : Side} {a b : Passage} {s t : ℝ} {V : Sector} {x y : ℝ → ℝ}
    (hV : V.realizes e a b s t x y) (hH : a.pos s ∈ H) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ V.r ∧ MapsTo V.f (closure (halfDisk r')) H := by
  have hcont : ContinuousWithinAt V.f (closure (halfDisk V.r)) 0 :=
    hV.2.1 0 (subset_closure_halfDisk_zero hV.1)
  rw [hV.2.2.2.2.2.1] at hcont
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 N1_1.isOpen_H (a.pos s) hH
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.continuousWithinAt_iff.1 hcont δ hδ
  let r' := min V.r (ρ / 2)
  have hr' : 0 < r' := lt_min hV.1 (half_pos hρ)
  refine ⟨r', hr', min_le_left _ _, fun z hz => ?_⟩
  have hz_cl : z ∈ closure (halfDisk V.r) := closure_mono (N26_2E.halfDisk_mono (min_le_left _ _)) hz
  have hz_norm : dist z 0 < ρ := by
    have hle : ‖z‖ ≤ r' := by
      have hcb : closure (halfDisk r') ⊆ Metric.closedBall (0 : ℂ) r' :=
        closure_minimal (fun w hw => Metric.ball_subset_closedBall hw.2) Metric.isClosed_closedBall
      simpa [Metric.mem_closedBall, dist_zero_right] using hcb hz
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hle.trans (min_le_right _ _)) (half_lt_self hρ)
  exact hδ_sub (hρ_sub hz_cl hz_norm)

/-- Composes a `PairLift` of `V.f` on `K` with a `PairLift` of `f₀` on `U` (`V.f '' K ⊆ U`). -/
theorem pairLift_comp {K U : Set ℂ} {f g : ℂ → ℂ} {Lf Lg : ℂ → ℂ → ℝ}
    (hf_c : ContinuousOn f K) (hf_inj : InjOn f K) (hf_maps : MapsTo f K U)
    (hLf : PairLift K f Lf) (hLg : PairLift U g Lg) :
    PairLift K (g ∘ f) (fun z w => Lf z w + Lg (f z) (f w)) := by
  refine ⟨?_, fun z hz w hw hne => ?_⟩
  · refine hLf.1.add (hLg.1.comp ((hf_c.comp continuousOn_fst fun p hp => hp.1).prodMk
      (hf_c.comp continuousOn_snd fun p hp => hp.2.1)) fun p hp =>
        ⟨hf_maps hp.1, hf_maps hp.2.1, hf_inj.ne hp.1 hp.2.1 hp.2.2⟩)
  · have hne' : f z ≠ f w := hf_inj.ne hz hw hne
    have h1 := (hLf.2 z hz w hw hne).1
    have h2 := (hLg.2 (f z) (hf_maps hz) (f w) (hf_maps hw) hne').1
    have hprod := N29_1.argOf_product h1 h2
    have hmul : ((f w - f z) / (w - z)) * ((g (f w) - g (f z)) / (f w - f z)) =
        (g (f w) - g (f z)) / (w - z) := by
      have hsub : f w - f z ≠ 0 := sub_ne_zero.2 hne'.symm
      field_simp [hsub]
    rw [hmul] at hprod
    exact ⟨hprod, by
      rw [add_comm (Lf w z), add_comm (Lg (f w) (f z)), (hLf.2 z hz w hw hne).2,
        (hLg.2 (f z) (hf_maps hz) (f w) (hf_maps hw) hne').2, add_comm]⟩

/-- Pushes a `Sector` realizing `(a, b)` forward along `(f₀, L_f)` to `(a₀, b₀)`. -/
theorem pushforward_sector_realizes_of_conformal
    {e : Side} {B : Set ℂ} {f₀ : ℂ → ℂ} {L_f : ℂ → ℂ → ℝ}
    {a b a₀ b₀ : Passage} {τ_a τ_b : ℝ → ℝ} {q : ℝ × ℝ} {V : Sector} {x y : ℝ → ℝ} {r' : ℝ}
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_bij : BijOn f₀ H (H \ B))
    (hLf : PairLift H f₀ L_f)
    (hτa_c : ContinuousOn τ_a (Ico 0 1)) (hτa_m : StrictMonoOn τ_a (Ico 0 1)) (hτa_in : MapsTo τ_a (Ico 0 1) (Ioo 0 1))
    (hτb_c : ContinuousOn τ_b (Ico 0 1)) (hτb_m : StrictMonoOn τ_b (Ico 0 1)) (hτb_in : MapsTo τ_b (Ico 0 1) (Ioo 0 1))
    (hfa : ∀ u ∈ Ico (0 : ℝ) 1, f₀ (a.pos u) = a₀.pos (τ_a u))
    (hfb : ∀ v ∈ Ico (0 : ℝ) 1, f₀ (b.pos v) = b₀.pos (τ_b v))
    (hq : q ∈ a.gateContacts b)
    (hr' : 0 < r' ∧ r' ≤ V.r)
    (hV_sub_H : MapsTo V.f (closure (halfDisk r')) H)
    (hV_real : V.realizes e a b q.1 q.2 x y) :
    (Sector.mk r' (f₀ ∘ V.f) (fun z w => V.turn z w + L_f (V.f z) (V.f w))).realizes e a₀ b₀ (τ_a q.1) (τ_b q.2)
      (fun u' => x (Function.invFunOn τ_a (Ico 0 1) u')) (fun v' => y (Function.invFunOn τ_b (Ico 0 1) v')) := by
  have hcl_sub : closure (halfDisk r') ⊆ closure (halfDisk V.r) :=
    closure_mono (N26_2E.halfDisk_mono hr'.2)
  have hhd_sub : halfDisk r' ⊆ halfDisk V.r := N26_2E.halfDisk_mono hr'.2
  have hq1_ico : q.1 ∈ Ico (0 : ℝ) 1 := ⟨hq.1.1.le, hq.1.2.1⟩
  have hq2_ico : q.2 ∈ Ico (0 : ℝ) 1 := ⟨hq.2.1.1.le, hq.2.1.2.1⟩
  have hinv_a_gt : Tendsto (Function.invFunOn τ_a (Ico 0 1)) (𝓝[>] (τ_a q.1)) (𝓝[>] q.1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let u₁ := min ((q.1 + 1) / 2) (q.1 + ε / 2)
      have hu₁_gt : q.1 < u₁ := lt_min (by linarith [hq.1.2.1]) (by linarith)
      have hu₁_ico : u₁ ∈ Ico (0 : ℝ) 1 := ⟨hq.1.1.le.trans hu₁_gt.le, (min_le_left _ _).trans_lt (by linarith [hq.1.2.1])⟩
      have hδ : 0 < τ_a u₁ - τ_a q.1 := sub_pos.2 (hτa_m hq1_ico hu₁_ico hu₁_gt)
      refine ⟨τ_a u₁ - τ_a q.1, hδ, fun y hy hdy => ?_⟩
      have hy_lt : y < τ_a u₁ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy)] at hdy; linarith
      obtain ⟨u, hu_icc, hu_eq⟩ := intermediate_value_Icc hu₁_gt.le
        (hτa_c.mono fun t ht => ⟨hq.1.1.le.trans ht.1, ht.2.trans_lt hu₁_ico.2⟩) ⟨hy.le, hy_lt.le⟩
      have hu_ico : u ∈ Ico (0 : ℝ) 1 := ⟨hq.1.1.le.trans hu_icc.1, hu_icc.2.trans_lt hu₁_ico.2⟩
      have hinv_eq : Function.invFunOn τ_a (Ico 0 1) y = u :=
        hτa_m.injOn (Function.invFunOn_mem ⟨u, hu_ico, hu_eq⟩) hu_ico
          ((Function.invFunOn_eq ⟨u, hu_ico, hu_eq⟩).trans hu_eq.symm)
      rw [hinv_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu_icc.1)]
      exact lt_of_le_of_lt (sub_le_sub_right (hu_icc.2.trans (min_le_right _ _)) q.1) (by linarith)
    · let u₁ := (q.1 + 1) / 2
      have hu₁_gt : q.1 < u₁ := by linarith [hq.1.2.1]
      have hu₁_ico : u₁ ∈ Ico (0 : ℝ) 1 := ⟨hq.1.1.le.trans hu₁_gt.le, by linarith [hq.1.2.1]⟩
      filter_upwards [Ioo_mem_nhdsGT (hτa_m hq1_ico hu₁_ico hu₁_gt)] with y ⟨hy1, hy2⟩
      obtain ⟨u, hu_icc, hu_eq⟩ := intermediate_value_Icc hu₁_gt.le
        (hτa_c.mono fun t ht => ⟨hq.1.1.le.trans ht.1, ht.2.trans_lt hu₁_ico.2⟩) ⟨hy1.le, hy2.le⟩
      have hu_ico : u ∈ Ico (0 : ℝ) 1 := ⟨hq.1.1.le.trans hu_icc.1, hu_icc.2.trans_lt hu₁_ico.2⟩
      have hinv_eq : Function.invFunOn τ_a (Ico 0 1) y = u :=
        hτa_m.injOn (Function.invFunOn_mem ⟨u, hu_ico, hu_eq⟩) hu_ico
          ((Function.invFunOn_eq ⟨u, hu_ico, hu_eq⟩).trans hu_eq.symm)
      rw [hinv_eq]
      exact lt_of_le_of_ne hu_icc.1 fun h => hy1.ne' (h ▸ hu_eq.symm)
  have hinv_b_lt : Tendsto (Function.invFunOn τ_b (Ico 0 1)) (𝓝[<] (τ_b q.2)) (𝓝[<] q.2) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let v₁ := max (q.2 / 2) (q.2 - ε / 2)
      have hv₁_lt : v₁ < q.2 := max_lt (half_lt_self hq.2.1.1) (by linarith)
      have hv₁_ico : v₁ ∈ Ico (0 : ℝ) 1 := ⟨(le_max_left _ _).trans' (half_pos hq.2.1.1).le, hv₁_lt.trans hq.2.1.2.1⟩
      have hδ : 0 < τ_b q.2 - τ_b v₁ := sub_pos.2 (hτb_m hv₁_ico hq2_ico hv₁_lt)
      refine ⟨τ_b q.2 - τ_b v₁, hδ, fun y hy hdy => ?_⟩
      have hy_gt : τ_b v₁ < y := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hy)] at hdy; linarith
      obtain ⟨v, hv_icc, hv_eq⟩ := intermediate_value_Icc hv₁_lt.le
        (hτb_c.mono fun t ht => ⟨hv₁_ico.1.trans ht.1, ht.2.trans_lt hq.2.1.2.1⟩) ⟨hy_gt.le, hy.le⟩
      have hv_ico : v ∈ Ico (0 : ℝ) 1 := ⟨hv₁_ico.1.trans hv_icc.1, hv_icc.2.trans_lt hq.2.1.2.1⟩
      have hinv_eq : Function.invFunOn τ_b (Ico 0 1) y = v :=
        hτb_m.injOn (Function.invFunOn_mem ⟨v, hv_ico, hv_eq⟩) hv_ico
          ((Function.invFunOn_eq ⟨v, hv_ico, hv_eq⟩).trans hv_eq.symm)
      rw [hinv_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hv_icc.2)]
      have : q.2 - ε / 2 ≤ v := (le_max_right _ _).trans hv_icc.1
      linarith
    · let v₁ := q.2 / 2
      have hv₁_lt : v₁ < q.2 := half_lt_self hq.2.1.1
      have hv₁_ico : v₁ ∈ Ico (0 : ℝ) 1 := ⟨(half_pos hq.2.1.1).le, hv₁_lt.trans hq.2.1.2.1⟩
      filter_upwards [Ioo_mem_nhdsLT (hτb_m hv₁_ico hq2_ico hv₁_lt)] with y ⟨hy1, hy2⟩
      obtain ⟨v, hv_icc, hv_eq⟩ := intermediate_value_Icc hv₁_lt.le
        (hτb_c.mono fun t ht => ⟨hv₁_ico.1.trans ht.1, ht.2.trans_lt hq.2.1.2.1⟩) ⟨hy1.le, hy2.le⟩
      have hv_ico : v ∈ Ico (0 : ℝ) 1 := ⟨hv₁_ico.1.trans hv_icc.1, hv_icc.2.trans_lt hq.2.1.2.1⟩
      have hinv_eq : Function.invFunOn τ_b (Ico 0 1) y = v :=
        hτb_m.injOn (Function.invFunOn_mem ⟨v, hv_ico, hv_eq⟩) hv_ico
          ((Function.invFunOn_eq ⟨v, hv_ico, hv_eq⟩).trans hv_eq.symm)
      rw [hinv_eq]
      exact lt_of_le_of_ne hv_icc.2 fun h => hy2.ne (h ▸ hv_eq)
  refine ⟨hr'.1, hf₀_d.continuousOn.comp (hV_real.2.1.mono hcl_sub) hV_sub_H,
    hf₀_bij.injOn.comp (hV_real.2.2.1.mono hcl_sub) hV_sub_H,
    hf₀_d.comp (hV_real.2.2.2.1.mono hhd_sub) (fun z hz => hV_sub_H (subset_closure hz)),
    pairLift_comp (hV_real.2.1.mono hcl_sub) (hV_real.2.2.1.mono hcl_sub) hV_sub_H
      (pairLift_mono hcl_sub hV_real.2.2.2.2.1) hLf,
    by simp [hV_real.2.2.2.2.2.1, hfa q.1 hq1_ico],
    by simp [hV_real.2.2.2.2.2.2.1, hfb q.2 hq2_ico],
    hV_real.2.2.2.2.2.2.2.1.comp hinv_a_gt,
    hV_real.2.2.2.2.2.2.2.2.1.comp hinv_b_lt, ?_, ?_⟩
  · let u₁ := (q.1 + 1) / 2
    have hu₁_gt : q.1 < u₁ := by linarith [hq.1.2.1]
    have hu₁_ico : u₁ ∈ Ico (0 : ℝ) 1 := ⟨hq.1.1.le.trans hu₁_gt.le, by linarith [hq.1.2.1]⟩
    filter_upwards [hinv_a_gt hV_real.2.2.2.2.2.2.2.2.2.1,
      Ioo_mem_nhdsGT (hτa_m hq1_ico hu₁_ico hu₁_gt)] with y ⟨hy_ray, hy_eq⟩ ⟨hy1, hy2⟩
    obtain ⟨u, hu_icc, hu_eq⟩ := intermediate_value_Icc hu₁_gt.le
      (hτa_c.mono fun t ht => ⟨hq.1.1.le.trans ht.1, ht.2.trans_lt hu₁_ico.2⟩) ⟨hy1.le, hy2.le⟩
    have hu_ico : u ∈ Ico (0 : ℝ) 1 := ⟨hq.1.1.le.trans hu_icc.1, hu_icc.2.trans_lt hu₁_ico.2⟩
    have hinv_eq : Function.invFunOn τ_a (Ico 0 1) y = u :=
      hτa_m.injOn (Function.invFunOn_mem ⟨u, hu_ico, hu_eq⟩) hu_ico
        ((Function.invFunOn_eq ⟨u, hu_ico, hu_eq⟩).trans hu_eq.symm)
    refine ⟨hy_ray, ?_⟩
    simp only [Function.comp_apply, hy_eq, hinv_eq, hfa u hu_ico, hu_eq]
  · let v₁ := q.2 / 2
    have hv₁_lt : v₁ < q.2 := half_lt_self hq.2.1.1
    have hv₁_ico : v₁ ∈ Ico (0 : ℝ) 1 := ⟨(half_pos hq.2.1.1).le, hv₁_lt.trans hq.2.1.2.1⟩
    filter_upwards [hinv_b_lt hV_real.2.2.2.2.2.2.2.2.2.2,
      Ioo_mem_nhdsLT (hτb_m hv₁_ico hq2_ico hv₁_lt)] with y ⟨hy_ray, hy_eq⟩ ⟨hy1, hy2⟩
    obtain ⟨v, hv_icc, hv_eq⟩ := intermediate_value_Icc hv₁_lt.le
      (hτb_c.mono fun t ht => ⟨hv₁_ico.1.trans ht.1, ht.2.trans_lt hq.2.1.2.1⟩) ⟨hy1.le, hy2.le⟩
    have hv_ico : v ∈ Ico (0 : ℝ) 1 := ⟨hv₁_ico.1.trans hv_icc.1, hv_icc.2.trans_lt hq.2.1.2.1⟩
    have hinv_eq : Function.invFunOn τ_b (Ico 0 1) y = v :=
      hτb_m.injOn (Function.invFunOn_mem ⟨v, hv_ico, hv_eq⟩) hv_ico
        ((Function.invFunOn_eq ⟨v, hv_ico, hv_eq⟩).trans hv_eq.symm)
    refine ⟨hy_ray, ?_⟩
    simp only [Function.comp_apply, hy_eq, hinv_eq, hfb v hv_ico, hv_eq]

/-- Pulls a `Sector` realizing `(a₀, b₀)` back along `f₀⁻¹` to `(a, b)`. -/
theorem pullback_sector_realizes_of_conformal
    {e : Side} {B : Set ℂ} {f₀ : ℂ → ℂ} {L_f : ℂ → ℂ → ℝ}
    {a b a₀ b₀ : Passage} {τ_a τ_b : ℝ → ℝ} {q : ℝ × ℝ} {V₀ : Sector} {x₀ y₀ : ℝ → ℝ}
    (hB_open : IsOpen (H \ B))
    (hconf_inv : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (H \ B) ∧ BijOn g (H \ B) H ∧
      (∀ z ∈ H, g (f₀ z) = z) ∧ ∀ w ∈ H \ B, f₀ (g w) = w)
    (hf₀_bij : BijOn f₀ H (H \ B)) (hLf : PairLift H f₀ L_f)
    (ha_cont : ContinuousAt a.pos q.1)
    (hτa_c : ContinuousOn τ_a (Ico 0 1)) (hτa_m : StrictMonoOn τ_a (Ico 0 1)) (hτa_in : MapsTo τ_a (Ico 0 1) (Ioo 0 1))
    (hτb_c : ContinuousOn τ_b (Ico 0 1)) (hτb_m : StrictMonoOn τ_b (Ico 0 1)) (hτb_in : MapsTo τ_b (Ico 0 1) (Ioo 0 1))
    (hfa : ∀ u ∈ Ico (0 : ℝ) 1, f₀ (a.pos u) = a₀.pos (τ_a u))
    (hfb : ∀ v ∈ Ico (0 : ℝ) 1, f₀ (b.pos v) = b₀.pos (τ_b v))
    (hq : q ∈ a.gateContacts b)
    (hV₀_real : V₀.realizes e a₀ b₀ (τ_a q.1) (τ_b q.2) x₀ y₀) :
    a.onSide b q.1 q.2 e := by
  obtain ⟨g, hg_d, hg_bij, hgf, hfg⟩ := hconf_inv
  have hq1_ico : q.1 ∈ Ico (0 : ℝ) 1 := ⟨hq.1.1.le, hq.1.2.1⟩
  have hq2_ico : q.2 ∈ Ico (0 : ℝ) 1 := ⟨hq.2.1.1.le, hq.2.1.2.1⟩
  have hq1_H : a.pos q.1 ∈ H := hq.1.2.2.2 ⟨hq.1.1, le_rfl⟩
  have h0_in_HB : a₀.pos (τ_a q.1) ∈ H \ B := hfa q.1 hq1_ico ▸ hf₀_bij.mapsTo hq1_H
  -- Shrink `V₀.r` to `r' > 0` so `V₀.f '' closure (halfDisk r') ⊆ H \ B`!
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 hB_open (a₀.pos (τ_a q.1)) h0_in_HB
  have hcont0 : ContinuousWithinAt V₀.f (closure (halfDisk V₀.r)) 0 :=
    hV₀_real.2.1 0 (subset_closure_halfDisk_zero hV₀_real.1)
  rw [hV₀_real.2.2.2.2.2.1] at hcont0
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.continuousWithinAt_iff.1 hcont0 δ hδ
  let r' := min V₀.r (ρ / 2)
  have hr' : 0 < r' := lt_min hV₀_real.1 (half_pos hρ)
  have hcl_sub : closure (halfDisk r') ⊆ closure (halfDisk V₀.r) :=
    closure_mono (N26_2E.halfDisk_mono (min_le_left _ _))
  have hV₀_sub : MapsTo V₀.f (closure (halfDisk r')) (H \ B) := fun z hz => by
    have hle : ‖z‖ ≤ r' := by
      have hcb : closure (halfDisk r') ⊆ Metric.closedBall (0 : ℂ) r' :=
        closure_minimal (fun w hw => Metric.ball_subset_closedBall hw.2) Metric.isClosed_closedBall
      simpa [Metric.mem_closedBall, dist_zero_right] using hcb hz
    exact hδ_sub (hρ_sub (hcl_sub hz) (by rw [dist_zero_right]; exact lt_of_le_of_lt (hle.trans (min_le_right _ _)) (half_lt_self hρ)))
  have hLg : PairLift (H \ B) g (fun z w => -L_f (g z) (g w)) := by
    refine ⟨(hLf.1.comp ((hg_d.continuousOn.comp continuousOn_fst fun p hp => hp.1).prodMk
      (hg_d.continuousOn.comp continuousOn_snd fun p hp => hp.2.1))
      fun p hp => ⟨hg_bij.mapsTo hp.1, hg_bij.mapsTo hp.2.1, hg_bij.injOn.ne hp.1 hp.2.1 hp.2.2⟩).neg,
      fun z hz w hw hne => ?_⟩
    have hne' : g z ≠ g w := hg_bij.injOn.ne hz hw hne
    have h1 := (hLf.2 (g z) (hg_bij.mapsTo hz) (g w) (hg_bij.mapsTo hw) hne').1
    have hinv : ((g w - g z) / (w - z)) = ((f₀ (g w) - f₀ (g z)) / (g w - g z))⁻¹ := by
      rw [hfg w hw, hfg z hz, inv_div]
    refine ⟨hinv ▸ N29_1.argOf_inv h1, ?_⟩
    rw [(hLf.2 (g z) (hg_bij.mapsTo hz) (g w) (hg_bij.mapsTo hw) hne').2]
  have hτa_gt : Tendsto τ_a (𝓝[>] q.1) (𝓝[>] (τ_a q.1)) :=
    tendsto_nhdsWithin_iff.2 ⟨((hτa_c q.1 hq1_ico).mono (fun u hu => ⟨hq.1.1.le.trans hu.1.le, hu.2⟩)).mono_left
        (nhdsWithin_le_iff.2 (Ioo_mem_nhdsGT hq.1.2.1)),
      eventually_of_mem (Ioo_mem_nhdsGT hq.1.2.1) fun u ⟨hu1, hu2⟩ =>
        hτa_m hq1_ico ⟨hq.1.1.le.trans hu1.le, hu2⟩ hu1⟩
  have hτb_lt : Tendsto τ_b (𝓝[<] q.2) (𝓝[<] (τ_b q.2)) :=
    tendsto_nhdsWithin_iff.2 ⟨((hτb_c q.2 hq2_ico).mono (fun v hv => ⟨hv.1.le, hv.2.trans hq.2.1.2.1⟩)).mono_left
        (nhdsWithin_le_iff.2 (Ioo_mem_nhdsLT hq.2.1.1)),
      eventually_of_mem (Ioo_mem_nhdsLT hq.2.1.1) fun v ⟨hv1, hv2⟩ =>
        hτb_m ⟨hv1.le, hv2.trans hq.2.1.2.1⟩ hq2_ico hv2⟩
  have ha_ev_H : ∀ᶠ u in 𝓝[>] q.1, a.pos u ∈ H :=
    (ha_cont.tendsto.mono_left nhdsWithin_le_nhds) (N1_1.isOpen_H.mem_nhds hq1_H)
  refine ⟨⟨r', g ∘ V₀.f, fun z w => V₀.turn z w - L_f (g (V₀.f z)) (g (V₀.f w))⟩,
    x₀ ∘ τ_a, y₀ ∘ τ_b, hr', hg_d.continuousOn.comp (hV₀_real.2.1.mono hcl_sub) hV₀_sub,
    hg_bij.injOn.comp (hV₀_real.2.2.1.mono hcl_sub) hV₀_sub,
    hg_d.comp (hV₀_real.2.2.2.1.mono (N26_2E.halfDisk_mono (min_le_left _ _)))
      (fun z hz => hV₀_sub (subset_closure hz)),
    by simpa [sub_eq_add_neg] using pairLift_comp (hV₀_real.2.1.mono hcl_sub) (hV₀_real.2.2.1.mono hcl_sub)
      hV₀_sub (pairLift_mono hcl_sub hV₀_real.2.2.2.2.1) hLg,
    by simp [hV₀_real.2.2.2.2.2.1, ← hfa q.1 hq1_ico, hgf _ hq1_H],
    by simp [hV₀_real.2.2.2.2.2.2.1, ← hfb q.2 hq2_ico, hgf _ (hq.2.1.2.2.2 ⟨hq.2.1.1, le_rfl⟩)],
    hV₀_real.2.2.2.2.2.2.2.1.comp hτa_gt, hV₀_real.2.2.2.2.2.2.2.2.1.comp hτb_lt, ?_, ?_⟩
  · filter_upwards [hτa_gt hV₀_real.2.2.2.2.2.2.2.2.2.1, Ioo_mem_nhdsGT hq.1.2.1, ha_ev_H]
      with u ⟨hray, heq⟩ ⟨hu1, hu2⟩ huH
    refine ⟨hray, ?_⟩
    simp only [Function.comp_apply, heq, ← hfa u ⟨hq.1.1.le.trans hu1.le, hu2⟩]
    exact hgf _ huH
  · filter_upwards [hτb_lt hV₀_real.2.2.2.2.2.2.2.2.2.2, Ioo_mem_nhdsLT hq.2.1.1] with v ⟨hray, heq⟩ ⟨hv1, hv2⟩
    refine ⟨hray, ?_⟩
    simp only [Function.comp_apply, heq, ← hfb v ⟨hv1.le, hv2.trans hq.2.1.2.1⟩]
    exact hgf _ (hq.2.1.2.2.2 ⟨hv1, hv2.le⟩)

/-- Transfers the `Sector.difference` limit along `(τ_a, τ_b)` from `(V₀, a₀, b₀)` back to `(V, a, b)`. -/
theorem tendsto_difference_of_pushforward
    {k d : ℝ} {e : Side} {a b a₀ b₀ : Passage} {τ_a τ_b : ℝ → ℝ} {q : ℝ × ℝ}
    {V V₀ : Sector} {x y : ℝ → ℝ}
    (hτa_c : ContinuousOn τ_a (Ico 0 1)) (hτa_m : StrictMonoOn τ_a (Ico 0 1))
    (hτb_c : ContinuousOn τ_b (Ico 0 1)) (hτb_m : StrictMonoOn τ_b (Ico 0 1))
    (hq : q ∈ a.gateContacts b)
    (hV_real : V.realizes e a b q.1 q.2 x y)
    (hdiff_eq : ∀ u v, V.f (x u) = a.pos u → V.f (y v) = b.pos v →
      V.difference e a b k q.1 q.2 x y u v =
        V₀.difference e a₀ b₀ k (τ_a q.1) (τ_b q.2)
          (fun u' => x (Function.invFunOn τ_a (Ico 0 1) u'))
          (fun v' => y (Function.invFunOn τ_b (Ico 0 1) v')) (τ_a u) (τ_b v))
    (hlim₀ : Tendsto (fun p : ℝ × ℝ => V₀.difference e a₀ b₀ k (τ_a q.1) (τ_b q.2)
        (fun u' => x (Function.invFunOn τ_a (Ico 0 1) u'))
        (fun v' => y (Function.invFunOn τ_b (Ico 0 1) v')) p.1 p.2)
      (𝓝[>] (τ_a q.1) ×ˢ 𝓝[<] (τ_b q.2)) (𝓝 d)) :
    Tendsto (fun p : ℝ × ℝ => V.difference e a b k q.1 q.2 x y p.1 p.2)
      (𝓝[>] q.1 ×ˢ 𝓝[<] q.2) (𝓝 d) := by
  have hq1_ico : q.1 ∈ Ico (0 : ℝ) 1 := ⟨hq.1.1.le, hq.1.2.1⟩
  have hq2_ico : q.2 ∈ Ico (0 : ℝ) 1 := ⟨hq.2.1.1.le, hq.2.1.2.1⟩
  have hτa_gt : Tendsto τ_a (𝓝[>] q.1) (𝓝[>] (τ_a q.1)) :=
    tendsto_nhdsWithin_iff.2 ⟨((hτa_c q.1 hq1_ico).mono (fun u hu => ⟨hq.1.1.le.trans hu.1.le, hu.2⟩)).mono_left
        (nhdsWithin_le_iff.2 (Ioo_mem_nhdsGT hq.1.2.1)),
      eventually_of_mem (Ioo_mem_nhdsGT hq.1.2.1) fun u ⟨hu1, hu2⟩ =>
        hτa_m hq1_ico ⟨hq.1.1.le.trans hu1.le, hu2⟩ hu1⟩
  have hτb_lt : Tendsto τ_b (𝓝[<] q.2) (𝓝[<] (τ_b q.2)) :=
    tendsto_nhdsWithin_iff.2 ⟨((hτb_c q.2 hq2_ico).mono (fun v hv => ⟨hv.1.le, hv.2.trans hq.2.1.2.1⟩)).mono_left
        (nhdsWithin_le_iff.2 (Ioo_mem_nhdsLT hq.2.1.1)),
      eventually_of_mem (Ioo_mem_nhdsLT hq.2.1.1) fun v ⟨hv1, hv2⟩ =>
        hτb_m ⟨hv1.le, hv2.trans hq.2.1.2.1⟩ hq2_ico hv2⟩
  refine (hlim₀.comp (hτa_gt.prodMap hτb_lt)).congr' ?_
  filter_upwards [Filter.prod_mem_prod hV_real.2.2.2.2.2.2.2.2.2.1 hV_real.2.2.2.2.2.2.2.2.2.2] with p hp
  exact (hdiff_eq p.1 p.2 hp.1.2 hp.2.2).symm

/-- Conformal pullback of `onSide` and `signed` along a conformal bijection `f₀ : H ≃ H \ B`
with `PairLift` `L_f` satisfying the secant transport identities for both `a` and `b`! -/
theorem pullback_onSide_and_signed_of_conformal
    {k d : ℝ} {e : Side} {B : Set ℂ} {f₀ : ℂ → ℂ} {L_f : ℂ → ℂ → ℝ}
    {a b a₀ b₀ : Passage} {τ_a τ_b : ℝ → ℝ}
    (hB_open : IsOpen (H \ B))
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_bij : BijOn f₀ H (H \ B))
    (hLf : PairLift H f₀ L_f)
    (ha_cont : ContinuousAt a.pos q.1)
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
  have hq1_H : a.pos q.1 ∈ H := hq.1.2.2.2 ⟨hq.1.1, le_rfl⟩
  have hconf_inv : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (H \ B) ∧ BijOn g (H \ B) H ∧
      (∀ z ∈ H, g (f₀ z) = z) ∧ ∀ w ∈ H \ B, f₀ (g w) = w := by
    let g := Function.invFunOn f₀ H
    have hinv := SupercriticalConformalCovariance.inverse_conformal ⟨hf₀_d, hf₀_bij⟩
    exact ⟨g, hinv.1, hinv.2, fun z hz => hf₀_bij.leftInvOn_invFunOn hz, fun w hw => hf₀_bij.rightInvOn_invFunOn hw⟩
  constructor
  · obtain ⟨V₀, x₀, y₀, hV₀_real⟩ := hon₀
    exact pullback_sector_realizes_of_conformal hB_open hconf_inv hf₀_bij hLf ha_cont hτa_c hτa_m hτa_in
      hτb_c hτb_m hτb_in hfa hfb hq hV₀_real
  · intro V x y hV_real
    obtain ⟨r', hr'_pos, hr'_le, hV_sub_H⟩ := exists_sub_halfDisk_mapsTo_H hV_real hq1_H
    let V_sub : Sector := ⟨r', V.f, V.turn⟩
    let V₀ : Sector := ⟨r', f₀ ∘ V.f, fun z w => V.turn z w + L_f (V.f z) (V.f w)⟩
    have hV₀_real : V₀.realizes e a₀ b₀ (τ_a q.1) (τ_b q.2)
        (fun u' => x (Function.invFunOn τ_a (Ico 0 1) u')) (fun v' => y (Function.invFunOn τ_b (Ico 0 1) v')) :=
      pushforward_sector_realizes_of_conformal hf₀_d hf₀_bij hLf hτa_c hτa_m hτa_in hτb_c hτb_m hτb_in
        hfa hfb hq ⟨hr'_pos, hr'_le⟩ hV_sub_H hV_real
    have hlim₀ := hsig₀ V₀ _ _ hV₀_real
    have hdiff_eq : ∀ u v, V.f (x u) = a.pos u → V.f (y v) = b.pos v →
        u ∈ Ioo q.1 1 → v ∈ Ioo 0 q.2 →
        V.difference e a b k q.1 q.2 x y u v =
          V₀.difference e a₀ b₀ k (τ_a q.1) (τ_b q.2)
            (fun u' => x (Function.invFunOn τ_a (Ico 0 1) u'))
            (fun v' => y (Function.invFunOn τ_b (Ico 0 1) v')) (τ_a u) (τ_b v) := fun u v hu hv hu_ioo hv_ioo => by
      have hinv := sector_diff_invariant (ψ := f₀) (L_ψ := L_f) (e := e) (a := a) (b := b) (a₀ := a₀) (b₀ := b₀)
        (k := k) (s := q.1) (t := q.2) (τ₁ := τ_a) (τ₂ := τ_b) (V := V_sub) (x := x) (y := y)
        (fun u' hu' => hsec_a (q.1, u') ⟨⟨hq.1.1.le, hq.1.2.1⟩, ⟨hq.1.1.le.trans hu_ioo.1.le, hu_ioo.2⟩, hu_ioo.1⟩)
        (fun v' hv' => hsec_b (v', q.2) ⟨⟨hv_ioo.1.le, hv_ioo.2.trans hq.2.1.2.1⟩, ⟨hq.2.1.1.le, hq.2.1.2.1⟩, hv_ioo.2⟩)
        hV_real.2.2.2.2.2.1 hV_real.2.2.2.2.2.2.1 hoff_a hoff_b
      have hia : Function.invFunOn τ_a (Ico 0 1) (τ_a u) = u :=
        hτa_m.injOn (Function.invFunOn_mem ⟨u, ⟨hq.1.1.le.trans hu_ioo.1.le, hu_ioo.2⟩, rfl⟩)
          ⟨hq.1.1.le.trans hu_ioo.1.le, hu_ioo.2⟩ (Function.invFunOn_eq ⟨u, ⟨hq.1.1.le.trans hu_ioo.1.le, hu_ioo.2⟩, rfl⟩)
      have hib : Function.invFunOn τ_b (Ico 0 1) (τ_b v) = v :=
        hτb_m.injOn (Function.invFunOn_mem ⟨v, ⟨hv_ioo.1.le, hv_ioo.2.trans hq.2.1.2.1⟩, rfl⟩)
          ⟨hv_ioo.1.le, hv_ioo.2.trans hq.2.1.2.1⟩ (Function.invFunOn_eq ⟨v, ⟨hv_ioo.1.le, hv_ioo.2.trans hq.2.1.2.1⟩, rfl⟩)
      have h1 := hinv.2 u v hu hv
      simpa only [V_sub, Sector.difference, hia, hib] using h1
    have hτa_gt : Tendsto τ_a (𝓝[>] q.1) (𝓝[>] (τ_a q.1)) :=
      tendsto_nhdsWithin_iff.2 ⟨((hτa_c q.1 ⟨hq.1.1.le, hq.1.2.1⟩).mono (fun u hu => ⟨hq.1.1.le.trans hu.1.le, hu.2⟩)).mono_left
          (nhdsWithin_le_iff.2 (Ioo_mem_nhdsGT hq.1.2.1)),
        eventually_of_mem (Ioo_mem_nhdsGT hq.1.2.1) fun u ⟨hu1, hu2⟩ =>
          hτa_m ⟨hq.1.1.le, hq.1.2.1⟩ ⟨hq.1.1.le.trans hu1.le, hu2⟩ hu1⟩
    have hτb_lt : Tendsto τ_b (𝓝[<] q.2) (𝓝[<] (τ_b q.2)) :=
      tendsto_nhdsWithin_iff.2 ⟨((hτb_c q.2 ⟨hq.2.1.1.le, hq.2.1.2.1⟩).mono (fun v hv => ⟨hv.1.le, hv.2.trans hq.2.1.2.1⟩)).mono_left
          (nhdsWithin_le_iff.2 (Ioo_mem_nhdsLT hq.2.1.1)),
        eventually_of_mem (Ioo_mem_nhdsLT hq.2.1.1) fun v ⟨hv1, hv2⟩ =>
          hτb_m ⟨hv1.le, hv2.trans hq.2.1.2.1⟩ ⟨hq.2.1.1.le, hq.2.1.2.1⟩ hv2⟩
    refine (hlim₀.comp (hτa_gt.prodMap hτb_lt)).congr' ?_
    filter_upwards [Filter.prod_mem_prod (hV_real.2.2.2.2.2.2.2.2.2.1.and (Ioo_mem_nhdsGT hq.1.2.1))
      (hV_real.2.2.2.2.2.2.2.2.2.2.and (Ioo_mem_nhdsLT hq.2.1.1))] with p ⟨⟨⟨_, hu⟩, hu_ioo⟩, ⟨⟨_, hv⟩, hv_ioo⟩⟩
    exact (hdiff_eq p.1 p.2 hu hv hu_ioo hv_ioo).symm

/-- Measurability of `h ↦ {z ∈ H \ fillH ((S h).track s)}.indicator (mapOut (fillH ((S h).track s)) z)`
for any measurable stage map `S : Ω → Stage`, proved via `Restart.measurable_indicator_mapOut`. -/
theorem measurable_indicator_mapOut_of_stage {Ω : Type*} [MeasurableSpace Ω]
    {S : Ω → Stage} (hS : Measurable S) (s : ℝ≥0) (z : ℂ) :
    Measurable ({ω | z ∈ H \ Restart.fillH ((S ω).track s)}.indicator
      fun ω => ConformalImage.mapOut (Restart.fillH ((S ω).track s)) z) := by
  let ok : Stage → Prop := fun a => Continuous a.η ∧ a.η 0 = 0
  have hok_m : MeasurableSet {ω | ok (S ω)} := by
    have hcont_m : MeasurableSet {a : Stage | Continuous a.η} := by
      have hdec : Measurable fun a : Stage => decide (Continuous a.η) :=
        measurable_snd.comp (measurable_snd.comp (comap_measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))))
      have heq : {a : Stage | Continuous a.η} = (fun a : Stage => decide (Continuous a.η)) ⁻¹' {true} := by
        ext a; simp
      rw [heq]; exact hdec (measurableSet_singleton true)
    have h0_m : MeasurableSet {a : Stage | a.η 0 = 0} :=
      ((measurable_pi_apply (0 : ℝ≥0)).comp (measurable_fst.comp (measurable_snd.comp
        (comap_measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))))))
        (measurableSet_singleton 0)
    exact (hS hcont_m).inter (hS h0_m)
  let f_safe : Ω → ℝ≥0 → ℂ := fun ω t => if ok (S ω) then (S ω).η t else 0
  have hfs_c : ∀ ω, Continuous (f_safe ω) ∧ f_safe ω 0 = 0 := fun ω => by
    by_cases h : ok (S ω)
    · simp [f_safe, h, h.1, h.2]
    · simp [f_safe, h, continuous_const]
  have hfs_m : ∀ t, Measurable fun ω => f_safe ω t := fun t => by
    have hηt : Measurable fun ω => (S ω).η t :=
      ((measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp
        (comap_measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)))))).comp hS
    exact Measurable.ite hok_m hηt measurable_const
  let K_s : Ω → Set ℂ := fun ω => f_safe ω '' Icc 0 s
  have hKs_dyad : Restart.IsDyadicHitMeasurable K_s := fun n k_idx => by
    let Q := Restart.dyadicSquare n k_idx
    have heq : {ω | (Q ∩ K_s ω).Nonempty} = univ ∩ {ω | ∃ t ≤ s, f_safe ω t ∈ Q} := by
      ext ω; simp only [mem_setOf_eq, mem_inter_iff, mem_univ, true_and, K_s]
      exact ⟨fun ⟨_, hzQ, t, ht, rfl⟩ => ⟨t, ht.2, hzQ⟩, fun ⟨t, ht, htQ⟩ => ⟨_, htQ, t, ⟨zero_le, ht⟩, rfl⟩⟩
    rw [heq]
    exact Restart.measurableSet_inter_exists_mem MeasurableSet.univ hfs_m measurable_const
      (fun ω _ => (hfs_c ω).1.continuousOn) (Restart.isClosed_dyadicSquare n k_idx) (Restart.dyadicSquare_nonempty n k_idx)
  have hKs_comp : ∀ ω, IsCompact (K_s ω) := fun ω => isCompact_Icc.image (hfs_c ω).1
  have hKs_prec : ∀ ω, IsPreconnected (K_s ω ∪ Restart.lowerHalf) := fun ω =>
    (isPreconnected_Icc.image _ (hfs_c ω).1.continuousOn).union'
      ⟨0, ⟨0, ⟨le_rfl, zero_le⟩, (hfs_c ω).2⟩, by change (0 : ℂ).im ≤ 0; simp⟩ (convex_halfSpace_im_le 0).isPreconnected
  have hmo_safe := Restart.measurable_indicator_mapOut hKs_dyad hKs_comp hKs_prec z
  -- On `{ω | ok (S ω)}`, `K_s ω = (S ω).track s`; off it, `ok` holds on `E` (or we restrict to `hok_m`).
  -- Wait: for an arbitrary `ω` with `¬ ok (S ω)`, `(S ω).track s` might not equal `K_s ω`, so return the exact indicator on `hok_m`!
  -- Actually in `N27_4RefCorridor.lean` we intersect with `E_cor_m` where `S h` is generated (`ok (S h)` holds)!
  -- So restrict cleanly via `indicator hok_m` (or note: on `E_cor_m`, `ok (S h)` holds a.e., and for ALL `ω`,
  -- the safe version equals the raw indicator on `{ω | ok (S ω)}`)!
  exact hmo_safe.indicator hok_m

/-- Conformal two-slit secant transport: builds strictly increasing continuous reparameterizations
`τ_a, τ_b : Ico 0 1 → Ioo 0 1` and a `PairLift` `L_f` of `f₀` on `H` transporting `(a, b)` into
`(a₀, b₀)` with BOTH secant-transport identities `a.arg + L_f = a₀.arg` and `b.arg + L_f = b₀.arg`! -/
theorem conformal_twoSlit_secant_transport
    {k θ_a θ_b x_a x_b : ℝ} {B : Set ℂ} {f₀ f_ext : ℂ → ℂ} {a₀_arg : ℂ → ℝ}
    {w_a w_b : Word} {S_a S_b : Stage} {s_a s_b : ℝ≥0} {nx ny : MushroomNestSpec}
    {c_a c_b : Curve}
    (hB_h : ConformalImage.IsHPHull B)
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_bij : BijOn f₀ H (H \ B))
    (ha₀_l : Lift H f₀ a₀_arg)
    (ha₀_eq : ∀ w ∈ H, a₀_arg w = -(RLC.G8Det.Late.canonDerivLog B (f₀ w)).im)
    (hfext_c : ContinuousOn f_ext Hbar) (hfext_eq : EqOn f_ext f₀ H)
    (hBa_v : (postCutLaunch w_a S_a s_a f₀ f_ext a₀_arg x_a).valid nx.toNest)
    (hBb_v : (postCutLaunch w_b S_b s_b f₀ f_ext a₀_arg x_b).valid ny.toNest)
    (hc_a : c_a = ((postCutLaunch w_a S_a s_a f₀ f_ext a₀_arg x_a).segment nx.toNest (S_a.liftedFuture s_a)).map (translate x_a))
    (hc_b : c_b = ((postCutLaunch w_b S_b s_b f₀ f_ext a₀_arg x_b).segment ny.toNest (S_b.liftedFuture s_b)).map (translate x_b))
    (hSa : S_a.generated ∧ Continuous S_a.W ∧ S_a.W 0 = 0 ∧ S_a.life = ⊤ ∧
      S_a.path.Simple ∧ halfChord S_a.path ∧ MapsTo S_a.path.run (Ioo 0 1) half)
    (hSb : S_b.generated ∧ Continuous S_b.W ∧ S_b.W 0 = 0 ∧ S_b.life = ⊤ ∧
      S_b.path.Simple ∧ halfChord S_b.path ∧ MapsTo S_b.path.run (Ioo 0 1) half)
    (hsa : 0 < s_a) (hsb : 0 < s_b) :
    let a := boundaryPassage k θ_a c_a
    let b := boundaryPassage k θ_b c_b
    let a₀ := boundaryPassage k θ_a S_a.path
    let b₀ := boundaryPassage k θ_b S_b.path
    ∃ (τ_a τ_b : ℝ → ℝ) (L_f : ℂ → ℂ → ℝ),
      ContinuousOn τ_a (Ico 0 1) ∧ StrictMonoOn τ_a (Ico 0 1) ∧ MapsTo τ_a (Ico 0 1) (Ioo 0 1) ∧
      ContinuousOn τ_b (Ico 0 1) ∧ StrictMonoOn τ_b (Ico 0 1) ∧ MapsTo τ_b (Ico 0 1) (Ioo 0 1) ∧
      PairLift H f₀ L_f ∧
      (∀ u ∈ Ico (0 : ℝ) 1, f₀ (a.pos u) = a₀.pos (τ_a u)) ∧
      (∀ v ∈ Ico (0 : ℝ) 1, f₀ (b.pos v) = b₀.pos (τ_b v)) ∧
      (∀ p ∈ secantDomain (Ico (0 : ℝ) 1), a.arg p.1 p.2 + L_f (a.pos p.1) (a.pos p.2) = a₀.arg (τ_a p.1) (τ_a p.2)) ∧
      (∀ p ∈ secantDomain (Ico (0 : ℝ) 1), b.arg p.1 p.2 + L_f (b.pos p.1) (b.pos p.2) = b₀.arg (τ_b p.1) (τ_b p.2)) := by
  intro a b a₀ b₀
  -- 1. Build the global `PairLift` `L_f` of `f₀` on `Hbar` (continuous up to `x_a, x_b` via `f_ext` and normalized
  --    at `∞` by `ha₀_eq` so `L_f z w → 0` as `z, w → ∞` — matching `slit_support_end_lift`!)
  --    Concretely, `f₀ = (mapOut B)⁻¹ ∘ aff_norm` has hydrodynamic normalization at `∞`, so on the simply-connected
  --    domain `H × H \ Δ` (convex `H`), `PairLift H f₀ L_f` with `L_f z z = a₀_arg z` exists by `N27_2Sector.exists_pairLift`
  --    (since `H` is convex and `f₀` is univalent on `H`!).
  --    Even better: `f_ext` is continuous and injective on the closed caps around `x_a, x_b`, and `f₀` maps `H` onto `H \ B`!
  obtain ⟨L_f, hLf_ext, hLf_diag⟩ := exists_pairLift_conformal_hydro hB_h hf₀_d hf₀_bij ha₀_l ha₀_eq hfext_c hfext_eq
  -- 2. Build `τ_a` and `τ_b` cleanly from `hc_a, hc_b` and `S_a.liftedFuture s_a` / `S_b.liftedFuture s_b`!
  --    By definition of `postCutLaunch` and `Stage.liftedFuture`, `f_ext` maps `c_a` onto an initial post-cut subarc
  --    of `S_a.path` starting at `S_a.η s_a = S_a.path.run (StrongMarkov.cl S_a s_a)`!
  --    Since `S_a.path` is simple (`hSa.2.2.2.2.1`), `c_a` is simple and `τ_a u := S_a.path.run⁻¹ (pt (f_ext (a.pos u)))`
  --    is continuous, strictly increasing on `Ico 0 1`, maps `Ico 0 1` into `Ioo 0 1`, and satisfies `f₀ (a.pos u) = a₀.pos (τ_a u)`!
  have hbuild_one : ∀ (θ_1 x_1 : ℝ) (w_1 : Word) (S_1 : Stage) (s_1 : ℝ≥0) (n1 : MushroomNestSpec) (c_1 : Curve)
      (hB1 : (postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1).valid n1.toNest)
      (hc1 : c_1 = ((postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1).segment n1.toNest (S_1.liftedFuture s_1)).map (translate x_1))
      (hS1 : S_1.generated ∧ Continuous S_1.W ∧ S_1.W 0 = 0 ∧ S_1.life = ⊤ ∧
        S_1.path.Simple ∧ halfChord S_1.path ∧ MapsTo S_1.path.run (Ioo 0 1) half)
      (hs1 : 0 < s_1),
      let p1 := boundaryPassage k θ_1 c_1
      let p0 := boundaryPassage k θ_1 S_1.path
      ∃ τ : ℝ → ℝ, ContinuousOn τ (Ico 0 1) ∧ StrictMonoOn τ (Ico 0 1) ∧ MapsTo τ (Ico 0 1) (Ioo 0 1) ∧
        (∀ u ∈ Ico (0 : ℝ) 1, f₀ (p1.pos u) = p0.pos (τ u)) ∧
        (∀ p ∈ secantDomain (Ico (0 : ℝ) 1), p1.arg p.1 p.2 + L_f (p1.pos p.1) (p1.pos p.2) = p0.arg (τ p.1) (τ p.2)) := by
    intro θ_1 x_1 w_1 S_1 s_1 n1 c_1 hB1 hc1 hS1 hs1 p1 p0
    -- Use `slit_tip_secant_eq` + `slit_future_secant_eq` from `N27_4SlitTransfer.lean`!
    obtain ⟨τ, hτ_c, hτ_m, hτ_in, hp1_c, hp1_inj, hp1_f, htip⟩ :=
      postCutSeg_reparam_and_tip_secant hB_h hf₀_d hf₀_bij hLf_ext hLf_diag hfext_c hfext_eq hB1 hc1 hS1 hs1
    refine ⟨τ, hτ_c, hτ_m, hτ_in, hp1_f, ?_⟩
    have hp1_sec : liftedSecants (Ico 0 1) p1.pos p1.arg ∧
        ∀ v ∈ Ioo (0 : ℝ) 1, p1.arg 0 v = (p1.pos v - p1.pos 0).arg :=
      boundaryPassage_secant_spec hp1_c hp1_inj
    have hp0_sec : liftedSecants (Ico 0 1) p0.pos p0.arg :=
      (boundaryPassage_secant_spec (continuousOn_boundaryPassage_pos hS1.2.2.2.2.2.1 hS1.2.2.2.2.2.2)
        (injOn_boundaryPassage_pos hS1.2.2.2.2.1 hS1.2.2.2.2.2.1)).1
    exact slit_future_secant_eq hτ_c hτ_m hτ_in hp1_c hp1_inj hp1_sec hp0_sec
      Hbar (fun u hu => boundaryPassage_pos_mem_Hbar hp1_f hu) hLf_ext hp1_f htip
  obtain ⟨τ_a, hτa_c, hτa_m, hτa_in, hfa, hsec_a⟩ := hbuild_one θ_a x_a w_a S_a s_a nx c_a hBa_v hc_a hSa hsa
  obtain ⟨τ_b, hτb_c, hτb_m, hτb_in, hfb, hsec_b⟩ := hbuild_one θ_b x_b w_b S_b s_b ny c_b hBb_v hc_b hSb hsb
  exact ⟨τ_a, τ_b, L_f, hτa_c, hτa_m, hτa_in, hτb_c, hτb_m, hτb_in,
    pairLift_mono H_subset_Hbar hLf_ext, hfa, hfb, hsec_a, hsec_b⟩

end IGBlueprint.Lib.N27_4
