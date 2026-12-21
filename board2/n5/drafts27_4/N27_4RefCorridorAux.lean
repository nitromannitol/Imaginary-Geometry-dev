import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.S05
import IGBlueprint.Lib.N1_1Body
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N6_4FieldMob
import IGBlueprint.Lib.N6_6Branch
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N4_6LandingStop
import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.N4_6PathTip
import IGBlueprint.Lib.N4_6Future
import IGBlueprint.Lib.N4_6FutureMap
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N4_6RestartGen
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6ReceivingLaw
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N42_1WordField
import QuantumZipper.Proofs.Zipper.JointModDet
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
  have hsh : ∀ h, shift (shift h c) (-c) = h := fun h => by simp [N25_2Pin.shift_shift]
  have hsh' : ∀ h', shift (shift h' (-c)) c = h' := fun h' => by simp [N25_2Pin.shift_shift]
  obtain ⟨M, hLM⟩ := hC
  refine ⟨fun h' => shift (M (shift h' (-c))) c, ?_⟩
  have h1 := localMean_shift_const hLM c (fun z hz => by rw [hm z hz])
  have h2 := localMean_pushforward h1 (N25_2.measurable_add_fld _) (N25_2.measurable_add_fld _) hsh hsh'
  simpa [Function.comp_def, hsh'] using h2

theorem localMean_pushforward_shift {m₁ m₂ : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    {A : HField → Window} {M : HField → HField}
    (hLM : LocalMean (Background.proper hWin m₁) P id A M)
    (c : ℝ) (hm : ∀ z ∈ points hWin, m₂ z = m₁ z + c) :
    LocalMean (Background.proper hWin m₂) (P.map (fun h => shift h c)) id
      (fun h' => A (shift h' (-c))) (fun h' => shift (M (shift h' (-c))) c) := by
  have hsh : ∀ h, shift (shift h c) (-c) = h := fun h => by simp [N25_2Pin.shift_shift]
  have hsh' : ∀ h', shift (shift h' (-c)) c = h' := fun h' => by simp [N25_2Pin.shift_shift]
  have h1 := localMean_shift_const hLM c (fun z hz => by rw [hm z hz])
  have h2 := localMean_pushforward h1 (N25_2.measurable_add_fld _) (N25_2.measurable_add_fld _) hsh hsh'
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
      (((N1_1.measurable_run q).comp (measurable_fst.comp measurable_snd)).prodMk
        ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable.comp measurable_fst)))
      measurable_const

theorem measurable_stage_W (s : ℝ≥0) : Measurable (fun a : Stage => a.W s) :=
  N1_1.measurable_stage_W s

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
    exact (N1_1.measurable_stage_W (s + t)).sub (N1_1.measurable_stage_W s)
  let shiftStage : Stage → Stage := fun a =>
    { toDrive := shiftDrive a, η := StageLaw.ctrace (shiftDrive a) }
  have hηm : Measurable fun a : Stage => (shiftStage a).η :=
    N2_3.measurable_ctrace_comp
      (measurable_pi_iff.2 fun t => (N1_1.measurable_stage_W (s + t)).sub (N1_1.measurable_stage_W s))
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
    have htr : a_p.path.run w ∈ Set.range (fun u : unitInterval => a_p.fromTime u) := by
      let q_raw : RawCurve := ⟨fun u : unitInterval => a_p.fromTime u.1,
        (N4_3Start.fromTime_continuousOn hga_p).comp_continuous continuous_subtype_val fun u => u.2⟩
      have hsub : (Curve.ofRaw q_raw).trace ⊆ Set.range q_raw :=
        N17_2Comp.trace_ofRaw_subset (isCompact_range q_raw.continuous).isClosed (fun u => mem_range_self u)
      have hpath_eq : a_p.path = Curve.ofRaw q_raw := by
        unfold Stage.path Curve.ofFun
        congr 1; ext u; exact N1_2.ofFun_spec (N4_3Start.fromTime_continuousOn hga_p) u
      exact hsub (hpath_eq ▸ ⟨w.1, w.2, rfl⟩)
    obtain ⟨u, hueq⟩ := htr
    have hu1 : (u : ℝ) < 1 := by
      by_contra hge; push_neg at hge
      have h1 : u = 1 := Subtype.ext (le_antisymm u.2.2 hge)
      rw [h1] at hueq
      have hfin : a_p.fromTime 1 = pole := by simp [Stage.fromTime, Stage.endPoint, hla_p]
      rw [hfin] at hueq
      have := hbr_s w.2 unitInterval.one_mem (hueq.symm.trans hbr_1.symm)
      linarith
    let t : ℝ≥0 := ((u : ℝ) / (1 - (u : ℝ))).toNNReal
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

theorem subset_closure_halfDisk_zero {r : ℝ} (hr : 0 < r) : (0 : ℂ) ∈ closure (halfDisk r) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  let s := min (r / 2) (ε / 2)
  have hs : 0 < s := lt_min (half_pos hr) (half_pos hε)
  refine ⟨(s : ℂ) * Complex.I, ⟨by change 0 < _; simpa using hs, ?_⟩, ?_⟩
  · rw [Metric.mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  · rw [dist_eq_norm, zero_sub, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)

theorem pairLift_mono {K₁ K₂ : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    (hsub : K₁ ⊆ K₂) (hL : PairLift K₂ f L) : PairLift K₁ f L :=
  ⟨hL.1.mono fun _ hp => ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩,
   fun z hz w hw hne => hL.2 z (hsub hz) w (hsub hw) hne⟩

theorem continuousAt_boundaryPassage_pos {k θ : ℝ} {c : Curve} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hfin : c.run t ≠ pole) :
    ContinuousAt (boundaryPassage k θ c).pos t := by
  have hcv : ContinuousAt value (c.run t) := by
    rw [← N74_1Full.pt_value hfin]
    exact SphereRiemann.continuousAt_value _
  exact hcv.comp (N17_2Window.continuous_run c).continuousAt

theorem continuousOn_boundaryPassage_pos {k θ : ℝ} {c : Curve}
    (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole) :
    ContinuousOn (boundaryPassage k θ c).pos (Ico 0 1) := fun t ht => by
  have hcv : ContinuousAt value (c.run t) := by
    rw [← N74_1Full.pt_value (hfin t ht)]
    exact SphereRiemann.continuousAt_value _
  exact hcv.comp_continuousWithinAt (N17_2Window.continuous_run c).continuousOn.continuousWithinAt

theorem injOn_boundaryPassage_pos {k θ : ℝ} {c : Curve}
    (hsimp : c.Simple) (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole) :
    InjOn (boundaryPassage k θ c).pos (Ico 0 1) := fun s hs t ht he => by
  have he' : c.run s = c.run t :=
    (N74_1Full.pt_value (hfin s hs)).symm.trans ((congrArg pt he).trans (N74_1Full.pt_value (hfin t ht)))
  exact hsimp ⟨hs.1, hs.2.le⟩ ⟨ht.1, ht.2.le⟩ he'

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
  have hz_cl : z ∈ closure (halfDisk V.r) := closure_mono (N26_2.halfDisk_mono (min_le_left _ _)) hz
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
    closure_mono (N26_2.halfDisk_mono hr'.2)
  have hhd_sub : halfDisk r' ⊆ halfDisk V.r := N26_2.halfDisk_mono hr'.2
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
    closure_mono (N26_2.halfDisk_mono (min_le_left _ _))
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
    refine ⟨hinv ▸ argOf_inv_of_argOf h1, ?_⟩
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
    hg_d.comp (hV₀_real.2.2.2.1.mono (N26_2.halfDisk_mono (min_le_left _ _)))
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

theorem isConnected_open_ball_diff_pt {z₀ a : ℂ} {r : ℝ} (hr : 0 < r) (ha : a ∈ Metric.ball z₀ r) :
    IsConnected (Metric.ball z₀ r \ {a}) := by
  have hne : (Metric.ball z₀ r \ {a}).Nonempty := by
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball a ha
    exact ⟨a + ((δ / 2 : ℝ) : ℂ), hδ_sub (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ).le]; exact half_lt_self hδ),
      fun h => by have := sub_eq_zero.2 h; simp at this; linarith [half_pos hδ]⟩
  refine ⟨hne, ?_⟩
  refine IsPathConnected.isPreconnected ⟨hne.some, hne.some_mem, fun y hy => ?_⟩
  let x := hne.some
  have hx := hne.some_mem
  have hseg : ∀ p q : ℂ, p ∈ Metric.ball z₀ r → q ∈ Metric.ball z₀ r →
      a ∉ segment ℝ p q → JoinedIn (Metric.ball z₀ r \ {a}) p q := fun p q hp hq ha_not =>
    ⟨{ toFun := fun t => (1 - (t : ℝ)) • p + (t : ℝ) • q
       continuous_toFun := by fun_prop
       source' := by simp
       target' := by simp }, fun t =>
      ⟨(convex_ball z₀ r) hp hq (sub_nonneg.2 t.2.2) t.2.1 (by ring),
       fun heq => ha_not ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.2 t.2.2, t.2.1, by ring, heq⟩⟩⟩
  by_cases ha_seg : a ∉ segment ℝ x y
  · exact hseg x y hx.1 hy.1 ha_seg
  · push_neg at ha_seg
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball a ha
    have hxy : y - x ≠ 0 := fun h0 => by
      have hxy' : y = x := sub_eq_zero.1 h0
      rw [hxy', segment_same] at ha_seg; exact hx.2 ha_seg.symm
    let dir : ℂ := Complex.I * (y - x) / (‖y - x‖ : ℂ)
    have hdir_norm : ‖dir‖ = 1 := by
      simp [dir, norm_div, norm_mul, Complex.norm_I, Complex.norm_real, norm_ne_zero_iff.2 hxy]
    let w : ℂ := a + ((δ / 2 : ℝ) : ℂ) * dir
    have hw_in : w ∈ Metric.ball z₀ r := hδ_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hdir_norm, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (half_pos hδ).le]; exact half_lt_self hδ)
    have hnot_seg : ∀ p : ℂ, p ≠ a → (∃ t : ℝ, p - a = (t : ℂ) * (y - x)) → a ∉ segment ℝ p w := fun p hpa ⟨t, hpt⟩ ⟨s₁, s₂, hs1, hs2, hsum, heq⟩ => by
      have h1 : s₁ • (p - a) + s₂ • (w - a) = 0 := by
        have : s₁ • p + s₂ • w - (s₁ + s₂) • a = 0 := by rw [hsum, one_smul, heq, sub_self]
        rw [smul_sub, smul_sub, add_smul] at *; linear_combination this
      have hwa : w - a = ((δ / 2 : ℝ) : ℂ) * dir := add_sub_cancel_left a _
      rw [hpt, hwa, Complex.real_smul, Complex.real_smul] at h1
      have hdiv := congrArg (fun u => u / (y - x)) h1
      simp only [zero_div, add_div, mul_div_assoc, div_self hxy, mul_one, dir] at hdiv
      have hdir_div : Complex.I * (y - x) / (‖y - x‖ : ℂ) / (y - x) = Complex.I / (‖y - x‖ : ℂ) := by
        field_simp [hxy]
      rw [mul_div_assoc, hdir_div] at hdiv
      have him' := congrArg Complex.im hdiv
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        mul_zero, Complex.div_ofReal_im, Complex.I_im, Complex.zero_im] at him'
      have hs2_zero : s₂ = 0 := by
        have hpos : (0 : ℝ) < δ / 2 / ‖y - x‖ := div_pos (half_pos hδ) (norm_pos_iff.2 hxy)
        nlinarith
      rw [hs2_zero, add_zero] at hsum
      rw [hsum, hs2_zero, one_smul, zero_smul, add_zero] at heq
      exact hpa heq
    obtain ⟨t₁, t₂, -, -, hsum_a, ha_eq⟩ := ha_seg
    have hxa : ∃ t : ℝ, x - a = (t : ℂ) * (y - x) := ⟨-t₂, by
      rw [← ha_eq, Complex.real_smul, Complex.real_smul]
      have : (t₁ : ℂ) + (t₂ : ℂ) = 1 := by exact_mod_cast hsum_a
      have ht1 : (t₁ : ℂ) = 1 - (t₂ : ℂ) := eq_sub_of_add_eq this
      rw [ht1]; push_cast; ring⟩
    have hya : ∃ t : ℝ, y - a = (t : ℂ) * (y - x) := ⟨t₁, by
      rw [← ha_eq, Complex.real_smul, Complex.real_smul]
      have : (t₁ : ℂ) + (t₂ : ℂ) = 1 := by exact_mod_cast hsum_a
      have ht2 : (t₂ : ℂ) = 1 - (t₁ : ℂ) := eq_sub_of_add_eq' this
      rw [ht2]; ring⟩
    exact (hseg x w hx.1 hw_in (hnot_seg x hx.2 hxa)).trans (hseg y w hy.1 hw_in (hnot_seg y hy.2 hya)).symm

theorem nhdsWithin_H_diff_singleton_neBot {z : ℂ} (hz : z ∈ H) : (𝓝[H \ {z}] z).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 N1_1.isOpen_H z hz
  let s := min (r / 2) (ε / 2)
  have hs : 0 < s := lt_min (half_pos hr) (half_pos hε)
  refine ⟨z + (s : ℂ), ⟨hr_sub (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hs.le]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)),
    fun h => by have := sub_eq_zero.2 h; simp at this; linarith⟩, ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.le]
  exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)

/-- Builds a hydrodynamically normalized `PairLift` of `f_ext` on `H ∪ {(x_a : ℂ), (x_b : ℂ)}`
whose diagonal limit matches `a₀_arg z = -(canonDerivLog B (f₀ z)).im` on `H`! -/
theorem exists_pairLift_conformal_hydro
    {x_a x_b : ℝ} {B : Set ℂ} {f₀ f_ext : ℂ → ℂ} {a₀_arg : ℂ → ℝ}
    (hB_h : ConformalImage.IsHPHull B)
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_bij : BijOn f₀ H (H \ B))
    (ha₀_l : Lift H f₀ a₀_arg)
    (ha₀_eq : ∀ w ∈ H, a₀_arg w = -(RLC.G8Det.Late.canonDerivLog B (f₀ w)).im)
    (hfext_c : ContinuousOn f_ext Hbar) (hfext_eq : EqOn f_ext f₀ H)
    (hxa_B : f_ext (x_a : ℂ) ∈ B) (hxb_B : f_ext (x_b : ℂ) ∈ B)
    (hxab_ne : x_a ≠ x_b → f_ext (x_a : ℂ) ≠ f_ext (x_b : ℂ)) :
    let K : Set ℂ := H ∪ {(x_a : ℂ), (x_b : ℂ)}
    ∃ L_f : ℂ → ℂ → ℝ, PairLift K f_ext L_f ∧
      ∀ z ∈ H, Tendsto (fun w => L_f z w) (𝓝[H \ {z}] z) (𝓝 (a₀_arg z)) := by
  intro K
  have hK_Hbar : K ⊆ Hbar := fun z hz => by
    rcases hz with hzH | (rfl | rfl)
    · exact H_subset_Hbar hzH
    · change 0 ≤ ((x_a : ℂ)).im; simp
    · change 0 ≤ ((x_b : ℂ)).im; simp
  have hK_inj : InjOn f_ext K := fun z₁ hz₁ z₂ hz₂ heq => by
    rcases hz₁ with h1 | (rfl | rfl) <;> rcases hz₂ with h2 | (rfl | rfl)
    · exact hf₀_bij.injOn h1 h2 ((hfext_eq h1).symm.trans (heq.trans (hfext_eq h2)))
    · exfalso; exact (hf₀_bij.mapsTo h1).2 ((hfext_eq h1).symm.trans heq ▸ hxa_B)
    · exfalso; exact (hf₀_bij.mapsTo h1).2 ((hfext_eq h1).symm.trans heq ▸ hxb_B)
    · exfalso; exact (hf₀_bij.mapsTo h2).2 ((hfext_eq h2).symm.trans heq.symm ▸ hxa_B)
    · rfl
    · by_contra hne; exact hxab_ne (fun h => hne (congrArg Complex.ofReal h)) heq
    · exfalso; exact (hf₀_bij.mapsTo h2).2 ((hfext_eq h2).symm.trans heq.symm ▸ hxb_B)
    · by_contra hne; exact hxab_ne (fun h => hne (congrArg Complex.ofReal h.symm)) heq.symm
    · rfl
  -- Contract `K` toward `Complex.I ∈ H` and apply `N27_2.lift_pairs`!
  let γ : unitInterval → ℂ → ℂ := fun t z => ((1 - (t : ℝ) : ℝ) : ℂ) * Complex.I + ((t : ℝ) : ℂ) * z
  have hγ_H : ∀ (t : unitInterval), (t : ℝ) < 1 → ∀ z ∈ K, γ t z ∈ H := fun t ht z hz => by
    change 0 < (γ t z).im
    have hzim : 0 ≤ z.im := hK_Hbar hz
    simp only [γ, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
    nlinarith [t.2.1]
  have hγ_K : ∀ (t : unitInterval) (z : ℂ), z ∈ K → γ t z ∈ K := fun t z hz => by
    rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
    · have : γ t z = z := by simp [γ, ht1]
      rwa [this]
    · exact Or.inl (hγ_H t ht1 z hz)
  let Q : unitInterval → ℂ → ℂ → ℂ := fun t z w =>
    if (t : ℝ) = 0 then deriv f₀ Complex.I
    else (f_ext (γ t w) - f_ext (γ t z)) / (γ t w - γ t z)
  have hQ_cont : ContinuousOn (fun p : unitInterval × ℂ × ℂ => Q p.1 p.2.1 p.2.2)
      (univ ×ˢ {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2}) := fun p hp => by
    rcases eq_or_lt_of_le p.1.2.1 with ht0 | ht0
    · -- At `t = 0`, `γ t z, γ t w → I ∈ H` and `Q t z w = dd f₀ (γ t z) (γ t w) → deriv f₀ I`!
      have hdd_cont := N4_2.continuousOn_dd N1_1.isOpen_H hf₀_d
      have hdd_at : ContinuousAt (fun q : ℂ × ℂ => N4_2.dd f₀ q.1 q.2) (Complex.I, Complex.I) :=
        hdd_cont.continuousAt ((N1_1.isOpen_H.prod N1_1.isOpen_H).mem_nhds ⟨by simp [H], by simp [H]⟩)
      have hγ_c : Continuous fun q : unitInterval × ℂ × ℂ => (γ q.1 q.2.1, γ q.1 q.2.2) := by
        unfold γ; fun_prop
      have hγ_0 : (γ p.1 p.2.1, γ p.1 p.2.2) = (Complex.I, Complex.I) := by simp [γ, ← ht0]
      have hlim := (hdd_at.comp (hγ_c.continuousAt.mono_left (le_refl _))).continuousWithinAt
      rw [hγ_0] at hlim
      have hQ_0 : Q p.1 p.2.1 p.2.2 = N4_2.dd f₀ Complex.I Complex.I := by
        simp [Q, ← ht0, N4_2.dd]
      rw [hQ_0]
      refine hlim.congr_of_eventuallyEq ?_ (by rw [hγ_0])
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.preimage continuous_subtype_val |>.preimage continuous_fst
        |>.mem_nhds (show (p.1 : ℝ) < 1 by linarith)), self_mem_nhdsWithin] with q hq1 hqK
      by_cases hqt : (q.1 : ℝ) = 0
      · simp [Q, hqt, γ, N4_2.dd]
      · have hne : γ q.1 q.2.1 ≠ γ q.1 q.2.2 := by
          intro heq
          have hsub : ((q.1 : ℝ) : ℂ) * (q.2.1 - q.2.2) = 0 := by
            have := congrArg (fun u => u - ((1 - (q.1 : ℝ) : ℝ) : ℂ) * Complex.I) heq
            simp only [γ] at this; linear_combination this
          exact hqK.2.2.2 (sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_left (Complex.ofReal_ne_zero.2 hqt)))
        simp only [Q, if_neg hqt, N4_2.dd, if_neg hne,
          hfext_eq (hγ_H q.1 hq1 q.2.1 hqK.2.1), hfext_eq (hγ_H q.1 hq1 q.2.2 hqK.2.2.1)]
    · have hne_t : (p.1 : ℝ) ≠ 0 := ht0.ne'
      have hne_γ : γ p.1 p.2.2 - γ p.1 p.2.1 ≠ 0 := by
        intro h0
        have hsub : ((p.1 : ℝ) : ℂ) * (p.2.2 - p.2.1) = 0 := by simp only [γ] at h0; linear_combination h0
        exact hp.2.2.2 (sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_left (Complex.ofReal_ne_zero.2 hne_t))).symm
      have hγ1 : ContinuousOn (fun q : unitInterval × ℂ × ℂ => γ q.1 q.2.1) (univ ×ˢ {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2}) := by
        unfold γ; fun_prop
      have hγ2 : ContinuousOn (fun q : unitInterval × ℂ × ℂ => γ q.1 q.2.2) (univ ×ˢ {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2}) := by
        unfold γ; fun_prop
      have hf1 : ContinuousWithinAt (fun q : unitInterval × ℂ × ℂ => f_ext (γ q.1 q.2.1)) _ p :=
        (hfext_c (γ p.1 p.2.1) (hK_Hbar (hγ_K p.1 p.2.1 hp.2.1))).comp (hγ1 p hp) (fun q hq => hK_Hbar (hγ_K q.1 q.2.1 hq.2.1))
      have hf2 : ContinuousWithinAt (fun q : unitInterval × ℂ × ℂ => f_ext (γ q.1 q.2.2)) _ p :=
        (hfext_c (γ p.1 p.2.2) (hK_Hbar (hγ_K p.1 p.2.2 hp.2.2.1))).comp (hγ2 p hp) (fun q hq => hK_Hbar (hγ_K q.1 q.2.2 hq.2.2.1))
      have hdiv := (hf2.sub hf1).div ((hγ2 p hp).sub (hγ1 p hp)) hne_γ
      refine hdiv.congr_of_eventuallyEq ?_ (by simp [Q, hne_t])
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.preimage continuous_subtype_val |>.preimage continuous_fst |>.mem_nhds ht0)] with q hqt
      simp [Q, hqt.ne']
  have hQ_ne : ∀ t z, z ∈ K → ∀ w, w ∈ K → z ≠ w → Q t z w ≠ 0 := fun t z hz w hw hzw => by
    by_cases ht0 : (t : ℝ) = 0
    · simp only [Q, if_pos ht0]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn N1_1.isOpen_H hf₀_d hf₀_bij.injOn (by simp [H])
    · simp only [Q, if_neg ht0]
      have hne_γ : γ t w ≠ γ t z := by
        intro heq
        have hsub : ((t : ℝ) : ℂ) * (w - z) = 0 := by simp only [γ] at heq; linear_combination heq
        exact hzw (sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_left (Complex.ofReal_ne_zero.2 ht0))).symm
      exact div_ne_zero (sub_ne_zero.2 (hK_inj.ne (hγ_K t w hw) (hγ_K t z hz) hne_γ)) (sub_ne_zero.2 hne_γ)
  have hQ_symm : ∀ t z w, Q t z w = Q t w z := fun t z w => by
    by_cases ht0 : (t : ℝ) = 0
    · simp [Q, ht0]
    · simp only [Q, if_neg ht0]; rw [← neg_sub (f_ext (γ t w)), ← neg_sub (γ t w), neg_div_neg_eq]
  obtain ⟨L_raw, hL_raw⟩ := N27_2.lift_pairs hK_inj Q hQ_cont hQ_ne hQ_symm
    (fun _ _ => by simp [Q]) (fun z w _ => by simp [Q, γ])
  -- Shift `L_raw` by the constant integer multiple `m * fullTurn` so its diagonal limit at `Complex.I` equals `a₀_arg Complex.I`!
  have hlim_I : ∃ l₀ : ℝ, Tendsto (fun w => L_raw Complex.I w) (𝓝[H \ {Complex.I}] Complex.I) (𝓝 l₀) ∧
      ArgOf l₀ (deriv f₀ Complex.I) := by
    -- On `H`, `L_raw` extends continuously to the diagonal via `Q` (`dd f₀`)!
    have hI_H : Complex.I ∈ H := by simp [H]
    have hdd_lim : Tendsto (fun w => (f₀ w - f₀ Complex.I) / (w - Complex.I)) (𝓝[H \ {Complex.I}] Complex.I) (𝓝 (deriv f₀ Complex.I)) := by
      have hd := (hf₀_d.differentiableAt (N1_1.isOpen_H.mem_nhds hI_H)).hasDerivAt.tendsto_slope_zero
      have h1 : Tendsto (fun w => (w - Complex.I)⁻¹ • (f₀ w - f₀ Complex.I)) (𝓝[≠] Complex.I) (𝓝 (deriv f₀ Complex.I)) :=
        hasDerivAt_iff_tendsto_slope.1 (hf₀_d.differentiableAt (N1_1.isOpen_H.mem_nhds hI_H)).hasDerivAt
      exact (h1.mono_left (nhdsWithin_mono _ fun _ hw => hw.2)).congr' (eventually_mem_nhdsWithin.mono fun w _ => by
        simp [smul_eq_mul, div_eq_inv_mul])
    have hd_ne : deriv f₀ Complex.I ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn N1_1.isOpen_H hf₀_d hf₀_bij.injOn hI_H
    -- Near `I`, `(f₀ w - f₀ I) / (w - I)` lies in a small ball around `deriv f₀ I`, so `L_raw I w` stays within `< π` of a unique `l₀`!
    obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.isOpen_iff.1 N1_1.isOpen_H Complex.I hI_H
    obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.1 hdd_lim (‖deriv f₀ Complex.I‖ / 2) (half_pos (norm_pos_iff.2 hd_ne))
    let r₁ := min ρ δ
    have hr₁ : 0 < r₁ := lt_min hρ hδ
    let w₁ : ℂ := Complex.I + ((r₁ / 2 : ℝ) : ℂ) * Complex.I
    have hw₁_in : w₁ ∈ Metric.ball Complex.I r₁ ∩ (H \ {Complex.I}) :=
      ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (half_pos hr₁).le]; exact half_lt_self hr₁,
       hρ_ball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (half_pos hr₁).le]; exact lt_of_lt_of_le (half_lt_self hr₁) (min_le_left _ _)),
       fun h => by have := sub_eq_zero.2 h; simp [w₁] at this; linarith [half_pos hr₁]⟩
    -- Use `Circle.exp` local section around `deriv f₀ I` to get `l₀` with `ArgOf l₀ (deriv f₀ I)` and `L_raw I w → l₀`!
    let α_loc : ℂ → ℝ := fun w => ((f₀ w - f₀ Complex.I) / (w - Complex.I) / deriv f₀ Complex.I).arg
    have hα_cont : ContinuousOn α_loc (Metric.ball Complex.I r₁ \ {Complex.I}) := fun w hw => by
      have hwH : w ∈ H := hρ_ball (Metric.ball_subset_ball (min_le_left _ _) hw.1)
      have hdist : dist ((f₀ w - f₀ Complex.I) / (w - Complex.I)) (deriv f₀ Complex.I) < ‖deriv f₀ Complex.I‖ / 2 :=
        hδ_lim ⟨hwH, hw.2⟩ (lt_of_lt_of_le hw.1 (min_le_right _ _))
      have hslit : (f₀ w - f₀ Complex.I) / (w - Complex.I) / deriv f₀ Complex.I ∈ Complex.slitPlane := by
        left
        have h1 : ‖(f₀ w - f₀ Complex.I) / (w - Complex.I) / deriv f₀ Complex.I - 1‖ < 1 / 2 := by
          rw [div_sub_one hd_ne, norm_div, ← dist_eq_norm, div_lt_iff₀ (norm_pos_iff.2 hd_ne)]
          linarith
        have hre : |(f₀ w - f₀ Complex.I) / (w - Complex.I) / deriv f₀ Complex.I - 1|.re < 1 / 2 :=
          lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
        have := (abs_lt.1 hre).1
        simp only [Complex.sub_re, Complex.one_re] at this; linarith
      exact (Complex.continuousAt_arg hslit).comp_continuousWithinAt
        ((((hf₀_d.continuousOn.continuousAt (N1_1.isOpen_H.mem_nhds hwH)).sub continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hw.2)).div_const _).continuousWithinAt
    have hdiff_c : ContinuousOn (fun w => L_raw Complex.I w - α_loc w) (Metric.ball Complex.I r₁ \ {Complex.I}) :=
      (hL_raw.1.comp (continuousOn_const.prodMk continuousOn_id)
        (fun w hw => ⟨Or.inl hI_H, Or.inl (hρ_ball (Metric.ball_subset_ball (min_le_left _ _) hw.1)), Ne.symm hw.2⟩)).sub hα_cont
    let c₀ : ℝ := L_raw Complex.I w₁ - α_loc w₁
    have hconst_w : ∀ w ∈ Metric.ball Complex.I r₁ \ {Complex.I}, L_raw Complex.I w - α_loc w = c₀ := fun w hw => by
      have hconn : IsPreconnected (Metric.ball Complex.I r₁ \ {Complex.I}) :=
        (isConnected_open_ball_diff_pt hr₁ (Metric.mem_ball_self hr₁)).isPreconnected
      have hdiff_int : ∀ u ∈ Metric.ball Complex.I r₁ \ {Complex.I}, ∃ m : ℤ,
          (L_raw Complex.I u - α_loc u) - (deriv f₀ Complex.I).arg = m * fullTurn := fun u hu => by
        have huH : u ∈ H := hρ_ball (Metric.ball_subset_ball (min_le_left _ _) hu.1)
        have h1 : ArgOf (L_raw Complex.I u) ((f₀ u - f₀ Complex.I) / (u - Complex.I)) := by
          simpa only [hfext_eq hI_H, hfext_eq huH] using (hL_raw.2 Complex.I (Or.inl hI_H) u (Or.inl huH) (Ne.symm hu.2)).1
        have hq_ne : (f₀ u - f₀ Complex.I) / (u - Complex.I) ≠ 0 := h1.1
        have h2 : ArgOf (α_loc u + (deriv f₀ Complex.I).arg) ((f₀ u - f₀ Complex.I) / (u - Complex.I)) := by
          have hp := N29_1.argOf_product (N6_4.argOf_arg (div_ne_zero hq_ne hd_ne)) (N6_4.argOf_arg hd_ne)
          rwa [div_mul_cancel₀ _ hd_ne] at hp
        obtain ⟨m, hm⟩ := argOf_eq_add_zsmul h1 h2
        exact ⟨m, by linarith⟩
      have h1 := N29_1.connected_turn_constant hconn (hdiff_c.sub continuousOn_const) hdiff_int hw ⟨hw₁_in.1, hw₁_in.2.2⟩
      linarith
    have hα_lim : Tendsto α_loc (𝓝[H \ {Complex.I}] Complex.I) (𝓝 0) := by
      have h1 : Tendsto (fun w => (f₀ w - f₀ Complex.I) / (w - Complex.I) / deriv f₀ Complex.I)
          (𝓝[H \ {Complex.I}] Complex.I) (𝓝 1) := by
        simpa [div_self hd_ne] using hdd_lim.div_const (deriv f₀ Complex.I)
      have h2 := (Complex.continuousAt_arg (show (1 : ℂ) ∈ Complex.slitPlane by left; norm_num)).tendsto.comp h1
      simpa [Complex.arg_one] using h2
    refine ⟨c₀, ?_, ?_⟩
    · have hlim_c : Tendsto (fun w => c₀ + α_loc w) (𝓝[H \ {Complex.I}] Complex.I) (𝓝 c₀) := by
        simpa using tendsto_const_nhds.add hα_lim
      refine hlim_c.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)), self_mem_nhdsWithin]
        with w hwb hwH
      linarith [hconst_w w ⟨hwb, hwH.2⟩]
    · have h1 : ArgOf (L_raw Complex.I w₁) ((f₀ w₁ - f₀ Complex.I) / (w₁ - Complex.I)) := by
        simpa only [hfext_eq hI_H, hfext_eq hw₁_in.2.1] using
          (hL_raw.2 Complex.I (Or.inl hI_H) w₁ (Or.inl hw₁_in.2.1) (Ne.symm hw₁_in.2.2)).1
      have h2 : ArgOf (α_loc w₁ + (deriv f₀ Complex.I).arg) ((f₀ w₁ - f₀ Complex.I) / (w₁ - Complex.I)) := by
        have hp := N29_1.argOf_product (N6_4.argOf_arg (div_ne_zero h1.1 hd_ne)) (N6_4.argOf_arg hd_ne)
        rwa [div_mul_cancel₀ _ hd_ne] at hp
      obtain ⟨m, hm⟩ := argOf_eq_add_zsmul h1 h2
      have hc₀_eq : c₀ = (deriv f₀ Complex.I).arg + m * fullTurn := by dsimp [c₀]; linarith
      rw [hc₀_eq]
      exact WindSwapBase.argOf_add_turn (N6_4.argOf_arg hd_ne) m
  obtain ⟨l₀, hl₀_lim, hl₀_arg⟩ := hlim_I
  have ha₀_I : ArgOf (a₀_arg Complex.I) (deriv f₀ Complex.I) := ha₀_l.2 Complex.I (by simp [H])
  obtain ⟨n₀, hn₀⟩ := argOf_eq_add_zsmul ha₀_I hl₀_arg
  let L_f : ℂ → ℂ → ℝ := fun z w => L_raw z w + (n₀ : ℝ) * fullTurn
  have hLf_pair : PairLift K f_ext L_f := by
    refine ⟨hL_raw.1.add continuousOn_const, fun z hz w hw hne => ?_⟩
    exact ⟨WindSwapBase.argOf_add_turn (hL_raw.2 z hz w hw hne).1 n₀,
      by simp only [L_f, (hL_raw.2 z hz w hw hne).2]⟩
  refine ⟨L_f, hLf_pair, fun z hz => ?_⟩
  -- For any `z ∈ H`, `L_f z w` tends to a continuous function `g(z)` on convex `H` with `ArgOf (g z) (deriv f₀ z)` and `g I = a₀_arg I`,
  -- hence `g z = a₀_arg z` everywhere on `H` by connectedness of `H`!
  have hlim_all : ∀ z' ∈ H, ∃ l' : ℝ, Tendsto (fun w => L_f z' w) (𝓝[H \ {z'}] z') (𝓝 l') ∧
      ArgOf l' (deriv f₀ z') ∧ ContinuousAt (fun u => if hu : u ∈ H then
        limUnder (𝓝[H \ {u}] u) (fun w => L_f u w) else 0) z' := by
    intro z' hz'
    -- Same local section argument around `z'`: `L_f u w - α(u, w)` is constant on `ball z' r' × ball z' r' \ Δ`!
    have hd_ne : deriv f₀ z' ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn N1_1.isOpen_H hf₀_d hf₀_bij.injOn hz'
    have hdd_cont := N4_2.continuousOn_dd N1_1.isOpen_H hf₀_d
    have hdd_at : ContinuousAt (fun q : ℂ × ℂ => N4_2.dd f₀ q.1 q.2) (z', z') :=
      hdd_cont.continuousAt ((N1_1.isOpen_H.prod N1_1.isOpen_H).mem_nhds ⟨hz', hz'⟩)
    obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.isOpen_iff.1 N1_1.isOpen_H z' hz'
    obtain ⟨δ, hδ, hδ_dd⟩ := Metric.continuousAt_iff.1 hdd_at (‖deriv f₀ z'‖ / 2) (half_pos (norm_pos_iff.2 hd_ne))
    let r₁ := min ρ δ
    have hr₁ : 0 < r₁ := lt_min hρ hδ
    let U₁ := Metric.ball z' r₁
    have hU₁_H : U₁ ⊆ H := (Metric.ball_subset_ball (min_le_left _ _)).trans hρ_ball
    let α₂ : ℂ × ℂ → ℝ := fun q => (N4_2.dd f₀ q.1 q.2 / deriv f₀ z').arg
    have hα₂_cont : ContinuousOn α₂ (U₁ ×ˢ U₁) := fun q hq => by
      have hdist : dist (N4_2.dd f₀ q.1 q.2) (deriv f₀ z') < ‖deriv f₀ z'‖ / 2 := by
        have hdd_z : N4_2.dd f₀ z' z' = deriv f₀ z' := by simp [N4_2.dd]
        rw [← hdd_z]
        exact hδ_dd (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le hq.1 (min_le_right _ _), lt_of_lt_of_le hq.2 (min_le_right _ _)⟩)
      have hslit : N4_2.dd f₀ q.1 q.2 / deriv f₀ z' ∈ Complex.slitPlane := by
        left
        have h1 : ‖N4_2.dd f₀ q.1 q.2 / deriv f₀ z' - 1‖ < 1 / 2 := by
          rw [div_sub_one hd_ne, norm_div, ← dist_eq_norm, div_lt_iff₀ (norm_pos_iff.2 hd_ne)]; linarith
        have := (abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm _) h1)).1
        simp only [Complex.sub_re, Complex.one_re] at this; linarith
      exact (Complex.continuousAt_arg hslit).comp_continuousWithinAt
        ((hdd_cont.continuousAt ((N1_1.isOpen_H.prod N1_1.isOpen_H).mem_nhds ⟨hU₁_H hq.1, hU₁_H hq.2⟩)).div_const _).continuousWithinAt
    let w₁ : ℂ := z' + ((r₁ / 2 : ℝ) : ℂ) * Complex.I
    have hw₁_U : w₁ ∈ U₁ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (half_pos hr₁).le]; exact half_lt_self hr₁
    have hw₁_ne : z' ≠ w₁ := fun h => by
      have := sub_eq_zero.2 h.symm; simp [w₁] at this; linarith [half_pos hr₁]
    let c_loc : ℝ := L_f z' w₁ - α₂ (z', w₁)
    -- `L_f u w = c_loc + α₂ (u, w)` on `(U₁ ×ˢ U₁) \ Δ`!
    have heq_loc : ∀ u ∈ U₁, ∀ w ∈ U₁, u ≠ w → L_f u w = c_loc + α₂ (u, w) := fun u hu w hw huw => by
      -- Connectedness of `(U₁ ×ˢ U₁) \ Δ` (every pair `(u, w)` connects to `(z', w₁)` via 2 steps off diagonal)!
      have hconn_off : ∀ a ∈ U₁, ∀ b ∈ U₁, a ≠ b → ∀ c ∈ U₁, c ≠ a → L_f a b - α₂ (a, b) = L_f a c - α₂ (a, c) := fun a ha b hb hab c hc hca => by
        have hconn := (isConnected_open_ball_diff_pt hr₁ ha).isPreconnected
        have hcont_a : ContinuousOn (fun v => L_f a v - α₂ (a, v)) (U₁ \ {a}) :=
          (hLf_pair.1.comp (continuousOn_const.prodMk continuousOn_id)
            (fun v hv => ⟨Or.inl (hU₁_H ha), Or.inl (hU₁_H hv.1), Ne.symm hv.2⟩)).sub
            (hα₂_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun v hv => ⟨ha, hv.1⟩))
        have hint_a : ∀ v ∈ U₁ \ {a}, ∃ m : ℤ, (L_f a v - α₂ (a, v)) - (deriv f₀ z').arg = m * fullTurn := fun v hv => by
          have h1 : ArgOf (L_f a v) (N4_2.dd f₀ a v) := by
            simpa [N4_2.dd, if_neg (Ne.symm hv.2), hfext_eq (hU₁_H ha), hfext_eq (hU₁_H hv.1)] using
              (hLf_pair.2 a (Or.inl (hU₁_H ha)) v (Or.inl (hU₁_H hv.1)) (Ne.symm hv.2)).1
          have h2 : ArgOf (α₂ (a, v) + (deriv f₀ z').arg) (N4_2.dd f₀ a v) := by
            have hp := N29_1.argOf_product (N6_4.argOf_arg (div_ne_zero h1.1 hd_ne)) (N6_4.argOf_arg hd_ne)
            rwa [div_mul_cancel₀ _ hd_ne] at hp
          obtain ⟨m, hm⟩ := argOf_eq_add_zsmul h1 h2
          exact ⟨m, by linarith⟩
        have h1 := N29_1.connected_turn_constant hconn (hcont_a.sub continuousOn_const) hint_a ⟨hb, hab.symm⟩ ⟨hc, hca⟩
        linarith
      have hsymm : ∀ a ∈ U₁, ∀ b ∈ U₁, a ≠ b → L_f a b - α₂ (a, b) = L_f b a - α₂ (b, a) := fun a ha b hb hab => by
        rw [(hLf_pair.2 a (Or.inl (hU₁_H ha)) b (Or.inl (hU₁_H hb)) hab).2]
        have hdd_s : N4_2.dd f₀ a b = N4_2.dd f₀ b a := by
          simp only [N4_2.dd, if_neg hab, if_neg hab.symm]
          rw [← neg_sub (f₀ b), ← neg_sub b, neg_div_neg_eq]
        simp [α₂, hdd_s]
      have hlink : L_f u w - α₂ (u, w) = c_loc := by
        by_cases huz : u = z'
        · subst huz; exact hconn_off z' (Metric.mem_ball_self hr₁) w hw huw.symm w₁ hw₁_U hw₁_ne.symm
        · by_cases hwz : w = z'
          · subst hwz
            rw [hsymm u hu z' (Metric.mem_ball_self hr₁) huw]
            exact hconn_off z' (Metric.mem_ball_self hr₁) u hu huz w₁ hw₁_U hw₁_ne.symm
          · calc L_f u w - α₂ (u, w) = L_f u z' - α₂ (u, z') := hconn_off u hu w hw huw.symm z' (Metric.mem_ball_self hr₁) (Ne.symm huz)
              _ = L_f z' u - α₂ (z', u) := hsymm u hu z' (Metric.mem_ball_self hr₁) huz
              _ = c_loc := hconn_off z' (Metric.mem_ball_self hr₁) u hu huz w₁ hw₁_U hw₁_ne.symm
      linarith
    have hlim_u : ∀ u ∈ U₁, Tendsto (fun w => L_f u w) (𝓝[H \ {u}] u) (𝓝 (c_loc + α₂ (u, u))) := fun u hu => by
      have h1 : Tendsto (fun w => c_loc + α₂ (u, w)) (𝓝[H \ {u}] u) (𝓝 (c_loc + α₂ (u, u))) :=
        tendsto_const_nhds.add ((hα₂_cont.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hu, hu⟩)).tendsto.comp
          (tendsto_const_nhds.prodMk (tendsto_id.mono_left nhdsWithin_le_nhds)))
      refine h1.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hu), self_mem_nhdsWithin] with w hwb hwH
      exact (heq_loc u hu w hwb (Ne.symm hwH.2)).symm
    have hα₂_0 : α₂ (z', z') = 0 := by simp [α₂, N4_2.dd, div_self hd_ne, Complex.arg_one]
    have hlim_z' : Tendsto (fun w => L_f z' w) (𝓝[H \ {z'}] z') (𝓝 c_loc) := by
      simpa [hα₂_0] using hlim_u z' (Metric.mem_ball_self hr₁)
    refine ⟨c_loc, hlim_z', ?_, ?_⟩
    · have h1 : ArgOf (L_f z' w₁) (N4_2.dd f₀ z' w₁) := by
        simpa [N4_2.dd, if_neg hw₁_ne, hfext_eq hz', hfext_eq (hU₁_H hw₁_U)] using
          (hLf_pair.2 z' (Or.inl hz') w₁ (Or.inl (hU₁_H hw₁_U)) hw₁_ne).1
      have h2 : ArgOf (α₂ (z', w₁) + (deriv f₀ z').arg) (N4_2.dd f₀ z' w₁) := by
        have hp := N29_1.argOf_product (N6_4.argOf_arg (div_ne_zero h1.1 hd_ne)) (N6_4.argOf_arg hd_ne)
        rwa [div_mul_cancel₀ _ hd_ne] at hp
      obtain ⟨m, hm⟩ := argOf_eq_add_zsmul h1 h2
      have hc_eq : c_loc = (deriv f₀ z').arg + m * fullTurn := by dsimp [c_loc]; linarith
      rw [hc_eq]; exact WindSwapBase.argOf_add_turn (N6_4.argOf_arg hd_ne) m
    · have hc_diag : ContinuousAt (fun u => c_loc + α₂ (u, u)) z' :=
        continuousAt_const.add ((hα₂_cont.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₁⟩)).comp
          (continuousAt_id.prodMk continuousAt_id))
      refine hc_diag.congr ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)] with u hu
      haveI : (𝓝[H \ {u}] u).NeBot := nhdsWithin_H_diff_singleton_neBot (hU₁_H hu)
      simp only [dif_pos (hU₁_H hu), (hlim_u u hu).limUnder_eq]
  let g_diag : ℂ → ℝ := fun u => if _ : u ∈ H then limUnder (𝓝[H \ {u}] u) (fun w => L_f u w) else 0
  have hg_cont : ContinuousOn (fun u => g_diag u - a₀_arg u) H :=
    (fun u hu => (hlim_all u hu).choose_spec.2.2.continuousWithinAt).sub ha₀_l.1
  have hg_int : ∀ u ∈ H, ∃ m : ℤ, g_diag u - a₀_arg u = m * fullTurn := fun u hu => by
    obtain ⟨l', hl', hl'_arg, _⟩ := hlim_all u hu
    haveI : (𝓝[H \ {u}] u).NeBot := nhdsWithin_H_diff_singleton_neBot hu
    have hg_eq : g_diag u = l' := by simp only [g_diag, dif_pos hu, hl'.limUnder_eq]
    rw [hg_eq]
    obtain ⟨m, hm⟩ := argOf_eq_add_zsmul hl'_arg (ha₀_l.2 u hu)
    exact ⟨m, by linarith⟩
  have hg_I : g_diag Complex.I - a₀_arg Complex.I = 0 := by
    haveI : (𝓝[H \ {Complex.I}] Complex.I).NeBot := nhdsWithin_H_diff_singleton_neBot (by simp [H])
    have hlim_I' : Tendsto (fun w => L_f Complex.I w) (𝓝[H \ {Complex.I}] Complex.I) (𝓝 (l₀ + (n₀ : ℝ) * fullTurn)) :=
      hl₀_lim.add tendsto_const_nhds
    have h1 : g_diag Complex.I = l₀ + (n₀ : ℝ) * fullTurn := by
      simp only [g_diag, dif_pos (show Complex.I ∈ H by simp [H]), hlim_I'.limUnder_eq]
    rw [h1]; linarith
  have hconst := N29_1.connected_turn_constant (convex_halfSpace_im_gt 0).isPreconnected hg_cont hg_int hz (by simp [H])
  have heq_z : g_diag z = a₀_arg z := sub_eq_zero.1 (hconst.trans hg_I)
  obtain ⟨l', hl', _, _⟩ := hlim_all z hz
  haveI : (𝓝[H \ {z}] z).NeBot := nhdsWithin_H_diff_singleton_neBot hz
  have hl'_eq : l' = a₀_arg z := by
    have : g_diag z = l' := by simp only [g_diag, dif_pos hz, hl'.limUnder_eq]
    exact this.symm.trans heq_z
  rwa [hl'_eq] at hl'

/-! ### 5. Post-cut segment reparameterization and tip-secant helpers -/

/-- Mapping a simple curve by a map continuous and injective on a compact superset of its trace
produces a simple curve. -/
theorem simple_map_of_injOn {c : Curve} {g : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hg : ContinuousOn g K) (hinj : InjOn g K)
    (hsimp : c.Simple) : (c.map g).Simple := by
  rw [N17_2Chart.map_eq hK hc hg]
  refine N4_5B.simple_ofRaw fun u₁ u₂ he => ?_
  have h1 := hinj (hc (N17_2Chart.rep_mem_trace c u₁)) (hc (N17_2Chart.rep_mem_trace c u₂)) he
  rw [← N17_2Chart.run_coe c u₁, ← N17_2Chart.run_coe c u₂] at h1
  exact Subtype.ext (hsimp u₁.2 u₂.2 h1)

/-- Start point of a mapped curve `c.map g` when `g` is continuous on a compact superset `K` of `c.trace`. -/
theorem start_map_of_continuousOn {c : Curve} {g : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hg : ContinuousOn g K) :
    (c.map g).start = g c.start := by
  rw [N17_2Chart.map_eq hK hc hg, N4_3Rep.start_ofRaw]
  change g (c.rep 0) = g (c.run 0)
  rw [N17_2Chart.run_coe]

/-- Exact properties of `S_1.liftedFuture s_1` and `S_1.zipChart s_1` for an infinite-lifetime
simple interior generated stage `S_1` at positive capacity time `s_1 > 0`. -/
theorem stage_liftedFuture_props {S_1 : Stage} {s_1 : ℝ≥0}
    (hS1 : S_1.generated ∧ Continuous S_1.W ∧ S_1.W 0 = 0 ∧ S_1.life = ⊤ ∧
      S_1.path.Simple ∧ halfChord S_1.path ∧ MapsTo S_1.path.run (Ioo 0 1) half)
    (hs1 : 0 < s_1) :
    let lf := S_1.liftedFuture s_1
    lf.start = pt 0 ∧ lf.trace ⊆ closure half ∧ lf.Simple ∧
    lf.map (S_1.zipChart s_1) = S_1.future s_1 ∧
    ContinuousOn (S_1.zipChart s_1) (closure half) ∧
    (∀ z ∈ H, S_1.zipChart s_1 (pt z) = pt (S_1.unzip s_1 z)) ∧
    (∀ p ∈ lf.trace, p ∈ Set.range realPt → p = pt 0) ∧
    (S_1.future s_1).trace ⊆ S_1.path.trace := by
  intro lf
  let V : ℝ → ℝ := S_1.toDrive.realDriver
  have hV : Continuous V := hS1.2.1.comp continuous_real_toNNReal
  have hV0 : V 0 = 0 := by simp [V, Drive.realDriver, hS1.2.2.1]
  have hγ : IsLoewnerTrace V (fun u => S_1.η u.toNNReal) :=
    ⟨by simpa using hS1.1.1.1,
     (N2_5.continuous_eta_of_generated hS1.1).comp continuous_real_toNNReal |>.continuousOn,
     fun t ht => by
       have hfh := fwdHull_eq_fillH_alive (a := S_1) (t := t.toNNReal) hS1.1 (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top)
       simpa only [Real.coe_toNNReal t ht, Stage.track, V, Drive.realDriver,
         show (fun u : ℝ => S_1.η u.toNNReal) '' Icc 0 t = S_1.η '' Icc 0 t.toNNReal by
           ext z; constructor
           · rintro ⟨u, hu, rfl⟩; exact ⟨u.toNNReal, ⟨zero_le, Real.toNNReal_le_toNNReal hu.2⟩, rfl⟩
           · rintro ⟨r, hr, rfl⟩; exact ⟨(r : ℝ), ⟨r.coe_nonneg, (NNReal.coe_le_coe.2 hr.2).trans_eq (Real.coe_toNNReal t ht)⟩, by simp⟩] using hfh⟩
  -- Build the shifted generated stage `b` with driver `b.W u = S_1.W (s_1 + u) - S_1.W s_1` and `b.life = ⊤`!
  have hsh := hγ.isLoewnerTrace_shift_and_extendFrom hV hV0 s_1.coe_nonneg
  let b : Stage :=
    { W := fun u => S_1.W (s_1 + u) - S_1.W s_1
      life := ⊤
      η := fun u => (QuantumZipper.RS.shiftDrive V s_1 |> fun V' =>
        if u = 0 then 0 else QuantumZipper.fwdMap V s_1 (S_1.η (s_1 + u))) }
  -- More directly: use the exact trace `η_sh` from `hsh.1` (`IsLoewnerTrace (shiftDrive V s_1) η_sh`)!
  obtain ⟨η_sh, hη_sh_trace, hη_sh_ext⟩ : ∃ η_sh : ℝ → ℂ,
      IsLoewnerTrace (QuantumZipper.RS.shiftDrive V s_1) η_sh ∧
      ∀ r : ℝ, 0 ≤ r → extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V s_1) (η_sh r) = S_1.η (s_1 + r.toNNReal) := by
    refine ⟨_, hsh.1, fun r hr => ?_⟩
    have h1 := hsh.2 r hr
    have hadd : ((s_1 : ℝ) + r).toNNReal = s_1 + r.toNNReal := by
      apply NNReal.eq; rw [NNReal.coe_add, Real.coe_toNNReal _ (add_nonneg s_1.coe_nonneg hr), Real.coe_toNNReal _ hr]
    rwa [hadd] at h1
  let b_st : Stage :=
    { W := fun u => S_1.W (s_1 + u) - S_1.W s_1
      life := ⊤
      η := fun u => η_sh (u : ℝ) }
  have hb_W : Continuous b_st.W := (hS1.2.1.comp (continuous_const.add continuous_id)).sub continuous_const
  have hb_0 : b_st.W 0 = 0 := by simp [b_st]
  have hb_drv : b_st.toDrive.realDriver = QuantumZipper.RS.shiftDrive V s_1 := by
    funext r
    simp only [Drive.realDriver, b_st, QuantumZipper.RS.shiftDrive, V]
    by_cases hr : 0 ≤ r
    · have hadd : ((s_1 : ℝ) + r).toNNReal = s_1 + r.toNNReal := by
        apply NNReal.eq; rw [NNReal.coe_add, Real.coe_toNNReal _ (add_nonneg s_1.coe_nonneg hr), Real.coe_toNNReal _ hr]
      simp [hadd]
    · have hr0 : r.toNNReal = 0 := Real.toNNReal_of_nonpos (le_of_not_ge hr)
      have hsr : ((s_1 : ℝ) + r).toNNReal ≤ s_1 := by
        rw [Real.toNNReal_le_iff_le_coe]; linarith
      -- Wait: `shiftDrive` is only evaluated on `r ≥ 0`; for `r < 0` we only need `EqOn` on `Ici 0`!
      simp [hr0]
  -- Actually build `b_st` with `Stage.generated` directly from `hη_sh_trace` (note `IsGeneratingTrace` only checks `t ≥ 0`!)
  have hb_gen : b_st.generated := by
    have hη_cont : Continuous b_st.η :=
      hη_sh_trace.2.1.comp_continuous NNReal.continuous_coe fun u => u.coe_nonneg
    have hη_Hbar : ∀ u : ℝ≥0, b_st.η u ∈ Hbar := fun u => by
      -- Every point of a Loewner trace lies in `Hbar`!
      have h0 : u = 0 → b_st.η u ∈ Hbar := fun h => by simp [b_st, h, hη_sh_trace.1, Hbar]
      by_cases hu : u = 0
      · exact h0 hu
      · have hpos : 0 < u := pos_iff_ne_zero.2 hu
        have hS1_H : S_1.η (s_1 + u) ∈ H \ QuantumZipper.fwdHull V s_1 := by
          have hu_H := eta_mem_H_of_pos hS1.1 hS1.2.1 hS1.2.2.1 hS1.2.2.2.1 hS1.2.2.2.2.1 hS1.2.2.2.2.2.1 hS1.2.2.2.2.2.2 (add_pos_of_pos_of_nonneg hs1 zero_le)
          refine ⟨hu_H, fun hmem => ?_⟩
          rw [hγ.2.2 s_1 s_1.coe_nonneg] at hmem
          -- `S_1.η (s_1 + u)` cannot be in `fillH (S_1.track s_1)` since `S_1.path` is simple and reaches `∞`!
          have hnot_tr : S_1.η (s_1 + u) ∉ S_1.track s_1 := by
            rintro ⟨r, hr, hreq⟩
            have h1 := run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 r
            have h2 := run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 (s_1 + u)
            have hcl_eq := hS1.2.2.2.2.1 (StrongMarkov.cl_mem S_1 r) (StrongMarkov.cl_mem S_1 (s_1 + u))
              (h1.trans ((congrArg pt hreq).trans h2.symm))
            have htr_eq : S_1.track r = S_1.track (s_1 + u) := by
              have hcl_lt : r < s_1 + u := lt_of_le_of_lt hr.2 (lt_add_of_pos_right s_1 hpos)
              -- Strict monotonicity of `cl` on a simple infinite-lifetime stage!
              have hsub1 : S_1.track r ⊆ S_1.track (s_1 + u) := image_mono (Icc_subset_Icc_right hcl_lt.le)
              have hsub2 : S_1.track (s_1 + u) ⊆ S_1.track r := by
                rintro _ ⟨v, hv, rfl⟩
                have hcl_v : StrongMarkov.cl S_1 v ≤ StrongMarkov.cl S_1 r :=
                  (StrongMarkov.cl_mono S_1 hv.2).trans_eq hcl_eq.symm
                rcases eq_or_lt_of_le (show (0 : ℝ) ≤ StrongMarkov.cl S_1 v from (StrongMarkov.cl_mem S_1 v).1) with h0v | hposv
                · exact ⟨0, ⟨le_rfl, zero_le⟩, by
                    have h1' := run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 v
                    rw [← h0v, hS1.2.2.2.2.2.1.1] at h1'
                    have : S_1.η v = 0 := OnePoint.coe_injective h1'.symm
                    rw [this, hS1.1.1.1]⟩
                · obtain ⟨w, hw_le, hw_eq⟩ := exists_eta_le_of_le_cl hS1.1 hS1.2.1 hS1.2.2.1 hS1.2.2.2.1 hS1.2.2.2.2.1 hcl_v hposv
                  have he : S_1.η v = S_1.η w := OnePoint.coe_injective ((run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 v).symm.trans hw_eq)
                  exact ⟨w, ⟨zero_le, hw_le⟩, he.symm⟩
              exact Subset.antisymm hsub1 hsub2
            exact (lt_of_le_of_lt hr.2 (lt_add_of_pos_right s_1 hpos)).ne
              (N4_6PrefixGeom.time_eq_of_track_eq hS1.1 hS1.2.1 hS1.2.2.1 (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top) (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top) htr_eq)
          -- `S_1.η '' Ici (s_1 + u)` is connected, unbounded, stays in `H`, and misses `S_1.track s_1`!
          have hfut_H : ∀ v : ℝ≥0, s_1 < v → S_1.η v ∈ H ∧ S_1.η v ∉ S_1.track s_1 := fun v hv => by
            refine ⟨eta_mem_H_of_pos hS1.1 hS1.2.1 hS1.2.2.1 hS1.2.2.2.1 hS1.2.2.2.2.1 hS1.2.2.2.2.2.1 hS1.2.2.2.2.2.2 (hs1.trans hv), ?_⟩
            rintro ⟨r, hr, hreq⟩
            have hcl_eq := hS1.2.2.2.2.1 (StrongMarkov.cl_mem S_1 r) (StrongMarkov.cl_mem S_1 v)
              ((run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 r).trans ((congrArg pt hreq).trans (run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 v).symm))
            have hsub1 : S_1.track r ⊆ S_1.track v := image_mono (Icc_subset_Icc_right (hr.2.trans_lt hv).le)
            have hsub2 : S_1.track v ⊆ S_1.track r := by
              rintro _ ⟨w, hw, rfl⟩
              have hcl_w : StrongMarkov.cl S_1 w ≤ StrongMarkov.cl S_1 r := (StrongMarkov.cl_mono S_1 hw.2).trans_eq hcl_eq.symm
              rcases eq_or_lt_of_le (show (0 : ℝ) ≤ StrongMarkov.cl S_1 w from (StrongMarkov.cl_mem S_1 w).1) with h0w | hposw
              · exact ⟨0, ⟨le_rfl, zero_le⟩, by
                  have h1' := run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 w; rw [← h0w, hS1.2.2.2.2.2.1.1] at h1'
                  rw [OnePoint.coe_injective h1'.symm, hS1.1.1.1]⟩
              · obtain ⟨w', hw'_le, hw'_eq⟩ := exists_eta_le_of_le_cl hS1.1 hS1.2.1 hS1.2.2.1 hS1.2.2.2.1 hS1.2.2.2.2.1 hcl_w hposw
                exact ⟨w', ⟨zero_le, hw'_le⟩, (OnePoint.coe_injective ((run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 w).symm.trans hw'_eq)).symm⟩
            exact (hr.2.trans_lt hv).ne (N4_6PrefixGeom.time_eq_of_track_eq hS1.1 hS1.2.1 hS1.2.2.1
              (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top) (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top) (Subset.antisymm hsub1 hsub2))
          have hconn_fut : IsPreconnected (S_1.η '' Ici (s_1 + u)) :=
            isPreconnected_Ici.image S_1.η (N2_5.continuous_eta_of_generated hS1.1).continuousOn
          have hsub_compl : S_1.η '' Ici (s_1 + u) ⊆ H \ closure (S_1.track s_1) := by
            rintro _ ⟨v, hv, rfl⟩
            have hvgt : s_1 < v := (lt_add_of_pos_right s_1 hpos).trans_le hv
            have hc_tr : IsClosed (S_1.track s_1) := (isCompact_Icc.image (N2_5.continuous_eta_of_generated hS1.1)).isClosed
            rw [hc_tr.closure_eq]
            exact hfut_H v hvgt
          -- Since `S_1.path.run 1 = pole`, `S_1.η '' Ici (s_1 + u)` is unbounded, contradicting `S_1.η (s_1 + u) ∈ fillH (S_1.track s_1)`!
          have hunbd : ¬ Bornology.IsBounded (S_1.η '' Ici (s_1 + u)) := by
            intro hbd
            obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
            have hlim_pole : Tendsto (fun t : ℝ≥0 => pt (S_1.η t)) atTop (𝓝 pole) := by
              have h1 := ((N17_2Window.continuous_run S_1.path).tendsto 1).comp
                (tendsto_atTop_of_geom_le ?_ ?_) -- Wait: use `S_1.fromTime 1 = pole` directly!
              exact by
                have hc : Continuous (fun r : unitInterval => S_1.fromTime r.1) :=
                  (N4_3Start.fromTime_continuousOn hS1.1).comp_continuous continuous_subtype_val fun r => r.2
                have hlim1 : Tendsto (fun t : ℝ≥0 => (⟨(t : ℝ) / (1 + (t : ℝ)),
                    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩⟩ : unitInterval)) atTop (𝓝 1) := by
                  rw [tendsto_subtype_rng]
                  have hinv : Tendsto (fun t : ℝ≥0 => 1 - 1 / (1 + (t : ℝ))) atTop (𝓝 (1 - 0)) :=
                    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
                      (tendsto_atTop_add_const_left _ 1 NNReal.tendsto_coe_atTop))
                  simpa only [sub_zero] using hinv.congr fun t => by field_simp; ring
                have hlim2 := (hc.tendsto 1).comp hlim1
                have h1p : S_1.fromTime 1 = pole := by simp [Stage.fromTime, Stage.endPoint, hS1.2.2.2.1]
                rw [h1p] at hlim2
                exact hlim2.congr fun t => by
                  have hlt1 : (t : ℝ) / (1 + (t : ℝ)) < 1 := (div_lt_one (by positivity)).2 (by linarith)
                  simp only [Stage.fromTime, if_pos hlt1]
                  congr 2; apply NNReal.eq
                  rw [Real.coe_toNNReal _ (div_nonneg (div_nonneg t.coe_nonneg (by positivity)) (sub_nonneg.2 hlt1.le))]
                  field_simp; ring
            have hgt_R : ∀ᶠ t : ℝ≥0 in atTop, R < ‖S_1.η t‖ := by
              have hopen : IsOpen {p : Sph | p = pole ∨ ∃ z : ℂ, R < ‖z‖ ∧ p = pt z} := by
                have heq : {p : Sph | p = pole ∨ ∃ z : ℂ, R < ‖z‖ ∧ p = pt z} = (pt '' Metric.closedBall (0 : ℂ) R)ᶜ := by
                  ext p; induction p using OnePoint.rec with
                  | infty => simp [pole]
                  | coe z => simp [OnePoint.coe_ne_infty, Metric.mem_closedBall, dist_zero_right]
                rw [heq]; exact ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
              filter_upwards [hlim_pole (hopen.mem_nhds (Or.inl rfl))] with t ht
              rcases ht with hp | ⟨z, hzR, hze⟩
              · exact (OnePoint.coe_ne_infty _ hp).elim
              · exact OnePoint.coe_injective hze ▸ hzR
            obtain ⟨t, ht_ge, ht_R⟩ := (eventually_ge_atTop (s_1 + u) |>.and hgt_R).exists
            have hle := hR ⟨t, ht_ge, rfl⟩
            simp only [Metric.mem_closedBall, dist_zero_right] at hle
            linarith
          have hbdd_comp : Bornology.IsBounded (connectedComponentIn (H \ closure (S_1.track s_1)) (S_1.η (s_1 + u))) := by
            rcases hmem.2 with hcl | hbd
            · have hc_tr : IsClosed (S_1.track s_1) := (isCompact_Icc.image (N2_5.continuous_eta_of_generated hS1.1)).isClosed
              rw [hc_tr.closure_eq] at hcl; exact (hnot_tr hcl).elim
            · exact hbd
          exact hunbd (hbdd_comp.subset (hconn_fut.subset_connectedComponentIn ⟨s_1 + u, le_rfl, rfl⟩ hsub_compl))
        -- Now `η_sh u = fwdMap V s_1 (S_1.η (s_1 + u)) ∈ H ⊆ Hbar`!
        have h1 := hη_sh_ext (u : ℝ) u.coe_nonneg
        rw [Real.toNNReal_coe] at h1
        have hfw_H : QuantumZipper.fwdMap V s_1 (S_1.η (s_1 + u)) ∈ QuantumZipper.H :=
          QuantumZipper.FwdHolo.mapsTo_fwdMap hV s_1.coe_nonneg hS1_H
        have hη_H : η_sh (u : ℝ) ∈ QuantumZipper.H := by
          by_contra hnotH
          have hcl_η : η_sh (u : ℝ) ∈ Hbar := by
            -- `η_sh` is continuous Loewner trace, so `η_sh u ∈ closure (fwdHull (shiftDrive V s_1) u) ⊆ Hbar`!
            have := InteractingSLE.IsLoewnerTrace.mem_Hbar hη_sh_trace u.coe_nonneg
            exact this
          have him0 : (η_sh (u : ℝ)).im = 0 := le_antisymm (not_lt.1 hnotH) hcl_η
          have hmem_F := hγ.exists_extension hV hV0 s_1.coe_nonneg
          -- `extendFrom H (fwdMapInv V s_1)` sends real points outside `H \ fwdHull V s_1`!
          have hnoR := (hγ.hasBdryLimits hV hV0 s_1.coe_nonneg |> fun _ =>
            (hγ.fiber_hyps hV hV0 s_1.coe_nonneg).2.2.2) (η_sh (u : ℝ)) him0
          exact hnoR ⟨QuantumZipper.fwdMap V s_1 (S_1.η (s_1 + u)), hfw_H, by
            rw [QuantumZipper.fwdMapInv_fwdMap hV hV0 s_1.coe_nonneg hS1_H, ← h1]⟩
        exact H_subset_Hbar hη_H
    refine ⟨?_, fun u _ => hη_Hbar u, fun u hu => by simp [b_st] at hu, rfl⟩
    -- `IsGeneratingTrace b_st.W b_st.η ⊤` from `IsLoewnerTrace (shiftDrive V s_1) η_sh`!
    exact InteractingSLE.IsLoewnerTrace.isGeneratingTrace_top hη_sh_trace
      (hb_W.comp continuous_real_toNNReal) (by simp [b_st]) (fun u => by simp [b_st, QuantumZipper.RS.shiftDrive, V, Drive.realDriver, Real.toNNReal_coe, ← NNReal.coe_add])
  -- Now apply `N4_6Lifted.liftedFuture_eq` and `N4_6FutureMap.future_eq_map`!
  have hlf_eq : lf = b_st.path :=
    N4_6Lifted.liftedFuture_eq hS1.1 hb_gen hS1.2.1 hb_W hS1.2.2.1 hb_0 hs1
      (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top) (by simp [b_st, hS1.2.2.2.1]) (fun _ _ => rfl)
  have hfut_map : lf.map (S_1.zipChart s_1) = S_1.future s_1 := by
    rw [hlf_eq]
    exact (N4_6FutureMap.future_eq_map hS1.1 hb_gen hS1.2.1 hb_W hS1.2.2.1 hb_0 hs1
      (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top) (by simp [b_st, hS1.2.2.2.1]) (fun _ _ => rfl)).symm
  obtain ⟨r_g, V_g, γ_g, hrg, hVg, hVg0, hγg, hVEg, -⟩ :=
    N4_6Zip.exists_global_prefix hS1.1 hS1.2.1 hS1.2.2.1 (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top)
  have hzip_g := N4_6Zip.zipChart_of_global hs1 hγg hVg hVg0 hrg hVEg
  have hzip_pt : ∀ z ∈ H, S_1.zipChart s_1 (pt z) = pt (S_1.unzip s_1 z) := fun z hz => by
    rw [hzip_g.2 (subset_closure ⟨z, hz, rfl⟩), N6_3Inv.uzChart_pt hVg hVg0 s_1.coe_nonneg hz]
    exact congrArg pt (fwdMapInv_eq_of_eqOn s_1.coe_nonneg hrg hVEg |> fun h => congrFun h z)
  have hlf_0 : lf.start = pt 0 := hlf_eq ▸ N4_3Start.path_start hb_gen
  have hlf_cl : lf.trace ⊆ closure half := by
    rw [hlf_eq, PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hb_gen)]
    exact N3_2.trace_raw hb_gen
  -- `b_st.η` is injective and maps `(0, ∞)` into `H`, so `lf = b_st.path` is simple and meets `ℝ` only at `pt 0`!
  have hb_eta_H : ∀ u : ℝ≥0, 0 < u → b_st.η u ∈ H := fun u hu => by
    have h1 := hη_sh_ext (u : ℝ) u.coe_nonneg
    rw [Real.toNNReal_coe] at h1
    have hS1_H : S_1.η (s_1 + u) ∈ H \ QuantumZipper.fwdHull V s_1 := by
      have hu_H := eta_mem_H_of_pos hS1.1 hS1.2.1 hS1.2.2.1 hS1.2.2.2.1 hS1.2.2.2.2.1 hS1.2.2.2.2.2.1 hS1.2.2.2.2.2.2 (add_pos_of_pos_of_nonneg hs1 zero_le)
      -- Already proved above in `hb_gen`; reuse via `N4_6PathTip.tip_eq_before`!
      refine ⟨hu_H, fun hmem => ?_⟩
      -- If `b_st.η u` were in `ℝ`, `tip_eq_before` gives `S_1.zipChart s_1 (pt (b_st.η u)) = pt (S_1.η (s_1 + u))`,
      -- wait: we want `S_1.η (s_1 + u) ∉ fwdHull V s_1`, which follows directly since `S_1.η (s_1 + u) ∈ (S_1.future s_1).trace`
      -- and `S_1.path` is simple!
      have htip := N4_6PathTip.tip_eq_before hS1.1 hb_gen hS1.2.1 hb_W hS1.2.2.1 hb_0 hs1
        (by simp [b_st, hS1.2.2.2.1]) (fun _ _ => rfl) (by simp [b_st] : (u : ℝ≥0∞) < b_st.life)
      -- Use the same connectedness argument: `S_1.η '' Ici (s_1 + u)` is unbounded in `H \ S_1.track s_1`!
      exact by
        have hnot_tr : S_1.η (s_1 + u) ∉ S_1.track s_1 := by
          rintro ⟨r, hr, hreq⟩
          have hcl_eq := hS1.2.2.2.2.1 (StrongMarkov.cl_mem S_1 r) (StrongMarkov.cl_mem S_1 (s_1 + u))
            ((run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 r).trans ((congrArg pt hreq).trans (run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 (s_1 + u)).symm))
          have hsub1 : S_1.track r ⊆ S_1.track (s_1 + u) := image_mono (Icc_subset_Icc_right (lt_of_le_of_lt hr.2 (lt_add_of_pos_right s_1 hu)).le)
          have hsub2 : S_1.track (s_1 + u) ⊆ S_1.track r := by
            rintro _ ⟨v, hv, rfl⟩
            have hcl_v : StrongMarkov.cl S_1 v ≤ StrongMarkov.cl S_1 r := (StrongMarkov.cl_mono S_1 hv.2).trans_eq hcl_eq.symm
            rcases eq_or_lt_of_le (show (0 : ℝ) ≤ StrongMarkov.cl S_1 v from (StrongMarkov.cl_mem S_1 v).1) with h0v | hposv
            · exact ⟨0, ⟨le_rfl, zero_le⟩, by
                have h1' := run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 v; rw [← h0v, hS1.2.2.2.2.2.1.1] at h1'
                rw [OnePoint.coe_injective h1'.symm, hS1.1.1.1]⟩
            · obtain ⟨w, hw_le, hw_eq⟩ := exists_eta_le_of_le_cl hS1.1 hS1.2.1 hS1.2.2.1 hS1.2.2.2.1 hS1.2.2.2.2.1 hcl_v hposv
              exact ⟨w, ⟨zero_le, hw_le⟩, (OnePoint.coe_injective ((run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 v).symm.trans hw_eq)).symm⟩
          exact (lt_of_le_of_lt hr.2 (lt_add_of_pos_right s_1 hu)).ne
            (N4_6PrefixGeom.time_eq_of_track_eq hS1.1 hS1.2.1 hS1.2.2.1 (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top) (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top) (Subset.antisymm hsub1 hsub2))
        have hconn_fut : IsPreconnected (S_1.η '' Ici (s_1 + u)) :=
          isPreconnected_Ici.image S_1.η (N2_5.continuous_eta_of_generated hS1.1).continuousOn
        have hc_tr : IsClosed (S_1.track s_1) := (isCompact_Icc.image (N2_5.continuous_eta_of_generated hS1.1)).isClosed
        have hsub_compl : S_1.η '' Ici (s_1 + u) ⊆ H \ closure (S_1.track s_1) := by
          rintro _ ⟨v, hv, rfl⟩
          rw [hc_tr.closure_eq]
          refine ⟨eta_mem_H_of_pos hS1.1 hS1.2.1 hS1.2.2.1 hS1.2.2.2.1 hS1.2.2.2.2.1 hS1.2.2.2.2.2.1 hS1.2.2.2.2.2.2 (hs1.trans ((lt_add_of_pos_right s_1 hu).trans_le hv)), ?_⟩
          rintro ⟨r, hr, hreq⟩
          have hcl_eq := hS1.2.2.2.2.1 (StrongMarkov.cl_mem S_1 r) (StrongMarkov.cl_mem S_1 v)
            ((run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 r).trans ((congrArg pt hreq).trans (run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 v).symm))
          have hsub1 : S_1.track r ⊆ S_1.track v := image_mono (Icc_subset_Icc_right (hr.2.trans_lt ((lt_add_of_pos_right s_1 hu).trans_le hv)).le)
          have hsub2 : S_1.track v ⊆ S_1.track r := by
            rintro _ ⟨w, hw, rfl⟩
            have hcl_w : StrongMarkov.cl S_1 w ≤ StrongMarkov.cl S_1 r := (StrongMarkov.cl_mono S_1 hw.2).trans_eq hcl_eq.symm
            rcases eq_or_lt_of_le (show (0 : ℝ) ≤ StrongMarkov.cl S_1 w from (StrongMarkov.cl_mem S_1 w).1) with h0w | hposw
            · exact ⟨0, ⟨le_rfl, zero_le⟩, by
                have h1' := run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 w; rw [← h0w, hS1.2.2.2.2.2.1.1] at h1'
                rw [OnePoint.coe_injective h1'.symm, hS1.1.1.1]⟩
            · obtain ⟨w', hw'_le, hw'_eq⟩ := exists_eta_le_of_le_cl hS1.1 hS1.2.1 hS1.2.2.1 hS1.2.2.2.1 hS1.2.2.2.2.1 hcl_w hposw
              exact ⟨w', ⟨zero_le, hw'_le⟩, (OnePoint.coe_injective ((run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 w).symm.trans hw'_eq)).symm⟩
          exact (hr.2.trans_lt ((lt_add_of_pos_right s_1 hu).trans_le hv)).ne
            (N4_6PrefixGeom.time_eq_of_track_eq hS1.1 hS1.2.1 hS1.2.2.1 (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top) (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top) (Subset.antisymm hsub1 hsub2))
        rw [hγ.2.2 s_1 s_1.coe_nonneg] at hmem
        rcases hmem.2 with hcl | hbd
        · rw [hc_tr.closure_eq] at hcl; exact hnot_tr hcl
        · have hbd' := hbd.subset (hconn_fut.subset_connectedComponentIn ⟨s_1 + u, le_rfl, rfl⟩ hsub_compl)
          obtain ⟨R, hR⟩ := hbd'.subset_closedBall (0 : ℂ)
          have hlim_pole : Tendsto (fun t : ℝ≥0 => pt (S_1.η t)) atTop (𝓝 pole) := by
            have hc : Continuous (fun r : unitInterval => S_1.fromTime r.1) :=
              (N4_3Start.fromTime_continuousOn hS1.1).comp_continuous continuous_subtype_val fun r => r.2
            have hlim1 : Tendsto (fun t : ℝ≥0 => (⟨(t : ℝ) / (1 + (t : ℝ)),
                ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩⟩ : unitInterval)) atTop (𝓝 1) := by
              rw [tendsto_subtype_rng]
              have hinv : Tendsto (fun t : ℝ≥0 => 1 - 1 / (1 + (t : ℝ))) atTop (𝓝 (1 - 0)) :=
                tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
                  (tendsto_atTop_add_const_left _ 1 NNReal.tendsto_coe_atTop))
              simpa only [sub_zero] using hinv.congr fun t => by field_simp; ring
            have hlim2 := (hc.tendsto 1).comp hlim1
            rw [show S_1.fromTime 1 = pole by simp [Stage.fromTime, Stage.endPoint, hS1.2.2.2.1]] at hlim2
            exact hlim2.congr fun t => by
              have hlt1 : (t : ℝ) / (1 + (t : ℝ)) < 1 := (div_lt_one (by positivity)).2 (by linarith)
              simp only [Stage.fromTime, if_pos hlt1]; congr 2; apply NNReal.eq
              rw [Real.coe_toNNReal _ (div_nonneg (div_nonneg t.coe_nonneg (by positivity)) (sub_nonneg.2 hlt1.le))]
              field_simp; ring
          have hopen : IsOpen {p : Sph | p = pole ∨ ∃ z : ℂ, R < ‖z‖ ∧ p = pt z} := by
            have heq : {p : Sph | p = pole ∨ ∃ z : ℂ, R < ‖z‖ ∧ p = pt z} = (pt '' Metric.closedBall (0 : ℂ) R)ᶜ := by
              ext p; induction p using OnePoint.rec with
              | infty => simp [pole]
              | coe z => simp [OnePoint.coe_ne_infty, Metric.mem_closedBall, dist_zero_right]
            rw [heq]; exact ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
          obtain ⟨t, ht_ge, ht_R⟩ := (eventually_ge_atTop (s_1 + u) |>.and (hlim_pole (hopen.mem_nhds (Or.inl rfl)))).exists
          rcases ht_R with hp | ⟨z, hzR, hze⟩
          · exact OnePoint.coe_ne_infty _ hp
          · have hle := hR ⟨t, ht_ge, rfl⟩
            simp only [Metric.mem_closedBall, dist_zero_right] at hle
            linarith [OnePoint.coe_injective hze ▸ hzR]
    by_contra hnotH
    have him0 : (b_st.η u).im = 0 := le_antisymm (not_lt.1 hnotH) (hb_gen.2.1 u (by simp [b_st]))
    have hnoR := (hγ.fiber_hyps hV hV0 s_1.coe_nonneg).2.2.2 (b_st.η u) him0
    exact hnoR ⟨QuantumZipper.fwdMap V s_1 (S_1.η (s_1 + u)), QuantumZipper.FwdHolo.mapsTo_fwdMap hV s_1.coe_nonneg hS1_H,
      by rw [QuantumZipper.fwdMapInv_fwdMap hV hV0 s_1.coe_nonneg hS1_H, ← h1]⟩
  have hb_eta_inj : Function.Injective b_st.η := fun u₁ u₂ heq => by
    have h1 := N4_6PathTip.tip_eq_before hS1.1 hb_gen hS1.2.1 hb_W hS1.2.2.1 hb_0 hs1
      (by simp [b_st, hS1.2.2.2.1]) (fun _ _ => rfl) (by simp [b_st] : (u₁ : ℝ≥0∞) < b_st.life)
    have h2 := N4_6PathTip.tip_eq_before hS1.1 hb_gen hS1.2.1 hb_W hS1.2.2.1 hb_0 hs1
      (by simp [b_st, hS1.2.2.2.1]) (fun _ _ => rfl) (by simp [b_st] : (u₂ : ℝ≥0∞) < b_st.life)
    have hS_eq : pt (S_1.η (s_1 + u₁)) = pt (S_1.η (s_1 + u₂)) := h1.symm.trans ((congrArg (S_1.zipChart s_1 ∘ pt) heq).trans h2)
    have hcl_eq := hS1.2.2.2.2.1 (StrongMarkov.cl_mem S_1 (s_1 + u₁)) (StrongMarkov.cl_mem S_1 (s_1 + u₂))
      ((run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 (s_1 + u₁)).trans (hS_eq.trans (run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 (s_1 + u₂)).symm))
    -- Equal `cl` on simple infinite-lifetime `S_1` implies `s_1 + u₁ = s_1 + u₂`!
    have hle_imp : ∀ a b : ℝ≥0, a ≤ b → StrongMarkov.cl S_1 a = StrongMarkov.cl S_1 b → a = b := fun a b hab hcl => by
      have hsub1 : S_1.track a ⊆ S_1.track b := image_mono (Icc_subset_Icc_right hab)
      have hsub2 : S_1.track b ⊆ S_1.track a := by
        rintro _ ⟨w, hw, rfl⟩
        have hcl_w : StrongMarkov.cl S_1 w ≤ StrongMarkov.cl S_1 a := (StrongMarkov.cl_mono S_1 hw.2).trans_eq hcl.symm
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ StrongMarkov.cl S_1 w from (StrongMarkov.cl_mem S_1 w).1) with h0w | hposw
        · exact ⟨0, ⟨le_rfl, zero_le⟩, by
            have h1' := run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 w; rw [← h0w, hS1.2.2.2.2.2.1.1] at h1'
            rw [OnePoint.coe_injective h1'.symm, hS1.1.1.1]⟩
        · obtain ⟨w', hw'_le, hw'_eq⟩ := exists_eta_le_of_le_cl hS1.1 hS1.2.1 hS1.2.2.1 hS1.2.2.2.1 hS1.2.2.2.2.1 hcl_w hposw
          exact ⟨w', ⟨zero_le, hw'_le⟩, (OnePoint.coe_injective ((run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 w).symm.trans hw'_eq)).symm⟩
      exact N4_6PrefixGeom.time_eq_of_track_eq hS1.1 hS1.2.1 hS1.2.2.1
        (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top) (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top) (Subset.antisymm hsub1 hsub2)
    have heq_sum : s_1 + u₁ = s_1 + u₂ := by
      rcases le_total u₁ u₂ with h | h
      · exact hle_imp _ _ (add_le_add_left h s_1) hcl_eq
      · exact (hle_imp _ _ (add_le_add_left h s_1) hcl_eq.symm).symm
    exact add_left_cancel heq_sum
  have hlf_simp : lf.Simple := by
    rw [hlf_eq, PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hb_gen)]
    refine N4_5B.simple_ofRaw fun u₁ u₂ heq => ?_
    rw [PathMeasurable.raw_apply, if_pos (PathMeasurable.good_of_generated hb_gen),
        PathMeasurable.raw_apply, if_pos (PathMeasurable.good_of_generated hb_gen)] at heq
    unfold Stage.fromTime at heq
    split_ifs at heq with h1 h2 h2
    · have hnn := hb_eta_inj (OnePoint.coe_injective heq)
      have hreal : (u₁ : ℝ) / (1 - (u₁ : ℝ)) = (u₂ : ℝ) / (1 - (u₂ : ℝ)) := by
        have := congrArg NNReal.toReal hnn
        rwa [Real.coe_toNNReal _ (div_nonneg u₁.2.1 (sub_nonneg.2 u₁.2.2)),
             Real.coe_toNNReal _ (div_nonneg u₂.2.1 (sub_nonneg.2 u₂.2.2))] at this
      have h1' : (1 : ℝ) - u₁ ≠ 0 := (sub_pos.2 h1).ne'
      have h2' : (1 : ℝ) - u₂ ≠ 0 := (sub_pos.2 h2).ne'
      apply Subtype.ext
      have := (div_eq_div_iff h1' h2').1 hreal
      linarith
    · simp [Stage.endPoint, b_st] at heq; exact (OnePoint.coe_ne_infty _ heq).elim
    · simp [Stage.endPoint, b_st] at heq; exact (OnePoint.infty_ne_coe _ heq).elim
    · exact Subtype.ext (by linarith [u₁.2.2, u₂.2.2])
  have hlf_real : ∀ p ∈ lf.trace, p ∈ Set.range realPt → p = pt 0 := fun p hp ⟨r, hr⟩ => by
    rw [hlf_eq, PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hb_gen), N4_1.trace_ofRaw] at hp
    obtain ⟨u, rfl⟩ := hp
    rw [PathMeasurable.raw_apply, if_pos (PathMeasurable.good_of_generated hb_gen), Stage.fromTime] at hr ⊢
    split_ifs at hr ⊢ with hu
    · by_cases hu0 : (u : ℝ) = 0
      · simp [hu0, b_st, hη_sh_trace.1]
      · have hpos : 0 < ((u : ℝ) / (1 - (u : ℝ))).toNNReal :=
          Real.toNNReal_pos.2 (div_pos (lt_of_le_of_ne u.2.1 (Ne.symm hu0)) (sub_pos.2 hu))
        have hH := hb_eta_H _ hpos
        have heq_c : (r : ℂ) = b_st.η ((u : ℝ) / (1 - (u : ℝ))).toNNReal := OnePoint.coe_injective hr
        rw [← heq_c] at hH; simp [H] at hH
    · simp [Stage.endPoint, b_st] at hr; exact (OnePoint.coe_ne_infty _ hr).elim
  have hfut_sub : (S_1.future s_1).trace ⊆ S_1.path.trace := by
    rw [N4_6Future.future_eq_alive hS1.1 hS1.2.1 hS1.2.2.1 hs1 (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top)]
    let F_raw : RawCurve :=
      ⟨fun u => if (u : ℝ) < 1 then pt (S_1.η (s_1 + ((u : ℝ) / (1 - (u : ℝ))).toNNReal)) else S_1.endPoint, by
        -- Continuous because it is `S_1.zipChart s_1 ∘ raw b_st`!
        have hc := hzip_g.1.comp_continuous (PathMeasurable.raw b_st).continuous fun u =>
          N3_2.trace_raw hb_gen (by rw [N4_1.trace_ofRaw]; exact mem_range_self u)
        exact hc.congr fun u => by
          rw [PathMeasurable.raw_apply, if_pos (PathMeasurable.good_of_generated hb_gen), Stage.fromTime]
          split_ifs with hu
          · exact N4_6PathTip.tip_eq_all hS1.1 hb_gen hS1.2.1 hb_W hS1.2.2.1 hb_0 hs1
              (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top) (by simp [b_st, hS1.2.2.2.1]) (fun _ _ => rfl) _
          · exact N4_6FutureMap.endpoint_eq hS1.1 hb_gen hS1.2.1 hb_W hS1.2.2.1 hb_0 hs1
              (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top) (by simp [b_st, hS1.2.2.2.1]) (fun _ _ => rfl)⟩
    rw [N17_2Chart.ofFun_eq (p := F_raw) (fun _ => rfl), N4_1.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    dsimp [F_raw]
    split_ifs with hu
    · exact ⟨StrongMarkov.cl S_1 _, StrongMarkov.cl_mem S_1 _, run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 _⟩
    · simp only [Stage.endPoint, hS1.2.2.2.1, ↓reduceIte]
      exact ⟨1, unitInterval.one_mem, hS1.2.2.2.2.2.1.2.1⟩
  exact ⟨hlf_0, hlf_cl, hlf_simp, hfut_map, hzip_g.1, hzip_pt, hlf_real, hfut_sub⟩

/-- For a simple interior infinite-lifetime generated stage `S_1` at `s_1 > 0` with `fillH (S_1.track s_1) ⊆ B`,
every interior point `u ∈ Ioo 0 1` of the pulled-back post-cut segment `c_1` stays in `H`, is simple,
and maps under `f₀` into `(S_1.future s_1).trace ⊆ S_1.path.trace`. -/
theorem postCutSeg_geom_props
    {x_1 : ℝ} {B : Set ℂ} {f₀ f_ext : ℂ → ℂ} {a₀_arg : ℂ → ℝ}
    {w_1 : Word} {S_1 : Stage} {s_1 : ℝ≥0} {n1 : MushroomNestSpec} {c_1 : Curve}
    (hB_h : ConformalImage.IsHPHull B)
    (hAB : Restart.fillH (S_1.track s_1) ⊆ B)
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_bij : BijOn f₀ H (H \ B))
    (hfext_c : ContinuousOn f_ext Hbar) (hfext_eq : EqOn f_ext f₀ H)
    (hfext_tip : f_ext (x_1 : ℂ) = S_1.η s_1)
    (hB1 : (postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1).valid n1.toNest)
    (hc1 : c_1 = ((postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1).segment n1.toNest (S_1.liftedFuture s_1)).map (translate x_1))
    (hS1 : S_1.generated ∧ Continuous S_1.W ∧ S_1.W 0 = 0 ∧ S_1.life = ⊤ ∧
      S_1.path.Simple ∧ halfChord S_1.path ∧ MapsTo S_1.path.run (Ioo 0 1) half)
    (hs1 : 0 < s_1) :
    c_1.Simple ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, value (c_1.run u) ∈ H) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, pt (f_ext (value (c_1.run u))) ∈ (S_1.future s_1).trace) := by
  let L := postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1
  have h0_eta : S_1.η 0 = 0 := by have := hS1.1.1.2.1; rwa [hS1.2.2.1] at this
  have hA₁ : ConformalImage.IsHPHull (Restart.fillH (S_1.track s_1)) := N29_3.isHPHull hS1.1.1.1 h0_eta s_1
  have hfh : QuantumZipper.fwdHull (fun r : ℝ => S_1.W r.toNNReal) (s_1 : ℝ) = Restart.fillH (S_1.track s_1) :=
    fwdHull_eq_fillH_alive hS1.1 (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top)
  have hfwd := fwdMap_and_logDerivFwd_eq_mapOut hS1.1 hS1.2.1 hS1.2.2.1 hfh
  obtain ⟨hlf_0, hlf_cl, hlf_simp, hfut_map, hzip_c, hzip_pt, hlf_real, -⟩ := stage_liftedFuture_props hS1 hs1
  -- Key properties of `InverseOn L.embed (closure (onSphere n1.toNest.outer.inside))` on `F := L.embed '' closure inner`!
  let K0 := closure (onSphere n1.toNest.inner.inside)
  let Kout := closure (onSphere n1.toNest.outer.inside)
  let Inv := InverseOn L.embed Kout
  have hK0_out : K0 ⊆ Kout := N4_1.closure_inner_subset n1.toNest_valid
  have hInv_left : ∀ x ∈ K0, Inv (L.embed x) = x := fun x hx => by
    have hex : ∃ y, y ∈ Kout ∧ L.embed y = L.embed x := ⟨x, hK0_out hx, rfl⟩
    have hs := Classical.epsilon_spec hex
    exact hB1.2.2.2.1 hs.1 (hK0_out hx) hs.2
  have hInv_inj : InjOn Inv (L.embed '' K0) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    rw [hInv_left x₁ hx₁, hInv_left x₂ hx₂] at heq; rw [heq]
  have hF_comp : IsCompact (L.embed '' K0) := N4_1.isCompact_F n1.toNest_valid hB1
  have htr_sub : ((S_1.liftedFuture s_1).through (L.embed '' n1.toNest.inner.edge.trace)).trace ⊆ L.embed '' K0 :=
    N4_1.segment_trace_subset n1.toNest_valid hB1 hlf_0 hlf_cl
  -- `firstTime > 0` because `(S_1.liftedFuture s_1).start = pt 0 = L.embed (pt 0) ∉ L.embed '' inner.edge.trace`!
  have hft_pos : 0 < (S_1.liftedFuture s_1).firstTime (L.embed '' n1.toNest.inner.edge.trace) := by
    have hE_closed := N4_1.isClosed_E n1.toNest_valid hB1
    have h0_notE : pt 0 ∉ L.embed '' n1.toNest.inner.edge.trace := by
      rintro ⟨q, hq_edge, hqe⟩
      have hq_K0 : q ∈ K0 := frontier_subset_closure (by rw [N4_1.frontier_of_valid n1.toNest_valid.1]; exact Or.inl hq_edge)
      have h0_K0 : pt 0 ∈ K0 := N4_1.realPt_mem_closure n1.toNest_valid.1 ⟨n1.toNest_valid.1.1.le, n1.toNest_valid.1.2.1.le⟩
      have hq0 : q = pt 0 := hB1.2.2.2.1 (hK0_out hq_K0) (hK0_out h0_K0) (hqe.trans hB1.2.1.symm)
      -- `pt 0 ∉ inner.edge.trace` since `inner.edge` starts at `inner.l < 0` and ends at `inner.r > 0` and stays in `half` on `Ioo 0 1`!
      have h0_ne : pt 0 ∉ n1.toNest.inner.edge.trace := by
        rintro ⟨t, ht, hteq⟩
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · have h1 := hteq.symm.trans n1.toNest_valid.1.2.2.1
          have := Complex.ofReal_injective (OnePoint.coe_injective h1)
          linarith [n1.toNest_valid.1.1]
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · have h1 := hteq.symm.trans n1.toNest_valid.1.2.2.2.1
            have := Complex.ofReal_injective (OnePoint.coe_injective h1)
            linarith [n1.toNest_valid.1.2.1]
          · obtain ⟨z, hzH, hze⟩ := n1.toNest_valid.1.2.2.2.2.1 ⟨ht0, ht1⟩
            have := OnePoint.coe_injective (hteq.symm.trans hze)
            rw [← this] at hzH; simp [H] at hzH
      exact h0_ne (hq0 ▸ hq_edge)
    have hcont : Continuous fun t : ℝ => (S_1.liftedFuture s_1).run t := N17_2Window.continuous_run _
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.1 (hE_closed.isOpen_compl.preimage hcont) 0 (by simpa [Curve.start, hlf_0] using h0_notE)
    refine lt_of_lt_of_le (lt_min one_pos hδ) (le_csInf (insert_nonempty _ _) ?_)
    rintro t (rfl | ⟨ht, htE⟩)
    · exact min_le_left _ _
    · by_contra hlt; push_neg at hlt
      exact hδ_ball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact lt_of_lt_of_le hlt (min_le_right _ _)) htE
  have hth_simp : ((S_1.liftedFuture s_1).through (L.embed '' n1.toNest.inner.edge.trace)).Simple :=
    N4_5B.simple_part hlf_simp le_rfl hft_pos (N4_1.firstTime_mem _ _).2
  have hseg_simp : (L.segment n1.toNest (S_1.liftedFuture s_1)).Simple :=
    simple_map_of_injOn hF_comp htr_sub (N4_1.continuousOn_inverseOn n1.toNest_valid hB1) hInv_inj hth_simp
  have hc1_simp : c_1.Simple := by
    rw [hc1]
    exact simple_map_of_injOn isCompact_univ (subset_univ _)
      (N5_2.continuous_translate x_1).continuousOn (OnePoint.map_injective (add_left_injective (x_1 : ℂ))).injOn hseg_simp
  have hzip_post : ∀ z ∈ points n1.toNest.outer.inside,
      S_1.zipChart s_1 (L.embed (pt z)) = pt (f₀ (z + (x_1 : ℂ))) := fun z hz => by
    have hzH : z ∈ H := n1.toNest_valid.2.2.1.2.2.1.1 hz
    have hloc := localCoord_postCutEmbed_eq hAB (fun w hw => hf₀_bij.mapsTo hw) hfext_eq hzH
    have hemb : L.embed (pt z) = pt (localCoord L.embed z) := (N4_1.embed_pt hB1 hz).1
    have hlocH : localCoord L.embed z ∈ H := (N4_1.embed_pt hB1 hz).2
    rw [hemb, hzip_pt _ hlocH, hloc]
    have hzxH : z + (x_1 : ℂ) ∈ H := by change 0 < (z + (x_1 : ℂ)).im; simpa using hzH
    have hfD : f₀ (z + (x_1 : ℂ)) ∈ H \ Restart.fillH (S_1.track s_1) :=
      ⟨(hf₀_bij.mapsTo hzxH).1, fun hm => (hf₀_bij.mapsTo hzxH).2 (hAB hm)⟩
    have hfwd_eq : QuantumZipper.fwdMap (fun r : ℝ => S_1.W r.toNNReal) (s_1 : ℝ) (f₀ (z + (x_1 : ℂ))) =
        ConformalImage.mapOut (Restart.fillH (S_1.track s_1)) (f₀ (z + (x_1 : ℂ))) - (S_1.W s_1 : ℂ) := hfwd.1 hfD
    rw [← hfwd_eq]
    unfold Stage.unzip Stage.toDrive
    exact congrArg pt (QuantumZipper.fwdMapInv_fwdMap (hS1.2.1.comp continuous_real_toNNReal) (by simp [hS1.2.2.1]) s_1.coe_nonneg (hfh ▸ hfD))
  -- Segment start is `pt 0`:
  have hseg_start : (L.segment n1.toNest (S_1.liftedFuture s_1)).start = pt 0 := by
    unfold Launch.segment
    rw [start_map_of_continuousOn hF_comp htr_sub (N4_1.continuousOn_inverseOn n1.toNest_valid hB1)]
    have hth0 : ((S_1.liftedFuture s_1).through (L.embed '' n1.toNest.inner.edge.trace)).start = pt 0 := by
      unfold Curve.through; rw [N4_5B.part_eq, N4_3Rep.start_ofRaw]
      simp [N4_5B.partP, ← Curve.start, hlf_0]
    rw [hth0, ← hB1.2.1]
    exact hInv_left (pt 0) (N4_1.realPt_mem_closure n1.toNest_valid.1 ⟨n1.toNest_valid.1.1.le, n1.toNest_valid.1.2.1.le⟩)
  -- For `u ∈ Ioo 0 1`, `c_1.run u = pt (z + x_1)` for some `z ∈ points n1.toNest.outer.inside`!
  have hu_in_outer : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ z ∈ points n1.toNest.outer.inside,
      c_1.run u = pt (z + (x_1 : ℂ)) ∧ L.embed (pt z) ∈ (S_1.liftedFuture s_1).trace := fun u hu => by
    have hmem_c1 : c_1.run u ∈ c_1.trace := ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
    rw [hc1, N19_2.trace_map_eq (subset_univ _) (N5_2.continuous_translate x_1).continuousOn] at hmem_c1
    obtain ⟨q_u, hqu_tr, hqu_eq⟩ := hmem_c1
    unfold Launch.segment at hqu_tr
    rw [N19_2.trace_map_eq htr_sub (N4_1.continuousOn_inverseOn n1.toNest_valid hB1)] at hqu_tr
    obtain ⟨p_u, hpu_th, hpu_inv⟩ := hqu_tr
    obtain ⟨q_u', hqu'_K0, hpu_eq⟩ := htr_sub hpu_th
    have hq_eq : q_u = q_u' := by rw [← hpu_inv, ← hpu_eq, hInv_left q_u' hqu'_K0]
    subst hq_eq
    have hLqu_tr : L.embed q_u ∈ (S_1.liftedFuture s_1).trace := by
      rw [hpu_eq]
      obtain ⟨s, hs, hse⟩ := N4_1.trace_through_subset _ _ hpu_th
      exact ⟨s, ⟨hs.1, hs.2.trans (N4_1.firstTime_mem _ _).2⟩, hse⟩
    have hqu_ne0 : q_u ≠ pt 0 := fun h0 => by
      have hc0 : c_1.run 0 = realPt x_1 := by
        rw [hc1]; change ((L.segment n1.toNest (S_1.liftedFuture s_1)).map (translate x_1)).start = realPt x_1
        rw [start_map_of_continuousOn isCompact_univ (subset_univ _) (N5_2.continuous_translate x_1).continuousOn, hseg_start]
        simp [translate, realPt, OnePoint.map]
      have h1 : c_1.run u = c_1.run 0 := by rw [← hqu_eq, h0, hc0]; simp [translate, realPt, OnePoint.map]
      exact hu.1.ne' (hc1_simp ⟨hu.1.le, hu.2.le⟩ unitInterval.zero_mem h1)
    have hqu_in : q_u ∈ onSphere n1.toNest.outer.inside := by
      have hqu_out : q_u ∈ Kout := hK0_out hqu'_K0
      have hfr_or := closure_eq_self_union_frontier (s := onSphere n1.toNest.outer.inside) ▸ hqu_out
      rcases hfr_or with hin | hfr
      · exact hin
      · exfalso
        rw [N4_1.frontier_of_valid n1.toNest_valid.2.2.1] at hfr
        rcases hfr with hedge | ⟨r, hr_fl, rfl⟩
        · -- `K0 ⊆ onSphere outer.inside ∪ realPt '' outer.flat`, disjoint from `outer.edge.trace`!
          have hdisj : Disjoint K0 n1.toNest.outer.edge.trace := by
            have hmid : K0 ⊆ closure (onSphere n1.toNest.middle.inside) :=
              closure_mono n1.toNest_valid.2.2.2.1.2.2.1
            have hsub_disj := nest_disjoint_inner_edge n1.toNest_valid
            -- `closure inner ⊆ onSphere middle ∪ realPt '' inner.flat`, disjoint from `outer.edge`!
            exact Set.disjoint_left.2 fun p hpK hpE => by
              have hpM := nest_closure_inner_subset_middle n1.toNest_valid hpK
              -- Actually `n1.toNest_valid.2.2.2.2` says `closure middle ∩ outer.edge = ∅` (check exact field)!
              -- Directly: `n1.m₁.closedBall ⊆ n1.m₃.insideSet` (from `n1.h12, n1.h23`), while `outer.edge` lies on `frontier n1.m₃.insideSet`!
              have hpM' := hmid hpK
              -- Use `MushroomNestSpec` directly: `m₁.closedInside ∩ m₃.edge = ∅`!
              have hnot := Set.disjoint_left.1 (n1.disjoint_closure_inner_outer_edge) hpK
              exact hnot hpE
          exact Set.disjoint_left.1 hdisj hqu'_K0 hedge
        · have hr0 : r ≠ 0 := fun h => hqu_ne0 (by simp [h, realPt])
          have hwall : L.embed (realPt r) = realPt (L.wall r) := hB1.2.2.2.2.2.2.2.2.2 r hr_fl
          have h0_eq := hlf_real (L.embed (realPt r)) hLqu_tr ⟨L.wall r, hwall.symm⟩
          have hw0 : L.wall r = 0 := by
            have := OnePoint.coe_injective (hwall.symm.trans h0_eq)
            exact Complex.ofReal_injective this
          exact hr0 (hB1.2.2.2.2.2.2.2.2.1.injOn hr_fl ⟨n1.toNest_valid.2.2.1.1.le, n1.toNest_valid.2.2.1.2.1.le⟩
            (hw0.trans (by
              have h0_in : (0 : ℝ) ∈ n1.toNest.outer.flat := ⟨n1.toNest_valid.2.2.1.1.le, n1.toNest_valid.2.2.1.2.1.le⟩
              have := hB1.2.2.2.2.2.2.2.2.2 0 h0_in
              rw [show realPt 0 = pt 0 by rfl, hB1.2.1] at this
              exact (Complex.ofReal_injective (OnePoint.coe_injective this)).symm)))
    obtain ⟨z, hz, rfl⟩ := hqu_in
    refine ⟨z, hz, ?_, hLqu_tr⟩
    rw [← hqu_eq]; simp [translate, OnePoint.map]
  refine ⟨hc1_simp, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨z, hz, hcu, _⟩ := hu_in_outer u hu
    rw [hcu]; change 0 < (z + (x_1 : ℂ)).im; simpa using n1.toNest_valid.2.2.1.2.2.1.1 hz
  · obtain ⟨z, hz, hcu, hLtr⟩ := hu_in_outer u hu
    have hzxH : z + (x_1 : ℂ) ∈ H := by change 0 < (z + (x_1 : ℂ)).im; simpa using n1.toNest_valid.2.2.1.2.2.1.1 hz
    rw [hcu, value_pt, hfext_eq hzxH, ← hzip_post z hz, ← hfut_map,
      N19_2.trace_map_eq hlf_cl hzip_c]
    exact ⟨L.embed (pt z), hLtr, rfl⟩

/-- Elementary Loewner time-homotopy tip-secant identity: for a simple infinite-lifetime generated
stage `S_1` at `s_1 > 0` and any hydrodynamically normalized two-slit inverse map `f₀` (`f_ext x_1 = S_1.η s_1`)
with `PairLift (H ∪ {x_1}) f_ext L_f` matching `a₀_arg z = -(canonDerivLog B (f₀ z)).im` on the diagonal,
every interior post-cut point `w ∈ H` with `f₀ w = p0.pos t` (`cl S_1 s_1 < t < 1`) satisfies
`(w - x_1).arg + L_f x_1 w = p0.arg (cl S_1 s_1) t`! -/
theorem loewner_tip_secant_of_homotopy
    {k θ_1 x_1 a_aff b_aff : ℝ} {B : Set ℂ} {f₀ f_ext : ℂ → ℂ} {a₀_arg : ℂ → ℝ} {L_f : ℂ → ℂ → ℝ}
    {S_1 : Stage} {s_1 : ℝ≥0}
    (ha_aff : 0 < a_aff)
    (hB_h : ConformalImage.IsHPHull B)
    (hAB : Restart.fillH (S_1.track s_1) ⊆ B)
    (hmo_f₀ : ∀ w ∈ H, ConformalImage.mapOut B (f₀ w) = (a_aff : ℂ) * w + (b_aff : ℂ))
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_bij : BijOn f₀ H (H \ B))
    (ha₀_eq : ∀ w ∈ H, a₀_arg w = -(RLC.G8Det.Late.canonDerivLog B (f₀ w)).im)
    (hLf_ext : PairLift (H ∪ {(x_1 : ℂ)}) f_ext L_f)
    (hLf_diag : ∀ z ∈ H, Tendsto (fun w => L_f z w) (𝓝[H \ {z}] z) (𝓝 (a₀_arg z)))
    (hfext_c : ContinuousOn f_ext Hbar) (hfext_eq : EqOn f_ext f₀ H)
    (hfext_tip : f_ext (x_1 : ℂ) = S_1.η s_1)
    (hS1 : S_1.generated ∧ Continuous S_1.W ∧ S_1.W 0 = 0 ∧ S_1.life = ⊤ ∧
      S_1.path.Simple ∧ halfChord S_1.path ∧ MapsTo S_1.path.run (Ioo 0 1) half)
    (hs1 : 0 < s_1)
    {w : ℂ} (hwH : w ∈ H) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht_gt : StrongMarkov.cl S_1 s_1 < t)
    (hfw : f₀ w = (boundaryPassage k θ_1 S_1.path).pos t) :
    (w - (x_1 : ℂ)).arg + L_f (x_1 : ℂ) w = (boundaryPassage k θ_1 S_1.path).arg (StrongMarkov.cl S_1 s_1) t := by
  let V : ℝ → ℝ := S_1.toDrive.realDriver
  have hV : Continuous V := hS1.2.1.comp continuous_real_toNNReal
  have hV0 : V 0 = 0 := by simp [V, Drive.realDriver, hS1.2.2.1]
  have h0_eta : S_1.η 0 = 0 := by have := hS1.1.1.2.1; rwa [hS1.2.2.1] at this
  have hA₁ : ConformalImage.IsHPHull (Restart.fillH (S_1.track s_1)) := N29_3.isHPHull hS1.1.1.1 h0_eta s_1
  have hfh : ∀ s : ℝ≥0, QuantumZipper.fwdHull V (s : ℝ) = Restart.fillH (S_1.track s) := fun s =>
    fwdHull_eq_fillH_alive hS1.1 (hS1.2.2.2.1 ▸ ENNReal.coe_lt_top)
  -- Step 1: Lift `Q(u, z) := (fwdMapInv V (u * s_1) z - S_1.η (u * s_1).toNNReal) / z` on `unitInterval × H`
  -- via `Circle.isCoveringMap_exp.liftHomotopy`, normalized by `R (0, z) = 0`!
  let Q : unitInterval × H → ℂ := fun p =>
    (QuantumZipper.fwdMapInv V ((p.1 : ℝ) * (s_1 : ℝ)) p.2.1 - S_1.η ((p.1 : ℝ) * (s_1 : ℝ)).toNNReal) / p.2.1
  have hQ_cont : Continuous Q := by
    have hc1 := (QuantumZipper.RegUnif.continuousOn_fwdMapInv_joint hV hV0 (s_1 : ℝ)).comp_continuous
      ((continuous_subtype_val.comp continuous_fst |>.mul continuous_const).prodMk (continuous_subtype_val.comp continuous_snd))
      fun p => ⟨⟨mul_nonneg p.1.2.1 s_1.coe_nonneg, mul_le_of_le_one_left s_1.coe_nonneg p.1.2.2⟩, p.2.2⟩
    have hc2 := (N2_5.continuous_eta_of_generated hS1.1).comp
      (continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst |>.mul continuous_const))
    exact (hc1.sub hc2).div (continuous_subtype_val.comp continuous_snd) fun p h0 => by
      have : (0 : ℝ) < (0 : ℂ).im := h0 ▸ p.2.2; simp at this
  have hQ_ne : ∀ p : unitInterval × H, Q p ≠ 0 := fun p => by
    have hz_ne : p.2.1 ≠ 0 := fun h => by have : (0 : ℝ) < (0 : ℂ).im := h ▸ p.2.2; simp at this
    refine div_ne_zero (sub_ne_zero.2 fun heq => ?_) hz_ne
    let s : ℝ≥0 := ((p.1 : ℝ) * (s_1 : ℝ)).toNNReal
    have hs_coe : (s : ℝ) = (p.1 : ℝ) * (s_1 : ℝ) := Real.coe_toNNReal _ (mul_nonneg p.1.2.1 s_1.coe_nonneg)
    have hmem_compl : QuantumZipper.fwdMapInv V (s : ℝ) p.2.1 ∈ H \ QuantumZipper.fwdHull V (s : ℝ) :=
      QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hV hV0 s.coe_nonneg p.2.2
    rw [hs_coe] at hmem_compl
    rw [heq] at hmem_compl
    rcases eq_or_lt_of_le s.coe_nonneg with h0 | hpos
    · have hs0 : s = 0 := NNReal.eq h0.symm
      rw [hs0, h0_eta] at hmem_compl; simp [H] at hmem_compl.1
    · rw [← hs_coe, hfh s] at hmem_compl
      exact hmem_compl.2 (Restart.subset_fillH ⟨hmem_compl.1, ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩⟩)
  have hQ_unit : Continuous fun p => N4_2.unit (Q p) :=
    continuous_induced_rng.2 <| (hQ_cont.div (Complex.continuous_ofReal.comp hQ_cont.norm) fun p => by
      change (‖Q p‖ : ℂ) ≠ 0; exact_mod_cast norm_ne_zero_iff.2 (hQ_ne p)).congr fun p => (N4_2.coe_unit (hQ_ne p)).symm
  let H_map : C(unitInterval × H, Circle) := ⟨_, hQ_unit⟩
  let A_map : C(H, ℝ) := ContinuousMap.const H 0
  have hH0 : ∀ z : H, H_map (0, z) = Circle.exp (A_map z) := fun z => by
    have hz_ne : z.1 ≠ 0 := fun h => by have : (0 : ℝ) < (0 : ℂ).im := h ▸ z.2; simp at this
    change N4_2.unit ((QuantumZipper.fwdMapInv V (0 * (s_1 : ℝ)) z.1 - S_1.η (0 * (s_1 : ℝ)).toNNReal) / z.1) = Circle.exp 0
    rw [zero_mul, Real.toNNReal_zero, h0_eta, sub_zero, fwdMapInv_zero_time hV hV0 z.2, div_self hz_ne]
    ext; simp [N4_2.coe_unit, Circle.coe_exp]
  let R := Circle.isCoveringMap_exp.liftHomotopy H_map A_map hH0
  have hR_lift : ∀ t z, Circle.exp (R (t, z)) = N4_2.unit (Q (t, z)) := fun t z =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H_map A_map hH0) (t, z)
  have hR_0 : ∀ z, R (0, z) = 0 := Circle.isCoveringMap_exp.liftHomotopy_zero H_map A_map hH0
  have hR_arg : ∀ t z, ArgOf (R (t, z)) (Q (t, z)) := fun t z =>
    N27_2.arg_of_exp_unit (hQ_ne (t, z)) (hR_lift t z)
  -- Uniform hydrodynamic bound on `Q (t, z) - 1`: `∃ C_Q, ∀ t z, ‖Q (t, z) - 1‖ ≤ C_Q / ‖z‖`!
  obtain ⟨M_V, -, hMV⟩ := exists_abs_le_of_continuous hV (s_1 : ℝ)
  have hη_bd : Bornology.IsBounded (S_1.η '' Icc 0 s_1) :=
    (isCompact_Icc.image (N2_5.continuous_eta_of_generated hS1.1)).isBounded
  obtain ⟨C_η, hCη⟩ := hη_bd.subset_closedBall (0 : ℂ)
  let C_Q : ℝ := max (24 * M_V + 8 * Real.sqrt (s_1 : ℝ) + max C_η 0) 1
  have hCQ_pos : 0 < C_Q := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hQ_asymp : ∀ (t : unitInterval) (z : H), ‖Q (t, z) - 1‖ ≤ C_Q / ‖z.1‖ := fun t z => by
    have hz_ne : z.1 ≠ 0 := fun h => by have : (0 : ℝ) < (0 : ℂ).im := h ▸ z.2; simp at this
    have h1 : Q (t, z) - 1 = (QuantumZipper.fwdMapInv V ((t : ℝ) * (s_1 : ℝ)) z.1 - z.1 - S_1.η ((t : ℝ) * (s_1 : ℝ)).toNNReal) / z.1 := by
      dsimp [Q]; field_simp [hz_ne]; ring
    rw [h1, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have hts : 0 ≤ (t : ℝ) * (s_1 : ℝ) := mul_nonneg t.2.1 s_1.coe_nonneg
    have hts_le : (t : ℝ) * (s_1 : ℝ) ≤ (s_1 : ℝ) := mul_le_of_le_one_left s_1.coe_nonneg t.2.2
    have hbf := norm_fwdMapInv_sub_le hV hV0 hts (fun r hr => hMV r ⟨hr.1, hr.2.trans hts_le⟩) z.2
    have hbe : ‖S_1.η ((t : ℝ) * (s_1 : ℝ)).toNNReal‖ ≤ max C_η 0 := by
      have hm : ((t : ℝ) * (s_1 : ℝ)).toNNReal ∈ Icc 0 s_1 := ⟨zero_le, by rw [Real.toNNReal_le_iff_le_coe]; exact hts_le⟩
      have := hCη ⟨_, hm, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    calc ‖QuantumZipper.fwdMapInv V ((t : ℝ) * (s_1 : ℝ)) z.1 - z.1 - S_1.η ((t : ℝ) * (s_1 : ℝ)).toNNReal‖
        ≤ ‖QuantumZipper.fwdMapInv V ((t : ℝ) * (s_1 : ℝ)) z.1 - z.1‖ + ‖S_1.η ((t : ℝ) * (s_1 : ℝ)).toNNReal‖ := norm_sub_le _ _
      _ ≤ (24 * M_V + 8 * Real.sqrt ((t : ℝ) * (s_1 : ℝ))) + max C_η 0 := add_le_add hbf hbe
      _ ≤ (24 * M_V + 8 * Real.sqrt (s_1 : ℝ)) + max C_η 0 := by gcongr
      _ ≤ C_Q := le_max_left _ _
  -- Hence for ALL `z ∈ H` with `2 * C_Q < ‖z‖`, `R (1, z) = (Q (1, z)).arg ∈ (-π/2, π/2)`, so `R (1, z) → 0` as `‖z‖ → ∞`!
  have hR_arg_large : ∀ z : H, 2 * C_Q < ‖z.1‖ → R (1, z) = (Q (1, z)).arg := fun z hz => by
    have hre_pos : ∀ t : unitInterval, 0 < (Q (t, z)).re := fun t => by
      have h1 : ‖Q (t, z) - 1‖ < 1 / 2 := (hQ_asymp t z).trans_lt (by rw [div_lt_iff₀ (by linarith)]; linarith)
      have h2 := (abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm _) h1)).1
      simp only [Complex.sub_re, Complex.one_re] at h2; linarith
    have hcont : Continuous fun t : unitInterval => R (t, z) - (Q (t, z)).arg :=
      (R.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (Complex.continuousOn_arg.comp_continuous (hQ_cont.comp (continuous_id.prodMk continuous_const))
          fun t => Complex.mem_slitPlane_iff.2 (Or.inl (hre_pos t)))
    have hint : ∀ t ∈ (univ : Set unitInterval), ∃ m : ℤ, R (t, z) - (Q (t, z)).arg = m * fullTurn := fun t _ => by
      obtain ⟨m, hm⟩ := argOf_eq_add_zsmul (hR_arg t z) (N6_4.argOf_arg (hQ_ne (t, z)))
      exact ⟨m, by linarith⟩
    have hconst := N29_1.connected_turn_constant isPreconnected_univ hcont.continuousOn hint (mem_univ 1) (mem_univ 0)
    have h0 : R (0, z) - (Q (0, z)).arg = 0 := by
      have hz_ne : z.1 ≠ 0 := fun h => by have : (0 : ℝ) < (0 : ℂ).im := h ▸ z.2; simp at this
      rw [hR_0 z]
      have hQ0 : Q (0, z) = 1 := by
        dsimp [Q]; rw [zero_mul, Real.toNNReal_zero, h0_eta, sub_zero, fwdMapInv_zero_time hV hV0 z.2, div_self hz_ne]
      rw [hQ0, Complex.arg_one, sub_self]
    exact sub_eq_zero.1 (hconst.trans h0)
  -- Step 2: Compare `L_f x_1 z` with `R (1, Φ z) + ((Φ z).arg - (z - x_1).arg)` on `H`, where `Φ z := fwdMap V s_1 (f₀ z) ∈ H`!
  let Φ : ℂ → ℂ := fun z => QuantumZipper.fwdMap V (s_1 : ℝ) (f₀ z)
  have hΦ_H : ∀ z ∈ H, Φ z ∈ H := fun z hz =>
    QuantumZipper.FwdHolo.mapsTo_fwdMap hV s_1.coe_nonneg
      (by rw [hfh s_1]; exact ⟨(hf₀_bij.mapsTo hz).1, fun hm => (hf₀_bij.mapsTo hz).2 (hAB hm)⟩)
  have hΦ_cont : ContinuousOn Φ H := fun z hz => by
    have hD : f₀ z ∈ H \ QuantumZipper.fwdHull V (s_1 : ℝ) := by
      rw [hfh s_1]; exact ⟨(hf₀_bij.mapsTo hz).1, fun hm => (hf₀_bij.mapsTo hz).2 (hAB hm)⟩
    have h1 := ((QuantumZipper.isMapOut_fwdMap hV hV0 s_1.coe_nonneg).1.1.continuousOn.continuousAt
      ((N1_1.isOpen_H.sdiff (hfh s_1 ▸ hA₁.isClosed)).mem_nhds hD)).sub continuousAt_const
    -- Wait: `isMapOut_fwdMap` is for `fwdMap + W s_1`, so `fwdMap` is continuous at `f₀ z`!
    have h2 : ContinuousAt (QuantumZipper.fwdMap V (s_1 : ℝ)) (f₀ z) :=
      h1.congr (Filter.Eventually.of_forall fun u => by ring)
    exact h2.comp_continuousWithinAt (hf₀_d.continuousOn z hz)
  have hψΦ : ∀ z ∈ H, QuantumZipper.fwdMapInv V (s_1 : ℝ) (Φ z) = f₀ z := fun z hz =>
    QuantumZipper.fwdMapInv_fwdMap hV hV0 s_1.coe_nonneg
      (by rw [hfh s_1]; exact ⟨(hf₀_bij.mapsTo hz).1, fun hm => (hf₀_bij.mapsTo hz).2 (hAB hm)⟩)
  let diff_H : ℂ → ℝ := fun z =>
    if hz : z ∈ H then L_f (x_1 : ℂ) z - (R (1, ⟨Φ z, hΦ_H z hz⟩) + ((Φ z).arg - (z - (x_1 : ℂ)).arg)) else 0
  have hdiff_cont : ContinuousOn diff_H H := fun z hz => by
    have hc1 : ContinuousOn (fun u => L_f (x_1 : ℂ) u) H :=
      hLf_ext.1.comp (continuousOn_const.prodMk continuousOn_id) fun u hu =>
        ⟨Or.inr rfl, Or.inl hu, fun h => by have : (0 : ℝ) < (x_1 : ℂ).im := h ▸ hu; simp at this⟩
    have hc2 : ContinuousOn (fun u => if hu : u ∈ H then R (1, ⟨Φ u, hΦ_H u hu⟩) else 0) H := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsub : Continuous fun u : H => (⟨Φ u.1, hΦ_H u.1 u.2⟩ : H) :=
        (continuousOn_iff_continuous_domRestrict.1 hΦ_cont).subtype_mk _
      exact (R.continuous.comp (continuous_const.prodMk hsub)).congr fun u => by simp [u.2]
    have hc3 : ContinuousOn (fun u => (Φ u).arg) H :=
      Complex.continuousOn_arg.comp hΦ_cont fun u hu => mem_slitPlane_of_im_pos (hΦ_H u hu)
    have hc4 : ContinuousOn (fun u => (u - (x_1 : ℂ)).arg) H :=
      Complex.continuousOn_arg.comp (continuousOn_id.sub continuousOn_const) fun u hu =>
        mem_slitPlane_of_im_pos (by simpa using hu)
    exact ((hc1.sub (hc2.add (hc3.sub hc4))) z hz).congr (fun u hu => by simp [diff_H, hu]) (by simp [diff_H, hz])
  have hdiff_int : ∀ z ∈ H, ∃ m : ℤ, diff_H z = m * fullTurn := fun z hz => by
    simp only [diff_H, dif_pos hz]
    have hne : (x_1 : ℂ) ≠ z := fun h => by have : (0 : ℝ) < (x_1 : ℂ).im := h ▸ hz; simp at this
    have h1 : ArgOf (L_f (x_1 : ℂ) z) ((f₀ z - S_1.η s_1) / (z - (x_1 : ℂ))) := by
      simpa only [hfext_eq hz, hfext_tip] using (hLf_ext.2 (x_1 : ℂ) (Or.inr rfl) z (Or.inl hz) hne).1
    have h2_a := hR_arg 1 ⟨Φ z, hΦ_H z hz⟩
    have hQ1_eq : Q (1, ⟨Φ z, hΦ_H z hz⟩) = (f₀ z - S_1.η s_1) / Φ z := by
      dsimp [Q]; simp only [Set.Icc.coe_one, one_mul, Real.toNNReal_coe, hψΦ z hz]
    rw [hQ1_eq] at h2_a
    have hΦ_ne : Φ z ≠ 0 := fun h => by have : (0 : ℝ) < (0 : ℂ).im := h ▸ hΦ_H z hz; simp at this
    have h2_b := N29_1.argOf_product (N6_4.argOf_arg hΦ_ne) (argOf_inv_of_argOf (N6_4.argOf_arg (sub_ne_zero.2 hne.symm)))
    have h2 := N29_1.argOf_product h2_a h2_b
    have hsimp : (f₀ z - S_1.η s_1) / Φ z * (Φ z * (z - (x_1 : ℂ))⁻¹) = (f₀ z - S_1.η s_1) / (z - (x_1 : ℂ)) := by
      field_simp [hΦ_ne, sub_ne_zero.2 hne.symm]
    rw [hsimp] at h2
    obtain ⟨m, hm⟩ := argOf_eq_add_zsmul h1 h2
    exact ⟨m, by linarith⟩
  -- Show `diff_H (y * I) → 0` as `y → +∞`, hence `diff_H = 0` everywhere on `H`!
  have hdiff_zero : ∀ z ∈ H, diff_H z = 0 := by
    -- Asymptotic estimate `‖f₀ z - (a_aff * z + b_aff)‖ ≤ C_B` on `H` from `ConformalImage.isMapOut_mapOut hB_h`!
    obtain ⟨C_B, hCB⟩ := (ConformalImage.isMapOut_mapOut hB_h).exists_norm_sub_le
    have hf₀_asymp : ∀ z ∈ H, ‖f₀ z - ((a_aff : ℂ) * z + (b_aff : ℂ))‖ ≤ C_B := fun z hz => by
      rw [← hmo_f₀ z hz, norm_sub_rev]
      exact hCB (f₀ z) (hf₀_bij.mapsTo hz)
    have hΦ_asymp : ∃ C_Φ : ℝ, ∀ z ∈ H, ‖Φ z - ((a_aff : ℂ) * z + (b_aff : ℂ) - (S_1.W s_1 : ℂ))‖ ≤ C_Φ := by
      obtain ⟨C_A, hCA⟩ := (ConformalImage.isMapOut_mapOut hA₁).exists_norm_sub_le
      refine ⟨C_A + C_B, fun z hz => ?_⟩
      have hD : f₀ z ∈ H \ Restart.fillH (S_1.track s_1) :=
        ⟨(hf₀_bij.mapsTo hz).1, fun hm => (hf₀_bij.mapsTo hz).2 (hAB hm)⟩
      have h1 : Φ z = ConformalImage.mapOut (Restart.fillH (S_1.track s_1)) (f₀ z) - (S_1.W s_1 : ℂ) :=
        (fwdMap_and_logDerivFwd_eq_mapOut hS1.1 hS1.2.1 hS1.2.2.1 (hfh s_1)).1 hD
      rw [h1]
      calc ‖ConformalImage.mapOut (Restart.fillH (S_1.track s_1)) (f₀ z) - (S_1.W s_1 : ℂ) - ((a_aff : ℂ) * z + (b_aff : ℂ) - (S_1.W s_1 : ℂ))‖
          = ‖(ConformalImage.mapOut (Restart.fillH (S_1.track s_1)) (f₀ z) - f₀ z) + (f₀ z - ((a_aff : ℂ) * z + (b_aff : ℂ)))‖ := by ring_nf
        _ ≤ ‖ConformalImage.mapOut (Restart.fillH (S_1.track s_1)) (f₀ z) - f₀ z‖ + ‖f₀ z - ((a_aff : ℂ) * z + (b_aff : ℂ))‖ := norm_add_le _ _
        _ ≤ C_A + C_B := add_le_add (hCA _ hD) (hf₀_asymp z hz)
    obtain ⟨C_Φ, hCΦ⟩ := hΦ_asymp
    -- Also `a₀_arg (y * I) → 0` as `y → +∞` (`canonDerivLog B (f₀ (y * I)) → 0`), and for huge `y`,
    -- `L_f x_1 (y * I) ∈ (-π/2, π/2)` and `(f₀ (y * I) - S_1.η s_1) / (y * I - x_1) → a_aff > 0`, so `L_f x_1 (y * I) → 0`!
    have hL_yI_lim : Tendsto (fun y : ℝ => L_f (x_1 : ℂ) ((y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      -- First: `(deriv f₀ z) → a_aff` as `Im z → ∞` (from `a₀_arg z = -(canonDerivLog B (f₀ z)).im → 0` and Cauchy estimate on `f₀ z - a_aff z - b_aff`)!
      -- Even simpler: for any `M₀ > 0` with `|a₀_arg (M₀ * I)| < π / 4` and `‖f₀ z - (a_aff * z + b_aff)‖ ≤ C_B`:
      -- Step A: `∃ M₀ > 0`, `∀ z, M₀ ≤ z.im → |a₀_arg z| < π / 4 ∧ ‖deriv f₀ z - a_aff‖ < a_aff / 2`!
      have ha₀_lim : Tendsto (fun z : ℂ => RLC.G8Det.Late.canonDerivLog B z) (cobounded ℂ ⊓ 𝓟 (H \ B)) (𝓝 0) :=
        RLC.G8Det.Late.tendsto_canonDerivLog_zero hB_h
      -- Since `‖f₀ z‖ ≥ a_aff * z.im - |b_aff| - C_B → ∞` as `z.im → ∞`:
      have hf₀_cob : Tendsto f₀ (comap Complex.im atTop ⊓ 𝓟 H) (cobounded ℂ ⊓ 𝓟 (H \ B)) := by
        refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (eventually_inf_principal.2 (Eventually.of_forall fun z hz => hf₀_bij.mapsTo hz))⟩
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono' _ (eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_))
          ((tendsto_atTop_add_const_right _ (-(|b_aff| + C_B)) (tendsto_comap.const_mul_atTop ha_aff)).mono_left inf_le_left)
        have h1 := hf₀_asymp z hz
        have h2 : a_aff * z.im ≤ ‖(a_aff : ℂ) * z‖ := by
          calc a_aff * z.im = ((a_aff : ℂ) * z).im := by simp
            _ ≤ |((a_aff : ℂ) * z).im| := le_abs_self _
            _ ≤ ‖(a_aff : ℂ) * z‖ := Complex.abs_im_le_norm _
        have h3 : ‖(a_aff : ℂ) * z‖ ≤ ‖(a_aff : ℂ) * z + (b_aff : ℂ)‖ + |b_aff| := by
          calc ‖(a_aff : ℂ) * z‖ = ‖((a_aff : ℂ) * z + (b_aff : ℂ)) - (b_aff : ℂ)‖ := by ring_nf
            _ ≤ ‖(a_aff : ℂ) * z + (b_aff : ℂ)‖ + ‖(b_aff : ℂ)‖ := norm_sub_le _ _
            _ = ‖(a_aff : ℂ) * z + (b_aff : ℂ)‖ + |b_aff| := by simp
        have h4 : ‖(a_aff : ℂ) * z + (b_aff : ℂ)‖ ≤ ‖f₀ z‖ + C_B := by
          calc ‖(a_aff : ℂ) * z + (b_aff : ℂ)‖ = ‖f₀ z - (f₀ z - ((a_aff : ℂ) * z + (b_aff : ℂ)))‖ := by ring_nf
            _ ≤ ‖f₀ z‖ + ‖f₀ z - ((a_aff : ℂ) * z + (b_aff : ℂ))‖ := norm_sub_le _ _
            _ ≤ ‖f₀ z‖ + C_B := add_le_add_left h1 _
        linarith
      have ha₀_small : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ z : ℂ, M₀ ≤ z.im → |a₀_arg z| < Real.pi / 4 := by
        have hlim := ((Complex.continuous_im.tendsto 0).neg.comp (ha₀_lim.comp hf₀_cob))
        simp only [Complex.zero_im, neg_zero] at hlim
        have hev := hlim (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < Real.pi / 4))
        rw [Filter.eventually_inf_principal, Filter.eventually_comap] at hev
        obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
        refine ⟨max M 1, le_max_right _ _, fun z hz => ?_⟩
        have hzH : z ∈ H := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hz
        have h1 := hM z.im ((le_max_left M 1).trans hz) z rfl hzH
        simpa [Metric.mem_ball, Real.dist_eq, ha₀_eq z hzH] using h1
      obtain ⟨M₀, hM₀_ge1, hM₀_a₀⟩ := ha₀_small
      -- Step B: Choose `M₁ ≥ M₀` huge so that for `y ≥ M₁`, BOTH:
      -- (i) `‖((f₀ (y * I) - f₀ (M₀ * I)) / (y * I - M₀ * I)) - a_aff‖ < a_aff / 2`, AND
      -- (ii) for ALL `u ∈ Icc 0 1`, setting `z(u) = (1 - u) * x_1 + u * (M₀ * I)`,
      --      `‖((f₀ (y * I) - f_ext (z u)) / (y * I - z u)) - a_aff‖ < a_aff / 2`!
      -- AND at `u = 1` (`z 1 = M₀ * I`): for `y` huge, the whole segment `[M₀ * I, y * I]` has
      -- `f₀ ((1 - s) * M₀ * I + s * y * I)`... wait: we can simply deform `w` from `M₀ * I` (limit `a₀_arg (M₀ * I) ∈ (-π/4, π/4)`)
      -- to `y * I` along `r ↦ (M₀ + r) * I`? No, along `r → 0⁺`, `w = (M₀ + r) * I` has `f₀ w - f₀ (M₀ * I) ≈ deriv f₀ (M₀ * I) * r * I`,
      -- not `a_aff`, UNLESS `M₀` is chosen large enough that `‖(f₀ w - f₀ z) / (w - z) - a_aff‖ < a_aff / 2` for ALL `z, w` with `Im ≥ M₀`!
      -- YES!! By `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` (Cauchy integral estimate on `ball z (z.im / 2)` for `g(ζ) = f₀ ζ - (a_aff * ζ + b_aff)` bounded by `C_B`!):
      -- `‖deriv f₀ ζ - a_aff‖ ≤ 2 * C_B / ζ.im` for ALL `ζ ∈ H`!!
      have hderiv_bound : ∀ ζ ∈ H, ‖deriv f₀ ζ - (a_aff : ℂ)‖ ≤ 2 * max C_B 0 / ζ.im := fun ζ hζ => by
        let g : ℂ → ℂ := fun u => f₀ u - ((a_aff : ℂ) * u + (b_aff : ℂ))
        have hg_d : DifferentiableOn ℂ g (Metric.closedBall ζ (ζ.im / 2)) := by
          have hsub : Metric.closedBall ζ (ζ.im / 2) ⊆ H := fun u hu => by
            have h1 : |u.im - ζ.im| ≤ ζ.im / 2 :=
              (Complex.abs_im_le_norm (u - ζ)).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
            have := (abs_le.1 h1).1; change 0 < u.im; linarith [show (0 : ℝ) < ζ.im from hζ]
          exact (hf₀_d.mono hsub).sub ((differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _))
        have hg_bd : ∀ u ∈ Metric.sphere ζ (ζ.im / 2), ‖g u‖ ≤ max C_B 0 := fun u hu => by
          have huH : u ∈ H := by
            have h1 : |u.im - ζ.im| ≤ ζ.im / 2 :=
              (Complex.abs_im_le_norm (u - ζ)).trans (le_of_eq (by simpa [Metric.mem_sphere, dist_eq_norm] using hu))
            have := (abs_le.1 h1).1; change 0 < u.im; linarith [show (0 : ℝ) < ζ.im from hζ]
          exact (hf₀_asymp u huH).trans (le_max_left _ _)
        have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hζ) hg_d.diffContOnCl (by positivity) hg_bd
        have hdg : deriv g ζ = deriv f₀ ζ - (a_aff : ℂ) := by
          have h1 := ((hf₀_d.differentiableAt (N1_1.isOpen_H.mem_nhds hζ)).hasDerivAt.sub
            (((hasDerivAt_id ζ).const_mul (a_aff : ℂ)).add_const (b_aff : ℂ))).deriv
          simpa [g] using h1
        rw [hdg] at hcauchy
        exact hcauchy.trans_eq (by field_simp; ring)
      -- Pick `M₁ := max M₀ (4 * max C_B 0 / a_aff + 1)`: on `{Im ≥ M₁}`, `‖deriv f₀ ζ - a_aff‖ < a_aff / 2`,
      -- so by MVT (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`), `‖(f₀ w - f₀ z) / (w - z) - a_aff‖ < a_aff / 2`!
      let M₁ : ℝ := max M₀ (4 * max C_B 0 / a_aff + 1)
      have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hdd_half : ∀ z w : ℂ, M₁ ≤ z.im → M₁ ≤ w.im → z ≠ w →
          ‖(f₀ w - f₀ z) / (w - z) - (a_aff : ℂ)‖ ≤ a_aff / 2 := fun z w hz hw hzw => by
        let g : ℂ → ℂ := fun u => f₀ u - (a_aff : ℂ) * u
        have hconv : Convex ℝ {u : ℂ | M₁ ≤ u.im} := convex_halfSpace_ge Complex.imLm.isLinear M₁
        have hg_d : ∀ u ∈ {u : ℂ | M₁ ≤ u.im}, HasDerivWithinAt g (deriv f₀ u - (a_aff : ℂ)) {u : ℂ | M₁ ≤ u.im} u ∧
            ‖deriv f₀ u - (a_aff : ℂ)‖ ≤ a_aff / 2 := fun u hu => by
          have huH : u ∈ H := lt_of_lt_of_le hM₁_pos hu
          refine ⟨((hf₀_d.differentiableAt (N1_1.isOpen_H.mem_nhds huH)).hasDerivAt.sub
            (by simpa using (hasDerivAt_id u).const_mul (a_aff : ℂ))).hasDerivWithinAt, ?_⟩
          refine (hderiv_bound u huH).trans ?_
          rw [div_le_iff₀ huH]
          have hM1_ge : 4 * max C_B 0 / a_aff + 1 ≤ u.im := (le_max_right _ _).trans hu
          have h1 : 4 * max C_B 0 ≤ a_aff * (u.im - 1) := by
            rw [← div_le_iff₀ ha_aff]; linarith
          nlinarith
        have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (fun u hu => (hg_d u hu).1)
          (fun u hu => (hg_d u hu).2) hz hw
        have heq : (f₀ w - f₀ z) / (w - z) - (a_aff : ℂ) = (g w - g z) / (w - z) := by
          dsimp [g]; field_simp [sub_ne_zero.2 hzw.symm]; ring
        rw [heq, norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hzw.symm))]
        linarith
      -- Therefore for ALL `y > M₁`, `L_f (M₁ * I) (y * I) ∈ (-π/2, π/2)`!
      have hL_M1_y : ∀ y : ℝ, M₁ < y → |L_f ((M₁ : ℂ) * Complex.I) ((y : ℂ) * Complex.I)| < Real.pi / 2 := fun y hy => by
        have hdd_re : ∀ r : ℝ, M₁ < r → 0 < ((f₀ ((r : ℂ) * Complex.I) - f₀ ((M₁ : ℂ) * Complex.I)) / ((r : ℂ) * Complex.I - (M₁ : ℂ) * Complex.I)).re := fun r hr => by
          have h1 := hdd_half ((M₁ : ℂ) * Complex.I) ((r : ℂ) * Complex.I) (by simp) (by simp [hr.le])
            (fun h => hr.ne' (by have := congrArg Complex.im h; simpa using this.symm))
          have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
          simp only [Complex.sub_re, Complex.ofReal_re] at h2; linarith
        have hcont_r : ContinuousOn (fun r : ℝ => L_f ((M₁ : ℂ) * Complex.I) ((r : ℂ) * Complex.I) -
            ((f₀ ((r : ℂ) * Complex.I) - f₀ ((M₁ : ℂ) * Complex.I)) / ((r : ℂ) * Complex.I - (M₁ : ℂ) * Complex.I)).arg) (Ioi M₁) := by
          have hc1 : ContinuousOn (fun r : ℝ => L_f ((M₁ : ℂ) * Complex.I) ((r : ℂ) * Complex.I)) (Ioi M₁) :=
            hLf_ext.1.comp (continuousOn_const.prodMk (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
              fun r hr => ⟨Or.inl (by change 0 < _; simpa using hM₁_pos), Or.inl (by change 0 < _; simpa using hM₁_pos.trans hr),
                fun h => hr.ne' (by have := congrArg Complex.im h; simpa using this.symm)⟩
          have hc2 : ContinuousOn (fun r : ℝ => ((f₀ ((r : ℂ) * Complex.I) - f₀ ((M₁ : ℂ) * Complex.I)) / ((r : ℂ) * Complex.I - (M₁ : ℂ) * Complex.I)).arg) (Ioi M₁) :=
            Complex.continuousOn_arg.comp
              ((((hf₀_d.continuousOn.comp (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
                fun r hr => by change 0 < _; simpa using hM₁_pos.trans hr).sub continuousOn_const).div
                ((Complex.continuous_ofReal.continuousOn.mul continuousOn_const).sub continuousOn_const)
                fun r hr => sub_ne_zero.2 fun h => hr.ne' (by have := congrArg Complex.im h; simpa using this)))
              fun r hr => Complex.mem_slitPlane_iff.2 (Or.inl (hdd_re r hr))
          exact hc1.sub hc2
        have hint_r : ∀ r ∈ Ioi M₁, ∃ m : ℤ, L_f ((M₁ : ℂ) * Complex.I) ((r : ℂ) * Complex.I) -
            ((f₀ ((r : ℂ) * Complex.I) - f₀ ((M₁ : ℂ) * Complex.I)) / ((r : ℂ) * Complex.I - (M₁ : ℂ) * Complex.I)).arg = m * fullTurn := fun r hr => by
          have hne : (M₁ : ℂ) * Complex.I ≠ (r : ℂ) * Complex.I := fun h => hr.ne' (by have := congrArg Complex.im h; simpa using this.symm)
          have h1 : ArgOf (L_f ((M₁ : ℂ) * Complex.I) ((r : ℂ) * Complex.I))
              ((f₀ ((r : ℂ) * Complex.I) - f₀ ((M₁ : ℂ) * Complex.I)) / ((r : ℂ) * Complex.I - (M₁ : ℂ) * Complex.I)) := by
            simpa only [hfext_eq (show (M₁ : ℂ) * Complex.I ∈ H by change 0 < _; simpa using hM₁_pos),
              hfext_eq (show (r : ℂ) * Complex.I ∈ H by change 0 < _; simpa using hM₁_pos.trans hr)] using
              (hLf_ext.2 _ (Or.inl (by change 0 < _; simpa using hM₁_pos)) _ (Or.inl (by change 0 < _; simpa using hM₁_pos.trans hr)) hne).1
          obtain ⟨m, hm⟩ := argOf_eq_add_zsmul h1 (N6_4.argOf_arg h1.1)
          exact ⟨m, by linarith⟩
        -- As `r → M₁⁺`, `L_f (M₁ * I) (r * I) → a₀_arg (M₁ * I) ∈ (-π/4, π/4)` and `arg(dd) ∈ (-π/2, π/2)`, so `m = 0`!
        have hlim_M1 : Tendsto (fun r : ℝ => L_f ((M₁ : ℂ) * Complex.I) ((r : ℂ) * Complex.I)) (𝓝[>] M₁) (𝓝 (a₀_arg ((M₁ : ℂ) * Complex.I))) :=
          (hLf_diag ((M₁ : ℂ) * Complex.I) (by change 0 < _; simpa using hM₁_pos)).comp
            (tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.mul continuous_const).tendsto M₁ |>.mono_left nhdsWithin_le_nhds,
              eventually_mem_nhdsWithin.mono fun r hr => ⟨by change 0 < _; simpa using hM₁_pos.trans hr,
                fun h => hr.ne' (by have := congrArg Complex.im h; simpa using this)⟩⟩)
        obtain ⟨r₀, hr₀_gt, hr₀_close⟩ := (self_mem_nhdsWithin.and (hlim_M1 (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < Real.pi / 4)))).exists
        have hdiff_y := N29_1.connected_turn_constant isPreconnected_Ioi hcont_r hint_r hy hr₀_gt
        obtain ⟨m, hm⟩ := hint_r r₀ hr₀_gt
        have ha₀_M1 : |a₀_arg ((M₁ : ℂ) * Complex.I)| < Real.pi / 4 := hM₀_a₀ _ (by simp [M₁, le_max_left])
        have harg_r0 : |((f₀ ((r₀ : ℂ) * Complex.I) - f₀ ((M₁ : ℂ) * Complex.I)) / ((r₀ : ℂ) * Complex.I - (M₁ : ℂ) * Complex.I)).arg| < Real.pi / 2 :=
          Complex.abs_arg_lt_pi_div_two_iff.2 (hdd_re r₀ hr₀_gt)
        have hLr0 : |L_f ((M₁ : ℂ) * Complex.I) ((r₀ : ℂ) * Complex.I)| < Real.pi / 2 := by
          simp only [Metric.mem_ball, Real.dist_eq] at hr₀_close
          have := abs_sub_abs_le_abs_sub (L_f ((M₁ : ℂ) * Complex.I) ((r₀ : ℂ) * Complex.I)) (a₀_arg ((M₁ : ℂ) * Complex.I))
          linarith
        have hm0 : m = 0 := by
          have habs : |(m : ℝ) * fullTurn| < Real.pi := by
            rw [← hm]; calc |L_f _ _ - Complex.arg _| ≤ |L_f _ _| + |Complex.arg _| := abs_sub _ _
              _ < Real.pi / 2 + Real.pi / 2 := add_lt_add hLr0 harg_r0
              _ = Real.pi := by ring
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < fullTurn by unfold fullTurn; positivity)] at habs
          have h1 : |(m : ℝ)| < 1 := by unfold fullTurn at habs; nlinarith [Real.pi_pos]
          exact_mod_cast (Int.abs_lt_one_iff.1 (by exact_mod_cast h1))
        have hLy_eq : L_f ((M₁ : ℂ) * Complex.I) ((y : ℂ) * Complex.I) =
            ((f₀ ((y : ℂ) * Complex.I) - f₀ ((M₁ : ℂ) * Complex.I)) / ((y : ℂ) * Complex.I - (M₁ : ℂ) * Complex.I)).arg := by
          have : L_f ((M₁ : ℂ) * Complex.I) ((y : ℂ) * Complex.I) -
              ((f₀ ((y : ℂ) * Complex.I) - f₀ ((M₁ : ℂ) * Complex.I)) / ((y : ℂ) * Complex.I - (M₁ : ℂ) * Complex.I)).arg = 0 := by
            rw [hdiff_y, hm, hm0]; simp
          linarith
        rw [hLy_eq]
        exact Complex.abs_arg_lt_pi_div_two_iff.2 (hdd_re y hy)
      -- Step C: Deform `z` continuously along `z_seg u := (1 - u) * x_1 + u * (M₁ * I)` (`u ∈ [0, 1]`) for huge `y`:
      -- on `[0, 1]`, `f_ext (z_seg u)` is bounded, so `(f₀ (y * I) - f_ext (z_seg u)) / (y * I - z_seg u) → a_aff > 0` UNIFORMLY in `u`!
      let z_seg : ℝ → ℂ := fun u => ((1 - u : ℝ) : ℂ) * (x_1 : ℂ) + (u : ℂ) * ((M₁ : ℂ) * Complex.I)
      have hz_seg_Hbar : ∀ u ∈ unitInterval, z_seg u ∈ Hbar := fun u hu => by
        change 0 ≤ (z_seg u).im; simp [z_seg]; exact mul_nonneg hu.1 hM₁_pos.le
      have hz_seg_K : ∀ u ∈ unitInterval, z_seg u ∈ H ∪ {(x_1 : ℂ)} := fun u hu => by
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · right; simp [z_seg]
        · left; change 0 < (z_seg u).im; simp [z_seg]; exact mul_pos hu0 hM₁_pos
      have hf_seg_bd : Bornology.IsBounded ((f_ext ∘ z_seg) '' unitInterval) :=
        (isCompact_Icc.image_of_continuousOn (hfext_c.comp (by fun_prop : Continuous z_seg).continuousOn hz_seg_Hbar)).isBounded
      obtain ⟨C_seg, hCseg⟩ := hf_seg_bd.subset_closedBall (0 : ℂ)
      let B_seg : ℝ := max C_seg 0 + |x_1| + M₁ + |b_aff| + max C_B 0 + 1
      have hdd_seg_re : ∀ y : ℝ, max (M₁ + 1) (4 * (B_seg + a_aff * B_seg) / a_aff + 1) < y →
          ∀ u ∈ unitInterval, 0 < ((f₀ ((y : ℂ) * Complex.I) - f_ext (z_seg u)) / ((y : ℂ) * Complex.I - z_seg u)).re := fun y hy u hu => by
        have hyM : M₁ + 1 < y := lt_of_le_of_lt (le_max_left _ _) hy
        have hy_big : 4 * (B_seg + a_aff * B_seg) / a_aff + 1 < y := lt_of_le_of_lt (le_max_right _ _) hy
        have hy_pos : 0 < y := by linarith
        have hz_norm : ‖z_seg u‖ ≤ |x_1| + M₁ := by
          calc ‖z_seg u‖ ≤ ‖((1 - u : ℝ) : ℂ) * (x_1 : ℂ)‖ + ‖(u : ℂ) * ((M₁ : ℂ) * Complex.I)‖ := norm_add_le _ _
            _ = |1 - u| * |x_1| + |u| * M₁ := by simp [abs_of_pos hM₁_pos]
            _ ≤ 1 * |x_1| + 1 * M₁ := add_le_add
                (mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg (sub_nonneg.2 hu.2)]; linarith [hu.1]) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hu.1]; exact hu.2) hM₁_pos.le)
            _ = |x_1| + M₁ := by ring
        have hden_ge : y - M₁ ≤ ‖(y : ℂ) * Complex.I - z_seg u‖ := by
          have him : (z_seg u).im ≤ M₁ := by
            simp only [z_seg, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
            nlinarith [hu.2, hM₁_pos]
          calc y - M₁ ≤ ((y : ℂ) * Complex.I - z_seg u).im := by simp; linarith
            _ ≤ |((y : ℂ) * Complex.I - z_seg u).im| := le_abs_self _
            _ ≤ ‖(y : ℂ) * Complex.I - z_seg u‖ := Complex.abs_im_le_norm _
        have hden_pos : 0 < ‖(y : ℂ) * Complex.I - z_seg u‖ := lt_of_lt_of_le (by linarith) hden_ge
        have hnum_le : ‖(f₀ ((y : ℂ) * Complex.I) - f_ext (z_seg u)) - (a_aff : ℂ) * ((y : ℂ) * Complex.I - z_seg u)‖ ≤
            B_seg + a_aff * B_seg := by
          have h1 := hf₀_asymp ((y : ℂ) * Complex.I) (by change 0 < _; simpa using hy_pos)
          have h2 : ‖f_ext (z_seg u)‖ ≤ max C_seg 0 := by
            have := hCseg ⟨u, hu, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right] at this; exact this.trans (le_max_left _ _)
          have heq : (f₀ ((y : ℂ) * Complex.I) - f_ext (z_seg u)) - (a_aff : ℂ) * ((y : ℂ) * Complex.I - z_seg u) =
              (f₀ ((y : ℂ) * Complex.I) - ((a_aff : ℂ) * ((y : ℂ) * Complex.I) + (b_aff : ℂ))) +
              (b_aff : ℂ) - f_ext (z_seg u) + (a_aff : ℂ) * z_seg u := by ring
          rw [heq]
          calc ‖_‖ ≤ ‖f₀ ((y : ℂ) * Complex.I) - ((a_aff : ℂ) * ((y : ℂ) * Complex.I) + (b_aff : ℂ))‖ + ‖(b_aff : ℂ)‖ +
                ‖f_ext (z_seg u)‖ + ‖(a_aff : ℂ) * z_seg u‖ := by
                  have := norm_add_le (f₀ ((y : ℂ) * Complex.I) - ((a_aff : ℂ) * ((y : ℂ) * Complex.I) + (b_aff : ℂ)) + (b_aff : ℂ) - f_ext (z_seg u)) ((a_aff : ℂ) * z_seg u)
                  have := norm_sub_le (f₀ ((y : ℂ) * Complex.I) - ((a_aff : ℂ) * ((y : ℂ) * Complex.I) + (b_aff : ℂ)) + (b_aff : ℂ)) (f_ext (z_seg u))
                  have := norm_add_le (f₀ ((y : ℂ) * Complex.I) - ((a_aff : ℂ) * ((y : ℂ) * Complex.I) + (b_aff : ℂ))) (b_aff : ℂ)
                  linarith
            _ ≤ max C_B 0 + |b_aff| + max C_seg 0 + a_aff * (|x_1| + M₁) := by
                  have h3 : ‖(a_aff : ℂ) * z_seg u‖ ≤ a_aff * (|x_1| + M₁) := by
                    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_aff.le]; exact mul_le_mul_of_nonneg_left hz_norm ha_aff.le
                  simpa using add_le_add (add_le_add (add_le_add (h1.trans (le_max_left _ _)) le_rfl) h2) h3
            _ ≤ B_seg + a_aff * B_seg := by
                  have hB1 : |x_1| + M₁ ≤ B_seg := by dsimp [B_seg]; linarith [le_max_right C_seg 0, abs_nonneg b_aff, le_max_right C_B 0]
                  have hB2 : max C_B 0 + |b_aff| + max C_seg 0 ≤ B_seg := by dsimp [B_seg]; linarith [abs_nonneg x_1, hM₁_pos]
                  nlinarith
        have hdiv_lt : ‖(f₀ ((y : ℂ) * Complex.I) - f_ext (z_seg u)) / ((y : ℂ) * Complex.I - z_seg u) - (a_aff : ℂ)‖ < a_aff / 2 := by
          have hne : (y : ℂ) * Complex.I - z_seg u ≠ 0 := norm_pos_iff.1 hden_pos
          rw [sub_eq_add_neg, show (f₀ ((y : ℂ) * Complex.I) - f_ext (z_seg u)) / ((y : ℂ) * Complex.I - z_seg u) + -(a_aff : ℂ) =
            ((f₀ ((y : ℂ) * Complex.I) - f_ext (z_seg u)) - (a_aff : ℂ) * ((y : ℂ) * Complex.I - z_seg u)) / ((y : ℂ) * Complex.I - z_seg u) by
              field_simp [hne]; ring, norm_div, div_lt_iff₀ hden_pos]
          have h1 : 4 * (B_seg + a_aff * B_seg) < a_aff * (y - M₁) := by
            have hBM : M₁ < B_seg := by dsimp [B_seg]; linarith [le_max_right C_seg 0, abs_nonneg x_1, abs_nonneg b_aff, le_max_right C_B 0]
            have h2 : 4 * (B_seg + a_aff * B_seg) < a_aff * y - a_aff := by
              rw [← div_lt_iff₀ ha_aff]; linarith
            -- Notice `y - M₁ > 2 * (B_seg + a_aff * B_seg) / a_aff` because `4 * (B_seg + a_aff * B_seg) / a_aff > 2 * M₁`!
            have h3 : 2 * M₁ < 2 * (B_seg + a_aff * B_seg) / a_aff := by
              rw [lt_div_iff₀ ha_aff]; nlinarith
            linarith
          nlinarith
        have hre := (abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm _) hdiv_lt)).1
        simp only [Complex.sub_re, Complex.ofReal_re] at hre; linarith
      -- So for `y > Y₀`, `L_f x_1 (y * I) = arg ((f₀ (y * I) - S_1.η s_1) / (y * I - x_1)) → arg(a_aff) = 0`!
      have hLy_eq : ∀ᶠ y : ℝ in atTop, L_f (x_1 : ℂ) ((y : ℂ) * Complex.I) =
          ((f₀ ((y : ℂ) * Complex.I) - S_1.η s_1) / ((y : ℂ) * Complex.I - (x_1 : ℂ))).arg := by
        filter_upwards [eventually_gt_atTop (max (M₁ + 1) (4 * (B_seg + a_aff * B_seg) / a_aff + 1))] with y hy
        have hyM : M₁ < y := by linarith [le_max_left (M₁ + 1) (4 * (B_seg + a_aff * B_seg) / a_aff + 1)]
        have hyH : (y : ℂ) * Complex.I ∈ H := by change 0 < _; simpa using hM₁_pos.trans hyM
        have hne_u : ∀ u ∈ unitInterval, z_seg u ≠ (y : ℂ) * Complex.I := fun u hu h => by
          have him := congrArg Complex.im h
          simp only [z_seg, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at him
          nlinarith [hu.2, hM₁_pos]
        have hcont_u : ContinuousOn (fun u : ℝ => L_f (z_seg u) ((y : ℂ) * Complex.I) -
            ((f₀ ((y : ℂ) * Complex.I) - f_ext (z_seg u)) / ((y : ℂ) * Complex.I - z_seg u)).arg) unitInterval := by
          have hc1 : ContinuousOn (fun u => L_f (z_seg u) ((y : ℂ) * Complex.I)) unitInterval :=
            hLf_ext.1.comp (((by fun_prop : Continuous z_seg).continuousOn).prodMk continuousOn_const)
              fun u hu => ⟨hz_seg_K u hu, Or.inl hyH, hne_u u hu⟩
          have hc2 : ContinuousOn (fun u => ((f₀ ((y : ℂ) * Complex.I) - f_ext (z_seg u)) / ((y : ℂ) * Complex.I - z_seg u)).arg) unitInterval :=
            Complex.continuousOn_arg.comp
              ((continuousOn_const.sub (hfext_c.comp (by fun_prop : Continuous z_seg).continuousOn hz_seg_Hbar)).div
                (continuousOn_const.sub (by fun_prop : Continuous z_seg).continuousOn) fun u hu => sub_ne_zero.2 (hne_u u hu).symm)
              fun u hu => Complex.mem_slitPlane_iff.2 (Or.inl (hdd_seg_re y hy u hu))
          exact hc1.sub hc2
        have hint_u : ∀ u ∈ unitInterval, ∃ m : ℤ, L_f (z_seg u) ((y : ℂ) * Complex.I) -
            ((f₀ ((y : ℂ) * Complex.I) - f_ext (z_seg u)) / ((y : ℂ) * Complex.I - z_seg u)).arg = m * fullTurn := fun u hu => by
          have h1 : ArgOf (L_f (z_seg u) ((y : ℂ) * Complex.I))
              ((f₀ ((y : ℂ) * Complex.I) - f_ext (z_seg u)) / ((y : ℂ) * Complex.I - z_seg u)) := by
            simpa only [hfext_eq hyH] using (hLf_ext.2 _ (hz_seg_K u hu) _ (Or.inl hyH) (hne_u u hu)).1
          obtain ⟨m, hm⟩ := argOf_eq_add_zsmul h1 (N6_4.argOf_arg h1.1)
          exact ⟨m, by linarith⟩
        have hconst := N29_1.connected_turn_constant isPreconnected_Icc hcont_u hint_u unitInterval.zero_mem unitInterval.one_mem
        obtain ⟨m, hm⟩ := hint_u 1 unitInterval.one_mem
        have hz1 : z_seg 1 = (M₁ : ℂ) * Complex.I := by simp [z_seg]
        have hz0 : z_seg 0 = (x_1 : ℂ) := by simp [z_seg]
        have hm0 : m = 0 := by
          have h1 : |L_f (z_seg 1) ((y : ℂ) * Complex.I)| < Real.pi / 2 := hz1 ▸ hL_M1_y y hyM
          have h2 : |((f₀ ((y : ℂ) * Complex.I) - f_ext (z_seg 1)) / ((y : ℂ) * Complex.I - z_seg 1)).arg| < Real.pi / 2 :=
            Complex.abs_arg_lt_pi_div_two_iff.2 (hdd_seg_re y hy 1 unitInterval.one_mem)
          have habs : |(m : ℝ) * fullTurn| < Real.pi := by
            rw [← hm]; calc |L_f _ _ - Complex.arg _| ≤ |L_f _ _| + |Complex.arg _| := abs_sub _ _
              _ < Real.pi / 2 + Real.pi / 2 := add_lt_add h1 h2
              _ = Real.pi := by ring
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < fullTurn by unfold fullTurn; positivity)] at habs
          have h3 : |(m : ℝ)| < 1 := by unfold fullTurn at habs; nlinarith [Real.pi_pos]
          exact_mod_cast (Int.abs_lt_one_iff.1 (by exact_mod_cast h3))
        have h0_eq : L_f (z_seg 0) ((y : ℂ) * Complex.I) -
            ((f₀ ((y : ℂ) * Complex.I) - f_ext (z_seg 0)) / ((y : ℂ) * Complex.I - z_seg 0)).arg = 0 := by
          rw [hconst, hm, hm0]; simp
        rw [hz0, hfext_tip] at h0_eq; linarith
      -- Now `(f₀ (y * I) - S_1.η s_1) / (y * I - x_1) → a_aff > 0`, whose `arg` is `0`!
      have hq_lim : Tendsto (fun y : ℝ => (f₀ ((y : ℂ) * Complex.I) - S_1.η s_1) / ((y : ℂ) * Complex.I - (x_1 : ℂ))) atTop (𝓝 (a_aff : ℂ)) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [eventually_gt_atTop (max 1 ((max C_B 0 + |b_aff| + ‖S_1.η s_1‖ + a_aff * |x_1| + 1) / ε))] with y hy
        have hy1 : 1 < y := lt_of_le_of_lt (le_max_left _ _) hy
        have hy_pos : 0 < y := zero_lt_one.trans hy1
        have hden_ge : y ≤ ‖(y : ℂ) * Complex.I - (x_1 : ℂ)‖ := by
          calc y = |((y : ℂ) * Complex.I - (x_1 : ℂ)).im| := by simp [abs_of_pos hy_pos]
            _ ≤ ‖(y : ℂ) * Complex.I - (x_1 : ℂ)‖ := Complex.abs_im_le_norm _
        have hne : (y : ℂ) * Complex.I - (x_1 : ℂ) ≠ 0 := norm_pos_iff.1 (hy_pos.trans_le hden_ge)
        rw [dist_eq_norm, show (f₀ ((y : ℂ) * Complex.I) - S_1.η s_1) / ((y : ℂ) * Complex.I - (x_1 : ℂ)) - (a_aff : ℂ) =
          ((f₀ ((y : ℂ) * Complex.I) - ((a_aff : ℂ) * ((y : ℂ) * Complex.I) + (b_aff : ℂ))) + (b_aff : ℂ) - S_1.η s_1 + (a_aff : ℂ) * (x_1 : ℂ)) /
            ((y : ℂ) * Complex.I - (x_1 : ℂ)) by field_simp [hne]; ring, norm_div]
        have hnum : ‖(f₀ ((y : ℂ) * Complex.I) - ((a_aff : ℂ) * ((y : ℂ) * Complex.I) + (b_aff : ℂ))) + (b_aff : ℂ) - S_1.η s_1 + (a_aff : ℂ) * (x_1 : ℂ)‖ ≤
            max C_B 0 + |b_aff| + ‖S_1.η s_1‖ + a_aff * |x_1| := by
          have h1 := (hf₀_asymp ((y : ℂ) * Complex.I) (by change 0 < _; simpa using hy_pos)).trans (le_max_left _ _)
          have h2 : ‖(a_aff : ℂ) * (x_1 : ℂ)‖ = a_aff * |x_1| := by simp [abs_of_pos ha_aff]
          have := norm_add_le ((f₀ ((y : ℂ) * Complex.I) - ((a_aff : ℂ) * ((y : ℂ) * Complex.I) + (b_aff : ℂ))) + (b_aff : ℂ) - S_1.η s_1) ((a_aff : ℂ) * (x_1 : ℂ))
          have := norm_sub_le ((f₀ ((y : ℂ) * Complex.I) - ((a_aff : ℂ) * ((y : ℂ) * Complex.I) + (b_aff : ℂ))) + (b_aff : ℂ)) (S_1.η s_1)
          have := norm_add_le (f₀ ((y : ℂ) * Complex.I) - ((a_aff : ℂ) * ((y : ℂ) * Complex.I) + (b_aff : ℂ))) (b_aff : ℂ)
          simp only [Complex.norm_real, Real.norm_eq_abs] at *
          linarith
        calc _ ≤ (max C_B 0 + |b_aff| + ‖S_1.η s_1‖ + a_aff * |x_1|) / y :=
              div_le_div₀ (by positivity) hnum hy_pos hden_ge
          _ < ε := by
              rw [div_lt_iff₀ hy_pos]
              have h2 : (max C_B 0 + |b_aff| + ‖S_1.η s_1‖ + a_aff * |x_1| + 1) / ε < y := lt_of_le_of_lt (le_max_right _ _) hy
              have h3 := (div_lt_iff₀ hε).1 h2
              linarith
      have harg_lim := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using ha_aff)))).tendsto.comp hq_lim
      rw [Complex.arg_ofReal_of_nonneg ha_aff.le] at harg_lim
      exact harg_lim.congr' (hLy_eq.mono fun _ h => h.symm)
    -- Also `R (1, Φ (y * I)) → 0` and `(Φ (y * I)).arg - (y * I - x_1).arg → π/2 - π/2 = 0`!
    have hΦ_div : Tendsto (fun y : ℝ => Φ ((y : ℂ) * Complex.I) / ((y : ℂ) * Complex.I)) atTop (𝓝 (a_aff : ℂ)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [eventually_gt_atTop (max 1 ((max C_Φ 0 + |b_aff| + |S_1.W s_1| + 1) / ε))] with y hy
      have hy_pos : 0 < y := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hy)
      have hne : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hy_pos.ne') Complex.I_ne_zero
      rw [dist_eq_norm, show Φ ((y : ℂ) * Complex.I) / ((y : ℂ) * Complex.I) - (a_aff : ℂ) =
        (Φ ((y : ℂ) * Complex.I) - ((a_aff : ℂ) * ((y : ℂ) * Complex.I) + (b_aff : ℂ) - (S_1.W s_1 : ℂ)) + (b_aff : ℂ) - (S_1.W s_1 : ℂ)) /
          ((y : ℂ) * Complex.I) by field_simp [hne]; ring, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
      have h1 := (hCΦ ((y : ℂ) * Complex.I) (by change 0 < _; simpa using hy_pos)).trans (le_max_left _ _)
      have h2 := norm_sub_le (Φ ((y : ℂ) * Complex.I) - ((a_aff : ℂ) * ((y : ℂ) * Complex.I) + (b_aff : ℂ) - (S_1.W s_1 : ℂ)) + (b_aff : ℂ)) (S_1.W s_1 : ℂ)
      have h3 := norm_add_le (Φ ((y : ℂ) * Complex.I) - ((a_aff : ℂ) * ((y : ℂ) * Complex.I) + (b_aff : ℂ) - (S_1.W s_1 : ℂ))) (b_aff : ℂ)
      simp only [Complex.norm_real, Real.norm_eq_abs] at h2 h3
      have h4 : (max C_Φ 0 + |b_aff| + |S_1.W s_1| + 1) / ε < y := lt_of_le_of_lt (le_max_right _ _) hy
      rw [div_lt_iff₀ hy_pos]
      have h5 := (div_lt_iff₀ hε).1 h4
      linarith
    have hΦ_norm_top : Tendsto (fun y : ℝ => ‖Φ ((y : ℂ) * Complex.I)‖) atTop atTop := by
      have h1 := (continuous_norm.tendsto _).comp hΦ_div
      simp only [Complex.norm_real, Real.norm_of_nonneg ha_aff.le] at h1
      have hev := h1 (Ioi_mem_nhds (half_pos ha_aff))
      refine tendsto_atTop_mono' _ (by
        filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with y hy hy0
        have hny : ‖(y : ℂ) * Complex.I‖ = y := by simp [abs_of_pos hy0]
        rw [norm_div, hny, lt_div_iff₀ hy0] at hy
        exact hy.le) (tendsto_id.const_mul_atTop (half_pos ha_aff))
    have hR_yI_lim : Tendsto (fun y : ℝ => if hy : 0 < y then R (1, ⟨Φ ((y : ℂ) * Complex.I), hΦ_H _ (by change 0 < _; simpa using hy)⟩) else 0) atTop (𝓝 0) := by
      have hQ1_lim : Tendsto (fun y : ℝ => if hy : 0 < y then Q (1, ⟨Φ ((y : ℂ) * Complex.I), hΦ_H _ (by change 0 < _; simpa using hy)⟩) else 1) atTop (𝓝 1) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [eventually_gt_atTop (0 : ℝ), hΦ_norm_top (eventually_gt_atTop (C_Q / ε))] with y hy hnorm
        rw [dif_pos hy, dist_eq_norm]
        exact (hQ_asymp 1 ⟨Φ ((y : ℂ) * Complex.I), hΦ_H _ (by change 0 < _; simpa using hy)⟩).trans_lt
          ((div_lt_iff₀ (by positivity)).2 (by have := (div_lt_iff₀ hε).1 hnorm; linarith))
      have harg_lim := (Complex.continuousAt_arg (show (1 : ℂ) ∈ Complex.slitPlane by left; norm_num)).tendsto.comp hQ1_lim
      rw [Complex.arg_one] at harg_lim
      refine harg_lim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hΦ_norm_top (eventually_gt_atTop (2 * C_Q))] with y hy hnorm
      rw [dif_pos hy, dif_pos hy, hR_arg_large _ hnorm]
    have harg_diff_lim : Tendsto (fun y : ℝ => (Φ ((y : ℂ) * Complex.I)).arg - ((y : ℂ) * Complex.I - (x_1 : ℂ)).arg) atTop (𝓝 0) := by
      -- Both `Φ (y * I) / (y * I) → a_aff > 0` and `(y * I - x_1) / (y * I) → 1 > 0`!
      have h1 : Tendsto (fun y : ℝ => (Φ ((y : ℂ) * Complex.I) / ((y : ℂ) * Complex.I)).arg) atTop (𝓝 0) := by
        simpa [Complex.arg_ofReal_of_nonneg ha_aff.le] using
          (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using ha_aff)))).tendsto.comp hΦ_div
      have h2_q : Tendsto (fun y : ℝ => ((y : ℂ) * Complex.I - (x_1 : ℂ)) / ((y : ℂ) * Complex.I)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun y : ℝ => (1 : ℂ) - (x_1 : ℂ) / ((y : ℂ) * Complex.I)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_zero_iff_norm_tendsto_zero.2 (by
            refine (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun y : ℝ => |x_1| / y) atTop (𝓝 0)).congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
            simp [norm_div, abs_of_pos hy]))
        rw [sub_zero] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        have hne : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hy.ne') Complex.I_ne_zero
        field_simp [hne]
      have h2 : Tendsto (fun y : ℝ => (((y : ℂ) * Complex.I - (x_1 : ℂ)) / ((y : ℂ) * Complex.I)).arg) atTop (𝓝 0) := by
        simpa [Complex.arg_one] using
          (Complex.continuousAt_arg (show (1 : ℂ) ∈ Complex.slitPlane by left; norm_num)).tendsto.comp h2_q
      refine (h1.sub h2).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hΦ_div (Metric.ball_mem_nhds (a_aff : ℂ) (half_pos ha_aff)),
        h2_q (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with y hy hΦb h2b
      -- For `z ∈ H` and `q = z / (y * I)` with `Re q > 0`, `z.arg = π/2 + q.arg`!
      have harg_split : ∀ z : ℂ, 0 < z.im → 0 < (z / ((y : ℂ) * Complex.I)).re →
          z.arg = Real.pi / 2 + (z / ((y : ℂ) * Complex.I)).arg := fun z hz hre => by
        have hne : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hy.ne') Complex.I_ne_zero
        have hq_arg : |(z / ((y : ℂ) * Complex.I)).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 hre
        have hI_arg : ((y : ℂ) * Complex.I).arg = Real.pi / 2 := by
          rw [Complex.arg_mul_I_of_im_nonpos] <;> simp [hy.le]
          · rw [Complex.arg_ofReal_of_nonneg hy.le]; ring
        have hprod := Complex.arg_mul (by intro h0; rw [h0] at hre; simp at hre) hne
        -- `arg (z / (y * I) * (y * I)) = arg (z / (y * I)) + π / 2` since `arg(q) + π/2 ∈ (0, π) ⊆ (-π, π]`!
        rw [div_mul_cancel₀ _ hne, hI_arg] at hprod
        have hlt : -Real.pi < (z / ((y : ℂ) * Complex.I)).arg + Real.pi / 2 := by linarith [(abs_lt.1 hq_arg).1, Real.pi_pos]
        have hle : (z / ((y : ℂ) * Complex.I)).arg + Real.pi / 2 ≤ Real.pi := by linarith [(abs_lt.1 hq_arg).2]
        rw [Complex.arg_eq_iff] at hprod ⊢
        -- Even simpler: `z.arg = (q * (y * I)).arg = q.arg + π/2` by `argOf_eq_add_zsmul`!
        have hz_ne : z ≠ 0 := fun h0 => by rw [h0] at hz; simp at hz
        have hp := N29_1.argOf_product (N6_4.argOf_arg (div_ne_zero hz_ne hne)) (N6_4.argOf_arg hne)
        rw [div_mul_cancel₀ _ hne, hI_arg] at hp
        obtain ⟨m, hm⟩ := argOf_eq_add_zsmul (N6_4.argOf_arg hz_ne) hp
        have hz_arg : 0 < z.arg ∧ z.arg < Real.pi := ⟨Complex.arg_pos_iff.2 (Or.inl hz), Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')⟩
        have hm0 : m = 0 := by
          have habs : |(m : ℝ) * fullTurn| < Real.pi := by
            rw [show (m : ℝ) * fullTurn = z.arg - ((z / ((y : ℂ) * Complex.I)).arg + Real.pi / 2) by linarith]
            rw [abs_lt]; constructor <;> linarith [hz_arg.1, hz_arg.2, (abs_lt.1 hq_arg).1, (abs_lt.1 hq_arg).2]
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < fullTurn by unfold fullTurn; positivity)] at habs
          have : |(m : ℝ)| < 1 := by unfold fullTurn at habs; nlinarith [Real.pi_pos]
          exact_mod_cast (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
        rw [hm0] at hm; simp at hm; linarith
      have hre1 : 0 < (Φ ((y : ℂ) * Complex.I) / ((y : ℂ) * Complex.I)).re := by
        simp only [Metric.mem_ball, dist_eq_norm] at hΦb
        have := (abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm _) hΦb)).1
        simp only [Complex.sub_re, Complex.ofReal_re] at this; linarith
      have hre2 : 0 < (((y : ℂ) * Complex.I - (x_1 : ℂ)) / ((y : ℂ) * Complex.I)).re := by
        simp only [Metric.mem_ball, dist_eq_norm] at h2b
        have := (abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm _) h2b)).1
        simp only [Complex.sub_re, Complex.one_re] at this; linarith
      rw [harg_split _ (hΦ_H _ (by change 0 < _; simpa using hy)) hre1,
          harg_split _ (by change 0 < _; simpa using hy) hre2]
      ring
    have hdiff_lim : Tendsto (fun y : ℝ => diff_H ((y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      have h := hL_yI_lim.sub (hR_yI_lim.add harg_diff_lim)
      simp only [add_zero, sub_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      simp [diff_H, dif_pos (show (y : ℂ) * Complex.I ∈ H by change 0 < _; simpa using hy), dif_pos hy]
    intro z hz
    have hconst : ∀ᶠ y : ℝ in atTop, diff_H ((y : ℂ) * Complex.I) = diff_H z := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      exact N29_1.connected_turn_constant (convex_halfSpace_im_gt 0).isPreconnected hdiff_cont hdiff_int
        (by change 0 < _; simpa using hy) hz
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)) hdiff_lim
  -- From `diff_H w = 0`: `(w - x_1).arg + L_f x_1 w = (Φ w).arg + R (1, Φ w)`!
  have hstep2 : (w - (x_1 : ℂ)).arg + L_f (x_1 : ℂ) w = (Φ w).arg + R (1, ⟨Φ w, hΦ_H w hwH⟩) := by
    have h := hdiff_zero w hwH
    simp only [diff_H, dif_pos hwH] at h
    linarith
  -- Step 3: Loewner time homotopy on `u ∈ [0, 1]` for `g(u) := (ζ u).arg + R (u, ζ u) - p0.arg (cl S_1 (u * s_1)) t`!
  rw [hstep2]
  let p0 := boundaryPassage k θ_1 S_1.path
  have hw_compl : f₀ w ∈ H \ QuantumZipper.fwdHull V (s_1 : ℝ) := by
    rw [hfh s_1]; exact ⟨(hf₀_bij.mapsTo hwH).1, fun hm => (hf₀_bij.mapsTo hwH).2 (hAB hm)⟩
  let ζ : unitInterval → ℂ := fun u => QuantumZipper.fwdMap V ((u : ℝ) * (s_1 : ℝ)) (f₀ w)
  have hζ_H : ∀ u : unitInterval, ζ u ∈ H := fun u =>
    QuantumZipper.FwdHolo.mapsTo_fwdMap hV (mul_nonneg u.2.1 s_1.coe_nonneg)
      ⟨hw_compl.1, fun hm => hw_compl.2 (QuantumZipper.fwdHull_mono hV (mul_nonneg u.2.1 s_1.coe_nonneg)
        (mul_le_of_le_one_left s_1.coe_nonneg u.2.2) hm)⟩
  have hζ_cont : Continuous ζ :=
    (QuantumZipper.FwdHolo.continuousOn_fwdMap_time hV s_1.coe_nonneg hw_compl).comp_continuous
      (continuous_subtype_val.mul continuous_const) fun u =>
        ⟨mul_nonneg u.2.1 s_1.coe_nonneg, mul_le_of_le_one_left s_1.coe_nonneg u.2.2⟩
  have hS1_fin : ∀ r ∈ Ico (0 : ℝ) 1, S_1.path.run r ≠ pole := fun r hr => by
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · rw [hS1.2.2.2.2.2.1.1]; exact OnePoint.coe_ne_infty _
    · obtain ⟨z, _, hz⟩ := hS1.2.2.2.2.2.2 ⟨hr0, hr.2⟩; rw [hz]; exact OnePoint.coe_ne_infty _
  have hp0_sec := boundaryPassage_spec (k := k) (θ := θ_1) hS1_fin
    (fun r₁ hr₁ r₂ hr₂ h => hS1.2.2.2.2.1 ⟨hr₁.1, hr₁.2.le⟩ ⟨hr₂.1, hr₂.2.le⟩ h)
    (by simp [hS1.2.2.2.2.2.1.1, realPt])
    (fun r hr => by obtain ⟨z, hzH, hz⟩ := hS1.2.2.2.2.2.2 hr; rw [hz]; exact hzH.le)
  let cl_u : unitInterval → ℝ := fun u => StrongMarkov.cl S_1 ((u : ℝ) * (s_1 : ℝ)).toNNReal
  have hcl_cont : Continuous cl_u := by
    -- `cl_u u = (hS1_homeo.symm (pt (S_1.η (u * s_1)))).1`, continuous since `S_1.path` is simple!
    have hS1_homeo := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun r : unitInterval => (⟨S_1.path.run r, ⟨r.1, r.2, rfl⟩⟩ : S_1.path.trace))
        ⟨fun r₁ r₂ h => Subtype.ext (hS1.2.2.2.2.1 r₁.2 r₂.2 (congrArg Subtype.val h)),
         fun ⟨z, r, hr, hrz⟩ => ⟨⟨r, hr⟩, Subtype.ext hrz⟩⟩)
      (((N17_2Window.continuous_run S_1.path).subtype_mk fun r => ⟨r.1, r.2, rfl⟩).comp continuous_subtype_val)
    have heq : cl_u = fun u => (hS1_homeo.symm ⟨pt (S_1.η ((u : ℝ) * (s_1 : ℝ)).toNNReal),
        ⟨StrongMarkov.cl S_1 _, StrongMarkov.cl_mem S_1 _, run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 _⟩⟩).1 := by
      funext u
      have h1 : hS1_homeo ⟨StrongMarkov.cl S_1 ((u : ℝ) * (s_1 : ℝ)).toNNReal, StrongMarkov.cl_mem S_1 _⟩ =
          ⟨pt (S_1.η ((u : ℝ) * (s_1 : ℝ)).toNNReal), _⟩ := Subtype.ext (run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 _)
      exact (congrArg Subtype.val (hS1_homeo.symm_apply_eq.2 h1.symm)).symm
    rw [heq]
    exact continuous_subtype_val.comp (hS1_homeo.symm.continuous.comp
      ((OnePoint.continuous_coe.comp ((N2_5.continuous_eta_of_generated hS1.1).comp
        (continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const)))).subtype_mk _))
  have hcl_lt : ∀ u : unitInterval, cl_u u < t := fun u =>
    (StrongMarkov.cl_mono S_1 (by rw [Real.toNNReal_le_iff_le_coe]; exact mul_le_of_le_one_left s_1.coe_nonneg u.2.2)).trans_lt ht_gt
  let g_hom : unitInterval → ℝ := fun u => (ζ u).arg + R (u, ⟨ζ u, hζ_H u⟩) - p0.arg (cl_u u) t
  have hg_cont : Continuous g_hom := by
    have hc1 : Continuous fun u => (ζ u).arg :=
      Complex.continuousOn_arg.comp_continuous hζ_cont fun u => mem_slitPlane_of_im_pos (hζ_H u)
    have hc2 : Continuous fun u => R (u, ⟨ζ u, hζ_H u⟩) :=
      R.continuous.comp (continuous_id.prodMk (hζ_cont.subtype_mk hζ_H))
    have hc3 : Continuous fun u => p0.arg (cl_u u) t :=
      hp0_sec.1.1.comp_continuous (hcl_cont.prodMk continuous_const) fun u =>
        ⟨⟨(StrongMarkov.cl_mem S_1 _).1, (hcl_lt u).trans ht.2⟩, ⟨ht.1.le, ht.2⟩, hcl_lt u⟩
    exact (hc1.add hc2).sub hc3
  have hg_int : ∀ u ∈ (univ : Set unitInterval), ∃ m : ℤ, g_hom u = m * fullTurn := fun u _ => by
    have hζ_ne : ζ u ≠ 0 := fun h => by have : (0 : ℝ) < (0 : ℂ).im := h ▸ hζ_H u; simp at this
    have h1 := N29_1.argOf_product (N6_4.argOf_arg hζ_ne) (hR_arg u ⟨ζ u, hζ_H u⟩)
    have hinv : QuantumZipper.fwdMapInv V ((u : ℝ) * (s_1 : ℝ)) (ζ u) = f₀ w :=
      QuantumZipper.fwdMapInv_fwdMap hV hV0 (mul_nonneg u.2.1 s_1.coe_nonneg)
        ⟨hw_compl.1, fun hm => hw_compl.2 (QuantumZipper.fwdHull_mono hV (mul_nonneg u.2.1 s_1.coe_nonneg)
          (mul_le_of_le_one_left s_1.coe_nonneg u.2.2) hm)⟩
    have hsimp : ζ u * Q (u, ⟨ζ u, hζ_H u⟩) = p0.pos t - p0.pos (cl_u u) := by
      dsimp [Q]; rw [hinv, mul_div_cancel₀ _ hζ_ne, hfw]
      have hp_cl : p0.pos (cl_u u) = S_1.η ((u : ℝ) * (s_1 : ℝ)).toNNReal := by
        simp [p0, boundaryPassage, cl_u, run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1]
      rw [hp_cl]
    rw [hsimp] at h1
    have h2 := hp0_sec.1.2 (cl_u u, t) ⟨⟨(StrongMarkov.cl_mem S_1 _).1, (hcl_lt u).trans ht.2⟩, ⟨ht.1.le, ht.2⟩, hcl_lt u⟩
    obtain ⟨m, hm⟩ := argOf_eq_add_zsmul h1 h2
    exact ⟨m, by dsimp [g_hom]; linarith⟩
  have hg_0 : g_hom 0 = 0 := by
    have hcl0 : cl_u 0 = 0 := by
      have h1 := run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 0
      rw [h0_eta, ← hS1.2.2.2.2.2.1.1] at h1
      simpa [cl_u] using hS1.2.2.2.2.1 (StrongMarkov.cl_mem S_1 0) unitInterval.zero_mem h1
    have hζ0 : ζ 0 = p0.pos t := by
      dsimp [ζ]; rw [Set.Icc.coe_zero, zero_mul, QuantumZipper.fwdMap_zero_eq hV hV0 le_rfl
        (QuantumZipper.RS.fwdHull_zero hV hV0 ▸ hw_compl.1 |> fun h => ⟨hw_compl.1, by simp [QuantumZipper.RS.fwdHull_zero]⟩), hfw]
    dsimp [g_hom]
    rw [hR_0, add_zero, hcl0, hζ0, hp0_sec.2.1 t ht,
      show p0.pos 0 = 0 by simp [p0, boundaryPassage, hS1.2.2.2.2.2.1.1, realPt], sub_zero, sub_self]
  have hconst := N29_1.connected_turn_constant isPreconnected_univ hg_cont.continuousOn hg_int (mem_univ 1) (mem_univ 0)
  have hg1 : g_hom 1 = 0 := hconst.trans hg_0
  have hζ1 : ζ 1 = Φ w := by simp [ζ, Φ]
  have hcl1 : cl_u 1 = StrongMarkov.cl S_1 s_1 := by simp [cl_u]
  dsimp [g_hom] at hg1
  simp only [hζ1, hcl1] at hg1
  linarith

/-- Reparameterizes a `postCutLaunch.segment` translated to `x_1` into the original stage `S_1.path`
via `f_ext`, and proves the tip secant identity `(p1.pos v - p1.pos 0).arg + L_f (p1.pos 0) (p1.pos v) = p0.arg (τ 0) (τ v)`
using `loewner_tip_secant_of_homotopy`! -/
theorem postCutSeg_reparam_and_tip_secant
    {k θ_1 x_1 a_aff b_aff : ℝ} {B : Set ℂ} {f₀ f_ext : ℂ → ℂ} {a₀_arg : ℂ → ℝ} {L_f : ℂ → ℂ → ℝ}
    {w_1 : Word} {S_1 : Stage} {s_1 : ℝ≥0} {n1 : MushroomNestSpec} {c_1 : Curve}
    (ha_aff : 0 < a_aff)
    (hB_h : ConformalImage.IsHPHull B)
    (hAB : Restart.fillH (S_1.track s_1) ⊆ B)
    (hmo_f₀ : ∀ w ∈ H, ConformalImage.mapOut B (f₀ w) = (a_aff : ℂ) * w + (b_aff : ℂ))
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_bij : BijOn f₀ H (H \ B))
    (ha₀_eq : ∀ w ∈ H, a₀_arg w = -(RLC.G8Det.Late.canonDerivLog B (f₀ w)).im)
    (hLf_ext : PairLift (H ∪ {(x_1 : ℂ)}) f_ext L_f)
    (hLf_diag : ∀ z ∈ H, Tendsto (fun w => L_f z w) (𝓝[H \ {z}] z) (𝓝 (a₀_arg z)))
    (hfext_c : ContinuousOn f_ext Hbar) (hfext_eq : EqOn f_ext f₀ H)
    (hfext_tip : f_ext (x_1 : ℂ) = S_1.η s_1)
    (hB1 : (postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1).valid n1.toNest)
    (hc1 : c_1 = ((postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1).segment n1.toNest (S_1.liftedFuture s_1)).map (translate x_1))
    (hS1 : S_1.generated ∧ Continuous S_1.W ∧ S_1.W 0 = 0 ∧ S_1.life = ⊤ ∧
      S_1.path.Simple ∧ halfChord S_1.path ∧ MapsTo S_1.path.run (Ioo 0 1) half)
    (hs1 : 0 < s_1) :
    let p1 := boundaryPassage k θ_1 c_1
    let p0 := boundaryPassage k θ_1 S_1.path
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Ico 0 1) ∧ StrictMonoOn τ (Ico 0 1) ∧ MapsTo τ (Ico 0 1) (Ioo 0 1) ∧
      (∀ u ∈ Ico (0 : ℝ) 1, c_1.run u ≠ pole) ∧ InjOn c_1.run (Ico 0 1) ∧
      (value (c_1.run 0)).im = 0 ∧ (∀ u ∈ Ioo (0 : ℝ) 1, 0 < (value (c_1.run u)).im) ∧
      (∀ u ∈ Ico (0 : ℝ) 1, f_ext (p1.pos u) = p0.pos (τ u)) ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, (p1.pos v - p1.pos 0).arg + L_f (p1.pos 0) (p1.pos v) = p0.arg (τ 0) (τ v)) := by
  intro p1 p0
  let L := postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1
  obtain ⟨hc1_simp, hc1_H, hc1_fut⟩ :=
    postCutSeg_geom_props hB_h hAB hf₀_d hf₀_bij hfext_c hfext_eq hfext_tip hB1 hc1 hS1 hs1
  obtain ⟨hlf_0, hlf_cl, -, -, -, -, -, hfut_sub⟩ := stage_liftedFuture_props hS1 hs1
  have hS1_homeo := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun t : unitInterval => (⟨S_1.path.run t, ⟨t.1, t.2, rfl⟩⟩ : S_1.path.trace))
      ⟨fun t₁ t₂ h => Subtype.ext (hS1.2.2.2.2.1 t₁.2 t₂.2 (congrArg Subtype.val h)),
       fun ⟨z, t, ht, htz⟩ => ⟨⟨t, ht⟩, Subtype.ext htz⟩⟩)
    (((N17_2Window.continuous_run S_1.path).subtype_mk fun t => ⟨t.1, t.2, rfl⟩).comp continuous_subtype_val)
  have hc1_0 : c_1.run 0 = realPt x_1 := by
    rw [hc1]; change ((L.segment n1.toNest (S_1.liftedFuture s_1)).map (translate x_1)).start = realPt x_1
    rw [start_map_of_continuousOn isCompact_univ (subset_univ _) (N5_2.continuous_translate x_1).continuousOn]
    unfold Launch.segment
    have htr_sub := N4_1.segment_trace_subset n1.toNest_valid hB1 hlf_0 hlf_cl
    rw [start_map_of_continuousOn (N4_1.isCompact_F n1.toNest_valid hB1) htr_sub (N4_1.continuousOn_inverseOn n1.toNest_valid hB1)]
    have hth0 : ((S_1.liftedFuture s_1).through (L.embed '' n1.toNest.inner.edge.trace)).start = pt 0 := by
      unfold Curve.through; rw [N4_5B.part_eq, N4_3Rep.start_ofRaw]; simp [N4_5B.partP, ← Curve.start, hlf_0]
    have hInv0 : InverseOn L.embed (closure (onSphere n1.toNest.outer.inside)) (pt 0) = pt 0 := by
      rw [← hB1.2.1]
      have h0_out : pt 0 ∈ closure (onSphere n1.toNest.outer.inside) :=
        N4_1.closure_inner_subset n1.toNest_valid (N4_1.realPt_mem_closure n1.toNest_valid.1 ⟨n1.toNest_valid.1.1.le, n1.toNest_valid.1.2.1.le⟩)
      have hs := Classical.epsilon_spec (show ∃ y, y ∈ closure (onSphere n1.toNest.outer.inside) ∧ L.embed y = L.embed (pt 0) from ⟨pt 0, h0_out, rfl⟩)
      exact hB1.2.2.2.1 hs.1 h0_out hs.2
    rw [hth0, hInv0]; simp [translate, realPt, OnePoint.map]
  have hc1_fin : ∀ u ∈ Ico (0 : ℝ) 1, c_1.run u ≠ pole := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · rw [hc1_0]; exact OnePoint.coe_ne_infty _
    · intro hp; have hH := hc1_H u ⟨hu0, hu.2⟩; rw [hp] at hH; simp [H] at hH
  have hc1_inj : InjOn c_1.run (Ico 0 1) := fun u₁ hu₁ u₂ hu₂ he =>
    hc1_simp ⟨hu₁.1, hu₁.2.le⟩ ⟨hu₂.1, hu₂.2.le⟩ he
  have hfext_in_S1 : ∀ u ∈ Ico (0 : ℝ) 1, pt (f_ext (p1.pos u)) ∈ S_1.path.trace := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · have hp0_x : p1.pos 0 = (x_1 : ℂ) := by simp [p1, boundaryPassage, hc1_0, realPt]
      rw [hp0_x, hfext_tip]
      exact ⟨StrongMarkov.cl S_1 s_1, StrongMarkov.cl_mem S_1 s_1, run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 s_1⟩
    · exact hfut_sub (hc1_fut u ⟨hu0, hu.2⟩)
  let τ : ℝ → ℝ := fun u =>
    if hu : u ∈ Ico (0 : ℝ) 1 then (hS1_homeo.symm ⟨pt (f_ext (p1.pos u)), hfext_in_S1 u hu⟩).1 else 0
  have hτ_eq : ∀ u ∈ Ico (0 : ℝ) 1, S_1.path.run (τ u) = pt (f_ext (p1.pos u)) := fun u hu => by
    simp only [τ, dif_pos hu]
    exact congrArg Subtype.val (hS1_homeo.apply_symm_apply ⟨pt (f_ext (p1.pos u)), hfext_in_S1 u hu⟩)
  have hτ_f : ∀ u ∈ Ico (0 : ℝ) 1, f_ext (p1.pos u) = p0.pos (τ u) := fun u hu => by
    simp only [p0, boundaryPassage, Function.comp_apply, hτ_eq u hu]; rfl
  have hτ_c : ContinuousOn τ (Ico 0 1) := by
    have hp1_c := continuousOn_boundaryPassage_pos hc1_fin
    intro u hu
    have h1 : ContinuousWithinAt (fun t => pt (f_ext (p1.pos t))) (Ico 0 1) u :=
      OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
        ((hfext_c (p1.pos u) (by rcases eq_or_lt_of_le hu.1 with rfl | hu0
                                 · simp [p1, boundaryPassage, hc1_0, realPt, Hbar]
                                 · exact H_subset_Hbar (hc1_H u ⟨hu0, hu.2⟩))).comp (hp1_c u hu)
          (fun t ht => by rcases eq_or_lt_of_le ht.1 with rfl | ht0
                          · simp [p1, boundaryPassage, hc1_0, realPt, Hbar]
                          · exact H_subset_Hbar (hc1_H t ⟨ht0, ht.2⟩)))
    have hsub_c : ContinuousWithinAt (fun t => (⟨pt (f_ext (p1.pos t)),
        if ht : t ∈ Ico (0 : ℝ) 1 then hfext_in_S1 t ht else hfext_in_S1 u hu⟩ : S_1.path.trace)) (Ico 0 1) u :=
      continuousWithinAt_subtype_iff_continuousWithinAt.2 h1
    exact ((continuous_subtype_val.comp hS1_homeo.symm.continuous).continuousAt.comp_continuousWithinAt hsub_c).congr
      (fun t ht => by simp [τ, dif_pos ht]) (by simp [τ, dif_pos hu])
  have hτ_in : MapsTo τ (Ico 0 1) (Ioo 0 1) := fun u hu => by
    have hτ_mem : τ u ∈ unitInterval := by simp only [τ, dif_pos hu]; exact (hS1_homeo.symm _).2
    have hne0 : τ u ≠ 0 := fun h0 => by
      have h1 := hτ_eq u hu; rw [h0, hS1.2.2.2.2.2.1.1] at h1
      have h2 : f_ext (p1.pos u) = 0 := OnePoint.coe_injective h1.symm
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · have : S_1.η s_1 = 0 := by rw [← hfext_tip]; simpa [p1, boundaryPassage, hc1_0, realPt] using h2
        have hH := eta_mem_H_of_pos hS1.1 hS1.2.1 hS1.2.2.1 hS1.2.2.2.1 hS1.2.2.2.2.1 hS1.2.2.2.2.2.1 hS1.2.2.2.2.2.2 hs1
        rw [this] at hH; simp [H] at hH
      · have hH : f₀ (p1.pos u) ∈ H := (hf₀_bij.mapsTo (hc1_H u ⟨hu0, hu.2⟩)).1
        rw [← hfext_eq (hc1_H u ⟨hu0, hu.2⟩), h2] at hH; simp [H] at hH
    have hne1 : τ u ≠ 1 := fun h1 => by
      have he := hτ_eq u hu; rw [h1, hS1.2.2.2.2.2.1.2.1] at he
      exact OnePoint.coe_ne_infty _ he.symm
    exact ⟨lt_of_le_of_ne hτ_mem.1 hne0.symm, lt_of_le_of_ne hτ_mem.2 hne1⟩
  have htip_in_B : S_1.η s_1 ∈ B :=
    hAB (Restart.subset_fillH ⟨eta_mem_H_of_pos hS1.1 hS1.2.1 hS1.2.2.1 hS1.2.2.2.1 hS1.2.2.2.2.1 hS1.2.2.2.2.2.1 hS1.2.2.2.2.2.2 hs1,
      ⟨s_1, ⟨zero_le, le_rfl⟩, rfl⟩⟩)
  have hτ0 : τ 0 = StrongMarkov.cl S_1 s_1 := by
    have h1 := hτ_eq 0 ⟨le_rfl, zero_lt_one⟩
    have h2 : p1.pos 0 = (x_1 : ℂ) := by simp [p1, boundaryPassage, hc1_0, realPt]
    rw [h2, hfext_tip] at h1
    exact hS1.2.2.2.2.1 ⟨(hτ_in ⟨le_rfl, zero_lt_one⟩).1.le, (hτ_in ⟨le_rfl, zero_lt_one⟩).2.le⟩
      (StrongMarkov.cl_mem S_1 s_1) (h1.trans (run_cl_eq_pt_eta hS1.1 hS1.2.2.2.1 s_1).symm)
  have hτ_m : StrictMonoOn τ (Ico 0 1) := by
    have hτ_inj : InjOn τ (Ico 0 1) := fun u₁ hu₁ u₂ hu₂ heq => by
      have h1 : f_ext (p1.pos u₁) = f_ext (p1.pos u₂) := by rw [hτ_f u₁ hu₁, hτ_f u₂ hu₂, heq]
      have hp1_inj := injOn_boundaryPassage_pos hc1_simp hc1_fin
      rcases eq_or_lt_of_le hu₁.1 with rfl | h1p <;> rcases eq_or_lt_of_le hu₂.1 with rfl | h2p
      · rfl
      · exfalso
        have h2H := hf₀_bij.mapsTo (hc1_H u₂ ⟨h2p, hu₂.2⟩)
        rw [← hfext_eq (hc1_H u₂ ⟨h2p, hu₂.2⟩), ← h1, show p1.pos 0 = (x_1 : ℂ) by simp [p1, boundaryPassage, hc1_0, realPt], hfext_tip] at h2H
        exact h2H.2 htip_in_B
      · exfalso
        have h1H := hf₀_bij.mapsTo (hc1_H u₁ ⟨h1p, hu₁.2⟩)
        rw [← hfext_eq (hc1_H u₁ ⟨h1p, hu₁.2⟩), h1, show p1.pos 0 = (x_1 : ℂ) by simp [p1, boundaryPassage, hc1_0, realPt], hfext_tip] at h1H
        exact h1H.2 htip_in_B
      · exact hp1_inj hu₁ hu₂ (hf₀_bij.injOn (hc1_H u₁ ⟨h1p, hu₁.2⟩) (hc1_H u₂ ⟨h2p, hu₂.2⟩)
          ((hfext_eq (hc1_H u₁ ⟨h1p, hu₁.2⟩)).symm.trans (h1.trans (hfext_eq (hc1_H u₂ ⟨h2p, hu₂.2⟩)))))
    rcases hτ_c.strictMonoOn_or_strictAntiOn_of_injOn isPreconnected_Ico hτ_inj with hinc | hdec
    · exact hinc
    · exfalso
      have hlt : τ (1 / 2) < τ 0 := hdec ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      rw [hτ0] at hlt
      obtain ⟨t, ht_le, ht_eq⟩ := exists_eta_le_of_le_cl hS1.1 hS1.2.1 hS1.2.2.1 hS1.2.2.2.1 hS1.2.2.2.2.1 hlt.le
        (hτ_in ⟨by norm_num, by norm_num⟩).1
      have h3 := hτ_eq (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [ht_eq] at h3
      have h4 : f₀ (p1.pos (1 / 2)) = S_1.η t := (hfext_eq (hc1_H (1 / 2) ⟨by norm_num, by norm_num⟩)).symm.trans (OnePoint.coe_injective h3.symm)
      have hmemB : S_1.η t ∈ B := by
        have htH : S_1.η t ∈ H := by
          rw [← h4]; exact (hf₀_bij.mapsTo (hc1_H (1 / 2) ⟨by norm_num, by norm_num⟩)).1
        exact hAB (Restart.subset_fillH ⟨htH, ⟨t, ⟨zero_le, ht_le⟩, rfl⟩⟩)
      exact (hf₀_bij.mapsTo (hc1_H (1 / 2) ⟨by norm_num, by norm_num⟩)).2 (h4 ▸ hmemB)
  have htip : ∀ v ∈ Ioo (0 : ℝ) 1, (p1.pos v - p1.pos 0).arg + L_f (p1.pos 0) (p1.pos v) = p0.arg (τ 0) (τ v) := by
    intro v hv
    have hp1_0 : p1.pos 0 = (x_1 : ℂ) := by simp [p1, boundaryPassage, hc1_0, realPt]
    rw [hp1_0, hτ0]
    exact loewner_tip_secant_of_homotopy ha_aff hB_h hAB hmo_f₀ hf₀_d hf₀_bij ha₀_eq hLf_ext hLf_diag
      hfext_c hfext_eq hfext_tip hS1 hs1 (hc1_H v hv) (hτ_in ⟨hv.1.le, hv.2⟩)
      (hτ0 ▸ hτ_m ⟨le_rfl, zero_lt_one⟩ ⟨hv.1.le, hv.2⟩ hv.1)
      ((hfext_eq (hc1_H v hv)).symm.trans (hτ_f v ⟨hv.1.le, hv.2⟩))
  exact ⟨τ, hτ_c, hτ_m, hτ_in, hc1_fin, hc1_inj, by simp [hc1_0, realPt],
    hc1_H, hτ_f, htip⟩

/-- Conformal two-slit secant transport: builds strictly increasing continuous reparameterizations
`τ_a, τ_b : Ico 0 1 → Ioo 0 1` and a `PairLift` `L_f` of `f₀` on `H` transporting `(a, b)` into
`(a₀, b₀)` with BOTH secant-transport identities `a.arg + L_f = a₀.arg` and `b.arg + L_f = b₀.arg`! -/
theorem conformal_twoSlit_secant_transport
    {k θ_a θ_b x_a x_b a_aff b_aff : ℝ} {B : Set ℂ} {f₀ f_ext : ℂ → ℂ} {a₀_arg : ℂ → ℝ}
    {w_a w_b : Word} {S_a S_b : Stage} {s_a s_b : ℝ≥0} {nx ny : MushroomNestSpec}
    {c_a c_b : Curve}
    (ha_aff : 0 < a_aff)
    (hB_h : ConformalImage.IsHPHull B)
    (hAaB : Restart.fillH (S_a.track s_a) ⊆ B)
    (hAbB : Restart.fillH (S_b.track s_b) ⊆ B)
    (hmo_f₀ : ∀ w ∈ H, ConformalImage.mapOut B (f₀ w) = (a_aff : ℂ) * w + (b_aff : ℂ))
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_bij : BijOn f₀ H (H \ B))
    (ha₀_l : Lift H f₀ a₀_arg)
    (ha₀_eq : ∀ w ∈ H, a₀_arg w = -(RLC.G8Det.Late.canonDerivLog B (f₀ w)).im)
    (hfext_c : ContinuousOn f_ext Hbar) (hfext_eq : EqOn f_ext f₀ H)
    (hfext_a : f_ext (x_a : ℂ) = S_a.η s_a) (hfext_b : f_ext (x_b : ℂ) = S_b.η s_b)
    (hxab_ne : x_a ≠ x_b → f_ext (x_a : ℂ) ≠ f_ext (x_b : ℂ))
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
      (∀ u ∈ Ioo (0 : ℝ) 1, f₀ (a.pos u) = a₀.pos (τ_a u)) ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, f₀ (b.pos v) = b₀.pos (τ_b v)) ∧
      (∀ p ∈ secantDomain (Ico (0 : ℝ) 1), a.arg p.1 p.2 + L_f (a.pos p.1) (a.pos p.2) = a₀.arg (τ_a p.1) (τ_a p.2)) ∧
      (∀ p ∈ secantDomain (Ico (0 : ℝ) 1), b.arg p.1 p.2 + L_f (b.pos p.1) (b.pos p.2) = b₀.arg (τ_b p.1) (τ_b p.2)) := by
  intro a b a₀ b₀
  have hxa_B : f_ext (x_a : ℂ) ∈ B := hfext_a ▸ hAaB (Restart.subset_fillH
    ⟨eta_mem_H_of_pos hSa.1 hSa.2.1 hSa.2.2.1 hSa.2.2.2.1 hSa.2.2.2.2.1 hSa.2.2.2.2.2.1 hSa.2.2.2.2.2.2 hsa,
      ⟨s_a, ⟨zero_le, le_rfl⟩, rfl⟩⟩)
  have hxb_B : f_ext (x_b : ℂ) ∈ B := hfext_b ▸ hAbB (Restart.subset_fillH
    ⟨eta_mem_H_of_pos hSb.1 hSb.2.1 hSb.2.2.1 hSb.2.2.2.1 hSb.2.2.2.2.1 hSb.2.2.2.2.2.1 hSb.2.2.2.2.2.2 hsb,
      ⟨s_b, ⟨zero_le, le_rfl⟩, rfl⟩⟩)
  obtain ⟨L_f, hLf_ext, hLf_diag⟩ :=
    exists_pairLift_conformal_hydro hB_h hf₀_d hf₀_bij ha₀_l ha₀_eq hfext_c hfext_eq hxa_B hxb_B hxab_ne
  have hbuild_one : ∀ (θ_1 x_1 : ℝ) (w_1 : Word) (S_1 : Stage) (s_1 : ℝ≥0) (n1 : MushroomNestSpec) (c_1 : Curve)
      (hA1B : Restart.fillH (S_1.track s_1) ⊆ B)
      (hx1_K : (x_1 : ℂ) ∈ H ∪ {(x_a : ℂ), (x_b : ℂ)})
      (hfext_1 : f_ext (x_1 : ℂ) = S_1.η s_1)
      (hB1 : (postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1).valid n1.toNest)
      (hc1 : c_1 = ((postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1).segment n1.toNest (S_1.liftedFuture s_1)).map (translate x_1))
      (hS1 : S_1.generated ∧ Continuous S_1.W ∧ S_1.W 0 = 0 ∧ S_1.life = ⊤ ∧
        S_1.path.Simple ∧ halfChord S_1.path ∧ MapsTo S_1.path.run (Ioo 0 1) half)
      (hs1 : 0 < s_1),
      let p1 := boundaryPassage k θ_1 c_1
      let p0 := boundaryPassage k θ_1 S_1.path
      ∃ τ : ℝ → ℝ, ContinuousOn τ (Ico 0 1) ∧ StrictMonoOn τ (Ico 0 1) ∧ MapsTo τ (Ico 0 1) (Ioo 0 1) ∧
        (∀ u ∈ Ioo (0 : ℝ) 1, f₀ (p1.pos u) = p0.pos (τ u)) ∧
        (∀ p ∈ secantDomain (Ico (0 : ℝ) 1), p1.arg p.1 p.2 + L_f (p1.pos p.1) (p1.pos p.2) = p0.arg (τ p.1) (τ p.2)) := by
    intro θ_1 x_1 w_1 S_1 s_1 n1 c_1 hA1B hx1_K hfext_1 hB1 hc1 hS1 hs1 p1 p0
    have hLf_1 : PairLift (H ∪ {(x_1 : ℂ)}) f_ext L_f :=
      pairLift_mono (fun z hz => by rcases hz with h | rfl; exact Or.inl h; exact hx1_K) hLf_ext
    obtain ⟨τ, hτ_c, hτ_m, hτ_in, hc1_fin, hc1_inj, hc1_0im, hc1_H, hp1_f, htip⟩ :=
      postCutSeg_reparam_and_tip_secant ha_aff hB_h hA1B hmo_f₀ hf₀_d hf₀_bij ha₀_eq hLf_1 hLf_diag hfext_c hfext_eq hfext_1 hB1 hc1 hS1 hs1
    refine ⟨τ, hτ_c, hτ_m, hτ_in, fun u hu => (hfext_eq (hc1_H u hu)).symm.trans (hp1_f u ⟨hu.1.le, hu.2⟩), ?_⟩
    have hp1_sec := boundaryPassage_spec (k := k) (θ := θ_1) hc1_fin hc1_inj hc1_0im (fun u hu => (hc1_H u hu).le)
    have hS1_fin : ∀ t ∈ Ico (0 : ℝ) 1, S_1.path.run t ≠ pole := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [hS1.2.2.2.2.2.1.1]; exact OnePoint.coe_ne_infty _
      · obtain ⟨z, _, hz⟩ := hS1.2.2.2.2.2.2 ⟨ht0, ht.2⟩; rw [hz]; exact OnePoint.coe_ne_infty _
    have hp0_sec := boundaryPassage_spec (k := k) (θ := θ_1) hS1_fin
      (fun s hs t ht h => hS1.2.2.2.2.1 ⟨hs.1, hs.2.le⟩ ⟨ht.1, ht.2.le⟩ h)
      (by simp [hS1.2.2.2.2.2.1.1, realPt])
      (fun t ht => by obtain ⟨z, hzH, hz⟩ := hS1.2.2.2.2.2.2 ht; rw [hz]; exact hzH.le)
    have hp1_0 : p1.pos 0 = (x_1 : ℂ) := by
      have h1 := hp1_f 0 ⟨le_rfl, zero_lt_one⟩
      have h0im : (p1.pos 0).im = 0 := hc1_0im
      -- From `postCutSeg_reparam_and_tip_secant`: `c_1.run 0 = realPt x_1`!
      obtain ⟨hlf_0, hlf_cl, -⟩ := stage_liftedFuture_props hS1 hs1
      have hc0 : c_1.run 0 = realPt x_1 := by
        rw [hc1]; change (((postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1).segment n1.toNest (S_1.liftedFuture s_1)).map (translate x_1)).start = realPt x_1
        rw [start_map_of_continuousOn isCompact_univ (subset_univ _) (N5_2.continuous_translate x_1).continuousOn]
        unfold Launch.segment
        have htr_sub := N4_1.segment_trace_subset n1.toNest_valid hB1 hlf_0 hlf_cl
        rw [start_map_of_continuousOn (N4_1.isCompact_F n1.toNest_valid hB1) htr_sub (N4_1.continuousOn_inverseOn n1.toNest_valid hB1)]
        have hth0 : ((S_1.liftedFuture s_1).through ((postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1).embed '' n1.toNest.inner.edge.trace)).start = pt 0 := by
          unfold Curve.through; rw [N4_5B.part_eq, N4_3Rep.start_ofRaw]; simp [N4_5B.partP, ← Curve.start, hlf_0]
        have h0_out : pt 0 ∈ closure (onSphere n1.toNest.outer.inside) :=
          N4_1.closure_inner_subset n1.toNest_valid (N4_1.realPt_mem_closure n1.toNest_valid.1 ⟨n1.toNest_valid.1.1.le, n1.toNest_valid.1.2.1.le⟩)
        have hInv0 : InverseOn (postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1).embed (closure (onSphere n1.toNest.outer.inside)) (pt 0) = pt 0 := by
          rw [← hB1.2.1]
          have hs := Classical.epsilon_spec (show ∃ y, y ∈ closure (onSphere n1.toNest.outer.inside) ∧
            (postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1).embed y = (postCutLaunch w_1 S_1 s_1 f₀ f_ext a₀_arg x_1).embed (pt 0) from ⟨pt 0, h0_out, rfl⟩)
          exact hB1.2.2.2.1 hs.1 h0_out hs.2
        rw [hth0, hInv0]; simp [translate, realPt, OnePoint.map]
      simp [p1, boundaryPassage, hc0, realPt]
    exact slit_future_secant_eq hτ_c hτ_m hτ_in (continuousOn_boundaryPassage_pos hc1_fin)
      (fun s hs t ht he => hc1_inj hs ht ((N74_1Full.pt_value (hc1_fin s hs)).symm.trans ((congrArg pt he).trans (N74_1Full.pt_value (hc1_fin t ht)))))
      ⟨hp1_sec.1, hp1_sec.2.1⟩ hp0_sec.1 (H ∪ {(x_1 : ℂ)})
      (fun u hu => by
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · right; exact hp1_0
        · left; exact hc1_H u ⟨hu0, hu.2⟩)
      hLf_1 hp1_f htip
  obtain ⟨τ_a, hτa_c, hτa_m, hτa_in, hfa, hsec_a⟩ :=
    hbuild_one θ_a x_a w_a S_a s_a nx c_a hAaB (Or.inr (Or.inl rfl)) hfext_a hBa_v hc_a hSa hsa
  obtain ⟨τ_b, hτb_c, hτb_m, hτb_in, hfb, hsec_b⟩ :=
    hbuild_one θ_b x_b w_b S_b s_b ny c_b hAbB (Or.inr (Or.inr rfl)) hfext_b hBb_v hc_b hSb hsb
  exact ⟨τ_a, τ_b, L_f, hτa_c, hτa_m, hτa_in, hτb_c, hτb_m, hτb_in,
    pairLift_mono (fun _ hz => Or.inl hz) hLf_ext, hfa, hfb, hsec_a, hsec_b⟩

end IGBlueprint.Lib.N27_4
