import IGBlueprint.S27Order
import IGBlueprint.S25Bank
import IGBlueprint.Windows
import IGBlueprint.Gauges
import IGBlueprint.Lib.N27_4BankFallback
import IGBlueprint.Lib.N27_4TwoSlitMarkov
import IGBlueprint.Lib.N29_3R
import InteractingSLE.Spec.Restart.ChartMeasRandom
import SupercriticalConformalCovariance.Reversal.Inverse

/-!
# Node 27.4, part 23: measurable local-window conformal charts and Schwarz transport of `oddAcross`

Closes the `Recorded` / measurability bridge for `splitMean_oddAcross_on_eq_chart` (`N27_4TwoSlitMarkov`)
using ONLY the exact `MeasurableSpace Window` generators and `InteractingSLE.Restart.ChartMeasRandom`:
* `recorded_comp_measurable`: composing a `G`-recorded random variable `X` with any measurable map `φ`
  yields `Recorded P G (φ ∘ X)`.
* `measurableSet_window_inter_compact`: for any compact set `K ⊆ ℂ`, `{W : Window | (K \ points W).Nonempty}`
  is measurable in `Window` (by Cantor intersection of compact sets against the open-hit generators
  `{W | (Metric.thickening (1 / (m + 1)) K \ points W).Nonempty}`).
* `isDyadicHitMeasurable_window_image`: for any compact `F ⊆ ℂ` and continuous `μ : ℂ → ℂ`,
  `W ↦ μ '' (F \ points W)` is `IsDyadicHitMeasurable` on `Window`.
* `measurable_mapOut_inv_of_dyadic`: for any `IsDyadicHitMeasurable` family `K : Ω → Set ℂ` of
  compact sets with `K ω ∪ lowerHalf` preconnected, the inverse `(ConformalImage.mapOut (fillH (K ω)))⁻¹ w`
  (on `w ∈ H`, `0` off `H`) is measurable in `ω` for every `w : ℂ`, hence `Measurable (fun ω => invK ω : Ω → ℂ → ℂ)`
  in the Pi σ-algebra on `ℂ → ℂ`!
* `oddAcross_comp_real_holomorphic`: if `oddAcross r g` holds and `τ : ℂ → ℂ` is holomorphic on
  `ball 0 δ`, maps `ball 0 δ` into `ball 0 r`, maps `halfDisk δ` into `halfDisk r`, and satisfies
  `τ (star w) = star (τ w)` on `ball 0 δ`, then `oddAcross δ (g ∘ τ)` holds!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### `Recorded` is preserved under measurable post-composition -/

theorem recorded_comp_measurable {Ω X Y : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {G : MeasurableSpace Ω} {A : Ω → X} {φ : X → Y}
    (hA : Recorded P G A) (hφ : Measurable φ) :
    Recorded P G (φ ∘ A) :=
  ⟨hφ.comp_aemeasurable hA.1, fun B hB => by
    obtain ⟨C, hC, hEq⟩ := hA.2 (φ ⁻¹' B) (hφ hB)
    exact ⟨C, hC, hEq⟩⟩

/-! ### Compact-hit measurability on `Window` and dyadic-hit measurability of `μ '' (F \ points W)` -/

/-- For any compact `K ⊆ ℂ`, `{W : Window | (K \ points W).Nonempty}` is measurable in `Window`. -/
theorem measurableSet_window_compact_diff {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {W : Window | (K \ points W).Nonempty} := by
  have heq : {W : Window | (K \ points W).Nonempty} =
      ⋂ m : ℕ, {W : Window | (Metric.thickening (1 / ((m : ℝ) + 1)) K \ points W).Nonempty} := by
    ext W
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · rintro ⟨z, hzK, hzW⟩ m
      exact ⟨z, Metric.self_subset_thickening (by positivity) hzK, hzW⟩
    · intro hall
      -- For each `m`, pick `z m ∈ Metric.cthickening (1 / (m + 1)) K \ points W` (compact nested sequence!).
      have hne_c : ∀ m : ℕ, (Metric.cthickening (1 / ((m : ℝ) + 1)) K \ points W).Nonempty := fun m => by
        obtain ⟨z, hz1, hz2⟩ := hall m
        exact ⟨z, Metric.thickening_subset_cthickening _ _ hz1, hz2⟩
      have hne_K : K.Nonempty := by
        by_contra hK0
        rw [Set.not_nonempty_iff_eq_empty] at hK0
        obtain ⟨z, hz, -⟩ := hall 0
        rw [hK0, Metric.thickening_empty] at hz
        exact hz
      have hcmpt : ∀ m : ℕ, IsCompact (Metric.cthickening (1 / ((m : ℝ) + 1)) K \ points W) := fun m =>
        (hK.cthickening).diff W.isOpen
      have hanti : Antitone fun m : ℕ => Metric.cthickening (1 / ((m : ℝ) + 1)) K \ points W := by
        intro m₁ m₂ hm
        refine diff_subset_diff_left (Metric.cthickening_mono ?_ K)
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun m => Metric.cthickening (1 / ((m : ℝ) + 1)) K \ points W)
        (fun m => hanti (Nat.le_succ m)) hne_c (hcmpt 0) (fun m => (hcmpt m).isClosed)
      have hzW : z ∉ points W := (mem_iInter.1 hz 0).2
      have hzK : z ∈ K := by
        have hmem_all : ∀ m : ℕ, Metric.infDist z K ≤ 1 / ((m : ℝ) + 1) := fun m =>
          Metric.mem_cthickening_iff.1 (mem_iInter.1 hz m).1
        have hinf0 : Metric.infDist z K = 0 :=
          le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
            tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hmem_all))
            Metric.infDist_nonneg
        rw [← hK.isClosed.closure_eq]
        exact (hK.isClosed.mem_iff_infDist_zero hne_K).2 hinf0 |> fun h => subset_closure h
      exact ⟨z, hzK, hzW⟩
  rw [heq]
  exact MeasurableSet.iInter fun m =>
    MeasurableSpace.measurableSet_generateFrom
      ⟨Metric.thickening (1 / ((m : ℝ) + 1)) K, Metric.isOpen_thickening, rfl⟩

/-- For any compact `F ⊆ ℂ` and continuous `μ : ℂ → ℂ`, the compact set `K W := μ '' (F \ points W)`
is `IsDyadicHitMeasurable` on `Window`. -/
theorem isDyadicHitMeasurable_window_image {F : Set ℂ} (hF : IsCompact F)
    {μ : ℂ → ℂ} (hμ : Continuous μ) :
    Restart.IsDyadicHitMeasurable (fun W : Window => μ '' (F \ points W)) := by
  intro n k
  have hQ_closed : IsClosed (Restart.dyadicSquare n k) := Restart.isCompact_dyadicSquare n k |>.isClosed
  have hFK : IsCompact (F ∩ μ ⁻¹' Restart.dyadicSquare n k) :=
    hF.inter_right (hQ_closed.preimage hμ)
  have heq : {W : Window | (Restart.dyadicSquare n k ∩ μ '' (F \ points W)).Nonempty} =
      {W : Window | ((F ∩ μ ⁻¹' Restart.dyadicSquare n k) \ points W).Nonempty} := by
    ext W
    simp only [mem_setOf_eq, Set.Nonempty, mem_inter_iff, mem_image, mem_diff, mem_preimage]
    constructor
    · rintro ⟨w, hwQ, z, ⟨hzF, hzW⟩, rfl⟩
      exact ⟨z, ⟨hzF, hwQ⟩, hzW⟩
    · rintro ⟨z, ⟨hzF, hzQ⟩, hzW⟩
      exact ⟨μ z, hzQ, z, ⟨hzF, hzW⟩, rfl⟩
  rw [heq]
  exact measurableSet_window_compact_diff hFK

/-! ### Measurability of the inverse conformal map `(mapOut (fillH (K ω)))⁻¹` -/

/-- For any dyadic-hit measurable random compact set `K : Ω → Set ℂ` with `K ω` compact and
`K ω ∪ lowerHalf` preconnected, the inverse conformal map `invK ω : ℂ → ℂ` of
`ConformalImage.mapOut (fillH (K ω))` (extended by `0` off `H`) is measurable in the Pi σ-algebra
on `ℂ → ℂ`! -/
theorem measurable_mapOut_inv_of_dyadic {Ω : Type*} [MeasurableSpace Ω]
    {K : Ω → Set ℂ} (hK : Restart.IsDyadicHitMeasurable K)
    (hKc : ∀ ω, IsCompact (K ω)) (hKp : ∀ ω, IsPreconnected (K ω ∪ Restart.lowerHalf)) :
    ∃ invK : Ω → ℂ → ℂ,
      Measurable invK ∧
      (∀ ω, ∀ w ∈ QuantumZipper.H, invK ω w ∈ QuantumZipper.H \ Restart.fillH (K ω) ∧
        ConformalImage.mapOut (Restart.fillH (K ω)) (invK ω w) = w) ∧
      (∀ ω, ∀ z ∈ QuantumZipper.H \ Restart.fillH (K ω),
        invK ω (ConformalImage.mapOut (Restart.fillH (K ω)) z) = z) := by
  classical
  have hB : ∀ ω, IsHPHull (Restart.fillH (K ω)) := fun ω =>
    Restart.isHPHull_fillH_of_isPreconnected (hKc ω) (hKp ω)
  have hbij : ∀ ω, BijOn (ConformalImage.mapOut (Restart.fillH (K ω)))
      (QuantumZipper.H \ Restart.fillH (K ω)) QuantumZipper.H := fun ω =>
    (ConformalImage.isMapOut_mapOut (hB ω)).1.2
  -- Define `invK ω w` canonically on `H` as the unique preimage under `mapOut (fillH (K ω))`.
  let invK : Ω → ℂ → ℂ := fun ω w =>
    if hw : w ∈ QuantumZipper.H then
      Classical.choose ((hbij ω).surjOn hw)
    else 0
  have hinv_spec : ∀ ω, ∀ w ∈ QuantumZipper.H,
      invK ω w ∈ QuantumZipper.H \ Restart.fillH (K ω) ∧
      ConformalImage.mapOut (Restart.fillH (K ω)) (invK ω w) = w := fun ω w hw => by
    dsimp only [invK]; rw [dif_pos hw]
    exact Classical.choose_spec ((hbij ω).surjOn hw)
  have hinv_left : ∀ ω, ∀ z ∈ QuantumZipper.H \ Restart.fillH (K ω),
      invK ω (ConformalImage.mapOut (Restart.fillH (K ω)) z) = z := fun ω z hz => by
    have hw : ConformalImage.mapOut (Restart.fillH (K ω)) z ∈ QuantumZipper.H := (hbij ω).mapsTo hz
    have hsp := hinv_spec ω _ hw
    exact (hbij ω).injOn hsp.1 hz hsp.2
  -- Prove measurability of `fun ω => invK ω w` for every fixed `w : ℂ`!
  have hinv_meas : Measurable invK := by
    rw [measurable_pi_iff]
    intro w
    by_cases hw : w ∈ QuantumZipper.H
    · -- Use a countable dense sequence `e : ℕ → ℂ` in `ℂ` and `measurable_find`!
      obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq ℂ
      let D : Ω → Set ℂ := fun ω => QuantumZipper.H \ Restart.fillH (K ω)
      let g : Ω → ℂ → ℂ := fun ω => ConformalImage.mapOut (Restart.fillH (K ω))
      have hDo : ∀ ω, IsOpen (D ω) := fun ω => (hB ω).isOpen
      have hDm : ∀ z, MeasurableSet {ω | z ∈ D ω} :=
        Restart.measurableSet_mem_H_diff_fillH hK hKc
      have hgm : ∀ z, Measurable ({ω | z ∈ D ω}.indicator fun ω => g ω z) :=
        Restart.measurable_indicator_mapOut hK hKc hKp
      have hex : ∀ (m : ℕ) (ω : Ω),
          ∃ j : ℕ, e j ∈ D ω ∧ dist (g ω (e j)) w < 1 / ((m : ℝ) + 1) := by
        intro m ω
        have hzD : invK ω w ∈ D ω := (hinv_spec ω w hw).1
        have hgz : g ω (invK ω w) = w := (hinv_spec ω w hw).2
        have hg_cont : ContinuousAt (g ω) (invK ω w) :=
          (ConformalImage.isMapOut_mapOut (hB ω)).1.1.continuousOn.continuousAt
            ((hDo ω).mem_nhds hzD)
        have hopen : IsOpen (D ω ∩ g ω ⁻¹' Metric.ball w (1 / ((m : ℝ) + 1))) := by
          rw [Metric.isOpen_iff]
          intro z ⟨hz1, hz2⟩
          have hcz : ContinuousAt (g ω) z :=
            (ConformalImage.isMapOut_mapOut (hB ω)).1.1.continuousOn.continuousAt
              ((hDo ω).mem_nhds hz1)
          have hmem : D ω ∩ g ω ⁻¹' Metric.ball w (1 / ((m : ℝ) + 1)) ∈ 𝓝 z :=
            Filter.inter_mem ((hDo ω).mem_nhds hz1)
              (hcz.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hz2))
          exact Metric.mem_nhds_iff.1 hmem
        obtain ⟨j, hj⟩ := he.exists_mem_open hopen
          ⟨invK ω w, hzD, by rw [mem_preimage, hgz, Metric.mem_ball, dist_self]; positivity⟩
        exact ⟨j, hj.1, Metric.mem_ball.1 hj.2⟩
      let N : ℕ → Ω → ℕ := fun m ω => Nat.find (hex m ω)
      have hNm : ∀ m, Measurable (N m) := fun m =>
        measurable_find (hex m) fun j => by
          have hset : {ω | e j ∈ D ω ∧ dist (g ω (e j)) w < 1 / ((m : ℝ) + 1)} =
              {ω | e j ∈ D ω} ∩
                {ω | dist ({ω' | e j ∈ D ω'}.indicator (fun ω' => g ω' (e j)) ω) w < 1 / ((m : ℝ) + 1)} := by
            ext ω
            simp only [mem_setOf_eq, mem_inter_iff]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [indicator_of_mem h1]⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [indicator_of_mem h1] at h2⟩
          rw [hset]
          exact (hDm (e j)).inter (measurableSet_lt ((hgm (e j)).dist measurable_const) measurable_const)
      refine measurable_of_tendsto_metrizable (f := fun m ω => e (N m ω))
        (fun m => (measurable_of_countable e).comp (hNm m)) ?_
      rw [tendsto_pi_nhds]
      intro ω
      -- `g ω (e (N m ω)) → w`, and `invK ω` is continuous at `w ∈ H` (inverse of holomorphic bijection `g ω`).
      have hinv_cont : ContinuousAt (invK ω) w := by
        have hconf := (ConformalImage.isMapOut_mapOut (hB ω)).1
        have hinv_conf := SupercriticalConformalCovariance.inverse_conformal hconf
        have heq_H : EqOn (invK ω) (Function.invFunOn (g ω) (D ω)) QuantumZipper.H := fun u hu => by
          have h1 := hinv_spec ω u hu
          have h2 : Function.invFunOn (g ω) (D ω) u ∈ D ω ∧ g ω (Function.invFunOn (g ω) (D ω) u) = u :=
            ⟨hinv_conf.2.mapsTo hu, (hbij ω).rightInvOn_invFunOn hu⟩
          exact (hbij ω).injOn h1.1 h2.1 (h1.2.trans h2.2.symm)
        exact (hinv_conf.1.continuousOn.congr fun u hu => heq_H hu).continuousAt
          (QuantumZipper.isOpen_H.mem_nhds hw)
      have hlim_g : Tendsto (fun m => g ω (e (N m ω))) atTop (𝓝 w) :=
        tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
          (fun m => (Nat.find_spec (hex m ω)).2.le) tendsto_one_div_add_atTop_nhds_zero_nat)
      have hlim_inv := hinv_cont.tendsto.comp hlim_g
      refine hlim_inv.congr fun m => ?_
      exact hinv_left ω _ (Nat.find_spec (hex m ω)).1
    · have h0 : (fun ω => invK ω w) = fun _ => 0 := funext fun ω => by dsimp [invK]; rw [dif_neg hw]
      rw [h0]
      exact measurable_const
  exact ⟨invK, hinv_meas, hinv_spec, hinv_left⟩

/-! ### Conformal transport of `oddAcross` across a real-symmetric holomorphic map -/

/-- If `oddAcross r g` holds and `τ : ℂ → ℂ` is holomorphic on `Metric.ball 0 δ`,
maps `Metric.ball 0 δ` into `Metric.ball 0 r`, maps `halfDisk δ` into `halfDisk r`,
and preserves conjugation `τ (star w) = star (τ w)` on `Metric.ball 0 δ`,
then `oddAcross δ (g ∘ τ)` holds! -/
theorem oddAcross_comp_real_holomorphic {r δ : ℝ} {g : ℂ → ℝ} {τ : ℂ → ℂ}
    (hodd : oddAcross r g)
    (hτ_diff : DifferentiableOn ℂ τ (Metric.ball (0 : ℂ) δ))
    (hτ_ball : MapsTo τ (Metric.ball (0 : ℂ) δ) (Metric.ball (0 : ℂ) r))
    (hτ_hd : MapsTo τ (halfDisk δ) (halfDisk r))
    (hτ_star : ∀ w ∈ Metric.ball (0 : ℂ) δ, τ (star w) = star (τ w)) :
    oddAcross δ (g ∘ τ) := by
  obtain ⟨u, hu_harm, hu_eq, hu_odd⟩ := hodd
  refine ⟨u ∘ τ, ?_, ?_, ?_⟩
  · intro w hw
    have hu_at : InnerProductSpace.HarmonicAt u (τ w) := hu_harm (τ w) (hτ_ball hw)
    have hτ_at : DifferentiableAt ℂ τ w := hτ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)
    exact hu_at.comp_differentiable hτ_at
  · intro w hw
    exact hu_eq (hτ_hd hw)
  · intro w hw
    simp only [Function.comp_apply]
    rw [hτ_star w hw, hu_odd (τ w) (hτ_ball hw)]

end IGBlueprint.Lib.N27_4
