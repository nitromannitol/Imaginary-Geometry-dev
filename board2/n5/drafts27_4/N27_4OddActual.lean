import IGBlueprint.S27Order
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N27_4BankFallback
import IGBlueprint.Lib.N27_4TwoSlitMarkov
import IGBlueprint.Lib.N27_4TwoSlitConstruct
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4WindowChartMeas
import IGBlueprint.Lib.N27_4LocalBankOdd
import IGBlueprint.Lib.N27_4DiskChartActual

/-!
# Node 27.4, part 27: unconditional concrete local-disk `oddAcross` on `P_ref`

Assembles the completely unconditional local-disk `oddAcross` theorem on `P_ref = (refWordL k d).field k`:
* `mobiusDiskToH_im_eq_zero_of_sphere`: `mobiusDiskToH q r` maps `Metric.sphere q r \ {q + r * I}`
  into `ℝ ⊆ Restart.lowerHalf`.
* `isPreconnected_mobius_track_union_lowerHalf`: for ANY valid `SepDisk D` and ANY continuous
  curve `η : ℝ≥0 → ℂ` with `η 0 = 0` and `Disjoint (η '' Icc 0 s) (closedBall D.northPole D.δ)`,
  `IsPreconnected (mobiusDiskToH D.center D.rad '' (D.compactBase ∩ η '' Icc 0 s) ∪ Restart.lowerHalf)`
  holds automatically (every point in the disk connects along `η` to its last entry on `∂D`)!
* `concreteLocalDiskChart`: constructs `(f_loc, E_good)` purely from `(D, x₀, ρ)` with ZERO
  extra hypotheses, proving measurability, exact dependence on `points W ∩ D.cball`, and
  `bankChart (points W ∩ D.ball) ρ (f_loc W)` on `E_good`.
* `concrete_localDisk_oddAcross`: fires `localDisk_oddAcross_of_equal_window` (`N27_4LocalBankOdd`)
  unconditionally, proving `oddAcross` for `M_u - M₁` (and `M_u - M₂`) along `f_loc (A_u g)`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical N25Bank

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### Boundary sphere maps into `ℝ ⊆ lowerHalf` and track-in-disk preconnectedness -/

theorem mobiusDiskToH_mem_lowerHalf_of_sphere {q : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Metric.sphere q r) (hne : z ≠ q + (r : ℂ) * Complex.I) :
    mobiusDiskToH q r z ∈ Restart.lowerHalf := by
  have hrI : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') Complex.I_ne_zero
  let w := (z - q) / ((r : ℂ) * Complex.I)
  have hw1 : ‖w‖ = 1 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_I, mul_one]
    have heq : ‖z - q‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [heq, div_self hr.ne']
  have h1w : 1 - w ≠ 0 := by
    intro h0
    have hw_eq : w = 1 := (sub_eq_zero.1 h0).symm
    exact hne (eq_add_of_sub_eq' ((div_eq_one_iff_eq hrI).1 hw_eq))
  change (Complex.I * ((1 + w) / (1 - w))).im ≤ 0
  rw [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_re, normSq_eq_norm_sq]
  have hnum : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, sub_re, add_im, sub_im, one_re, one_im, zero_add, zero_sub]
    ring
  rw [hnum, hw1, one_pow, sub_self, zero_div]

/-- For ANY valid `SepDisk D` and ANY continuous curve `η : ℝ≥0 → ℂ` with `η 0 = 0` and
`Disjoint (η '' Icc 0 s) (closedBall D.northPole D.δ)`, the Möbius image of `D.compactBase ∩ η '' Icc 0 s`
unioned with `Restart.lowerHalf` is AUTOMATICALLY preconnected! -/
theorem isPreconnected_mobius_track_union_lowerHalf {D : SepDisk} (hDv : D.valid)
    {s : ℝ≥0} {η : ℝ≥0 → ℂ} (hcont : Continuous η) (h0 : η 0 = 0)
    (hdisj : Disjoint (η '' Icc 0 s) (Metric.closedBall D.northPole D.δ)) :
    IsPreconnected
      ((mobiusDiskToH D.center D.rad '' (D.compactBase ∩ (η '' Icc 0 s))) ∪ Restart.lowerHalf) := by
  let K := mobiusDiskToH D.center D.rad '' (D.compactBase ∩ (η '' Icc 0 s))
  -- Every point `w ∈ K` lies in a preconnected subset of `K ∪ lowerHalf` that intersects `lowerHalf`!
  have hconn_pt : ∀ w ∈ K, ∃ S : Set ℂ, S ⊆ K ∪ Restart.lowerHalf ∧
      IsPreconnected S ∧ w ∈ S ∧ (S ∩ Restart.lowerHalf).Nonempty := by
    rintro _ ⟨z, ⟨hz_base, t, ht, rfl⟩, rfl⟩
    by_cases hball : η t ∈ D.ball
    · -- `η 0 = 0 ∉ D.ball` (since `D.cball ⊆ H`) while `η t ∈ D.ball`; let `t₀` be the last time `≤ t` off `D.ball`.
      have h0_out : η 0 ∉ D.ball := fun h => by
        have hH : η 0 ∈ QuantumZipper.H := D.cball_subset_H hDv (Metric.ball_subset_closedBall h)
        change 0 < (η 0).im at hH; rw [h0, Complex.zero_im] at hH; exact lt_irrefl 0 hH
      let A : Set ℝ≥0 := {u ∈ Icc 0 t | η u ∉ D.ball}
      have hAcl : IsClosed A := isClosed_Icc.inter (Metric.isOpen_ball.isClosed_compl.preimage hcont)
      have hAne : A.Nonempty := ⟨0, ⟨le_rfl, zero_le⟩, h0_out⟩
      have hAbdd : BddAbove A := ⟨t, fun _ hu => hu.1.2⟩
      let t₀ : ℝ≥0 := sSup A
      have ht₀_mem : t₀ ∈ A := hAcl.csSup_mem hAne hAbdd
      have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun heq => ht₀_mem.2 (heq ▸ hball)
      have hIoc_ball : ∀ u ∈ Ioc t₀ t, η u ∈ D.ball := fun u hu => by
        by_contra hnot
        exact hu.1.not_ge (le_csSup hAbdd ⟨⟨zero_le, hu.2⟩, hnot⟩)
      have hIcc_cball : ∀ u ∈ Icc t₀ t, η u ∈ D.cball := fun u hu => by
        rcases eq_or_lt_of_le hu.1 with rfl | hlt
        · -- `η t₀ ∈ closure (η '' Ioc t₀ t) ⊆ closure D.ball ⊆ D.cball`!
          have hlim : Tendsto η (𝓝[Ioc t₀ t] t₀) (𝓝 (η t₀)) :=
            hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hne : (𝓝[Ioc t₀ t] t₀).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot]
            exact mem_closure_iff_seq_limit.2
              ⟨fun n => t₀ + ⟨min ((t : ℝ) - t₀) (1 / ((n : ℝ) + 1)),
                  le_min (sub_nonneg.2 ht₀_lt.le) (by positivity)⟩,
                fun n => ⟨lt_add_of_pos_right t₀ (by
                    exact_mod_cast lt_min (sub_pos.2 ht₀_lt) (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)),
                  by
                    rw [← NNReal.coe_le_coe]
                    change (t₀ : ℝ) + min ((t : ℝ) - t₀) (1 / ((n : ℝ) + 1)) ≤ t
                    linarith [min_le_left ((t : ℝ) - t₀) (1 / ((n : ℝ) + 1))]⟩,
                by
                  refine NNReal.tendsto_coe.1 ?_
                  have h1 : Tendsto (fun n : ℕ => (t₀ : ℝ) + min ((t : ℝ) - t₀) (1 / ((n : ℝ) + 1)))
                      atTop (𝓝 ((t₀ : ℝ) + 0)) :=
                    tendsto_const_nhds.add (squeeze_zero (fun n => le_min (sub_nonneg.2 ht₀_lt.le) (by positivity))
                      (fun n => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat)
                  rwa [add_zero] at h1⟩
          exact Metric.isClosed_closedBall.mem_of_tendsto hlim
            (eventually_mem_nhdsWithin.mono fun u hu => Metric.ball_subset_closedBall (hIoc_ball u hu))
        · exact Metric.ball_subset_closedBall (hIoc_ball u ⟨hlt, hu.2⟩)
      have hIcc_base : ∀ u ∈ Icc t₀ t, η u ∈ D.compactBase := fun u hu =>
        ⟨hIcc_cball u hu, fun hnp =>
          Set.disjoint_left.1 hdisj ⟨u, ⟨zero_le, hu.2.trans ht.2⟩, rfl⟩
            (Metric.ball_subset_closedBall hnp)⟩
      have ht₀_sph : η t₀ ∈ Metric.sphere D.center D.rad := by
        have hle : dist (η t₀) D.center ≤ (D.rad : ℝ) := Metric.mem_closedBall.1 (hIcc_cball t₀ ⟨le_rfl, ht₀_lt.le⟩)
        have hge : (D.rad : ℝ) ≤ dist (η t₀) D.center := not_lt.1 ht₀_mem.2
        exact le_antisymm hle hge
      have ht₀_ne : η t₀ ≠ D.northPole := fun h =>
        D.northPole_notMem_compactBase hDv (h ▸ hIcc_base t₀ ⟨le_rfl, ht₀_lt.le⟩)
      let S := mobiusDiskToH D.center D.rad '' (η '' Icc t₀ t)
      refine ⟨S, ?_, ?_, ⟨η t, ⟨t, ⟨ht₀_lt.le, le_rfl⟩, rfl⟩, rfl⟩,
        ⟨mobiusDiskToH D.center D.rad (η t₀), ⟨η t₀, ⟨t₀, ⟨le_rfl, ht₀_lt.le⟩, rfl⟩, rfl⟩,
          mobiusDiskToH_mem_lowerHalf_of_sphere hDv.1 ht₀_sph ht₀_ne⟩⟩
      · rintro _ ⟨y, ⟨u, hu, rfl⟩, rfl⟩
        exact Or.inl ⟨η u, ⟨hIcc_base u hu, u, ⟨zero_le, hu.2.trans ht.2⟩, rfl⟩, rfl⟩
      · have hnotNP : D.northPole ∉ η '' Icc t₀ t := by
          rintro ⟨u, hu, heq⟩; exact D.northPole_notMem_compactBase hDv (heq ▸ hIcc_base u hu)
        exact (isPreconnected_Icc.image η hcont.continuousOn).image _
          (continuousOn_mobiusDiskToH hDv.1 hnotNP)
    · -- `η t ∈ D.cball \ D.ball = Metric.sphere D.center D.rad`!
      have ht_sph : η t ∈ Metric.sphere D.center D.rad :=
        le_antisymm (Metric.mem_closedBall.1 hz_base.1) (not_lt.1 hball)
      have ht_ne : η t ≠ D.northPole := fun h => D.northPole_notMem_compactBase hDv (h ▸ hz_base)
      have hmemL : mobiusDiskToH D.center D.rad (η t) ∈ Restart.lowerHalf :=
        mobiusDiskToH_mem_lowerHalf_of_sphere hDv.1 ht_sph ht_ne
      exact ⟨{mobiusDiskToH D.center D.rad (η t)}, singleton_subset_iff.2 (Or.inr hmemL),
        isPreconnected_singleton, rfl, ⟨_, rfl, hmemL⟩⟩
  -- Union of `lowerHalf` with preconnected sets each intersecting `lowerHalf` is preconnected!
  intro U V hUo hVo hsub hU hV
  by_cases hLU : (Restart.lowerHalf ∩ U).Nonempty
  · by_cases hLV : (Restart.lowerHalf ∩ V).Nonempty
    · obtain ⟨z, hzL, hzU, hzV⟩ := Restart.isPreconnected_lowerHalf U V hUo hVo
        (subset_union_right.trans hsub) hLU hLV
      exact ⟨z, Or.inr hzL, hzU, hzV⟩
    · obtain ⟨w, hw, hwV⟩ := hV
      rcases hw with hwK | hwL
      · obtain ⟨S, hSsub, hSconn, hwS, ⟨y, hyS, hyL⟩⟩ := hconn_pt w hwK
        have hyU : y ∈ U := (hsub (Or.inr hyL)).resolve_right fun hyV => hLV ⟨y, hyL, hyV⟩
        obtain ⟨z, hzS, hzU, hzV⟩ := hSconn U V hUo hVo (hSsub.trans hsub) ⟨y, hyS, hyU⟩ ⟨w, hwS, hwV⟩
        exact ⟨z, hSsub hzS, hzU, hzV⟩
      · exact (hLV ⟨w, hwL, hwV⟩).elim
  · obtain ⟨w, hw, hwU⟩ := hU
    rcases hw with hwK | hwL
    · obtain ⟨S, hSsub, hSconn, hwS, ⟨y, hyS, hyL⟩⟩ := hconn_pt w hwK
      have hyV : y ∈ V := (hsub (Or.inr hyL)).resolve_left fun hyU => hLU ⟨y, hyL, hyU⟩
      obtain ⟨z, hzS, hzU, hzV⟩ := hSconn U V hUo hVo (hSsub.trans hsub) ⟨w, hwS, hwU⟩ ⟨y, hyS, hyV⟩
      exact ⟨z, hSsub hzS, hzU, hzV⟩
    · exact (hLU ⟨w, hwL, hwU⟩).elim

/-! ### Concrete measurable `(f_loc, E_good)` and unconditional `oddAcross` on `P_ref` -/

/-- Builds the completely concrete measurable local-disk chart `f_loc : Window → ℂ → ℂ` and
measurable good-window set `E_good : Set Window` from `(D, x₀, ρ)` alone (ZERO extra premises!). -/
theorem exists_concrete_localDisk_chart {D : SepDisk} (hDv : D.valid) (x₀ ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (f_loc : Window → ℂ → ℂ) (E_good : Set Window),
      Measurable f_loc ∧
      MeasurableSet E_good ∧
      (∀ W₁ W₂ : Window, points W₁ ∩ D.cball = points W₂ ∩ D.cball → f_loc W₁ = f_loc W₂) ∧
      (∀ W₁ W₂ : Window, points W₁ ∩ D.cball = points W₂ ∩ D.cball → (W₁ ∈ E_good ↔ W₂ ∈ E_good)) ∧
      (∀ W ∈ E_good, bankChart (points W ∩ D.ball) ρ (f_loc W) ∧
        MapsTo (f_loc W) (halfDisk ρ) (Metric.closedBall D.center ((D.rad : ℝ) / 2))) ∧
      (∀ W : Window,
        let K_W := mobiusDiskToH D.center D.rad '' (D.compactBase \ points W)
        IsPreconnected (K_W ∪ Restart.lowerHalf) →
        MapsTo (f_loc W) (halfDisk ρ) (Metric.closedBall D.center ((D.rad : ℝ) / 2)) →
        W ∈ E_good) ∧
      (∀ W : Window,
        let K_W := mobiusDiskToH D.center D.rad '' (D.compactBase \ points W)
        IsPreconnected (K_W ∪ Restart.lowerHalf) →
        ∀ z ∈ halfDisk ρ,
          mobiusDiskToH D.center D.rad (f_loc W z) ∈ QuantumZipper.H \ Restart.fillH K_W ∧
          ConformalImage.mapOut (Restart.fillH K_W) (mobiusDiskToH D.center D.rad (f_loc W z)) = z + (x₀ : ℂ)) := by
  -- Use `mobiusSafe` equal to `mobiusDiskToH D.center D.rad` on `D.compactBase` and continuous on `ℂ`
  -- (or define `K_D W := mobiusDiskToH D.center D.rad '' (D.compactBase \ points W)` via `isDyadicHitMeasurable`!).
  let K_D : Window → Set ℂ := fun W => mobiusDiskToH D.center D.rad '' (D.compactBase \ points W)
  have hKD_dep : ∀ W₁ W₂ : Window, points W₁ ∩ D.cball = points W₂ ∩ D.cball → K_D W₁ = K_D W₂ := by
    intro W₁ W₂ heq
    have hdiff : D.compactBase \ points W₁ = D.compactBase \ points W₂ := by
      ext z
      have hsub : D.compactBase ⊆ D.cball := diff_subset
      simp only [mem_diff]
      constructor
      · rintro ⟨hzb, hnot⟩
        refine ⟨hzb, fun hz2 => hnot ?_⟩
        have : z ∈ points W₁ ∩ D.cball := heq ▸ ⟨hz2, hsub hzb⟩
        exact this.1
      · rintro ⟨hzb, hnot⟩
        refine ⟨hzb, fun hz1 => hnot ?_⟩
        have : z ∈ points W₂ ∩ D.cball := heq.symm ▸ ⟨hz1, hsub hzb⟩
        exact this.1
    simp only [K_D, hdiff]
  have hKD_cpt : ∀ W, IsCompact (K_D W) := fun W =>
    (D.isCompact_compactBase.diff W.isOpen).image_of_continuousOn
      ((continuousOn_mobiusDiskToH hDv.1 (D.northPole_notMem_compactBase hDv)).mono diff_subset)
  have hKD_dyadic : Restart.IsDyadicHitMeasurable K_D := by
    intro n k
    have hQ_cl : IsClosed (Restart.dyadicSquare n k) := (Restart.isCompact_dyadicSquare n k).isClosed
    have hFK_cpt : IsCompact (D.compactBase ∩ mobiusDiskToH D.center D.rad ⁻¹' Restart.dyadicSquare n k) := by
      have hcl_in : IsClosed {z : D.compactBase | mobiusDiskToH D.center D.rad z.1 ∈ Restart.dyadicSquare n k} :=
        hQ_cl.preimage (continuousOn_iff_continuous_restrict.1
          (continuousOn_mobiusDiskToH hDv.1 (D.northPole_notMem_compactBase hDv)))
      haveI : CompactSpace D.compactBase := isCompact_iff_compactSpace.1 D.isCompact_compactBase
      have himg : D.compactBase ∩ mobiusDiskToH D.center D.rad ⁻¹' Restart.dyadicSquare n k =
          Subtype.val '' {z : D.compactBase | mobiusDiskToH D.center D.rad z.1 ∈ Restart.dyadicSquare n k} := by
        ext z; simp [and_comm]
      rw [himg]
      exact hcl_in.isCompact.image continuous_subtype_val
    have heq : {W : Window | (Restart.dyadicSquare n k ∩ K_D W).Nonempty} =
        {W : Window | ((D.compactBase ∩ mobiusDiskToH D.center D.rad ⁻¹' Restart.dyadicSquare n k) \ points W).Nonempty} := by
      ext W
      simp only [mem_setOf_eq, Set.Nonempty, mem_inter_iff, mem_image, mem_diff, mem_preimage, K_D]
      constructor
      · rintro ⟨w, hwQ, z, ⟨hzb, hnot⟩, rfl⟩; exact ⟨z, ⟨hzb, hwQ⟩, hnot⟩
      · rintro ⟨z, ⟨hzb, hwQ⟩, hnot⟩; exact ⟨mobiusDiskToH D.center D.rad z, hwQ, z, ⟨hzb, hnot⟩, rfl⟩
    rw [heq]
    exact measurableSet_window_compact_diff hFK_cpt
  let P_pre : Set Window := {W | IsPreconnected (K_D W ∪ Restart.lowerHalf)}
  have hP_pre_m : MeasurableSet P_pre := measurableSet_isPreconnected_dyadic hKD_dyadic hKD_cpt
  -- Safe compact family `K_safe W := if W ∈ P_pre then K_D W else ∅` — unconditionally compact, preconnected, dyadic-hit measurable!
  let K_safe : Window → Set ℂ := fun W => if W ∈ P_pre then K_D W else ∅
  have hKs_cpt : ∀ W, IsCompact (K_safe W) := fun W => by
    dsimp [K_safe]; split_ifs; exact hKD_cpt W; exact isCompact_empty
  have hKs_pre : ∀ W, IsPreconnected (K_safe W ∪ Restart.lowerHalf) := fun W => by
    dsimp [K_safe]; split_ifs with h
    · exact h
    · rw [empty_union]; exact Restart.isPreconnected_lowerHalf
  have hKs_dyadic : Restart.IsDyadicHitMeasurable K_safe := by
    intro n k
    have heq : {W : Window | (Restart.dyadicSquare n k ∩ K_safe W).Nonempty} =
        P_pre ∩ {W : Window | (Restart.dyadicSquare n k ∩ K_D W).Nonempty} := by
      ext W; simp only [mem_setOf_eq, mem_inter_iff, K_safe]
      by_cases h : W ∈ P_pre <;> simp [h]
    rw [heq]
    exact hP_pre_m.inter (hKD_dyadic n k)
  obtain ⟨invK, hinvK_m, hinvK_spec, hinvK_left⟩ :=
    measurable_mapOut_inv_of_dyadic hKs_dyadic hKs_cpt hKs_pre
  -- Define `f_loc W z := if z ∈ halfDisk ρ then mobiusHToDisk D.center D.rad (invK W (z + x₀)) else 0`.
  -- Depends ONLY on `invK W` on `H`, hence ONLY on `points W ∩ D.cball`!
  let f_loc : Window → ℂ → ℂ := fun W z =>
    if z ∈ halfDisk ρ then mobiusHToDisk D.center D.rad (invK W (z + (x₀ : ℂ))) else 0
  have hf_loc_m : Measurable f_loc := by
    rw [measurable_pi_iff]
    intro z
    by_cases hz : z ∈ halfDisk ρ
    · have heq : (fun W => f_loc W z) = fun W => mobiusHToDisk D.center D.rad (invK W (z + (x₀ : ℂ))) :=
        funext fun W => if_pos hz
      rw [heq]
      have hmob_m : Measurable (mobiusHToDisk D.center D.rad) := by
        unfold mobiusHToDisk
        exact measurable_const.add (measurable_const.mul ((measurable_id.sub measurable_const).div
          (measurable_id.add measurable_const)))
      exact hmob_m.comp ((measurable_pi_apply (z + (x₀ : ℂ))).comp hinvK_m)
    · have heq : (fun W => f_loc W z) = fun _ => 0 := funext fun W => if_neg hz
      rw [heq]; exact measurable_const
  have hf_loc_dep : ∀ W₁ W₂ : Window, points W₁ ∩ D.cball = points W₂ ∩ D.cball → f_loc W₁ = f_loc W₂ := by
    intro W₁ W₂ heq
    have hKeq : K_D W₁ = K_D W₂ := hKD_dep W₁ W₂ heq
    have hKs_eq : K_safe W₁ = K_safe W₂ := by simp only [K_safe, P_pre, mem_setOf_eq, hKeq]
    funext z
    dsimp only [f_loc]
    split_ifs with hz
    · have hwH : z + (x₀ : ℂ) ∈ QuantumZipper.H := by
        change 0 < (z + (x₀ : ℂ)).im; simpa using hz.1
      have hB := Restart.isHPHull_fillH_of_isPreconnected (hKs_cpt W₁) (hKs_pre W₁)
      have h1 := hinvK_spec W₁ _ hwH
      have h2 := hinvK_spec W₂ _ hwH
      rw [← hKs_eq] at h2
      have hinv_eq : invK W₁ (z + (x₀ : ℂ)) = invK W₂ (z + (x₀ : ℂ)) :=
        (ConformalImage.isMapOut_mapOut hB).1.2.injOn h1.1 h2.1 (h1.2.trans h2.2.symm)
      rw [hinv_eq]
    · rfl
  -- Countable dense rational subset of `halfDisk ρ` to test `MapsTo (f_loc W) (halfDisk ρ) (closedBall D.center (D.rad / 2))` measurably!
  let Q_hd : Set (ℚ × ℚ) := {p | (⟨(p.1 : ℝ), (p.2 : ℝ)⟩ : ℂ) ∈ halfDisk ρ}
  let qPt (p : ℚ × ℚ) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩
  let E_good : Set Window :=
    P_pre ∩ ⋂ p : Q_hd, {W | f_loc W (qPt p.1) ∈ Metric.closedBall D.center ((D.rad : ℝ) / 2)}
  have hE_good_m : MeasurableSet E_good := by
    refine hP_pre_m.inter (MeasurableSet.iInter fun p => ?_)
    exact ((measurable_pi_apply (qPt p.1)).comp hf_loc_m) Metric.isClosed_closedBall.measurableSet
  have hE_good_dep : ∀ W₁ W₂ : Window, points W₁ ∩ D.cball = points W₂ ∩ D.cball →
      (W₁ ∈ E_good ↔ W₂ ∈ E_good) := by
    intro W₁ W₂ heq
    have hKeq : K_D W₁ = K_D W₂ := hKD_dep W₁ W₂ heq
    have hfeq : f_loc W₁ = f_loc W₂ := hf_loc_dep W₁ W₂ heq
    simp only [E_good, P_pre, mem_inter_iff, mem_setOf_eq, mem_iInter, hKeq, hfeq]
  have hinv_diff_inj : ∀ W ∈ P_pre,
      DifferentiableOn ℂ (invK W) QuantumZipper.H ∧ InjOn (invK W) QuantumZipper.H := by
    intro W hW
    have hKs_eq : K_safe W = K_D W := if_pos hW
    have hB := Restart.isHPHull_fillH_of_isPreconnected (hKs_cpt W) (hKs_pre W)
    have hconf := (ConformalImage.isMapOut_mapOut hB).1
    have hinv_conf := SupercriticalConformalCovariance.inverse_conformal hconf
    have heq_H : EqOn (invK W) (Function.invFunOn (ConformalImage.mapOut (Restart.fillH (K_safe W)))
        (QuantumZipper.H \ Restart.fillH (K_safe W))) QuantumZipper.H := fun u hu => by
      have h1 := hinvK_spec W u hu
      have h2 := hinv_conf.2.mapsTo hu
      have h3 := hconf.2.rightInvOn_invFunOn hu
      exact hconf.2.injOn h1.1 h2 (h1.2.trans h3.symm)
    exact ⟨hinv_conf.1.congr fun u hu => heq_H hu, hinv_conf.2.injOn.congr (fun u hu => (heq_H hu).symm)⟩
  have hE_maps : ∀ W ∈ E_good, MapsTo (f_loc W) (halfDisk ρ) (Metric.closedBall D.center ((D.rad : ℝ) / 2)) := by
    intro W ⟨hWpre, hWrat⟩ z hz
    -- `qPt '' Q_hd` is dense in open `halfDisk ρ`, and `f_loc W` is continuous on `halfDisk ρ`!
    have hcont_f : ContinuousOn (f_loc W) (halfDisk ρ) := by
      have hdiff_inv := (hinv_diff_inj W hWpre).1
      have hshiftH : MapsTo (fun w : ℂ => w + (x₀ : ℂ)) (halfDisk ρ) QuantumZipper.H := fun w hw => by
        change 0 < (w + (x₀ : ℂ)).im; simpa using hw.1
      have hinv_H : MapsTo (fun w => invK W (w + (x₀ : ℂ))) (halfDisk ρ) QuantumZipper.H := fun w hw =>
        (hinvK_spec W _ (hshiftH hw)).1.1
      have hdiff_mob := (differentiableOn_mobiusHToDisk D.center D.rad).comp
        (hdiff_inv.comp (differentiableOn_id.add (differentiableOn_const _)) hshiftH) hinv_H
      exact hdiff_mob.continuousOn.congr fun w hw => if_pos hw
    have hopen_hd : IsOpen (halfDisk ρ) := N1_1.isOpen_H.inter Metric.isOpen_ball
    -- Construct a sequence `p n ∈ Q_hd` with `qPt (p n) → z`!
    have hex_seq : ∀ n : ℕ, ∃ p : Q_hd, dist (qPt p.1) z < 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.1 hopen_hd z hz
      let η := min (δ / 4) (1 / (4 * ((n : ℝ) + 1)))
      have hη : 0 < η := lt_min (by positivity) (by positivity)
      obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show z.re - η < z.re + η by linarith)
      obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show z.im - η < z.im + η by linarith)
      have hdist : dist (qPt (qx, qy)) z < 2 * η := by
        calc dist (qPt (qx, qy)) z = ‖qPt (qx, qy) - z‖ := dist_eq_norm _ _
          _ ≤ |(qPt (qx, qy) - z).re| + |(qPt (qx, qy) - z).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |(qx : ℝ) - z.re| + |(qy : ℝ) - z.im| := by simp [qPt]
          _ < η + η := add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
          _ = 2 * η := by ring
      have hmem : qPt (qx, qy) ∈ halfDisk ρ := hδball (Metric.mem_ball.2 (hdist.trans_le
        (by linarith [min_le_left (δ / 4) (1 / (4 * ((n : ℝ) + 1)))])))
      refine ⟨⟨(qx, qy), hmem⟩, hdist.trans_le ?_⟩
      have hle := min_le_right (δ / 4) (1 / (4 * ((n : ℝ) + 1)))
      have : 2 * (1 / (4 * ((n : ℝ) + 1))) ≤ 1 / ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    choose seq hseq using hex_seq
    have hlim_seq : Tendsto (fun n => qPt (seq n).1) atTop (𝓝[halfDisk ρ] z) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (hseq n).le) tendsto_one_div_add_atTop_nhds_zero_nat),
        Eventually.of_forall fun n => (seq n).2⟩
    have hlim_f : Tendsto (fun n => f_loc W (qPt (seq n).1)) atTop (𝓝 (f_loc W z)) :=
      (hcont_f z hz).tendsto.comp hlim_seq
    exact Metric.isClosed_closedBall.mem_of_tendsto hlim_f
      (Eventually.of_forall fun n => mem_iInter.1 hWrat (seq n))
  refine ⟨f_loc, E_good, hf_loc_m, hE_good_m, hf_loc_dep, hE_good_dep, ?_, ?_, ?_⟩
  · intro W hW
    have hmaps := hE_maps W hW
    have hKs_eq : K_safe W = K_D W := if_pos hW.1
    have hinv_s : ∀ w ∈ QuantumZipper.H,
        invK W w ∈ QuantumZipper.H \ Restart.fillH (K_D W) ∧
        ConformalImage.mapOut (Restart.fillH (K_D W)) (invK W w) = w := fun w hw => by
      have := hinvK_spec W w hw; rwa [hKs_eq] at this
    have hmaps_raw : MapsTo (fun z => mobiusHToDisk D.center D.rad (invK W (z + (x₀ : ℂ))))
        (halfDisk ρ) (Metric.closedBall D.center ((D.rad : ℝ) / 2)) := fun z hz => by
      simpa [f_loc, if_pos hz] using hmaps hz
    have hbc_raw := bankChart_of_mobius_mapOut_inv hDv hρ hW.1 hinv_s
      (hinv_diff_inj W hW.1).1 (hinv_diff_inj W hW.1).2 hmaps_raw
    -- `f_loc W` equals the raw function on `halfDisk ρ`, hence also satisfies `bankChart`!
    refine ⟨hbc_raw.1, hbc_raw.2.1.congr fun z hz => if_pos hz,
      hbc_raw.2.2.1.congr fun z hz => (if_pos hz).symm,
      fun z hz => by simpa [f_loc, if_pos hz] using hbc_raw.2.2.2.1 hz,
      fun x hx L hL hLc => ?_⟩
    filter_upwards [hbc_raw.2.2.2.2 x hx L hL hLc, self_mem_nhdsWithin] with w hw hwh
    simpa [f_loc, if_pos hwh] using hw
  · intro W hWpre hmaps
    exact ⟨hWpre, mem_iInter.2 fun p => hmaps p.2⟩
  · intro W hWpre z hz
    have hKs_eq : K_safe W = K_D W := if_pos hWpre
    have hwH : z + (x₀ : ℂ) ∈ QuantumZipper.H := by
      change 0 < (z + (x₀ : ℂ)).im; simpa using hz.1
    have h1 := hinvK_spec W _ hwH
    rw [hKs_eq] at h1
    have hne : invK W (z + (x₀ : ℂ)) ≠ -Complex.I := fun h => by
      have := h1.1.1; change 0 < (invK W (z + (x₀ : ℂ))).im at this; rw [h] at this; simp at this
    simp only [f_loc, if_pos hz, mobiusDiskToH_mobiusHToDisk hDv.1 hne]
    exact h1

/-- **Unconditional concrete local-disk `oddAcross` on `P_ref`**: for ANY valid `SepDisk D` and
any rational `(x₀, ρ)` with `0 < ρ ≤ 1`, produces the measurable local-disk chart `f_loc` and
measurable `E_good` such that `oddAcross u (hvalue (M_u g - M₁ g) ∘ f_loc (A_u g))` holds a.s.
wherever `points (A₁ g) ∩ D.cball = points (A_u g) ∩ D.cball` and `A₁ g ∈ E_good`! -/
theorem concrete_localDisk_oddAcross {m : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    {A₁ A_u : HField → Window} {M₁ M_u : HField → HField}
    (hA₁_m : Measurable A₁) (hAu_m : Measurable A_u)
    (hA₁_sub : ∀ g, points (A₁ g) ⊆ H) (hAu_sub : ∀ g, points (A_u g) ⊆ H)
    (hLM₁ : LocalMean (Background.proper hWin m) P id A₁ M₁)
    (hLM_u : LocalMean (Background.proper hWin m) P id A_u M_u)
    (hAu_le : ∀ᵐ g ∂P, A_u g ≤ A₁ g)
    (hR_bound : ∀ᵐ g ∂P, ∃ R : ℝ, 0 ≤ R ∧
      (∀ z ∈ H, R < ‖z‖ → z ∈ points (A₁ g)) ∧ (∀ z ∈ H, R < ‖z‖ → z ∈ points (A_u g)))
    {D : SepDisk} (hDv : D.valid) (x₀ ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (f_loc : Window → ℂ → ℂ) (E_good : Set Window),
      (∀ W : Window,
        let K_W := mobiusDiskToH D.center D.rad '' (D.compactBase \ points W)
        IsPreconnected (K_W ∪ Restart.lowerHalf) →
        MapsTo (f_loc W) (halfDisk ρ) (Metric.closedBall D.center ((D.rad : ℝ) / 2)) →
        W ∈ E_good) ∧
      (∀ W : Window,
        let K_W := mobiusDiskToH D.center D.rad '' (D.compactBase \ points W)
        IsPreconnected (K_W ∪ Restart.lowerHalf) →
        ∀ z ∈ halfDisk ρ,
          mobiusDiskToH D.center D.rad (f_loc W z) ∈ QuantumZipper.H \ Restart.fillH K_W ∧
          ConformalImage.mapOut (Restart.fillH K_W) (mobiusDiskToH D.center D.rad (f_loc W z)) = z + (x₀ : ℂ)) ∧
      (∀ᵐ g ∂P, points (A₁ g) ∩ D.cball = points (A_u g) ∩ D.cball →
        A₁ g ∈ E_good →
        ∀ u ∈ Ioo 0 ρ, oddAcross u (hvalue (M_u g - M₁ g) ∘ f_loc (A_u g))) := by
  obtain ⟨f_loc, E_good, hf_m, hE_m, hf_dep, hE_dep, hE_loc, hE_intro, hmapOut⟩ :=
    exists_concrete_localDisk_chart hDv x₀ ρ hρ
  have hfb_bc : ∀ᵐ g ∂P, bankChart (points (A₁ g)) ρ (fallbackWindowChart (A₁ g)) ∧
      bankChart (points (A_u g)) ρ (fallbackWindowChart (A_u g)) := by
    filter_upwards [hR_bound] with g ⟨R, _, hR1, hRu⟩
    exact ⟨bankChart_fallbackWindowChart hρ hρ1 (hA₁_sub g) hR1,
      bankChart_fallbackWindowChart hρ hρ1 (hAu_sub g) hRu⟩
  have hodd := localDisk_oddAcross_of_equal_window hA₁_m hAu_m hA₁_sub hAu_sub hLM₁ hLM_u
    hAu_le hR_bound hDv x₀ ρ hρ f_loc hf_m hf_dep fallbackWindowChart measurable_fallbackWindowChart
    hfb_bc E_good hE_m hE_loc hE_dep
  exact ⟨f_loc, E_good, hE_intro, hmapOut, hodd⟩

end IGBlueprint.Lib.N27_4
