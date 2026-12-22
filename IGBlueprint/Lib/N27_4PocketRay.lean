import IGBlueprint.Lib.N4_3Start
import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4SideCollar
import IGBlueprint.Lib.N5_3ShoreGeometry

/-!
# Node 27.4, part 42: mapped-out tail clearance and pocket-ray collar inclusion `hU_ray`

Proves the exact pocket-ray hypothesis `hU_ray` of `N27_4SideCollar.exists_side_collar_union_tip`
for ANY simple interior generated stage `a` (`a.life = ⊤`, `halfChord a.path`, `a.path.run '' Ioo 0 1 ⊆ half`)
and its opposite pocket `p_opp` (`p_opp.ofChord a.path`):
* `notMem_closure_mapped_tail`: for every real `y ≠ w₀`, `(y : ℂ) ∉ closure (g_A '' (a.η '' Ioi s₁))`,
  since `g_A (a.η t) → w₀` as `t ↓ s₁`, `g_A (a.η t) ∈ H` for `t > s₁`, and `‖g_A (a.η t)‖ → ∞`
  as `t → ∞` (using `a.path.finish = pole` and `hgA.exists_norm_sub_le hA`).
* `pocket_ray_halfDisk_collar`: hence the connected union of half-disks along `{y : ℝ | σ * y < σ * w₀}`
  lies inside `g_A '' points p_opp.dom` (using `IsComp (H \ a.path.finiteTrace) (points p_opp.dom)`
  and a single far point meeting `p_opp.dom`), discharging `hU_ray` completely!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib
open InteractingSLE

/-! ### 1. Mapped-out future tail avoids every real point `y ≠ w₀` -/

theorem notMem_closure_mapped_tail {a : Stage} {s₁ : ℝ≥0} {w₀ : ℝ}
    (ha_gen : a.generated) (haW : Continuous a.W) (ha0 : a.W 0 = 0) (haL : a.life = ⊤)
    (ha_simp : a.path.Simple) (ha_half : halfChord a.path)
    (hA : InteractingSLE.IsHPHull (InteractingSLE.fillH (a.track s₁)))
    (htip_lim : Tendsto (ConformalImage.mapOut (InteractingSLE.fillH (a.track s₁)))
      (𝓝[QuantumZipper.H \ InteractingSLE.fillH (a.track s₁)] (a.η s₁)) (𝓝 (w₀ : ℂ)))
    (htail_in : ∀ t : ℝ≥0, s₁ < t → a.η t ∈ QuantumZipper.H \ InteractingSLE.fillH (a.track s₁))
    {y : ℝ} (hy : y ≠ w₀) :
    (y : ℂ) ∉ closure (ConformalImage.mapOut (InteractingSLE.fillH (a.track s₁)) '' (a.η '' Ioi s₁)) := by
  let A := InteractingSLE.fillH (a.track s₁)
  let gA := ConformalImage.mapOut A
  have hgA := ConformalImage.isMapOut_mapOut hA
  obtain ⟨MA, hMA⟩ := hgA.exists_norm_sub_le hA
  -- Step 1: `‖a.η t‖ → ∞` as `t → ∞` (from `a.path.finish = pole` and `run (cl a t) = pt (a.η t)`!).
  have hnorm_eta : Tendsto (fun t : ℝ≥0 => ‖a.η t‖) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    -- `K_R := pt '' closedBall 0 R` is compact in `Sph` and does not contain `pole = a.path.finish`!
    have hK_cl : IsClosed (pt '' Metric.closedBall (0 : ℂ) R) :=
      (isCompact_closedBall (0 : ℂ) R |>.image OnePoint.continuous_coe).isClosed
    have hpol_not : pole ∉ pt '' Metric.closedBall (0 : ℂ) R := by
      rintro ⟨z, _, hz⟩; exact OnePoint.coe_ne_infty z hz
    have hopen : IsOpen (pt '' Metric.closedBall (0 : ℂ) R)ᶜ := hK_cl.isOpen_compl
    have hcont1 : ContinuousWithinAt a.path.run unitInterval 1 :=
      N1_2.continuousOn_run a.path 1 unitInterval.one_mem
    have hrun1 : a.path.run 1 = pole := ha_half.2.1
    have hev1 : ∀ᶠ u in 𝓝[unitInterval] (1 : ℝ), a.path.run u ∉ pt '' Metric.closedBall (0 : ℂ) R :=
      hcont1.tendsto (hopen.mem_nhds (hrun1.symm ▸ hpol_not))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hev1
    -- Since `cl a t → 1` as `t → ∞` (`StrongMarkov.cl` approaches `1` along `a.life = ⊤`), pick `T` with `1 - δ < cl a T`!
    have hcl_top : ∃ T : ℝ≥0, 1 - δ < StrongMarkov.cl a T := by
      -- `a.path` is simple, `a.path.run (1 - δ/2) ∈ half`, so by `exists_alive_time_of_run` there is `T` with `cl a T = 1 - δ/2`!
      let u₀ := max (1 / 2 : ℝ) (1 - δ / 2)
      have hu₀_in : u₀ ∈ Ico (0 : ℝ) 1 := ⟨by positivity, max_lt (by norm_num) (by linarith)⟩
      obtain ⟨T, -, hclT, -⟩ := N4_6LandingDensity.exists_alive_time_of_run ha_gen haW ha0
        (haL ▸ ENNReal.zero_lt_top) hu₀_in
      refine ⟨T, ?_⟩
      rw [hclT]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    obtain ⟨T, hT⟩ := hcl_top
    refine ⟨T, fun t ht => ?_⟩
    have hcl_ge : 1 - δ < StrongMarkov.cl a t := lt_of_lt_of_le hT (StrongMarkov.cl_mono a ht)
    have hcl_mem : StrongMarkov.cl a t ∈ unitInterval := StrongMarkov.cl_mem a t
    have hdist : dist (StrongMarkov.cl a t) 1 < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hcl_mem.2])]; linarith
    have hnot : a.path.run (StrongMarkov.cl a t) ∉ pt '' Metric.closedBall (0 : ℂ) R := hδ_sub ⟨Metric.mem_ball.2 hdist, hcl_mem⟩
    rw [run_cl_eq_pt_eta_alive ha_gen haW ha0 (haL ▸ ENNReal.zero_lt_top) (haL ▸ ENNReal.coe_lt_top)] at hnot
    by_contra hlt; push_neg at hlt
    exact hnot ⟨a.η t, by simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le, rfl⟩
  -- Step 2: `gA (a.η t) → w₀` as `t ↓ s₁`, so pick `s_lo > s₁` where `‖gA (a.η t) - w₀‖ < |y - w₀| / 2`,
  -- and `s_hi ≥ s_lo` where `‖gA (a.η t)‖ > |y| + 1`!
  have hyw_pos : 0 < |y - w₀| := abs_pos.2 (sub_ne_zero.2 hy)
  have hlim_s₁ : Tendsto (fun t : ℝ≥0 => gA (a.η t)) (𝓝[>] s₁) (𝓝 (w₀ : ℂ)) := by
    refine htip_lim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (N4_3Start.eta_continuous ha_gen).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono htail_in
  have hev_lo := hlim_s₁ (Metric.ball_mem_nhds (w₀ : ℂ) (half_pos hyw_pos))
  obtain ⟨s_lo, hs_lo_gt, hs_lo_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev_lo
  obtain ⟨s_hi₀, hs_hi₀⟩ := tendsto_atTop_atTop.1 hnorm_eta (|y| + MA + 1)
  let s_hi := max s_lo s_hi₀
  -- Compact mid-piece `gA '' (a.η '' Icc s_lo s_hi) ⊆ H`, hence at positive distance from `(y : ℂ) ∈ ℝ`!
  have hmid_comp : IsCompact (gA '' (a.η '' Icc s_lo s_hi)) := by
    have h1 : IsCompact (a.η '' Icc s_lo s_hi) := isCompact_Icc.image (N4_3Start.eta_continuous ha_gen)
    refine h1.image_of_continuousOn (hgA.1.1.continuousOn.mono ?_)
    rintro _ ⟨t, ht, rfl⟩; exact htail_in t (lt_of_lt_of_le hs_lo_gt ht.1)
  have hy_not_mid : (y : ℂ) ∉ gA '' (a.η '' Icc s_lo s_hi) := by
    rintro ⟨_, ⟨t, ht, rfl⟩, hgy⟩
    have him : 0 < (gA (a.η t)).im := hgA.1.2.mapsTo (htail_in t (lt_of_lt_of_le hs_lo_gt ht.1))
    rw [hgy] at him; simp at him
  obtain ⟨r_mid, hr_mid, hmid_disj⟩ :=
    Metric.isOpen_iff.1 hmid_comp.isClosed.isOpen_compl (y : ℂ) hy_not_mid
  let r := min (min r_mid (|y - w₀| / 2)) (1 / 2)
  have hr : 0 < r := lt_min (lt_min hr_mid (half_pos hyw_pos)) (by norm_num)
  intro hmem_cl
  rw [Metric.mem_closure_iff] at hmem_cl
  obtain ⟨_, ⟨_, ⟨t, ht_gt, rfl⟩, rfl⟩, hdist⟩ := hmem_cl r hr
  -- Split `t > s₁` into 3 regimes: `t < s_lo`, `s_lo ≤ t ≤ s_hi`, `s_hi < t`!
  rcases lt_or_ge t s_lo with hlt_lo | hge_lo
  · have h1 : ‖gA (a.η t) - (w₀ : ℂ)‖ < |y - w₀| / 2 := by
        rw [← dist_eq_norm]; exact Metric.mem_ball.1 (hs_lo_sub ⟨ht_gt, hlt_lo⟩)
    have h2 : ‖(y : ℂ) - gA (a.η t)‖ < |y - w₀| / 2 := by
      simpa [dist_eq_norm] using hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : |y - w₀| = ‖((y : ℂ) - gA (a.η t)) + (gA (a.η t) - (w₀ : ℂ))‖ := by
      rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h4 := norm_add_le ((y : ℂ) - gA (a.η t)) (gA (a.η t) - (w₀ : ℂ))
    linarith
  · rcases le_or_gt t s_hi with hle_hi | hgt_hi
    · have h1 : gA (a.η t) ∈ Metric.ball (y : ℂ) r_mid := by
        rw [Metric.mem_ball, dist_comm]
        exact hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      exact hmid_disj h1 ⟨a.η t, ⟨t, ⟨hge_lo, hle_hi⟩, rfl⟩, rfl⟩
    · have h1 : |y| + MA + 1 ≤ ‖a.η t‖ := hs_hi₀ t (le_trans (le_max_right _ _) hgt_hi.le)
      have h2 : ‖gA (a.η t) - a.η t‖ ≤ MA := hMA (a.η t) (htail_in t ht_gt)
      have h3 : ‖a.η t‖ - ‖gA (a.η t)‖ ≤ MA := by
        rw [norm_sub_rev] at h2; exact (norm_sub_norm_le _ _).trans h2
      have h4 : ‖gA (a.η t)‖ - |y| ≤ ‖(y : ℂ) - gA (a.η t)‖ := by
        rw [norm_sub_rev, ← Real.norm_eq_abs, ← Complex.norm_real]
        exact norm_sub_norm_le _ _
      have h5 : ‖(y : ℂ) - gA (a.η t)‖ < 1 / 2 := by
        simpa [dist_eq_norm] using hdist.trans_le (min_le_right _ _)
      linarith

/-! ### 2. Connected ray half-disk collar inside `g_A '' points p_opp.dom` (`hU_ray`) -/

/-- If `U_opp` is an open connected component of `H \ a.path.finiteTrace` (`IsComp`),
the mapped-out tail `γ' = g_A '' (a.η '' Ioi s₁)` misses every real `y` with `σ * y < σ * w₀`,
and `g_A '' U_opp` contains a single far point `(y_far : ℂ) + ε * I` on the `σ`-ray inside its
free half-disk, then EVERY `y` with `σ * y < σ * w₀` has a half-disk `ball (y : ℂ) ρ ∩ H ⊆ g_A '' U_opp`! -/
theorem pocket_ray_halfDisk_collar {a : Stage} {s₁ : ℝ≥0} {w₀ σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {U_opp : Set ℂ}
    (hA : InteractingSLE.IsHPHull (InteractingSLE.fillH (a.track s₁)))
    (hcomp : IsComp (QuantumZipper.H \ a.path.finiteTrace) U_opp)
    (hA_sub_tr : InteractingSLE.fillH (a.track s₁) ⊆ a.path.finiteTrace ∧
      ∀ z ∈ QuantumZipper.H \ InteractingSLE.fillH (a.track s₁),
        z ∈ a.path.finiteTrace ↔ z ∈ a.η '' Ioi s₁)
    (hnot_cl : ∀ y : ℝ, σ * y < σ * w₀ →
      (y : ℂ) ∉ closure (ConformalImage.mapOut (InteractingSLE.fillH (a.track s₁)) '' (a.η '' Ioi s₁)))
    -- Far point witness: for some `y_far` with `σ * y_far < σ * w₀` and every sufficiently small `ε > 0`,
    -- `g_A⁻¹ (y_far + ε * I) ∈ U_opp`!
    (hfar_in : ∃ y_far : ℝ, σ * y_far < σ * w₀ ∧
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (y_far : ℂ) + (ε : ℂ) * Complex.I ∈
        ConformalImage.mapOut (InteractingSLE.fillH (a.track s₁)) '' U_opp) :
    ∀ y : ℝ, σ * y < σ * w₀ →
      ∃ ρ > 0, Metric.ball (y : ℂ) ρ ∩ QuantumZipper.H ⊆
        ConformalImage.mapOut (InteractingSLE.fillH (a.track s₁)) '' U_opp := by
  let A := InteractingSLE.fillH (a.track s₁)
  let gA := ConformalImage.mapOut A
  let γ' := gA '' (a.η '' Ioi s₁)
  have hgA := ConformalImage.isMapOut_mapOut hA
  -- For every `y` with `σ * y < σ * w₀`, pick `ρ y > 0` with `ball (y : ℂ) (ρ y)` disjoint from `γ'`.
  have hex_ρ : ∀ y : ℝ, σ * y < σ * w₀ → ∃ ρ > 0, Disjoint (Metric.ball (y : ℂ) ρ) γ' := fun y hy => by
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl (y : ℂ) (hnot_cl y hy)
    exact ⟨ρ, hρ, Set.disjoint_left.2 fun z hz hγ => hsub hz (subset_closure hγ)⟩
  obtain ⟨y_far, hy_far, hfar_ev⟩ := hfar_in
  intro y hy
  obtain ⟨ρy, hρy, hdisj_y⟩ := hex_ρ y hy
  obtain ⟨ρf, hρf, hdisj_f⟩ := hex_ρ y_far hy_far
  -- Connect `y` and `y_far` by the compact interval `Icc (min y y_far) (max y y_far)`, which lies
  -- entirely inside `{u : ℝ | σ * u < σ * w₀}`, hence is disjoint from `closure γ'`!
  let lo := min y y_far
  let hi := max y y_far
  have hseg_comp : IsCompact (Complex.ofReal '' Icc lo hi) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hseg_disj : Disjoint (Complex.ofReal '' Icc lo hi) (closure γ') := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hcl
    have hu_ray : σ * u < σ * w₀ := by
      rcases hσ with rfl | rfl
      · have : u ≤ hi := hu.2; simp only [hi, one_mul] at this hy hy_far ⊢; exact lt_of_le_of_lt this (max_lt hy hy_far)
      · have : lo ≤ u := hu.1; simp only [lo] at this ⊢
        have h1 : w₀ < y := by linarith
        have h2 : w₀ < y_far := by linarith
        have : w₀ < min y y_far := lt_min h1 h2
        linarith
    exact hnot_cl u hu_ray hcl
  -- Since `Complex.ofReal '' Icc lo hi` is compact and disjoint from closed `closure γ'`, there is `ε₀ > 0`
  -- such that the open strip `{z | z.re ∈ Ioo (lo - ε₀) (hi + ε₀) ∧ z.im ∈ Ioo 0 ε₀}` is disjoint from `γ'`!
  obtain ⟨ε₀, hε₀, hstrip_disj⟩ : ∃ ε₀ > 0,
      Disjoint {z : ℂ | z.re ∈ Ioo (lo - ε₀) (hi + ε₀) ∧ z.im ∈ Ioo 0 ε₀} γ' := by
    have hex_r : ∀ u ∈ Icc lo hi, ∃ r > 0, Disjoint (Metric.ball (u : ℂ) (2 * r)) (closure γ') := fun u hu => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl (u : ℂ)
        (Set.disjoint_left.1 hseg_disj ⟨u, hu, rfl⟩)
      exact ⟨r / 2, half_pos hr, Set.disjoint_left.2 fun z hz => hsub (by simpa [mul_div_cancel₀] using hz)⟩
    choose r_u hr_u hru_disj using hex_r
    obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
      (fun u : Icc lo hi => Metric.ball (u.1 : ℝ) (r_u u.1 u.2))
      (fun u => Metric.isOpen_ball)
      (fun u hu => mem_iUnion.2 ⟨⟨u, hu⟩, Metric.mem_ball_self (hr_u u hu)⟩)
    by_cases hFe : F.Nonempty
    · let ε₀ := F.inf' hFe (fun u => r_u u.1 u.2) / 2
      have hε₀ : 0 < ε₀ := half_pos ((Finset.lt_inf'_iff hFe).2 fun u _ => hr_u u.1 u.2)
      refine ⟨ε₀, hε₀, Set.disjoint_left.2 fun z ⟨hzre, hzim⟩ hzγ => ?_⟩
      -- Project `z.re` to `Icc lo hi` (`u' := max lo (min hi z.re)`), which lies in `ball u.1 (r_u u.1 u.2)` for some `u ∈ F`!
      let u' := max lo (min hi z.re)
      have hu'_Icc : u' ∈ Icc lo hi := ⟨le_max_left _ _, max_le (min_le_max) (min_le_left _ _)⟩
      have hu'_dist : |z.re - u'| < ε₀ := by
        dsimp [u']
        rcases le_total z.re lo with hle | hge
        · rw [min_eq_right (hle.trans min_le_max), max_eq_left hle, abs_of_nonpos (by linarith)]
          linarith [hzre.1]
        · rcases le_total z.re hi with hle2 | hge2
          · rw [min_eq_right hle2, max_eq_right hge, sub_self, abs_zero]; exact hε₀
          · rw [min_eq_left hge2, max_eq_right min_le_max, abs_of_nonneg (by linarith)]
            linarith [hzre.2]
      obtain ⟨u, huF, hu'b⟩ := mem_iUnion₂.1 (hF hu'_Icc)
      have hε_le : ε₀ < r_u u.1 u.2 :=
        (half_lt_self ((Finset.lt_inf'_iff hFe).2 fun v _ => hr_u v.1 v.2)).trans_le (Finset.inf'_le _ huF)
      have h2ε : 2 * ε₀ ≤ r_u u.1 u.2 := by
        have h := Finset.inf'_le (fun u => r_u u.1 u.2) huF
        show 2 * (F.inf' hFe (fun u => r_u u.1 u.2) / 2) ≤ r_u u.1 u.2
        linarith
      have hz_ball : z ∈ Metric.ball (u.1 : ℂ) (2 * r_u u.1 u.2) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 : |u' - u.1| < r_u u.1 u.2 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hu'b
        have hre : |z.re - u.1| < r_u u.1 u.2 + ε₀ := by
          have := abs_sub_le z.re u' u.1; linarith
        have him : |z.im| < ε₀ := by rw [abs_of_pos hzim.1]; exact hzim.2
        have hnorm : ‖z - (u.1 : ℂ)‖ ≤ |z.re - u.1| + |z.im| := by
          have h1' : z - (u.1 : ℂ) = ((z.re - u.1 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          rw [h1']
          calc ‖((z.re - u.1 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I‖
              ≤ ‖((z.re - u.1 : ℝ) : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |z.re - u.1| + |z.im| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
        linarith
      exact Set.disjoint_left.1 (hru_disj u.1 u.2) hz_ball (subset_closure hzγ)
    · exfalso
      have hlo : lo ∈ Icc lo hi := ⟨le_rfl, min_le_max⟩
      obtain ⟨u, huF, _⟩ := mem_iUnion₂.1 (hF hlo)
      exact hFe ⟨u, huF⟩
  -- Now `C := (ball (y : ℂ) ρy ∩ H) ∪ {z | z.re ∈ Ioo (lo - ε₀) (hi + ε₀) ∧ z.im ∈ Ioo 0 ε₀}` is CONNECTED,
  -- contained in `H \ γ'`, AND contains `(y_far : ℂ) + ε * I ∈ gA '' U_opp` for small `ε > 0`!
  let Strip : Set ℂ := {z : ℂ | z.re ∈ Ioo (lo - ε₀) (hi + ε₀) ∧ z.im ∈ Ioo 0 ε₀}
  have hStrip_conv : Convex ℝ Strip := by
    have heq : Strip = Complex.re ⁻¹' Ioo (lo - ε₀) (hi + ε₀) ∩ Complex.im ⁻¹' Ioo 0 ε₀ := rfl
    rw [heq]
    exact ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)
  have hC_meet : ((Metric.ball (y : ℂ) ρy ∩ QuantumZipper.H) ∩ Strip).Nonempty := by
    let ε := min (ρy / 2) (ε₀ / 2)
    have hε : 0 < ε := lt_min (half_pos hρy) (half_pos hε₀)
    refine ⟨(y : ℂ) + (ε : ℂ) * Complex.I, ⟨?_, by change 0 < ((y : ℂ) + (ε : ℂ) * Complex.I).im; simp [hε]⟩,
      ⟨⟨by simp [lo]; linarith [min_le_left y y_far], by simp [hi]; linarith [le_max_left y y_far]⟩,
       ⟨by simp [hε], by simp; exact (min_le_right _ _).trans_lt (half_lt_self hε₀)⟩⟩⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    exact (min_le_left _ _).trans_lt (half_lt_self hρy)
  let C := (Metric.ball (y : ℂ) ρy ∩ QuantumZipper.H) ∪ Strip
  have hC_conn : IsPreconnected C :=
    (((convex_ball (y : ℂ) ρy).inter (convex_halfSpace_im_gt 0)).isPreconnected).union' hC_meet hStrip_conv.isPreconnected
  have hC_H : C ⊆ QuantumZipper.H := union_subset inter_subset_right fun z hz => hz.2.1
  have hC_disj : Disjoint C γ' := disjoint_union_left.2 ⟨Set.disjoint_of_subset_left inter_subset_left hdisj_y, hstrip_disj⟩
  -- Pull `C` back by `gA⁻¹` into `H \ a.path.finiteTrace`: it is connected and intersects `U_opp`!
  let gA_inv := Function.invFunOn gA (QuantumZipper.H \ A)
  have hgA_inv_maps : MapsTo gA_inv QuantumZipper.H (QuantumZipper.H \ A) := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hgA.1.2.surjOn hw
    have h : gA_inv (gA z) = z := hgA.1.2.injOn.leftInvOn_invFunOn hz
    show gA_inv (gA z) ∈ QuantumZipper.H \ A
    rw [h]; exact hz
  have hgA_gAinv : ∀ w ∈ QuantumZipper.H, gA (gA_inv w) = w := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hgA.1.2.surjOn hw
    have h : gA_inv (gA z) = z := hgA.1.2.injOn.leftInvOn_invFunOn hz
    show gA (gA_inv (gA z)) = gA z
    rw [h]
  have hgA_inv_cont : ContinuousOn gA_inv QuantumZipper.H :=
    (InteractingSLE.isConformalBijection_invFunOn hA.isOpen hgA.1).1.continuousOn
  have hpre_sub : gA_inv '' C ⊆ QuantumZipper.H \ a.path.finiteTrace := by
    rintro _ ⟨w, hwC, rfl⟩
    have hwH := hC_H hwC
    have hzHA := hgA_inv_maps hwH
    refine ⟨hzHA.1, fun htr => ?_⟩
    have htail := (hA_sub_tr.2 _ hzHA).1 htr
    exact Set.disjoint_left.1 hC_disj hwC ⟨gA_inv w, htail, hgA_gAinv w hwH⟩
  -- Pick `ε' ∈ Ioo 0 ε₀` where `(y_far : ℂ) + ε' * I ∈ gA '' U_opp`!
  have hev_all : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < ε₀ ∧ (y_far : ℂ) + (ε : ℂ) * Complex.I ∈ gA '' U_opp :=
    eventually_mem_nhdsWithin.and
      ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε₀ from nhdsWithin_le_nhds (Iio_mem_nhds hε₀)).and hfar_ev)
  obtain ⟨ε', hε'_pos, hε'_lt, hε'_in⟩ := hev_all.exists
  let w_f : ℂ := (y_far : ℂ) + (ε' : ℂ) * Complex.I
  have hwf_C : w_f ∈ C := Or.inr ⟨⟨by simp [w_f, lo]; linarith [min_le_right y y_far],
    by simp [w_f, hi]; linarith [le_max_right y y_far]⟩, ⟨by simp [w_f, hε'_pos], by simp [w_f, hε'_lt]⟩⟩
  obtain ⟨u_f, hu_fU, hgu_f⟩ := hε'_in
  obtain ⟨z0, hz0, hUeq⟩ := id hcomp
  have hUsub : U_opp ⊆ QuantumZipper.H \ a.path.finiteTrace :=
    hUeq ▸ connectedComponentIn_subset _ _
  have hUconn : IsPreconnected U_opp := hUeq ▸ isPreconnected_connectedComponentIn
  have hz0U : z0 ∈ U_opp := hUeq ▸ mem_connectedComponentIn hz0
  have huf_HA : u_f ∈ QuantumZipper.H \ A := by
    have h1 := hUsub hu_fU
    exact ⟨h1.1, fun hA_in => h1.2 (hA_sub_tr.1 hA_in)⟩
  have hgAinv_wf : gA_inv w_f = u_f := by
    rw [show w_f = gA u_f from hgu_f.symm]
    exact hgA.1.2.injOn.leftInvOn_invFunOn huf_HA
  -- By `IsComp` maximality of `U_opp`, `gA_inv '' C ⊆ U_opp`!
  have hpre_conn : IsPreconnected (gA_inv '' C) := hC_conn.image _ (hgA_inv_cont.mono hC_H)
  have hpre_sub_U : gA_inv '' C ⊆ U_opp := by
    have hne : (U_opp ∩ gA_inv '' C).Nonempty := ⟨u_f, hu_fU, hgAinv_wf ▸ ⟨w_f, hwf_C, rfl⟩⟩
    have hunion_conn : IsPreconnected (U_opp ∪ gA_inv '' C) := hUconn.union' hne hpre_conn
    have hunion_sub : U_opp ∪ gA_inv '' C ⊆ QuantumZipper.H \ a.path.finiteTrace :=
      union_subset hUsub hpre_sub
    have heq : U_opp ∪ gA_inv '' C ⊆ U_opp := by
      conv_rhs => rw [hUeq]
      exact hunion_conn.subset_connectedComponentIn (Or.inl hz0U) hunion_sub
    exact subset_union_right.trans heq
  refine ⟨ρy, hρy, fun w hw => ⟨gA_inv w, hpre_sub_U ⟨w, Or.inl hw, rfl⟩, hgA_gAinv w hw.2⟩⟩

end IGBlueprint.Lib.N27_4
