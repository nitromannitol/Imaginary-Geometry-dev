import IGBlueprint.Lib.N76_10FinStep

/-! # Node 76.10: the straight radius to a fresh tip ends at the driver

Let `t` be a time when the tip is closer to zero than the whole past. The open disk of radius `|γ t|` lies in the domain, and the chart takes some path
`g` to the straight radius to `γ t`. Then `g` ends at the driver (`access_radial`). The proof is that of `N75_0Fin.accessStep`: for `s < t` close to `t`
the closed radius lies in the domain at time `s`, its last part has a small preimage by `diam_small`, and the flow from `s` to `t` is close to the
identity. With `N75_0Fin.access` this bounds the boundary log at the driver by an absolute constant (`lg_le`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N76_10Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N74_1Ray IGBlueprint.Lib.N29_1
open QuantumZipper.CA
open IGBlueprint.Lib.RadSew (shiftW continuous_shiftW)

variable {W : Angle}

/-- A past outside a disk leaves the disk free. -/
theorem ball_dom (hF : Flow W) {s : ℝ≥0} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (h : ∀ u ≤ s, ρ ≤ ‖radialTip W u‖) :
    ball (0 : ℂ) ρ ⊆ radialDomain W s := by
  rw [(hF.gen s).2.2.2.2.2]
  refine (convex_ball (0 : ℂ) ρ).isPreconnected.subset_connectedComponentIn (mem_ball_self hρ) fun z hz => ⟨ball_subset_ball hρ1 hz, ?_⟩
  rintro ⟨u, hu, rfl⟩
  exact not_lt.2 (h u hu.2) (mem_ball_zero_iff.1 hz)

/-- **The access at a fresh tip.** -/
theorem access_radial (hF : Flow W) {t : ℝ≥0} (ht : 0 < t) (h0 : radialTip W t ≠ 0) (h1 : ‖radialTip W t‖ ≤ 1)
    (hlt : ∀ u < t, ‖radialTip W t‖ < ‖radialTip W u‖) :
    ball (0 : ℂ) ‖radialTip W t‖ ⊆ radialInv W t '' D ∧ ∃ g : ℝ → ℂ,
      (∀ r ∈ Ico (0 : ℝ) 1, g r ∈ D ∧ radialInv W t (g r) = r * radialTip W t) ∧ Tendsto g (𝓝[<] 1) (𝓝 (cis (W t))) := by
  set p := radialTip W t with hp
  have hR : 0 < ‖p‖ := norm_pos_iff.2 h0
  have himg : ∀ s, radialInv W s '' D = radialDomain W s := fun s => (RadGen.bijOn_radialInv (RadSew.contW hF.cont s)).image_eq
  have hsub : ball (0 : ℂ) ‖p‖ ⊆ radialInv W t '' D := by
    rw [himg]
    exact ball_dom hF hR h1 fun u hu => hu.eq_or_lt.elim (fun h => by rw [h]) fun h => (hlt u h).le
  refine ⟨hsub, ?_⟩
  have hin : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) * p ∈ ball (0 : ℂ) ‖p‖ := fun r hr => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact mul_lt_of_lt_one_left hR hr.2
  choose! g₀ hg₀ using fun y (hy : y ∈ ball (0 : ℂ) ‖p‖) => hsub hy
  refine ⟨fun r => g₀ (r * p), fun r hr => hg₀ _ (hin r hr), ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨ρ, hρ, H⟩ := N34_5Fin.diam_small 1 ‖p‖ (ε / 4) hR (by positivity)
  refine ⟨min 1 (ρ / ‖p‖), by positivity, fun {r} hr1 hr2 => ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hr1)] at hr2
  have hr3 : 1 - r < 1 := hr2.trans_le (min_le_left _ _)
  have hr4 : 1 - r < ρ / ‖p‖ := hr2.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ hR] at hr4
  have hr : r ∈ Ico (0 : ℝ) 1 := ⟨by linarith, hr1⟩
  -- a time `s` close to `t`
  set κ := min (1 / 160) (ε / 100)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 160 := min_le_left _ _
  have hκ2 : κ ≤ ε / 100 := min_le_right _ _
  have hev : ∀ᶠ u : ℝ≥0 in 𝓝 t, |W u - W t| < κ / 2 ∧ (t : ℝ) - u < κ ^ 2 := by
    have c1 : Tendsto (fun u : ℝ≥0 => |W u - W t|) (𝓝 t) (𝓝 |W t - W t|) := (hF.cont.sub continuous_const).abs.tendsto t
    have c3 : Tendsto (fun u : ℝ≥0 => (t : ℝ) - u) (𝓝 t) (𝓝 ((t : ℝ) - t)) := (continuous_const.sub NNReal.continuous_coe).tendsto t
    simp only [sub_self, abs_zero] at c1 c3
    exact (c1.eventually (gt_mem_nhds (half_pos hκ))).and (c3.eventually (gt_mem_nhds (by positivity)))
  obtain ⟨s₁, hs₁, hs₁sub⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨0, ht⟩
  obtain ⟨s, hss₁, hst⟩ := exists_between hs₁
  obtain ⟨c, hc⟩ := exists_add_of_le hst.le
  have hnear : ∀ z ∈ D, ‖radialInv (shiftW W s) c z - z‖ ≤ 20 * κ := near hF.cont hκ (by linarith)
    (by
      have h1 := (hs₁sub ⟨hss₁, hst.le⟩).2
      have h2 : (s : ℝ) + c = t := by exact_mod_cast hc.symm
      linarith)
    fun r hr => by
      have h1 := (hs₁sub ⟨hss₁.trans_le le_self_add, (add_le_add_right hr s).trans hc.ge⟩).1
      have h2 := (hs₁sub ⟨hss₁, hst.le⟩).1
      have h3 := abs_sub_le (W (s + r)) (W t) (W s)
      rw [abs_sub_comm (W t)] at h3
      linarith
  obtain ⟨y, hy, hy1, hy2, -⟩ := step_bd hF (by linarith) hnear (norm_cis_one (W (s + c)))
  rw [← hc] at hy1 hy2
  change radialInv W s y = p at hy2
  -- the domain at time `s` contains the closed radius
  obtain ⟨u₀, hu₀, hm⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_isMinOn (nonempty_Icc.2 bot_le) hF.tip.norm.continuousOn
  have hmin : ∀ u ≤ s, ‖radialTip W u₀‖ ≤ ‖radialTip W u‖ := fun u hu => hm (show u ∈ Icc 0 s from ⟨bot_le, hu⟩)
  have hpu : ‖p‖ < ‖radialTip W u₀‖ := hlt u₀ (hu₀.2.trans_lt hst)
  have hcs := RadSew.contW hF.cont s
  have hs1 : ball (0 : ℂ) ‖radialTip W u₀‖ ⊆ radialInv W s '' D := by
    rw [himg]
    exact ball_dom hF (hR.trans hpu) (mem_cl.1 (RadSew.tip_mem_closure hF.cont (hF.gen u₀))) hmin
  have hd := radialInv_differentiableOn hcs
  have hi := RadGen.injOn_radialInv hcs
  set E := univalentOPH RadGen.isOpen_D hd hi
  have hin' : ∀ u ∈ Icc r 1, (u : ℂ) * p ∈ radialInv W s '' D := fun u hu => hs1 (by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.1.trans hu.1)]
    exact (mul_le_of_le_one_left hR.le hu.2).trans_lt hpu)
  have hEs : ∀ y ∈ radialInv W s '' D, E.symm y ∈ D ∧ radialInv W s (E.symm y) = y := fun y hy =>
    ⟨E.map_target hy, univalentOPH_apply_symm_apply RadGen.isOpen_D hd hi hy⟩
  have hread : ∀ z ∈ closure D, ∀ u ∈ Icc r 1, radialInv W s z = u * p → z = E.symm (u * p) := fun z hz u hu hzu => by
    obtain ⟨h1, h2⟩ := hEs _ (hin' u hu)
    by_cases hzD : z ∈ D
    · exact hi hzD h1 (hzu.trans h2.symm)
    · exact absurd ⟨_, h1, h2.trans hzu.symm⟩ (RadSew.not_mem_image_of_frontier (hF.gen s).1 hi
        (fun s hs ho => RadGen.isOpen_image_radialInv hcs ho hs) hz hzD)
  obtain ⟨hgD, hgv⟩ := hg₀ _ (hin r hr)
  have hφD : radialInv (shiftW W s) c (g₀ (r * p)) ∈ D := RadSew.radialInv_mem_D (continuous_shiftW hF.cont s) hgD
  have hx1 : radialInv (shiftW W s) c (g₀ (r * p)) = E.symm (r * p) := by
    refine hread _ (subset_closure hφD) r ⟨le_rfl, hr1.le⟩ ?_
    rw [← RadSew.radialInv_add hF.cont hgD, ← hc, hgv]
  have hx2 : y = E.symm (((1 : ℝ) : ℂ) * p) := hread _ hy 1 ⟨hr1.le, le_rfl⟩ (by rw [hy2, Complex.ofReal_one, one_mul])
  have key := H (radialInv W s) (fun z => pt (radialInv W s z)) ((fun u : ℝ => E.symm (u * p)) '' Icc r 1) p hd hi (radialInv_zero hcs)
    (by
      rw [(radialInv_hasDerivAt_zero hcs).deriv, Complex.norm_exp]
      refine Real.exp_le_one_iff.2 ?_
      simp)
    le_rfl (OnePoint.continuous_coe.comp_continuousOn (hF.gen s).1) (fun _ _ => rfl)
    (by rintro _ ⟨u, hu, rfl⟩; exact subset_closure (hEs _ (hin' u hu)).1)
    (isPreconnected_Icc.image _ (E.symm.continuousOn.comp (by fun_prop) hin'))
    (by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨u * p, congrArg pt (hEs _ (hin' u hu)).2, ?_⟩
      rw [show (u : ℂ) * p - p = ((u - 1 : ℝ) : ℂ) * p by push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [hu.2])]
      nlinarith [hu.1])
    _ ⟨r, ⟨le_rfl, hr1.le⟩, rfl⟩ _ ⟨1, ⟨hr1.le, le_rfl⟩, rfl⟩
  simp only [← hx1, ← hx2] at key
  have h5 := hnear _ hgD
  rw [dist_eq_norm]
  calc ‖g₀ (r * p) - cis (W t)‖
      = ‖-(radialInv (shiftW W s) c (g₀ (r * p)) - g₀ (r * p)) + (radialInv (shiftW W s) c (g₀ (r * p)) - y) + (y - cis (W t))‖ := by
        congr 1; ring
    _ ≤ 20 * κ + ε / 4 + 20 * κ := (norm_add₃_le).trans (by rw [norm_neg]; exact add_le_add (add_le_add h5 key) hy1)
    _ < ε := by linarith

/-- **The boundary log at a fresh tip** has a bounded imaginary part, with an absolute constant. -/
theorem lg_le : ∃ C > (0 : ℝ), ∀ W : Angle, Flow W → ∀ t : ℝ≥0, 0 < t → radialTip W t ≠ 0 → ‖radialTip W t‖ ≤ 1 →
    (∀ u < t, ‖radialTip W t‖ < ‖radialTip W u‖) → |(lg W t (cis (W t))).im| ≤ C := by
  obtain ⟨C, hC, H⟩ := N75_0Fin.access
  refine ⟨C, hC, fun W hF t ht h0 h1 hlt => ?_⟩
  obtain ⟨hsub, g, hg, hgt⟩ := access_radial hF ht h0 h1 hlt
  have hch := chart hF.cont (hF.gen t)
  have hK := zero_mem_hull W t
  have hv : radialTip W t ∉ radialDomain W t := by
    rw [(hF.gen t).2.2.2.2.2]
    exact fun h => (connectedComponentIn_subset _ _ h).2 ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩
  have hout : out W t (pt (cis (W t))) = pt (radialTip W t)⁻¹ := out_pt h0
  refine H (hull W t) t (out W t) (radialTip W t)⁻¹ (cis (W t)) g hch hK (inv_ne_zero h0) ?_ ?_ (RadSew.mem_closure_D_cis _) hout ?_ hgt
  · refine (KoebeAreaBound.exterior_estimates hch hK).1 _ ?_
    rw [omitted hF.cont (hF.gen t)]
    rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
    have h2 := congrArg invert he
    rw [SphereTopology.invert_invert, SphereTopology.invert_pt_of_ne (inv_ne_zero h0), inv_inv] at h2
    exact hv (OnePoint.coe_injective h2 ▸ hz)
  · rw [recip_out, norm_inv, inv_inv]; exact hsub
  · intro r hr
    rw [recip_out, div_inv_eq_mul]
    exact hg r hr

end IGBlueprint.Lib.N76_10Fin
