import IGBlueprint.Lib.N45_1FinDisk
import IGBlueprint.Lib.N45_1FinGrow
import IGBlueprint.Lib.N29_1Near

/-! # Node 45.1: the driver sits at the tip

`Dr`: the charts follow the radial flow with a continuous driver. `Dr.read`: this holds on the closed disk. `Dr.tip`: the chart at each
time sends the driver to the path. `Dr.tip_cont`: the restarted tips are continuous, by the lemma on length and area at the good times. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin
open InwardLift RadSew

/-- The hypotheses of `TipStep` without the density. -/
structure Dr (d : InwardLift) (w : ℝ → ℝ) : Prop where
  hd : d.valid
  hc : d.clock
  cont : Continuous w
  step : ∀ a a', a < a' → ∀ z ∈ D, localCoord (d.f a') z = localCoord (d.f a) (radialInv (fun t => w (a + t)) (a' - a).toNNReal z)

variable {d : InwardLift} {w : ℝ → ℝ}

namespace Dr

theorem drv_cont (h : Dr d w) (s : ℝ) : Continuous (drv w s) := h.cont.comp (by fun_prop)

theorem near_D (h : Dr d w) (s : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ t : ℝ≥0, (t : ℝ) < δ → ∀ z ∈ D, ‖radialInv (drv w s) t z - z‖ ≤ ε := by
  set κ := min (ε / 20) (1 / 4) with hκd
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (h.cont.continuousAt (x := s)) κ hκ
  refine ⟨min δ (κ ^ 2), lt_min hδ (by positivity), fun t ht z hz => ?_⟩
  refine (N29_1.radialInv_near_of_osc (h.drv_cont s) hκ (min_le_right _ _) (ht.le.trans (min_le_right _ _)) (fun r hr => ?_) z hz).trans ?_
  · have h2 : dist (s + r) s < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hr.1]
      exact (hr.2.trans_lt ht).trans_le (min_le_left _ _)
    have h3 := (h1 h2).le
    rw [Real.dist_eq] at h3
    show |w (s + (r.toNNReal : ℝ)) - w (s + ((0 : ℝ≥0) : ℝ))| ≤ κ
    rwa [Real.coe_toNNReal _ hr.1, NNReal.coe_zero, add_zero]
  · have := min_le_left (ε / 20) (1 / 4 : ℝ)
    linarith

theorem inv_zero (h : Dr d w) (s : ℝ) {z : ℂ} (hz : z ∈ D) : radialInv (drv w s) 0 z = z := by
  refine eq_of_sub_eq_zero (norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)))
  obtain ⟨δ, hδ, h1⟩ := h.near_D s hε
  rw [zero_add]; exact h1 0 (by simpa using hδ) z hz

theorem step' (h : Dr d w) (s : ℝ) (t : ℝ≥0) {z : ℂ} (hz : z ∈ D) :
    localCoord (d.f (s + t)) z = localCoord (d.f s) (radialInv (drv w s) t z) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [h.inv_zero s hz, NNReal.coe_zero, add_zero]
  · have h1 : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht
    have := h.step s (s + t) (by linarith) z hz
    rwa [add_sub_cancel_left, Real.toNNReal_coe] at this

/-- The inverse maps of the flow extend to the closed disk, and the charts follow them there. -/
theorem lim (h : Dr d w) (s : ℝ) (t : ℝ≥0) {z : ℂ} (hz : z ∈ closure D) : Tendsto (radialInv (drv w s) t) (𝓝[D] z) (𝓝 (radialInv (drv w s) t z)) ∧
    d.f (s + t) (pt z) = d.f s (pt (radialInv (drv w s) t z)) := by
  have hφ := (radialInv_differentiableOn (contW (h.drv_cont s) t)).continuousOn
  obtain ⟨y, -, h1, h2⟩ := trans_limit (chart h.hc s) (chart h.hc (s + t)) hφ (fun z hz => radialInv_mem_D (h.drv_cont s) hz)
    (fun z hz => h.step' s t hz) hz
  have h3 : radialInv (drv w s) t z = y := by
    by_cases hD : z ∈ D
    · have : (𝓝[D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
      exact tendsto_nhds_unique (hφ z hD) h1
    · exact radialInv_eq_limit (h.drv_cont s) hz hD h1
  rw [h3]; exact ⟨h1, h2⟩

theorem inv_cont (h : Dr d w) (s : ℝ) (t : ℝ≥0) : ContinuousOn (radialInv (drv w s) t) (closure D) :=
  (continuousOn_extendFrom subset_rfl fun _ hz => ⟨_, (h.lim s t hz).1⟩).congr fun _ hz => (extendFrom_eq hz (h.lim s t hz).1).symm

theorem read (h : Dr d w) (s : ℝ) (t : ℝ≥0) {z : ℂ} (hz : z ∈ closure D) :
    d.f (s + t) (pt z) = d.f s (pt (radialInv (drv w s) t z)) := (h.lim s t hz).2

theorem near (h : Dr d w) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ≥0, (t : ℝ) < δ → ∀ z ∈ closure D, ‖radialInv (drv w s) t z - z‖ ≤ ε := by
  obtain ⟨δ, hδ, h1⟩ := h.near_D s hε
  exact ⟨δ, hδ, fun t ht z hz => le_on_closure (fun z hz => h1 t ht z hz) ((h.inv_cont s t).sub continuousOn_id).norm
    continuousOn_const hz⟩

theorem tip_mem (h : Dr d w) (s : ℝ) (t : ℝ≥0) : radialTip (drv w s) t ∈ closure D :=
  radialInv_mem_closure (h.drv_cont s) (h.inv_cont s t) (mem_closure_D_cis _)

theorem tip_zero (h : Dr d w) (s : ℝ) : Tendsto (fun t : ℝ≥0 => radialTip (drv w s) t) (𝓝 0) (𝓝 (cis (w s))) := by
  have hcis : Continuous fun t : ℝ≥0 => cis (drv w s t) := by
    have : (fun t : ℝ≥0 => cis (drv w s t)) = fun t : ℝ≥0 => Complex.exp (Complex.I * ((drv w s t : ℝ) : ℂ)) := funext fun t => (cis_eq _).symm
    rw [this]; exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (h.drv_cont s)))
  have h1 : Tendsto (fun t : ℝ≥0 => cis (drv w s t)) (𝓝 0) (𝓝 (cis (w s))) := by
    have := hcis.tendsto 0
    simpa [drv] using this
  have h2 : Tendsto (fun t : ℝ≥0 => radialTip (drv w s) t - cis (drv w s t)) (𝓝 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h3⟩ := h.near s (half_pos hε)
    filter_upwards [(NNReal.continuous_coe.tendsto 0).eventually (gt_mem_nhds (by simpa using hδ))] with t ht
    rw [dist_zero_right]
    exact (h3 t ht _ (mem_closure_D_cis _)).trans_lt (half_lt_self hε)
  simpa using h2.add h1

/-- **The driver sits at the tip at each time.** -/
theorem tip (h : Dr d w) (hden : Dense {s | d.f s (cpt (w s)) = pt (Y d s)}) (s : ℝ) : d.f s (cpt (w s)) = pt (Y d s) := by
  set S := {s | d.f s (cpt (w s)) = pt (Y d s)} with hS
  have hne : (𝓝[Ioi s ∩ S] s).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have h1 : closure (Ioi s) ⊆ closure (Ioi s ∩ S) := closure_minimal (hden.open_subset_closure_inter isOpen_Ioi) isClosed_closure
    exact h1 (by rw [closure_Ioi]; exact self_mem_Ici)
  have h0 : Tendsto (fun u : ℝ => (u - s).toNNReal) (𝓝[Ioi s ∩ S] s) (𝓝 0) := by
    have : Tendsto (fun u : ℝ => (u - s).toNNReal) (𝓝 s) (𝓝 (s - s).toNNReal) :=
      (continuous_real_toNNReal.comp (continuous_id.sub continuous_const)).tendsto s
    rw [sub_self, Real.toNNReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun u : ℝ => d.f s (pt (radialTip (drv w s) (u - s).toNNReal))) (𝓝[Ioi s ∩ S] s) (𝓝 (d.f s (pt (cis (w s))))) :=
    ((chart h.hc s).cont_pt _ (mem_closure_D_cis _)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(h.tip_zero s).comp h0, Eventually.of_forall fun u => h.tip_mem s _⟩)
  have h2 : Tendsto (fun u : ℝ => pt (Y d u)) (𝓝[Ioi s ∩ S] s) (𝓝 (pt (Y d s))) :=
    ((OnePoint.continuous_coe.comp (Y_cont h.hd h.hc)).tendsto s).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have h3 : s + ((u - s).toNNReal : ℝ) = u := by rw [Real.coe_toNNReal _ (by have : s < u := hu.1; linarith)]; ring
  have h4 := h.read s (u - s).toNNReal (mem_closure_D_cis (drv w s (u - s).toNNReal))
  rw [radialTip, ← h4]
  simp only [drv]
  rw [h3]
  exact hu.2.symm

theorem right (h : Dr d w) (s : ℝ) (u : ℝ≥0) :
    Tendsto (fun r : ℝ≥0 => radialTip (drv w s) (u + r)) (𝓝 0) (𝓝 (radialTip (drv w s) u)) := by
  have h1 : ∀ r : ℝ≥0, radialTip (drv w s) (u + r) = radialInv (drv w s) u (radialTip (drv w (s + u)) r) := fun r => by
    rw [radialTip_add (h.drv_cont s) (h.inv_cont s u) (by rw [shift_drv]; exact h.inv_cont _ _), shift_drv]
  simp_rw [h1]
  exact (h.inv_cont s u _ (mem_closure_D_cis _)).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨h.tip_zero (s + u), Eventually.of_forall fun r => h.tip_mem _ _⟩)

end Dr

/-- `Dr` with the driver at the tip. -/
structure Dt (d : InwardLift) (w : ℝ → ℝ) : Prop extends Dr d w where
  at_tip : ∀ s, d.f s (cpt (w s)) = pt (Y d s)

namespace Dt

theorem val (h : Dt d w) (s : ℝ) (t : ℝ≥0) : d.f s (pt (radialTip (drv w s) t)) = pt (Y d (s + t)) := by
  rw [radialTip, ← h.read s t (mem_closure_D_cis _)]; exact h.at_tip (s + t)

theorem mem_iff (h : Dt d w) (s : ℝ) (t : ℝ≥0) : Y d (s + t) ∈ d.regionAt s ↔ radialTip (drv w s) t ∈ D := by
  rw [← points_region h.hd s]; exact (chart h.hc s).in_iff (h.tip_mem s t) (h.val s t)

theorem eq_bk (h : Dt d w) (s : ℝ) (t : ℝ≥0) (hY : Y d (s + t) ∈ d.regionAt s) : bk d s (Y d (s + t)) = radialTip (drv w s) t := by
  have h1 : localCoord (d.f s) (radialTip (drv w s) t) = Y d (s + t) := congrArg value (h.val s t)
  rw [← h1]; exact bk_left h.hd h.hc s ((h.mem_iff s t).1 hY)

/-- The tips in a chart at a good time move by a small amount over a short time, as long as they are in the disk. -/
theorem small (h : Dt d w) (hD : DiamStep) {s : ℝ} (hs : d.nearFuture (d.phys s)) (B : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∃ δ > 0,
    ∀ u u' : ℝ≥0, s + u ≤ B → s + u' ≤ B → |(u : ℝ) - u'| < δ → Y d (s + u) ∈ d.regionAt s → Y d (s + u') ∈ d.regionAt s →
      ‖radialTip (drv w s) u - radialTip (drv w s) u'‖ ≤ κ := by
  obtain ⟨δ, hδ, ρ, hρ, h1⟩ := thread_small h.hd h.hc hD s B hκ
  refine ⟨δ, hδ, fun u u' hu hu' huu hY hY' => ?_⟩
  wlog hle : u ≤ u' generalizing u u'
  · rw [norm_sub_rev]; exact this u' u hu' hu (by rwa [abs_sub_comm]) hY' hY (le_of_not_ge hle)
  have hle' : (u : ℝ) ≤ u' := by exact_mod_cast hle
  have hu0 : (0 : ℝ) ≤ u := u.2
  have h2 : ∀ n : ℕ, ∃ v : ℝ → ℂ, ContinuousOn v (Icc s (s + u' + 1)) ∧ MapsTo v (Icc s (s + u' + 1)) (d.regionAt s) ∧
      ∀ r ∈ Icc s (s + u' + 1), dist (v r) (Y d r) < 1 / ((n : ℝ) + 1) :=
    fun n => exists_thread h.hc hs (by linarith) (by positivity)
  choose v hv hvm hvY using h2
  have hsub : Icc (s + u) (s + u') ⊆ Icc s (s + u' + 1) := Icc_subset_Icc (by linarith) (by linarith)
  have hl : ∀ r ∈ Icc (s + u) (s + u'), Y d r ∈ d.regionAt s → Tendsto (fun n => bk d s (v n r)) atTop (𝓝 (bk d s (Y d r))) := fun r hr hrY =>
    ((bk_cont h.hd h.hc s).continuousAt ((dom_open h.hd _).mem_nhds hrY)).tendsto.comp (tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hvY n r (hsub hr)).le) tendsto_one_div_add_atTop_nhds_zero_nat))
  have ha : s + u ∈ Icc (s + u) (s + u') := ⟨le_rfl, by linarith⟩
  have hb : s + u' ∈ Icc (s + u) (s + u') := ⟨by linarith, le_rfl⟩
  rw [← h.eq_bk s u hY, ← h.eq_bk s u' hY']
  refine le_of_tendsto ((hl _ ha hY).sub (hl _ hb hY')).norm ?_
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hρ)] with n hn
  refine h1 s le_rfl _ _ (by linarith) hu' ?_ (v n) ((hv n).mono hsub) ((hvm n).mono hsub Subset.rfl)
    (fun r hr => (hvY n r (hsub hr)).trans hn) _ ha _ hb
  rw [abs_sub_comm, abs_of_nonneg (by linarith)] at huu
  linarith

/-- The times just after `u` at which the tip is in the disk. -/
theorem often (h : Dt d w) (s : ℝ) (u : ℝ≥0) : (𝓝[{r : ℝ≥0 | Y d (s + (u + r : ℝ≥0)) ∈ d.regionAt s}] 0).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨r, hr, h1⟩ := revisit h.hd h.hc (s := s) (u₁ := s + u) (u₂ := s + u + ε) (by linarith [u.2]) (by linarith)
  have hr0 : 0 ≤ r - (s + u) := by linarith [hr.1]
  refine ⟨(r - (s + u)).toNNReal, ?_, ?_⟩
  · show Y d (s + ((u + (r - (s + u)).toNNReal : ℝ≥0) : ℝ)) ∈ d.regionAt s
    rw [NNReal.coe_add, Real.coe_toNNReal _ hr0, show s + (u + (r - (s + u))) = r by ring]; exact h1
  · rw [NNReal.dist_eq, NNReal.coe_zero, zero_sub, abs_neg, Real.coe_toNNReal _ hr0, abs_of_nonneg hr0]
    linarith [hr.2]

/-- **The tips in a chart at a good time are continuous.** -/
theorem cont_good (h : Dt d w) (hD : DiamStep) {s : ℝ} (hs : d.nearFuture (d.phys s)) : Continuous (radialTip (drv w s)) := by
  have key : ∀ B κ : ℝ, 0 < κ → ∃ δ > 0, ∀ u u' : ℝ≥0, s + u < B → s + u' < B → |(u : ℝ) - u'| < δ →
      ‖radialTip (drv w s) u - radialTip (drv w s) u'‖ ≤ κ := fun B κ hκ => by
    obtain ⟨δ, hδ, h1⟩ := h.small hD hs B hκ
    have hev : ∀ u u' : ℝ≥0, s + u < B → |(u : ℝ) - u'| < δ → ∀ᶠ r in 𝓝[{r : ℝ≥0 | Y d (s + (u + r : ℝ≥0)) ∈ d.regionAt s}] (0 : ℝ≥0),
        s + (u + r : ℝ≥0) ≤ B ∧ |((u + r : ℝ≥0) : ℝ) - u'| < δ ∧ Y d (s + (u + r : ℝ≥0)) ∈ d.regionAt s := fun u u' hu huu => by
      have c1 : Tendsto (fun r : ℝ≥0 => s + ((u + r : ℝ≥0) : ℝ)) (𝓝 0) (𝓝 (s + ((u + 0 : ℝ≥0) : ℝ))) :=
        Continuous.tendsto (by fun_prop) 0
      have c2 : Tendsto (fun r : ℝ≥0 => |((u + r : ℝ≥0) : ℝ) - u'|) (𝓝 0) (𝓝 |((u + 0 : ℝ≥0) : ℝ) - u'|) :=
        Continuous.tendsto (by fun_prop) 0
      rw [add_zero] at c1 c2
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (c1.eventually (gt_mem_nhds hu)),
        mem_nhdsWithin_of_mem_nhds (c2.eventually (gt_mem_nhds huu))] with r a1 a2 a3
      exact ⟨le_of_lt a2, a3, a1⟩
    refine ⟨δ, hδ, fun u u' hu hu' huu => ?_⟩
    have := h.often s u
    have := h.often s u'
    have h2 : ∀ x : ℝ≥0, s + x ≤ B → |(x : ℝ) - u'| < δ → Y d (s + x) ∈ d.regionAt s →
        ‖radialTip (drv w s) x - radialTip (drv w s) u'‖ ≤ κ := fun x hx hxu hxY => by
      refine le_of_tendsto (x := 𝓝[{r : ℝ≥0 | Y d (s + (u' + r : ℝ≥0)) ∈ d.regionAt s}] 0) (tendsto_const_nhds.sub ((h.right s u').mono_left nhdsWithin_le_nhds)).norm ?_
      filter_upwards [hev u' x hu' (by rwa [abs_sub_comm])] with r hr
      exact h1 _ _ hx hr.1 (by rw [abs_sub_comm]; exact hr.2.1) hxY hr.2.2
    refine le_of_tendsto (x := 𝓝[{r : ℝ≥0 | Y d (s + (u + r : ℝ≥0)) ∈ d.regionAt s}] 0) (((h.right s u).mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds).norm ?_
    filter_upwards [hev u u' hu huu] with r hr
    exact h2 _ hr.1 hr.2.1 hr.2.2
  refine continuous_iff_continuousAt.2 fun u => Metric.continuousAt_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := key (s + u + 1) (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ one_pos, fun {x} hx => ?_⟩
  rw [NNReal.dist_eq] at hx
  rw [dist_eq_norm]
  have h2 := abs_lt.1 (hx.trans_le (min_le_right _ _))
  exact (h1 x u (by linarith) (by linarith) (hx.trans_le (min_le_left _ _))).trans_lt (half_lt_self hε)

/-- **The restarted tips are continuous.** -/
theorem tip_cont (h : Dt d w) (hD : DiamStep) (s : ℝ) : Continuous (radialTip (drv w s)) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  rcases eq_or_ne q 0 with rfl | hq
  · have := h.right s 0
    simp only [zero_add] at this
    exact this
  have hq0 : (0 : ℝ) < q := by exact_mod_cast pos_iff_ne_zero.2 hq
  obtain ⟨⟨s', hs'⟩, h1, h2⟩ := (good_dense h.hd h.hc).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (show s < s + q by linarith))
  set p := (s' - s).toNNReal with hp
  have hps : s + (p : ℝ) = s' := by rw [hp, Real.coe_toNNReal _ (by linarith)]; ring
  have hpq : p < q := by rw [← NNReal.coe_lt_coe]; linarith
  have h3 : ContinuousAt (fun u : ℝ≥0 => radialInv (drv w s) p (radialTip (drv w s') (u - p))) q :=
    ((h.inv_cont s p).comp_continuous ((h.cont_good hD hs').comp (by fun_prop)) fun u => h.tip_mem _ _).continuousAt
  refine h3.congr ?_
  filter_upwards [Ioi_mem_nhds hpq] with u hu
  have h4 : p + (u - p) = u := add_tsub_cancel_of_le (le_of_lt hu)
  nth_rewrite 2 [← h4]
  rw [radialTip_add (h.drv_cont s) (h.inv_cont s p) (by rw [shift_drv]; exact h.inv_cont _ _), shift_drv, hps]

end Dt

end IGBlueprint.Lib.N45_1Fin
