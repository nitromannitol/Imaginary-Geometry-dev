import IGBlueprint.Lib.N77_2FinClk
import IGBlueprint.Lib.N34_5FinDriF
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.N20_0ExteriorPullback

/-!
# Node 77.2: the driver in the capacity clock

`phs` is the position of the tip on the circle in the normalized chart. Along a window it is `cis` of the radial driver
(`Win.phase`), so it is continuous and has a continuous angle. `Fut.exists_driver` collects the local statement: a
continuous `U` such that near every capacity time the exterior driver of `U` generates the path (`Gen`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real NNReal

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N20_0 (exteriorDriver)

/-- Two continuous drivers with the same inverse maps up to a positive time agree at time `0`. -/
theorem cis_loc {W W' : Angle} {T : ℝ≥0} (hT : 0 < T) (hW : Continuous W) (hW' : Continuous W')
    (h : ∀ t ≤ T, EqOn (radialInv W t) (radialInv W' t) D) : cis (W 0) = cis (W' 0) := by
  have bij := fun t => RadGen.bijOn_radialInv (contW hW t)
  have bij' := fun t => RadGen.bijOn_radialInv (contW hW' t)
  have inv := fun t => RadGen.invOn_radial (contW hW t)
  have inv' := fun t => RadGen.invOn_radial (contW hW' t)
  have map : ∀ t ≤ T, ∀ y ∈ radialDomain W t, y ∈ radialDomain W' t ∧ radialMap W t y = radialMap W' t y := by
    intro t ht y hy
    obtain ⟨x, hx, rfl⟩ := (bij t).surjOn hy
    refine ⟨by rw [h t ht hx]; exact (bij' t).mapsTo hx, ?_⟩
    rw [(inv t).1 hx, h t ht hx, (inv' t).1 hx]
  suffices H : cis (-W 0) = cis (-W' 0) by
    have := cis_neg_of H
    rwa [neg_neg, neg_neg] at this
  have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  have h2 : (1/2 : ℂ) ∈ D := by
    show (1/2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
    rw [Metric.mem_ball, dist_zero_right]; norm_num
  have hz0 : radialInv W T (1/2) ≠ 0 := fun h' => by
    have := (bij T).injOn h2 h0 (h'.trans (radialInv_zero (contW hW T)).symm)
    norm_num at this
  obtain ⟨y, hy⟩ := (bij T).mapsTo h2
  set z := radialInv W T (1/2)
  obtain ⟨y', hy'⟩ := (map T le_rfl z ⟨y, hy⟩).1
  have hyy : EqOn y y' (Icc 0 (T : ℝ)) := by
    intro u hu
    set t : ℝ≥0 := ⟨u, hu.1⟩
    have ht : t ≤ T := by show u ≤ (T : ℝ); exact hu.2
    have h1 := N21_3.radialMap_eq_of_le hy ht
    have h2 := N21_3.radialMap_eq_of_le hy' ht
    have hd := (map t ht z ⟨y, N21_3.diskSol_restrict hy ht⟩).2
    rw [h1, h2] at hd
    exact hd
  have hTr : (0 : ℝ) < T := hT
  have hmem : (0 : ℝ) ∈ Icc 0 (T : ℝ) := ⟨le_rfl, hTr.le⟩
  have d1 := hy.2.2 0 hmem
  have d2 := (hy'.2.2 0 hmem).congr hyy (hyy hmem)
  have heq := (uniqueDiffOn_Icc hTr 0 hmem).eq_deriv _ d1 d2
  rw [← hyy hmem, hy.1, Real.toNNReal_zero] at heq
  have hq := mul_left_cancel₀ hz0 heq
  have hzD : ‖z‖ < 1 := mem_ball_zero_iff.1 (N24_5.mem_D_of_radialDomain (W := W) (t := T) ⟨y, hy⟩)
  have hc1 : ‖z * cis (-W 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hzD
  have hc2 : ‖z * cis (-W' 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hzD
  exact mul_left_cancel₀ hz0 (N24_5.radQ_inj (N24_5.ne_one_of_mem_D hc1) (N24_5.ne_one_of_mem_D hc2) hq)

theorem cht_injOn {γ : ℝ → ℂ} (h : Fut γ) (s : ℝ) {v w : ℂ} (hv : v ∈ D) (hw : w ∈ D)
    (e : cht γ s (pt v) = cht γ s (pt w)) : v = w :=
  OnePoint.coe_injective ((h.cht_spec s).1.1.1.2.2.1.injOn ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ e)

namespace Win

variable {γ : ℝ → ℂ} {s₀ S₁ : ℝ} {W : Angle} {k : ℝ → ℝ} (w : Win γ (cht γ s₀) s₀ S₁ W k) (h : Fut γ)
include w h

/-- **Two windows have the same phase at the start of the second.** -/
theorem phase {t S₂ : ℝ} (h1 : s₀ ≤ t) (h2 : t < S₁) {W' : Angle} {k' : ℝ → ℝ} (w' : Win γ (cht γ t) t S₂ W' k') :
    cis (W (k t).toNNReal) = cis (W' 0) := by
  set R := min S₁ S₂
  have hR : t < R := lt_min h2 w'.lt
  have mt : t ∈ Icc s₀ S₁ := ⟨h1, h2.le⟩
  have mR' : R ∈ Icc t S₂ := ⟨hR.le, min_le_right _ _⟩
  have hT : 0 < k' R := by rw [← w'.k0]; exact w'.km ⟨le_rfl, w'.lt.le⟩ mR' hR
  have key := cis_loc (W := shiftW W (k t).toNNReal) (W' := W') (T := (k' R).toNNReal) (Real.toNNReal_pos.2 hT)
    (continuous_shiftW w.Wc _) w'.Wc ?_
  · simpa [shiftW] using key
  intro ρ hρ z hz
  obtain ⟨r, hr, e⟩ := w'.k_surj mR' ρ.2 (by rw [← w'.k_coe mR']; exact_mod_cast hρ)
  have mr : r ∈ Icc s₀ S₁ := ⟨h1.trans hr.1, hr.2.trans (min_le_left _ _)⟩
  have mr' : r ∈ Icc t S₂ := ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
  have e1 : k r = k t + ρ := by
    have a1 := w.cap_eq h mr
    have a2 := w.cap_eq h mt
    have a3 := w'.cap_eq h mr'
    rw [e] at a3
    have : cap γ r = cap γ t + (ρ : ℝ) := a3
    linarith
  have e2 : (k r).toNNReal = (k t).toNNReal + ρ := by
    refine NNReal.coe_injective ?_
    rw [NNReal.coe_add, w.k_coe mr, w.k_coe mt, e1]
  have e3 : (k' r).toNNReal = ρ := by rw [e]; exact Real.toNNReal_coe
  have hz' : z ∈ closure D := subset_closure hz
  have i1 : radialInv (shiftW W (k t).toNNReal) ρ z ∈ D := radialInv_mem_D (continuous_shiftW w.Wc _) hz
  have i2 : radialInv W' ρ z ∈ D := radialInv_mem_D w'.Wc hz
  refine cht_injOn h t i1 i2 ?_
  have c1 : cht γ r (pt z) = cht γ t (pt (radialInv W' ρ z)) := by
    rw [w'.cht_eq h mr', cmp_pt _ _ _ hz', e3]
  rw [← c1, w.cht_eq h mr, cmp_pt _ _ _ hz', e2, radialInv_add w.Wc hz, w.cht_eq h mt, cmp_pt _ _ _ (subset_closure i1)]

end Win

namespace Fut

variable {γ : ℝ → ℂ} (h : Fut γ)
include h

theorem win_at (s : ℝ) : ∃ (S₁ : ℝ) (W : Angle) (k : ℝ → ℝ), Win γ (cht γ s) s S₁ W k := by
  obtain ⟨δ, hδ, H⟩ := h.win s
  obtain ⟨W, k, w⟩ := H s ⟨by linarith, le_rfl⟩
  exact ⟨_, W, k, w⟩

/-- The position of the tip on the circle in the normalized chart. -/
def phs (s : ℝ) : ℂ := cis ((h.win_at s).choose_spec.choose 0)

theorem phs_eq {s₀ S₁ t : ℝ} {W : Angle} {k : ℝ → ℝ} (w : Win γ (cht γ s₀) s₀ S₁ W k) (h1 : s₀ ≤ t) (h2 : t < S₁) :
    cis (W (k t).toNNReal) = h.phs t := by
  obtain ⟨k', w'⟩ := (h.win_at t).choose_spec.choose_spec
  exact w.phase h h1 h2 w'

theorem phs_cont : Continuous h.phs := by
  refine continuous_iff_continuousAt.2 fun S => ?_
  obtain ⟨δ, hδ, H⟩ := h.win S
  obtain ⟨W, k, w⟩ := H (S - δ / 2) ⟨by linarith, by linarith⟩
  have h1 : ContinuousOn (fun t => cis (W (k t).toNNReal)) (Icc (S - δ / 2) (S + δ)) := by
    have hcis : Continuous cis := by unfold cis; fun_prop
    exact (hcis.comp (w.Wc.comp continuous_real_toNNReal)).comp_continuousOn w.kc
  have h2 : ContinuousOn h.phs (Ico (S - δ / 2) (S + δ)) :=
    (h1.mono Ico_subset_Icc_self).congr fun t ht => (h.phs_eq w ht.1 ht.2).symm
  exact h2.continuousAt (Ico_mem_nhds (by linarith) (by linarith))

/-- The tip is the boundary value at the phase. -/
theorem cht_phs (s : ℝ) : cht γ s (pt (h.phs s)) = pt (γ s) := by
  obtain ⟨S₁, W, k, w⟩ := h.win_at s
  have m0 : s ∈ Icc s S₁ := ⟨le_rfl, w.lt.le⟩
  have h1 := w.tip s m0
  have h2 := w.gen' m0
  rw [w.k0, Real.toNNReal_zero] at h1 h2
  rw [N20_2.radialTip_time_zero h2] at h1
  rw [← h.phs_eq w le_rfl w.lt, w.k0, Real.toNNReal_zero, h1]

/-- The step of the exterior driver of `U` from capacity `s` during `ρ`. -/
structure Gen (U : ℝ → ℝ) (s : ℝ) (ρ : ℝ≥0) : Prop where
  gen : diskGenerated (exteriorDriver U s) ρ
  chart : ∀ z ∈ closure D, cht γ (h.clk.symm s) (pt (radialInv (exteriorDriver U s) ρ z)) =
    cht γ (h.clk.symm (s + ρ)) (pt z)

theorem exists_angle : ∃ U : ℝ → ℝ, Continuous U ∧ ∀ t, cis (-U t) = h.phs (h.clk.symm t) := by
  obtain ⟨w, hw, -, hw2⟩ := N34_5Fin.exists_angle (ω := fun t => h.phs (h.clk.symm t))
    (h.phs_cont.comp h.clk.symm.continuous) fun a => by unfold phs; exact norm_cis _
  exact ⟨fun t => -w t, hw.neg, fun t => by rw [neg_neg]; exact hw2 t⟩

/-- **The local statement in the capacity clock.** -/
theorem local_gen {U : ℝ → ℝ} (hU : ∀ t, cis (-U t) = h.phs (h.clk.symm t)) (S : ℝ) : ∃ δ > 0,
    ∀ s ∈ Ioc (S - δ) S, (∀ ρ : ℝ≥0, s + ρ ≤ S + δ → h.Gen U s ρ) ∧
      ContinuousOn (radialTip (exteriorDriver U s)) {ρ : ℝ≥0 | s + ρ ≤ S + δ} := by
  obtain ⟨δ', hδ', H⟩ := h.win (h.clk.symm S)
  have hc : Tendsto h.clk.symm (𝓝 S) (𝓝 (h.clk.symm S)) := h.clk.symm.continuous.continuousAt
  obtain ⟨δ, hδ, hδ2⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (Metric.ball_mem_nhds _ hδ'))
  have near : ∀ t, |t - S| < δ → |h.clk.symm t - h.clk.symm S| < δ' := fun t ht => by
    have := hδ2 (y := t) (by rw [Real.dist_eq]; exact ht)
    rwa [Real.dist_eq] at this
  refine ⟨δ / 2, by linarith, fun s hs => ?_⟩
  set s₀ := h.clk.symm s with hs₀
  have n1 := abs_lt.1 (near s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  obtain ⟨W, k, w⟩ := H s₀ ⟨by linarith [n1.1], h.clk.symm.monotone hs.2⟩
  have main : ∀ ρ : ℝ≥0, s + ρ ≤ S + δ / 2 → h.clk.symm (s + ρ) ∈ Ico s₀ (h.clk.symm S + δ') ∧
      k (h.clk.symm (s + ρ)) = ρ := by
    intro ρ hρ
    have a1 : s₀ ≤ h.clk.symm (s + ρ) := h.clk.symm.monotone (le_add_of_nonneg_right ρ.2)
    have a2 : h.clk.symm (s + ρ) < h.clk.symm S + δ' := by
      have b1 := h.clk.symm.monotone hρ
      have b2 := abs_lt.1 (near (S + δ / 2) (abs_lt.2 ⟨by linarith, by linarith⟩))
      linarith [b2.2]
    refine ⟨⟨a1, a2⟩, ?_⟩
    have b3 := w.cap_eq h ⟨a1, a2.le⟩
    rw [h.clk_symm, hs₀, h.clk_symm] at b3
    linarith
  have same : ∀ ρ : ℝ≥0, s + ρ ≤ S + δ / 2 → ∀ u ≤ ρ, cis (W u) = cis (exteriorDriver U s u) := by
    intro ρ hρ u hu
    have hu' : s + u ≤ S + δ / 2 := le_trans (by gcongr) hρ
    obtain ⟨m1, m2⟩ := main u hu'
    have b1 := h.phs_eq w m1.1 m1.2
    rw [m2, Real.toNNReal_coe] at b1
    rw [b1, ← hU]; rfl
  have small : ∀ ρ : ℝ≥0, s + ρ ≤ S + δ / 2 → (ρ : ℝ) ≤ k (h.clk.symm S + δ') := fun ρ hρ => by
    obtain ⟨m1, m2⟩ := main ρ hρ
    have := (w.k_mem ⟨m1.1, m1.2.le⟩).2
    rwa [m2] at this
  refine ⟨fun ρ hρ => ⟨gen_congr (same ρ hρ) (w.gen ρ (small ρ hρ)), fun z hz => ?_⟩, ?_⟩
  · obtain ⟨m1, m2⟩ := main ρ hρ
    rw [← inv_congr' (same ρ hρ), w.cht_eq h ⟨m1.1, m1.2.le⟩, cmp_pt _ _ _ hz, m2, Real.toNNReal_coe]
  · exact (w.tc.mono fun ρ hρ => small ρ hρ).congr fun ρ hρ => (tip_congr' (same ρ hρ)).symm

end Fut

end IGBlueprint.Lib.N77_2Fin
