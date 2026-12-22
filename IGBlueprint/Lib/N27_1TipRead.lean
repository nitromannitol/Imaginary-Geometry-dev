import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N21_2

/-! Node 27.1 (board draft, igc-c2): **the driver at a stop is a function of the path up to the
stop.** These are prefix versions of Lib `N24_5J`, which uses the whole path.

* `trace_congr`, `inv_congr`: the trace and the exterior map at `s` depend only on `η` on `Iic s`.
* `radialInv_eq`: the radial inverses of the inward chain from `s` agree up to time `t` when
  `s + t ≤ T` and the paths agree on `Iic T`. This uses the `step` clause.
* `cis_eq_of_radialInv`: the radial Loewner field at time `0` determines `cis (-W 0)`. Lib
  `N24_5.cis_eq_of_radialInv` does this at time `1`; here any positive time works.
* `cis_U_eq_of_le`: `cis (U s)` agrees for `s ≤ T`. For `s < T` this is the field at time `0` of
  the inward chain from `s`; at `s = T` it follows by continuity.
* `U_eq_of_prefix`: for normalized rays and `0 ≤ T`, `U` agrees on `Iic T`, by uniqueness of
  continuous lifts (Lib `N24_5.eq_of_cis_comp`).
* `lifted_w_eq`: so the tip angle `(e.lifted ρ s).w = -U s` of the lifted opening at a stop
  `s ≥ 0` is a function of the path up to `s`.

This is the tip half of the (G2-class) stop-data interface (DIGEST, open item 1). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace TipRead

theorem trace_congr {e e' : PlaneRay} {s : ℝ} (h : EqOn e.η e'.η (Iic s)) :
    e.trace s = e'.trace s := by
  unfold PlaneRay.trace
  rw [h.image_eq]

theorem inv_congr {e e' : PlaneRay} {s : ℝ} (h : EqOn e.η e'.η (Iic s)) : e.inv s = e'.inv s := by
  unfold PlaneRay.inv
  rw [trace_congr h]

/-- The radial maps of the inward chains agree while the paths agree. -/
theorem radialInv_eq {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) {T : ℝ}
    (h : EqOn e.η e'.η (Iic T)) (s : ℝ) (t : ℝ≥0) (hst : s + t ≤ T) {z : ℂ} (hz : z ∈ D) :
    radialInv (e.inward s).W t z = radialInv (e'.inward s).W t z := by
  have h1 := (N24_5.step_of_generated hg s t).2.2 z (subset_closure hz)
  have h2 := (N24_5.step_of_generated hg' s t).2.2 z (subset_closure hz)
  have hd1 := (N24_5.step_of_generated hg s t).1
  have hd2 := (N24_5.step_of_generated hg' s t).1
  have hs : s ≤ T := le_trans (le_add_of_nonneg_right t.2) hst
  have hA : EqOn e.η e'.η (Iic s) := h.mono (Iic_subset_Iic.2 hs)
  have hB : EqOn e.η e'.η (Iic (s + t)) := h.mono (Iic_subset_Iic.2 hst)
  rw [inv_congr hA, inv_congr hB] at h1
  have hinj : InjOn (e'.inv s) disc := (N24_5Scale.inv_spec hg' s).1.1.1.2.2.1.injOn
  have hm1 : radialInv (e.inward s).W t z ∈ D :=
    N24_5.mem_D_of_radialDomain (hd1.2.2.1.mapsTo hz)
  have hm2 : radialInv (e'.inward s).W t z ∈ D :=
    N24_5.mem_D_of_radialDomain (hd2.2.2.1.mapsTo hz)
  have := hinj (mem_image_of_mem pt hm1) (mem_image_of_mem pt hm2) (h1.symm.trans h2)
  exact OnePoint.coe_injective this

/-- **The radial Loewner field at time `0` determines `cis (-W 0)`**, from the radial inverses up
to any positive time. -/
theorem cis_eq_of_radialInv {W W' : Angle} {τ : ℝ≥0} (hτ : 0 < τ)
    (hW : ∀ t ≤ τ, diskGenerated W t) (hW' : ∀ t ≤ τ, diskGenerated W' t)
    (h : ∀ t ≤ τ, EqOn (radialInv W t) (radialInv W' t) D) :
    cis (-W 0) = cis (-W' 0) := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ radialDomain W τ, z ≠ 0 := by
    have hinj := (hW τ le_rfl).2.2.1.injOn
    have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
    have h2 : (1/2 : ℂ) ∈ D := by
      show (1/2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
      rw [Metric.mem_ball, dist_zero_right]; norm_num
    by_cases hc : radialInv W τ 0 = 0
    · refine ⟨radialInv W τ (1/2), (hW τ le_rfl).2.2.1.mapsTo h2, fun h' => ?_⟩
      have := hinj h2 h0 (h'.trans hc.symm)
      norm_num at this
    · exact ⟨radialInv W τ 0, (hW τ le_rfl).2.2.1.mapsTo h0, hc⟩
  obtain ⟨y, hy⟩ := hz
  have hz' := (N24_5.radialMap_eq_of_inv (hW τ le_rfl) (hW' τ le_rfl) (h τ le_rfl) ⟨y, hy⟩).1
  obtain ⟨y', hy'⟩ := hz'
  -- the two solutions agree on `[0,τ]`
  have hyy : EqOn y y' (Icc 0 (τ : ℝ)) := by
    intro u hu
    set t : ℝ≥0 := ⟨u, hu.1⟩
    have ht : t ≤ τ := by
      show u ≤ (τ : ℝ)
      exact hu.2
    have h1 := N21_3.radialMap_eq_of_le hy ht
    have h2 := N21_3.radialMap_eq_of_le hy' ht
    have hd := (N24_5.radialMap_eq_of_inv (hW t ht) (hW' t ht) (h t ht)
      ⟨y, N21_3.diskSol_restrict hy ht⟩).2
    rw [h1, h2] at hd
    exact hd
  have hmem : (0 : ℝ) ∈ Icc 0 (τ : ℝ) := ⟨le_rfl, τ.2⟩
  have d1 := hy.2.2 0 hmem
  have d2 := (hy'.2.2 0 hmem).congr hyy (hyy hmem)
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 (τ : ℝ)) 0 :=
    uniqueDiffOn_Icc (NNReal.coe_pos.2 hτ) 0 hmem
  have heq := huniq.eq_deriv _ d1 d2
  rw [← hyy hmem, hy.1, Real.toNNReal_zero] at heq
  have hq := mul_left_cancel₀ hz0 heq
  have hzD : ‖z‖ < 1 := by
    have : z ∈ Metric.ball (0 : ℂ) 1 := N24_5.mem_D_of_radialDomain (W := W) (t := τ) ⟨y, hy⟩
    rwa [Metric.mem_ball, dist_zero_right] at this
  have hc1 : ‖z * cis (-W 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hzD
  have hc2 : ‖z * cis (-W' 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hzD
  exact mul_left_cancel₀ hz0
    (N24_5.radQ_inj (N24_5.ne_one_of_mem_D hc1) (N24_5.ne_one_of_mem_D hc2) hq)

/-- `cis U` agrees strictly before the end of the common prefix. -/
theorem cis_U_eq_of_lt {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) {T : ℝ}
    (h : EqOn e.η e'.η (Iic T)) {s : ℝ} (hs : s < T) : cis (e.U s) = cis (e'.U s) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0, (τ : ℝ) = T - s :=
    ⟨(T - s).toNNReal, Real.coe_toNNReal _ (by linarith)⟩
  have hτ0 : 0 < τ := by
    rw [← NNReal.coe_pos, hτ]
    linarith
  have := cis_eq_of_radialInv (W := (e.inward s).W) (W' := (e'.inward s).W) hτ0
    (fun t _ => (N24_5.step_of_generated hg s t).1)
    (fun t _ => (N24_5.step_of_generated hg' s t).1)
    (fun t ht z hz => radialInv_eq hg hg' h s t (by
      have h' : (t : ℝ) ≤ (τ : ℝ) := NNReal.coe_le_coe.2 ht
      linarith) hz)
  rwa [N24_5.inward_W_zero, N24_5.inward_W_zero, N24_5.cis_neg_w, N24_5.cis_neg_w] at this

/-- **`cis U` agrees on the common prefix**, its end included. -/
theorem cis_U_eq_of_le {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) {T : ℝ}
    (h : EqOn e.η e'.η (Iic T)) {s : ℝ} (hs : s ≤ T) : cis (e.U s) = cis (e'.U s) := by
  rcases hs.lt_or_eq with hlt | heq
  · exact cis_U_eq_of_lt hg hg' h hlt
  · subst heq
    have hc : Continuous fun u => cis (e.U u) :=
      N21_2.continuous_cis.comp (N24_5.continuous_U_of_generated hg)
    have hc' : Continuous fun u => cis (e'.U u) :=
      N21_2.continuous_cis.comp (N24_5.continuous_U_of_generated hg')
    have h1 : Tendsto (fun u => cis (e.U u)) (𝓝[<] s) (𝓝 (cis (e.U s))) :=
      (hc.tendsto s).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun u => cis (e'.U u)) (𝓝[<] s) (𝓝 (cis (e'.U s))) :=
      (hc'.tendsto s).mono_left nhdsWithin_le_nhds
    have hev : (fun u => cis (e.U u)) =ᶠ[𝓝[<] s] fun u => cis (e'.U u) :=
      eventually_nhdsWithin_of_forall fun u hu => cis_U_eq_of_lt hg hg' h hu
    exact tendsto_nhds_unique (h1.congr' hev) h2

/-- **The driver agrees on the common prefix** for normalized rays, when the prefix reaches the
normalization time `0`. -/
theorem U_eq_of_prefix {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (hn : e.normalized) (hn' : e'.normalized) {T : ℝ} (hT : 0 ≤ T) (h : EqOn e.η e'.η (Iic T)) :
    EqOn e.U e'.U (Iic T) := by
  have hU := N24_5.continuous_U_of_generated hg
  have hU' := N24_5.continuous_U_of_generated hg'
  have hf : Continuous fun u => e.U (min u T) := hU.comp (continuous_id.min continuous_const)
  have hf' : Continuous fun u => e'.U (min u T) := hU'.comp (continuous_id.min continuous_const)
  have hc : ∀ u, cis (e.U (min u T)) = cis (e'.U (min u T)) := fun u =>
    cis_U_eq_of_le hg hg' h (min_le_right u T)
  have h0 : e.U (min 0 T) = e'.U (min 0 T) := by
    rw [min_eq_left hT]
    have e0 : e.U 0 = fracTurn (e.U 0) := hn
    have e0' : e'.U 0 = fracTurn (e'.U 0) := hn'
    rw [e0, e0']
    exact N24_5Scale.fracTurn_congr (cis_U_eq_of_le hg hg' h hT)
  have hfg := N24_5.eq_of_cis_comp hf hf' hc h0
  intro u hu
  have := congrFun hfg u
  simp only [min_eq_left (show u ≤ T from hu)] at this
  exact this

/-- **The tip angle of the lifted opening at a stop `s ≥ 0` is a function of the path up to `s`.** -/
theorem lifted_w_eq {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (hn : e.normalized) (hn' : e'.normalized) {s : ℝ} (hs : 0 ≤ s) (h : EqOn e.η e'.η (Iic s))
    (ρ : ℝ) : (e.lifted ρ s).w = (e'.lifted ρ s).w := by
  show -e.U s = -e'.U s
  rw [U_eq_of_prefix hg hg' hn hn' hs h (mem_Iic.2 le_rfl)]

/-- The opening map's pole factor `cis (lifted w)` needs only `cis U`, at any stop. -/
theorem cis_lifted_w_eq {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) {s : ℝ}
    (h : EqOn e.η e'.η (Iic s)) (ρ : ℝ) : cis (e.lifted ρ s).w = cis (e'.lifted ρ s).w := by
  show cis (-e.U s) = cis (-e'.U s)
  have hc := cis_U_eq_of_le hg hg' h (le_refl s)
  unfold cis at hc ⊢
  rw [Complex.ofReal_neg, Complex.ofReal_neg, neg_mul, neg_mul, Complex.exp_neg, Complex.exp_neg, hc]

end TipRead

end IGBlueprint.Lib.N27_1
