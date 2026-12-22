import IGBlueprint.Lib.N21_2FinKoebe
import IGBlueprint.Lib.N21_2FinWP
import IGBlueprint.Lib.N21_2FinPath
import IGBlueprint.Lib.N21_2FinGreen

/-! # Node 21.2: the exterior at different times

A compact set in the exterior stays there for a short time. The exterior at a later time is the
disk domain of the inward path. The tested exterior mean is continuous in time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N21_3 RadSew

variable {e : PlaneRay}

theorem pt_chart (he : e.generated) (s : ℝ) {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) :
    e.inv s (pt w) = pt (chart (e.inv s) w) := chart_spec (rd he s) hw

/-- **A compact subset of the exterior stays in the exterior for a short time.** -/
theorem exterior_open_right (he : e.generated) {K : Set ℂ} (hK : IsCompact K) {u : ℝ} (hu : K ⊆ e.exterior u) :
    ∃ u' > u, K ⊆ e.exterior u' := by
  have hf := rd he u
  -- a closed disk of radius less than one which contains the coordinates of `K`
  have hJ : IsCompact (e.jCoord u '' K) :=
    hK.image_of_continuousOn ((differentiableOn_jCoord hf).continuousOn.mono hu)
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ e.jCoord u '' K ⊆ closedBall 0 r := by
    rcases (e.jCoord u '' K).eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, one_pos, h ▸ empty_subset _⟩
    · obtain ⟨w, hw, hmax⟩ := hJ.exists_isMaxOn h continuous_norm.continuousOn
      refine ⟨‖w‖, norm_nonneg _, ?_, fun y hy => mem_closedBall_zero_iff.2 (hmax hy)⟩
      obtain ⟨z, hz, rfl⟩ := hw
      exact mem_ball_zero_iff.1 (jCoord_mem hf (hu hz)).1
  let C : Set Sph := e.inv u '' (pt '' closedBall (0 : ℂ) r)
  have hsub : pt '' closedBall (0 : ℂ) r ⊆ disc :=
    image_mono (closedBall_subset_ball hr1)
  have hcont : ContinuousOn (e.inv u) disc := hf.1.2.mono subset_closure
  have hcpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  have hC : IsCompact C := ((isCompact_closedBall 0 r).image hcpt).image_of_continuousOn (hcont.mono hsub)
  have hCc : IsPreconnected C :=
    ((convex_closedBall (0 : ℂ) r).isPreconnected.image pt hcpt.continuousOn).image _ (hcont.mono hsub)
  have hpole : pole ∈ C := ⟨pt 0, ⟨0, mem_closedBall_self hr0, rfl⟩, hf.2.1⟩
  have hKC : pt '' K ⊆ C := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨pt (e.jCoord u z), ⟨_, hr ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
    rw [pt_chart he u (jCoord_mem hf (hu hz)), chart_jCoord hf (hu hz)]
  have hCt : C ⊆ (pt '' e.trace u)ᶜ := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := hy
    exact connectedComponentIn_subset _ _ (hf.1.1.2.2.1.mapsTo (hsub hw))
  -- the ray stays away from `C` for a short time
  have hη : Continuous fun v => pt (e.η v) := hcpt.comp (N20_0.continuous_of_generated he).2
  have h1 : ∀ᶠ v in 𝓝 u, pt (e.η v) ∈ Cᶜ := hη.continuousAt.eventually
    (hC.isClosed.isOpen_compl.mem_nhds fun h => hCt h ⟨_, Or.inr ⟨u, mem_Iic.2 le_rfl, rfl⟩, rfl⟩)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨u + δ / 2, by linarith, fun z hz => ?_⟩
  refine hCc.subset_connectedComponentIn hpole ?_ (hKC ⟨z, hz, rfl⟩)
  rintro y hy ⟨x, hx, rfl⟩
  rcases hx with rfl | ⟨v, hv, rfl⟩
  · exact hCt hy ⟨_, mem_insert _ _, rfl⟩
  · rcases le_or_gt v u with h | h
    · exact hCt hy ⟨_, Or.inr ⟨v, h, rfl⟩, rfl⟩
    · refine h2 (y := v) ?_ hy
      have hv' : v ≤ u + δ / 2 := hv
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- A connected set which misses the trace and meets the exterior is contained in the exterior. -/
theorem exterior_connect {K : Set ℂ} (hK : IsPreconnected K) {t : ℝ} (hd : Disjoint K (e.trace t)) {z : ℂ}
    (hz : z ∈ K) (hzt : z ∈ e.exterior t) : K ⊆ e.exterior t := by
  have hc : IsPreconnected (pt '' K) := hK.image pt OnePoint.continuous_coe.continuousOn
  have h1 : pt '' K ⊆ (pt '' e.trace t)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact disjoint_left.1 hd hx (OnePoint.coe_injective hxy ▸ hy)
  have h2 := hc.subset_connectedComponentIn (mem_image_of_mem pt hz) h1
  have h3 : connectedComponentIn (pt '' e.trace t)ᶜ pole = connectedComponentIn (pt '' e.trace t)ᶜ (pt z) :=
    connectedComponentIn_eq hzt
  exact fun x hx => show pt x ∈ connectedComponentIn (pt '' e.trace t)ᶜ pole from h3 ▸ h2 ⟨x, hx, rfl⟩

/-- **The exterior at a later time is the disk domain of the inward path.** -/
theorem mem_dom_iff (he : e.generated) (s : ℝ) (t : ℝ≥0) {z : ℂ} (hz : z ∈ e.exterior s) :
    e.jCoord s z ∈ (e.inward s).dom t ↔ z ∈ e.exterior (s + t) := by
  have hW := contOn_inward he s t
  have hw := jCoord_mem (rd he s) hz
  constructor
  · intro h
    obtain ⟨y, hy, hyw⟩ := (RadGen.bijOn_radialInv hW).surjOn h
    have hy0 : y ∈ (puncDisc : Set ℂ) := ⟨hy, fun h0 => hw.2 (by
      rw [← hyw, show y = 0 from h0]; exact radialInv_zero hW)⟩
    have h1 := chart_step he s t hy0
    rw [show (e.inward s).inv t y = e.jCoord s z from hyw, chart_jCoord (rd he s) hz] at h1
    rw [← exterior_eq (rd he (s + t))]
    exact ⟨y, hy0, h1⟩
  · intro h
    rw [← jCoord_step he s t h]
    exact (RadGen.bijOn_radialInv hW).mapsTo (jCoord_mem (rd he (s + t)) h).1

theorem mem_residual (he : e.generated) (s : ℝ) (t : ℝ≥0) {z : ℂ} (hz : z ∈ e.exterior s)
    (h : z ∉ e.trace (s + t)) : e.jCoord s z ∈ (e.inward s).residual t := by
  have hw := jCoord_mem (rd he s) hz
  refine ⟨hw.1, fun h' => h ?_⟩
  rw [← chart_jCoord (rd he s) hz]
  exact (mem_trace_iff he s t hw).2 h'

/-- The tested exterior mean in the disk coordinate at an earlier time. -/
theorem mean_tested (he : e.generated) {p : Seed} (hq : 0 < p.q) (s : ℝ) (t : ℝ≥0) {m : ℤ}
    (hm : e.U s - fracTurn (e.U s) = 2 * π * m) {W : Window} (hW : points W ⊆ e.exterior (s + t)) {φ : Test W}
    {ψ : Test dWin} (hp : IsPush (e.jCoord s) W φ ψ) :
    (∫ z, e.extMean p (s + t) z * φ z) - m * p.r * mass φ =
      (∫ y, (e.inward s).survivorMean (e.initial p.ρ s) p.q p.b p.C t y * ψ y) + ∫ z, e.chartTerm p s z * φ z := by
  have hWs : points W ⊆ e.exterior s := hW.trans (exterior_anti e (by linarith [t.coe_nonneg]))
  have hcE := contOn_extMean he p hW
  have hcC := contOn_chartTerm he p hWs
  have h1 := integrable_window φ hcE
  have h2 := integrable_window φ hcC
  have hφ : Integrable fun z => φ z := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  rw [hp.integral (jd he hWs) (ji he hWs) (jm he hWs)]
  have h3 : ∀ z, (e.inward s).survivorMean (e.initial p.ρ s) p.q p.b p.C t (e.jCoord s z) * φ z =
      (e.extMean p (s + t) z * φ z - m * p.r * φ z) - e.chartTerm p s z * φ z := fun z => by
    by_cases hz : z ∈ points W
    · have := mean_step he hq s t hm (hW hz)
      rw [show (e.inward s).survivorMean (e.initial p.ρ s) p.q p.b p.C t (e.jCoord s z) =
        e.extMean p (s + t) z + m * -p.r - e.chartTerm p s z by linarith]
      ring
    · rw [show φ z = 0 from image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)]; ring
  have h4 : ∫ z, (e.inward s).survivorMean (e.initial p.ρ s) p.q p.b p.C t (e.jCoord s z) * φ z =
      ((∫ z, e.extMean p (s + t) z * φ z) - ∫ z, m * p.r * φ z) - ∫ z, e.chartTerm p s z * φ z := by
    have h5 : Integrable fun z => (m * p.r : ℝ) * φ z := hφ.const_mul _
    have h6 : Integrable fun z => e.extMean p (s + t) z * φ z - m * p.r * φ z := h1.sub h5
    rw [← integral_sub h1 h5, ← integral_sub h6 h2]
    exact integral_congr_ae (.of_forall h3)
  rw [h4, integral_const_mul, show mass φ = ∫ z, φ z from rfl]
  ring

theorem exists_int_turn (x : ℝ) : ∃ m : ℤ, x - fracTurn x = 2 * π * m := by
  have h : Complex.exp (x * Complex.I) = Complex.exp (fracTurn x * Complex.I) := by
    have h1 : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
    have h2 := Complex.norm_mul_exp_arg_mul_I (cis x)
    rw [h1, Complex.ofReal_one, one_mul] at h2
    exact h2.symm
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨m, ?_⟩
  have h2 := congrArg Complex.im hm
  simp at h2
  linarith

/-- **The tested exterior mean is continuous in time.** -/
theorem tested_cont (he : e.generated) (hX : Continuous e.X) {p : Seed} (hq : 0 < p.q) (s : ℝ) (T : ℝ≥0) {W : Window}
    (hW : points W ⊆ e.exterior (s + T)) (φ : Test W) :
    ContinuousOn (fun u : ℝ => ∫ z, e.extMean p u z * φ z) (Icc s (s + T)) := by
  have hWs : points W ⊆ e.exterior s := hW.trans (exterior_anti e (by linarith [T.coe_nonneg]))
  obtain ⟨ψ, hψ, hψs⟩ := exists_push (jd he hWs) (ji he hWs) (jm he hWs) φ
  obtain ⟨m, hm⟩ := exists_int_turn (e.U s)
  have hsup : tsupport (ψ : ℂ → ℝ) ⊆ (e.inward s).dom T := by
    refine hψs.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (mem_dom_iff he s T (hWs (φ.tsupport_subset hz))).2 (hW (φ.tsupport_subset hz))
  have hc : Continuous (e.inward s).W ∧ ∀ i, Continuous ((e.inward s).V i) := by
    refine ⟨cont_inward he s, fun i => ?_⟩
    by_cases hi : i = 0
    · have h : (e.inward s).V i = fun t : ℝ≥0 => (e.inward s).W t - e.X (s + t) := by
        funext t; subst hi; rfl
      rw [h]
      exact (cont_inward he s).sub (hX.comp (continuous_const.add NNReal.continuous_coe))
    · have h : (e.inward s).V i = fun _ => 0 := by
        funext t; exact ite_eq_right hi
      rw [h]; exact continuous_const
  have h1 := N21_1Sealed.survivorMean_tested_continuousOn (a := e.initial p.ρ s) (q := p.q) (b := p.b)
    (C := p.C) hc ψ hsup
  have h2 : ContinuousOn (fun u : ℝ => against ((e.inward s).survivorMean (e.initial p.ρ s) p.q p.b p.C (u - s).toNNReal) ψ
      + (∫ z, e.chartTerm p s z * φ z) + m * p.r * mass φ) (Icc s (s + T)) := by
    refine ((h1.comp (continuous_id.sub continuous_const).continuousOn fun u hu => ?_).add continuousOn_const).add
      continuousOn_const
    exact ⟨by simpa using hu.1, by simpa [add_comm] using hu.2⟩
  refine h2.congr fun u hu => ?_
  have h3 : s + ((u - s).toNNReal : ℝ) = u := by rw [Real.coe_toNNReal _ (by linarith [hu.1])]; ring
  have h4 := mean_tested he hq s (u - s).toNNReal hm (W := W) (by rw [h3]; exact hW.trans (exterior_anti e hu.2)) hψ
  rw [h3] at h4
  show _ = (∫ y, _ * ψ y) + _ + _
  linarith

end IGBlueprint.Lib.N21_2Fin
