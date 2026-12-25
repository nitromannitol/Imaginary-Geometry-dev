import IGBlueprint.Lib.N53_1FinCRaw
import IGBlueprint.Lib.N37_4FinPck
import MoT.S12R4C

/-!
# 12-R4, part D: the whole-plane ray

* `ae_windows`: almost surely, for all rational cuts `s` and all short rational `T`: if the gap stays positive on `[s, s + T]`, the
  evolution after `s` is `DGood` up to `T`;
* `covered_ray`: then the ray is covered, because each point is first visited at a time with positive gap (8c).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real

namespace MoT.S12R4

/-- The reciprocal word, with the mark moved by a turn, is the word with one mark. -/
theorem recip_map (q ρ μ w v : ℝ) (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    (radial q μ (CircleWord.reciprocal w v ρ)).map (N20_1R.Sh (2 * π)) = OneRadial q ρ μ w (v + 2 * π - w) := by
  set x := v + 2 * π - w with hxdef
  have hone : CircleWord.one w (w + x) ρ = N20_1R.a1 w (v + 2 * π) ρ 0 := by
    show (⟨w, [(w + x, ρ, 0)]⟩ : CircleWord) = ⟨w, [(v + 2 * π, ρ, 0)]⟩
    rw [show w + x = v + 2 * π by rw [hxdef]; ring]
  have hrec : CircleWord.reciprocal w v ρ = N20_1R.a1 w v ρ 1 := rfl
  have h1 : RadialLaw q μ (N20_1R.a1 w (v - -(2 * π)) ρ 0) (OneRadial q ρ μ w x) := by
    rw [sub_neg_eq_add, ← hone]; exact OneUnique.radialLaw_radial hρ hx
  have h2 := N20_1R.radialLaw_shift (k := 1) (k' := 0) (by push_cast; ring) h1
  have hR : RadialLaw q μ (N20_1R.a1 w v ρ 1) (radial q μ (CircleWord.reciprocal w v ρ)) := by
    rw [hrec]; exact Classical.epsilon_spec ⟨_, h2⟩
  have h3 := N20_1R.radialLaw_shift (c := 2 * π) (k := 0) (k' := 1) (v := v + 2 * π) (by push_cast; ring)
    (show RadialLaw q μ (N20_1R.a1 w (v + 2 * π - 2 * π) ρ 1) _ by rw [add_sub_cancel_right]; exact hR)
  rw [← hone] at h3
  exact OneUnique.radialLaw_unique hρ hx h3 (OneUnique.radialLaw_radial hρ hx)

/-- The bad event of one window: positive gap at the rational times, and the driver in the null set. -/
def badWin (T : ℚ) (δ : ℝ) (N : Set C(ℝ≥0, ℝ)) : Set Radial :=
  RadTransfer.Cont ∩ ((⋂ t : ℚ, ⋂ (_ : (t : ℝ) ∈ Ioo (0 : ℝ) T),
    {r : Radial | r.V 0 (t : ℝ).toNNReal + 2 * π - r.W (t : ℝ).toNNReal ∈ Icc δ (2 * π - δ)}) ∩
    {r | N20_1T.toC (stp (T : ℝ).toNNReal r.W) ∈ N})

theorem measurableSet_badWin (T : ℚ) (δ : ℝ) {N : Set C(ℝ≥0, ℝ)} (hN : MeasurableSet N) : MeasurableSet (badWin T δ N) := by
  refine RadTransfer.measurableSet_cont.inter ((MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_).inter ?_)
  · exact (((RadTransfer.measurable_V 0 _).add_const _).sub (RadTransfer.measurable_W _)) measurableSet_Icc
  · exact (N20_1T.measurable_toC.comp ((measurable_stp _).comp N20_1R.measurable_W)) hN

/-- The bad event is null for every starting word. -/
theorem badWin_null {k ρ μ : ℝ} (hk : 0 < k) (hρ : -2 < ρ) {T : ℚ} (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π)
    {N : Set C(ℝ≥0, ℝ)}
    (hN : ∀ ν : Measure QuantumZipper.RS.CPath, IsBrownianReal QuantumZipper.RS.canonBM ν →
      ∀ᵐ f ∂ν, N20_1T.toC (stp (T : ℝ).toNNReal fun t => √k * QuantumZipper.RS.canonBM t f) ∉ N)
    {w v : ℝ} (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    radial k μ (CircleWord.reciprocal w v ρ) (badWin T δ N) = 0 := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have h1 := ae_ac (μ := μ) (w := w) hk hρ hx (T : ℝ).toNNReal hN hδ hδ'
  rw [← recip_map k ρ μ w v hρ hx] at h1
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_of_ae_map (N20_1R.measurable_Sh _).aemeasurable h1] with r hr hbad
  obtain ⟨hc, hg, hrN⟩ := hbad
  refine hr (fun t ht => ?_) hrN
  have e : (N20_1R.Sh (2 * π) r).oneGap t = r.V 0 t + 2 * π - r.W t := by simp [Radial.oneGap, N20_1R.Sh]
  rw [e]
  set f : ℝ → ℝ := fun s => r.V 0 s.toNNReal + 2 * π - r.W s.toNNReal with hf
  have hfc : Continuous f := (((hc.2 0).comp continuous_real_toNNReal).add continuous_const).sub (hc.1.comp continuous_real_toNNReal)
  have h2 : Ioo (0 : ℝ) T ⊆ closure (Ioo (0 : ℝ) T ∩ range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
  have h3 : Icc (0 : ℝ) T ⊆ f ⁻¹' Icc δ (2 * π - δ) := by
    rw [← closure_Ioo hT0.ne]
    refine (closure_minimal h2 isClosed_closure).trans ((isClosed_Icc.preimage hfc).closure_subset_iff.2 ?_)
    rintro _ ⟨hs, s, rfl⟩
    exact mem_iInter₂.1 hg s hs
  have h4 := h3 ⟨t.coe_nonneg, by
    have := NNReal.coe_le_coe.2 ht
    rwa [Real.coe_toNNReal _ hT0.le] at this⟩
  simpa [hf] using h4

/-- **All windows at once.** -/
theorem ae_windows {k ρ μ : ℝ} (hk : flowing k) (hρ : -2 < ρ) {P : Measure PlaneRay} (hP : PlaneLaw k ρ μ P) :
    ∀ᵐ a ∂P, ∀ (s T : ℚ) (n : ℕ), 0 < T → (T : ℝ) ≤ π / 16 →
      (∀ t ∈ Icc (0 : ℝ) T, a.X (s + t) ∈ Icc (1 / ((n : ℝ) + 1)) (2 * π - 1 / ((n : ℝ) + 1))) →
      (∀ r ∈ Icc (0 : ℝ) T, |(a.inward (s : ℝ)).W r.toNNReal - (a.inward (s : ℝ)).W 0| < π / 8) →
      DGood (fun t => (a.inward (s : ℝ)).W t - (a.inward (s : ℝ)).W 0) T := by
  obtain ⟨-, hgen, hall⟩ := hP
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun T => ae_all_iff.2 fun n => ?_
  by_cases hT : 0 < T
  swap
  · exact ae_of_all _ fun _ h => absurd h hT
  by_cases hT2 : (T : ℝ) ≤ π / 16
  swap
  · exact ae_of_all _ fun _ _ h => absurd h hT2
  obtain ⟨N, hNm, hN, hNg⟩ := exists_null hk hT hT2
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ' : δ ≤ π := by
    have h1 : δ ≤ 1 := by rw [hδdef, div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [Real.pi_gt_three]
  obtain ⟨-, -, hR⟩ := hall (s : ℝ)
  obtain ⟨-, -, -, -, hK⟩ := hR
  have hnull : P {a | a.inward (s : ℝ) ∈ badWin T δ N} = 0 := by
    have he : {a : PlaneRay | a.inward (s : ℝ) ∈ badWin T δ N} =
        {a | a.record ρ (s : ℝ) ∈ univ ∧ a.inward (s : ℝ) ∈ badWin T δ N} := by ext a; simp
    rw [he]
    refine (hK univ _ MeasurableSet.univ (measurableSet_badWin T δ hNm)).trans ?_
    rw [preimage_univ, Measure.restrict_univ, lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    filter_upwards [hgen] with a ha
    obtain ⟨-, -, -, hs⟩ := ha.1 (s : ℝ)
    have hX := (hs (s : ℝ) le_rfl).1
    have hx : a.v (s : ℝ) + 2 * π - a.w (s : ℝ) ∈ Icc 0 (2 * π) := by
      unfold PlaneRay.v
      unfold fullTurn at hX
      constructor <;> linarith [hX.1, hX.2]
    exact badWin_null hk.1 hρ hT hδ hδ' hN hx
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull, hgen] with a ha hg _ _ hgap hcl
  obtain ⟨hWc, -, -⟩ := N29_1.inward_good_at hg.1 (s : ℝ)
  refine hNg _ hWc (fun hmem => ha ⟨⟨hWc, fun i => ?_⟩, mem_iInter₂.2 fun t ht => ?_, hmem⟩) hcl
  · show Continuous fun t : ℝ≥0 => if i = 0 then (a.inward (s : ℝ)).W t - a.X (s + t) else 0
    split_ifs
    · exact hWc.sub (hg.2.1.comp (continuous_const.add NNReal.continuous_coe))
    · exact continuous_const
  · have h1 := hgap t ⟨ht.1.le, ht.2.le⟩
    show (if (0 : ℕ) = 0 then (a.inward (s : ℝ)).W (t : ℝ).toNNReal - a.X (s + ((t : ℝ).toNNReal : ℝ)) else 0) + 2 * π -
      (a.inward (s : ℝ)).W (t : ℝ).toNNReal ∈ Icc δ (2 * π - δ)
    rw [ite_eq_left rfl, Real.coe_toNNReal _ ht.1.le]
    constructor <;> linarith [h1.1, h1.2]

/-- **One window in the plane.** -/
theorem covered_window {e : PlaneRay} (hg : e.generated) {s T : ℝ}
    (h : DGood (fun t => (e.inward s).W t - (e.inward s).W 0) T) : Covered (e.η '' Ioc s (s + T)) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨hWc, hv, hl⟩ := N29_1.inward_good_at hg s
  set W := (e.inward s).W with hW
  set c := W 0 with hc
  have hWc' : Continuous fun t => W t - c := hWc.sub continuous_const
  have he : (fun t => c + (W t - c)) = W := by funext t; ring
  have hrot : ∀ t : ℝ≥0, (t : ℝ) ≤ T → radialTip W t = cis c * radialTip (fun t => W t - c) t := fun t ht => by
    have h4 : diskGenerated W t := hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top)
    have h5 := N20_1.radialTip_rotate hWc' (h1 t ht) c (by rw [he]; exact h4)
    rwa [he] at h5
  obtain ⟨⟨⟨-, -, hbij, -, hdiff⟩, -⟩, hpole, -⟩ := (N24_5Ray.atTip_of_generated hg s).1
  set f := e.inv s with hf
  have hcn : ‖cis c‖ = 1 := IGBlueprint.Lib.norm_cis c
  have hD : ∀ z ∈ D, cis c * z ∈ D := fun z hz => by
    rw [D, mem_ball_zero_iff] at *
    rwa [norm_mul, hcn, one_mul]
  have hnp : ∀ z ∈ D, z ≠ 0 → f (pt (cis c * z)) ≠ pole := fun z hz h0 h4 => by
    have h5 := hbij.injOn ⟨_, hD z hz, rfl⟩ ⟨0, Metric.mem_ball_self one_pos, rfl⟩ (h4.trans hpole.symm)
    exact mul_ne_zero (SW.cis_ne_zero c) h0 (OnePoint.coe_injective h5)
  have hval : ∀ {x y : Sph}, x ≠ pole → y ≠ pole → value x = value y → x = y := by
    intro x y hx hy hxy
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe x =>
      induction y using OnePoint.rec with
      | infty => exact absurd rfl hy
      | coe y => exact congrArg _ (show x = y from hxy)
  have htip : ∀ t : ℝ≥0, (t : ℝ) ≤ T → f (pt (cis c * radialTip (fun t => W t - c) t)) = pt (e.η (s + t)) := fun t ht => by
    rw [← hrot t ht]
    exact ((hg (s + t)).2.2.2 s (by linarith [t.coe_nonneg])).2.2.2 t le_rfl |>.2.1
  have hO : IsOpen (D \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
  refine (h3.image hO ?_ (G := fun z => localCoord f (cis c * z)) ?_ ?_).mono ?_
  · rintro _ ⟨t, ⟨ht0, ht⟩, rfl⟩
    refine ⟨h2 t ht0 ht, fun h4 => ?_⟩
    have h5 := htip t ht
    rw [mem_singleton_iff.1 h4, mul_zero, hpole] at h5
    exact OnePoint.infty_ne_coe _ h5
  · intro z hz
    exact ((hdiff _ ⟨_, hD z hz.1, rfl⟩ (hnp z hz.1 hz.2)).comp z
      ((differentiableAt_const _).mul differentiableAt_id)).differentiableWithinAt
  · intro z hz z' hz' hzz
    have h5 := hbij.injOn ⟨_, hD z hz.1, rfl⟩ ⟨_, hD z' hz'.1, rfl⟩ (hval (hnp z hz.1 hz.2) (hnp z' hz'.1 hz'.2) hzz)
    exact mul_left_cancel₀ (SW.cis_ne_zero c) (OnePoint.coe_injective h5)
  · rintro _ ⟨u, hu, rfl⟩
    have h4 : ((u - s).toNNReal : ℝ) = u - s := Real.coe_toNNReal _ (by linarith [hu.1])
    refine ⟨_, ⟨(u - s).toNNReal, ⟨Real.toNNReal_pos.2 (by linarith [hu.1]), by rw [h4]; linarith [hu.2]⟩, rfl⟩, ?_⟩
    show value (f (pt _)) = _
    rw [htip _ (by rw [h4]; linarith [hu.2]), h4, add_sub_cancel]
    rfl

/-- **The first visit has positive gap.** -/
theorem exists_first {e : PlaneRay} (h : N37_4Fin.Ln e) (t : ℝ) : ∃ t₀, e.η t₀ = e.η t ∧ e.X t₀ ∈ Ioo 0 (2 * π) := by
  have hηc := N24_5.continuous_η_of_generated h.fine.gen
  obtain ⟨m, hm, hmin⟩ := N29_6Fin.exists_early h.fine.good (le_refl t)
  have hK : IsCompact (Icc m t ∩ {u | e.η u = e.η t}) := isCompact_Icc.inter_right (isClosed_eq hηc continuous_const)
  obtain ⟨t₀, ⟨-, ht₀⟩, hle⟩ := hK.exists_isLeast ⟨t, ⟨hm, le_rfl⟩, rfl⟩
  have hX : e.X t₀ ∈ Icc 0 (2 * π) := ((h.fine.gen t₀).2.2.2 t₀ le_rfl).1
  have hno : ¬ (e.X t₀ = 0 ∨ e.X t₀ = 2 * π) := fun hc => by
    obtain ⟨u, hu, hue⟩ := N29_6Fin.repeat_of_collision h.fine.good hc
    have h1 : e.η u = e.η t := hue.trans ht₀
    have h2 : u ≤ t := by
      by_contra h3
      exact absurd (hle ⟨⟨hm, le_rfl⟩, rfl⟩) (not_le.2 ((not_le.1 h3).trans hu))
    exact absurd (hle ⟨⟨hmin u t ⟨le_rfl, le_rfl⟩ h1, h2⟩, h1⟩) (not_le.2 hu)
  push Not at hno
  exact ⟨t₀, ht₀, hX.1.lt_of_ne' hno.1, hX.2.lt_of_ne hno.2⟩

/-- **The ray is covered.** -/
theorem covered_ray {e : PlaneRay} (h : N37_4Fin.Ln e) (hXc : Continuous e.X)
    (hw : ∀ (s T : ℚ) (n : ℕ), 0 < T → (T : ℝ) ≤ π / 16 →
      (∀ t ∈ Icc (0 : ℝ) T, e.X (s + t) ∈ Icc (1 / ((n : ℝ) + 1)) (2 * π - 1 / ((n : ℝ) + 1))) →
      (∀ r ∈ Icc (0 : ℝ) T, |(e.inward (s : ℝ)).W r.toNNReal - (e.inward (s : ℝ)).W 0| < π / 8) →
      DGood (fun t => (e.inward (s : ℝ)).W t - (e.inward (s : ℝ)).W 0) T) : Covered (range e.η) := by
  classical
  have hUc := N24_5.continuous_U_of_generated h.fine.gen
  have hcov : ∀ i : ℚ × ℚ, Covered (if Covered (e.η '' Ioc (i.1 : ℝ) (i.1 + i.2)) then e.η '' Ioc (i.1 : ℝ) (i.1 + i.2) else ∅) :=
    fun i => by split_ifs with h1; exacts [h1, Covered.empty]
  refine (Covered.iUnion hcov).mono ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨t₀, ht₀, hX⟩ := exists_first h t
  rw [← ht₀]
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (e.X t₀) (2 * π - e.X t₀) from lt_min hX.1 (by linarith [hX.2]))
  have hn1 := hn.trans_le (min_le_left _ _)
  have hn2 := hn.trans_le (min_le_right _ _)
  have hnear : ∀ᶠ u in 𝓝 t₀, e.X u ∈ Icc (1 / ((n : ℝ) + 1)) (2 * π - 1 / ((n : ℝ) + 1)) ∧ |e.U u - e.U t₀| < π / 16 := by
    refine (hXc.continuousAt.eventually (Icc_mem_nhds hn1 (by linarith))).and ?_
    exact (hUc.continuousAt.eventually (Metric.ball_mem_nhds _ (show 0 < π / 16 by positivity)))
  obtain ⟨ε, hε, hεu⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨T, hT0, hT⟩ := exists_rat_btwn (show (0 : ℝ) < min ε (π / 16) by positivity)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show t₀ - T < t₀ by linarith)
  have hin : ∀ r ∈ Icc (0 : ℝ) T, dist (s + r) t₀ < ε := fun r hr => by
    rw [Real.dist_eq, abs_lt]
    have := hT.trans_le (min_le_left _ _)
    constructor <;> linarith [hr.1, hr.2]
  have hC := covered_window h.fine.gen (hw s T n (by exact_mod_cast hT0) (hT.le.trans (min_le_right _ _))
    (fun r hr => (hεu (hin r hr)).1) (fun r hr => by
      have h1 := (hεu (hin r hr)).2
      have h2 := (hεu (hin 0 ⟨le_rfl, hT0.le⟩)).2
      rw [add_zero] at h2
      show |(e.w s - (e.U (s + (r.toNNReal : ℝ)) - e.U s)) - (e.w s - (e.U (s + ((0 : ℝ≥0) : ℝ)) - e.U s))| < π / 8
      rw [Real.coe_toNNReal _ hr.1, NNReal.coe_zero, add_zero,
        show (e.w s - (e.U (s + r) - e.U s)) - (e.w s - (e.U s - e.U s)) = (e.U s - e.U t₀) - (e.U (s + r) - e.U t₀) by ring]
      exact (abs_sub _ _).trans_lt (by linarith)))
  refine mem_iUnion.2 ⟨(s, T), ?_⟩
  rw [ite_eq_left hC]
  exact ⟨t₀, ⟨hs2, by linarith⟩, rfl⟩

/-- The ray tends to infinity. -/
theorem tendsto_ray {e : PlaneRay} (h : N37_4Fin.Ln e) : Tendsto e.η atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine (Real.tendsto_exp_atTop.comp h.fine.line.hi).congr fun t => ?_
  rw [← h.fine.exp t, Complex.norm_exp]; rfl

/-- The trace of the path of a transient ray. -/
theorem finiteTrace_subset {e : PlaneRay} (h : N37_4Fin.Ln e) : e.path.finiteTrace \ {0} ⊆ range e.η := by
  have ht := tendsto_ray h
  have hc := N24_5.continuous_pathF (N24_5.mem_regSet h.fine.gen ht)
  rintro z ⟨hz, h0⟩
  have h1 : pt z ∈ (Curve.ofFun (N24_5.pathF e)).trace := hz
  rw [N53_1Fin.ofFun_trace hc.continuousOn] at h1
  obtain ⟨u, -, hu⟩ := h1
  unfold N24_5.pathF at hu
  split_ifs at hu with h2 h3
  · exact absurd (OnePoint.coe_injective hu).symm h0
  · exact ⟨_, OnePoint.coe_injective hu⟩
  · exact absurd hu (OnePoint.infty_ne_coe z)

end MoT.S12R4
