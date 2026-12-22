import IGBlueprint.Lib.N7_3FinRegion
import IGBlueprint.Lib.N7_3FinEnd
import IGBlueprint.Lib.N7_3FinLand
import IGBlueprint.Lib.N4_1DiffMean
import IGBlueprint.Lib.N4_5MeanObserveCorrect
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N5_3FinField
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N37_3Active

/-!
# Node 7.3: the mean at a finite lifetime

Up to and including a finite lifetime the stage mean is jointly continuous in the time and the point
on the remaining domain. Hence the remaining domain is a region in the sense of `EndMean`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open IGBlueprint.Lib.N6_4Fin (Al img posL posR Lands Cut dom)
open QuantumZipper (fwdHull fwdMap fwdMapInv IsForwardSol logDerivFwd)
open InteractingSLE.Coupling (meanCan)
open InteractingSLE.ZhanGT4 (aliveRad)

theorem contOn_flow {W : ℝ → ℝ} (hW : Continuous W) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun q : ℝ × ℂ => fwdMap W q.1 q.2) (Icc 0 T ×ˢ dom W T) ∧
      ContinuousOn (fun q : ℝ × ℂ => logDerivFwd W q.1 q.2) (Icc 0 T ×ˢ dom W T) := by
  have key : ∀ q ∈ Icc 0 T ×ˢ dom W T, ∃ B ∈ 𝓝 q.2,
      ContinuousWithinAt (fun q : ℝ × ℂ => fwdMap W q.1 q.2) (Icc 0 T ×ˢ B) q ∧
      ContinuousWithinAt (fun q : ℝ × ℂ => logDerivFwd W q.1 q.2) (Icc 0 T ×ˢ B) q := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    obtain ⟨u, hu⟩ := InteractingSLE.Ito.exists_isForwardSol_of_mem hT hz
    obtain ⟨δ, hδ, hlow, hzz⟩ := InteractingSLE.ZhanGT4.exists_aliveDisc_self hu hT
    exact ⟨_, isOpen_ball.mem_nhds hzz,
      InteractingSLE.ZhanGT4.continuousOn_fwdMap_aliveDisc hW hu hδ hlow (t, z) ⟨ht, hzz⟩,
      InteractingSLE.ZhanGT4.continuousOn_logDerivFwd_aliveDisc hW hu hδ hlow (t, z) ⟨ht, hzz⟩⟩
  have hmem : ∀ q ∈ Icc 0 T ×ˢ dom W T, ∀ B ∈ 𝓝 q.2,
      Icc 0 T ×ˢ B ∈ 𝓝[Icc 0 T ×ˢ dom W T] q := fun q _ B hB => by
    have h1 : univ ×ˢ B ∈ 𝓝 q := by
      rw [nhds_prod_eq]
      exact prod_mem_prod univ_mem hB
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with p hp hp'
    exact ⟨hp.1, hp'.2⟩
  constructor
  · intro q hq
    obtain ⟨B, hB, h1, -⟩ := key q hq
    exact h1.mono_of_mem_nhdsWithin (hmem q hq B hB)
  · intro q hq
    obtain ⟨B, hB, -, h1⟩ := key q hq
    exact h1.mono_of_mem_nhdsWithin (hmem q hq B hB)

variable {k : ℝ} {w : Word} {a : Stage} {T : ℝ≥0}

/-- The marks stay on their sides up to the lifetime. -/
theorem order_le (hF : Facts w a) (hl : a.life = T) (hT : 0 < T) {t : ℝ≥0} (ht : t ≤ T) :
    (∀ i, a.toDrive.left w i t ≤ a.W t) ∧ (∀ i, a.W t ≤ a.toDrive.right w i t) := by
  have h1 : ∀ u < T, (∀ i, a.toDrive.left w i u ≤ a.W u) ∧
      (∀ i, a.W u ≤ a.toDrive.right w i u) := fun u hu =>
    N4_5MeanObserveCorrect.mark_order hF.trans (by rw [hl]; exact_mod_cast hu)
  rcases ht.lt_or_eq with h | rfl
  · exact h1 t h
  have hne : (𝓝[Iio t] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT⟩
  have hev : ∀ᶠ u in 𝓝[Iio t] t, u < t := self_mem_nhdsWithin
  refine ⟨fun i => ?_, fun i => ?_⟩
  · refine le_of_tendsto_of_tendsto (b := 𝓝[Iio t] t) (((hF.frozen.2.1 .left i).tendsto t).mono_left
      nhdsWithin_le_nhds) ((hF.frozen.1.tendsto t).mono_left nhdsWithin_le_nhds) ?_
    exact hev.mono fun u hu => (h1 u hu).1 i
  · refine le_of_tendsto_of_tendsto (b := 𝓝[Iio t] t) ((hF.frozen.1.tendsto t).mono_left nhdsWithin_le_nhds)
      (((hF.frozen.2.1 .right i).tendsto t).mono_left nhdsWithin_le_nhds) ?_
    exact hev.mono fun u hu => (h1 u hu).2 i

theorem cont_driver (hF : Facts w a) : Continuous a.toDrive.realDriver :=
  hF.frozen.1.comp continuous_real_toNNReal

theorem dom_anti {W : ℝ → ℝ} {t T : ℝ} (h : t ≤ T) : dom W T ⊆ dom W t := fun _ hz =>
  ⟨hz.1, fun hm => hz.2 ⟨hm.1, hm.2.trans (ENNReal.ofReal_le_ofReal h)⟩⟩

/-- The stage mean is explicit up to the lifetime. -/
theorem stageMean_eq (hF : Facts w a) (hl : a.life = T) (hT : 0 < T) {t : ℝ≥0} (ht : t ≤ T) {z : ℂ}
    (hz : z ∈ dom a.toDrive.realDriver T) : N4_5W.stageMean k w a t z =
      meanCan k w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) t z := by
  obtain ⟨h1, h2⟩ := order_le hF hl hT ht
  have hz' : z ∈ dom a.toDrive.realDriver t := dom_anti (NNReal.coe_le_coe.2 ht) hz
  exact InteractingSLE.Ito.couplingMean_eq_meanHarmonic (fun i => sub_nonpos.2 (h1 i))
    (fun i => sub_nonneg.2 (h2 i)) (N2_2Integrand.uExt_spec k w (fun _ : Unit => a) () t)
    (InteractingSLE.Ito.im_fwdMap_pos (cont_driver hF) t.coe_nonneg hz' ⟨t.coe_nonneg, le_rfl⟩)

/-- **Joint continuity of the mean.** -/
theorem contOn_mean (hF : Facts w a) (hl : a.life = T) (hT : 0 < T) :
    ContinuousOn (fun q : ℝ≥0 × ℂ => N4_5W.stageMean k w a q.1 q.2)
      (Iic T ×ˢ dom a.toDrive.realDriver T) := by
  have hW := cont_driver hF
  obtain ⟨h1, h2⟩ := contOn_flow hW T.coe_nonneg
  have hc : ContinuousOn (fun q : ℝ≥0 × ℂ => ((q.1 : ℝ), q.2))
      (Iic T ×ˢ dom a.toDrive.realDriver T) :=
    ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd).continuousOn
  have hm : MapsTo (fun q : ℝ≥0 × ℂ => ((q.1 : ℝ), q.2)) (Iic T ×ˢ dom a.toDrive.realDriver T)
      (Icc 0 (T : ℝ) ×ˢ dom a.toDrive.realDriver T) := fun q hq =>
    ⟨⟨q.1.coe_nonneg, NNReal.coe_le_coe.2 hq.1⟩, hq.2⟩
  have h3 := h1.comp hc hm
  have h4 := h2.comp hc hm
  have hL : Continuous fun q : ℝ≥0 × ℂ => fun i => a.toDrive.left w i q.1 - a.W q.1 :=
    continuous_pi fun i => ((hF.frozen.2.1 .left i).comp continuous_fst).sub
      (hF.frozen.1.comp continuous_fst)
  have hR : Continuous fun q : ℝ≥0 × ℂ => fun i => a.toDrive.right w i q.1 - a.W q.1 :=
    continuous_pi fun i => ((hF.frozen.2.1 .right i).comp continuous_fst).sub
      (hF.frozen.1.comp continuous_fst)
  have h5 := (InteractingSLE.Coupling.continuousOn_meanHarmonic_prod k w.ρL w.ρR).comp
    (hL.continuousOn.prodMk (hR.continuousOn.prodMk h3)) fun q hq =>
      InteractingSLE.Ito.im_fwdMap_pos hW T.coe_nonneg hq.2
        ⟨q.1.coe_nonneg, NNReal.coe_le_coe.2 hq.1⟩
  refine (h5.sub (continuousOn_const (c := QuantumZipper.chiC k) |>.mul
    (Complex.continuous_im.comp_continuousOn h4))).congr fun q hq => ?_
  exact stageMean_eq hF hl hT hq.1 hq.2

theorem before_le (T : ℝ≥0) : before T ≤ 𝓝[Iic T] T := by
  unfold before nhdsWithin
  rw [comap_inf, comap_principal, ← ENNReal.isEmbedding_coe.isInducing.nhds_eq_comap]
  refine inf_le_inf_left _ (principal_mono.2 fun u hu => ?_)
  have h1 : (u : ℝ≥0∞) < T := hu
  exact (ENNReal.coe_lt_coe.1 h1).le

theorem unif_of_cont {F : ℝ≥0 → ℂ → ℝ} {U K : Set ℂ} {T : ℝ≥0}
    (h : ContinuousOn (fun q : ℝ≥0 × ℂ => F q.1 q.2) (Iic T ×ˢ U)) (hK : K ⊆ U) (hKc : IsCompact K) :
    TendstoUniformlyOn F (F T) (before T) K := by
  intro V hV
  obtain ⟨v, hv, hv'⟩ := hKc.mem_uniformity_of_prod (f := F) (q := T) (s := Iic T)
    (h.mono (prod_mono_right hK)) (le_refl T) (symm_le_uniformity hV)
  filter_upwards [before_le T hv] with t ht z hz
  exact hv' t ht z hz

theorem finite_stop {s : Side} {W : ℝ → ℝ} {t : ℝ} {A : Set ℂ} {Z : SphereMap} {x : ℝ} {c : Curve}
    (hX : Stop s W t A Z x c) : (N4_5K.offTr c : Set ℂ) = H \ A := by
  have htr : c.finiteTrace = A := by
    ext z
    show pt z ∈ c.trace ↔ z ∈ A
    rw [hX.tr]
    constructor
    · rintro ⟨y, hy, e⟩
      rwa [← OnePoint.coe_injective e]
    · exact fun h => ⟨z, h, rfl⟩
  rw [N4_5K.coe_offTr, htr]

theorem split_stop {s : Side} {W : ℝ → ℝ} {t : ℝ} {A : Set ℂ} {Z : SphereMap} {x : ℝ} {c : Curve}
    (hX : Stop s W t A Z x c) : IsOpen ((N4_5K.offTr c : Set ℂ) \ dom W t) := by
  rw [finite_stop hX]
  refine N4_5J.isOpen_diff_comp (QuantumZipper.isOpen_H.sdiff hX.cut.cpt.isClosed) ?_
  obtain ⟨z, hz, e⟩ := hX.cut.comp
  exact ⟨z, hX.cut.dom_sub hz, e.symm⟩

theorem alive_stop {W : ℝ → ℝ} {t T : ℝ} (h : t ≤ T) : Disjoint (dom W T) (fwdHull W t) :=
  disjoint_left.2 fun _ hz hm => (dom_anti h hz).2 hm

theorem mean_space (hF : Facts w a) (hl : a.life = T) (hT : 0 < T) :
    ContinuousOn (N4_5W.stageMean k w a T) (dom a.toDrive.realDriver T) :=
  (contOn_mean (k := k) hF hl hT).comp (f := fun z : ℂ => (T, z))
    (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨le_refl T, hz⟩

/-- **The remaining domain at a finite lifetime.** -/
theorem endMean_dom {s : Side} {A : Set ℂ} {Z : SphereMap} {x : ℝ} (hF : Facts w a)
    (hl : a.life = T) (hX : Stop s a.toDrive.realDriver T A Z x a.path) :
    EndMean k w a ⟨dom a.toDrive.realDriver T, hX.cut.open_dom⟩ (N4_5W.stageMean k w a T) where
  conn := hX.cut.conn
  sub := by
    rw [finite_stop hX]
    exact hX.cut.dom_sub
  split := split_stop hX
  cont := mean_space hF hl (NNReal.coe_pos.1 hX.cut.pos)
  alive := fun t ht => by
    rw [hl] at ht
    exact alive_stop (NNReal.coe_le_coe.2 (ENNReal.coe_lt_coe.1 ht).le)
  lim := fun K hK hKc => by
    rw [hl]
    exact unif_of_cont (contOn_mean hF hl (NNReal.coe_pos.1 hX.cut.pos)) hK hKc

/-- **The law of the active field at a finite lifetime.** -/
theorem active_law {s : Side} {A : Set ℂ} {Z : SphereMap} {x : ℝ} (hF : Facts w a)
    (hl : a.life = T) (hX : Stop s a.toDrive.realDriver T A Z x a.path) {μ : Measure HField}
    [IsProbabilityMeasure μ] (hμ : ∀ (D : Window) (m : ℂ → ℝ), EndMean k w a D m →
      LQGMetric.IsZBGFFProcess D (N4_5J.offProc D m) μ) :
    μ.map (fun h => a.active k h T) = (a.reword w T).field k := by
  have hW := hX.cut.cont
  have hW0 := hX.cut.zero
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  set W := a.toDrive.realDriver with hWd
  set f := fwdMapInv W T with hf
  set b : ℂ → ℝ := fun z => -N37_3.logTerm W T z with hb
  have hG := hμ _ _ (endMean_dom (k := k) hF hl hX)
  have hinv : InjOn f QuantumZipper.H := fun y hy z hz e => by
    rw [← QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hT hy,
      ← QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hT hz]
    exact congrArg (fwdMap W T) e
  have hd : DifferentiableOn ℂ f QuantumZipper.H :=
    QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 hT
  have hm : MapsTo f QuantumZipper.H (dom W T) := fun z hz => hX.inv_mem hz
  have hba : ContinuousOn b QuantumZipper.H := (N37_3.continuousOn_logTerm hW hW0 hT).neg
  have hc := N4_5J.isConformal_pchart (a := b) hd (hm.mono_right fun _ hz => hz.1) hinv
  have hdom : ((N4_5J.pchart f b).dom : Set ℂ) = dom W T := by
    rw [hc.coe_dom]
    refine Subset.antisymm hm.image_subset fun z hz => ?_
    refine ⟨fwdMap W T z, InteractingSLE.Ito.im_fwdMap_pos hW hT hz ⟨hT, le_rfl⟩, ?_⟩
    exact QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 hT hz
  have hdU : (N4_5J.pchart f b).dom ≤ (⟨dom W T, hX.cut.open_dom⟩ : Window) := fun z hz => by
    have h1 : z ∈ ((N4_5J.pchart f b).dom : Set ℂ) := hz
    rw [hdom] at h1
    exact h1
  have hUH : (⟨dom W T, hX.cut.open_dom⟩ : Window) ≤ hWin := fun z hz => hz.1
  have hsplit : IsOpen (((⟨dom W T, hX.cut.open_dom⟩ : Window) : Set ℂ) \
      (N4_5J.pchart f b).dom) := by
    have e : (((⟨dom W T, hX.cut.open_dom⟩ : Window) : Set ℂ) \ (N4_5J.pchart f b).dom) = ∅ := by
      rw [hdom]
      exact Set.sdiff_self
    rw [e]
    exact isOpen_empty
  have hpull := N4_5J.zbgff_pull hc hdU hsplit hG
  have hact : ∀ h, a.active k h T = pullAdd hWin f (fun z => -chi k * b z) h := fun h => by
    show pullAdd hWin f (fun z => chi k * N37_3.logTerm W T z) h = _
    congr 1
    funext z
    show _ = -chi k * -N37_3.logTerm W T z
    ring
  have hmean : ∀ φ : HTest, N4_5J.pmean f b (chi k) (N4_5W.stageMean k w a T) φ =
      ∫ z, (a.reword w T).mean k z * φ z := by
    intro φ
    have h1 : ∀ z ∈ QuantumZipper.H, N4_5W.stageMean k w a T (f z) =
        (a.reword w T).mean k z - chi k * N37_3.logTerm W T z := fun z hz => by
      show N2_2Integrand.uExt k w (fun _ : Unit => a) () T (fwdMap W T (fwdMapInv W T z)) -
        QuantumZipper.chiC k * (logDerivFwd W T (fwdMapInv W T z)).im = _
      rw [QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hT hz,
        N4_1Diff.eqOn_uExt k w (fun _ : Unit => a) () T hz]
      rfl
    have hcm : ContinuousOn ((a.reword w T).mean k) QuantumZipper.H :=
      (N7_1F.mean_spec k (a.reword w T)).1.continuousOn
    have h2 := N37_3.integrable_mul_test hcm φ
    have h3 := N37_3.integrable_mul_test (N37_3.continuousOn_logTerm hW hW0 hT) φ
    have e1 : (∫ z, N4_5W.stageMean k w a T (f z) * φ z) =
        ∫ z, ((a.reword w T).mean k z * φ z - chi k * (N37_3.logTerm W T z * φ z)) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ QuantumZipper.H
      · simp only
        rw [h1 z hz]
        ring
      · have h0 : φ z = 0 := φ.zero_on_compl hz
        simp only [h0, mul_zero, sub_zero]
    have e2 : (∫ z, b z * φ z) = -∫ z, N37_3.logTerm W T z * φ z := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show -N37_3.logTerm W T z * φ z = _
      ring
    unfold N4_5J.pmean
    rw [e1, e2, integral_sub h2 (h3.const_mul _), integral_const_mul]
    ring
  have hbd : InteractingSLE.IsGFFWithBoundaryData μ (fun h => a.active k h T)
      ((a.reword w T).heights k) (a.reword w T).marks := by
    refine ⟨?_, fun u₀ hu₀ => ?_⟩
    · have e : (fun h => a.active k h T) =
          InteractingSLE.Chart.chartTransport hc 1 0 (-chi k) := funext fun h => by
        rw [hact h]
        exact N4_5J.pullAdd_eq_pchart hc hinv hba (chi k) h
      rw [e]
      exact InteractingSLE.Chart.measurable_chartTransport hc 1 0 (-chi k)
    · convert hpull using 2 with φ
      funext h
      have h5 : ∫ z, u₀ z * φ z = ∫ z, (a.reword w T).mean k z * φ z := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ QuantumZipper.H
        · simp only
          rw [N37_3K0.eqOn_of_isBHE (N4_5J.marks_fin _) (N4_5J.marks_fin _) hu₀
            (N7_1F.mean_spec k _) hz]
        · have h0 : φ z = 0 := φ.zero_on_compl hz
          simp only [h0, mul_zero]
      show a.active k h T φ - _ = _
      rw [hact h, N4_5J.pull_apply hc hinv hba hdU hUH (chi k) (N4_5W.stageMean k w a T) h φ, h5,
        hmean φ]
      ring
  exact N5_3Fin.gffLaw_of_ext (N4_5J.marks_fin _) finite_empty hbd (N7_1F.mean_spec k _)
    fun _ _ => rfl

end IGBlueprint.Lib.N7_3Fin
