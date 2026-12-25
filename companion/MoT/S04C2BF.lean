import MoT.S04C2BE
import MoT.S04J0C

/-!
# 4.C2b: the cumulative sizes are stable subordinators

Text `06-levels.tex` 383-386. Main theorem: `subord` (4.C2b).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C2B

variable {D : HField → ℝ≥0∞}

/-- The distribution function of a measure on the line which is finite on left half-lines: nondecreasing, right continuous, with left limits. -/
theorem cadlag_of_measure {ρ : Measure ℝ} (h : ∀ v : ℝ, ρ (Iic v) ≠ ⊤) :
    Monotone (fun v : ℝ≥0 => (ρ (Iic (v : ℝ))).toReal) ∧ IsCadlag fun v : ℝ≥0 => (ρ (Iic (v : ℝ))).toReal := by
  have hm : Monotone fun v : ℝ≥0 => (ρ (Iic (v : ℝ))).toReal := fun a b hab =>
    ENNReal.toReal_mono (h b) (measure_mono (Iic_subset_Iic.2 (by exact_mod_cast hab)))
  refine ⟨hm, ⟨fun v => ?_, fun v => ?_⟩⟩
  · have h1 : Tendsto (ρ ∘ fun u : ℝ => Iic u) (𝓝[>] (v : ℝ)) (𝓝 (ρ (⋂ u > (v : ℝ), Iic u))) :=
      tendsto_measure_biInter_gt (fun _ _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ _ hij => Iic_subset_Iic.2 hij)
        ⟨(v : ℝ) + 1, by simp, h _⟩
    have e : ⋂ u > (v : ℝ), Iic u = Iic (v : ℝ) := by
      ext x
      simp only [mem_iInter, mem_Iic]
      exact ⟨fun hx => le_of_forall_gt_imp_ge_of_dense hx, fun hx u hu => hx.trans hu.le⟩
    rw [e] at h1
    have h2 : Tendsto (fun u : ℝ≥0 => (u : ℝ)) (𝓝[>] v) (𝓝[>] (v : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto v).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with u hu using NNReal.coe_lt_coe.2 hu⟩
    exact (ENNReal.tendsto_toReal (h v)).comp (h1.comp h2)
  · exact ⟨_, hm.tendsto_leftLim v⟩

/-- Increments of the sums. -/
theorem sumOn_sub (D : HField → ℝ≥0∞) (m : Measure (ℝ × HField)) {s t : ℝ} (hst : s ≤ t) (h : sumOn D (Iic t) m ≠ ⊤) :
    (sumOn D (Iic t) m).toReal - (sumOn D (Iic s) m).toReal = (sumOn D (Ioc s t) m).toReal := by
  have hd : Disjoint (Iic s) (Ioc s t) := Set.disjoint_left.2 fun x (h1 : x ≤ s) h2 => absurd h2.1 (not_lt.2 h1)
  have e : sumOn D (Iic t) m = sumOn D (Iic s) m + sumOn D (Ioc s t) m := by
    rw [sumOn_eq D m measurableSet_Iic, sumOn_eq D m measurableSet_Iic, sumOn_eq D m measurableSet_Ioc,
      ← measure_union hd measurableSet_Ioc, Iic_union_Ioc_eq_Iic hst]
  rw [e] at h ⊢
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 h
  rw [ENNReal.toReal_add h1 h2, add_sub_cancel_left]

/-- The sums of the points after `s`, labels counted from `s`. -/
theorem sumOn_after (hD : Measurable D) (r : RawChain HField) (s u : ℝ) :
    sumOn D (Iic u) (pointMeasure (Sk04.after s r)) = sumOn D (Ioc s (s + u)) (pointMeasure r) := by
  have hB (B : Set ℝ) (h : MeasurableSet B) : MeasurableSet {p : ℝ × HField | p.1 ∈ B} := measurable_fst h
  have hD2 : Measurable fun p : ℝ × HField => D p.2 := hD.comp measurable_snd
  unfold sumOn
  rw [pointMeasure_after, setLIntegral_map (hB _ measurableSet_Iic) hD2 (measurable_move (-s)),
    Measure.restrict_restrict (measurable_move (-s) (hB _ measurableSet_Iic))]
  have e : (fun p : ℝ × HField => (p.1 + -s, p.2)) ⁻¹' {p | p.1 ∈ Iic u} ∩ {p | s < p.1} = {p | p.1 ∈ Ioc s (s + u)} := by
    ext p
    simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
  rw [e]

/-- **4.C2b, the cumulative sizes are stable subordinators.** -/
theorem subord : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (g : MoT.Anc.Gauge),
    ∃ C : ℝ, 0 < C ∧ Lev.IsStableSub (-wedgeDrift γ w / g.rate γ) C (MoT.Anc.cumul γ g) (thinRaw γ w) := by
  intro γ w hγ hw hw' g
  have := sigmaFinite_bead hγ hw'
  have := sigmaFinite_inten hγ hw'
  have hD := measurable_total γ g
  have hP := poisson hγ hw'
  have hpm := measurable_pointMeasure (X := ℝ × HField)
  obtain ⟨K, k0, k1, hβ, hβ1, hT⟩ := tail_gauge hγ hw hw' g
  set β := -wedgeDrift γ w / g.rate γ with hβd
  set D := g.total γ with hDd
  have hG : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hX : ∀ (v : ℝ≥0) (r : RawChain HField), Anc.cumul γ g v r = (sumOn D (Iic (v : ℝ)) (pointMeasure r)).toReal := by
    intro v r
    rw [sumOn_pointMeasure hD measurableSet_Iic]; rfl
  have hfin : ∀ᵐ r ∂thinRaw γ w, ∀ v : ℝ, sumOn D (Iic v) (pointMeasure r) ≠ ⊤ := by
    filter_upwards [MoT.S04J0.labels_sizes_sums hγ hw hw'] with r hr v
    rw [sumOn_pointMeasure hD measurableSet_Iic]
    exact ((hr.2.2.2 g).1 v).ne
  have hmeas : ∀ v : ℝ≥0, Measurable (Anc.cumul γ g v) := by
    intro v
    rw [show Anc.cumul γ g v = fun r => (sumOn D (Iic (v : ℝ)) (pointMeasure r)).toReal from funext (hX v)]
    exact ((measurable_sumOn hD measurableSet_Iic).comp hpm).ennreal_toReal
  have hpath : ∀ᵐ r ∂thinRaw γ w, Monotone (Lev.path (Anc.cumul γ g) r) ∧ IsCadlag (Lev.path (Anc.cumul γ g) r) := by
    filter_upwards [hfin] with r hr
    have e : Lev.path (Anc.cumul γ g) r =
        fun v : ℝ≥0 => (((pointMeasure r).withDensity fun p => D p.2).map Prod.fst (Iic (v : ℝ))).toReal :=
      funext fun v => by rw [← sumOn_eq D _ measurableSet_Iic]; exact hX v r
    rw [e]
    exact cadlag_of_measure fun v => by rw [← sumOn_eq D _ measurableSet_Iic]; exact hr v
  have hincr : ∀ s t : ℝ≥0, s ≤ t → (fun r => Anc.cumul γ g t r - Anc.cumul γ g s r) =ᵐ[thinRaw γ w]
      fun r => (sumOn D (Ioc (s : ℝ) t) (pointMeasure r)).toReal := by
    intro s t hst
    filter_upwards [hfin] with r hr
    rw [hX, hX]
    exact sumOn_sub D _ (by exact_mod_cast hst) (hr t)
  refine ⟨K.toReal * Real.Gamma (1 - β), mul_pos (ENNReal.toReal_pos k0.ne' k1.ne) hG, ⟨⟨fun t => (hmeas t).aemeasurable, ?_, ?_, ?_,
    hpath.mono fun _ h => h.2⟩, hpath.mono fun _ h => h.1, ?_⟩⟩
  · filter_upwards [MoT.S04J0.labels_sizes_sums hγ hw hw'] with r hr
    unfold Anc.cumul
    rw [ENNReal.tsum_eq_zero.2 fun i => ?_, ENNReal.toReal_zero]
    exact ite_eq_right fun h => absurd h.2 (by simpa using (hr.1 i h.1).1)
  · refine hasIndepIncrements_iff_nat.2 fun t ht => ?_
    have hd : Pairwise (Function.onFun Disjoint fun i : ℕ => {p : ℝ × HField | p.1 ∈ Ioc (t i : ℝ) (t (i + 1))}) := by
      have h1 := (show Monotone fun i => (t i : ℝ) from fun a b h => by exact_mod_cast ht h).pairwise_disjoint_on_Ioc_succ
      exact fun i j hij => (h1 hij).preimage Prod.fst
    have h := (POIA.iIndepFun_restrict hP hpm.aemeasurable (fun i => measurable_fst measurableSet_Ioc) hd).comp
      (fun _ m => (∫⁻ p, D p.2 ∂m).toReal)
      fun _ => (Measure.measurable_lintegral (hD.comp measurable_snd)).ennreal_toReal
    exact h.congr fun i => (hincr _ _ (ht (Nat.le_succ i))).symm
  · intro s t hst
    have hL := (cut hγ hw hw' s.2).2.1
    have hI : IdentDistrib (fun r => pointMeasure (Sk04.after (s : ℝ) r)) pointMeasure (thinRaw γ w) (thinRaw γ w) :=
      ⟨hL.1, hpm.aemeasurable, hL.2⟩
    have h := hI.comp (measurable_sumOn hD (measurableSet_Iic (a := ((t - s : ℝ≥0) : ℝ)))).ennreal_toReal
    have e1 : (fun r => Anc.cumul γ g t r - Anc.cumul γ g s r) =ᵐ[thinRaw γ w]
        (fun m => (sumOn D (Iic ((t - s : ℝ≥0) : ℝ)) m).toReal) ∘ fun r => pointMeasure (Sk04.after (s : ℝ) r) := by
      filter_upwards [hincr s t hst] with r hr
      rw [hr]
      simp only [Function.comp]
      rw [sumOn_after hD, NNReal.coe_sub hst, add_sub_cancel]
    have e2 : Anc.cumul γ g (t - s) = (fun m => (sumOn D (Iic ((t - s : ℝ≥0) : ℝ)) m).toReal) ∘ pointMeasure := funext (hX _)
    rw [e2]
    exact (IdentDistrib.of_ae_eq (((hmeas t).sub (hmeas s)).aemeasurable) e1).trans h
  · intro v q hq
    rcases hq.eq_or_lt with rfl | hq
    · simp [Real.zero_rpow hβ.ne']
    have hB : MeasurableSet {p : ℝ × HField | p.1 ∈ Iic (v : ℝ)} := measurable_fst measurableSet_Iic
    have hf : Measurable ({p : ℝ × HField | p.1 ∈ Iic (v : ℝ)}.indicator fun p => ENNReal.ofReal q * D p.2) :=
      ((hD.comp measurable_snd).const_mul _).indicator hB
    have hl := POIA.laplace hP hf
    have e1 : ∫⁻ p, (1 - POIA.nexp ({p : ℝ × HField | p.1 ∈ Iic (v : ℝ)}.indicator (fun p => ENNReal.ofReal q * D p.2) p)) ∂inten γ w =
        ENNReal.ofReal (K.toReal * Real.Gamma (1 - β) * v * q ^ β) := by
      have e : ∀ p : ℝ × HField, 1 - POIA.nexp ({p : ℝ × HField | p.1 ∈ Iic (v : ℝ)}.indicator (fun p => ENNReal.ofReal q * D p.2) p) =
          (Iic (v : ℝ)).indicator 1 p.1 * (1 - POIA.nexp (ENNReal.ofReal q * D p.2)) := by
        intro p
        by_cases h : p.1 ∈ Iic (v : ℝ)
        · have h' : p ∈ {p : ℝ × HField | p.1 ∈ Iic (v : ℝ)} := h
          rw [indicator_of_mem h', indicator_of_mem h, Pi.one_apply, one_mul]
        · have h' : p ∉ {p : ℝ × HField | p.1 ∈ Iic (v : ℝ)} := h
          rw [indicator_of_notMem h', indicator_of_notMem h, POIA.nexp_zero, tsub_self, zero_mul]
      have hm2 : Measurable fun h => 1 - POIA.nexp (ENNReal.ofReal q * D h) :=
        measurable_const.sub (POIA.measurable_nexp.comp (hD.const_mul _))
      simp only [e]
      unfold inten
      rw [lintegral_prod_mul ((measurable_one.indicator measurableSet_Iic).aemeasurable) hm2.aemeasurable,
        lintegral_indicator_one measurableSet_Iic, lintegral_exponent hD k1.ne hβ hβ1 hT hq,
        Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic, Real.volume_Ioc, sub_zero]
      nth_rewrite 1 [← ENNReal.ofReal_toReal k1.ne]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (NNReal.coe_nonneg v)]
      congr 1; ring
    rw [e1, POIA.nexp_ofReal (by positivity)] at hl
    have e2 : ∀ᵐ r ∂thinRaw γ w, ENNReal.ofReal (Real.exp (-q * Anc.cumul γ g v r)) =
        POIA.nexp (∫⁻ p, {p : ℝ × HField | p.1 ∈ Iic (v : ℝ)}.indicator (fun p => ENNReal.ofReal q * D p.2) p ∂pointMeasure r) := by
      filter_upwards [hfin] with r hr
      have hD2 : Measurable fun p : ℝ × HField => D p.2 := hD.comp measurable_snd
      rw [lintegral_indicator hB, lintegral_const_mul _ hD2]
      have h1 := hr v
      rw [hX]
      show _ = POIA.nexp (ENNReal.ofReal q * sumOn D (Iic (v : ℝ)) (pointMeasure r))
      rw [POIA.nexp_of_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1), ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le, neg_mul]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (((hmeas v).const_mul _).exp).aestronglyMeasurable, lintegral_congr_ae e2, hl, ENNReal.toReal_ofReal (Real.exp_pos _).le]

end MoT.S04C2B
