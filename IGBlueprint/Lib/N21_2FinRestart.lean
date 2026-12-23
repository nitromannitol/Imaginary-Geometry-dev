import IGBlueprint.Lib.N21_2FinTriple

/-! # Node 21.2: the exterior restart

`exterior_restart`: given the record up to a stopping time, the path seen inward and the plane field
read through the exterior chart have the law of the disk pair started from the recorded word. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0 N21_3 RadSew

variable {p : Seed} [hg : Fact p.good]
variable {L : CircleWord → Measure DiskPair} {K : Kernel CircleWord DiskPair} [IsMarkovKernel K]

theorem isOpen_exterior {e : PlaneRay} (he : e.generated) (s : ℝ) : IsOpen (e.exterior s) :=
  (rd he s).1.1.2.1.1.preimage OnePoint.continuous_coe

/-- The disk pair restricted to the punctured disk modulo `r`. -/
def diskRed (r : ℝ) (x : DiskPair) : Radial × ModField punctured r :=
  (x.1, reduceField r (restrictField punctured x.2))

theorem punctured_le : punctured ≤ dWin := fun w hw => by
  show w ∈ points dWin
  rw [N21_1Pair.points_diskWin]
  have : w ∈ points punctured := hw
  rw [points_punctured] at this
  exact this.1

theorem measurable_diskRed (r : ℝ) : Measurable (diskRed r) :=
  measurable_fst.prodMk ((measurable_reduce r).comp ((measurable_restrict punctured_le).comp measurable_snd))

instance : Fact (points punctured).Nonempty :=
  ⟨⟨(1 / 2 : ℂ), by
    rw [points_punctured]
    refine ⟨?_, by norm_num⟩
    show (1 / 2 : ℂ) ∈ Metric.ball 0 1
    rw [mem_ball_zero_iff]; norm_num⟩⟩

/-- Off the small ball, the rechart of the plane field is the moved disk field. -/
theorem char_rechart {J : Measure (PlaneRay × WPField p.r)} {n : ℕ}
    {Q : Measure ((PlaneRay × WPField p.r) × DiskField)} (hQ : IsTriple K p J n Q)
    {φ : Test punctured} (hφ : resonant p.r φ) {c : ℝ}
    (hc : ∀ e : PlaneRay, e.generated → ∀ s : ℝ,
      ∀ w ∈ tsupport (φ : ℂ → ℝ), c * Real.exp s ≤ ‖localCoord (e.inv s) w‖) :
    ∀ᵐ x ∂Q, ∀ t : ℝ, -(n : ℝ) ≤ t → 4 * Real.exp (-(n : ℝ)) < c * Real.exp t →
      (x.1.1.rechart p t x.1.2).character φ =
        (diskRed p.r (x.1.1.inward t, moved p (-(n : ℝ)) t x.1.1 x.2)).2.character φ := by
  have hr := r_pos (p := p)
  refine (hQ.window.and (hQ.disk_ae (q := fun x => FineRay x.1) (ae_jt K _ (ae_fine hg.out)))).mono
    fun x hx t hnt hct => ?_
  obtain ⟨hw, he⟩ := hx
  let W : Window := farWin n ⊓ ⟨x.1.1.exterior t, isOpen_exterior he.1 t⟩
  have hWe : points W ⊆ x.1.1.exterior t := fun z hz => hz.2
  have hWn : W ≤ farWin n := inf_le_left
  have hWne : (points W).Nonempty := by
    refine ⟨((4 * Real.exp t + 1 : ℝ) : ℂ), ?_, ?_⟩
    · show 4 * Real.exp (-(n : ℝ)) < ‖((4 * Real.exp t + 1 : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have := Real.exp_le_exp.2 hnt
      linarith
    · refine norm_exterior he.1 ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  obtain ⟨j, hj⟩ := hw W hWne hWn
  have hm := planeField_moved he.1 p hnt hWe x.2
  have hH : restrictField W x.1.2.rep =
      shift (planeField W x.1.1 p t (moved p (-(n : ℝ)) t x.1.1 x.2))
        (((turnsAt x.1.1 (-(n : ℝ)) t + j : ℤ) : ℝ) * p.r) := by
    rw [hj, hm, shift_shift]
    congr 1
    push_cast; ring
  have hψ : localCoord (x.1.1.inv t) '' tsupport (φ : ℂ → ℝ) ⊆ points W := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨hct.trans_le (hc _ he.1 t w hw), (chart_conf he.1 t).2.2 (φ.tsupport_subset hw)⟩
  have hb := chart_back he.1 p hWe x.1.2.rep _ _ hH φ hψ
  rw [rechart_eq, character_reduce hr hφ]
  unfold rawBack
  rw [hb]
  show _ = (reduceField p.r (restrictField punctured _)).character φ
  rw [character_reduce hr hφ, shift_apply]
  obtain ⟨i, hi⟩ := hφ
  rw [mul_assoc, hi, show ((turnsAt x.1.1 (-(n : ℝ)) t + j : ℤ) : ℝ) * (2 * π * i) =
    2 * π * (((turnsAt x.1.1 (-(n : ℝ)) t + j) * i : ℤ) : ℝ) by push_cast; ring,
    N21_2.cis_add, N21_2.cis_int, mul_one]

theorem recordStop_max {P : Measure PlaneRay} {τ : PlaneRay → ℝ} (hτ : RecordStop P PlaneRay.past τ)
    (s : ℝ) : RecordStop P PlaneRay.past fun e => max (τ e) s := by
  refine ⟨hτ.1.max aemeasurable_const, fun t => ?_⟩
  by_cases h : s ≤ t
  · have : {e | max (τ e) s ≤ t} = {e | τ e ≤ t} := by ext e; simp [h]
    rw [this]; exact hτ.2 t
  · have : {e | max (τ e) s ≤ t} = ∅ := by ext e; simp [h]
    rw [this]; exact ⟨∅, @MeasurableSet.empty _ (observed fun e : PlaneRay => e.past t), Eventually.of_forall fun _ => Iff.rfl⟩

/-- **The exterior restart.** -/
theorem exterior_restart (hL : DiskKernels p.q p.b p.C L)
    (hK : ∀ a : CircleWord, a.ordered → K a = L a) {J : Measure (PlaneRay × WPField p.r)}
    (hJ : IsGlue K p J) {τ : PlaneRay → ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    GivenL J (fun x => x.1.record p.ρ (τ x.1))
      (fun x => (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2))
      ((wordK K).map (diskRed p.r)) := by
  have hr := r_pos (p := p)
  have := hJ.prob
  have hray : ∀ {Y : Type} [MeasurableSpace Y] {f : PlaneRay → Y}, AEMeasurable f p.rayLaw →
      AEMeasurable (fun x : PlaneRay × WPField p.r => f x.1) J := fun hf => by
    rw [← hJ.fst] at hf; exact hf.comp_aemeasurable measurable_fst.aemeasurable
  have hF := hray (aem_record hg.out hτ.1)
  have hI := hray (aem_inward hg.out hτ.1)
  have hR : AEMeasurable (fun x : PlaneRay × WPField p.r => x.1.rechart p (τ x.1) x.2) J :=
    (measurable_reduce p.r).comp_aemeasurable (aem_rawBack hJ.fst hτ.1 (measurable_rep hr))
  have : IsMarkovKernel ((wordK K).map (diskRed p.r)) :=
    Kernel.IsMarkovKernel.map _ (measurable_diskRed p.r)
  refine givenL_of_map_eq hF (hI.prodMk hR) ?_
  -- regroup, and cut at the radii `e^{-m}`
  let asc := (MeasurableEquiv.prodAssoc (α := PlaneRecord) (β := Radial) (γ := ModField punctured p.r)).symm
  refine asc.map_measurableEquiv_injective ?_
  let S : ℕ → Set ((PlaneRecord × Radial) × ModField punctured p.r) := fun m => {y | -(m : ℝ) ≤ y.1.1.1}
  have hSm : ∀ m, MeasurableSet (S m) := fun m =>
    measurableSet_le measurable_const measurable_fst.fst.fst
  refine Measure.ext_of_iUnion_eq_univ (s := S) (eq_univ_of_forall fun y => mem_iUnion.2 ?_) fun m => ?_
  · obtain ⟨m, hm⟩ := exists_nat_ge (-y.1.1.1)
    exact ⟨m, by show -(m : ℝ) ≤ y.1.1.1; linarith⟩
  have hFIR : AEMeasurable (fun x : PlaneRay × WPField p.r => ((x.1.record p.ρ (τ x.1), x.1.inward (τ x.1)),
      x.1.rechart p (τ x.1) x.2)) J := (hF.prodMk hI).prodMk hR
  have e1 : (J.map fun x => (x.1.record p.ρ (τ x.1), x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2)).map asc =
      J.map fun x => ((x.1.record p.ρ (τ x.1), x.1.inward (τ x.1)), x.1.rechart p (τ x.1) x.2) :=
    AEMeasurable.map_map_of_aemeasurable asc.measurable.aemeasurable (hF.prodMk (hI.prodMk hR))
  rw [e1]
  have : IsProbabilityMeasure (J.map fun x => x.1.record p.ρ (τ x.1)) :=
    (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  have : IsProbabilityMeasure (((J.map fun x => x.1.record p.ρ (τ x.1)) ⊗ₘ
      (wordK K).map (diskRed p.r)).map asc) :=
    (Measure.isProbabilityMeasure_map_iff asc.measurable.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (J.map fun x : PlaneRay × WPField p.r => ((x.1.record p.ρ (τ x.1), x.1.inward (τ x.1)),
      x.1.rechart p (τ x.1) x.2)) := (Measure.isProbabilityMeasure_map_iff hFIR).2 inferInstance
  refine joint_law hr fun A hA φ hφ => ?_
  obtain ⟨c, hc0, hc⟩ := exists_growth φ
  -- the level `n`
  obtain ⟨n, hmn, hnc⟩ : ∃ n : ℕ, m < n ∧ 4 * Real.exp (-(n : ℝ)) < c * Real.exp (-(m : ℝ)) := by
    have h : Tendsto (fun n : ℕ => 4 * Real.exp (-(n : ℝ))) atTop (𝓝 (4 * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 4
    rw [mul_zero] at h
    exact ((eventually_gt_atTop m).and
      ((tendsto_order.1 h).2 _ (mul_pos hc0 (Real.exp_pos _)))).exists
  have hmn' : -(n : ℝ) < -(m : ℝ) := neg_lt_neg (Nat.cast_lt.2 hmn)
  set s : ℝ := -(n : ℝ) with hs
  let σ : PlaneRay → ℝ := fun e => max (τ e) s
  have hσ := recordStop_max hτ s
  have hstop := stop_jt K hL hK hσ (Eventually.of_forall fun e => le_max_right (τ e) s)
  have hsσ : ∀ e, -(m : ℝ) ≤ τ e → σ e = τ e := fun e h => max_eq_left (hmn'.le.trans h)
  have hσm : ∀ e, -(m : ℝ) ≤ σ e → -(m : ℝ) ≤ τ e := fun e h => by
    rcases le_max_iff.1 h with h | h
    · exact h
    · exact absurd h (not_le.2 hmn')
  have hout := (hstop.output (T := fun x => diskRed p.r x.2) ((measurable_diskRed p.r).comp measurable_snd)
    (K' := (wordK K).map (diskRed p.r)) (Eventually.of_forall fun x => by
      rw [Kernel.map_apply _ (measurable_diskRed p.r)])).map_eq
  -- the cut test set
  set B : Set (PlaneRecord × Radial) := A ∩ {y | -(m : ℝ) ≤ y.1.1} with hB
  have hBm : MeasurableSet B := hA.inter (measurableSet_le measurable_const measurable_fst.fst)
  have hcut : ∀ (μ : Measure ((PlaneRecord × Radial) × ModField punctured p.r)),
      ∫ x in Prod.fst ⁻¹' A, x.2.character φ ∂μ.restrict (S m) = ∫ x in Prod.fst ⁻¹' B, x.2.character φ ∂μ :=
    fun μ => by rw [Measure.restrict_restrict (measurable_fst hA)]; rfl
  rw [hcut, hcut]
  have hch : Measurable fun y : (PlaneRecord × Radial) × ModField punctured p.r => y.2.character φ :=
    (measurable_character hr hφ).comp measurable_snd
  have hBpre : MeasurableSet (Prod.fst ⁻¹' B : Set ((PlaneRecord × Radial) × ModField punctured p.r)) :=
    measurable_fst hBm
  -- the disk side
  have hσF := aem_fst K (p := p) s (aem_record hg.out hσ.1)
  have hσI := aem_fst K (p := p) s (aem_inward hg.out hσ.1)
  have hD : AEMeasurable (fun x : PlaneRay × DiskField => ((x.1.record p.ρ (σ x.1), x.1.inward (σ x.1)),
      (diskRed p.r (x.1.inward (σ x.1), moved p s (σ x.1) x.1 x.2)).2)) (jt K p s) :=
    (hσF.prodMk hσI).prodMk ((measurable_snd.comp (measurable_diskRed p.r)).comp_aemeasurable hstop.mG)
  let f : PlaneRecord × (Radial × ModField punctured p.r) → ℂ := fun x =>
    (Prod.fst ⁻¹' B).indicator (fun y : (PlaneRecord × Radial) × ModField punctured p.r => y.2.character φ)
      (asc x)
  have hf : Measurable f := (hch.indicator hBpre).comp asc.measurable
  have hf1 : ∀ x, ‖f x‖ ≤ 1 := fun x => by
    refine (norm_indicator_le_norm_self _ _).trans ?_
    show ‖(asc x).2.character φ‖ ≤ 1
    rw [← reduce_rep hr (asc x).2, character_reduce hr hφ]
    exact (norm_cis _).le
  let G : PlaneRecord → ℂ := fun z => ∫ y, f (z, y) ∂(wordK K).map (diskRed p.r) z
  have hGm : StronglyMeasurable G := hf.stronglyMeasurable.integral_kernel_prod_right'
  have hG0 : ∀ z : PlaneRecord, ¬ -(m : ℝ) ≤ z.1 → G z = 0 := fun z hz => by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    show (Prod.fst ⁻¹' B).indicator (fun y : (PlaneRecord × Radial) × ModField punctured p.r =>
      y.2.character φ) ((z, y.1), y.2) = 0
    exact indicator_of_notMem (fun h => hz h.2) _
  have hside : ∀ (ρ : Measure PlaneRecord) [IsProbabilityMeasure ρ],
      ∫ x in Prod.fst ⁻¹' B, x.2.character φ ∂(ρ ⊗ₘ (wordK K).map (diskRed p.r)).map asc = ∫ z, G z ∂ρ := by
    intro ρ _
    rw [← integral_indicator hBpre, integral_map asc.measurable.aemeasurable
      (hch.indicator hBpre).aestronglyMeasurable]
    exact Measure.integral_compProd (f := f)
      ((integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall hf1))
  have hρσ : IsProbabilityMeasure ((jt K p s).map fun x => x.1.record p.ρ (σ x.1)) :=
    (Measure.isProbabilityMeasure_map_iff hσF).2 inferInstance
  have e2 : ∫ x in Prod.fst ⁻¹' B, x.2.character φ ∂((J.map fun x => x.1.record p.ρ (τ x.1)) ⊗ₘ
      (wordK K).map (diskRed p.r)).map asc = ∫ x in Prod.fst ⁻¹' B, x.2.character φ ∂((jt K p s).map
        fun x => ((x.1.record p.ρ (σ x.1), x.1.inward (σ x.1)),
          (diskRed p.r (x.1.inward (σ x.1), moved p s (σ x.1) x.1 x.2)).2)) := by
    have h1 : (jt K p s).map (fun x => ((x.1.record p.ρ (σ x.1), x.1.inward (σ x.1)),
        (diskRed p.r (x.1.inward (σ x.1), moved p s (σ x.1) x.1 x.2)).2)) =
        (((jt K p s).map fun x => x.1.record p.ρ (σ x.1)) ⊗ₘ (wordK K).map (diskRed p.r)).map asc := by
      rw [← hout]
      exact (AEMeasurable.map_map_of_aemeasurable asc.measurable.aemeasurable
        (hσF.prodMk ((measurable_diskRed p.r).comp_aemeasurable hstop.mG))).symm
    rw [h1, hside, hside, integral_map hF hGm.aestronglyMeasurable,
      integral_map hσF hGm.aestronglyMeasurable]
    have h2 : ∫ x, G (x.1.record p.ρ (τ x.1)) ∂J = ∫ e, G (e.record p.ρ (τ e)) ∂p.rayLaw := by
      rw [← hJ.fst, integral_map measurable_fst.aemeasurable]
      rw [hJ.fst]
      exact (hGm.measurable.comp_aemeasurable (aem_record hg.out hτ.1)).aestronglyMeasurable
    have h3 : ∫ x, G (x.1.record p.ρ (σ x.1)) ∂jt K p s = ∫ e, G (e.record p.ρ (σ e)) ∂p.rayLaw := by
      rw [← jt_fst K s, integral_map measurable_fst.aemeasurable]
      rw [jt_fst K s]
      exact (hGm.measurable.comp_aemeasurable (aem_record hg.out hσ.1)).aestronglyMeasurable
    rw [h2, h3]
    refine integral_congr_ae (Eventually.of_forall fun e => ?_)
    show G (e.record p.ρ (τ e)) = G (e.record p.ρ (σ e))
    by_cases h : -(m : ℝ) ≤ τ e
    · rw [hsσ e h]
    · rw [hG0 _ h, hG0 _ fun h' => h (hσm e h')]
  rw [e2]
  -- the plane side
  obtain ⟨Q, hQ⟩ := exists_triple K hJ n
  have hQp := hQ.prob
  have hkey := char_rechart hQ hφ hc
  have hg1 : AEStronglyMeasurable ((Prod.fst ⁻¹' B).indicator
      fun y : (PlaneRecord × Radial) × ModField punctured p.r => y.2.character φ)
      (J.map fun x : PlaneRay × WPField p.r => ((x.1.record p.ρ (τ x.1), x.1.inward (τ x.1)),
        x.1.rechart p (τ x.1) x.2)) := (hch.indicator hBpre).aestronglyMeasurable
  rw [← integral_indicator hBpre, ← integral_indicator hBpre, integral_map hFIR hg1,
    integral_map hD (hch.indicator hBpre).aestronglyMeasurable]
  have hq2 : AEMeasurable (fun x : (PlaneRay × WPField p.r) × DiskField => (x.1.1, x.2)) Q :=
    (measurable_fst.fst.prodMk measurable_snd).aemeasurable
  rw [← hQ.disk, integral_map hq2 (by
    rw [hQ.disk]; exact ((hch.indicator hBpre).comp_aemeasurable hD).aestronglyMeasurable)]
  have hstep : ∀ g₀ : PlaneRay × WPField p.r → ℂ, AEStronglyMeasurable g₀ J →
      ∫ x, g₀ x ∂J = ∫ x, g₀ x.1 ∂Q := fun g₀ h₀ => by
    rw [← hQ.fst] at h₀ ⊢
    exact integral_map measurable_fst.aemeasurable h₀
  refine (hstep _ ((hch.indicator hBpre).comp_aemeasurable hFIR).aestronglyMeasurable).trans ?_
  refine integral_congr_ae (hkey.mono fun x hx => ?_)
  show (Prod.fst ⁻¹' B).indicator _ ((x.1.1.record p.ρ (τ x.1.1), x.1.1.inward (τ x.1.1)), _) =
    (Prod.fst ⁻¹' B).indicator _ ((x.1.1.record p.ρ (σ x.1.1), x.1.1.inward (σ x.1.1)), _)
  by_cases h : -(m : ℝ) ≤ τ x.1.1
  · rw [hsσ _ h]
    by_cases h' : ((x.1.1.record p.ρ (τ x.1.1), x.1.1.inward (τ x.1.1)) : PlaneRecord × Radial) ∈ B
    · rw [indicator_of_mem (show (_ : (PlaneRecord × Radial) × ModField punctured p.r) ∈ Prod.fst ⁻¹' B from h'),
        indicator_of_mem (show (_ : (PlaneRecord × Radial) × ModField punctured p.r) ∈ Prod.fst ⁻¹' B from h')]
      refine hx (τ x.1.1) (hmn'.le.trans h) (hnc.trans_le ?_)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) hc0.le
    · rw [indicator_of_notMem (show (_ : (PlaneRecord × Radial) × ModField punctured p.r) ∉ Prod.fst ⁻¹' B from h'),
        indicator_of_notMem (show (_ : (PlaneRecord × Radial) × ModField punctured p.r) ∉ Prod.fst ⁻¹' B from h')]
  · have h0 : ∀ y : (PlaneRecord × Radial) × ModField punctured p.r, ¬ -(m : ℝ) ≤ y.1.1.1 →
        (Prod.fst ⁻¹' B).indicator (fun y : (PlaneRecord × Radial) × ModField punctured p.r =>
          y.2.character φ) y = 0 := fun y hy => indicator_of_notMem (fun h' => hy h'.2) _
    rw [h0 _ h, h0 _ fun h' => h (hσm _ h')]

/-- The words of the records at a random time are legal. -/
theorem ae_legal_stop {τ : PlaneRay → ℝ} (hτ : AEMeasurable τ p.rayLaw) :
    ∀ᵐ z ∂p.rayLaw.map (fun e => e.record p.ρ (τ e)), Legal p.ρ (word z) := by
  have h : ∀ᵐ z ∂p.rayLaw.map (fun e => e.record p.ρ (τ e)), z ∈ legalPlaneRecord p.ρ :=
    (ae_map_iff (aem_record hg.out hτ) (measurableSet_legalPlaneRecord p.ρ)).2
      ((ae_fine hg.out).mono fun e he => record_legalPlaneRecord he.1 p.ρ (τ e))
  exact h.mono fun z hz => ⟨z.2.2.w, RMk.headV z.2.2, hz.2, eq_reciprocal_of_mem hz.1⟩

/-- **The exterior restart, in the form of node 21.2.** -/
theorem exterior_given (hL : DiskKernels p.q p.b p.C L)
    (hK : ∀ a : CircleWord, a.ordered → K a = L a) {J : Measure (PlaneRay × WPField p.r)}
    (hJ : IsGlue K p J) {τ : PlaneRay → ℝ} (hτ : RecordStop (J.map Prod.fst) PlaneRay.past τ) :
    Given J (fun x => x.1.record p.ρ (τ x.1))
      (fun x => (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2))
      (fun z => (L z.2.2).map (diskRed p.r)) := by
  have := hJ.prob
  rw [hJ.fst] at hτ
  have : IsMarkovKernel ((wordK K).map (diskRed p.r)) :=
    Kernel.IsMarkovKernel.map _ (measurable_diskRed p.r)
  have h := exterior_restart hL hK hJ hτ
  have hG := h.given
  have hrec : J.map (fun x => x.1.record p.ρ (τ x.1)) = p.rayLaw.map fun e => e.record p.ρ (τ e) := by
    have hm := aem_record hg.out hτ.1
    rw [← hJ.fst] at hm ⊢
    exact (AEMeasurable.map_map_of_aemeasurable hm measurable_fst.aemeasurable).symm
  have he : ∀ᵐ z ∂J.map (fun x => x.1.record p.ρ (τ x.1)),
      (wordK K).map (diskRed p.r) z = (L z.2.2).map (diskRed p.r) := by
    rw [hrec]
    refine (ae_legal_stop hτ.1).mono fun z hz => ?_
    rw [Kernel.map_apply _ (measurable_diskRed p.r)]
    congr 1
    exact hK _ hz.ordered
  refine ⟨hG.1, hG.2.1, hG.2.2.1.congr he, (hG.2.2.2.1.and he).mono fun z hz => ?_, fun A B hA hB => ?_⟩
  · show IsProbabilityMeasure ((L z.2.2).map (diskRed p.r))
    rw [← hz.2]; exact hz.1
  · rw [hG.2.2.2.2 A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    exact (ae_of_ae_map hG.1 he).mono fun x hx => congrArg (fun μ : Measure (Radial × ModField punctured p.r) => μ B) hx

end IGBlueprint.Lib.N21_2Fin
