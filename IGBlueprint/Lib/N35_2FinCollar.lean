import IGBlueprint.Lib.N20_2GapG
import IGBlueprint.Lib.LbFin
import IGBlueprint.Lib.RadTransfer

/-!
# Node 35.2: a uniform collar of the one-force gap at and above the collision threshold

For total weight at least `q/2 - 2` the one-force gap started at `π` never collides, and
`sin(Y_t/2) e^{E A_t}` stays above a constant `δ` for all times except on an event of probability
at most `η`; the constant depends only on the law of the driving noise.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N20_2 IGBlueprint.Lib.RadTransfer
  IGBlueprint.Lib.LbHit
open QuantumZipper.RS (CPath canonBM toCPath)

/-- The clock `∫ du/(2 sin²(Y/2))` of a path. -/
def clA (Y : Angle) (t : ℝ≥0) : ℝ := ∫ u in (0 : ℝ)..t, 1 / (2 * Real.sin (Y u.toNNReal / 2) ^ 2)

/-- The gap path depends only on the path of the noise. -/
theorem gapPath_congr {Ω Ω' : Type*} {q ρ μ x : ℝ} {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ} {ω : Ω}
    {ω' : Ω'} (h : ∀ t, B t ω = B' t ω') :
    OneLaw.gapPath q ρ μ x B ω = OneLaw.gapPath q ρ μ x B' ω' := by
  have e : (fun t => B t ω) = fun t => B' t ω' := funext h
  show OneLaw.gapPath q ρ μ x (fun t (p : ℝ≥0 → ℝ) => p t) (fun t => B t ω) =
    OneLaw.gapPath q ρ μ x (fun t (p : ℝ≥0 → ℝ) => p t) (fun t => B' t ω')
  rw [e]

/-- The law of a Brownian path started at zero. -/
theorem canon_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) :
    IsBrownianReal canonBM0 (P.map (toCPath B hBc)) := by
  have hm := QuantumZipper.RS.measurable_toCPath hBm hBc
  have hW := QuantumZipper.RS.isBrownianReal_canonBM hB.toIsPreBrownianReal hBm hBc
  have h0 : ∀ᵐ f ∂(P.map (toCPath B hBc)), f.1 0 = 0 := by
    have hS : MeasurableSet {f : CPath | f.1 0 = 0} :=
      measurableSet_eq_fun (QuantumZipper.RS.measurable_canonBM 0) measurable_const
    exact (ae_map_iff hm.aemeasurable hS).2 (Eventually.of_forall fun ω => hB0 ω)
  refine ⟨hW.toIsPreBrownianReal.congr fun t => ?_, Eventually.of_forall continuous_canonBM0⟩
  filter_upwards [h0] with f hf
  simp [canonBM0, canonBM, hf]

theorem continuous_clA {Y : Angle} (hY : Continuous Y) (h : ∀ t, Y t ∈ Ioo 0 (2 * π)) :
    Continuous (clA Y) := by
  refine continuous_prim fun T _ => Continuous.intervalIntegrable ?_ _ _
  refine continuous_const.div (continuous_const.mul ((Real.continuous_sin.comp
    ((hY.comp continuous_real_toNNReal).div_const 2)).pow 2)) fun u => ?_
  have := sin_half_pos (h u.toNNReal)
  positivity

theorem collar_uniform {q c : ℝ} (μ : ℝ) (hq : 0 < q) (hc : -2 < c) (hcr : q / 2 - 2 ≤ c) {E : ℝ}
    (hE : 0 < E) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ S : Set CPath, MeasurableSet S ∧
      (∀ f ∈ S,
        OneRad.GoodGap q c μ π (fun t => canonBM0 t f) (OneLaw.gapPath q c μ π canonBM0 f) ∧
        ∀ t, OneLaw.gapPath q c μ π canonBM0 f t ∈ Ioo 0 (2 * π) ∧
          δ < Real.sin (OneLaw.gapPath q c μ π canonBM0 f t / 2) *
            Real.exp (E * clA (OneLaw.gapPath q c μ π canonBM0 f) t)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {B : ℝ≥0 → Ω → ℝ}
        (_ : IsBrownianReal B Q) (_ : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω)),
        Q {ω | toCPath B hBc ω ∉ S} ≤ η := by
  have hπ : π ∈ Ioo (0 : ℝ) (2 * π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, B₀, hB₀, hBm₀, hBc₀, hB0₀⟩ := OneUnique.exists_goodBM
  have hm₀ := QuantumZipper.RS.measurable_toCPath hBm₀ hBc₀
  have hW := canon_law hB₀ hBm₀ hBc₀ hB0₀
  set W := P₀.map (toCPath B₀ hBc₀) with hWdef
  have : IsProbabilityMeasure W := (Measure.isProbabilityMeasure_map_iff hm₀.aemeasurable).2 hP₀
  have hH := LbFin.lbHyp (q := q) (μ := μ) (x := π) hW measurable_canonBM0 continuous_canonBM0
    canonBM0_zero hc ⟨hπ.1.le, hπ.2.le⟩
  set X := LbFin.Xg q c μ π canonBM0 W
  set G := LbFin.Gd q c μ π canonBM0 W
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hG1 : ∀ᵐ f ∂W, f ∈ G := by
    rw [ae_iff]; exact LbFin.measure_compl_Gd hW measurable_canonBM0 continuous_canonBM0 hc
      ⟨hπ.1.le, hπ.2.le⟩
  have hes : (-Real.sqrt q) ^ 2 = q := by rw [neg_sq, Real.sq_sqrt hq.le]
  have hnc := hH.ae_noCollision (by linarith) (by rw [hes]; linarith) hπ
  have hcl := hH.ae_collar hπ hE (by rw [hes]; linarith)
  -- the running infimum over rational times
  let h : ℚ → CPath → ℝ≥0∞ := fun u f => ENNReal.ofReal
    (Real.sin (X (u : ℝ).toNNReal f / 2) * Real.exp (E * Atr X (u : ℝ).toNNReal f))
  have hXm : ∀ t, Measurable (X t) := fun t => (hH.hXm t).mono (Filtration.le _ t) le_rfl
  have hAm : ∀ t, Measurable (Atr X t) := fun t => by
    have hp := StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t => (hH.hXm t).stronglyMeasurable) hH.hXc
    have hg : Measurable fun y : ℝ => 1 / (2 * Real.sin (y / 2) ^ 2) := by fun_prop
    have hq : IsStronglyProgressive (usualAugmentation (Bessel.natFilt measurable_canonBM0) W)
        fun t f => 1 / (2 * Real.sin (X t f / 2) ^ 2) := fun i =>
      (hg.comp (hp i).measurable).stronglyMeasurable
    exact (InteractingSLE.ZhanGT4.A1Asm.measurable_integral_of_progressive hq t).mono
      (Filtration.le _ t) le_rfl
  have hhm : ∀ u, Measurable (h u) := fun u => ((Real.measurable_sin.comp
    ((hXm _).div_const 2)).mul (Real.measurable_exp.comp ((hAm _).const_mul E))).ennreal_ofReal
  let L : CPath → ℝ≥0∞ := fun f => ⨅ u, h u f
  have hLm : Measurable L := Measurable.iInf hhm
  have hLpos : ∀ᵐ f ∂W, 0 < L f := by
    filter_upwards [hG1, hnc, hcl] with f hf h1 h2
    obtain ⟨d, hd, h3⟩ := h2 hf
    refine (ENNReal.ofReal_pos.2 hd).trans_le (le_iInf fun u => ?_)
    exact ENNReal.ofReal_le_ofReal (h3 _ fun v _ => h1 hf v)
  -- a level of small probability
  obtain ⟨n, hn⟩ : ∃ n : ℕ, W {f | L f ≤ ((n : ℝ≥0∞) + 1)⁻¹} < η := by
    have hanti : Antitone fun n : ℕ => {f | L f ≤ ((n : ℝ≥0∞) + 1)⁻¹} := fun n n' hnn f hf =>
      le_trans hf (ENNReal.inv_le_inv.2 (by gcongr))
    have hlim := tendsto_measure_iInter_atTop (μ := W)
      (fun n : ℕ => (measurableSet_le hLm measurable_const).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have h0 : W (⋂ n : ℕ, {f | L f ≤ ((n : ℝ≥0∞) + 1)⁻¹}) = 0 := by
      refine measure_mono_null (fun f hf => ?_) (ae_iff.1 hLpos)
      simp only [mem_iInter, mem_ofPred_eq] at hf
      show ¬ 0 < L f
      rw [not_lt, nonpos_iff_eq_zero]
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
      exact absurd (hf n) (not_le.2 (lt_of_le_of_lt (ENNReal.inv_le_inv.2 le_self_add) hn))
    rw [h0] at hlim
    exact (hlim.eventually (gt_mem_nhds hη)).exists
  set N : Set CPath := toMeasurable W {f | ¬ (f ∈ G → ∀ t, X t f ∈ Ioo 0 (2 * π))}
  have hN0 : W N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hnc
  refine ⟨((n : ℝ) + 2)⁻¹, by positivity, G ∩ ({f | L f ≤ ((n : ℝ≥0∞) + 1)⁻¹}ᶜ ∩ Nᶜ),
    hGm.inter ((measurableSet_le hLm measurable_const).compl.inter
      (measurableSet_toMeasurable _ _).compl), fun f hf => ?_, fun {Ω} _ {Q} _ {B} hB hBm hBc => ?_⟩
  · obtain ⟨hfG, hfL, hfN⟩ := hf
    have hgood := LbFin.goodGap_of_mem continuous_canonBM0 hc hfG
    have hXeq : (fun t => X t f) = OneLaw.gapPath q c μ π canonBM0 f :=
      funext fun t => LbFin.Xg_of_mem hfG t
    have hin : ∀ t, X t f ∈ Ioo 0 (2 * π) := by
      by_contra hcon
      exact hfN (subset_toMeasurable _ _ fun h => hcon (h hfG))
    refine ⟨hgood, fun t => ?_⟩
    have hY : ∀ t, OneLaw.gapPath q c μ π canonBM0 f t ∈ Ioo 0 (2 * π) := fun t => by
      rw [← hXeq]; exact hin t
    refine ⟨hY t, ?_⟩
    set Y := OneLaw.gapPath q c μ π canonBM0 f
    have hcont : Continuous fun t => Real.sin (Y t / 2) * Real.exp (E * clA Y t) :=
      (Real.continuous_sin.comp (hgood.1.div_const 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_clA hgood.1 hY)))
    have hrat : ∀ u : ℚ, ((n : ℝ) + 1)⁻¹ ≤ Real.sin (Y (u : ℝ).toNNReal / 2) *
        Real.exp (E * clA Y (u : ℝ).toNNReal) := fun u => by
      have h1 : ((n : ℝ≥0∞) + 1)⁻¹ < h u f := (not_le.1 (show ¬ L f ≤ _ from hfL)).trans_le (iInf_le _ u)
      have e1 : Atr X (u : ℝ).toNNReal f = clA Y (u : ℝ).toNNReal := by
        unfold Atr clA; simp only [← hXeq]
      have e2 : X (u : ℝ).toNNReal f = Y (u : ℝ).toNNReal := by rw [← hXeq]
      simp only [h, e1, e2] at h1
      have h2 : ((n : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one]
        simp
      rw [h2] at h1
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h1).le
    have hall : ((n : ℝ) + 1)⁻¹ ≤ Real.sin (Y t / 2) * Real.exp (E * clA Y t) := by
      have hcl2 : IsClosed {x : ℝ | ((n : ℝ) + 1)⁻¹ ≤ Real.sin (Y x.toNNReal / 2) *
          Real.exp (E * clA Y x.toNNReal)} :=
        isClosed_le continuous_const (hcont.comp continuous_real_toNNReal)
      have := hcl2.closure_subset_iff.2 (range_subset_iff.2 hrat) (Rat.denseRange_cast (t : ℝ))
      simpa using this
    refine lt_of_lt_of_le ?_ hall
    gcongr
    norm_num
  · have hm := QuantumZipper.RS.measurable_toCPath hBm hBc
    have hlaw : Q.map (toCPath B hBc) = W := QuantumZipper.RS.map_toCPath_eq hB.toIsPreBrownianReal
      hB₀.toIsPreBrownianReal hBm hBm₀ hBc hBc₀
    have e : {ω | toCPath B hBc ω ∉ G ∩ ({f | L f ≤ ((n : ℝ≥0∞) + 1)⁻¹}ᶜ ∩ Nᶜ)} =
        toCPath B hBc ⁻¹' (Gᶜ ∪ ({f | L f ≤ ((n : ℝ≥0∞) + 1)⁻¹} ∪ N)) := by
      ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_union, mem_compl_iff]; tauto
    rw [e, ← Measure.map_apply hm (hGm.compl.union ((measurableSet_le hLm measurable_const).union
      (measurableSet_toMeasurable _ _))), hlaw]
    refine (measure_union_le _ _).trans ?_
    rw [show W Gᶜ = 0 from ae_iff.1 hG1, zero_add]
    refine (measure_union_le _ _).trans ?_
    rw [hN0, add_zero]
    exact hn.le

end IGBlueprint.Lib.N35_2Fin
