import IGBlueprint.Lib.N4_1DiffCut

/-! # Node 4.1, fact 5: one martingale, many integrands

`SI 𝓗 P Y g I`: `I` is the `L²` limit of the predictable sums of `g` against `Y`. It is additive in the
integrand (`SI.add`, `SI.neg`, `SI.sum`). The integrand of an evolution cut at a stop is admissible
(`isIntegrand_cutG`), and at a protected stop `T ≤ σ` its integral up to `σ` is `I_T(ψ)`
(`si_cut`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  IGBlueprint.Lib.N2_2Integrand QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

section Abstract

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓗 : Filtration ℝ≥0 mΩ}
  {Y : ℝ≥0 → Ω → ℝ} {g g' : Ω → ℝ → ℝ} {K K' : ℝ} {I I' : Ω → ℝ}

theorem avgB_add {f f' : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    (hf' : MemLp f' 2 (volume.restrict (Ioi 0))) (n i : ℕ) :
    N2_2Avg.avgB n (fun u => f u + f' u) i = N2_2Avg.avgB n f i + N2_2Avg.avgB n f' i := by
  have hle : N2_2Avg.grid n (i - 1) ≤ N2_2Avg.grid n i := N2_2Avg.grid_mono n (Nat.sub_le i 1)
  have h0 := N2_2Avg.grid_nonneg n (i - 1)
  unfold N2_2Avg.avgB
  rw [← add_div, ← intervalIntegral.integral_add (N2_2Avg.intervalIntegrable_of_memLp hf h0 hle)
    (N2_2Avg.intervalIntegrable_of_memLp hf' h0 hle)]

theorem avgB_neg (f : ℝ → ℝ) (n i : ℕ) :
    N2_2Avg.avgB n (fun u => -f u) i = -N2_2Avg.avgB n f i := by
  unfold N2_2Avg.avgB
  rw [intervalIntegral.integral_neg, neg_div]

theorem isIntegrand_add (h : IsIntegrand 𝓗 g K) (h' : IsIntegrand 𝓗 g' K') :
    IsIntegrand 𝓗 (fun ω u => g ω u + g' ω u) (2 * K + 2 * K') := by
  refine ⟨fun ω => (h.memLp ω).add (h'.memLp ω), fun ω => ?_, fun n i => ?_⟩
  · have i1 := (h.memLp ω).integrable_sq
    have i2 := (h'.memLp ω).integrable_sq
    calc ∫ u in Ioi 0, (g ω u + g' ω u) ^ 2 ≤ ∫ u in Ioi 0, (2 * g ω u ^ 2 + 2 * g' ω u ^ 2) := by
          have i3 : Integrable (fun u => (g ω u + g' ω u) ^ 2) (volume.restrict (Ioi 0)) :=
            ((h.memLp ω).add (h'.memLp ω)).integrable_sq
          have i4 : Integrable (fun u => 2 * g ω u ^ 2 + 2 * g' ω u ^ 2) (volume.restrict (Ioi 0)) :=
            (i1.const_mul 2).add (i2.const_mul 2)
          exact integral_mono i3 i4 fun u => by
            simp only
            nlinarith [sq_nonneg (g ω u - g' ω u)]
      _ = 2 * (∫ u in Ioi 0, g ω u ^ 2) + 2 * ∫ u in Ioi 0, g' ω u ^ 2 := integral_two_add i1 i2
      _ ≤ 2 * K + 2 * K' := by linarith [h.bound ω, h'.bound ω]
  · have e : (fun ω => N2_2Avg.avgB n (fun u => g ω u + g' ω u) i) =
        fun ω => N2_2Avg.avgB n (g ω) i + N2_2Avg.avgB n (g' ω) i :=
      funext fun ω => avgB_add (h.memLp ω) (h'.memLp ω) n i
    show StronglyMeasurable[𝓗 (gridT n i)] fun ω => N2_2Avg.avgB n (fun u => g ω u + g' ω u) i
    rw [e]
    exact (h.adapted n i).add (h'.adapted n i)

theorem isIntegrand_neg (h : IsIntegrand 𝓗 g K) : IsIntegrand 𝓗 (fun ω u => -g ω u) K := by
  refine ⟨fun ω => (h.memLp ω).neg, fun ω => ?_, fun n i => ?_⟩
  · simp only [neg_sq]; exact h.bound ω
  · simp only [avgB_neg]
    exact (h.adapted n i).neg

theorem isIntegrand_zero : IsIntegrand 𝓗 (fun (_ : Ω) (_ : ℝ) => (0 : ℝ)) 0 := by
  refine ⟨fun ω => MemLp.zero, fun ω => by simp, fun n i => ?_⟩
  simp only [N2_2Avg.avgB, intervalIntegral.integral_zero, zero_div]
  exact stronglyMeasurable_const

/-- `I` is the `L²` limit of the predictable sums of the admissible integrand `g` against `Y`. -/
structure SI (𝓗 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Y : ℝ≥0 → Ω → ℝ) (g : Ω → ℝ → ℝ)
    (I : Ω → ℝ) : Prop where
  int : ∃ K, IsIntegrand 𝓗 g K
  mem : MemLp I 2 P
  lim : Tendsto (fun n => eLpNorm (predSum Y g n - I) 2 P) atTop (𝓝 0)

variable [IsProbabilityMeasure P] {τ : Ω → ℝ≥0∞}

theorem memLp_ps (hY : IsSqMart 𝓗 P Y (clockA τ)) (hg : IsIntegrand 𝓗 g K) (n : ℕ) :
    MemLp (predSum Y g n) 2 P := hY.memLp_elemSum (hg.adapted n) (hg.abs_coef_le n)

theorem SI.add (hY : IsSqMart 𝓗 P Y (clockA τ)) (h : SI 𝓗 P Y g I) (h' : SI 𝓗 P Y g' I') :
    SI 𝓗 P Y (fun ω u => g ω u + g' ω u) (I + I') := by
  obtain ⟨K, hK⟩ := h.int
  obtain ⟨K', hK'⟩ := h'.int
  refine ⟨⟨_, isIntegrand_add hK hK'⟩, h.mem.add h'.mem, ?_⟩
  have hsum := h.lim.add h'.lim
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
    fun n => ?_
  have e : predSum Y (fun ω u => g ω u + g' ω u) n - (I + I') =
      (predSum Y g n - I) + (predSum Y g' n - I') := by
    funext ω
    simp only [predSum, elemSum, coef, Pi.sub_apply, Pi.add_apply]
    simp only [avgB_add (hK.memLp ω) (hK'.memLp ω), add_mul, Finset.sum_add_distrib]
    ring
  simp only
  rw [e]
  exact eLpNorm_add_le ((memLp_ps hY hK n).sub h.mem).aestronglyMeasurable
    ((memLp_ps hY hK' n).sub h'.mem).aestronglyMeasurable one_le_two

omit [IsProbabilityMeasure P] in
theorem SI.neg (h : SI 𝓗 P Y g I) : SI 𝓗 P Y (fun ω u => -g ω u) (-I) := by
  obtain ⟨K, hK⟩ := h.int
  refine ⟨⟨_, isIntegrand_neg hK⟩, h.mem.neg, ?_⟩
  refine h.lim.congr fun n => ?_
  have e : predSum Y (fun ω u => -g ω u) n - -I = -(predSum Y g n - I) := by
    funext ω
    simp only [predSum, elemSum, coef, Pi.sub_apply, Pi.neg_apply, avgB_neg, neg_mul,
      Finset.sum_neg_distrib]
    ring
  rw [e, eLpNorm_neg]

omit [IsProbabilityMeasure P] in
theorem SI.zero : SI 𝓗 P Y (fun _ _ => 0) 0 := by
  refine ⟨⟨_, isIntegrand_zero⟩, MemLp.zero, ?_⟩
  have e : ∀ n, predSum Y (fun _ _ => 0) n - 0 = 0 := fun n => by
    funext ω
    simp [predSum, elemSum, coef, N2_2Avg.avgB]
  simp_rw [e]
  simp

theorem SI.sum (hY : IsSqMart 𝓗 P Y (clockA τ)) {ι : Type*} (s : Finset ι) {G : ι → Ω → ℝ → ℝ}
    {J : ι → Ω → ℝ} (h : ∀ i, SI 𝓗 P Y (G i) (J i)) :
    SI 𝓗 P Y (fun ω u => ∑ i ∈ s, G i ω u) (∑ i ∈ s, J i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact SI.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add hY ih

/-- **The isometry.** -/
theorem SI.integral_sq (hY : IsSqMart 𝓗 P Y (clockA τ)) (hτ : Measurable τ) (h : SI 𝓗 P Y g I) :
    ∫ ω, I ω ^ 2 ∂P = ∫ ω, N2_2Ito.Qf g τ ω ∂P := by
  obtain ⟨K, hK⟩ := h.int
  exact integral_sq_ilim hY hτ hK h.lim h.mem

theorem SI.tendstoInMeasure (hY : IsSqMart 𝓗 P Y (clockA τ)) (h : SI 𝓗 P Y g I) :
    TendstoInMeasure P (predSum Y g) atTop I := by
  obtain ⟨K, hK⟩ := h.int
  exact tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun n => (memLp_ps hY hK n).aestronglyMeasurable) h.mem.aestronglyMeasurable h.lim

end Abstract

/-! ### The cut integrand of an evolution -/

section Cut

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ}

/-- The integrand cut at the time `T`. -/
def cutG (g : Ω → ℝ → ℝ) (T : Ω → ℝ≥0) (ω : Ω) : ℝ → ℝ := (Iio (T ω : ℝ)).indicator (g ω)

omit mΩ in
theorem measurable_min_stop {mΩ' : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ'} {T : Ω → ℝ≥0}
    (hT : IsStoppingTime 𝓗 (stopE T)) (t : ℝ≥0) : Measurable[𝓗 t] fun ω => min (T ω) t := by
  let _ : MeasurableSpace Ω := 𝓗 t
  refine measurable_of_Iic fun s => ?_
  by_cases h : t ≤ s
  · have : (fun ω => min (T ω) t) ⁻¹' Iic s = univ :=
      eq_univ_of_forall fun ω => (min_le_right _ _).trans h
    rw [this]
    exact MeasurableSet.univ
  · have e : (fun ω => min (T ω) t) ⁻¹' Iic s = {ω | stopE T ω ≤ (s : ℝ≥0∞)} := by
      ext ω
      simp only [mem_preimage, mem_Iic, min_le_iff, h, or_false, stopE, mem_ofPred_eq,
        ENNReal.coe_le_coe]
    rw [e]
    exact 𝓗.mono (not_le.1 h).le _ (hT s)

omit mΩ in
/-- The block averages of the tested factor cut at a stop are adapted. -/
theorem stronglyMeasurable_avgB_cut {mΩ' : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ'}
    {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G : Set Ω}
    (hGc : ∀ ω ∈ G, ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω})
    (hW : AdaptedBefore 𝓖 ζ W) (hG : MeasurableSet[𝓖 0] G) {φ : ℂ → ℝ} (hφ : Measurable φ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime 𝓖 (stopE T)) (n i : ℕ) :
    StronglyMeasurable[𝓖 (gridT n i)] fun ω =>
      N2_2Avg.avgB n ((Iio (T ω : ℝ)).indicator fun u => -testPk W ζ G φ ω u) i := by
  set t := N2_2Ito.gridT n i with ht
  have hTt := measurable_min_stop hT t
  have hF := measurable_pkW_clamp hGc hW hG t
  let mt : MeasurableSpace Ω := 𝓖 t
  have hJ : Measurable fun q : (ℝ × Ω) × ℂ => φ q.2 * pkClamp W ζ G t q.1.1 (q.2, q.1.2) := by
    refine (hφ.comp measurable_snd).mul (Measurable.comp
      (g := fun q : ℝ × (ℂ × Ω) => pkClamp W ζ G t q.1 q.2)
      (f := fun q : (ℝ × Ω) × ℂ => (q.1.1, (q.2, q.1.2))) hF ?_)
    exact (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hI : Measurable fun q : ℝ × Ω => -∫ z, φ z * pkClamp W ζ G t q.1 (z, q.2) :=
    hJ.stronglyMeasurable.integral_prod_right'.measurable.neg
  have hS : MeasurableSet {q : ℝ × Ω | q.1 < ((min (T q.2) t : ℝ≥0) : ℝ)} :=
    measurableSet_lt measurable_fst (measurable_subtype_coe.comp (hTt.comp measurable_snd))
  have hH : StronglyMeasurable fun q : ℝ × Ω => if q.1 < ((min (T q.2) t : ℝ≥0) : ℝ) then
      -∫ z, φ z * pkClamp W ζ G t q.1 (z, q.2) else 0 :=
    (Measurable.ite hS hI measurable_const).stronglyMeasurable
  have hle : N2_2Avg.grid n (i - 1) ≤ N2_2Avg.grid n i := N2_2Avg.grid_mono n (Nat.sub_le i 1)
  have e : (fun ω => N2_2Avg.avgB n ((Iio (T ω : ℝ)).indicator fun u => -testPk W ζ G φ ω u) i) =
      fun ω => (∫ u in N2_2Avg.grid n (i - 1)..N2_2Avg.grid n i,
        if u < ((min (T ω) t : ℝ≥0) : ℝ) then
          -∫ z, φ z * pkClamp W ζ G t u (z, ω) else 0) / N2_2Avg.mesh n := by
    funext ω
    unfold N2_2Avg.avgB
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u : ℝ, u ≠ (t : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with u hut hu
    rw [uIoc_of_le hle] at hu
    have hu1 : u ≤ t := by rw [ht, N2_2Ito.coe_gridT]; exact hu.2
    have hu2 : u < t := lt_of_le_of_ne hu1 hut
    by_cases hc : u < T ω
    · have hc' : u < ((min (T ω) t : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_min]; exact lt_min hc hu2
      rw [if_pos hc', indicator_of_mem (show u ∈ Iio (T ω : ℝ) from hc)]
      simp only [testPk, pkClamp, min_eq_left hu1]
    · have hc' : ¬ u < ((min (T ω) t : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_min]; exact fun h' => hc (lt_of_lt_of_le h' (min_le_left _ _))
      rw [if_neg hc', indicator_of_notMem (show u ∉ Iio (T ω : ℝ) from hc)]
  rw [e]
  refine (StronglyMeasurable.measurable ?_ |>.div_const _).stronglyMeasurable
  simp only [intervalIntegral]
  refine StronglyMeasurable.sub ?_ ?_
  · exact hH.integral_prod_left' (μ := volume.restrict _)
  · exact hH.integral_prod_left' (μ := volume.restrict _)

theorem isIntegrand_cutG (hC : Ev q w P F X B) {T : Ω → ℝ≥0}
    (hT : IsStoppingTime (filt F P) (stopE T)) (φ : HTest) :
    IsIntegrand (filt F P) (cutG (integrand P X φ) T) (greenCov (points hWin) φ φ) := by
  have h := isIntegrand_coupling hC φ
  have hmL : ∀ ω, MemLp (cutG (integrand P X φ) T ω) 2 (volume.restrict (Ioi 0)) := fun ω =>
    (h.memLp ω).indicator measurableSet_Iio
  refine ⟨hmL, fun ω => ?_, fun n i => ?_⟩
  · refine le_trans (integral_mono (hmL ω).integrable_sq (h.memLp ω).integrable_sq fun u => ?_)
      (h.bound ω)
    by_cases hu : u ∈ Iio (T ω : ℝ)
    · simp only [cutG, indicator_of_mem hu]; exact le_rfl
    · simp only [cutG, indicator_of_notMem hu, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact sq_nonneg _
  · exact stronglyMeasurable_avgB_cut (contOn_goodSet hC) (adaptedBefore_drv hC)
      (measurableSet_goodSet hC) φ.continuous.measurable hT n i

/-- Limits in measure of two sequences whose difference tends to zero agree. -/
theorem ae_eq_of_diff {f g : ℕ → Ω → ℝ} {a b : Ω → ℝ} (hf : TendstoInMeasure P f atTop a)
    (hg : TendstoInMeasure P g atTop b)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω - g n ω) atTop (𝓝 0)) : a =ᵐ[P] b := by
  obtain ⟨u, hu, h1⟩ := hf.exists_seq_tendsto_ae
  obtain ⟨v, hv, h2⟩ := (hg.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [h, h1, h2] with ω e1 e2 e3
  have k1 := e2.comp hv.tendsto_atTop
  have k2 := e1.comp (hu.comp hv).tendsto_atTop
  have k3 := k1.sub e3
  have k4 := tendsto_nhds_unique k2 k3
  linarith

/-- **The integral of the cut integrand up to `σ` is the integral up to the protected stop.** -/
theorem si_cut (hC : Ev q w P F X B) {σ : Ω → ℝ≥0} (hσ : IsStoppingTime (filt F P) (stopE σ))
    {ψ : HTest} {T : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ} (hp : IsProt P F q w X B ψ T G δ R N)
    (hTσ : ∀ᵐ ω ∂P, T ω ≤ σ ω) :
    SI (filt F P) P (stoppedProcess (noiseC P B) (stopE σ)) (cutG (integrand P X ψ) T)
      (ilimF hC hp.stopE_stop ψ) := by
  have : IsProbabilityMeasure P := hC.1
  have hY := isSqMart_noiseC hC hσ
  have hg := isIntegrand_cutG hC hp.stopE_stop ψ
  obtain ⟨h1, h2, h3⟩ := ilimF_spec hC hp.stopE_stop ψ
  obtain ⟨J, hJ, hJL, hJm⟩ := hY.exists_limit_predSum hσ.measurable' hg
  -- the two sums have the same limit
  have hEq : J =ᵐ[P] ilimF hC hp.stopE_stop ψ := by
    refine ae_eq_of_diff hJm h3 ?_
    filter_upwards [hp.ae_mem, hTσ] with ω hω hle
    have hc := (contSet_spec hC).2.2 ω (hp.sub hω).2
    have := tendsto_cut_sums (f := integrand P X ψ ω) (b := (B · ω)) hc hle
      (C := 2 / δ * ∫ z, |ψ z|) fun u h1 h2 => hp.abs_integrand_le hω h1 h2
    refine this.congr fun n => ?_
    simp only [predSum, elemSum, coef, stoppedNoise_eq (hp.sub hω).2, cutG]
  refine ⟨⟨_, hg⟩, h1, hJL.congr fun n => ?_⟩
  exact eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub hEq)

end Cut

end IGBlueprint.Lib.N4_1Diff
