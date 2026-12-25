import IGBlueprint.Lib.PrintedR4AEndLam

/-!
# The values of the state

Up to the stopping time the state is `(ξ + √a B, ξ + W - V, ∫ drift, clock)`. It is adapted.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap IsForwardSol)
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndMart

open InteractingSLE IGBlueprint.PrintedIV.DriveLaw IGBlueprint.PrintedIV.EndGen

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 𝓖 : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω} {T : ℕ → Ω → ℝ≥0∞}

theorem meas_uncurry_min {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {Y : ℝ≥0 → Ω → E}
    (hc : ∀ ω, Continuous fun t => Y t ω) (hm : ∀ t, Measurable[𝓖 t] (Y t)) (s : ℝ≥0) :
    Measurable[@Prod.instMeasurableSpace ℝ Ω _ (𝓖 s)]
      fun p : ℝ × Ω => Y (min p.1.toNNReal s) p.2 := by
  letI : MeasurableSpace Ω := 𝓖 s
  have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (r : ℝ) (ω : Ω) => Y (min r.toNNReal s) ω)
    (fun ω => (hc ω).comp (continuous_real_toNNReal.min continuous_const))
    (fun r => ((hm _).mono (𝓖.mono (min_le_right r.toNNReal s)) le_rfl).stronglyMeasurable)
  exact h.measurable

section Paths

variable (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) (h : Times 𝓖 G ζ H T)
include S h

theorem Lam_stop (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    Lam S H T n t ω = Lam S H T n (min t (sig H T z B W VL VR xL xR n ω)) ω := by
  set c := sig H T z B W VL VR xL xR n ω with hc
  rcases le_total t c with htc | htc
  · rw [min_eq_left htc]
  rw [min_eq_right htc]
  unfold Lam
  congr 1
  have hi := (integrable_lam S h n ω).1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (c : ℝ))
    hi.intervalIntegrable hi.intervalIntegrable, add_eq_left]
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun r hr => ?_)
  rw [uIoc_of_le (NNReal.coe_le_coe.2 htc)] at hr
  unfold lam
  rw [if_neg fun h' => absurd hr.1 (not_lt.2 (hc ▸ h'.2))]

theorem flow_eqn {ω : Ω} (hω : ω ∈ G) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < ζ ω) :
    flow z W ω s = z - W s ω + ∫ r in (0 : ℝ)..s, 2 / flow z W ω r.toNNReal := by
  obtain ⟨u, hu⟩ := exists_sol S hω hs
  have hfl : ∀ r ∈ Icc (0 : ℝ) s, flow z W ω r.toNNReal = u r := fun r hr => by
    unfold flow
    rw [Real.coe_toNNReal r hr.1]
    exact QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu hr
  have e1 : flow z W ω s = u s := by
    have := hfl s ⟨NNReal.coe_nonneg _, le_rfl⟩
    rwa [Real.toNNReal_coe] at this
  have e2 : (∫ r in (0 : ℝ)..s, 2 / flow z W ω r.toNNReal) = ∫ r in (0 : ℝ)..s, 2 / u r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg _)] at hr
    simp only [hfl r hr]
  rw [e1, e2]
  have := (hu.2 s ⟨NNReal.coe_nonneg _, le_rfl⟩).2
  simpa only [Real.toNNReal_coe] using this

theorem Lam_eq (n : ℕ) {ω : Ω} (hω : ω ∈ H) {s : ℝ≥0}
    (hs : s ≤ sig H T z B W VL VR xL xR n ω) :
    Lam S H T n s ω = (flow z W ω s + ((Real.sqrt a * B s ω : ℝ) : ℂ),
      fun i => flow z W ω s + (W s ω : ℂ) - (vv VL VR i s ω : ℂ),
      ∫ r in (0 : ℝ)..s, drf a α β (xiS H T z W n r.toNNReal ω),
      ∫ r in (0 : ℝ)..s, clk (xiS H T z W n r.toNNReal ω)) := by
  have hsτ : s ≤ tau H T n ω := hs.trans (sig_le_tau n ω)
  have hsζ : (s : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hsτ) (tau_lt h n hω)
  have h0s : (0 : ℝ) ≤ s := NNReal.coe_nonneg _
  have hr : ∀ r ∈ Ioc (0 : ℝ) s, r.toNNReal ≤ s := fun r hr =>
    Real.toNNReal_le_iff_le_coe.2 hr.2
  have hx : ∀ r ∈ Ioc (0 : ℝ) s, xiS H T z W n r.toNNReal ω = flow z W ω r.toNNReal :=
    fun r h' => by simp only [xiS, stp, if_pos hω, min_eq_left ((hr r h').trans hsτ)]
  have hw : ∀ r ∈ Ioc (0 : ℝ) s, wS H T W n r.toNNReal ω = W r.toNNReal ω :=
    fun r h' => by simp only [wS, stp, if_pos hω, min_eq_left ((hr r h').trans hsτ)]
  have hv : ∀ i, ∀ r ∈ Ioc (0 : ℝ) s,
      vS H T VL VR n i r.toNNReal ω = vv VL VR i r.toNNReal ω :=
    fun i r h' => by simp only [vS, stp, if_pos hω, min_eq_left ((hr r h').trans hsτ)]
  have hlamg : ∀ r ∈ Ioc (0 : ℝ) s, lam S H T n r ω = gdr S H T n r ω := fun r h' =>
    if_pos ⟨h'.1, h'.2.trans (NNReal.coe_le_coe.2 hs)⟩
  have hg : IntervalIntegrable (fun r => gdr S H T n r ω) volume 0 s :=
    ((integrable_lam S h n ω).1.intervalIntegrable).congr fun r h' =>
      hlamg r (by rwa [uIoc_of_le h0s] at h')
  have e0 : (∫ r in (0 : ℝ)..s, lam S H T n r ω) = ∫ r in (0 : ℝ)..s, gdr S H T n r ω :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun r h' =>
      hlamg r (by rwa [uIoc_of_le h0s] at h'))
  have hxc : Continuous fun r : ℝ => xiS H T z W n r.toNNReal ω :=
    (cont_xiS S h n ω).comp continuous_real_toNNReal
  have hxne : ∀ r : ℝ, xiS H T z W n r.toNNReal ω ≠ 0 := fun r h0 => by
    have := im_xiS_pos S h n r.toNNReal ω
    rw [h0] at this
    exact lt_irrefl _ this
  have h2x : IntervalIntegrable (fun r => 2 / xiS H T z W n r.toNNReal ω) volume 0 s :=
    (continuous_const.div hxc hxne).intervalIntegrable _ _
  have hxint : (∫ r in (0 : ℝ)..s, 2 / xiS H T z W n r.toNNReal ω)
      = flow z W ω s - z + W s ω := by
    have e : (∫ r in (0 : ℝ)..s, 2 / xiS H T z W n r.toNNReal ω)
        = ∫ r in (0 : ℝ)..s, 2 / flow z W ω r.toNNReal :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun r h' => by
        rw [uIoc_of_le h0s] at h'
        rw [hx r h'])
    rw [e, flow_eqn S h (h.sub hω) hsζ]
    ring
  have hiv : ∀ i, IntervalIntegrable
      (fun r : ℝ => (W r.toNNReal ω - vv VL VR i r.toNNReal ω)⁻¹) volume 0 s := by
    intro i
    have hsub : uIcc (0 : ℝ) s ⊆ uIcc (0 : ℝ) (tau H T n ω) :=
      uIcc_subset_uIcc_left (by
        rw [uIcc_of_le (NNReal.coe_nonneg _)]
        exact ⟨h0s, NNReal.coe_le_coe.2 hsτ⟩)
    refine ((intg_inv S h n hω i).mono_set hsub).congr fun r h' => ?_
    rw [uIoc_of_le h0s] at h'
    simp only [hw r h', hv i r h']
  have huS : ∀ i, ∀ r ∈ Ioc (0 : ℝ) s, uS H T W VL VR n r.toNNReal ω i
      = vv VL VR i r.toNNReal ω - W r.toNNReal ω := fun i r h' => by
    simp only [uS, hv i r h', hw r h']
  have huint : ∀ i, IntervalIntegrable (fun r : ℝ => (uS H T W VL VR n r.toNNReal ω i)⁻¹)
      volume 0 s := fun i => by
    refine (hiv i).neg.congr fun r h' => ?_
    rw [uIoc_of_le h0s] at h'
    rw [Pi.neg_apply, huS i r h', ← inv_neg, neg_sub]
  have huval : ∀ i, (∫ r in (0 : ℝ)..s, (uS H T W VL VR n r.toNNReal ω i)⁻¹)
      = -∫ r in (0 : ℝ)..s, (W r.toNNReal ω - vv VL VR i r.toNNReal ω)⁻¹ := fun i => by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r h' => ?_)
    rw [uIoc_of_le h0s] at h'
    rw [huS i r h', ← inv_neg, neg_sub]
  have hforce : ∀ i, (∫ r in (0 : ℝ)..s, 2 / (uS H T W VL VR n r.toNNReal ω i))
      = vv VL VR i s ω - xx xL xR i := by
    intro i
    have e : (∫ r in (0 : ℝ)..s, 2 / (uS H T W VL VR n r.toNNReal ω i))
        = ∫ r in (0 : ℝ)..s, 2 / (vv VL VR i r.toNNReal ω - W r.toNNReal ω) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun r h' => by
        rw [uIoc_of_le h0s] at h'
        rw [huS i r h'])
    rw [e]
    obtain ⟨-, -, -, -, -, -, -, hI, -⟩ := S.path ω (h.sub hω)
    rcases i with i | i
    · have h1 : VL i s ω = xL i + ∫ r in (0 : ℝ)..s, 2 / (VL i r.toNNReal ω - W r.toNNReal ω) :=
        ((hI s hsζ).1 i).2
      show _ = VL i s ω - xL i
      rw [h1]
      simp only [vv, Sum.elim_inl, add_sub_cancel_left]
    · have h1 : VR i s ω = xR i + ∫ r in (0 : ℝ)..s, 2 / (VR i r.toNNReal ω - W r.toNNReal ω) :=
        ((hI s hsζ).2 i).2
      show _ = VR i s ω - xR i
      rw [h1]
      simp only [vv, Sum.elim_inr, add_sub_cancel_left]
  have hthf : Continuous fun r : ℝ => thf α β (xiS H T z W n r.toNNReal ω) := by
    have hi : Continuous fun r : ℝ => (xiS H T z W n r.toNNReal ω)⁻¹ := hxc.inv₀ hxne
    unfold thf
    exact continuous_const.mul ((continuous_const.mul (Complex.continuous_im.comp hi)).sub
      (continuous_const.mul (Complex.continuous_re.comp hi)))
  have hdrive : (∫ r in (0 : ℝ)..s,
      ((∑ i, Sum.elim ρL ρR i / uS H T W VL VR n r.toNNReal ω i)
        - Real.sqrt a * thf α β (xiS H T z W n r.toNNReal ω)))
      = Real.sqrt a * B s ω - W s ω := by
    have hsumi : ∀ i, IntervalIntegrable
        (fun r : ℝ => Sum.elim ρL ρR i / uS H T W VL VR n r.toNNReal ω i) volume 0 s :=
      fun i => by simpa only [div_eq_mul_inv] using (huint i).const_mul (Sum.elim ρL ρR i)
    have hS : IntervalIntegrable
        (fun r : ℝ => ∑ i, Sum.elim ρL ρR i / uS H T W VL VR n r.toNNReal ω i) volume 0 s := by
      have := IntervalIntegrable.sum Finset.univ fun i _ => hsumi i
      simpa only [Finset.sum_fn] using this
    have hT : IntervalIntegrable
        (fun r : ℝ => Real.sqrt a * thf α β (xiS H T z W n r.toNNReal ω)) volume 0 s :=
      (continuous_const.mul hthf).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hS hT, intervalIntegral.integral_finsetSum
      fun i _ => hsumi i, intervalIntegral.integral_const_mul]
    have hterm : ∀ i, (∫ r in (0 : ℝ)..s,
        Sum.elim ρL ρR i / uS H T W VL VR n r.toNNReal ω i)
        = -∫ r in (0 : ℝ)..s,
          Sum.elim ρL ρR i / (W r.toNNReal ω - vv VL VR i r.toNNReal ω) := fun i => by
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, huval i, mul_neg]
    have hth : (∫ r in (0 : ℝ)..s, thf α β (xiS H T z W n r.toNNReal ω))
        = ∫ r in (0 : ℝ)..s, thf α β (fwdMap (fun q => W q.toNNReal ω) r z) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun r h' => by
        rw [uIoc_of_le h0s] at h'
        rw [hx r h']
        unfold flow
        rw [Real.coe_toNNReal r h'.1.le])
    have he := S.eqn ω (h.sub hω) s hsζ
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_neg_distrib, hth,
      Fintype.sum_sum_type]
    simp only [vv, Sum.elim_inl, Sum.elim_inr]
    linarith
  have hc1 := (ContinuousLinearMap.fst ℝ ℂ ((Fin nL ⊕ Fin nR → ℂ) × ℝ × ℝ)
    ).intervalIntegral_comp_comm hg
  have hc2 := fun i => ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin nL ⊕ Fin nR => ℂ) i).comp
    ((ContinuousLinearMap.fst ℝ _ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℂ _))).intervalIntegral_comp_comm hg
  have hc3 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (Fin nL ⊕ Fin nR → ℂ) _).comp
      (ContinuousLinearMap.snd ℝ ℂ _))).intervalIntegral_comp_comm hg
  have hc4 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (Fin nL ⊕ Fin nR → ℂ) _).comp
      (ContinuousLinearMap.snd ℝ ℂ _))).intervalIntegral_comp_comm hg
  unfold Lam
  rw [e0]
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_))
  · show z + (∫ r in (0 : ℝ)..s, gdr S H T n r ω).1 = _
    refine (congrArg (z + ·) hc1.symm).trans ?_
    set g : ℝ → ℝ := fun r => (∑ i, Sum.elim ρL ρR i / uS H T W VL VR n r.toNNReal ω i)
      - Real.sqrt a * thf α β (xiS H T z W n r.toNNReal ω) with hgdef
    have hgi : IntervalIntegrable g volume 0 s := by
      have hS : IntervalIntegrable
          (fun r : ℝ => ∑ i, Sum.elim ρL ρR i / uS H T W VL VR n r.toNNReal ω i) volume 0 s := by
        have := IntervalIntegrable.sum (μ := volume) (a := (0 : ℝ)) (b := (s : ℝ))
          (f := fun (i : Fin nL ⊕ Fin nR) (r : ℝ) =>
            Sum.elim ρL ρR i / uS H T W VL VR n r.toNNReal ω i)
          Finset.univ fun i _ => by
            simpa only [div_eq_mul_inv] using (huint i).const_mul (Sum.elim ρL ρR i)
        simpa only [Finset.sum_fn] using this
      exact hS.sub ((continuous_const.mul hthf).intervalIntegrable _ _)
    have hgc : IntervalIntegrable (fun r => (g r : ℂ)) volume 0 s := ⟨hgi.1.ofReal, hgi.2.ofReal⟩
    have e : (∫ r in (0 : ℝ)..s, (gdr S H T n r ω).1)
        = (∫ r in (0 : ℝ)..s, 2 / xiS H T z W n r.toNNReal ω)
          + ∫ r in (0 : ℝ)..s, (g r : ℂ) := by
      rw [← intervalIntegral.integral_add h2x hgc]
      refine intervalIntegral.integral_congr fun r _ => ?_
      show _ = 2 / xiS H T z W n r.toNNReal ω + (g r : ℂ)
      simp only [hgdef, gdr, lamF, thf]
      congr 2
      ring
    refine (congrArg (z + ·) e).trans ?_
    rw [hxint, intervalIntegral.integral_ofReal, hdrive]
    push_cast
    ring
  · show z - (xx xL xR i : ℂ) + (∫ r in (0 : ℝ)..s, gdr S H T n r ω).2.1 i = _
    refine (congrArg (z - (xx xL xR i : ℂ) + ·) (hc2 i).symm).trans ?_
    have hi2 : IntervalIntegrable
        (fun r : ℝ => (((2 / uS H T W VL VR n r.toNNReal ω i : ℝ)) : ℂ)) volume 0 s := by
      have h' : IntervalIntegrable (fun r : ℝ => 2 / uS H T W VL VR n r.toNNReal ω i)
          volume 0 s := by
        simpa only [div_eq_mul_inv] using (huint i).const_mul 2
      exact ⟨h'.1.ofReal, h'.2.ofReal⟩
    have e : (∫ r in (0 : ℝ)..s, (gdr S H T n r ω).2.1 i)
        = (∫ r in (0 : ℝ)..s, 2 / xiS H T z W n r.toNNReal ω)
          - ∫ r in (0 : ℝ)..s, (((2 / uS H T W VL VR n r.toNNReal ω i : ℝ)) : ℂ) := by
      rw [← intervalIntegral.integral_sub h2x hi2]
      refine intervalIntegral.integral_congr fun r _ => ?_
      show 2 / xiS H T z W n r.toNNReal ω - 2 / (uS H T W VL VR n r.toNNReal ω i : ℂ) = _
      push_cast
      rfl
    refine (congrArg (z - (xx xL xR i : ℂ) + ·) e).trans ?_
    rw [hxint, intervalIntegral.integral_ofReal, hforce i]
    push_cast
    ring
  · show 0 + (∫ r in (0 : ℝ)..s, gdr S H T n r ω).2.2.1 = _
    rw [zero_add]
    exact hc3.symm
  · show 0 + (∫ r in (0 : ℝ)..s, gdr S H T n r ω).2.2.2 = _
    rw [zero_add]
    exact hc4.symm

end Paths

end IGBlueprint.PrintedIV.EndMart
