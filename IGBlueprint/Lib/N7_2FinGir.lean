import IGBlueprint.Lib.N7_2FinMean
import InteractingSLE.Spec.Sec2.AddMarksGirsanov

/-!
# Node 7.2: the Girsanov step with the explicit density

`Evo`: an integrated `SLE_k(ρ)` evolution for all times, with continuous adapted processes.
`Evo.girs`: up to the first exit time `T ≤ n` of a compact set of states where the changed marks are
separated, the law with density `exp (lgM T − lg0)` is an evolution with the new weights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Girsanov InteractingSLE.Sec2
open InteractingSLE.Sec6.Prop65
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

variable {nL nR : ℕ}

/-- An integrated evolution for all times with continuous adapted processes. -/
structure Evo {Ω : Type*} {mΩ : MeasurableSpace Ω} (k : ℝ) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) : Prop where
  rc : 𝓕.IsRightContinuous
  prob : IsProbabilityMeasure P
  br : IsFilteredBrownianReal 𝓕 B P
  brc : ∀ ω, Continuous (B · ω)
  Wm : ∀ t, Measurable[𝓕 t] (W t)
  VLm : ∀ i t, Measurable[𝓕 t] (VL i t)
  VRm : ∀ i t, Measurable[𝓕 t] (VR i t)
  Wc : ∀ ω, Continuous (W · ω)
  VLc : ∀ i ω, Continuous (VL i · ω)
  VRc : ∀ i ω, Continuous (VR i · ω)
  W0 : ∀ ω, W 0 ω = 0
  VL0 : ∀ i ω, VL i 0 ω = xL i
  VR0 : ∀ i ω, VR i 0 ω = xR i
  path : ∀ᵐ ω ∂P, IsSLEPathUpTo k xL xR ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω)
    (B · ω) ⊤

/-- The driver of a local path, in terms of the marks. -/
theorem path_drv {k : ℝ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ}
    {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {τ : ℝ≥0∞}
    (h : IsSLEPathUpTo k xL xR ρL ρR w vL vR b τ) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < τ) :
    w t = √k * b t - 1 / 2 * ∑ i, Sum.elim ρL ρR i * (Sum.elim vL vR i t - Sum.elim xL xR i) := by
  have e : ∀ (r : ℝ) (v : ℝ≥0 → ℝ), ∫ s in (0 : ℝ)..t, r / (w s.toNNReal - v s.toNNReal) =
      -(1 / 2 * (r * ∫ s in (0 : ℝ)..t, 2 / (v s.toNNReal - w s.toNNReal))) := fun r v => by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← neg_sub (v s.toNNReal), div_neg]
    ring
  have eL : ∀ i, vL i t - xL i = ∫ s in (0 : ℝ)..t, 2 / (vL i s.toNNReal - w s.toNNReal) :=
    fun i => by rw [h.vL_eq ht i]; ring
  have eR : ∀ i, vR i t - xR i = ∫ s in (0 : ℝ)..t, 2 / (vR i s.toNNReal - w s.toNNReal) :=
    fun i => by rw [h.vR_eq ht i]; ring
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, eL, eR]
  conv_lhs => rw [h.w_eq ht]
  simp only [e, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- A path for all times is a sample up to every finite time. -/
theorem sample_of_path {k : ℝ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ}
    {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
    (h : IsSLEPathUpTo k xL xR ρL ρR w vL vR b ⊤) {K : Set (ℝ × (Fin nL ⊕ Fin nR → ℝ))} {T : ℝ≥0}
    (hK : ∀ t ≤ T, st w (Sum.elim vL vR) t ∈ K) :
    Sample k (Sum.elim ρL ρR) (Sum.elim xL xR) K w (Sum.elim vL vR) b T := by
  have ht : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ⊤ := fun t => ENNReal.coe_lt_top
  have hsw : ∀ v : ℝ≥0 → ℝ, (fun s : ℝ => 2 / (v s.toNNReal - w s.toNNReal)) =
      fun s : ℝ => -2 * (w s.toNNReal - v s.toNNReal)⁻¹ := fun v => funext fun s => by
    rw [← neg_sub (w s.toNNReal), div_neg, div_eq_mul_inv]; ring
  have hoff : ∀ v : ℝ≥0 → ℝ,
      volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ⊤ ∧ w s.toNNReal = v s.toNNReal} = 0 →
      ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0 : ℝ) T → w s.toNNReal ≠ v s.toNNReal := fun v hv => by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hv] with s hs hsm he
    exact hs ⟨hsm.1.le, ht _, he⟩
  refine ⟨hK, fun t _ i => ?_, fun t _ => path_drv h (ht t), fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rcases i with i | i
    · exact h.vL_eq (ht t) i
    · exact h.vR_eq (ht t) i
  · rcases i with i | i
    · simp only [Sum.elim_inl]; rw [hsw]; exact (h.integrable_gapL (ht T) i).const_mul _
    · simp only [Sum.elim_inr]; rw [hsw]; exact (h.integrable_gapR (ht T) i).const_mul _
  · rcases i with i | i
    · exact hoff _ (h.volume_collisionL i)
    · exact hoff _ (h.volume_collisionR i)
  · rcases i with i | i
    · exact .inr fun t _ => h.vL_le_w (ht t) i
    · exact .inl fun t _ => h.w_le_vR (ht t) i

/-- A sample with new weights and a new Brownian path. -/
theorem Sample.change {ι : Type} [Fintype ι] {k : ℝ} {ρ ρ' x : ι → ℝ} {K : Set (ℝ × (ι → ℝ))}
    {W : ℝ≥0 → ℝ} {V : ι → ℝ≥0 → ℝ} {b b' : ℝ≥0 → ℝ} {T : ℝ≥0} (h : Sample k ρ x K W V b T)
    (hW : Continuous W) (hV : ∀ i, Continuous (V i)) (hb : Continuous b') (hT : 0 < T)
    (hd : ∀ t < T, W t = √k * b' t - 1 / 2 * ∑ i, ρ' i * (V i t - x i)) :
    Sample k ρ' x K W V b' T := by
  refine ⟨h.mem, h.flow, fun t ht => ?_, h.int, h.off, h.side⟩
  rcases ht.lt_or_eq with h1 | rfl
  · exact hd t h1
  · have hc : Continuous fun s => √k * b' s - 1 / 2 * ∑ i, ρ' i * (V i s - x i) := by fun_prop
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT⟩
    refine tendsto_nhds_unique (l := 𝓝[<] t) ((hW.tendsto t).mono_left nhdsWithin_le_nhds)
      (((hc.tendsto t).mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hd s hs).symm

section Quad

variable {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}

/-- The quadratic integral of the drift is the integral of the square of the coefficient. -/
theorem quadInt_eq {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) {ρL ρL' : Fin nL → ℝ} {ρR ρR' : Fin nR → ℝ}
    {T : Ω → ℝ≥0} {ω : Ω} {n : ℝ≥0} (hn : T ω ≤ n) (hWc : Continuous (W · ω))
    (hVLc : ∀ i, Continuous (VL i · ω)) (hVRc : ∀ i, Continuous (VR i · ω))
    (hg : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T ω → (∀ i, ρL' i ≠ ρL i → δ ≤ |W t ω - VL i t ω|) ∧
        ∀ i, ρR' i ≠ ρR i → δ ≤ |W t ω - VR i t ω|)
    (hint : IntervalIntegrable (fun s : ℝ => weightDrift k δ ρL ρL' ρR ρR' (fun ω => (T ω : ℝ≥0∞))
      (fun _ => ⊤) W VL VR s.toNNReal ω ^ 2) volume 0 n) :
    quadInt (weightDrift k δ ρL ρL' ρR ρR' (fun ω => (T ω : ℝ≥0∞)) (fun _ => ⊤) W VL VR) n ω =
      ∫ s in (0 : ℝ)..T ω, coefA k (Sum.elim ρL ρR) (Sum.elim ρL' ρR')
        (st (W · ω) (fun i => (Sum.elim VL VR i · ω)) s.toNNReal) ^ 2 := by
  set θ := weightDrift k δ ρL ρL' ρR ρR' (fun ω => (T ω : ℝ≥0∞)) (fun _ => ⊤) W VL VR with hθ
  have h1 : IntervalIntegrable (fun s : ℝ => θ s.toNNReal ω ^ 2) volume 0 (T ω) :=
    hint.mono_set (by
      rw [uIcc_of_le (T ω).coe_nonneg, uIcc_of_le n.coe_nonneg]
      exact Icc_subset_Icc le_rfl (by exact_mod_cast hn))
  have h2 : IntervalIntegrable (fun s : ℝ => θ s.toNNReal ω ^ 2) volume (T ω) n :=
    hint.mono_set (by
      rw [uIcc_of_le (by exact_mod_cast hn), uIcc_of_le n.coe_nonneg]
      exact Icc_subset_Icc (T ω).coe_nonneg le_rfl)
  rw [quadInt, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have h0 : ∫ s in (T ω : ℝ)..n, θ s.toNNReal ω ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le (by exact_mod_cast hn)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    have : θ s.toNNReal ω = 0 := by
      refine cutDrift_eq_zero ?_
      rw [ENNReal.coe_lt_coe]
      exact Real.lt_toNNReal_iff_coe_lt.2 hs.1
    rw [this]; norm_num
  rw [h0, add_zero]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_real (T ω : ℝ)] with s hst hs
  rw [uIoc_of_le (T ω).coe_nonneg] at hs
  have hlt : (s.toNNReal : ℝ≥0∞) < T ω := by
    rw [ENNReal.coe_lt_coe, Real.toNNReal_lt_iff_lt_coe hs.1.le]
    exact lt_of_le_of_ne hs.2 hst
  have e := weightDrift_eq_of_lt (κ := k) (W := W) (VL := VL) (VR := VR) (ρL := ρL) (ρR := ρR)
    (τ := fun ω => (T ω : ℝ≥0∞)) (ζ := fun _ => ⊤) hδ le_top hWc.continuousOn
    (fun i => (hVLc i).continuousOn) (fun i => (hVRc i).continuousOn) hg hlt
  have hsk : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have hterm : ∀ d g : ℝ, d / k * (√k / g) = 1 / √k * (d / g) := fun d g => by
    have : √k * √k = k := Real.mul_self_sqrt hk.le
    field_simp
    rw [sq, this]
  rw [hθ, e]
  simp only [coefA, st, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hterm, ← Finset.mul_sum]
  ring

end Quad

section Step

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {k : ℝ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}

theorem elim_ap (ω : Ω) : (fun i => ((Sum.elim VL VR : Fin nL ⊕ Fin nR → ℝ≥0 → Ω → ℝ) i · ω)) =
    Sum.elim (fun i t => VL i t ω) (fun i t => VR i t ω) := by
  funext i; rcases i with i | i <;> rfl

/-- The state of a sample. -/
def sta (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ℝ × (Fin nL ⊕ Fin nR → ℝ) :=
  st (W · ω) (Sum.elim (fun i t => VL i t ω) (fun i t => VR i t ω)) t

/-- The first time at most `n` when `F` of the state is not positive. -/
def exitT (F : ℝ × (Fin nL ⊕ Fin nR → ℝ) → ℝ) (n : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) : Ω → ℝ≥0 :=
  hitLe (fun t ω => F (sta W VL VR t ω)) 0 n

theorem Evo.sta_cont (E : Evo k xL ρL xR ρR P 𝓕 W VL VR B) (ω : Ω) :
    Continuous fun t => sta W VL VR t ω := by
  refine (E.Wc ω).prodMk (continuous_pi fun i => ?_)
  rcases i with i | i
  · exact E.VLc i ω
  · exact E.VRc i ω

theorem Evo.sta_meas (E : Evo k xL ρL xR ρR P 𝓕 W VL VR B) (t : ℝ≥0) :
    Measurable[𝓕 t] (sta W VL VR t) := by
  refine Measurable.prodMk (E.Wm t) (@Measurable.of_eval _ _ _ (𝓕 t) _ _ fun i => ?_)
  rcases i with i | i
  · exact E.VLm i t
  · exact E.VRm i t

theorem Evo.sta_zero (E : Evo k xL ρL xR ρR P 𝓕 W VL VR B) (ω : Ω) :
    sta W VL VR 0 ω = (0, Sum.elim xL xR) := by
  refine Prod.ext (E.W0 ω) (funext fun i => ?_)
  rcases i with i | i
  · exact E.VL0 i ω
  · exact E.VR0 i ω

theorem Evo.stop (E : Evo k xL ρL xR ρR P 𝓕 W VL VR B) {F : ℝ × (Fin nL ⊕ Fin nR → ℝ) → ℝ}
    (hF : Continuous F) (n : ℝ≥0) :
    IsStoppingTime 𝓕 fun ω => (exitT F n W VL VR ω : WithTop ℝ≥0) :=
  isStoppingTime_hitLe (fun ω => hF.comp (E.sta_cont ω)) (fun t => hF.measurable.comp (E.sta_meas t))
    0 n

theorem Evo.upTo (E : Evo k xL ρL xR ρR P 𝓕 W VL VR B) :
    IsSLEEvolutionUpTo k xL xR ρL ρR P 𝓕 W VL VR B fun _ => ⊤ := by
  have h : ∀ X : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[𝓕 t] (X t)) → AdaptedBefore 𝓕 (fun _ => ⊤) X :=
    fun X hX t A hA => by
      simp only [ENNReal.coe_lt_top, true_and]
      exact hX t hA
  exact ⟨E.br, h _ E.Wm, fun i => h _ (E.VLm i), fun i => h _ (E.VRm i), E.path⟩

/-- **The Girsanov step with explicit density.** -/
theorem Evo.girs (hk : 0 < k) (E : Evo k xL ρL xR ρR P 𝓕 W VL VR B) (ρL' : Fin nL → ℝ)
    (ρR' : Fin nR → ℝ) {F : ℝ × (Fin nL ⊕ Fin nR → ℝ) → ℝ} (hF : Continuous F)
    (hK : IsCompact {s | 0 ≤ F s})
    (hKU : {s | 0 ≤ F s} ⊆ Reg (Sum.elim ρL ρR) (Sum.elim ρL' ρR'))
    (h0 : 0 < F (0, Sum.elim xL xR)) {n : ℝ≥0} (hn : 0 < n) {Q : Measure Ω}
    (hQ : Q = P.withDensity fun ω => ENNReal.ofReal (Real.exp
      (lgM k (Sum.elim ρL ρR) (Sum.elim ρL' ρR') (W · ω)
        (Sum.elim (fun i t => VL i t ω) (fun i t => VR i t ω)) (exitT F n W VL VR ω) -
        lg0 k (Sum.elim ρL ρR) (Sum.elim ρL' ρR') (Sum.elim xL xR)))) :
    IsProbabilityMeasure Q ∧ ∃ B' : ℝ≥0 → Ω → ℝ, IsFilteredBrownianReal 𝓕 B' Q ∧
      (∀ ω, Continuous (B' · ω)) ∧
      ∀ᵐ ω ∂P, IsSLEPathUpTo k xL xR ρL' ρR' (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω)
        (B' · ω) (exitT F n W VL VR ω) := by
  have hP := E.prob
  set T := exitT F n W VL VR with hT
  set ρ := Sum.elim ρL ρR with hρ
  set ρ' := Sum.elim ρL' ρR' with hρ'
  set x := Sum.elim xL xR with hx
  set V : Fin nL ⊕ Fin nR → ℝ≥0 → Ω → ℝ := Sum.elim VL VR with hV
  have hFc : ∀ ω, Continuous fun t => F (sta W VL VR t ω) := fun ω => hF.comp (E.sta_cont ω)
  have hF0 : ∀ ω, 0 < F (sta W VL VR 0 ω) := fun ω => by rw [E.sta_zero]; exact h0
  have hTn : ∀ ω, T ω ≤ n := fun ω => hitLe_le _ _ _ ω
  have hT0 : ∀ ω, 0 < T ω := fun ω => by
    by_contra h
    have h' : T ω = 0 := le_antisymm (not_lt.1 h) zero_le
    have hc := (hFc ω).tendsto 0 |>.eventually (lt_mem_nhds (hF0 ω))
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hc
    have hle : min n (Real.toNNReal (ε / 2)) ≤ T ω := by
      refine le_hitLe_of_forall hFc (min_le_left _ _) fun s hs => hεs ?_
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
      have : (s : ℝ) ≤ ε / 2 := by
        have := NNReal.coe_le_coe.2 (hs.trans (min_le_right _ _))
        rwa [Real.coe_toNNReal _ (by positivity)] at this
      linarith
    rw [h'] at hle
    exact absurd hle (not_le.2 (lt_min hn (Real.toNNReal_pos.2 (by positivity))))
  have hmem : ∀ ω, ∀ t ≤ T ω, st (W · ω) (Sum.elim (fun i t => VL i t ω) (fun i t => VR i t ω)) t ∈
      {s | 0 ≤ F s} := fun ω t ht => le_of_le_hitLe hFc (hF0 ω) ht
  have hTst : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0) := E.stop hF n
  obtain ⟨δ, hδ, hgap⟩ := exists_gap hK hKU
  have hsδ := Real.sqrt_pos.2 hδ
  have hg : ∀ ω, ∀ t : ℝ≥0, (t : ℝ≥0∞) < T ω → (∀ i, ρL' i ≠ ρL i → √δ ≤ |W t ω - VL i t ω|) ∧
      ∀ i, ρR' i ≠ ρR i → √δ ≤ |W t ω - VR i t ω| := fun ω t ht => by
    have hm := hmem ω t (ENNReal.coe_lt_coe.1 ht).le
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := hgap _ hm (.inl i) (Ne.symm hi)
      rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt this
    · have := hgap _ hm (.inr i) (Ne.symm hi)
      rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt this
  have hτm : ∀ s : ℝ≥0, MeasurableSet[𝓕 s] {ω | (T ω : ℝ≥0∞) ≤ s} := fun s => by
    have := hTst.measurableSet_le s
    refine (iff_of_eq (congrArg _ ?_)).1 this
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, ENNReal.coe_le_coe]
  set θ := weightDrift k (√δ) ρL ρL' ρR ρR' (fun ω => (T ω : ℝ≥0∞)) (fun _ => ⊤) W VL VR with hθ
  obtain ⟨hθp, hθb, hθr⟩ := E.upTo.weightDrift_props ρL' ρR' hτm (fun _ => le_top) hsδ
  obtain ⟨hQP, hE'⟩ := E.upTo.girsanov_changeWeights hk ρL' ρR' hτm (fun _ => le_top)
    (T := n) (fun ω => ENNReal.coe_le_coe.2 (hTn ω)) hsδ (ae_of_all _ hg)
  rw [← hθ] at hθp hθb hθr hQP hE'
  set Q0 := girsanovMeasure P 𝓕 B θ (n + 1) with hQ0
  have hB'c : ∀ ω, Continuous (girsanovProcess B θ · ω) := fun ω =>
    (E.brc ω).add (continuous_drift hθp hθb ω)
  have hpre := isFilteredPreBrownian_of_isFilteredBrownianReal E.br
  -- the two samples
  have hS : ∀ᵐ ω ∂P, Sample k ρ x {s | 0 ≤ F s} (W · ω) (fun i => (V i · ω)) (B · ω) (T ω) ∧
      W 0 ω = 0 := by
    filter_upwards [E.path] with ω hω
    rw [hV, elim_ap]
    exact ⟨sample_of_path hω (hmem ω), E.W0 ω⟩
  have hpath' : ∀ᵐ ω ∂P, IsSLEPathUpTo k xL xR ρL' ρR' (W · ω) (fun i t => VL i t ω)
      (fun i t => VR i t ω) (girsanovProcess B θ · ω) (T ω) := hQP.ac'.ae_le hE'.ae_path
  have hS' : ∀ᵐ ω ∂Q0, Sample k ρ' x {s | 0 ≤ F s} (W · ω) (fun i => (V i · ω))
      (girsanovProcess B θ · ω) (T ω) ∧ W 0 ω = 0 := by
    refine hQP.ac.ae_le ?_
    filter_upwards [hS, hpath'] with ω h1 h2
    refine ⟨h1.1.change (E.Wc ω) (fun i => ?_) (hB'c ω) (hT0 ω) fun t ht => ?_, h1.2⟩
    · rcases i with i | i
      · exact E.VLc i ω
      · exact E.VRc i ω
    · have := path_drv h2 (ENNReal.coe_lt_coe.2 ht)
      have e : ∀ i, V i t ω = Sum.elim (fun i t => VL i t ω) (fun i t => VR i t ω) i t := fun i =>
        congrFun (congrFun (elim_ap ω) i) t
      simp only [e]
      exact this
  have hVc : ∀ i ω, Continuous (V i · ω) := fun i ω => by
    rcases i with i | i
    · exact E.VLc i ω
    · exact E.VRc i ω
  have hVm : ∀ i t, Measurable[𝓕 t] (V i t) := fun i t => by
    rcases i with i | i
    · exact E.VLm i t
    · exact E.VRm i t
  have hV0 : ∀ i ω, V i 0 ω = x i := fun i ω => by
    rcases i with i | i
    · exact E.VL0 i ω
    · exact E.VR0 i ω
  have hKU' : {s | 0 ≤ F s} ⊆ Reg ρ' ρ := by rw [Reg_symm]; exact hKU
  have hQ0p : IsProbabilityMeasure Q0 := hQP.isProb
  obtain ⟨hli, hl⟩ := ito_log (ρ' := ρ') hk E.br hK hKU E.Wc hVc E.Wm hVm hV0 hTst hTn hS
  obtain ⟨hei, he⟩ := ito_exp (ρ' := ρ) hk hE'.brownian hK hKU' E.Wc hVc E.Wm hVm hV0 hTst hTn hS'
  set M : Ω → ℝ := fun ω => lgM k ρ ρ' (W · ω) (fun i => (V i · ω)) (T ω) with hM
  set c : ℝ := lg0 k ρ ρ' x with hc
  have hq : ∀ ω, quadInt θ (n + 1) ω = ∫ s in (0 : ℝ)..T ω, coefA k ρ ρ'
      (st (W · ω) (fun i => (V i · ω)) s.toNNReal) ^ 2 := fun ω => by
    refine quadInt_eq hk hsδ ((hTn ω).trans le_self_add) (E.Wc ω) (E.VLc · ω) (E.VRc · ω) (hg ω) ?_
    refine (intervalIntegrable_const (c := (|1 / Real.sqrt k| *
      ((∑ j, |weightDiff ρL ρL' ρR ρR' j|) * (√δ)⁻¹)) ^ 2)).mono_fun'
      ((measurable_time_of_progressive hθp ω).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    show ‖θ u.toNNReal ω ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hθb _ _) 2
  set I := stochIntegral P 𝓕 B θ (n + 1) with hI
  have hIi : Integrable I P :=
    (memLp_stochIntegral hpre hθp.stronglyAdapted hθb hθr (n + 1)).integrable one_le_two
  have hI0 : ∫ ω, I ω ∂P = 0 := integral_stochIntegral hpre hθp.stronglyAdapted hθb hθr _
  set f : Ω → ℝ := fun ω => -I ω - quadInt θ (n + 1) ω / 2 - (M ω - c) with hf
  have hfe : f = fun ω => -I ω - ((M ω + 1 / 2 * ∫ s in (0 : ℝ)..T ω, coefA k ρ ρ'
      (st (W · ω) (fun i => (V i · ω)) s.toNNReal) ^ 2) - c) := funext fun ω => by
    simp only [hf, hq]; ring
  have hIn : Integrable (fun ω => -I ω) P := hIi.neg
  have hlc : Integrable (fun ω => (M ω + 1 / 2 * ∫ s in (0 : ℝ)..T ω, coefA k ρ ρ'
      (st (W · ω) (fun i => (V i · ω)) s.toNNReal) ^ 2) - c) P := hli.sub (integrable_const c)
  have hfi : Integrable f P := by rw [hfe]; exact hIn.sub hlc
  have hf0 : ∫ ω, f ω ∂P = 0 := by
    rw [hfe]
    simp only
    rw [integral_sub hIn hlc, integral_neg, hI0, integral_sub hli (integrable_const c), hl]
    simp
  set D := doleansDensity P 𝓕 B θ (n + 1) with hD
  have hDm : Measurable D :=
    ((stronglyMeasurable_doleansDensity (hB := hpre) hθp hθb hθr (n + 1)).mono (𝓕.le _)).measurable
  have hexp : ∀ ω, Real.exp (f ω) = (ENNReal.ofReal (D ω)).toReal •
      (Real.exp c * Real.exp (lgM k ρ' ρ (W · ω) (fun i => (V i · ω)) (T ω))) := fun ω => by
    rw [hD, ENNReal.toReal_ofReal (doleansDensity_pos _ _).le, smul_eq_mul, lgM_symm, doleansDensity,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [hf, hM]; ring
  have hc' : lg0 k ρ' ρ x = -c := pot_symm _ _ _ _ _
  have hfl : ∀ᵐ ω ∂P, ENNReal.ofReal (D ω) < ⊤ := ae_of_all _ fun ω => ENNReal.ofReal_lt_top
  have hDm' : Measurable fun ω => ENNReal.ofReal (D ω) := hDm.ennreal_ofReal
  have he1 : Integrable (fun ω => Real.exp (f ω)) P := by
    simp only [hexp]
    exact (integrable_withDensity_iff_integrable_smul' hDm' hfl).1 (hei.const_mul _)
  have he2 : ∫ ω, Real.exp (f ω) ∂P = 1 := by
    simp only [hexp]
    rw [← integral_withDensity_eq_integral_toReal_smul hDm' hfl]
    show ∫ ω, Real.exp c * _ ∂Q0 = 1
    rw [integral_const_mul, he, hc', ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hzero := ae_eq_zero_of_exp hfi hf0 he1 he2
  have hQQ : Q0 = Q := by
    rw [hQ]
    refine withDensity_congr_ae ?_
    filter_upwards [hzero] with ω hω
    have : -I ω - quadInt θ (n + 1) ω / 2 = M ω - c := by
      simp only [hf] at hω; linarith
    show ENNReal.ofReal (Real.exp _) = _
    rw [this, hM, hV]
    simp only [elim_ap]
  rw [← hQQ]
  exact ⟨hQ0p, _, hE'.brownian, hB'c, hpath'⟩

end Step

end IGBlueprint.Lib.N7_2Fin
