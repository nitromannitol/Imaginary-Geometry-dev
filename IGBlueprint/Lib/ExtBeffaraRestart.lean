import IGBlueprint.Lib.ExtBeffaraMass
import QuantumZipper.Proofs.RS.TraceMain
import QuantumZipper.Proofs.RS.GenerationBasic
import InteractingSLE.Spec.Dimension.Transfer

/-!
# Independent restarts

The occupation event for the driver restarted at the times `0, 2, 4, …` occurs almost surely at some
restart, and then the whole trace has dimension at least `a`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtBeffara

open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
  UnzipInvariance

section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit mΩ in
theorem shiftB_shiftB (B : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) :
    shiftB (shiftB B s) t = shiftB B (s + t) := by
  funext u ω; simp [shiftB, add_assoc]

/-- **Failure at `n` independent restarts.** -/
theorem prob_none_le {κ r δ Λ c L p : ℝ}
    (h : ∀ {B : ℝ≥0 → Ω → ℝ}, IsBrownianReal B P → (∀ ω, Continuous (B · ω)) →
      (∀ t, Measurable (B t)) → (∀ ω, B 0 ω = 0) →
      ENNReal.ofReal p ≤ P {ω | Often κ r δ Λ c L (drive κ B ω)}) (n : ℕ) :
    ∀ {B : ℝ≥0 → Ω → ℝ}, IsBrownianReal B P → (∀ ω, Continuous (B · ω)) →
      (∀ t, Measurable (B t)) → (∀ ω, B 0 ω = 0) →
      P {ω | ∀ k < n, ¬ Often κ r δ Λ c L (drive κ (shiftB B (2 * k : ℕ)) ω)} ≤
        (1 - ENNReal.ofReal p) ^ n := by
  induction n with
  | zero => intro B _ _ _ _; simpa using prob_le_one
  | succ n ih =>
    intro B hB hBc hBm hB0
    set G₀ := {ω | ¬ Often κ r δ Λ c L (drive κ B ω)} with hG₀
    set G₁ := {ω | ∀ k < n, ¬ Often κ r δ Λ c L (drive κ (shiftB (shiftB B 2) (2 * k : ℕ)) ω)}
      with hG₁
    have h00 : shiftB B 0 = B := by funext u ω; simp [shiftB, hB0]
    have e : {ω | ∀ k < n + 1, ¬ Often κ r δ Λ c L (drive κ (shiftB B (2 * k : ℕ)) ω)} =
        G₁ ∩ G₀ := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, hG₀, hG₁]
      constructor
      · intro hω
        refine ⟨fun k hk => ?_, ?_⟩
        · have := hω (k + 1) (by omega)
          rw [shiftB_shiftB]
          have e2 : (2 : ℝ≥0) + ((2 * k : ℕ) : ℝ≥0) = ((2 * (k + 1) : ℕ) : ℝ≥0) := by
            push_cast; ring
          rw [e2]; exact this
        · have := hω 0 (by omega)
          simpa [h00] using this
      · rintro ⟨h1, h2⟩ k hk
        rcases k with _ | k
        · simpa [h00] using h2
        · have := h1 k (by omega)
          rw [shiftB_shiftB] at this
          have e2 : (2 : ℝ≥0) + ((2 * k : ℕ) : ℝ≥0) = ((2 * (k + 1) : ℕ) : ℝ≥0) := by
            push_cast; ring
          rwa [e2] at this
    have hsc := shiftB_cont hBc (2 : ℝ≥0)
    have hs0 := shiftB_zero (B := B) (2 : ℝ≥0)
    have hind := (isBrownianReal_shift_indep hB κ 2).2.1
    have hm1 : MeasurableSet[MeasurableSpace.comap (fun ω u => shiftB B 2 u ω) inferInstance] G₁ := by
      have e1 : G₁ = ⋂ k : ℕ, ⋂ _ : k < n,
          {ω | Often κ r δ Λ c L (drive κ (shiftB (shiftB B 2) (2 * k : ℕ)) ω)}ᶜ := by
        ext ω; simp [hG₁]
      rw [e1]
      refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.compl ?_
      refine measurableSet_often
        (mΩ := MeasurableSpace.comap (fun ω u => shiftB B 2 u ω) inferInstance)
        (fun u => ?_) (shiftB_cont hsc _) (shiftB_zero _) κ r δ Λ c L
      refine shiftB_meas (mΩ := MeasurableSpace.comap (fun ω u => shiftB B 2 u ω) inferInstance)
        (fun v => ?_) _ u
      exact (measurable_pi_apply v).comp (comap_measurable (fun ω u => shiftB B 2 u ω))
    have hm0 : MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic (2 : ℝ≥0)) => B r ω)
        inferInstance] G₀ := by
      have e1 : G₀ = {ω | Often κ r δ Λ c L (drive κ (stopB B 2) ω)}ᶜ := by
        ext ω
        refine not_congr (often_congr (continuous_drive_path (hBc ω)) (drive_zero (hB0 ω))
          (continuous_drive_path ((hBc ω).comp (continuous_id.min continuous_const)))
          (drive_zero (by simp [stopB, hB0])) (drive_stopB_eqOn κ B 2 ω))
      rw [e1]
      refine MeasurableSet.compl (measurableSet_often
        (mΩ := MeasurableSpace.comap (fun ω (r : Set.Iic (2 : ℝ≥0)) => B r ω) inferInstance)
        (B := stopB B 2) (fun u => ?_)
        (fun ω => (hBc ω).comp (continuous_id.min continuous_const))
        (fun ω => by simp [stopB, hB0]) κ r δ Λ c L)
      exact (measurable_pi_apply (⟨min u 2, mem_Iic.2 (min_le_right u 2)⟩ : Set.Iic (2 : ℝ≥0))).comp
        (comap_measurable (fun ω (r : Set.Iic (2 : ℝ≥0)) => B r ω))
    have hmul : P (G₁ ∩ G₀) = P G₁ * P G₀ := (Indep_iff _ _ P).1 hind _ _ hm1 hm0
    rw [e, hmul, pow_succ]
    refine mul_le_mul' (ih (isBrownianReal_shift_indep hB κ 2).1 hsc (shiftB_meas hBm 2) hs0) ?_
    have hmO := measurableSet_often hBm hBc hB0 κ r δ Λ c L
    have : G₀ = {ω | Often κ r δ Λ c L (drive κ B ω)}ᶜ := rfl
    rw [this, prob_compl_eq_one_sub hmO]
    exact tsub_le_tsub_left (h hB hBc hBm hB0) _

/-- **Some restart succeeds.** -/
theorem ae_exists_often {κ r δ Λ c L p : ℝ} (hp : 0 < p)
    (h : ∀ {B : ℝ≥0 → Ω → ℝ}, IsBrownianReal B P → (∀ ω, Continuous (B · ω)) →
      (∀ t, Measurable (B t)) → (∀ ω, B 0 ω = 0) →
      ENNReal.ofReal p ≤ P {ω | Often κ r δ Λ c L (drive κ B ω)})
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ t, Measurable (B t)) (hB0 : ∀ ω, B 0 ω = 0) :
    ∀ᵐ ω ∂P, ∃ k : ℕ, Often κ r δ Λ c L (drive κ (shiftB B (2 * k : ℕ)) ω) := by
  have hle : ∀ n : ℕ, P {ω | ¬ ∃ k : ℕ, Often κ r δ Λ c L (drive κ (shiftB B (2 * k : ℕ)) ω)} ≤
      (1 - ENNReal.ofReal p) ^ n := fun n => by
    refine le_trans (measure_mono ?_) (prob_none_le h n hB hBc hBm hB0)
    intro ω hω k _ hk
    exact hω ⟨k, hk⟩
  have hlt : 1 - ENNReal.ofReal p < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.2 hp).ne'
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle) zero_le

end

/-- The real line has dimension at most one. -/
theorem dimH_real_line_le : dimH {z : ℂ | z.im = 0} ≤ 1 := by
  have e : {z : ℂ | z.im = 0} = (fun x : ℝ => (x : ℂ)) '' univ := by
    ext z
    constructor
    · intro hz; exact ⟨z.re, mem_univ _, Complex.ext (by simp) (by simpa using (Eq.symm hz))⟩
    · rintro ⟨x, _, rfl⟩; simp
  rw [e, Complex.isometry_ofReal.dimH_image, Real.dimH_univ]

/-- A trace approximated from `ℍ` stays in the closed half-plane. -/
theorem mem_Hbar_of_tendsto {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t)
    {p : ℂ} (h : Tendsto (fun y : ℝ => fwdMapInv W t (y * Complex.I)) (𝓝[>] 0) (𝓝 p)) :
    0 ≤ p.im := by
  refine ge_of_tendsto ((Complex.continuous_im.tendsto p).comp h) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (show 0 < (fwdMapInv W t (y * Complex.I)).im from
    fwdMapInv_mem_H hW hW0 ht (mulI_mem hy)).le

/-- A power rate gives convergence. -/
theorem tendsto_of_rate {f : ℝ → ℂ} {p : ℂ} {C e : ℝ} (he : 0 < e)
    (h : ∀ y ∈ Ioc (0 : ℝ) 1, ‖f y - p‖ ≤ C * y ^ e) : Tendsto f (𝓝[>] 0) (𝓝 p) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun y : ℝ => C * y ^ e) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto
    rw [Real.zero_rpow he.ne'] at h2
    simpa using (h2.mono_left nhdsWithin_le_nhds).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with y hy using h y hy

/-- **Transfer of dimension to the whole trace.** -/
theorem dimH_transfer {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {s : ℝ} (hs : 0 ≤ s)
    {γ : ℝ → ℂ} (hγ : ∀ u ∈ Icc (1 : ℝ) 2,
      Tendsto (fun y : ℝ => fwdMapInv (shiftDrive W s) u (y * Complex.I)) (𝓝[>] 0) (𝓝 (γ u)))
    {a : ℝ≥0∞} (ha : 1 < a) (h : a ≤ dimH (γ '' Icc 1 2)) : a ≤ dimH (trace W '' Ici 0) := by
  have hWs := continuous_shiftDrive hW s
  have hWs0 := shiftDrive_zero W s
  set E := γ '' Icc 1 2 ∩ H with hE
  have hsub : γ '' Icc 1 2 ⊆ E ∪ {z : ℂ | z.im = 0} := by
    rintro _ ⟨u, hu, rfl⟩
    have h0 := mem_Hbar_of_tendsto hWs hWs0 (by linarith [hu.1]) (hγ u hu)
    rcases h0.eq_or_lt with h1 | h1
    · exact Or.inr h1.symm
    · exact Or.inl ⟨⟨u, hu, rfl⟩, h1⟩
  have h1 := h.trans (dimH_mono hsub)
  rw [dimH_union, le_max_iff] at h1
  have hEa : a ≤ dimH E := h1.resolve_right fun h2 =>
    absurd (h2.trans dimH_real_line_le) (not_le.2 ha)
  refine hEa.trans ?_
  have hEH : E ⊆ H := inter_subset_right
  have himg : E = fwdMap W s '' (fwdMapInv W s '' E) := by
    rw [image_image]
    exact ((image_congr fun z hz => fwdMap_fwdMapInv hW hW0 hs (hEH hz)).trans (image_id' E)).symm
  rw [himg]
  refine (InteractingSLE.Dimension.dimH_image_le_of_differentiableOn
    (isOpen_compl_fwdHull hW hs) (differentiableOn_fwdMap hW hs) ?_).trans (dimH_mono ?_)
  · rintro _ ⟨z, hz, rfl⟩
    exact fwdMapInv_mem_compl_fwdHull hW hW0 hs (hEH hz)
  · rintro _ ⟨_, ⟨⟨u, hu, rfl⟩, hz⟩, rfl⟩
    have hu0 : 0 ≤ u := by linarith [hu.1]
    exact ⟨s + u, add_nonneg hs hu0, (trace_add_of_tendsto_shift hW hW0 hs hu0 hz (hγ u hu)).2.2⟩

end IGBlueprint.Lib.ExtBeffara
