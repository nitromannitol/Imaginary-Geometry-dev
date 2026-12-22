import IGBlueprint.Lib.N5_3FinChar
import IGBlueprint.Lib.N4_7Inv
import IGBlueprint.Lib.N4_7Meas
import IGBlueprint.Lib.N4_7Reg
import IGBlueprint.Lib.N37_3
import IGBlueprint.Lib.AeFactor
import InteractingSLE.Spec.Exist.Param12LimitGiry

/-! A field law is determined by its characters at the tests supported off a thin closed set, and
the laws with prescribed characters off two curves form a measurable kernel. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5ZR
open IGBlueprint.Lib.N4_7

theorem measurable_mkPatch (V : Window) : Measurable fun T : Fld V => (⟨V, T⟩ : Patch) := by
  refine measurable_comap_iff.2 ?_
  refine measurable_const.prodMk (measurable_pi_iff.2 fun φ => ?_)
  by_cases h : tsupport (φ : ℂ → ℝ) ⊆ points V
  · have e : (fun T : Fld V => Patch.read ⟨V, T⟩ φ) = fun T => T (asTest V φ) :=
      funext fun T => ite_eq_left h
    show Measurable fun T : Fld V => Patch.read ⟨V, T⟩ φ
    rw [e]; exact LQGMetric.measurable_distOn_apply _
  · have e : (fun T : Fld V => Patch.read ⟨V, T⟩ φ) = fun _ => 0 := funext fun T => ite_eq_right h
    show Measurable fun T : Fld V => Patch.read ⟨V, T⟩ φ
    rw [e]; exact measurable_const

/-- Equal characters at the countable family inside an open set give equal characters at every test
of the open set. -/
theorem char_eq_all {W : Set ℂ} (hWo : IsOpen W) (hWH : W ⊆ QuantumZipper.H) {μ ν : Measure HField}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s j, ob s ⊆ W → ∫ u, Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂μ =
      ∫ u, Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂ν)
    (Φ : HTest) (hΦ : tsupport (Φ : ℂ → ℝ) ⊆ W) :
    ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂μ = ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂ν := by
  obtain ⟨s, hKs, hsW⟩ := exists_ob hWo Φ.hasCompactSupport.isCompact hΦ
  have hobW : ob s ⊆ W := (ob_sub_Kc s).trans hsW
  have h1 := map_eq_of_char s (fun j => h s j hobW) (fun _ : Unit => Φ)
    fun _ z hz => ⟨hKs hz, hWH (hΦ hz)⟩
  have hE : Measurable fun (u : HField) (_ : Unit) => u Φ :=
    measurable_pi_iff.2 fun _ => LQGMetric.measurable_distOn_apply _
  have hF : Measurable fun x : Unit → ℝ => Complex.exp (Complex.I * (x () : ℂ)) :=
    Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (measurable_pi_apply _)))
  have h2 := congrArg (fun ρ => ∫ x : Unit → ℝ, Complex.exp (Complex.I * (x () : ℂ)) ∂ρ) h1
  simpa only [integral_map hE.aemeasurable hF.aestronglyMeasurable] using h2

/-- **A field law is determined off a thin closed set.** -/
theorem law_unique {K : Set ℂ} (hK : IsClosed K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hdim : dimH (H ∩ K) < ENNReal.ofReal (2 - 2 * s)) {μ ν : Measure HField}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : ∀ᵐ u ∂μ, NegSob s u)
    (hν : ∀ᵐ u ∂ν, NegSob s u)
    (h : ∀ t j, ob t ⊆ H \ K → ∫ u, Complex.exp (Complex.I * (u (ψt t j) : ℂ)) ∂μ =
      ∫ u, Complex.exp (Complex.I * (u (ψt t j) : ℂ)) ∂ν) : μ = ν := by
  have hWo : IsOpen (H \ K) := QuantumZipper.isOpen_H.sdiff hK
  have e0 : points hWin \ (H ∩ K) = H \ K := by
    show H \ (H ∩ K) = H \ K
    exact Set.ext fun z => ⟨fun h => ⟨h.1, fun hk => h.2 ⟨h.1, hk⟩⟩, fun h => ⟨h.1, fun hk => h.2 hk.2⟩⟩
  obtain ⟨R, hR, hRe⟩ := N4_7Inv.conj3 s hWin hs0 hs1
  set V : Window := win (points hWin \ (H ∩ K)) with hVdef
  have hVs : (V : Set ℂ) = H \ K := by
    show interior (points hWin \ (H ∩ K)) = _
    rw [e0]; exact hWo.interior_eq
  have hVH : V ≤ hWin := fun z hz => by
    have : z ∈ (V : Set ℂ) := hz
    rw [hVs] at this; exact this.1
  have hr : Measurable (restrictField V : HField → Fld V) := N37_3.measurable_restrictField hVH
  have hm : μ.map (restrictField V) = ν.map (restrictField V) := by
    refine InteractingSLE.Restart.ext_of_integral_cexp_ratComb fun k => ?_
    rw [integral_map hr.aemeasurable (measurable_cexp_apply _).aestronglyMeasurable,
      integral_map hr.aemeasurable (measurable_cexp_apply _).aestronglyMeasurable]
    simp only [restrictField_apply hVH]
    refine char_eq_all hWo sdiff_subset h _ ?_
    have e : (asTest hWin (InteractingSLE.Restart.ratComb V k) : ℂ → ℝ) =
        InteractingSLE.Restart.ratComb V k := funext fun z => asTest_apply hVH _ z
    rw [e, ← hVs]
    exact (InteractingSLE.Restart.ratComb V k).tsupport_subset
  have hG : Measurable fun T : Fld V => R ⟨V, T⟩ := hR.comp (measurable_mkPatch V)
  have key : ∀ {ρ : Measure HField}, (∀ᵐ u ∂ρ, NegSob s u) →
      (ρ.map (restrictField V)).map (fun T => R ⟨V, T⟩) = ρ := by
    intro ρ hρ
    rw [Measure.map_map hG hr]
    conv_rhs => rw [← Measure.map_id (μ := ρ)]
    refine Measure.map_congr ?_
    filter_upwards [hρ] with u hu
    exact hRe (H ∩ K) inter_subset_left (by rw [e0]; exact hWo) hdim u hu
  rw [← key hμ, ← key hν, hm]

/-! ### Two curves -/

/-- The complement of two chords. -/
def off2 (x : Curve × Curve) : TopologicalSpace.Opens ℂ :=
  ⟨H \ (x.1.finiteTrace ∪ x.2.finiteTrace),
    QuantumZipper.isOpen_H.sdiff ((isClosed_finiteTrace x.1).union (isClosed_finiteTrace x.2))⟩

theorem off2_sub (x : Curve × Curve) : (off2 x : Set ℂ) ⊆ QuantumZipper.H := sdiff_subset

theorem measurableSet_ob_off (s : Finset (ℚ × ℚ × ℚ)) :
    MeasurableSet {x : Curve × Curve | ob s ⊆ off2 x} := by
  by_cases hs : ob s ⊆ H
  · have e : {x : Curve × Curve | ob s ⊆ off2 x} =
        (Prod.fst ⁻¹' {c : Curve | (c.finiteTrace ∩ ob s).Nonempty}ᶜ) ∩
          (Prod.snd ⁻¹' {c : Curve | (c.finiteTrace ∩ ob s).Nonempty}ᶜ) := by
      ext x
      constructor
      · intro h
        exact ⟨fun ⟨z, hz, hz'⟩ => (h hz').2 (Or.inl hz), fun ⟨z, hz, hz'⟩ => (h hz').2 (Or.inr hz)⟩
      · rintro ⟨h1, h2⟩ z hz
        exact ⟨hs hz, fun h => h.elim (fun h => h1 ⟨z, h, hz⟩) fun h => h2 ⟨z, h, hz⟩⟩
    rw [e]
    exact ((measurableSet_meet (isOpen_ob s)).compl.preimage measurable_fst).inter
      ((measurableSet_meet (isOpen_ob s)).compl.preimage measurable_snd)
  · have e : {x : Curve × Curve | ob s ⊆ off2 x} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x h => hs (h.trans sdiff_subset)
    rw [e]; exact MeasurableSet.empty

section
attribute [local instance] PathMeasurable.sph_borel

theorem measurable_union2 : Measurable[_, InteractingSLE.hittingSigma]
    fun x : Curve × Curve => x.1.finiteTrace ∪ x.2.finiteTrace := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, -, rfl⟩
  have e : (fun x : Curve × Curve => x.1.finiteTrace ∪ x.2.finiteTrace) ⁻¹'
      {S : Set ℂ | (S ∩ U).Nonempty} =
      (Prod.fst ⁻¹' {c : Curve | (c.finiteTrace ∩ U).Nonempty}) ∪
        (Prod.snd ⁻¹' {c : Curve | (c.finiteTrace ∩ U).Nonempty}) := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_union, union_inter_distrib_right, union_nonempty]
  rw [e]
  exact ((measurableSet_meet hU).preimage measurable_fst).union
    ((measurableSet_meet hU).preimage measurable_snd)

/-- The covariance off two chords is measurable. -/
theorem measurable_cov2 (Φ Ψ : HTest) :
    Measurable fun x : Curve × Curve => QuantumZipper.zeroGFFTestCov (off2 x) Φ Ψ := by
  have h := Measurable.comp (InteractingSLE.LocalSets.measurable_zeroGFFTestCov_compl Φ Ψ)
    measurable_union2
  have e : (fun x : Curve × Curve => QuantumZipper.zeroGFFTestCov (off2 x) Φ Ψ) =
      (fun S : Set ℂ => QuantumZipper.zeroGFFTestCov
        (QuantumZipper.H \ InteractingSLE.LocalSets.relClosureH S) Φ Ψ) ∘
        fun x : Curve × Curve => x.1.finiteTrace ∪ x.2.finiteTrace := by
    funext x
    have hc := (isClosed_finiteTrace x.1).union (isClosed_finiteTrace x.2)
    have h1 : QuantumZipper.H \ InteractingSLE.LocalSets.relClosureH
        (x.1.finiteTrace ∪ x.2.finiteTrace) = off2 x := by
      ext z
      simp only [InteractingSLE.LocalSets.relClosureH, Set.mem_sdiff, Set.mem_inter_iff]
      constructor
      · rintro ⟨hz, h2⟩
        exact ⟨hz, fun h => h2 ⟨hz, subset_closure ⟨h, hz⟩⟩⟩
      · rintro ⟨hz, h2⟩
        exact ⟨hz, fun h => h2 ((closure_minimal inter_subset_left hc) h.2)⟩
    simp only [Function.comp_apply, h1]
  rw [e]
  exact h
end

/-- The Gaussian characters off two chords are measurable when the mean is. -/
theorem measurable_gCF2 {g : (Curve × Curve) × ℂ → ℝ} (hg : Measurable g) (Φ : HTest) :
    Measurable fun x : Curve × Curve => gCF (off2 x) (fun z => g (x, z)) Φ := by
  have h1 : Measurable fun x : Curve × Curve => ∫ z, g (x, z) * Φ z := by
    refine InteractingSLE.Coupling.measurable_integral_param (?_ :
      Measurable fun p : ℂ × (Curve × Curve) => g (p.2, p.1) * Φ p.1)
    exact (hg.comp (measurable_snd.prodMk measurable_fst)).mul
      (Φ.continuous.measurable.comp measurable_fst)
  unfold gCF
  exact Complex.measurable_exp.comp ((measurable_const.mul (Complex.measurable_ofReal.comp h1)).sub
    (Complex.measurable_ofReal.comp ((measurable_cov2 Φ Φ).const_mul _)))

end IGBlueprint.Lib.N5_3Fin
