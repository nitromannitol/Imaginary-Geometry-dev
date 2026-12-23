import IGBlueprint.Lib.N5_3FinRecon

/-! The laws of the field with prescribed characters off two curves, as a kernel. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5ZR
open IGBlueprint.Lib.N4_7

/-- The characters of a field law at the tests off two chords. -/
def Chars (x : Curve × Curve) (m : ℂ → ℝ) (ν : Measure HField) : Prop :=
  ∀ s j, ob s ⊆ off2 x →
    ∫ u, Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂ν = gCF (off2 x) m (ψt s j)

/-- Pairs of chords of small dimension. -/
def ThinPair (d : ℝ) : Set (Curve × Curve) :=
  {x | dimH (H ∩ x.1.finiteTrace) ≤ ENNReal.ofReal d ∧ dimH (H ∩ x.2.finiteTrace) ≤ ENNReal.ofReal d}

theorem measurableSet_thinPair (d : ℝ) : MeasurableSet (ThinPair d) :=
  ((N4_7Meas.measurableSet_dimH_le d).preimage measurable_fst).inter
    ((N4_7Meas.measurableSet_dimH_le d).preimage measurable_snd)

theorem thinPair_dim {d s : ℝ} (hd : ENNReal.ofReal d < ENNReal.ofReal (2 - 2 * s))
    {x : Curve × Curve} (hx : x ∈ ThinPair d) :
    dimH (H ∩ (x.1.finiteTrace ∪ x.2.finiteTrace)) < ENNReal.ofReal (2 - 2 * s) := by
  rw [inter_union_distrib_left, dimH_union]
  exact (max_le hx.1 hx.2).trans_lt hd

/-- Uniqueness of the law off a pair. -/
theorem chars_unique {d s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hd : ENNReal.ofReal d < ENNReal.ofReal (2 - 2 * s)) {x : Curve × Curve} (hx : x ∈ ThinPair d)
    {μ ν : Measure HField} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ u ∂μ, NegSob s u) (hν : ∀ᵐ u ∂ν, NegSob s u) {m : ℂ → ℝ} (h1 : Chars x m μ)
    (h2 : Chars x m ν) : μ = ν :=
  law_unique ((isClosed_finiteTrace x.1).union (isClosed_finiteTrace x.2)) hs0 hs1
    (thinPair_dim hd hx) hμ hν fun s j hs => (h1 s j hs).trans (h2 s j hs).symm

/-- Integration of a fixed function against a varying law. -/
theorem measurable_integral_law {f : HField → ℂ} (hf : Measurable f) :
    Measurable fun ν : ProbabilityMeasure HField => ∫ u, f u ∂(ν : Measure HField) := by
  let κ : Kernel (ProbabilityMeasure HField) HField :=
    ⟨fun ν => (ν : Measure HField), measurable_subtype_coe⟩
  exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable

/-- **The kernel of field laws off two chords.** -/
theorem exists_field_kernel {g : (Curve × Curve) × ℂ → ℝ} (hg : Measurable g) {d s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hd : ENNReal.ofReal d < ENNReal.ofReal (2 - 2 * s))
    {S : Set HField} (hS : MeasurableSet S) (hSN : ∀ u ∈ S, NegSob s u) :
    ∃ N : Kernel (Curve × Curve) HField, IsMarkovKernel N ∧
      ∀ x ∈ ThinPair d, ∀ ν : Measure HField, IsProbabilityMeasure ν → (∀ᵐ u ∂ν, u ∈ S) →
        Chars x (fun z => g (x, z)) ν → N x = ν := by
  classical
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  have : StandardBorelSpace (ProbabilityMeasure HField) :=
    InteractingSLE.Exist.Param12.ProbabilityMeasure.standardBorelSpace
  have : Nonempty (ProbabilityMeasure HField) := ⟨⟨Measure.dirac 0, inferInstance⟩⟩
  let Ix := Finset (ℚ × ℚ × ℚ) × InteractingSLE.Restart.RatComb
  let E : Set ((Curve × Curve) × ProbabilityMeasure HField) :=
    {a | a.1 ∈ ThinPair d ∧ (a.2 : Measure HField) Sᶜ = 0}
  have hE : MeasurableSet E :=
    ((measurableSet_thinPair d).preimage measurable_fst).inter
      ((((Measure.measurable_coe hS.compl).comp measurable_subtype_coe).comp measurable_snd)
        (measurableSet_singleton 0))
  let θ : (Curve × Curve) × ProbabilityMeasure HField → Ix → ℂ := fun a i =>
    if ob i.1 ⊆ off2 a.1 then
      ∫ u, Complex.exp (Complex.I * (u (ψt i.1 i.2) : ℂ)) ∂(a.2 : Measure HField) else 0
  have hθ : Measurable θ := measurable_pi_iff.2 fun i => Measurable.ite
    ((measurableSet_ob_off i.1).preimage measurable_fst)
    ((measurable_integral_law (measurable_cexp _)).comp measurable_snd) measurable_const
  let τ : Curve × Curve → Ix → ℂ := fun x i =>
    if ob i.1 ⊆ off2 x then gCF (off2 x) (fun z => g (x, z)) (ψt i.1 i.2) else 0
  have hτ : Measurable τ := measurable_pi_iff.2 fun i => Measurable.ite (measurableSet_ob_off i.1)
    (measurable_gCF2 hg _) measurable_const
  let ψ : (Curve × Curve) × (Ix → ℂ) → ProbabilityMeasure HField := fun b =>
    if h : ∃ ν, (b.1, ν) ∈ E ∧ θ (b.1, ν) = b.2 then h.choose else Classical.arbitrary _
  have hψ : ∀ a ∈ E, a.2 = ψ (a.1, θ a) := by
    rintro ⟨x, ν⟩ ha
    have h : ∃ ν', (x, ν') ∈ E ∧ θ (x, ν') = θ (x, ν) := ⟨ν, ha, rfl⟩
    show ν = ψ (x, θ (x, ν))
    simp only [ψ]
    rw [dite_eq_left h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    have p1 : IsProbabilityMeasure (ν : Measure HField) := ν.2
    have p2 : IsProbabilityMeasure (h.choose : Measure HField) := h.choose.2
    refine Subtype.ext (law_unique (μ := (ν : Measure HField)) (ν := (h.choose : Measure HField)) ((isClosed_finiteTrace x.1).union (isClosed_finiteTrace x.2))
      hs0 hs1 (thinPair_dim hd ha.1) ?_ ?_ fun s j hs => ?_)
    · have : ∀ᵐ u ∂(ν : Measure HField), u ∈ S := ha.2
      exact this.mono hSN
    · have : ∀ᵐ u ∂(h.choose : Measure HField), u ∈ S := h1.2
      exact this.mono hSN
    · have h3 := congrFun h2 (s, j)
      simp only [θ] at h3
      have hs' : ob s ⊆ off2 x := hs
      rw [ite_eq_left hs', ite_eq_left hs'] at h3
      exact h3.symm
  obtain ⟨G, hG, hGE⟩ := AeFactor.exists_factor (measurable_fst.prodMk hθ) measurable_snd hE
    (ψ := ψ) hψ
  refine ⟨⟨fun x => (G (x, τ x) : Measure HField),
    measurable_subtype_coe.comp (hG.comp (measurable_id.prodMk hτ))⟩,
    ⟨fun x => (G (x, τ x)).2⟩, fun x hx ν hν hνS hc => ?_⟩
  have ha : (x, (⟨ν, hν⟩ : ProbabilityMeasure HField)) ∈ E := ⟨hx, hνS⟩
  have h1 := hGE _ ha
  have h2 : θ (x, ⟨ν, hν⟩) = τ x := by
    funext i
    simp only [θ, τ]
    split_ifs with h
    · exact hc i.1 i.2 h
    · rfl
  show (G (x, τ x) : Measure HField) = ν
  dsimp only at h1
  rw [h2] at h1
  rw [← h1]
  rfl

end IGBlueprint.Lib.N5_3Fin
