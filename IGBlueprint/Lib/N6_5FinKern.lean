import IGBlueprint.Lib.N6_5FinDens
import IGBlueprint.Lib.N6_5FinDis

/-!
# Node 6.5: kernels for the two pair laws
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin

section General
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]

/-- An almost everywhere measurable family of probability measures is almost everywhere a
kernel. -/
theorem kernel_of_ae {μ : Measure X} {F : X → Measure Y} (hF : AEMeasurable F μ)
    (hp : ∀ᵐ x ∂μ, IsProbabilityMeasure (F x)) :
    ∃ K : Kernel X Y, IsMarkovKernel K ∧ ∀ᵐ x ∂μ, K x = F x := by
  classical
  let y₀ : Y := Classical.arbitrary Y
  have hm := hF.measurable_mk
  have hS : MeasurableSet {x | hF.mk F x univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hm) (measurableSet_singleton _)
  let G : X → Measure Y := fun x => if hF.mk F x univ = 1 then hF.mk F x else Measure.dirac y₀
  have hG : Measurable G := Measurable.ite hS hm measurable_const
  refine ⟨⟨G, hG⟩, ⟨fun x => ?_⟩, ?_⟩
  · show IsProbabilityMeasure (G x)
    by_cases h : hF.mk F x univ = 1
    · simp only [G, ite_eq_left h]; exact ⟨h⟩
    · simp only [G, ite_eq_right h]; infer_instance
  · filter_upwards [hF.ae_eq_mk, hp] with x h1 h2
    show G x = F x
    have h3 : hF.mk F x univ = 1 := by rw [← h1]; exact h2.measure_univ
    simp only [G, ite_eq_left h3]
    exact h1.symm

omit [Nonempty Y] in
/-- The image of a pair law under a measurable involution of each coordinate. -/
theorem compProd_invol {μ : Measure X} [SFinite μ] {e : X → X} {f : Y → Y} (he : Measurable e)
    (hf : Measurable f) (hee : ∀ x, e (e x) = x) (η : Kernel X Y) [IsMarkovKernel η]
    [IsProbabilityMeasure μ] :
    (μ ⊗ₘ η).map (Prod.map e f) = μ.map e ⊗ₘ ((η.comap e he).map f) := by
  have p1 : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have m1 : IsMarkovKernel ((η.comap e he).map f) := Kernel.IsMarkovKernel.map _ hf
  have p2 : IsProbabilityMeasure ((μ ⊗ₘ η).map (Prod.map e f)) :=
    (Measure.isProbabilityMeasure_map_iff (he.prodMap hf).aemeasurable).2 inferInstance
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply (he.prodMap hf) (hA.prod hB), Measure.compProd_apply_prod hA hB,
    show Prod.map e f ⁻¹' (A ×ˢ B) = (e ⁻¹' A) ×ˢ (f ⁻¹' B) from rfl,
    Measure.compProd_apply_prod (he hA) (hf hB),
    setLIntegral_map hA (Kernel.measurable_coe _ hB) he]
  refine lintegral_congr fun x => ?_
  rw [Kernel.map_apply _ hf, Measure.map_apply hf hB, Kernel.comap_apply, hee]

omit [Nonempty Y] in
theorem withDensity_inv {μ : Measure Y} {f : Y → ℝ≥0∞} (hf : Measurable f) (h0 : ∀ y, f y ≠ 0)
    (h1 : ∀ y, f y ≠ ∞) : (μ.withDensity f).withDensity (fun y => (f y)⁻¹) = μ := by
  have hf' : Measurable fun y => (f y)⁻¹ := hf.inv
  rw [← withDensity_mul _ hf hf']
  conv_rhs => rw [← withDensity_one (μ := μ)]
  congr 1
  funext y
  exact ENNReal.mul_inv_cancel (h0 y) (h1 y)

end General

variable {PX QX : Measure Curve} [IsProbabilityMeasure PX] [IsProbabilityMeasure QX]
  {P Q : Measure (Curve × Curve)} {k b : ℝ} {w : Word} {σ : Side}

/-- The resampling law, for every curve. -/
def sample (k : ℝ) (w : Word) (b : ℝ) (σ : Side) (c : Curve) : Measure Curve :=
  open Classical in if h : Good c then N5_3Fin.resample k w b σ h else Measure.dirac default

theorem sample_eq {c : Curve} (h : Good c) : sample k w b σ c = N5_3Fin.resample k w b σ h :=
  dite_eq_left h

/-- The sum of two pair laws with equivalent kernels is read beside the first coordinate. -/
theorem dis_of {K : Kernel Curve Curve} [IsMarkovKernel K]
    (hg : ∀ᵐ x ∂(PX + QX), Good x) (hK : ∀ᵐ x ∂(PX + QX), K x = sample k w b σ x)
    (hP : P = PX ⊗ₘ K) {f : Curve × Curve → ℝ≥0∞} (hf : Measurable f) (f0 : ∀ p, f p ≠ 0)
    (hQ : Q = (QX ⊗ₘ K).withDensity f) (h1 : (P + Q).map Prod.fst = PX + QX) :
    Dis (P + Q) k w b σ := by
  refine ⟨by rw [h1]; exact hg, fun N hN => ?_⟩
  have e : ∀ N, MeasurableSet N → ((P + Q) N = 0 ↔ ((PX + QX) ⊗ₘ K) N = 0) := by
    intro N hN
    rw [Measure.compProd_add_left, Measure.add_apply, Measure.add_apply, add_eq_zero, add_eq_zero,
      hP, hQ]
    refine and_congr Iff.rfl ⟨fun h => weight_equiv hf f0 h, fun h =>
      withDensity_absolutelyContinuous _ _ h⟩
  rw [e N hN, h1, Measure.compProd_apply hN,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hN)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, hK] with x h2 h3 hx
    have h4 : K x (Prod.mk x ⁻¹' N) = 0 := h2
    rw [h3, sample_eq hx] at h4
    exact h4
  · filter_upwards [h, hK, hg] with x h2 h3 hx
    show K x (Prod.mk x ⁻¹' N) = 0
    rw [h3, sample_eq hx]
    exact h2 hx

omit [IsProbabilityMeasure PX] in
/-- **One kernel for the two pair laws.** The law `Q` is the image of a pair law with holder law
`μ` under the exchange `e` of the ends of both curves. -/
theorem common_kernel {μ : Measure Curve} [IsProbabilityMeasure μ] {e : Curve → Curve}
    (he : Measurable e) (hee : ∀ c, e (e c) = c) {T : Curve → ℝ}
    (mT : Measurable T) (T0 : ∀ y, 0 < T y) {N : ℝ} (hN : 0 < N) (κ η : Kernel Curve Curve)
    [IsMarkovKernel κ] [IsMarkovKernel η] (hκ : ∀ᵐ x ∂PX, κ x = sample k w b σ x)
    (hη : ∀ᵐ c ∂μ, (η c).map e = weight (sample k w b σ (e c)) fun y => T y / (N * T (e c)))
    (hQX : QX = μ.map e)
    (hp : ∀ᵐ x ∂(PX + QX), IsProbabilityMeasure (sample k w b σ x)) :
    ∃ K : Kernel Curve Curve, IsMarkovKernel K ∧ (∀ᵐ x ∂(PX + QX), K x = sample k w b σ x) ∧
      PX ⊗ₘ κ = PX ⊗ₘ K ∧ (μ ⊗ₘ η).map (Prod.map e e) =
        (QX ⊗ₘ K).withDensity
          fun p => ENNReal.ofReal (T p.2) * ENNReal.ofReal (1 / (N * T p.1)) := by
  set f : Curve → Curve → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (T y) * ENNReal.ofReal (1 / (N * T x)) with hf
  have mf : Measurable (Function.uncurry f) :=
    (mT.comp measurable_snd).ennreal_ofReal.mul
      ((measurable_const.div (measurable_const.mul (mT.comp measurable_fst))).ennreal_ofReal)
  have hpos : ∀ x, 0 < 1 / (N * T x) := fun x => one_div_pos.2 (mul_pos hN (T0 x))
  have f0 : ∀ x y, f x y ≠ 0 := fun x y => mul_ne_zero (ENNReal.ofReal_pos.2 (T0 y)).ne'
    (ENNReal.ofReal_pos.2 (hpos x)).ne'
  have f1 : ∀ x y, f x y ≠ ∞ := fun x y => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top
  have mfi : Measurable (Function.uncurry fun x y => (f x y)⁻¹) := mf.inv
  let κQ : Kernel Curve Curve := (η.comap e he).map e
  have mk1 : IsMarkovKernel κQ := Kernel.IsMarkovKernel.map _ he
  have h1 : ∀ᵐ x ∂QX, κQ x = (sample k w b σ x).withDensity (f x) := by
    rw [hQX]
    refine AeFactor.ae_map_of_ae he ?_
    filter_upwards [hη] with c hc
    show ((η.comap e he).map e) (e c) = _
    rw [Kernel.map_apply _ he, Kernel.comap_apply, hee, hc]
    refine withDensity_congr_ae (Eventually.of_forall fun y => ?_)
    show ENNReal.ofReal _ = _ * _
    rw [← ENNReal.ofReal_mul (T0 y).le, mul_one_div]
  have h2 : ∀ᵐ x ∂QX, sample k w b σ x = κQ.withDensity (fun x y => (f x y)⁻¹) x := by
    filter_upwards [h1] with x hx
    rw [Kernel.withDensity_apply _ mfi, hx]
    exact (withDensity_inv (mf.comp measurable_prodMk_left) (f0 x) (f1 x)).symm
  have hae : AEMeasurable (sample k w b σ) (PX + QX) :=
    aemeasurable_add_measure_iff.2 ⟨⟨κ, κ.measurable, hκ.mono fun _ h => h.symm⟩,
      ⟨_, Kernel.measurable _, h2⟩⟩
  obtain ⟨K, hK, hKe⟩ := kernel_of_ae hae hp
  obtain ⟨k1, k2⟩ := ae_add_measure_iff.1 hKe
  refine ⟨K, hK, hKe, Measure.compProd_congr ?_, ?_⟩
  · filter_upwards [hκ, k1] with x h3 h4 using h3.trans h4.symm
  · have sK : IsSFiniteKernel (K.withDensity f) := Kernel.IsSFiniteKernel.withDensity _ f1
    rw [compProd_invol he he hee, ← hQX, ← Measure.compProd_withDensity mf]
    refine Measure.compProd_congr ?_
    filter_upwards [h1, k2] with x h3 h4
    rw [Kernel.withDensity_apply _ mf, h4]
    exact h3

end IGBlueprint.Lib.N6_5Fin
