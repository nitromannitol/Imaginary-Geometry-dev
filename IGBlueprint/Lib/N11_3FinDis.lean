import IGBlueprint.Lib.N11_3FinVer
import Mathlib.Probability.Kernel.CondDistrib

/-! # Node 11.3: disintegrations

`dominated`: a measure on a product whose first marginal is below `β` is `β` followed by a kernel of mass at most one.
`fibre_low`: a lower bound of the mass of the kernel on the fibres of a map. `lift`: the measure on the records with a
given marginal and the conditional laws of a second measure. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_3Fin

variable {X Y U : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]

theorem mk_meas (x : X) : Measurable (Prod.mk x : Y → X × Y) := measurable_prodMk_left

theorem dominated [StandardBorelSpace Y] [Nonempty Y] {β : Measure X} [IsFiniteMeasure β] {Θ : Measure (X × Y)} [IsFiniteMeasure Θ]
    (h : Θ.map Prod.fst ≤ β) : ∃ κ : X → Measure Y, Measurable κ ∧ (∀ x, κ x univ ≤ 1) ∧
      β.bind (fun x => (κ x).map (Prod.mk x)) = Θ ∧
      ∀ S, MeasurableSet S → ∫⁻ x in S, κ x univ ∂β = Θ.map Prod.fst S := by
  have hfst : Θ.fst = Θ.map Prod.fst := rfl
  set D : X → ℝ≥0∞ := fun x => min ((Θ.fst).rnDeriv β x) 1 with hD
  have hDm : Measurable D := (Measure.measurable_rnDeriv _ _).min measurable_const
  have hDe : β.withDensity D = Θ.fst := by
    rw [← Measure.withDensity_rnDeriv_eq Θ.fst β (Measure.absolutelyContinuous_of_le h)]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_le_one_of_le (hfst ▸ h)] with x hx
    exact min_eq_left hx
  have hκ : Measurable fun x => D x • Θ.condKernel x := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact hDm.mul (Kernel.measurable_coe _ hs)
  have hb : Measurable fun x => (D x • Θ.condKernel x).map (Prod.mk x : Y → X × Y) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have e : (fun x => (D x • Θ.condKernel x).map (Prod.mk x : Y → X × Y) s) =
        fun x => D x * Θ.condKernel x (Prod.mk x ⁻¹' s) := funext fun x => by
      rw [Measure.map_apply (mk_meas x) hs, Measure.smul_apply, smul_eq_mul]
    rw [e]
    exact hDm.mul (Kernel.measurable_kernel_prodMk_left hs)
  refine ⟨fun x => D x • Θ.condKernel x, hκ, fun x => ?_, ?_, fun S hS => ?_⟩
  · rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact min_le_right _ _
  · refine Measure.ext fun s hs => ?_
    rw [Measure.bind_apply hs hb.aemeasurable]
    conv_rhs => rw [← Θ.disintegrate Θ.condKernel, Measure.compProd_apply hs, ← hDe]
    rw [lintegral_withDensity_eq_lintegral_mul _ hDm (Kernel.measurable_kernel_prodMk_left hs)]
    refine lintegral_congr fun x => ?_
    rw [Measure.map_apply (mk_meas x) hs, Measure.smul_apply, smul_eq_mul]; rfl
  · rw [← hfst, ← hDe, withDensity_apply _ hS]
    refine lintegral_congr fun x => ?_
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]

theorem graph [StandardBorelSpace U] [Nonempty U] {η : Measure U} [IsFiniteMeasure η] {f : U → X} (hf : Measurable f) :
    (η.map f) ⊗ₘ (condDistrib id f η) = η.map fun u => (f u, u) :=
  compProd_map_condDistrib (Y := id) (X := f) (μ := η) hf.aemeasurable aemeasurable_id

theorem graph_meas {f : U → X} (hf : Measurable f) : Measurable fun u => (f u, u) := hf.prodMk measurable_id

/-- **The lower bound on a fibre.** -/
theorem fibre_low [StandardBorelSpace U] [StandardBorelSpace X] {η : Measure U} [IsFiniteMeasure η] {f : U → X}
    (hf : Measurable f) {q : U → ℝ≥0∞} (hq : Measurable q) {m : X → ℝ≥0∞} (hm : Measurable m) {c p : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ S, MeasurableSet S → c * ∫⁻ u in f ⁻¹' S, q u ∂η ≤ ∫⁻ x in S, m x ∂(η.map f)) {Q R : U → Prop} {O : X → Prop}
    (h1 : ∀ᵐ u ∂η, Q u → p ≤ q u) (h2 : ∀ᵐ u ∂η, R u) (h3 : ∀ x, O x → ∀ u, R u → f u = x → Q u) :
    ∀ᵐ x ∂(η.map f), O x → c * p ≤ m x := by
  rcases isEmpty_or_nonempty U with hU | hU
  · have : η = 0 := Measure.eq_zero_of_isEmpty η
    simp [this]
  set κ : Kernel X U := condDistrib id f η with hκ
  have hj : (η.map f) ⊗ₘ κ = η.map fun u => (f u, u) := graph hf
  have hgm : Measurable fun u : U => (f u, u) := graph_meas hf
  have hae : ∀ {P : U → Prop}, (∀ᵐ u ∂η, P u) → ∀ᵐ x ∂(η.map f), ∀ᵐ u ∂κ x, P u ∧ f u = x := by
    intro P hP
    refine Measure.ae_ae_of_ae_compProd (p := fun z : X × U => P z.2 ∧ f z.2 = z.1) ?_
    rw [hj]
    have h4 : MeasurableSet {z : X × U | f z.2 = z.1} := measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst
    obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (s := {u | ¬ P u}) hP
    have h5 : ∀ᵐ z ∂(η.map fun u => (f u, u)), z.2 ∉ T ∧ f z.2 = z.1 := by
      refine (ae_map_iff (p := fun z : X × U => z.2 ∉ T ∧ f z.2 = z.1) hgm.aemeasurable
        (((measurable_snd hTm).compl).inter h4)).2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hT0] with u hu using ⟨hu, rfl⟩
    filter_upwards [h5] with z hz
    exact ⟨by_contra fun h => hz.1 (hT h), hz.2⟩
  have hhm : Measurable fun x => ∫⁻ u, q u ∂κ x := hq.lintegral_kernel
  have h6 : (fun x => c * ∫⁻ u, q u ∂κ x) ≤ᵐ[η.map f] m := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hhm.const_mul c) fun S hS _ => ?_
    refine le_trans (le_of_eq ?_) (h S hS)
    rw [lintegral_const_mul _ hhm]
    congr 1
    have e1 : ∫⁻ z in S ×ˢ univ, q z.2 ∂((η.map f) ⊗ₘ κ) = ∫⁻ x in S, ∫⁻ u in univ, q u ∂κ x ∂(η.map f) :=
      Measure.setLIntegral_compProd (hq.comp measurable_snd) hS MeasurableSet.univ
    simp only [Measure.restrict_univ] at e1
    rw [← e1, hj, setLIntegral_map (f := fun z : X × U => q z.2) (g := fun u => (f u, u)) (hS.prod MeasurableSet.univ) (hq.comp measurable_snd) hgm]
    congr 2
    ext u; simp
  filter_upwards [hae h1, hae h2, h6] with x a1 a2 a3 hO
  refine le_trans ?_ a3
  refine mul_le_mul_right ?_ c
  calc p = ∫⁻ _, p ∂κ x := by simp
    _ ≤ ∫⁻ u, q u ∂κ x := lintegral_mono_ae (by
      filter_upwards [a1, a2] with u b1 b2
      exact b1.1 (h3 x hO u b2.1 b2.2))

theorem Near.bind {M : ℝ} {ν μ : Measure X} (h : Near M ν μ) (κ : Kernel X Y) : Near M (ν.bind κ) (μ.bind κ) := by
  have key : ∀ {ν μ : Measure X}, ν ≤ ENNReal.ofReal (Real.exp M) • μ → ∀ s, MeasurableSet s →
      ν.bind κ s ≤ ENNReal.ofReal (Real.exp M) * μ.bind κ s := fun {ν μ} h s hs => by
    rw [Measure.bind_apply hs κ.measurable.aemeasurable, Measure.bind_apply hs κ.measurable.aemeasurable, ← smul_eq_mul,
      ← lintegral_smul_measure]
    exact lintegral_mono' h le_rfl
  exact .of_le (key h.1) (key h.2)

/-- The conditional laws of `Θ` given `f`, with the marginal `η`. -/
def lift [StandardBorelSpace Y] [Nonempty Y] (Θ : Measure Y) [IsFiniteMeasure Θ] (f : Y → X) (η : Measure X) : Measure Y :=
  η.bind (condDistrib id f Θ)

theorem lift_self [StandardBorelSpace Y] [Nonempty Y] {Θ : Measure Y} [IsFiniteMeasure Θ] {f : Y → X} (hf : Measurable f) :
    lift Θ f (Θ.map f) = Θ := by
  have hj : (Θ.map f) ⊗ₘ (condDistrib id f Θ) = Θ.map fun u => (f u, u) := graph hf
  have h1 := congrArg Measure.snd hj
  rw [Measure.snd_compProd] at h1
  unfold lift
  rw [h1, Measure.snd, Measure.map_map measurable_snd (graph_meas hf)]
  exact Measure.map_id

theorem lift_near [StandardBorelSpace Y] [Nonempty Y] {Θ : Measure Y} [IsFiniteMeasure Θ] {f : Y → X} {M : ℝ} {η η' : Measure X}
    (h : Near M η η') : Near M (lift Θ f η) (lift Θ f η') := h.bind _

/-- The marginal of the lift. -/
theorem lift_map [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace X] {Θ : Measure Y} [IsFiniteMeasure Θ] {f : Y → X}
    (hf : Measurable f) {η : Measure X} (h : η ≪ Θ.map f) : (lift Θ f η).map f = η := by
  set κ : Kernel X Y := condDistrib id f Θ with hκ
  have hj : (Θ.map f) ⊗ₘ κ = Θ.map fun u => (f u, u) := graph hf
  have h4 : MeasurableSet {z : X × Y | f z.2 = z.1} := measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst
  have h5 : ∀ᵐ x ∂(Θ.map f), ∀ᵐ u ∂κ x, f u = x := by
    refine Measure.ae_ae_of_ae_compProd (p := fun z : X × Y => f z.2 = z.1) ?_
    rw [hj]
    exact (ae_map_iff (p := fun z : X × Y => f z.2 = z.1) (graph_meas hf).aemeasurable h4).2 (ae_of_all _ fun _ => rfl)
  refine Measure.ext fun s hs => ?_
  unfold lift
  rw [Measure.map_apply hf hs, Measure.bind_apply (hf hs) κ.measurable.aemeasurable, ← lintegral_indicator_one hs]
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_le h5] with x hx
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs, Pi.one_apply]
    refine (prob_compl_eq_zero_iff (hf hs)).1 (measure_mono_null (fun u hu => ?_) (ae_iff.1 hx))
    intro e
    exact hu (show f u ∈ s by rw [e]; exact hxs)
  · rw [indicator_of_notMem hxs]
    refine measure_mono_null (fun u hu => ?_) (ae_iff.1 hx)
    intro e
    exact hxs (e ▸ hu)

end IGBlueprint.Lib.N11_3Fin
