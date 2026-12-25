import MoT.POIAD

/-!
# Marks: the conditional Laplace functional, and the marks at chosen points

`N` is Poisson on `S × T` with intensity `M(dx) K(x,dy)`, and `n` is its projection to `S`.
* `lap_marks`: `E(e^{-N(f)} | n) = exp(-n(g))`, `g(x) = -log ∫ e^{-f(x,y)} K(x,dy)`.
* `marks_cells`: the same for test functions chosen by `n` among countably many.
* `marks_pts`: limit of finer and finer cells around the chosen points `v i (n)`.
* `marks_aux`: the probability that the marks at the chosen points are in given sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.POIA

variable {Ω S T : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] {M : Measure S} {P : Measure Ω}
  {K : Kernel S T} {N : Ω → Measure (S × T)}

/-- `g(x) = -log ∫ e^{-f(x,y)} K(x,dy)`. -/
def gK (K : Kernel S T) (f : S × T → ℝ≥0∞) (x : S) : ℝ≥0∞ := nlog (∫⁻ y, nexp (f (x, y)) ∂K x)

theorem measurable_gK [IsMarkovKernel K] {f : S × T → ℝ≥0∞} (hf : Measurable f) : Measurable (gK K f) :=
  measurable_nlog.comp (Measurable.lintegral_kernel_prod_right' (measurable_nexp.comp hf))

theorem nexp_gK [IsMarkovKernel K] (f : S × T → ℝ≥0∞) (x : S) : nexp (gK K f x) = ∫⁻ y, nexp (f (x, y)) ∂K x :=
  nexp_nlog (by simpa using lintegral_mono (μ := K x) fun y => nexp_le_one (f (x, y)))

instance sigmaFinite_compProd [SigmaFinite M] [IsMarkovKernel K] : SigmaFinite (M ⊗ₘ K) :=
  ⟨⟨{ set := fun n => spanningSets M n ×ˢ univ
      set_mem := fun _ => trivial
      finite := fun n => by
        rw [Measure.compProd_apply_prod (measurableSet_spanningSets M n) MeasurableSet.univ]
        simpa using measure_spanningSets_lt_top M n
      spanning := by rw [← iUnion_prod_const, iUnion_spanningSets, univ_prod_univ] }⟩⟩

theorem measurable_fstM : Measurable fun n : Measure (S × T) => n.map Prod.fst := Measure.measurable_map _ measurable_fst

theorem isPoisson_fst [SigmaFinite M] [IsMarkovKernel K] (h : IsPoisson N (M ⊗ₘ K) P) :
    IsPoisson (fun ω => (N ω).map Prod.fst) M P := by
  have h1 := image h measurable_fst
  have h2 : (M ⊗ₘ K).map Prod.fst = M := Measure.fst_compProd M K
  rwa [h2] at h1

/-- Conditional Laplace functional of a marked Poisson process. -/
theorem lap_marks [SigmaFinite M] [IsMarkovKernel K] (h : IsPoisson N (M ⊗ₘ K) P) (hN : AEMeasurable N P) {G : Measure S → ℝ≥0∞}
    (hG : Measurable G) {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, G ((N ω).map Prod.fst) * nexp (∫⁻ z, f z ∂N ω) ∂P =
      ∫⁻ ω, G ((N ω).map Prod.fst) * nexp (∫⁻ x, gK K f x ∂(N ω).map Prod.fst) ∂P := by
  have := prob h
  have hn := isPoisson_fst h
  have hnm : AEMeasurable (fun ω => (N ω).map Prod.fst) P := measurable_fstM.comp_aemeasurable hN
  have hd1 : AEMeasurable (fun ω => nexp (∫⁻ z, f z ∂N ω)) P := (measurable_nexp_int hf).comp_aemeasurable hN
  have hd2 : AEMeasurable (fun ω => nexp (∫⁻ x, gK K f x ∂(N ω).map Prod.fst)) P :=
    (measurable_nexp_int (measurable_gK hf)).comp_aemeasurable hnm
  have hb : ∀ u : Ω → ℝ≥0∞, IsFiniteMeasure (P.withDensity fun ω => nexp (u ω)) := fun u => by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    simpa using lintegral_mono (μ := P) fun ω => nexp_le_one (u ω)
  have := hb fun ω => ∫⁻ z, f z ∂N ω
  have := hb fun ω => ∫⁻ x, gK K f x ∂(N ω).map Prod.fst
  have hac : ∀ u : Ω → ℝ≥0∞, AEMeasurable (fun ω => (N ω).map Prod.fst) (P.withDensity u) := fun u =>
    hnm.mono_ac (withDensity_absolutelyContinuous _ _)
  have key : (P.withDensity fun ω => nexp (∫⁻ z, f z ∂N ω)).map (fun ω => (N ω).map Prod.fst) =
      (P.withDensity fun ω => nexp (∫⁻ x, gK K f x ∂(N ω).map Prod.fst)).map (fun ω => (N ω).map Prod.fst) := by
    have := Measure.isFiniteMeasure_map (P.withDensity fun ω => nexp (∫⁻ z, f z ∂N ω)) (fun ω => (N ω).map Prod.fst)
    have := Measure.isFiniteMeasure_map (P.withDensity fun ω => nexp (∫⁻ x, gK K f x ∂(N ω).map Prod.fst)) (fun ω => (N ω).map Prod.fst)
    refine ext_measure fun u hu => ?_
    have hum := measurable_nexp_int hu
    have hdu : AEMeasurable (fun ω => nexp (∫⁻ x, u x ∂(N ω).map Prod.fst)) P := hum.comp_aemeasurable hnm
    rw [lintegral_map' hum.aemeasurable (hac _), lintegral_map' hum.aemeasurable (hac _),
      lintegral_withDensity_eq_lintegral_mul₀ hd1 hdu, lintegral_withDensity_eq_lintegral_mul₀ hd2 hdu]
    simp only [Pi.mul_apply]
    have hu' : Measurable fun z : S × T => u z.1 := hu.comp measurable_fst
    have h1 : ∀ ω, nexp (∫⁻ z, f z ∂N ω) * nexp (∫⁻ x, u x ∂(N ω).map Prod.fst) = nexp (∫⁻ z, (f z + u z.1) ∂N ω) := fun ω => by
      rw [lintegral_map hu measurable_fst, ← nexp_add, ← lintegral_add_left hf]
    have h2 : ∀ ω, nexp (∫⁻ x, gK K f x ∂(N ω).map Prod.fst) * nexp (∫⁻ x, u x ∂(N ω).map Prod.fst) =
        nexp (∫⁻ x, (gK K f x + u x) ∂(N ω).map Prod.fst) := fun ω => by
      rw [← nexp_add, ← lintegral_add_left (measurable_gK hf)]
    simp_rw [h1, h2]
    rw [lap h (f := fun z => f z + u z.1) (hf.add hu'), lap hn (f := fun x => gK K f x + u x) ((measurable_gK hf).add hu),
      Measure.lintegral_compProd (f := fun z => 1 - nexp (f z + u z.1)) (measurable_const.sub (measurable_nexp.comp (hf.add hu')))]
    congr 1
    refine lintegral_congr fun x => ?_
    have hm : Measurable fun y => nexp (f (x, y)) := measurable_nexp.comp (hf.comp measurable_prodMk_left)
    simp only [nexp_add]
    rw [lintegral_sub (hm.mul_const _), lintegral_mul_const _ hm, nexp_gK]
    · simp
    · rw [lintegral_mul_const _ hm, ← nexp_gK, ← nexp_add]
      exact nexp_ne_top _
    · exact .of_forall fun y => mul_le_one' (nexp_le_one _) (nexp_le_one _)
  have h1 := congrArg (fun ρ => ∫⁻ n, G n ∂ρ) key
  have hdG : AEMeasurable (fun ω => G ((N ω).map Prod.fst)) P := hG.comp_aemeasurable hnm
  rw [lintegral_map' hG.aemeasurable (hac _), lintegral_map' hG.aemeasurable (hac _),
    lintegral_withDensity_eq_lintegral_mul₀ hd1 hdG, lintegral_withDensity_eq_lintegral_mul₀ hd2 hdG] at h1
  simpa only [Pi.mul_apply, mul_comm] using h1

/-- The same for a test function chosen by the projection among countably many. -/
theorem marks_cells [SigmaFinite M] [IsMarkovKernel K] (h : IsPoisson N (M ⊗ₘ K) P) (hN : AEMeasurable N P) {G : Measure S → ℝ≥0∞}
    (hG : Measurable G) {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {c : Measure S → ι}
    (hc : Measurable c) {f : ι → S × T → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ ω, G ((N ω).map Prod.fst) * nexp (∫⁻ z, f (c ((N ω).map Prod.fst)) z ∂N ω) ∂P =
      ∫⁻ ω, G ((N ω).map Prod.fst) * nexp (∫⁻ x, gK K (f (c ((N ω).map Prod.fst))) x ∂(N ω).map Prod.fst) ∂P := by
  classical
  have hnm : AEMeasurable (fun ω => (N ω).map Prod.fst) P := measurable_fstM.comp_aemeasurable hN
  let Gi : ι → Measure S → ℝ≥0∞ := fun i n => if c n = i then G n else 0
  have hGi : ∀ i, Measurable (Gi i) := fun i => Measurable.ite (hc (measurableSet_singleton i)) hG measurable_const
  have hsplit : ∀ (n : Measure S) (F : ι → ℝ≥0∞), G n * F (c n) = ∑' i, Gi i n * F i := by
    intro n F
    rw [tsum_eq_single (c n) fun i hi => by simp [Gi, hi.symm]]
    simp [Gi]
  have e1 : ∀ ω, G ((N ω).map Prod.fst) * nexp (∫⁻ z, f (c ((N ω).map Prod.fst)) z ∂N ω) =
      ∑' i, Gi i ((N ω).map Prod.fst) * nexp (∫⁻ z, f i z ∂N ω) := fun ω => hsplit _ fun i => nexp (∫⁻ z, f i z ∂N ω)
  have e2 : ∀ ω, G ((N ω).map Prod.fst) * nexp (∫⁻ x, gK K (f (c ((N ω).map Prod.fst))) x ∂(N ω).map Prod.fst) =
      ∑' i, Gi i ((N ω).map Prod.fst) * nexp (∫⁻ x, gK K (f i) x ∂(N ω).map Prod.fst) :=
    fun ω => hsplit _ fun i => nexp (∫⁻ x, gK K (f i) x ∂(N ω).map Prod.fst)
  have m1 : ∀ i, AEMeasurable (fun ω => Gi i ((N ω).map Prod.fst) * nexp (∫⁻ z, f i z ∂N ω)) P := fun i =>
    ((hGi i).comp_aemeasurable hnm).mul ((measurable_nexp_int (hf i)).comp_aemeasurable hN)
  have m2 : ∀ i, AEMeasurable (fun ω => Gi i ((N ω).map Prod.fst) * nexp (∫⁻ x, gK K (f i) x ∂(N ω).map Prod.fst)) P := fun i =>
    ((hGi i).comp_aemeasurable hnm).mul ((measurable_nexp_int (measurable_gK (hf i))).comp_aemeasurable hnm)
  simp_rw [e1, e2]
  rw [lintegral_tsum m1, lintegral_tsum m2]
  exact tsum_congr fun i => lap_marks h hN (hGi i) (hf i)

end MoT.POIA
