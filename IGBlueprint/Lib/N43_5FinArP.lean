import IGBlueprint.Lib.N43_5FinArC
import IGBlueprint.Lib.N43_3FinRslFib

/-!
# Node 43.5: the kernel of a stage in a slit, for the field

`Fam P k c E U m v T r B`: given `c` the field is on `E` as in `Live`, and off `E` it has the free part `B`. `Fam.char`: the
characters of the field given `(c, r)`; `Fam.field`: the active field given `(c, r)` has the law of the carried word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

/-- The conditional expectation given an observation that is almost surely constant. -/
theorem condExp_const {κ : Measure HField} [IsProbabilityMeasure κ] {R : Type} [MeasurableSpace R] {r : HField → R} (hr : Measurable r)
    {r₀ : R} (h : ∀ᵐ ω ∂κ, r ω = r₀) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : HField → F}
    (hf : Integrable f κ) : κ[f | observed r] =ᵐ[κ] fun _ => ∫ ω, f ω ∂κ := by
  have e := readSigma_congr (P := κ) (F := r) (G := fun _ => r₀) h
  have a1 := condExp_readSigma hr hf
  have a2 := condExp_readSigma (F := fun _ : HField => r₀) measurable_const hf
  rw [e] at a1
  have a3 : κ[f | observed fun _ : HField => r₀] = fun _ => ∫ ω, f ω ∂κ := by
    have : observed (fun _ : HField => r₀) = (⊥ : MeasurableSpace HField) := MeasurableSpace.comap_const r₀
    rw [this]
    exact condExp_bot f
  filter_upwards [a1, a2] with ω b1 b2
  rw [← b1, b2, a3]

variable {P : Measure HField} [IsProbabilityMeasure P] {k : ℝ} {C : Type} [MeasurableSpace C] [StandardBorelSpace C]
  {c : HField → C} {E : Set C} {U : C → ℂ → ℂ} {m : C → ℂ → ℝ} {v : C → Word}
  {T : C → Stage → ℝ≥0∞} {r : HField → RC} {B : C → Set ℂ}

/-- The data of all fibers. -/
structure Fam (P : Measure HField) [IsProbabilityMeasure P] (k : ℝ) (c : HField → C) (E : Set C) (U : C → ℂ → ℂ)
    (m : C → ℂ → ℝ) (v : C → Word) (T : C → Stage → ℝ≥0∞) (r : HField → RC) (B : C → Set ℂ) :
    Prop where
  mc : Measurable c
  mr : Measurable r
  mE : NullMeasurableSet {h | c h ∈ E} P
  int : ∀ φ : HTest, Integrable (fun h : HField => h φ) P
  live : ∀ᵐ h₀ ∂P, c h₀ ∈ E → Live (fib P c h₀) k (U (c h₀)) (m (c h₀)) (v (c h₀)) (T (c h₀)) r
  dead : ∀ᵐ h₀ ∂P, c h₀ ∉ E → GaussOn (fib P c h₀) (B (c h₀)) id ∧ ∃ r₀, ∀ᵐ h ∂fib P c h₀, r h = r₀

/-- The stage. -/
def stgF (k : ℝ) (c : HField → C) (U : C → ℂ → ℂ) (m : C → ℂ → ℝ) (v : C → Word) (h : HField) : Stage :=
  stg k (v (c h)) (U (c h)) (m (c h)) h

/-- The time of the record. -/
def cutF (k : ℝ) (c : HField → C) (U : C → ℂ → ℂ) (m : C → ℂ → ℝ) (v : C → Word) (T : C → Stage → ℝ≥0∞) (h : HField) : ℝ≥0∞ :=
  min (T (c h) (stgF k c U m v h)) (stgF k c U m v h).life

open Classical in
/-- What is left open. -/
def domF (k : ℝ) (c : HField → C) (E : Set C) (U : C → ℂ → ℂ) (m : C → ℂ → ℝ) (v : C → Word) (T : C → Stage → ℝ≥0∞)
    (B : C → Set ℂ) (h : HField) : Set ℂ :=
  if c h ∈ E then U (c h) '' stageOff (cutStage (stgF k c U m v h) (cutF k c U m v T h)) else B (c h)

/-- The active field. -/
def actF (k : ℝ) (c : HField → C) (U : C → ℂ → ℂ) (m : C → ℂ → ℝ) (v : C → Word) (T : C → Stage → ℝ≥0∞) (h : HField) : HField :=
  Live.act k (v (c h)) (U (c h)) (m (c h)) (T (c h)) h

/-- The carried word. -/
def wordF (k : ℝ) (c : HField → C) (U : C → ℂ → ℂ) (m : C → ℂ → ℝ) (v : C → Word) (T : C → Stage → ℝ≥0∞) (h : HField) : Word :=
  (stgF k c U m v h).reword (v (c h)) (cutF k c U m v T h).toNNReal

namespace Fam

theorem int_cis (φ : HTest) : Integrable (fun h : HField => cis (h φ)) P :=
  integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable

/-- **The characters of the field given the record.** -/
theorem char (f : Fam P k c E U m v T r B) (hk : flowing k) (φ : HTest)
    (hv : AEMeasurable (fun h => gc (domF k c E U m v T B h) φ φ) P) :
    P[fun h : HField => cis (h φ) | observed fun h => (c h, r h)] =ᵐ[P]
      fun h => charGaussian (P[fun h : HField => h φ | observed fun h => (c h, r h)] h) (gc (domF k c E U m v T B h) φ φ) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have := borel_RC
  refine char_of_fibers f.mc f.mr (int_cis φ) (f.int φ) hv ?_
  filter_upwards [f.live, InteractingSLE.Exist.Staged.ae_ae_eq_of_comap (P := P) f.mc, f.dead, (f.int φ).condExpKernel_ae (m := observed c)] with h₀ a1 a2 a3 a4
  have : IsProbabilityMeasure (fib P c h₀) := inferInstance
  by_cases h0 : c h₀ ∈ E
  · filter_upwards [(a1 h0).char hk f.mr φ, a2] with h b1 b2
    rw [b1]
    congr 2
    unfold domF cutF stgF
    rw [b2, ite_eq_left h0]
  · obtain ⟨hG, r₀, hr₀⟩ := a3 h0
    have e1 := condExp_const f.mr hr₀ (integrable_cis (P := fib P c h₀) (X := fun h : HField => h φ)
      (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable)
    have e2 := condExp_const f.mr hr₀ a4
    filter_upwards [e1, e2, a2] with h b1 b2 b3
    rw [b1, b2]
    unfold domF
    rw [b3, ite_eq_right h0]
    exact hG φ

/-- **The active field given the record** has the law of the carried word. -/
theorem field (f : Fam P k c E U m v T r B) (hk : flowing k) {G : HField → HField} (hG : Measurable G)
    (hGe : ∀ᵐ h ∂P, c h ∈ E → actF k c U m v T h = G h) {V : HField → Word} (hV : Measurable V)
    (hVe : ∀ᵐ h ∂P, c h ∈ E → wordF k c U m v T h = V h) :
    ∀ᵐ h₀ ∂P, c h₀ ∈ E → (decR (r h₀)).1.life < ⊤ → (fib P (fun h => (c h, r h)) h₀).map G = (V h₀).field k := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have := borel_RC
  have hlife : MeasurableSet {h | (decR (r h)).1.life < ⊤} :=
    (PathMeasurable.measurable_life.comp (measurable_fst.comp (measurable_decR.comp f.mr))) measurableSet_Iio
  have h1 := fib_field (P := P) (c := fun h => (c h, r h)) (h := G) (E := {h | c h ∈ E} ∩ {h | (decR (r h)).1.life < ⊤}) (k := k) (w := V)
    (f.mc.prodMk f.mr) hG fun φ => by
      have hint : Integrable (fun h => cis (G h φ)) P :=
        integrable_cis ((LQGMetric.measurable_distOn_apply φ).comp hG).aestronglyMeasurable
      have hvm : Measurable fun h => charGaussian (∫ z, (V h).mean k z * φ z) (greenCov QuantumZipper.H φ φ) :=
        N4_5L.continuous_charGaussian.measurable.comp (((measurable_mean_int k φ).comp hV).prodMk measurable_const)
      refine known_of_fibers f.mc f.mr hint hvm.aemeasurable (f.mE.inter hlife.nullMeasurableSet) ?_
      filter_upwards [f.live, InteractingSLE.Exist.Staged.ae_ae_eq_of_comap (P := P) f.mc, CondKernelAe.ae_ae_condExpKernel (m := observed c) hGe,
        CondKernelAe.ae_ae_condExpKernel (m := observed c) hVe] with h₀ a1 a2 a3 a4
      by_cases h0 : c h₀ ∈ E
      · have hae : (fun h => cis (Live.act k (v (c h₀)) (U (c h₀)) (m (c h₀)) (T (c h₀)) h φ)) =ᵐ[fib P c h₀] fun h => cis (G h φ) := by
          filter_upwards [a2, a3] with h b2 b8
          rw [← b8 (show c h ∈ E by rw [b2]; exact h0)]
          unfold actF
          rw [b2]
        filter_upwards [(a1 h0).active hk f.mr φ, condExp_congr_ae (m := observed r) hae, a2, a4]
          with h b1 b2 c2 b4 ⟨hE, hl⟩
        rw [← b2, b1 hl, ← b4 hE]
        unfold wordF cutF stgF
        rw [c2]
      · filter_upwards [a2] with h b2 hE
        exact absurd (show c h₀ ∈ E by rw [← b2]; exact hE.1) h0
  filter_upwards [h1] with h₀ a1 a2 a3 using a1 ⟨a2, a3⟩

end Fam

end IGBlueprint.Lib.N43_5Fin
