import IGBlueprint.Lib.N4_5S
import IGBlueprint.Lib.N4_5M
import IGBlueprint.Lib.N2_2Clause
import IGBlueprint.Lib.N4_5Q

/-!
# Node 4.5, the mean given the chord: freezing at two stops of a coupling

* `master_green`: at a stop `τ < ζ` of the driving filtration, the conditional mean of node 2.2 is a field `M`
  measurable at the stop, with conditional characteristic values `charGaussian (M φ) (σ²(φ))`, where
  `σ²` is the zero boundary variance off the trace up to `τ` (`offAt`).
* **`freeze_stop`**: for stops `τ ≤ τ' < ζ` and a test supported, on an event known at `τ`, in an open
  part `C` of the domain off the trace up to `τ` that is closed in it and is still off the trace up
  to `τ'` (a pocket already closed at `τ`), the means of the test at `τ` and `τ'` agree.
* **`condExp_end_frozen`**: along an increasing sequence of stops `Sₙ < ζ`, on an event known at `Sₘ` where
  the test lies in such a part for every later stop, the conditional mean given all the `Sₙ` is the
  mean at `Sₘ` (Lévy's upward theorem and `freeze_stop`). This is the freezing of the mean at closing
  in the printed proof (IG.tex 1797-1798).
* `geo_of_part`: an open part of the domain off the whole trace whose closure in `ℍ` meets the trace
  only in its part up to `u` satisfies the geometric hypothesis at `u` and at every later time.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Complex
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5T

open IGBlueprint IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N4_5S

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

theorem offAt_good (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) :
    ∀ᵐ ω ∂P, IsOpen (offAt (X ω) (τ ω)) ∧ offAt (X ω) (τ ω) ⊆ QuantumZipper.H := by
  filter_upwards [hC.2.2, hτζ] with ω h1 h2
  exact IGBlueprint.Lib.N4_5M.offAt_open h1 h2

/-- **The conditional mean of node 2.2 at a stop**, measurable at the stop, with the variance off
the trace. -/
theorem master_green (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered)
    (r : RecordedDrive w X) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ)
    (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) :
    ∃ M : Ω → HField, Measurable[hτ.measurableSpace] M ∧
      ∀ φ : HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | hτ.measurableSpace] =ᵐ[P]
        fun ω => charGaussian (M ω φ) (greenCov (offAt (X ω) (τ ω)) φ φ) := by
  obtain ⟨M, hM, -, hcf⟩ := IGBlueprint.Lib.N2_2Integrand.exists_master hC hq hw r hτ hτζ
  refine ⟨M, hM, fun φ => ?_⟩
  filter_upwards [hcf φ, IGBlueprint.Lib.N2_2Integrand.vcov_eq_greenCov hC hτζ φ φ] with ω h1 h2
  rw [h1, h2]
  rfl

/-- **The mean of a test in a closed part of the domain freezes between two stops.** -/
theorem freeze_stop (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X)
    {τ τ' : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ)
    (hτ' : IsStoppingTime (driveInfo P w X r) τ') (hle : τ ≤ τ')
    (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life) (hτζ' : ∀ᵐ ω ∂P, τ' ω < (X ω).life)
    {M M' : Ω → HField} (hM : Measurable[hτ.measurableSpace] M)
    (hM' : Measurable[hτ'.measurableSpace] M')
    (hc : ∀ φ : HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | hτ.measurableSpace] =ᵐ[P]
      fun ω => charGaussian (M ω φ) (greenCov (offAt (X ω) (τ ω)) φ φ))
    (hc' : ∀ φ : HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | hτ'.measurableSpace] =ᵐ[P]
      fun ω => charGaussian (M' ω φ) (greenCov (offAt (X ω) (τ' ω)) φ φ))
    (Φ : HTest) {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E)
    (hgeo : ∀ᵐ ω ∂P, ω ∈ E → ∃ C : Set ℂ, IsOpen C ∧ C ⊆ offAt (X ω) (τ' ω) ∧
      closure C ∩ offAt (X ω) (τ ω) ⊆ C ∧ tsupport Φ ⊆ C) :
    ∀ᵐ ω ∂P, ω ∈ E → M' ω Φ = M ω Φ := by
  have : IsProbabilityMeasure P := hC.1
  have hsub : ∀ᵐ ω ∂P, offAt (X ω) (τ' ω) ⊆ offAt (X ω) (τ ω) := by
    filter_upwards [hτζ'] with ω hlt z hz
    refine ⟨hz.1, fun h' => hz.2 ⟨h'.1, ?_⟩⟩
    obtain ⟨s, hs, hsz⟩ := h'.2
    exact ⟨s, ⟨hs.1, hs.2.trans (ENNReal.toNNReal_mono (ne_top_of_lt hlt) (hle ω))⟩, hsz⟩
  exact freeze_clopen (hτ.measurableSpace_mono hτ' hle)
    (IGBlueprint.Lib.N2_2Integrand.stop_le hτ') hC.2.1.2.1 hM hM' (offAt_good hC hτζ')
    (offAt_good hC hτζ) hc hc' Φ hE (by
      filter_upwards [hgeo, hsub] with ω h1 h2 hω
      obtain ⟨C, hCo, hC', hcl, hΦ⟩ := h1 hω
      exact ⟨C, hCo, hC', h2, hcl, hΦ⟩)

theorem integrable_eval (hC : SignedCoupling q w P F X B h) (Φ : HTest) :
    Integrable (fun ω => h ω Φ) P := by
  have : IsProbabilityMeasure P := hC.1
  have hcent := IGBlueprint.Lib.N2_2Integrand.gff_centred (q := q) (w := w) hC
  have h1 : Integrable (fun ω => (h ω - IGBlueprint.Lib.N2_2Integrand.meanD w q) Φ) P :=
    (hcent.process.gaussian.hasGaussianLaw_eval Φ).memLp_two.integrable one_le_two
  refine (h1.add (integrable_const (IGBlueprint.Lib.N2_2Integrand.meanD w q Φ))).congr
    (Eventually.of_forall fun ω => ?_)
  simp

/-- The mean of node 2.2 at a stop is the conditional mean. -/
theorem condExp_master (hC : SignedCoupling q w P F X B h) {r : RecordedDrive w X} {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (driveInfo P w X r) τ) (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life)
    {M : Ω → HField} (hM : Measurable[hτ.measurableSpace] M)
    (hc : ∀ φ : HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | hτ.measurableSpace] =ᵐ[P]
      fun ω => charGaussian (M ω φ) (greenCov (offAt (X ω) (τ ω)) φ φ)) (Φ : HTest) :
    P[fun ω => h ω Φ | hτ.measurableSpace] =ᵐ[P] fun ω => M ω Φ := by
  have : IsProbabilityMeasure P := hC.1
  have hG : GreenGiven P hτ.measurableSpace h M fun ω => offAt (X ω) (τ ω) := by
    refine ⟨(hM.mono (IGBlueprint.Lib.N2_2Integrand.stop_le hτ) le_rfl).aemeasurable,
      fun C hC' => ⟨M ⁻¹' C, hM hC', Eventually.of_forall fun _ => Iff.rfl⟩, fun φ => ?_⟩
    have e : (fun ω => cis (h ω φ)) = fun ω => cexp (I * (h ω φ : ℂ)) := funext fun ω => by
      rw [cis, mul_comm]
    rw [e]
    exact hc φ
  exact IGBlueprint.Lib.N4_5M.condExp_of_greenGiven hG (offAt_good hC hτζ) Φ
    (integrable_eval hC Φ)

/-- **The mean at the end freezes at closing.** -/
theorem condExp_end_frozen (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered)
    (r : RecordedDrive w X) {S : ℕ → Ω → ℝ≥0∞}
    (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n)) (hmono : ∀ n, S n ≤ S (n + 1))
    (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life) (Φ : HTest) (m : ℕ) {E : Set Ω}
    (hE : MeasurableSet[(hS m).measurableSpace] E)
    (hgeo : ∀ n, m ≤ n → ∀ᵐ ω ∂P, ω ∈ E → ∃ C : Set ℂ, IsOpen C ∧
      C ⊆ offAt (X ω) (S n ω) ∧ closure C ∩ offAt (X ω) (S m ω) ⊆ C ∧ tsupport Φ ⊆ C) :
    ∀ᵐ ω ∂P, ω ∈ E → P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω =
      P[fun ω => h ω Φ | (hS m).measurableSpace] ω := by
  have : IsProbabilityMeasure P := hC.1
  have hmast := fun n => master_green hC hq hw r (hS n) (hSl n)
  choose M hM hc using hmast
  have hce : ∀ n, P[fun ω => h ω Φ | (hS n).measurableSpace] =ᵐ[P] fun ω => M n ω Φ :=
    fun n => condExp_master hC (hS n) (hSl n) (hM n) (hc n) Φ
  have hmon : ∀ n, m ≤ n → S m ≤ S n := fun n hn =>
    (monotone_nat_of_le_succ hmono) hn
  have hfr : ∀ n, m ≤ n → ∀ᵐ ω ∂P, ω ∈ E → M n ω Φ = M m ω Φ := fun n hn =>
    freeze_stop hC r (hS m) (hS n) (hmon n hn) (hSl m) (hSl n) (hM m) (hM n) (hc m) (hc n) Φ hE
      (hgeo n hn)
  have hfr' : ∀ n, ∀ᵐ ω ∂P, ω ∈ E → m ≤ n → M n ω Φ = M m ω Φ := fun n => by
    by_cases hn : m ≤ n
    · filter_upwards [hfr n hn] with ω h1 h2 _ using h1 h2
    · exact Eventually.of_forall fun _ _ h => absurd h hn
  have hL := tendsto_ae_condExp (μ := P) (ℱ := IGBlueprint.Lib.N4_5L.stopFilt hS hmono)
    (fun ω => h ω Φ)
  filter_upwards [hL, ae_all_iff.2 hce, ae_all_iff.2 hfr'] with ω h1 h2 h3 hω
  have e1 : Tendsto (fun n => P[fun ω => h ω Φ | (hS n).measurableSpace] ω) atTop
      (𝓝 (P[fun ω => h ω Φ | (hS m).measurableSpace] ω)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [h2 n, h2 m, h3 n hω hn]
  exact tendsto_nhds_unique h1 e1

/-- **The geometric hypothesis for a part closed by the trace up to `u`.** -/
theorem geo_of_part {a : Stage} (ha : a.generated) {C : Set ℂ}
    (hCt : C ⊆ (IGBlueprint.Lib.N4_5K.offTr a.path : Set ℂ)) {u : ℝ≥0∞}
    (hfr : closure C ∩ IGBlueprint.H ⊆ C ∪ a.track u.toNNReal) (u' : ℝ≥0∞) :
    C ⊆ offAt a u' ∧ closure C ∩ offAt a u ⊆ C := by
  refine ⟨fun z hz => ⟨(hCt hz).1, fun h' => (hCt hz).2 ?_⟩, fun z hz => ?_⟩
  · obtain ⟨s, -, rfl⟩ := h'.2
    exact IGBlueprint.Lib.N4_5Q.mem_finiteTrace ha s
  · rcases hfr ⟨hz.1, hz.2.1⟩ with h1 | h1
    · exact h1
    · exact absurd ⟨hz.2.1, h1⟩ hz.2.2

end IGBlueprint.Lib.N4_5T
