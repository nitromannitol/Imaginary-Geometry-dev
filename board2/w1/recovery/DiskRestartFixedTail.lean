import IGBlueprint.Lib.N21_1DiskRestartTailMean
import IGBlueprint.Lib.N21_1DiskIlimBound
import IGBlueprint.Lib.N21_1DiskMeanVersion

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Integrand (filt)

/-- Terminal minus clipped stochastic sums converge to the difference of
centered stopped and terminal distribution means on every path law. -/
theorem exists_diskRestart_fixedTail {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    {q b : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hJ : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (Radial.life ∘ X)) (diskIntegrand a.data.length X φ)) atTop (J φ))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (Radial.life ∘ X) J p (diskGen n)=
      diskGaussValues a.data.length X (Radial.life ∘ X) J p n)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (filt F P) (fun ω => (T ω:WithTop ℝ≥0))) :
    ∃ (J₀ : DiskTest → Ω → ℝ),(∀ φ,Measurable (J₀ φ)) ∧
      (∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
        (diskIntegrand a.data.length X φ)) atTop (J₀ φ)) ∧
      (∀ φ,(fun ω => diskMeanFromTests J₀ ω φ)=ᵐ[P] -J₀ φ) ∧
      ∀ φ,TendstoInMeasure P (diskRestartTail a.data.length X (stoppedProcess B (Radial.life ∘ X)) T (fun _ => φ)) atTop
        (fun ω => (diskMeanFromTests J₀ ω-diskMeanFromTests J ω) φ) := by
  letI : IsProbabilityMeasure P := hs.1
  have hLife : IsStoppingTime (filt F P) (Radial.life ∘ X) :=
    fun t => Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  have hClip : IsStoppingTime (filt F P) (fun ω => min (T ω:ℝ≥0∞) (X ω).life) := hT.min hLife
  obtain ⟨J₀,hJ₀,hG₀,hEval₀⟩ := exists_diskGaussField hq ha hs hLaw hc hBc hClip
  have hM₀ (φ : DiskTest) := ae_diskMeanFromTests hq ha hs hLaw hc hBc hClip (fun ψ => (hJ₀ ψ).1) (fun ψ => (hJ₀ ψ).2.2) hEval₀ φ
  have hM (φ : DiskTest) := ae_diskMeanFromTests hq ha hs hLaw hc hBc hLife hJm hJ hEval φ
  refine ⟨J₀,fun φ => (hJ₀ φ).1,fun φ => (hJ₀ φ).2.2,hM₀,?_⟩
  intro φ
  have hI := isIntegrand_radial hq ha hs hLaw hc φ
  have hY := isSqMart_radial_stopped hs hBc hLife
  have hY₀ := isSqMart_radial_stopped hs hBc hClip
  have hfm (n : ℕ) := (hY.memLp_elemSum (hI.adapted n) (hI.abs_coef_le n)).aestronglyMeasurable
  have hgm (n : ℕ) := (hY₀.memLp_elemSum (hI.adapted n) (hI.abs_coef_le n)).aestronglyMeasurable
  have hconv := restart_tendstoInMeasure_sub (P := P) (F := J φ) (G := J₀ φ) hfm hgm (hJ φ) (hJ₀ φ).2.2
  refine hconv.congr (fun n => ae_of_all _ fun ω => ?_) ?_
  · have hnoise : stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life)=
        fun t ω => stoppedProcess B (Radial.life ∘ X) (min t (T ω)) ω := by
      funext t ω
      unfold stoppedProcess
      congr 2
      exact (min_assoc (t:ℝ≥0∞) (T ω:ℝ≥0∞) (X ω).life).symm
    change predSum (stoppedProcess B (Radial.life ∘ X)) (diskIntegrand a.data.length X φ) n ω-
      predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life)) (diskIntegrand a.data.length X φ) n ω=_
    rw [hnoise]
    rfl
  · filter_upwards [hM₀ φ,hM φ] with ω h₀ h₁
    change J φ ω-J₀ φ ω= diskMeanFromTests J₀ ω φ-diskMeanFromTests J ω φ
    rw [h₀,h₁]
    simp only [Pi.neg_apply]
    ring

end IGBlueprint.Lib.N21_1Pair
