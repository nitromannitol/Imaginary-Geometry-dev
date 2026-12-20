import IGBlueprint.Lib.N25_5BankLocalL1
import IGBlueprint.Lib.N25_5BankDyadic
import IGBlueprint.Lib.N26_6OddBase
import LQGMetric.Field.StandardBorelDist

/-! A countable family of fixed full-disk tests suffices for the weak
reflection equation. Each antisymmetrized test calls for one particular
transverse bank read. This removes any uncountable intersection of
almost-sure events. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Laplacian
open scoped ENNReal Distributions N25Bank ComplexConjugate
open IGBlueprint QuantumZipper LQGMetric

namespace IGBlueprint.Lib.N25_5BankWeak

open N25_5BankLocalL1 N25_5BankMoments N25_5BankDyadic N26_2 N26_6

/-- The ordinary planar Laplacian as a continuous linear map on compact
smooth tests in a fixed open window. -/
def lapTestCLM (V : Window) : Test V →L[ℝ] Test V :=
  let L₁ : Test V →L[ℝ] Test V := TestFunction.lineDerivCLM ℝ (1:ℂ)
  let Lᵢ : Test V →L[ℝ] Test V := TestFunction.lineDerivCLM ℝ Complex.I
  L₁.comp L₁ + Lᵢ.comp Lᵢ

theorem lapTestCLM_fun {V : Window} (φ : Test V) : (lapTestCLM V φ : ℂ → ℝ) = Δ (φ : ℂ → ℝ) := by
  let L (v : ℂ) : Test V →L[ℝ] Test V := TestFunction.lineDerivCLM ℝ v
  have e (p : Test V) (v : ℂ) : (L v p : ℂ → ℝ) = fun z => fderiv ℝ (p : ℂ → ℝ) z v := by
    funext z
    change (TestFunction.lineDerivCLM ℝ v p : Test V) z = _
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
    exact (p.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv
  funext z
  change L 1 (L 1 φ) z + L Complex.I (L Complex.I φ) z = _
  rw [QuantumZipper.K3.laplacian_eq_fderiv_fderiv (φ.contDiff.of_le (by simp))]
  rw [show L 1 (L 1 φ) z = _ from congrFun (e (L 1 φ) 1) z,
    show L Complex.I (L Complex.I φ) z = _ from congrFun (e (L Complex.I φ) Complex.I) z,e φ 1,e φ Complex.I]

/-- Countable compact determining tests suffice to check the weak
Laplacian of a locally integrable function. -/
theorem weak_lap_of_distGen {V : Window} {F : ℂ → ℝ} (hF : LocallyIntegrableOn F (points V))
    (h : ∀ j : ℕ × ℕ, ∫ z, Δ (distGen V j : ℂ → ℝ) z * F z = 0) :
    ∀ φ : ℂ → ℝ, φ ∈ zeroSpace (points V) → ∫ z, Δ φ z * F z = 0 := by
  let T : Fld V := (Distribution.ofFun V F volume ⊤).comp (lapTestCLM V)
  have hT (φ : Test V) : T φ = ∫ z, Δ (φ : ℂ → ℝ) z * F z := by
    change Distribution.ofFun V F volume ⊤ (lapTestCLM V φ) = _
    rw [Distribution.ofFun_apply hF]
    simp_rw [smul_eq_mul,lapTestCLM_fun φ]
  have he : T = 0 := injective_distOn_pairings V (funext fun j => by
    change T (distGen V j) = 0
    rw [hT,h j])
  intro φ hφ
  let p : Test V := ⟨φ,hφ.1,hφ.2.1,hφ.2.2⟩
  have hp := hT p
  rw [he] at hp
  exact hp.symm

/-- For a fixed smooth transverse test, all the geometry and support
conditions can be discharged before the almost-sure bank event. -/
theorem ae_bankTest_of_compact {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) {D : Ω → Fld (hCap r)}
    (hD : AEMeasurable D P) (hMom : CollarMoment P D C) (ψ : ℝ → ℝ) :
    ∀ᵐ ω ∂P, smoothReal ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo (-r) r →
      Tendsto (fun n => D ω (bankTest (hCap r) ψ n)) atTop (𝓝 0) := by
  by_cases hh : smoothReal ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo (-r) r
  · have hsub : tsupport ψ ⊆ ball (0:ℝ) r := fun x hx => by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
      exact hh.2.2 hx
    obtain ⟨a,har,ha⟩ := exists_lt_subset_ball (isClosed_tsupport ψ) hsub
    let ρ := (max a 0 + r)/2
    have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
    have hρr : ρ < r := by dsimp [ρ]; linarith [max_lt har hr]
    have hρa : a ≤ ρ := by dsimp [ρ]; linarith [le_max_left a (0:ℝ),max_lt har hr]
    have hψS : tsupport ψ ⊆ Ioo (-ρ) ρ := fun x hx => by
      have hax := ball_subset_ball hρa (ha hx)
      rw [mem_ball,Real.dist_eq,sub_zero,abs_lt] at hax
      exact hax
    exact (ae_bankTest_tendsto_zero hC hρ hρr hD hMom hh.1 hψS).mono (fun _ h _ _ _ => h)
  · exact ae_of_all _ (fun _ h1 h2 h3 => (hh ⟨h1,h2,h3⟩).elim)

/-- The actual harmonic representative of a difference distribution
obeying the collar moments has an odd harmonic extension. -/
theorem ae_oddAcross_of_collarMoment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    {D : Ω → Fld (hCap r)} (hD : AEMeasurable D P) (hMom : CollarMoment P D C) (g : Ω → ℂ → ℝ) :
    ∀ᵐ ω ∂P, Harmonic (halfDisk r) (g ω) →
      (∀ ψ : Test (hCap r), D ω ψ = ∫ z, g ω z*ψ z) → OddAcrossHyp[r, g ω] := by
  let V : Window := ⟨ball (0 : ℂ) r,isOpen_ball⟩
  let ψ (j : ℕ × ℕ) : ℂ → ℝ := distGen V j - fun z => distGen V j (conj z)
  have hJ (j : ℕ × ℕ) := ae_bankTest_of_compact hr hC hD hMom (dI (ψ j))
  filter_upwards [ae_locallyIntegrable_oddExt hC hD hMom g,ae_all_iff.2 hJ] with ω hloc hω hg hrep
  have hF := hloc hg hrep
  have hweak (j : ℕ × ℕ) : ∫ z, Δ (distGen V j : ℂ → ℝ) z * oddExt (g ω) z = 0 := by
    let φ := distGen V j
    have hφ : (φ : ℂ → ℝ) ∈ zeroSpace (ball (0 : ℂ) r) := ⟨φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset⟩
    apply weak_of_odd_smooth_single hF (oddExt_conj _) hφ
    intro h1 h2 h3 h4
    apply odd_case_single_of_locallyIntegrable hr hg hF h1 h2 h3 h4
    intro hd1 hd2 hd3
    have hT := hω j hd1 hd2 hd3
    refine hT.congr ?_
    intro n
    exact hrep _
  exact (removable_of_weak hg hF (weak_lap_of_distGen (V := V) hF hweak)).1

end IGBlueprint.Lib.N25_5BankWeak
