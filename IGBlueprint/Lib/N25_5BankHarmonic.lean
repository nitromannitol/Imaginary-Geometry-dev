import IGBlueprint.Lib.N25_5BankPairing
import IGBlueprint.Lib.N26_2Hvalue
import LQGMetric.Complex.HarmonicComp

/-! The actual difference of the two prescribed lifts is harmonic in
the surviving chart and pairs with each conformally pushed test as
the ordinary chart integral. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open IGBlueprint QuantumZipper LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

open scoped N25Bank

namespace IGBlueprint.Lib.N25_5BankHarmonic

open N25_5BankPairing

/-- Harmonic distribution representatives subtract on any surviving
subwindow. -/
theorem harmonicDist_sub_of_le {U A B : Window} {M₁ M : Fld U}
    (hBA : B ≤ A) (hBU : B ≤ U)
    (hM₁ : HarmonicDist M₁ (points A)) (hM : HarmonicDist M (points B)) :
    HarmonicDist (M-M₁) (points B) := by
  obtain ⟨g₁,hg₁,hr₁⟩ := hM₁
  obtain ⟨g,hg,hr⟩ := hM
  refine ⟨g-g₁,fun z hz => (hg z hz).sub (hg₁ z (hBA hz)),?_⟩
  intro φ hφ
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport.isCompact
  have hg' : ContinuousOn g (tsupport φ) := fun z hz => (hg z (hφ hz)).1.continuousAt.continuousWithinAt
  have hg₁' : ContinuousOn g₁ (tsupport φ) := fun z hz =>
    (hg₁ z (hBA (hφ hz))).1.continuousAt.continuousWithinAt
  have hi : Integrable (fun z => g z*φ z) :=
    ((hg'.mul φ.continuous.continuousOn).integrableOn_compact hK).integrable_of_forall_notMem_eq_zero
      (fun z hz => by change g z * φ z = 0; rw [image_eq_zero_of_notMem_tsupport hz,mul_zero])
  have hi₁ : Integrable (fun z => g₁ z*φ z) :=
    ((hg₁'.mul φ.continuous.continuousOn).integrableOn_compact hK).integrable_of_forall_notMem_eq_zero
      (fun z hz => by change g₁ z * φ z = 0; rw [image_eq_zero_of_notMem_tsupport hz,mul_zero])
  change M φ-M₁ φ = ∫ z, (g z-g₁ z)*φ z
  rw [hr φ hφ,hr₁ φ (hφ.trans hBA)]
  simp_rw [sub_mul]
  exact (integral_sub hi hi₁).symm

/-- On avoidance of the later set, the exact frozen height function
of the difference is harmonic after composition with the bank chart.
Its distribution pairings are the actual transported pairings. -/
theorem harmonic_bank_difference {U A B : Window} {M₁ M : Fld U}
    (hBA : B ≤ A) (hBU : B ≤ U)
    (hM₁ : HarmonicDist M₁ (points A)) (hM : HarmonicDist M (points B))
    {r : ℝ} {f : ℂ → ℂ} (hf : BankChartHyp[points A, r, f])
    (havoid : MapsTo f (halfDisk r) (points B)) :
    Harmonic (halfDisk r) (hvalue (M-M₁) ∘ f) ∧
      ∀ ψ : Test (hCap r),
        (M-M₁) ((TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := bankImage hf) (Ω₂ := U)) (confPushTest (bankBijection hf) ψ)) =
          ∫ z, hvalue (M-M₁) (f z)*ψ z := by
  obtain ⟨g,hg,hr⟩ := harmonicDist_sub_of_le hBA hBU hM₁ hM
  have hval : EqOn (hvalue (M-M₁)) g (points B) :=
    fun z hz => N26_2.hvalue_eq B.isOpen hBU hg hr hz
  have heq : EqOn (hvalue (M-M₁) ∘ f) (g ∘ f) (halfDisk r) :=
    fun z hz => hval (havoid hz)
  have hg' := harmonicOnNhd_comp_holo B.isOpen (show IsOpen (halfDisk r) from isOpen_H.inter isOpen_ball)
    hg hf.2.1 havoid
  refine ⟨fun z hz => ?_,fun ψ => ?_⟩
  · have hD : IsOpen (halfDisk r) := isOpen_H.inter isOpen_ball
    have hev : (hvalue (M-M₁) ∘ f) =ᶠ[𝓝 z] (g ∘ f) :=
      heq.eventuallyEq_of_mem (hD.mem_nhds hz)
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).2 (hg' z hz)
  · have hV : bankImage hf ≤ B := image_subset_iff.2 havoid
    let ρ := confPushTest (bankBijection hf) ψ
    have hχ : ((TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := bankImage hf) (Ω₂ := U)) ρ : ℂ → ℝ) = ρ :=
      by simp [TestFunction.monoCLM_apply, hV.trans hBU]
    rw [hr _ (by rw [hχ]; exact ρ.tsupport_subset.trans hV),hχ,
      integral_mul_confPushTest (bankBijection hf) ψ g]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ halfDisk r
    · rw [hval (havoid hz)]
    · have h0 : ψ z = 0 := ψ.zero_on_compl (by
        change z ∉ interior (halfDisk r)
        exact fun h => hz (interior_subset h))
      rw [h0,mul_zero,mul_zero]

end IGBlueprint.Lib.N25_5BankHarmonic
