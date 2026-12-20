import IGBlueprint.Lib.N22_1CenterContinuation
import IGBlueprint.Lib.N22_1CenterIntegrability
import IGBlueprint.Lib.N22_1CenterMoments
import IGBlueprint.Lib.N21_3ItoFVAppend

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 InteractingSLE InteractingSLE.WholeField InteractingSLE.MartChar

/-- A stopped Gaussian center with bounded initial center and
deterministic initial variance has a Brownian continuation. -/
theorem center_brownian_from_gaussian_clock {Ω H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (A : ℝ≥0→Ω→H) (hA : ∀ t,Measurable (A t)) (hF : ∀ t,F t=readSigma P (A t))
    {Y : Ω→ℝ} {N : ℝ≥0→Ω→ℝ} (hN : StronglyAdapted F N)
    (hNc : ∀ x,Continuous (N · x)) {T : Ω→ℝ≥0}
    (hT : IsStoppingTime F (fun x=>(T x:WithTop ℝ≥0)))
    (hℓ : ∀ t,Measurable[F t] (fun x=>min t (T x)))
    (hstop : ∀ t x,N (min t (T x)) x=N t x)
    {C D : ℝ} (hC : 0≤C) (hD : 0≤D) (hBound : ∀ᵐ x∂P,|N 0 x|≤D)
    (hV : ∀ t : ℝ≥0,∀ᵐ x∂P,0≤C-((min t (T x):ℝ≥0):ℝ))
    (hG : ∀ t,∃ K : Kernel H ℝ,∃ _ : IsMarkovKernel K,Given P (A t) Y K ∧
      ∀ᵐ x∂P,K (A t x)=gaussianReal (N t x) (C-((min t (T x):ℝ≥0):ℝ)).toNNReal) :
    ∃ Q : Measure (ℕ→ℝ),∃ _ : IsProbabilityMeasure Q,
      ∃ (𝓦 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ→ℝ))) (B : ℝ≥0→Ω×(ℕ→ℝ)→ℝ),
      IsFilteredBrownianReal (prodFiltration F 𝓦) B (P.prod Q) ∧
      (∀ z,Continuous (B · z)) ∧ ∀ z t,t≤T z.1→B t z=N t z.1-N 0 z.1 := by
  obtain ⟨K,hK,hGiven,hGauss⟩ := hG 0
  letI := hK
  have hY : MemLp Y 2 P := by
    apply memLp_of_bounded_gaussian_given (hA 0) K hGiven hD hC
      (N:=N 0) (v:=fun _=>C.toNNReal)
    · simpa using hGauss
    · filter_upwards [hBound] with x hx
      exact ⟨hx,by rw [Real.coe_toNNReal _ hC]⟩
  have hClock (t : ℝ≥0) : StronglyMeasurable[F t] (fun x=>((min t (T x):ℝ≥0):ℝ)) :=
    (NNReal.continuous_coe.measurable.comp (hℓ t)).stronglyMeasurable
  obtain ⟨hM,hQ⟩ := center_clock_martingales F A hA hF hY N
    (fun t x=>((min t (T x):ℝ≥0):ℝ)) hN hClock C hV hG
  have hI₀ : Integrable (N 0) P := hM.integrable 0
  have hM₀ := martingale_const_fun F P (hN 0) hI₀
  have hW := hM.sub hM₀
  have hMul : Martingale (fun t x=>N 0 x*N t x) F P := by
    have had (t : ℝ≥0) : StronglyMeasurable[F t] (N 0) := (hN 0).mono (F.mono bot_le)
    have hInt (t : ℝ≥0) : Integrable (fun x=>N 0 x*N t x) P :=
      (hM.integrable t).bdd_mul ((had t).mono (F.le t)).aestronglyMeasurable
        (hBound.mono fun x hx=>by simpa [Real.norm_eq_abs] using hx)
    refine ⟨fun t=>(had t).mul (hN t),?_⟩
    intro s t hst
    have hh := condExp_mul_of_aestronglyMeasurable_left (m:=F s)
      (had s).aestronglyMeasurable (hInt t) (hM.integrable t)
    filter_upwards [hh,hM.2 s t hst] with x hx hy
    change P[N 0*N t|F s] x=N 0 x*N s x
    rw [hx]
    exact congrArg (fun r=>N 0 x*r) hy
  have hSq₀ : Integrable (fun x=>N 0 x^2) P := by
    apply Integrable.of_bound (((hN 0).pow 2).mono (F.le 0)).aestronglyMeasurable (D^2)
    filter_upwards [hBound] with x hx
    change ‖N 0 x^2‖≤D^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hConst := martingale_const_fun F P ((hN 0).pow 2) hSq₀
  have hQ' := (hQ.sub (hMul.smul 2)).add hConst
  have he : (fun t x=>(N t x-N 0 x)^2-((min t (T x):ℝ≥0):ℝ)) =
      (fun t x=>(N t x^2-((min t (T x):ℝ≥0):ℝ))-2*(N 0 x*N t x)+N 0 x^2) := by
    funext t x
    ring
  have hWQ : Martingale (fun t x=>(N t x-N 0 x)^2-((min t (T x):ℝ≥0):ℝ)) F P := by
    rw [he]
    exact hQ'
  exact center_brownian_continuation hT (fun x=>sub_self _) (fun x=>(hNc x).sub continuous_const)
    (fun t x=>by change N (min t (T x)) x-N 0 x=N t x-N 0 x;rw [hstop]) hW hWQ

end IGBlueprint.Lib.N22_1
