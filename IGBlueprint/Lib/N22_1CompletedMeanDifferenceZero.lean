import IGBlueprint.Lib.N22_1CompletedTwistAssembly
import IGBlueprint.Lib.N22_1RealInnovationRecover

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 N21_2 InteractingSLE InteractingSLE.WholeField QuantumZipper.RS

/-- On a finite slab, the completed innovation annihilates the mean
difference at every horizon at which the marked record is recoverable. -/
theorem completed_mean_difference_zero {Ω Ξ H : Type}
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mΞ}
    {N D : ℝ≥0→Ω→ℝ} {T : Ω→ℝ≥0} {β : ℝ≥0→Ξ→ℝ}
    (hN : StronglyAdapted F N) (hD : StronglyAdapted F D)
    (hDi : ∀ t,Integrable (D t) P)
    (hℓ : ∀ t,Measurable[F t] (fun x=>min t (T x)))
    (hβ : IsFilteredPreBrownian β G Q) (hβc : ∀ w,Continuous (β · w))
    (hBrown : IsFilteredBrownianReal (prodFiltration F G)
      (complNoise N (fun t x=>min t (T x)) β) (P.prod Q))
    (hMart : ∀ a : ℝ,∀ s t : ℝ≥0,s≤t→
      P[fun x=>cis (a*N t x)*(Real.exp (a^2*(min t (T x):ℝ)/2):ℂ)*(D t x:ℂ)|F s]=ᵐ[P]
      fun x=>cis (a*N s x)*(Real.exp (a^2*(min s (T x):ℝ)/2):ℂ)*(D s x:ℂ))
    (hzero : D 0=ᵐ[P] 0)
    (hBc : ∀ z,Continuous ((complNoise N (fun t x=>min t (T x)) β) · z))
    (t : ℝ≥0) {A : Ω×Ξ→H} (hA : Measurable[prodFiltration F G 0] A)
    (f : H×CPath→ℝ) (hf : Measurable f)
    (hRead : let B := complNoise N (fun t x=>min t (T x)) β
      let X (u : ℝ≥0) (z : Ω×Ξ) := B (min (0+u) t) z-B 0 z
      let hX (z : Ω×Ξ) : Continuous (X · z) :=
        ((hBc z).comp ((continuous_const.add continuous_id).min continuous_const)).sub continuous_const
      (fun z=>D t z.1)=ᵐ[P.prod Q] fun z=>f (A z,toCPath X hX z)) :
    D t=ᵐ[P] 0 := by
  let B := complNoise N (fun t x=>min t (T x)) β
  let D' (t : ℝ≥0) (z : Ω×Ξ) := D t z.1
  let F' := prodFiltration F G
  have hD'm (u : ℝ≥0) : StronglyMeasurable[F' u] (D' u) :=
    ((hD u).measurable.comp (measurable_fst : @Measurable (Ω×Ξ) Ω (F' u) (F u) Prod.fst)).stronglyMeasurable
  have hD'i (u : ℝ≥0) : Integrable (D' u) (P.prod Q) := (hDi u).comp_fst Q
  have hinc (s t : ℝ≥0) (hst : s≤t) : Measurable[F' t] (realIncrement B s t) :=
    (hBrown.2.1 t).sub ((hBrown.2.1 s).mono (F'.mono hst) le_rfl)
  have hind (s t : ℝ≥0) (hst : s≤t) : Indep (observed (realIncrement B s t)) (F' s) (P.prod Q) :=
    hBrown.2.2 s t hst
  have hstep := completed_twist_innovation_step hN hD hDi hℓ hβ hβc hBrown hMart
  have hzero' : D' 0=ᵐ[P.prod Q] 0 := Measure.quasiMeasurePreserving_fst.ae hzero
  have h := real_innovation_recover_zero F' B D' hinc hD'm hD'i hind hstep hBc
    (s:=0) (t:=t) bot_le hA f hf hRead hzero'
  have he : (P.prod Q).map Prod.fst=P := by rw [Measure.map_fst_prod,measure_univ,one_smul]
  rw [←he]
  exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun ((hD t).measurable.mono (F.le _) le_rfl) measurable_const)).2 h

end IGBlueprint.Lib.N22_1
