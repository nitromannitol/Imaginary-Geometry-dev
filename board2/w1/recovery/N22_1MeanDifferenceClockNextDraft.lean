import IGBlueprint.Lib.N22_1TwistedDifference
import IGBlueprint.Lib.N22_1TwistedClockNormalize

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3

/-- Comparing the conditional Gaussian twists on a common ray law
gives a normalized martingale for the difference of conditional means. -/
theorem mean_difference_clock {Ω Y H : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Y] [MeasurableSpace H] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {R : Ω→Y} (hR : Measurable R) (hLaw : P.map R=Q.map R)
    {A : ℝ≥0→Y→H} (hA : ∀ t,Measurable (A t))
    (hMono : ∀ s t,s≤t→observed (A s) ≤ observed (A t))
    {F : Filtration ℝ≥0 mΩ} (hF : ∀ t,F t=readSigma P (A t∘R))
    (m n : ℝ≥0→H→ℝ) (hm : ∀ t,Measurable (m t)) (hn : ∀ t,Measurable (n t))
    {N : ℝ≥0→Ω→ℝ} {T : Ω→ℝ≥0} (hN : StronglyAdapted F N)
    (hℓ : ∀ t,Measurable[F t] (fun x=>min t (T x)))
    {Z : ℝ→Ω→ℂ} (hZP : ∀ a,Integrable (Z a) P) (hZQ : ∀ a,Integrable (Z a) Q)
    (C : ℝ)
    (hTw : ∀ (a : ℝ) (t : ℝ≥0),∃ (z : H→ℂ) (c : H→ℝ),Measurable z ∧ Measurable c ∧
      (∀ᵐ x∂P,z (A t (R x))=cis (a*N t x)*(Real.exp (-(a^2*(C-(min t (T x):ℝ)))/2):ℂ)) ∧
      P[Z a|readSigma P (A t∘R)]=ᵐ[P] (fun x=>z (A t (R x))*(I*(m t (A t (R x)):ℂ)-(c (A t (R x)):ℂ))) ∧
      Q[Z a|readSigma Q (A t∘R)]=ᵐ[Q] (fun x=>z (A t (R x))*(I*(n t (A t (R x)):ℂ)-(c (A t (R x)):ℂ))))
    (hi : ∀ t,Integrable (fun x=>m t (A t (R x))-n t (A t (R x))) P) :
    let D (t : ℝ≥0) (x : Ω) := m t (A t (R x))-n t (A t (R x))
    StronglyAdapted F D ∧
    ∀ (a : ℝ) (s t : ℝ≥0),s≤t→
      P[fun x=>cis (a*(N t x-N 0 x))*(Real.exp (a^2*(min t (T x):ℝ)/2):ℂ)*(D t x:ℂ)|F s]=ᵐ[P]
        fun x=>cis (a*(N s x-N 0 x))*(Real.exp (a^2*(min s (T x):ℝ)/2):ℂ)*(D s x:ℂ) := by
  intro D
  have hD : StronglyAdapted F D := by
    intro t
    rw [hF]
    exact (measurable_readSigma P ((hm t).sub (hn t))
      (((hm t).sub (hn t)).comp ((hA t).comp hR)) (fun _=>rfl)).stronglyMeasurable
  refine ⟨hD,?_⟩
  intro a
  apply twisted_clock_normalize hN hD hi hℓ C a
  intro s t hst
  obtain ⟨zs,cs,hzs,hcs,hzsP,hPs,hQs⟩ := hTw a s
  obtain ⟨zt,ct,hzt,hct,hztP,hPt,hQt⟩ := hTw a t
  have h := twisted_difference_tower hR hLaw (hA s) (hA t) (hMono s t hst)
    (hZP a) (hZQ a) (hm s) (hm t) (hn s) (hn t) hcs hct hzs hzt hPs hPt hQs hQt
  rw [hF]
  have he (u : ℝ≥0) (z : H→ℂ)
      (hz : ∀ᵐ x∂P,z (A u (R x))=cis (a*N u x)*(Real.exp (-(a^2*(C-(min u (T x):ℝ)))/2):ℂ)) :
      (fun x=>z (A u (R x))*I*(D u x:ℂ))=ᵐ[P]
      fun x=>cis (a*N u x)*(Real.exp (-(a^2*(C-(min u (T x):ℝ)))/2):ℂ)*I*(D u x:ℂ) :=
    hz.mono fun x hx=>by
      change z (A u (R x))*I*(D u x:ℂ)=_
      rw [hx]
      rfl
  exact (condExp_congr_ae (he t zt hztP).symm).trans (h.trans (he s zs hzsP))

end IGBlueprint.Lib.N22_1
