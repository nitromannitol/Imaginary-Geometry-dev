import IGBlueprint.Lib.N28_3RankReader

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1

/-- The actual pair covariance provides both the tie and translation clauses
of the rank. Only the local-rule comparison of two conditional replicas
remains as a separate input. -/
theorem ranks_of_covariant_line_comparison {p : Seed} (hp : p.good)
    (Q : Kernel (WPField p.r) PlaneRay) [IsMarkovKernel Q]
    (hQ : Given (entrance p) Prod.snd Prod.fst (Q : _ → _))
    (L : WPField p.r → PlaneRay → ℝ → ℂ)
    (hL : ∀ t, Measurable (fun z : WPField p.r × PlaneRay => L z.1 z.2 t))
    (hgood : ∀ᵐ x ∂entrance p, x.1.generated ∧ ProperLine (L x.2 x.1) ∧
      (∀ t, Complex.exp (L x.2 x.1 t) = x.1.η t) ∧
      ProperLine (L (dyadicField p x.2) (dyadicRay x.1)) ∧
      range (L (dyadicField p x.2) (dyadicRay x.1)) =
        (fun z => z+(-(Real.log 2 : ℂ)-((scaledOffset p x.2 : ℤ) : ℂ)*fullTurn*Complex.I)) '' range (L x.2 x.1))
    (hcomp : ∀ᵐ h ∂wpField p.r, ∀ᵐ z ∂(Q h).prod (Q h),
      tailUpperIncluded (L h z.1) (L h z.2) ∨ tailUpperIncluded (L h z.2) (L h z.1) ∨ z.1.path.sameTail z.2.path) :
    ∃ lt, Ranks p lt := by
  have hfiber := ae_conditional_ray_of_entrance hp hQ
    (R := fun h e => e.generated ∧ ProperLine (L h e) ∧
      (∀ t, Complex.exp (L h e t) = e.η t) ∧
      ProperLine (L (dyadicField p h) (dyadicRay e)) ∧
      range (L (dyadicField p h) (dyadicRay e)) =
        (fun z => z+(-(Real.log 2 : ℂ)-((scaledOffset p h : ℤ) : ℂ)*fullTurn*Complex.I)) '' range (L h e)) hgood
  apply ranks_of_tailUpperIncluded_or_sameTail p Q hQ L (fun q => hL q)
  · filter_upwards [hfiber,hcomp] with h hh hc
    filter_upwards [N24_5.ae_fst_of hh,N24_5.ae_snd_of hh,hc] with z h₁ h₂ hcomp
    obtain ⟨he,hp₁,hExp₁,hp₁',hc₁⟩ := h₁
    obtain ⟨hd,hp₂,hExp₂,hp₂',hc₂⟩ := h₂
    exact ⟨hp₁,hp₂,hcomp,sameTail_of_equal_upper_rank he hd hp₁ hp₂ hExp₁ hExp₂,hp₁',hp₂',_,hc₁,hc₂⟩
  · filter_upwards [hfiber] with h hh
    have hproper := hh.mono fun e he => he.2.1
    let ν := Q h
    haveI : IsProbabilityMeasure ν := inferInstance
    haveI : IsProbabilityMeasure (ν.prod ν) := inferInstance
    have htail : ∀ᵐ z ∂ν.prod ν, ProperLine (L h z.1) ∧ ProperLine (L h z.2) :=
      (N24_5.ae_fst_of hproper).and (N24_5.ae_snd_of hproper)
    have hfirst : ∀ᵐ z ∂ν.prod (ν.prod ν), ProperLine (L h z.1) := by
      refine ae_of_ae_map (f := Prod.fst) (p := fun e : PlaneRay => ProperLine (L h e)) measurable_fst.aemeasurable ?_
      simpa only [Measure.map_fst_prod,measure_univ,one_smul] using hproper
    have hlast : ∀ᵐ z ∂ν.prod (ν.prod ν), ProperLine (L h z.2.1) ∧ ProperLine (L h z.2.2) := by
      refine ae_of_ae_map (f := Prod.snd) (p := fun z : PlaneRay × PlaneRay => ProperLine (L h z.1) ∧ ProperLine (L h z.2)) measurable_snd.aemeasurable ?_
      simpa only [Measure.map_snd_prod,measure_univ,one_smul] using htail
    exact hfirst.and hlast

end IGBlueprint.Lib.N28_3
