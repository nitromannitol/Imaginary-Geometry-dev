import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1_FuturePreimage
import IGBlueprint.Lib.N27_1_TraceContact
import IGBlueprint.Lib.N27_1_AllExterior
import IGBlueprint.Lib.N27_1_FutureExterior
import IGBlueprint.Lib.N27_1_ArcFree
import IGBlueprint.Lib.N27_1_InverseRoute

/-! Node 27.1, piece 1.05: the approach data of the chart at a rational cut. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1
open TipCut

variable {c : PlaneRay} {s : ℚ} {q : ℂ} {d k y : ℝ} {e : Side} {U : Region} {F : SphereMap}
  {S : Set ℂ}

def readChart (F : SphereMap) (z : ℂ) := localCoord F z - Complex.I

structure TipApproach (c : PlaneRay) (s : ℝ) (f : ℂ → ℂ) (y : ℝ) : Prop where
  diff : DifferentiableOn ℂ f IGBlueprint.H
  inj : InjOn f IGBlueprint.H
  into : MapsTo f IGBlueprint.H (c.exterior s)
  tip : ∀ᶠ u : ℝ in 𝓝 0, ∃ p ∈ c.trace s, Tendsto f (𝓝[IGBlueprint.H] (u : ℂ)) (𝓝 p)
  future : ∀ t ∈ Ioo s (c.exitTime tipBall), c.η t ∈ c.exterior s
  pre : ∃ v : ℝ → ℂ, Tendsto v (𝓝[>] s) (𝓝[IGBlueprint.H] (0 : ℂ)) ∧
    ∀ᶠ t in 𝓝[>] s, f (v t) = c.η t
  origin : Tendsto f (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (c.η s))
  other : Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (-Complex.I))

theorem actualApproach (h : H253 c s q d U F k (c.exitTime tipBall) e y S) :
    TipApproach c s (readChart F) y := by
  obtain ⟨hKc, hKH, hcomp, hF, _, _, hη, _, hsT, _, _, hF0, hFy, hs1, _,
    hqp, hqim, hre, hseg, hfut, _⟩ := h
  have hA : above c s ∈ frontAt c s := ⟨c.η s, Or.inr ⟨s, Set.mem_Iic.2 le_rfl, rfl⟩, rfl⟩
  obtain ⟨a1, a2⟩ := ArcFree hA hqp hseg hre hqim
  obtain ⟨d1, d2, _, d4, d5⟩ := AllExterior hKc hKH hcomp hF hFy a2
  have hfu : ∀ t ∈ Ioo (s : ℝ) (c.exitTime tipBall), c.η t ∈ c.exterior s :=
    FutureExterior (q := q) (d := d) hF d4 hfut
  have hpre := FuturePreimage hcomp hF hsT hη hF0 hs1 hfut
  refine ⟨d1, d2, d4, TraceContact hKc hKH hcomp hF hF0 a1, hfu, hpre, ?_, d5⟩
  have hcl : (0 : ℂ) = ((0:ℝ):ℂ) := Complex.ofReal_zero.symm
  obtain ⟨p, _, hp⟩ := (TraceContact hKc hKH hcomp hF hF0 a1).self_of_nhds
  rw [← hcl] at hp
  obtain ⟨v, hv, hve⟩ := hpre
  have h1 : Tendsto (fun t => readChart F (v t)) (𝓝[>] (s : ℝ)) (𝓝 p) := hp.comp hv
  have h2 : Tendsto (fun t => readChart F (v t)) (𝓝[>] (s : ℝ)) (𝓝 (c.η s)) :=
    ((hη.tendsto _).mono_left nhdsWithin_le_nhds).congr'
      (hve.mono fun t ht => ht.symm)
  rw [← tendsto_nhds_unique h1 h2]
  exact hp

end IGBlueprint.Lib.N27_1.Q025
