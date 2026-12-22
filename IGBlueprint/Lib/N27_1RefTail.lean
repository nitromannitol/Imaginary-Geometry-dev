import IGBlueprint.Fields
import LQGMetric.Field.MarkovHarm
import LQGMetric.Field.ExistGFF

/-! Node 27.1 (board draft, igc-c2): **Part B, reference tail: the Dirichlet coordinates are
independent of the field near the access.**

better/27.1 step 6: "Each finite list of smooth compact Dirichlet coordinates has zero Gaussian
pairing with all late field restrictions." For a zero-boundary GFF process `X` on the upper
half-plane and `f ∈ C_c^∞(H)`, the Dirichlet coordinate is `X (cmTestOn f)`, the field tested
against `−Δf/(2π)`.

* `zeroGFFTestCov_cmTestOn_eq_zero`: Green's identity. The zero-boundary covariance of
  `cmTestOn f` with a test `ψ` is `∫ f ψ` (`MarkovHarm.zbRiesz_cmTestOn`,
  `inner_zbRiesz_gradFeat`). So it vanishes when `f ψ = 0`.
* `cov_cmTestOn_eq_zero`: the same for the process.
* `indepFun_coords`: a countable list of Dirichlet coordinates is independent of the family of
  tests `ψ b` with `f ψ b = 0`, by Janson's theorem (`MarkovGauss.indepFun_of_inner_eq_zero`).

A test function with compact support in `H` has positive distance to the real line. So each
coordinate is independent of the restrictions of the field to all small enough half-disks at a
point of the bank. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace RefTail

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovGauss

theorem hWin_adm : ZBAdmissible hWin := zbAdmissible_of_subset_H subset_rfl

/-- **Green's identity for the zero-boundary covariance**, in the orthogonal case. -/
theorem zeroGFFTestCov_cmTestOn_eq_zero (f : zsSub (hWin : Set ℂ)) (ψ : TestOn hWin)
    (hd : ∀ x, (f : ℂ → ℝ) x * ψ x = 0) :
    QuantumZipper.zeroGFFTestCov hWin (cmTestOn f) ψ = 0 := by
  obtain ⟨Ω₀, m₀, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  rw [zeroGFFTestCov_eq_inner hWin_adm, zbRiesz_cmTestOn hh₀ hWin_adm f]
  by_cases hpos : ∃ g ∈ QuantumZipper.zeroSpace ((hWin : TopologicalSpace.Opens ℂ) : Set ℂ),
      0 < QuantumZipper.dirichletEnergyOn ((hWin : TopologicalSpace.Opens ℂ) : Set ℂ) g
  · rw [real_inner_comm, inner_zbRiesz_gradFeat hWin_adm hpos ψ f.2]
    simp only [hd, integral_zero]
  · rw [zbRiesz_eq_zero_of_nopos hpos, inner_zero_right]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : TestOn hWin → Ω → ℝ}

/-- **A Dirichlet coordinate is uncorrelated with every test supported off it.** -/
theorem cov_cmTestOn_eq_zero (hX : IsZBGFFProcess hWin X P) (f : zsSub (hWin : Set ℂ))
    (ψ : TestOn hWin) (hd : ∀ x, (f : ℂ → ℝ) x * ψ x = 0) :
    cov[X (cmTestOn f), X ψ; P] = 0 := by
  rw [hX.covariance_eq]
  exact zeroGFFTestCov_cmTestOn_eq_zero f ψ hd

/-- **Dirichlet coordinates are independent of the tests supported off them.** -/
theorem indepFun_coords (hX : IsZBGFFProcess hWin X P) {S : Type} [Countable S]
    (F : S → zsSub (hWin : Set ℂ)) {B : Type} (ψ : B → TestOn hWin)
    (hd : ∀ s b x, (F s : ℂ → ℝ) x * ψ b x = 0) :
    IndepFun (fun ω s => X (cmTestOn (F s)) ω) (fun ω b => X (ψ b) ω) P := by
  have hX2 : ∀ t, MemLp (X t) 2 P := fun t => (hX.gaussian.hasGaussianLaw_eval t).memLp_two
  have hc : ∀ t, P[X t] = 0 := hX.centered
  have h := indepFun_of_inner_eq_zero hX.gaussian hc hX2
    (fun s => (hX2 (cmTestOn (F s))).toLp (X (cmTestOn (F s))))
    (fun s => toLp_mem_gaussSpace hX2 (cmTestOn (F s))) ψ
    (fun s b => by
      rw [inner_toLp_eq_cov (hX2 _) (hX2 _) (hc _)]
      exact cov_cmTestOn_eq_zero hX (F s) (ψ b) (hd s b))
  refine h.congr ?_ (Eventually.of_forall fun _ => rfl)
  have hs : ∀ s, ((hX2 (cmTestOn (F s))).toLp (X (cmTestOn (F s))) : Ω → ℝ) =ᵐ[P]
      X (cmTestOn (F s)) := fun s => (hX2 _).coeFn_toLp
  filter_upwards [ae_all_iff.2 hs] with ω hω
  funext s
  exact hω s

end RefTail

end IGBlueprint.Lib.N27_1
