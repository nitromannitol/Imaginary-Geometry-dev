import IGBlueprint.Lib.N79_1FedConLaw
import IGBlueprint.Lib.N79_1PosStaLin
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N79_1CloPts

/-!
# `ContactStep` of node 79.1: the line of the steps through the chart

`big`: the chart on the sphere, in the small coordinate. `big_cont`, `big_inj`: its properties on the closed half disc of radius 3.
`Hits`: the clause of `CoverHalf` for a curve `M` and the functions `F`. `hits_line`: for the field of the steps `b` it holds for the line from `Υ x`,
stopped at the image of the half circle, if the clause of `CoverHalf` holds for the whole line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedCon

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (Cht)
open IGBlueprint.Lib.N79_1PosSta (Arc aff aff_pt outer_closed arc_sub zero_arc)
open IGBlueprint.Lib.N6_3Nest (semiNest)
open IGBlueprint.Lib.N79_1Cov (discOut)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.AnnularCut (halfDisc)

variable {Υ : ℂ → ℂ} {x₀ δ c ε x r q : ℝ}

/-- The closed half disc of radius 3. -/
abbrev Out : Set Sph := closure (onSphere (semiNest 1).outer.inside)

/-- A map of the plane on the sphere. -/
def onPt (f : ℂ → ℂ) : SphereMap := fun s => pt (f (value s))

def big (Υ : ℂ → ℂ) (x r : ℝ) : SphereMap := onPt fun z => Υ (spot x r z)

theorem onPt_cont {f : ℂ → ℂ} {A : Set Sph} {B : Set ℂ} (hB : IsOpen B) (hf : ContinuousOn f B) (hA : ∀ s ∈ A, ∃ z ∈ B, s = pt z) :
    ContinuousOn (onPt f) A := by
  intro s hs
  obtain ⟨z, hz, rfl⟩ := hA s hs
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (onPt f) ((z : ℂ) : OnePoint ℂ) := by
    rw [OnePoint.continuousAt_coe]
    exact OnePoint.continuous_coe.continuousAt.comp (hf.continuousAt (hB.mem_nhds hz))
  exact h1

theorem out_pt {s : Sph} (hs : s ∈ Out) : ∃ z ∈ ball (0 : ℂ) 4, s = pt z := by
  obtain ⟨z, e, h1, -⟩ := outer_closed hs
  exact ⟨z, mem_ball_zero_iff.2 (by linarith), e⟩

theorem big_cont (hC : Cht Υ x₀ δ) (hr : 0 < r) (hin : |x - x₀| + 4 * r ≤ δ) : ContinuousOn (big Υ x r) Out :=
  onPt_cont isOpen_ball (hC.diff.continuousOn.comp (spot_diff x r).continuous.continuousOn
    fun _ hz => spot_mem hr hin (mem_ball_zero_iff.1 hz)) fun _ hs => out_pt hs

theorem big_inj (hC : Cht Υ x₀ δ) (hr : 0 < r) (hin : |x - x₀| + 4 * r ≤ δ) : InjOn (big Υ x r) Out := by
  intro s hs t ht h
  obtain ⟨z, hz, rfl⟩ := out_pt hs
  obtain ⟨u, hu, rfl⟩ := out_pt ht
  exact congrArg pt (spot_inj hr (hC.inj (spot_mem hr hin (mem_ball_zero_iff.1 hz)) (spot_mem hr hin (mem_ball_zero_iff.1 hu))
    (OnePoint.coe_injective h)))

/-- The clause of `CoverHalf` for the curve `M`, along the curves `F y`. -/
def Hits (q : ℝ) (b : Steps) (c ε : ℝ) (F : ℚ → Curve) (M : Curve) : Prop :=
  ∀ σ ∈ Ioo (0:ℝ) 1, ∀ ξ : ℝ, M.run σ = pt ξ → ∃ y : ℚ, |y - c| < ε ∧ (b.word q (-y) 0).ready ∧
    ∃ u v : ℝ, 0 ≤ u ∧ u < σ ∧ σ < v ∧ v ≤ 1 ∧ (M.part u v).subarc (F y)

theorem hits_line {b : Steps} {g : HField} {L : Curve} {A : Set Sph} {X : ℝ} (hA : IsClosed A) (h0 : L.run 0 = pt X) (hXA : pt X ∉ A)
    (hcov : ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ, L.run τ = realPt y₀ → ∀ ρ : ℝ, 0 < ρ → ∃ x' : ℚ, |x' - y₀| < ρ ∧ (b.word q x' 0).ready ∧
      ∃ a a' : ℝ, 0 ≤ a ∧ a < τ ∧ τ < a' ∧ a' ≤ 1 ∧ (L.part a a').subarc ((b.line q x' 0 g).through (discOut x' ρ)))
    (hin : ∀ ξ : ℝ, pt ξ ∈ (L.through A).trace → |ξ + c| < ε) {F : ℚ → Curve}
    (hF : ∀ y : ℚ, |y - c| < ε → (b.word q (-y) 0).ready → F y = (b.line q (-y) 0 g).through (halfD c ε)ᶜ) :
    Hits q b c ε F (L.through A) := by
  intro σ hσ ξ hξ
  have hT := N37_3.firstTime_mem L A
  have hT0 : 0 < L.firstTime A := N27_4.firstTime_pos hA (by rw [h0]; exact hXA)
  set T := L.firstTime A with hTe
  have mσ : σ ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hσ
  have hrun : (L.through A).run σ = L.run (T * σ) := N1_1.part_run L hT mσ
  have h1 := hin ξ ⟨σ, mσ, hξ⟩
  obtain ⟨x', k1, k2, a, a', k3, k4, k5, k6, k7⟩ := hcov (T * σ)
    ⟨mul_pos hT0 hσ.1, (mul_le_of_le_one_left hσ.1.le hT.2).trans_lt hσ.2⟩ ξ (hrun.symm.trans hξ) ((ε - |ξ + c|) / 2) (by linarith)
  have h2 : |(x':ℝ) + c| + (ε - |ξ + c|) / 2 < ε := by
    have h3 := abs_add_le ((x':ℝ) - ξ) (ξ + c)
    rw [show (x':ℝ) - ξ + (ξ + c) = x' + c by ring] at h3
    linarith
  have e : -(((-x' : ℚ)) : ℝ) = x' := by push_cast; ring
  have hy : |((-x' : ℚ) : ℝ) - c| < ε := by
    rw [← abs_neg, show -(((-x' : ℚ) : ℝ) - c) = x' + c by push_cast; ring]
    linarith [abs_nonneg (ξ + c)]
  have hw : (b.word q (-(((-x' : ℚ)) : ℝ)) 0).ready := by rw [e]; exact k2
  have hF' := hF (-x') hy hw
  rw [e] at hF'
  have hsub : (halfD c ε)ᶜ ⊆ discOut x' ((ε - |ξ + c|) / 2) := compl_subset_compl.2 (image_mono fun ζ hζ => ⟨hζ.1, by
    have h3 := norm_add_le (ζ - ((x' : ℝ) : ℂ)) (((x' : ℝ) + c : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, show ζ - ((x' : ℝ) : ℂ) + (((x' : ℝ) + c : ℝ) : ℂ) = ζ + c by push_cast; ring] at h3
    have h4 : ‖ζ - ((x' : ℝ) : ℂ)‖ < (ε - |ξ + c|) / 2 := hζ.2
    linarith⟩)
  have m1 : a / T ∈ Icc (0:ℝ) 1 := ⟨div_nonneg k3 hT0.le, (div_le_one hT0).2 (k4.le.trans (mul_le_of_le_one_right hT0.le hσ.2.le))⟩
  have m2 : min (a' / T) 1 ∈ Icc (0:ℝ) 1 := ⟨le_min (div_nonneg ((k3.trans k4.le).trans k5.le) hT0.le) zero_le_one, min_le_right _ _⟩
  refine ⟨-x', hy, hw, a / T, min (a' / T) 1, m1.1, (div_lt_iff₀' hT0).2 k4, lt_min ((lt_div_iff₀' hT0).2 k5) hσ.2, m2.2, ?_⟩
  rw [show L.through A = L.part 0 T from rfl, N50_2Fin.TailE.part_part L hT m1 m2, mul_div_cancel₀ _ hT0.ne', hF']
  have h5 : a ≤ T * min (a' / T) 1 := by
    rw [mul_min_of_nonneg _ _ hT0.le, mul_div_cancel₀ _ hT0.ne', mul_one]
    exact le_min (k4.trans k5).le (k4.le.trans (mul_le_of_le_one_right hT0.le hσ.2.le))
  have h6 : T * min (a' / T) 1 ≤ a' := by
    rw [mul_min_of_nonneg _ _ hT0.le, mul_div_cancel₀ _ hT0.ne']; exact min_le_left _ _
  exact N63_1Fin.subarc_trans (N79_1Pos.part_subarc L le_rfl h5 h6 (k4.trans k5))
    (N63_1Fin.subarc_trans k7 (N79_1Clo.through_subarc _ hsub))

end IGBlueprint.Lib.N79_1FedCon
