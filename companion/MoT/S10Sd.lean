import MoT.S10Sc

/-!
# S10, slit field, part d: circle averages of the zipper's coupling field

The coupling field `𝔥_T + X∘f_T` of the zipper and `(2/γ) log|·| + smp (sG)` have the same circle averages at
all dyadic centres and radii, almost surely; hence the same approximants of the boundary length.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar FieldSample pairRaw revMap hTrev h0rev Qc IsFreeGFFModConstH pathOf drive ofFun coordChange couplingFieldRev foldedCircle radius dyadicRoundC avgReg bdryApprox radius_pos)
open QuantumZipper.CharFun (Wof Y2f)
open QuantumZipper.TReg (moll mollTF)
open MoT.S03F1 (kerH IsFree)
open scoped NNReal ENNReal Real

local notation "ℍu" => QuantumZipper.H

namespace MoT.S10

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField} {γ T : ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- The mollified folded circle as a test of ours. -/
def mT (w : ℂ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) : HTest :=
  ⟨moll w r ε, (mollTF w hr hε).2.1, (mollTF w hr hε).2.2.1, (mollTF w hr hε).2.2.2⟩

theorem coup_eq {κ : ℝ} (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, ℝ)) (x : FieldSample) :
    couplingFieldRev κ (Wof κ T hT f) T x = Y2f κ T hT f x := rfl

theorem coup_circle (hG : IsFree hWin kerH P G) (hm : Measurable G) (hγ : 0 < γ) (hT : 0 < T)
    (hB : IsBrownianReal B P) (hBG : IndepFun (pathOf B) G P) {g : Ω → C(Icc (0 : ℝ) T, ℝ)}
    (hg : Drv (γ ^ 2) T hT.le B G P g) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, couplingFieldRev (γ ^ 2) (Wof (γ ^ 2) T hT.le (g ω)) T (smp (G ω)) (foldedCircle w r) =
      (ofFun (h0rev (γ ^ 2)) + smp (sG γ T hT.le g G ω)) (foldedCircle w r) := by
  have := hG.prob
  have hF := slit_free hG hm hγ hT hB hBG hg
  have hFm := measurable_sG hγ hT.le hm hg.meas
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  have he1 : ∀ n, e n ≤ 1 := fun n => (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hXm : Measurable fun h : HField => smp h := measurable_pi_iff.2 fun μ => measurable_smp μ
  have hi : IndepFun g (fun ω => smp (G ω)) P := hg.ind.comp measurable_id hXm
  have h1 := QuantumZipper.TReg.tendstoInMeasure_pairRaw_moll_random (γ ^ 2) hT.le (smp_free hG hm) hg.meas hi
    w hr he0 he1 he
  have h2 := QuantumZipper.TReg.tendstoInMeasure_pairRaw_moll_h0rev (γ ^ 2) (smp_free hF hFm) w hr he0 he1 he
  have h3 : ∀ n, (fun ω => pairRaw (ofFun (h0rev (γ ^ 2)) + smp (sG γ T hT.le g G ω)) (moll w r (e n))) =ᵐ[P]
      fun ω => pairRaw (couplingFieldRev (γ ^ 2) (Wof (γ ^ 2) T hT.le (g ω)) T (smp (G ω))) (moll w r (e n)) := by
    intro n
    filter_upwards [slit_random hG hm hγ hT.le hg.meas hg.ind (mT w hr (he0 n)), smp_pairRaw hF (mT w hr (he0 n))]
      with ω k1 k2
    have k3 := pairRaw_log hγ (smp (sG γ T hT.le g G ω)) (mT w hr (he0 n))
    rw [k2, sG_apply, add_sub_cancel] at k3
    exact k3.trans k1
  exact tendstoInMeasure_ae_unique h1 (h2.congr_left h3)

theorem coup_avg (hG : IsFree hWin kerH P G) (hm : Measurable G) (hγ : 0 < γ) (hT : 0 < T)
    (hB : IsBrownianReal B P) (hBG : IndepFun (pathOf B) G P) {g : Ω → C(Icc (0 : ℝ) T, ℝ)}
    (hg : Drv (γ ^ 2) T hT.le B G P g) :
    ∀ᵐ ω ∂P, bdryApprox γ (couplingFieldRev (γ ^ 2) (drive (γ ^ 2) B ω) T (smp (G ω))) =
      bdryApprox γ (smp (sG γ T hT.le g G ω) + ofFun (h0rev (γ ^ 2))) := by
  have h1 : ∀ᵐ ω ∂P, ∀ (n k : ℕ) (a b : ℤ),
      couplingFieldRev (γ ^ 2) (Wof (γ ^ 2) T hT.le (g ω)) T (smp (G ω))
        (foldedCircle ⟨a / (2 : ℝ) ^ n, b / (2 : ℝ) ^ n⟩ (radius k)) =
      (ofFun (h0rev (γ ^ 2)) + smp (sG γ T hT.le g G ω))
        (foldedCircle ⟨a / (2 : ℝ) ^ n, b / (2 : ℝ) ^ n⟩ (radius k)) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_all_iff.2 fun a => ae_all_iff.2 fun b =>
      coup_circle hG hm hγ hT hB hBG hg _ (radius_pos k)
  filter_upwards [h1, hg.eq] with ω h h2
  have e0 : couplingFieldRev (γ ^ 2) (drive (γ ^ 2) B ω) T (smp (G ω)) =
      couplingFieldRev (γ ^ 2) (Wof (γ ^ 2) T hT.le (g ω)) T (smp (G ω)) := by
    unfold couplingFieldRev; rw [h2]
  have e1 : ∀ k z, avgReg (couplingFieldRev (γ ^ 2) (drive (γ ^ 2) B ω) T (smp (G ω))) k z =
      avgReg (smp (sG γ T hT.le g G ω) + ofFun (h0rev (γ ^ 2))) k z := by
    intro k z
    rw [e0, add_comm (smp _)]
    unfold avgReg
    congr 1
    funext n
    exact h n k _ _
  funext k
  unfold bdryApprox
  simp_rw [e1]

end MoT.S10
