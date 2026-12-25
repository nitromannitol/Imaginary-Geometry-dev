import QuantumZipper.Proofs.Zipper.FieldLawler4Final
import MoT.S10Sg
import MoT.S10Sh

/-!
# S10: equal lengths on a slit (, piece 10; text Lemma 10.1, `l:ordinarymatch`)

Compared with the text: the pin of `H` is replaced by an arbitrary additive constant `c`, also random and
not assumed measurable ("with any pin"), so the statement is stronger. The driver is `U = γB`, that is
`QuantumZipper.drive (γ^2) B`, and `F_{0,t} = QuantumZipper.revMap U t`. The launch of the slit of `F_{0,t}`
is the point `0` of the centered chart, and `a_t = zeroMinus U t`, `b_t = zeroPlus U t` are its two
preimages under the boundary values of `F_{0,t}`; that there are exactly two is part of the statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (pathOf drive revMapBdry zeroMinus zeroPlus)
open scoped NNReal ENNReal Real Classical

namespace MoT.S10

/-- **Lemma 10.1 of the text (equal lengths on a slit).** Let `0 < γ < 2`, `T > 0`, let `U = γB` be the
driver of the reverse flow without force, and `G` a free field on `ℍ` (modulo constants) independent of
`B`. Let `H` be the field `F_{0,T}^*(G + (2/γ) log|z|)` plus any finite constant `c`, which may be random.
Almost surely, simultaneously for all `t ∈ [0,T]`, the quantum length of `[a_t, 0]` is equal to that of
`[0, b_t]`, where `a_t ≤ 0 ≤ b_t` are the two preimages of the launch of the slit of `F_{0,t}`
(`a_0 = b_0 = 0`); this length is finite, and it is positive for `t > 0`. -/
theorem equal_lengths {γ T : ℝ} (hγ : γ ∈ Ioo 0 2) (hT : 0 < T) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {G : Ω → HField}
    (hB : IsBrownianReal B P) (hG : S03F1.IsFree hWin S03F1.kerH P G)
    (hBG : IndepFun (pathOf B) G P) (c : Ω → ℝ) :
    ∀ᵐ ω ∂P,
      zeroMinus (drive (γ ^ 2) B ω) 0 = 0 ∧ zeroPlus (drive (γ ^ 2) B ω) 0 = 0 ∧
      (∀ t ∈ Ioc 0 T, zeroMinus (drive (γ ^ 2) B ω) t < 0 ∧ 0 < zeroPlus (drive (γ ^ 2) B ω) t ∧
        ∀ x : ℝ, revMapBdry (drive (γ ^ 2) B ω) t x = 0 ↔
          x = zeroMinus (drive (γ ^ 2) B ω) t ∨ x = zeroPlus (drive (γ ^ 2) B ω) t) ∧
      ∀ t ∈ Icc 0 T,
        qLen γ (shift (slitField γ (drive (γ ^ 2) B ω) T (G ω)) (c ω))
            (Icc (zeroMinus (drive (γ ^ 2) B ω) t) 0) =
          qLen γ (shift (slitField γ (drive (γ ^ 2) B ω) T (G ω)) (c ω))
            (Icc 0 (zeroPlus (drive (γ ^ 2) B ω) t)) ∧
        qLen γ (shift (slitField γ (drive (γ ^ 2) B ω) T (G ω)) (c ω))
            (Icc (zeroMinus (drive (γ ^ 2) B ω) t) 0) < ⊤ ∧
        (0 < t → 0 < qLen γ (shift (slitField γ (drive (γ ^ 2) B ω) T (G ω)) (c ω))
            (Icc (zeroMinus (drive (γ ^ 2) B ω) t) 0)) := by
  have hγ0 : 0 < γ := hγ.1
  have hκ : 0 < γ ^ 2 := pow_pos hγ0 2
  have hκ4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  -- a measurable version of the field
  let G' : Ω → HField := hG.meas.mk G
  have hm : Measurable G' := hG.meas.measurable_mk
  have he : G =ᵐ[P] G' := hG.meas.ae_eq_mk
  have hG' : S03F1.IsFree hWin S03F1.kerH P G' := by
    refine ⟨hG.prob, hm.aemeasurable, fun φ hφ => ?_⟩
    rw [← hG.char φ hφ]
    exact integral_congr_ae (by filter_upwards [he] with ω h; rw [h])
  have hBG' : IndepFun (pathOf B) G' P := hBG.congr (ae_eq_refl _) he
  have hX := smp_free hG' hm
  have hXm : Measurable fun h : HField => smp h := measurable_pi_iff.2 fun μ => measurable_smp μ
  have hi : IndepFun (pathOf B) (fun ω => smp (G' ω)) P := hBG'.comp measurable_id hXm
  filter_upwards [he, slit_len hG' hm hγ0 hγ.2 hT hB hBG', hB.cont, hB.eval_zero_ae_eq_zero,
    QuantumZipper.Thm14FromThm13.ae_isSimpleCurveHull_revHull QuantumZipper.RS.rohdeSchrammSimple hκ hκ4 hT P B hB,
    QuantumZipper.theorem1_3_proved (γ ^ 2) hκ hκ4 T hT P B _ hB hX hi,
    QuantumZipper.RevCouplingReg.revCouplingBoundaryMeasureRegular (γ ^ 2) hκ hκ4 T hT P B _ hB hX hi]
    with ω h1 h2 hc h0 hK h3 h4
  rw [Real.sqrt_sq hγ0.le] at h3 h4
  have hW : Continuous (drive (γ ^ 2) B ω) := QuantumZipper.Thm14FromThm13.continuous_drive hc
  have hW0 : drive (γ ^ 2) B ω 0 = 0 := by simp [drive, h0]
  have hgeo := fun t ht => slit_points hW hW0 hT hK (t := t) ht
  have z1 := QuantumZipper.B5.zeroMinus_zero_time hW hW0
  have z2 := QuantumZipper.F2.zeroPlus_zero_time hW hW0
  have hq := h2 h4.2.1 (c ω)
  rw [h1]
  set ρ := QuantumZipper.qBoundaryMeasure γ
    (QuantumZipper.couplingFieldRev (γ ^ 2) (drive (γ ^ 2) B ω) T (smp (G' ω))) with hρ
  have hr : ρ.restrict {0}ᶜ = ρ := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; simpa using h4.1 0)
  rw [hr] at hq
  set C := ENNReal.ofReal (Real.exp (γ / 2 * c ω)) * ENNReal.ofReal (cL γ) with hC
  have hC0 : 0 < C := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hCT : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨z1, z2, fun t ht => ⟨(hgeo t ht).1, (hgeo t ht).2.1, (hgeo t ht).2.2.1⟩, fun t ht => ?_⟩
  rw [hq]
  simp only [Measure.smul_apply, smul_eq_mul]
  refine ⟨?_, ENNReal.mul_lt_top hCT (h4.2.2 _ _), fun h => ENNReal.mul_pos hC0.ne' ?_⟩
  · rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, z1, z2]
    · obtain ⟨g1, g2, -, g4, g5⟩ := hgeo t ⟨h, ht.2⟩
      rw [h3.2.1 _ _ g1 g2 g4 g5]
  · exact ((h4.2.1 _ _ (hgeo t ⟨h, ht.2⟩).1).trans_le (measure_mono Ioo_subset_Icc_self)).ne'

end MoT.S10
