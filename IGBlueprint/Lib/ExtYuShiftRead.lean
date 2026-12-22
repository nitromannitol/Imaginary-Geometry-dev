import IGBlueprint.Lib.ExtYuShiftCut
import IGBlueprint.Lib.N6_5FinFirst
import IGBlueprint.Lib.N10_6FinDer

/-!
# Lowering the weights by two: the pocket of the outer curve read at the mark

The three words are `pin .right 0 (m + 2) ρ` (outer curve), `pin .right 2 m ρ` (inner curve) and
`pin .right 0 m ρ` (the inner curve read in the pocket of the outer one). They have the same
factor `Fv k ρ`.

* `pocket_read`: beside a typical outer curve the factor of the inner curve is the factor of the
  outer curve times the factor of the branch, and the branch has the law of the third word;
* `mean_lt_top`: for `ρ ≤ 0` the factor is bounded, so its mean is finite.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYuShift

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_5Fin

variable {k m ρ b : ℝ} {c : Curve}

/-- The factor of one mark of weight `ρ` at distance one on the right. -/
def Fv (k ρ : ℝ) (z : Curve) : ℝ≥0∞ := ENNReal.ofReal (Dv (-1) z ^ reversalExponent k (-ρ))

theorem measurable_Fv (k ρ : ℝ) : Measurable (Fv k ρ) :=
  ((measurable_Dv _).pow_const _).ennreal_ofReal

theorem Fv_ne_zero (k ρ : ℝ) (z : Curve) : Fv k ρ z ≠ 0 :=
  (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (Dv_pos _ _) _)).ne'

theorem Fv_ne_top (k ρ : ℝ) (z : Curve) : Fv k ρ z ≠ ∞ := ENNReal.ofReal_ne_top

theorem Tv_right (k m ρ : ℝ) (z : Curve) :
    Tv k ((pin .right b m ρ).atSide .right) z = Dv (-1) z ^ reversalExponent k (-ρ) := by
  show Tv k [(0, m), (1, ρ)] z = _
  unfold Tv
  refine (Fin.prod_univ_two _).trans ?_
  simp

theorem Gv_pin (k b m ρ : ℝ) (z : Curve) : ENNReal.ofReal (Gv k (pin .right b m ρ) z) = Fv k ρ z := by
  have h1 : Tv k (pin .right b m ρ).right z = _ := Tv_right (b := b) k m ρ z
  have h2 : Tv k (pin .right b m ρ).left z = 1 := by
    show Tv k [(0, b)] z = _
    unfold Tv
    simp
  rw [Gv, h1, h2, mul_one]
  rfl

/-- The reversal statement for the three words. -/
theorem rev_iff : Rev k (pin .right b m ρ) ↔ ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
    reverseLaw (chordal k (pin .right b m ρ)) =
      C • (chordal k (pin .right b m ρ).check).withDensity (Fv k ρ) := by
  unfold Rev
  simp only [Gv_pin]

/-- The inner curve beside a typical outer curve, read at the mark. -/
theorem pocket_read (hk : ordinary k) (hm : -2 < m) (hρ : -2 < m + ρ)
    (f1 : Fine (pin .right 2 m ρ) c) (f2 : Fine (flipMarks (pin .right 2 m ρ)) c) :
    ∃ q : Pocket,
      ((sample k (pin .right 2 m ρ) 0 .right c).map changeEnds).map q.branch =
        reverseLaw (chordal k (pin .right 0 m ρ)) ∧
      HasLawOn (sample k (pin .right 2 m ρ).check 0 .left (changeEnds c)) q.branch
        (chordal k (pin .right 0 m ρ).check) ∧
      ∀ᵐ y ∂sample k (pin .right 2 m ρ).check 0 .left (changeEnds c),
        Fv k ρ y = Fv k ρ (changeEnds c) * Fv k ρ (q.branch y) := by
  have hc := f1.good
  have lY : (pin .right 2 m ρ).legal := pin_legal (by norm_num) hm hρ
  have lP : (pin .right 0 m ρ).legal := pin_legal (by norm_num) hm hρ
  have hside : (pin .right 2 m ρ).atSide .right = [(0, m), (1, ρ)] := rfl
  have hone : ∀ n ∈ (pin .right 2 m ρ).atSide .right, n.1 = 0 ∨ n.1 = 1 := by
    rw [hside]; simp
  have el : N6_5Fin.low ((pin .right 2 m ρ).atSide .right) = m := by
    rw [hside]; simp [N6_5Fin.low]
  have eh : N6_5Fin.high ((pin .right 2 m ρ).atSide .right) = ρ := by
    rw [hside]; simp [N6_5Fin.high]
  have hmiss : realPt 1 ∉ c.trace := by simpa using f1.rat 1 one_ne_zero
  obtain ⟨p, q, hM⟩ := exists_mate hc one_ne_zero hmiss
  have hs : p.side = .right := N6_6.side_eq_of_sign (N6_6.ispec_sign hM.fst) (by simp [Side.sign])
  have hread := reads_pin (b := 0) (v := pin .right 2 m ρ) one_ne_zero hone hM.fst hs
  rw [el, eh] at hread
  obtain ⟨g1, g2, g3⟩ := one_branch hk hc lY (by norm_num) (f1.thin .right)
    (f2.changeEnds.thin .left) hM hs ⟨lP, hread⟩
  have hq : q.side = .left := by rw [hM.side, hs]; rfl
  refine ⟨q, g1, g2, ?_⟩
  have hfin : ∀ᵐ y ∂sample k (pin .right 2 m ρ).check 0 .left (changeEnds c),
      Fine (pin .right 0 m ρ) (q.branch y) :=
    ae_of_ae_map g2.1 (by rw [g2.2]; exact ae_fine hk (N7_1K.legal_check lP) _)
  filter_upwards [g3, hfin] with y h1 h2
  have h3 := mark_factor (k := k) (b := 0) (m := m) (σ := .right) one_ne_zero hone hc hM hq h1 h2
  rw [eh, Tv_right, Tv_right] at h3
  rw [← Gv_pin k 0 m ρ (q.branch y)]
  unfold Fv
  rw [h3, ENNReal.ofReal_mul (Real.rpow_pos_of_pos (Dv_pos _ _) _).le]

/-- The mean factor of the third word. -/
def Zv (k m ρ : ℝ) : ℝ≥0∞ := ∫⁻ z, Fv k ρ z ∂chordal k (pin .right 0 m ρ).check

/-- The factor is bounded for nonpositive `ρ`. -/
theorem Fv_le (hk : flowing k) (hρ : ρ ≤ 0) (hc : Good c) (h : realPt (-1) ∉ c.trace) :
    Fv k ρ c ≤ ENNReal.ofReal ((1 / 48 : ℝ) ^ reversalExponent k (-ρ)) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := N10_6Fin.sideD_ge hc.1 hc.2 h
  rw [Dv_eq hc (by norm_num) h]
  refine Real.rpow_le_rpow_of_nonpos (by norm_num) h1 ?_
  unfold reversalExponent
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (neg_nonneg.2 hρ)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [hk.2]) (by linarith [hk.1])

/-- **Finiteness of the mean factor.** -/
theorem Zv_ne_top (hk : flowing k) (hm : -2 < m) (hρ : -2 < m + ρ) (h0 : ρ ≤ 0) :
    Zv k m ρ ≠ ∞ := by
  have lP : (pin .right 0 m ρ).legal := pin_legal (by norm_num) hm hρ
  have ho := flow_ordinary hk
  have := prob_chordal hk.1 (N7_1K.legal_check lP)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (1 / 48 : ℝ) ^ reversalExponent k (-ρ))) ?_
  calc Zv k m ρ ≤ ∫⁻ _, ENNReal.ofReal ((1 / 48 : ℝ) ^ reversalExponent k (-ρ))
        ∂chordal k (pin .right 0 m ρ).check := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_fine ho (N7_1K.legal_check lP) (pin .right 0 m ρ)] with z hz
        exact Fv_le hk h0 hz.good (by simpa using hz.rat (-1) (by norm_num))
    _ = _ := by simp

theorem Zv_ne_zero (hk : flowing k) (hm : -2 < m) (hρ : -2 < m + ρ) : Zv k m ρ ≠ 0 := by
  have lP : (pin .right 0 m ρ).legal := pin_legal (by norm_num) hm hρ
  have := prob_chordal hk.1 (N7_1K.legal_check lP)
  intro h
  have h1 := (lintegral_eq_zero_iff (measurable_Fv k ρ)).1 h
  obtain ⟨z, hz⟩ := h1.exists
  exact Fv_ne_zero k ρ z hz

/-- The mean of the factor of the inner curve beside a typical outer curve. -/
theorem mean_beside (hk : ordinary k) (hm : -2 < m) (hρ : -2 < m + ρ)
    (f1 : Fine (pin .right 2 m ρ) c) (f2 : Fine (flipMarks (pin .right 2 m ρ)) c) :
    ∫⁻ y, Fv k ρ y ∂sample k (pin .right 2 m ρ).check 0 .left (changeEnds c) =
      Fv k ρ (changeEnds c) * Zv k m ρ := by
  obtain ⟨q, -, h2, h3⟩ := pocket_read hk hm hρ f1 f2
  have mF := measurable_Fv k ρ
  rw [lintegral_congr_ae h3, lintegral_const_mul' _ _ (Fv_ne_top _ _ _), Zv, ← h2.2,
    lintegral_map' mF.aemeasurable h2.1]

end IGBlueprint.Lib.ExtYuShift
