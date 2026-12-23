import IGBlueprint.Lib.ExtYuShiftRead

/-!
# Lowering the weights by two: the two pairs of curves

`exists_orders`: the reversed pair for the words `pin .right 0 (m + 2) ρ`, `pin .right 2 m ρ` and
the pair for the reversed words, each in its two orders of sampling.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYuShift

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_5Fin

variable {k m ρ : ℝ}

theorem outer_legal (hm : -2 < m) (hρ : -2 < m + ρ) : (pin .right 0 (m + 2) ρ).legal :=
  pin_legal (by norm_num) (by linarith) (by linarith)

theorem inner_legal (hm : -2 < m) (hρ : -2 < m + ρ) : (pin .right 2 m ρ).legal :=
  pin_legal (by norm_num) hm hρ

theorem cum_right (b m ρ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (pin .right b m ρ).cum .right r = m + if 1 ≤ r then ρ else 0 := (pin_cum .right b m ρ hr).1

theorem cum_left (b m ρ : ℝ) {r : ℝ} (hr : 0 ≤ r) : (pin .right b m ρ).cum .left r = b :=
  (pin_cum .right b m ρ hr).2

/-- After the exchange of the ends the holder side is on the right. -/
theorem check_right (b m ρ : ℝ) {r : ℝ} (hr : 0 ≤ r) : (pin .right b m ρ).check.cum .right r = b :=
  check_const (s := .left) (fun _ hr => cum_left b m ρ hr) hr

/-- The two pairs of curves, each in the two orders. -/
structure Orders (k m ρ : ℝ) (κ₁ κ₂ κ₃ κ₄ : Kernel Curve Curve) : Prop where
  mk₁ : IsMarkovKernel κ₁
  mk₂ : IsMarkovKernel κ₂
  mk₃ : IsMarkovKernel κ₃
  mk₄ : IsMarkovKernel κ₄
  /-- The reversed pair. -/
  old : (reverseLaw (chordal k (pin .right 0 (m + 2) ρ)) ⊗ₘ κ₁).map Prod.swap =
    reverseLaw (chordal k (pin .right 2 m ρ)) ⊗ₘ κ₂
  /-- The pair of the reversed words. -/
  new : (chordal k (pin .right 0 (m + 2) ρ).check ⊗ₘ κ₃).map Prod.swap =
    chordal k (pin .right 2 m ρ).check ⊗ₘ κ₄
  ae₁ : ∀ᵐ c ∂chordal k (pin .right 0 (m + 2) ρ),
    κ₁ (changeEnds c) = (sample k (pin .right 2 m ρ) 0 .right c).map changeEnds
  ae₂ : ∀ᵐ x ∂reverseLaw (chordal k (pin .right 2 m ρ)),
    κ₂ x = sample k (pin .right 0 (m + 2) ρ).check 0 .right x
  ae₃ : ∀ᵐ x ∂chordal k (pin .right 0 (m + 2) ρ).check,
    κ₃ x = sample k (pin .right 2 m ρ).check 0 .left x
  ae₄ : ∀ᵐ x ∂chordal k (pin .right 2 m ρ).check,
    κ₄ x = sample k (pin .right 0 (m + 2) ρ).check 0 .right x

theorem exists_orders (h32 : H32) (hY : PairStatement) (hk : flowing k) (hm : -2 < m)
    (hρ : -2 < m + ρ) : ∃ κ₁ κ₂ κ₃ κ₄, Orders k m ρ κ₁ κ₂ κ₃ κ₄ := by
  have ho := flow_ordinary hk
  have hb : (-2 : ℝ) < 0 := by norm_num
  have me := N17_2Rev.measurable_changeEnds
  have mee := me.prodMap me
  have lY := inner_legal hm hρ
  have lC := outer_legal hm hρ
  have lY' := N7_1K.legal_check lY
  have lC' := N7_1K.legal_check lC
  have i1 := prob_chordal hk.1 lY
  have i2 := prob_chordal hk.1 lC
  obtain ⟨J, ⟨κ, hκ, J1, κ1⟩, ⟨η, hη, J2, η1⟩⟩ := exists_pair hY hk hb lC lY
    (fun r hr => by rw [cum_left _ _ _ hr, cum_left _ _ _ hr]; ring)
    (fun r hr => by rw [cum_right _ _ _ hr, cum_right _ _ _ hr]; ring)
  obtain ⟨J', ⟨κ', hκ', J1', κ1'⟩, ⟨η', hη', J2', η1'⟩⟩ := exists_pair hY hk hb lY' lC'
    (fun r hr => check_shift (s := .right) (d := 0 + 2) (fun r hr => by
      rw [cum_right _ _ _ hr, cum_right _ _ _ hr]; ring) hr)
    (fun r hr => by rw [check_right _ _ _ hr, check_right _ _ _ hr]; ring)
  refine ⟨(κ.comap changeEnds me).map changeEnds, (η.comap changeEnds me).map changeEnds, η', κ',
    Kernel.IsMarkovKernel.map _ me, Kernel.IsMarkovKernel.map _ me, hη', hκ', ?_, ?_, ?_, ?_,
    sample_of ho lY' hb (legal_good ho lC') η1', sample_of ho lC' hb (legal_good ho lY') κ1'⟩
  · have e1 : J.map (Prod.map changeEnds changeEnds) =
        reverseLaw (chordal k (pin .right 0 (m + 2) ρ)) ⊗ₘ
          ((κ.comap changeEnds me).map changeEnds) := by
      rw [J1]; exact compProd_invol me me changeEnds_invol κ
    have e2 : (J.map (Prod.map changeEnds changeEnds)).map Prod.swap =
        (J.map Prod.swap).map (Prod.map changeEnds changeEnds) := by
      rw [Measure.map_map measurable_swap mee, Measure.map_map mee measurable_swap]
      rfl
    rw [← e1, e2, J2]; exact compProd_invol me me changeEnds_invol η
  · rw [← J2', swap_swap, J1']
  · filter_upwards [sample_of ho lY hb (legal_good ho lC) κ1] with c hc
    rw [Kernel.map_apply _ me, Kernel.comap_apply, changeEnds_invol, hc]
  · refine AeFactor.ae_map_of_ae me ?_
    filter_upwards [sample_of ho lC hb (legal_good ho lY) η1,
      ae_fine ho lY (pin .right 0 (m + 2) ρ),
      ae_fine ho lY (flipMarks (pin .right 0 (m + 2) ρ))] with y h3 h4 h5
    have h3' : η y = sample k (pin .right 0 (m + 2) ρ) 0 .left y := h3
    rw [Kernel.map_apply _ me, Kernel.comap_apply, changeEnds_invol, h3']
    exact flip_none (σ := .left) h32 hk hb lC (by simp [pin, Word.atSide, Side.select]) h4.good
      (h4.thin .left) (h5.changeEnds.thin .right)

end IGBlueprint.Lib.ExtYuShift
