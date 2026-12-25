import IGBlueprint.Lib.N72_4FinPrbClk
import IGBlueprint.Lib.N72_7FinAcs
import MoT.S15A52E
import MoT.S15A51

/-!
# 15.A52, part H: the record of the arm is read near the contact

`Rule γ L r Ψ S`: the rule `Ψ` and the test `S` of 15.A42 on radius `r` (with the hypothesis `BanksRead` for the test, see `S15A4`).
* `read_true`: for the field in the chart of the contact and a good arm the rule gives the record. The field is singular at `1`, so its length has
  no readings; it is corrected near `1`, where the left sector does not see it.
* `succeed`: in the model the test succeeds for all large heights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A52

open MoT.Anc MoT.Sk15

variable {γ w x θ L r ε b : ℝ} {h : HField} {c : Curve}

/-- The rule and the test of 15.A42 on radius `r`. -/
def Rule (γ L r : ℝ) (Ψ : ℝ × Fld (ballWin hWin r) × Curve → Chain (Bead γ)) (S : Set (ℝ × Fld (ballWin hWin r) × Curve)) : Prop :=
  ∀ (h : HField) (c : Curve) (b : ℝ), ArmGood c → LengthReadings γ h → qLen γ h c.realTrace = 0 →
    ((b, near r h, c.stub r) ∈ S → record γ L (sector γ 0 (one (shift h b) c)) = Ψ (b, near r h, c.stub r)) ∧
    (S15A4.BanksRead γ r h c → ∀ y : ℝ, 0 < y → realPt (-y) ∈ (c.stub r).trace →
      ENNReal.ofReal (L + 1) ≤ qLen γ (shift h b) (Ioo (-y) 0) → (b, near r h, c.stub r) ∈ S)

/-- The correction is not seen near `0`. -/
theorem near_corr (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hr : r ≤ 1 / 2) (h : HField) :
    near r (h + regular hWin (un γ θ ε)) = near r h := by
  have hle := S11ZG.ballWin_le hWin r
  rw [S11ZG.near_add]
  have e : near r (regular hWin (un γ θ ε)) = regular (ballWin hWin r) fun _ => 0 := by
    show restrictField (ballWin hWin r) (regular hWin (un γ θ ε)) = _
    rw [S03S2.rest_reg hle (S03S2.loc_cont un_cont)]
    refine S03S2.reg_congr fun z hz => un_zero hε ?_
    have h1 : ‖z‖ < r := (S11ZA2.mem_ballH.1 hz).1
    have h2 := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at h2
    linarith
  rw [e]
  refine S03S2.fext fun φ => ?_
  rw [S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont continuousOn_const)]
  simp

/-- **The rule gives the record for the field in the chart of the contact.** -/
theorem read_true (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hr : r ≤ 1 / 2) {Ψ : ℝ × Fld (ballWin hWin r) × Curve → Chain (Bead γ)}
    {S : Set (ℝ × Fld (ballWin hWin r) × Curve)} (H : Rule γ L r Ψ S) {κ : Measure Curve} [SFinite κ]
    (hκ : ∀ᵐ c ∂κ, ArmGood c ∧ realPt 1 ∉ c.trace ∧ volume c.realTrace = 0) :
    ∀ᵐ q ∂(Mx γ θ x).prod κ, ∀ b, (b, near r q.1, q.2.stub r) ∈ S →
      record γ L (sector γ 0 (one (shift q.1 b) q.2)) = Ψ (b, near r q.1, q.2.stub r) := by
  have h1 : ∀ᵐ q ∂(Mx γ θ x).prod κ, ∀ n : ℕ, LengthReadings γ (q.1 + regular hWin (un γ θ (1 / ((n : ℝ) + 2)))) ∧
      qLen γ (q.1 + regular hWin (un γ θ (1 / ((n : ℝ) + 2)))) q.2.realTrace = 0 :=
    ae_all_iff.2 fun n => ae_reads hγ hx (by positivity) (hκ.mono fun c hc => hc.2.2)
  filter_upwards [h1, Measure.quasiMeasurePreserving_snd.ae hκ] with q a b0 b hb
  obtain ⟨b1, b2, -⟩ := b0
  obtain ⟨ε0, h0, hoff⟩ := left_off b2
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
  set ε : ℝ := 1 / ((n : ℝ) + 2) with hεd
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hε : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hε0 : ε ≤ ε0 := (one_div_le_one_div_of_le (by linarith) (by linarith)).trans hn.le
  have e1 := near_corr (γ := γ) (θ := θ) hε hε2 hr q.1
  have h2 := (H (q.1 + regular hWin (un γ θ ε)) q.2 b b1 (a n).1 (a n).2).1 (by rw [e1]; exact hb)
  rw [e1] at h2
  have e2 : shift (q.1 + regular hWin (un γ θ ε)) b = shift q.1 b + regular hWin (un γ θ ε) := add_right_comm _ _ _
  rw [← h2, e2, sector_congr b1.simple b1.order (shift q.1 b) un_cont fun p hp z hz => un_zero hε ?_]
  by_contra hz'
  refine hoff p hp z ?_ hz
  rw [norm_sub_rev]
  exact (not_le.1 hz').trans_le hε0

/-- Large heights give large lengths. -/
theorem large (hγ : 0 < γ) (hl : LengthReadings γ h) (B : Set ℝ) (hB : 0 < qLen γ h B) (M : ℝ) :
    ∀ᶠ b in atTop, ENNReal.ofReal M ≤ qLen γ (shift h b) B := by
  have e : ∀ b, qLen γ (shift h b) B = ENNReal.ofReal (Real.exp (γ / 2 * b)) * qLen γ h B := fun b => by
    have h1 : qLen γ (shift h b) = (qLen γ h).withDensity fun _ => ENNReal.ofReal (Real.exp (γ / 2 * b)) := hl.add (fun _ => b) continuousOn_const
    rw [h1, withDensity_const]; rfl
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ≤ qLen γ h B := by
    have h1 : min (qLen γ h B) 1 ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    refine ⟨(min (qLen γ h B) 1).toReal, ENNReal.toReal_pos (lt_min hB one_pos).ne' h1, ?_⟩
    rw [ENNReal.ofReal_toReal h1]; exact min_le_left _ _
  have h2 : Tendsto (fun b : ℝ => Real.exp (γ / 2 * b) * t) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))).atTop_mul_const ht
  filter_upwards [h2.eventually_ge_atTop M] with b hb
  rw [e]
  refine (ENNReal.ofReal_le_ofReal hb).trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right ht' _

/-- **In the model the rule gives the record, and the test succeeds for all large heights.** -/
theorem read_model (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hr0 : 0 < r) (hr : r ≤ 1)
    {Ψ : ℝ × Fld (ballWin hWin r) × Curve → Chain (Bead γ)} {S : Set (ℝ × Fld (ballWin hWin r) × Curve)} (H : Rule γ L r Ψ S) :
    ∀ᵐ q ∂(modelH 0).prod (S15A51.arm γ w), (∀ b, (b, near r q.1, q.2.stub r) ∈ S →
      record γ L (sector γ 0 (one (shift q.1 b) q.2)) = Ψ (b, near r q.1, q.2.stub r)) ∧
      ∀ᶠ b in atTop, (b, near r q.1, q.2.stub r) ∈ S := by
  filter_upwards [(S15A51.product_model hγ hw hw').2, banks_model hγ hw hw'] with q ⟨a1, a2, a3, a4⟩ hB
  refine ⟨fun b hb => (H q.1 q.2 b a1 a2 a3).1 hb, ?_⟩
  obtain ⟨y, hy, hy1, hy2⟩ := a4 r hr0
  filter_upwards [large hγ.1 a2 _ hy2 (L + 1)] with b hb
  exact (H q.1 q.2 b a1 a2 a3).2 (hB r hr) y hy hy1 hb

end MoT.S15A52
