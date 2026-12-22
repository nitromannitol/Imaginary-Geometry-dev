import IGBlueprint.Lib.N27_4FinPairing
import IGBlueprint.Lib.N27_4FinNest
import IGBlueprint.Lib.N27_3FinPairDef

/-!
# Node 28.2, piece P2g: the partial sums of the two words of a gate

`gate_first`, `gate_second`: with `δ = e.sign * height / lam > 0`, the partial sums of the two words of the ordered
gate `gateOf k 0 e.sign α β` are `0` or `δ`, except between the roots, where they are `0` or `δ - 2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P2

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N27_4Fin

theorem sign_opp (e : Side) : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]

theorem eq_or_opp (s e : Side) : s = e ∨ s = e.opp := by cases s <;> cases e <;> simp [Side.opp]

/-- A partial sum of a word from the value of the data just beyond the point. -/
theorem cum_eq {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) {x θ c r u : ℝ} (hr : 0 ≤ r) (s : Side) (hu : r < u)
    (h : ∀ v ∈ Ioo r u, b.value (s.sign * v + x) + θ * chi k = s.sign * lam k * (1 + c)) :
    (b.word k x θ).cum s r = c := by
  have h1 := cum_out hk hb x θ s hr
  have h2 : outL b.value s (s.sign * r + x) = s.sign * lam k * (1 + c) - θ * chi k := by
    cases s
    · refine limL_eq ?_
      have hs : Side.left.sign = -1 := rfl
      rw [hs] at h ⊢
      filter_upwards [Ioo_mem_nhdsLT (show -1 * u + x < -1 * r + x by linarith)] with z hz
      have h3 := h (x - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rw [show -1 * (x - z) + x = z by ring] at h3
      linarith
    · refine limR_eq ?_
      have hs : Side.right.sign = 1 := rfl
      rw [hs] at h ⊢
      filter_upwards [Ioo_mem_nhdsGT (show 1 * r + x < 1 * u + x by linarith)] with z hz
      have h3 := h (z - x) ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [show 1 * (z - x) + x = z by ring] at h3
      linarith
  rw [h2, sub_add_cancel] at h1
  have h3 : s.sign * lam k ≠ 0 := mul_ne_zero (side_ne s) (N4_3.lam_pos hk).ne'
  linarith [mul_left_cancel₀ h3 h1]

/-! ### The data of the gate along the direction of the second root -/

section

variable (k α β : ℝ) (e : Side)

theorem gate_far {t : ℝ} (ht : 1 < t) :
    (gateOf k 0 e.sign α β).steps.value (e.sign * t) = e.sign * lam k - β * chi k := by
  have hs : e.sign = -1 ∨ e.sign = 1 := by cases e <;> simp [Side.sign]
  generalize e.sign = σ at hs ⊢
  show (if 0 < (σ * t - (0 + σ) / 2) * (σ - 0) then (if σ * t < σ then -lam k else lam k) - β * chi k
    else (if σ * t < 0 then -lam k else lam k) - α * chi k) = _
  rcases hs with rfl | rfl
  · rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]; ring
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; ring

theorem gate_late {t : ℝ} (h1 : 1 / 2 < t) (ht : t < 1) :
    (gateOf k 0 e.sign α β).steps.value (e.sign * t) = -(e.sign * lam k) - β * chi k := by
  have hs : e.sign = -1 ∨ e.sign = 1 := by cases e <;> simp [Side.sign]
  generalize e.sign = σ at hs ⊢
  show (if 0 < (σ * t - (0 + σ) / 2) * (σ - 0) then (if σ * t < σ then -lam k else lam k) - β * chi k
    else (if σ * t < 0 then -lam k else lam k) - α * chi k) = _
  rcases hs with rfl | rfl
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; ring
  · rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]; ring

theorem gate_early {t : ℝ} (h1 : 0 < t) (ht : t < 1 / 2) :
    (gateOf k 0 e.sign α β).steps.value (e.sign * t) = e.sign * lam k - α * chi k := by
  have hs : e.sign = -1 ∨ e.sign = 1 := by cases e <;> simp [Side.sign]
  generalize e.sign = σ at hs ⊢
  show (if 0 < (σ * t - (0 + σ) / 2) * (σ - 0) then (if σ * t < σ then -lam k else lam k) - β * chi k
    else (if σ * t < 0 then -lam k else lam k) - α * chi k) = _
  rcases hs with rfl | rfl
  · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; ring

theorem gate_back {t : ℝ} (ht : t < 0) :
    (gateOf k 0 e.sign α β).steps.value (e.sign * t) = -(e.sign * lam k) - α * chi k := by
  have hs : e.sign = -1 ∨ e.sign = 1 := by cases e <;> simp [Side.sign]
  generalize e.sign = σ at hs ⊢
  show (if 0 < (σ * t - (0 + σ) / 2) * (σ - 0) then (if σ * t < σ then -lam k else lam k) - β * chi k
    else (if σ * t < 0 then -lam k else lam k) - α * chi k) = _
  rcases hs with rfl | rfl
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; ring
  · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring

end

/-! ### The partial sums -/

variable {k α β : ℝ} {e : Side}

/-- The angle gap in units of `lam`. -/
theorem gate_gap (hk : 0 < k) (hg : (gateOf k 0 e.sign α β).ordered k e) :
    ∃ d > 0, e.sign * lam k * d = (α - β) * chi k := by
  have h1 : 0 < e.sign * ((α - β) * chi k) := hg.2.2
  have h2 := N4_3.lam_pos hk
  refine ⟨e.sign * ((α - β) * chi k) / lam k, div_pos h1 h2, ?_⟩
  have h3 := side_sq e
  field_simp
  rw [pow_two, h3, one_mul]

/-- **The partial sums of the first word.** -/
theorem gate_first (hk : 0 < k) (hg : (gateOf k 0 e.sign α β).ordered k e) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ((gateOf k 0 e.sign α β).steps.word k 0 α).cum s r ∨
      s = e ∧ 0 < r ∧ r < 1 ∧ -2 < ((gateOf k 0 e.sign α β).steps.word k 0 α).cum s r := by
  obtain ⟨d, hd, h1⟩ := gate_gap hk hg
  have hv := hg.1.1
  rcases eq_or_opp s e with rfl | rfl
  · rcases lt_or_ge r (1 / 2) with h2 | h2
    · refine Or.inl (cum_eq (c := 0) hk hv hr s h2 fun v hv => ?_).ge
      rw [add_zero, gate_early k α β s (hr.trans_lt hv.1) hv.2]; ring
    · rcases lt_or_ge r 1 with h3 | h3
      · refine Or.inr ⟨rfl, by linarith, h3, ?_⟩
        rw [cum_eq (c := d - 2) hk hv hr s h3 fun v hv => ?_]
        · linarith
        · rw [add_zero, gate_late k α β s (h2.trans_lt hv.1) hv.2]; linear_combination -h1
      · left
        rw [cum_eq (c := d) hk hv hr s (lt_add_one r) fun v hv => ?_]
        · exact hd.le
        · rw [add_zero, gate_far k α β s (h3.trans_lt hv.1)]; linear_combination -h1
  · refine Or.inl (cum_eq (c := 0) hk hv hr e.opp (lt_add_one r) fun v hv => ?_).ge
    rw [sign_opp, add_zero, neg_mul, ← mul_neg, gate_back k α β e (by linarith [hv.1])]; ring

/-- **The partial sums of the second word.** -/
theorem gate_second (hk : 0 < k) (hg : (gateOf k 0 e.sign α β).ordered k e) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ((gateOf k 0 e.sign α β).steps.word k e.sign β).cum s r ∨
      s = e.opp ∧ 0 < r ∧ r < 1 ∧ -2 < ((gateOf k 0 e.sign α β).steps.word k e.sign β).cum s r := by
  obtain ⟨d, hd, h1⟩ := gate_gap hk hg
  have hv := hg.1.1
  rcases eq_or_opp s e with rfl | rfl
  · refine Or.inl (cum_eq (c := 0) hk hv hr s (lt_add_one r) fun v hv => ?_).ge
    rw [show s.sign * v + s.sign = s.sign * (v + 1) by ring, gate_far k α β s (by linarith [hv.1])]; ring
  · have e1 : ∀ v : ℝ, e.opp.sign * v + e.sign = e.sign * (1 - v) := fun v => by rw [sign_opp]; ring
    rcases lt_or_ge r (1 / 2) with h2 | h2
    · refine Or.inl (cum_eq (c := 0) hk hv hr e.opp h2 fun v hv => ?_).ge
      rw [e1, gate_late k α β e (by linarith [hv.2]) (by linarith [hv.1]), sign_opp]; ring
    · rcases lt_or_ge r 1 with h3 | h3
      · refine Or.inr ⟨rfl, by linarith, h3, ?_⟩
        rw [cum_eq (c := d - 2) hk hv hr e.opp h3 fun v hv => ?_]
        · linarith
        · rw [e1, gate_early k α β e (by linarith [hv.2]) (by linarith [hv.1]), sign_opp]; linear_combination h1
      · left
        rw [cum_eq (c := d) hk hv hr e.opp (lt_add_one r) fun v hv => ?_]
        · exact hd.le
        · rw [e1, gate_back k α β e (by linarith [hv.1]), sign_opp]; linear_combination h1

theorem gate_legal (hk : 0 < k) (hg : (gateOf k 0 e.sign α β).ordered k e) :
    ((gateOf k 0 e.sign α β).steps.word k 0 α).legal ∧ ((gateOf k 0 e.sign α β).steps.word k e.sign β).legal := by
  refine ⟨⟨word_ordered _ k 0 α, fun s r hr => ?_⟩, ⟨word_ordered _ k _ β, fun s r hr => ?_⟩⟩
  · exact (gate_first hk hg s hr).elim (fun h => by linarith) fun h => h.2.2.2
  · exact (gate_second hk hg s hr).elim (fun h => by linarith) fun h => h.2.2.2

end IGBlueprint.Lib.N28_2P2
