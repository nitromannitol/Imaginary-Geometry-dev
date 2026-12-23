import IGBlueprint.Lib.N69_4FinUseFix
import IGBlueprint.Lib.N69_2FinGapGeo
import IGBlueprint.Lib.N47_2FinLawPrdWrd

/-!
# Gap by gap: the word of a gap

`perA_of`: the bounds of `inherits` give all angles of the window. `ready_iff`: the first strand is ready if and only if the values next to the root allow it.
`meas_fst`: the words with an admissible rational first angle form a measurable set. `fst_wall`: if one side next to the root is a wall, there is such an angle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_4Use

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (dual_flowing)
open IGBlueprint.Lib.N47_4Fin (angs)
open IGBlueprint.Lib.N69_3Fin (PerA)

variable {K : ℝ} {b : Steps} {v : Word} {φ : ℝ}

/-- The constants. -/
theorem consts (hK : 4 < K) : 0 < lam (dual K) ∧ lam K = dual K / 4 * lam (dual K) ∧ π * chi (dual K) = (2 - dual K / 2) * lam (dual K) ∧ dual K * K = 16 ∧
    0 < chi (dual K) := by
  have hk := dual_flowing hK
  exact ⟨N17_1Fin.lam_pos hk.1, N16_1Fin.lam_dual hk.1 (by unfold dual; field_simp), N16_1Fin.pi_chi hk.1, by unfold dual; field_simp, N27_5Fin.chi_pos hk⟩

/-- **The bounds of the data give all angles of the window.** -/
theorem perA_of (hK : 4 < K) (hb : b.valid) (hl : (b.innerWord K).legal) (hc : ∀ s r, 0 ≤ r → (b.innerWord K).cum s r ≤ crit K) : PerA (dual K) b := by
  intro U hU i hi s x hx hn
  obtain ⟨c1, c2, c3, c4, c5⟩ := consts hK
  have h1 := (N49_5Fin.value_bd (by linarith) hb hl hc hx hn).1
  have h2 := abs_le.1 (hU i hi)
  have h3 : lam K * (crit K + 3) = (2 - dual K / 4) * lam (dual K) := by unfold crit; rw [c2]; linear_combination (lam (dual K) / 8) * c4
  show avoid (dual K) - 2 < -1 + s.sign * (b.value x + i.θ * chi (dual K)) / lam (dual K)
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ c1]
  unfold avoid
  have h4 : -(π / 2 * chi (dual K)) ≤ s.sign * (i.θ * chi (dual K)) := by
    have := mul_le_mul_of_nonneg_right h2.1 c5.le
    have := mul_le_mul_of_nonneg_right h2.2 c5.le
    cases s <;> simp only [Side.sign] <;> linarith
  rw [h3] at h1
  nlinarith

/-- **When the first strand is ready.** -/
theorem ready_iff (hK : 4 < K) (hb : b.valid) (φ : ℝ) : (b.word (dual K) 0 φ).ready ↔
    ∀ s : Side, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < lam (dual K) + s.sign * (b.value (s.sign * t) + φ * chi (dual K)) := by
  have hk := dual_flowing hK
  obtain ⟨c1, -⟩ := consts hK
  have ho : (b.word (dual K) 0 φ).ordered := N5_2.word_ordered _ _ _ _
  have key : ∀ s : Side, ∀ᶠ t in 𝓝[>] (0 : ℝ), s.sign * (b.value (s.sign * t) + φ * chi (dual K)) = lam (dual K) * (1 + (b.word (dual K) 0 φ).cum s 0) := fun s => by
    have hfin : ((fun z : ℝ => s.sign * z) ⁻¹' ((b.changes : Set ℝ) ∪ (b.word (dual K) 0 φ).marks)).Finite := by
      refine ((Finset.finite_toSet _).union (N42_1Fin.marks_finite _)).preimage fun a _ b _ e => mul_left_cancel₀ (N7_3Fin.sign_ne s) e
    filter_upwards [N7_3Fin.cum_right_cont ho s 0, N8_2Fin.ne_of_finite hfin 0, self_mem_nhdsWithin] with t h1 h2 h3
    have ht : 0 < t := h3
    have hray : s.sign * t ∈ s.ray := by show 0 < s.sign * (s.sign * t); rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact ht
    have e1 := N42_1Fin.heights_cum (k := dual K) ho hray fun h => h2 (Or.inr h)
    have e2 := N5_2Fin.heights_value hk.1 hb 0 φ (y := s.sign * t) (N49_5Fin.ray_ne hray) (by rw [add_zero]; exact fun h => h2 (Or.inl h))
    have hab : |s.sign * t| = t := by cases s <;> simp [Side.sign, abs_of_pos ht]
    rw [e2, add_zero, hab, h1] at e1
    rw [e1, ← mul_assoc, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
  rw [N42_1Fin.ready_iff]
  constructor
  · intro h s
    filter_upwards [key s] with t ht
    rw [ht]; nlinarith [h.2 s]
  · intro h
    refine ⟨ho, fun s => ?_⟩
    obtain ⟨t, h1, h2⟩ := ((key s).and (h s)).exists
    rw [h1] at h2
    by_contra h3
    nlinarith [not_lt.1 h3]

/-- The cumulative is constant far away. -/
theorem cum_far (v : Word) (s : Side) : ∃ R : ℝ, 0 < R ∧ ∀ r r', R ≤ r → R ≤ r' → v.cum s r = v.cum s r' := by
  obtain ⟨R, hR⟩ := (Finset.univ.image fun i : Fin (v.atSide s).length => |((v.atSide s).get i).1|).bddAbove
  refine ⟨max R 1, lt_max_of_lt_right one_pos, fun r r' h h' => ?_⟩
  have h1 : ∀ i : Fin (v.atSide s).length, |((v.atSide s).get i).1| ≤ R := fun i => hR (by simp)
  show (∑ i : Fin (v.atSide s).length, if |((v.atSide s).get i).1| ≤ r then ((v.atSide s).get i).2 else 0) =
    ∑ i : Fin (v.atSide s).length, if |((v.atSide s).get i).1| ≤ r' then ((v.atSide s).get i).2 else 0
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ite_eq_left ((h1 i).trans ((le_max_left _ _).trans h)), ite_eq_left ((h1 i).trans ((le_max_left _ _).trans h'))]

/-- **The words with an admissible rational first angle.** -/
def Fst (K : ℝ) (v : Word) : Prop := ∃ φ ∈ angs, ((v.outerSteps K).word (dual K) 0 φ).ready

theorem ready_far (hK : 4 < K) (hv : v.ordered) (φ : ℝ) : ((v.outerSteps K).word (dual K) 0 φ).ready ↔
    ∀ s : Side, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < lam (dual K) + (lam K * (1 + v.cum s.opp n) - π * chi (dual K) + s.sign * (φ * chi (dual K))) := by
  rw [ready_iff hK (N47_2Fin.outerSteps_valid K v)]
  refine forall_congr' fun s => ?_
  obtain ⟨R, hR, h1⟩ := cum_far v s.opp
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), s.sign * ((v.outerSteps K).value (s.sign * t) + φ * chi (dual K)) =
      lam K * (1 + v.cum s.opp R) - π * chi (dual K) + s.sign * (φ * chi (dual K)) := by
    have hfin : ((fun z : ℝ => s.sign * z) ⁻¹' ((v.outerSteps K).changes : Set ℝ)).Finite :=
      (Finset.finite_toSet _).preimage fun a _ b _ e => mul_left_cancel₀ (N7_3Fin.sign_ne s) e
    filter_upwards [N8_2Fin.ne_of_finite hfin 0, self_mem_nhdsWithin, Ioo_mem_nhdsGT (inv_pos.2 hR)] with t h2 h3 h4
    have ht : 0 < t := h3
    have hray : s.sign * t ∈ s.ray := by show 0 < s.sign * (s.sign * t); rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact ht
    have hab : |s.sign * t| = t := by cases s <;> simp [Side.sign, abs_of_pos ht]
    have e1 := N47_2Fin.outer_value (K := K) hv hray h2
    rw [hab, h1 _ R (by rw [le_inv_comm₀ hR ht]; exact h4.2.le) le_rfl] at e1
    rw [mul_add, e1]
  constructor
  · intro h
    obtain ⟨t, h2, h3⟩ := (key.and h).exists
    refine ⟨⌈R⌉₊, fun n hn => ?_⟩
    rw [h2, h1 R n le_rfl (Nat.ceil_le.1 hn)] at h3; exact h3
  · rintro ⟨N, h⟩
    filter_upwards [key] with t h2
    rw [h2, h1 R (max N ⌈R⌉₊ : ℕ) le_rfl (Nat.ceil_le.1 (le_max_right _ _))]
    exact h _ (le_max_left _ _)

theorem angs_eq : angs = N42_4Fin.lowA := by
  ext x
  constructor
  · intro h; exact ⟨x + π, h, by show x + π - π = x; ring⟩
  · rintro ⟨θ, h, rfl⟩; show θ - π + π ∈ rationalAngles; rwa [sub_add_cancel]

theorem meas_fst (hK : 4 < K) : MeasurableSet {v : Word | v.ordered ∧ Fst K v} := by
  have e : {v : Word | v.ordered ∧ Fst K v} = {v | v.ordered} ∩ ⋃ φ ∈ angs, (⋂ s ∈ ({.left, .right} : Set Side), ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
      {v : Word | 0 < lam (dual K) + (lam K * (1 + v.cum s.opp n) - π * chi (dual K) + s.sign * (φ * chi (dual K)))}) := by
    ext v
    constructor
    · rintro ⟨h1, φ, h2, h3⟩
      refine ⟨h1, mem_iUnion₂.2 ⟨φ, h2, mem_iInter₂.2 fun s _ => ?_⟩⟩
      obtain ⟨N, hN⟩ := (ready_far hK h1 φ).1 h3 s
      exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => hN n hn⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨φ, h2, h3⟩ := mem_iUnion₂.1 h2
      refine ⟨h1, φ, h2, (ready_far hK h1 φ).2 fun s => ?_⟩
      obtain ⟨N, hN⟩ := mem_iUnion.1 (mem_iInter₂.1 h3 s (by cases s <;> simp))
      exact ⟨N, fun n hn => mem_iInter₂.1 hN n hn⟩
  rw [e]
  refine (N42_1Fin.measurableSet_ordered measurable_id).inter (MeasurableSet.biUnion N69_1Fin.angs_countable fun φ _ =>
    MeasurableSet.biInter (toFinite _).countable fun s _ => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_)
  refine measurableSet_lt measurable_const (measurable_const.add (((measurable_const.mul (measurable_const.add ?_)).sub measurable_const).add measurable_const))
  exact N42_1Fin.measurable_cum measurable_id s.opp measurable_const

/-- **If one side next to the root is a wall, some rational first angle is admissible.** -/
theorem fst_wall (hK : 4 < K) (hb : b.valid) (hl : (b.innerWord K).legal) (hc : ∀ s r, 0 ≤ r → (b.innerWord K).cum s r ≤ crit K) {s₀ : Side}
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), b.value (s₀.sign * t) = -s₀.sign * lam K) : ∃ φ ∈ angs, (b.word (dual K) 0 φ).ready := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := consts hK
  have hk := dual_flowing hK
  have hk4 : dual K < 4 := by unfold dual; rw [div_lt_iff₀ (by linarith)]; linarith
  have h3 : lam K * (crit K + 3) = (2 - dual K / 4) * lam (dual K) := by unfold crit; rw [c2]; linear_combination (lam (dual K) / 8) * c4
  -- the value on the other side
  have hfin : ((fun z : ℝ => s₀.opp.sign * z) ⁻¹' (b.changes : Set ℝ)).Finite :=
    (Finset.finite_toSet _).preimage fun a _ b _ e => mul_left_cancel₀ (N7_3Fin.sign_ne _) e
  have hR := N5_2Fin.eventually_limR hb 0
  have hL := N5_2Fin.eventually_limL hb 0
  obtain ⟨c, hcv, hcb⟩ : ∃ c, (∀ᶠ t in 𝓝[>] (0 : ℝ), b.value (s₀.opp.sign * t) = c) ∧ -((2 - dual K / 4) * lam (dual K)) < s₀.opp.sign * c := by
    have h4 : ∃ c, ∀ᶠ t in 𝓝[>] (0 : ℝ), b.value (s₀.opp.sign * t) = c := by
      have hneg : Tendsto (fun t : ℝ => -1 * t) (𝓝[>] 0) (𝓝[<] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun t : ℝ => -1 * t) (𝓝 0) (𝓝 (-1 * 0)) := (continuous_const.mul continuous_id).tendsto 0
          rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have ht : 0 < t := ht
          show -1 * t < 0; linarith
      cases s₀
      · refine ⟨N5_2Fin.limR b.value 0, hR.mono fun t ht => ?_⟩
        show b.value (1 * t) = _
        rw [one_mul]; exact ht.2
      · exact ⟨_, (hneg.eventually hL).mono fun t ht => ht.2⟩
    obtain ⟨c, h5⟩ := h4
    refine ⟨c, h5, ?_⟩
    obtain ⟨t, h6, h7, h8⟩ := (h5.and ((N8_2Fin.ne_of_finite hfin 0).and self_mem_nhdsWithin)).exists
    have ht : 0 < t := h8
    have hray : s₀.opp.sign * t ∈ s₀.opp.ray := by show 0 < s₀.opp.sign * (s₀.opp.sign * t); rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact ht
    have h9 := (N49_5Fin.value_bd (by linarith) hb hl hc hray h7).1
    rw [h6, h3] at h9; exact h9
  -- the angle
  set m := max (-(π / 2)) (-(lam (dual K) + s₀.opp.sign * c) / chi (dual K)) with hm
  have hm2 : m < π / 2 := by
    refine max_lt (by linarith [Real.pi_pos]) ?_
    rw [div_lt_iff₀ c5]; nlinarith
  obtain ⟨φ₀, h5, h6⟩ : ∃ φ₀, φ₀ ∈ Ioo m (π / 2) ∧ s₀.opp.sign * φ₀ ∈ angs := by
    obtain ⟨x, hx⟩ := exists_between hm2
    have hx' : s₀.opp.sign * x ∈ closure angs := by
      rw [angs_eq]
      refine N42_4Fin.lowA_dense ?_
      have h7 : -(π / 2) < x := (le_max_left _ _).trans_lt hx.1
      show s₀.opp.sign * x ∈ Ioo (-(π / 2)) (π / 2)
      cases s₀ <;> simp only [Side.opp, Side.sign] <;> constructor <;> linarith [hx.2]
    have hop : IsOpen {y : ℝ | s₀.opp.sign * y ∈ Ioo m (π / 2)} := isOpen_Ioo.preimage (by fun_prop)
    obtain ⟨y, h8, h9⟩ := mem_closure_iff.1 hx' _ hop (by
      show s₀.opp.sign * (s₀.opp.sign * x) ∈ Ioo m (π / 2)
      rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hx)
    exact ⟨s₀.opp.sign * y, h8, by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact h9⟩
  refine ⟨_, h6, (ready_iff hK hb _).2 fun s => ?_⟩
  have h7 : -(lam (dual K) + s₀.opp.sign * c) < φ₀ * chi (dual K) := by
    have := (le_max_right _ _).trans_lt h5.1; rwa [div_lt_iff₀ c5] at this
  have h8 := h5.2
  have h9 : -(π / 2) < φ₀ := (le_max_left _ _).trans_lt h5.1
  by_cases e : s = s₀
  · subst e
    filter_upwards [hs] with t ht
    rw [ht]
    have h10 : s.sign * (-s.sign * lam K + s.opp.sign * φ₀ * chi (dual K)) = -lam K - φ₀ * chi (dual K) := by cases s <;> simp only [Side.opp, Side.sign] <;> ring
    rw [h10, c2]
    have := mul_lt_mul_of_pos_right h8 c5
    nlinarith
  · have e' : s = s₀.opp := by cases s <;> cases s₀ <;> simp_all [Side.opp]
    subst e'
    filter_upwards [hcv] with t ht
    rw [ht]
    have h10 : s₀.opp.sign * (c + s₀.opp.sign * φ₀ * chi (dual K)) = s₀.opp.sign * c + φ₀ * chi (dual K) := by cases s₀ <;> simp only [Side.opp, Side.sign] <;> ring
    rw [h10]; linarith

end IGBlueprint.Lib.N69_4Use
