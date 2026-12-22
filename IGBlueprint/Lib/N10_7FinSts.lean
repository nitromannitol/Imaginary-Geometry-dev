import IGBlueprint.Lib.N10_7FinSel

/-!
# Node 10.7: the states of a pass toward the tested end

`in_states`: outside an event of exponentially small probability, everything drawn before a cursor is high,
and every cursor has an admissible scale.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)

/-- The ratio of scales. -/
def Rv (L : ℝ) : ℝ := max 2 (Real.exp (Real.pi / eA * L - 4 - Real.log 2))

theorem Rv_two (L : ℝ) : 2 ≤ Rv L := le_max_left _ _

theorem Rv_pow {c L : ℝ} (hc : 0 < c) :
    Rv L ^ (-c) ≤ Real.exp (c * (4 + Real.log 2)) * Real.exp (-(Real.pi / eA * c) * L) := by
  have h1 : Real.exp (Real.pi / eA * L - 4 - Real.log 2) ≤ Rv L := le_max_right _ _
  refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h1 (by linarith)).trans (le_of_eq ?_)
  rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring

/-- The least number of levels. -/
def L1 : ℝ := max (Real.pi * eA + 1) ((4 + Real.log 4) / (Real.pi / eA))

theorem L1_spec {L : ℝ} (h : L1 < L) : Real.pi * eA < L ∧
    2 * Real.exp 2 * Rv L ≤ Real.exp (Real.pi * L / eA - 2) := by
  have hA := eA_pos
  set a : ℝ := Real.pi / eA with ha
  have ha0 : 0 < a := div_pos Real.pi_pos hA
  have hLA : Real.pi * eA < L := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans h.le)
  have haL : 4 + Real.log 4 ≤ a * L := by
    have := ((le_max_right _ _).trans h.le : (4 + Real.log 4) / a ≤ L)
    rwa [div_le_iff₀ ha0, mul_comm] at this
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hR2 : 2 ≤ Real.exp (a * L - 4 - Real.log 2) := by
    conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    exact Real.exp_le_exp.2 (by linarith)
  refine ⟨hLA, ?_⟩
  rw [Rv, max_eq_right hR2]
  nth_rewrite 1 [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 (le_of_eq ?_)
  rw [ha]; ring

/-- What is known at the cursors of a good pass toward the tested end. -/
def InSt (p : Pass) (Φ : SphereMap) (ρ L : ℝ) (N₀ : ℕ) : Prop :=
  ∀ n ≤ N₀, (p.cursor n).done = false → PastHigh p Φ (lev ρ L (32 * N₀ + 4)) n ∧
    (∃ t, Pos p n t ∧ ∀ x, 0 ≤ x → x ≤ t → Φ (realPt (p.side.sign * x)) ∉ lowC (lev ρ L (32 * N₀ + 4))) ∧
    ∃ i, Gate p.side (Rv L) (lev ρ L (32 * n + 28)) (Φ ∘ (p.cursor n).chart) (p.cursor n).w (bs i)

/-- **The states of a pass toward the tested end.** -/
theorem in_states {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) {G : Set (List ℝ)} (hG : G.Finite) (N₀ : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
      [MeasurableSpace Z] [StandardBorelSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {s : Side}
      {prior : Ω → X₀} {F : Ω → Pass} {e : X₀ → Z} {φ : Z → BankMap}, Fam k s B G N₀ P prior F e φ →
      ∀ {ρ L : ℝ}, 0 < ρ → 0 ≤ L →
      P {ω | (∃ y, Lad s (fillChart (φ (e (prior ω)))) ρ L (4 * N₀ + 4) y ∧
          ∀ i ∈ (F ω).data.steps, i.1 ≤ y 0) ∧ ¬ InSt (F ω) (fillChart (φ (e (prior ω)))) ρ L N₀} ≤
        ENNReal.ofReal (C * Real.exp (-c * L)) := by
  obtain ⟨C₁, K₁, c₁, hC₁, hK₁, hc₁, h⟩ := in_le hk hB hG
  have hA := eA_pos
  set a : ℝ := Real.pi / eA with ha
  have ha0 : 0 < a := div_pos Real.pi_pos hA
  set c : ℝ := min c₁ (a * c₁) with hc
  have hc0 : 0 < c := lt_min hc₁ (mul_pos ha0 hc₁)
  set D : ℝ := C₁ * Real.exp (c₁ * (4 + Real.log 2)) + K₁ with hD
  have hD0 : 0 < D := by positivity
  refine ⟨Real.exp (c * L1) + N₀ * D, c, by positivity, hc0, ?_⟩
  intro Ω X₀ Z _ _ _ _ _ P _ s prior F e φ hF ρ L hρ hL0
  by_cases hL : L ≤ L1
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((const_exp hc0 hL).trans ?_)
    rw [add_mul]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨hLA, hRL⟩ := L1_spec (not_le.1 hL)
  have hR2 := Rv_two L
  have hR0 : 0 < Rv L := by linarith
  have hstep : ∀ m ∈ Finset.range N₀, P {ω | BadIn (F ω) (fillChart (φ (e (prior ω)))) (Rv L)
      (lev ρ L (32 * m + 28)) L m} ≤ ENNReal.ofReal (D * Real.exp (-c * L)) := by
    intro m hm
    have h1 := h hF.fresh hF.hk hF.hs hF.he hF.hφ (R := Rv L) (r := lev ρ L (32 * m + 28)) (L := L) hR2
      (lev_pos hρ _ _) hL0 m (by
        filter_upwards [hF.good] with ω hω
        exact ⟨hω.1, hω.2.1, hω.2.2.1, hω.2.2.2.1, fun hA => hω.2.2.2.2 m (Finset.mem_range.1 hm).le hA.1⟩)
    refine le_trans (measure_mono fun ω hω => ?_) (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    · obtain ⟨h2, n, h3, h4⟩ := hω
      rw [hF.hs ω] at h3
      exact ⟨h2, n, h3, h4⟩
    · have h2 := Rv_pow (L := L) hc₁
      have h3 : Real.exp (-(a * c₁) * L) ≤ Real.exp (-c * L) := Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hL0)
      have h4 : Real.exp (-c₁ * L) ≤ Real.exp (-c * L) := Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hL0)
      rw [hD, add_mul, mul_assoc C₁]
      refine add_le_add (mul_le_mul_of_nonneg_left (h2.trans ?_) hC₁.le) (mul_le_mul_of_nonneg_left h4 hK₁.le)
      exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  calc _ ≤ P (⋃ m ∈ Finset.range N₀, {ω | BadIn (F ω) (fillChart (φ (e (prior ω)))) (Rv L)
      (lev ρ L (32 * m + 28)) L m}) := by
        refine measure_mono_ae ?_
        filter_upwards [hF.good] with ω hω hbad
        obtain ⟨⟨y, hy, hm⟩, hn⟩ := hbad
        by_contra hc
        refine hn fun n hn hd => ?_
        have hk' : ordinary (F ω).k := by rw [hF.hk]; exact hk
        have hy' : Lad (F ω).side (fillChart (φ (e (prior ω)))) ρ L (4 * N₀ + 4) y := by rw [hF.hs]; exact hy
        have hgood : ∀ n < N₀, ¬ BadIn (F ω) (fillChart (φ (e (prior ω)))) (Rv L)
            (lev ρ L (32 * n + 28)) L n := fun n hn hb =>
          hc (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hn, hb⟩)
        obtain ⟨t, hp, ht, h2⟩ := all_states (p := F ω) hk' hω.2.1 hω.1 hω.2.2.2.1 hρ hLA
          hy' hm hR0 hRL hgood n hn hd
        refine ⟨fun q hq => ?_, ⟨t, hp, fun x hx hxt => ?_⟩, ?_⟩
        · refine lev_sub hρ.le hL0 ?_ (h2 q hq)
          have : (n : ℝ) ≤ N₀ := by exact_mod_cast hn
          linarith
        · have h3 := hy'.hi (4 * n) (by omega) x hx (hxt.trans ht)
          refine lev_sub hρ.le hL0 ?_ h3
          have : (n : ℝ) ≤ N₀ := by exact_mod_cast hn
          push_cast; linarith
        · have hj : 4 * n + 3 ≤ 4 * N₀ + 4 := by omega
          have e1 : (8 * ((4 * n : ℕ) : ℝ) + 28) = 32 * n + 28 := by push_cast; ring
          have e2 : (8 * ((4 * n : ℕ) : ℝ) + 4) = 32 * n + 4 := by push_cast; ring
          have := gate_next hk' hω.2.1 hω.1 hω.2.2.2.1 hρ hLA hy' hd hp hj ht
            (fun i hi => (hm i hi).trans (hy'.mono hρ.le hL0 (Nat.zero_le _) (by omega)))
            (by rw [e2]; exact h2) hR0 hRL
          rwa [e1] at this
    _ ≤ ∑ m ∈ Finset.range N₀, ENNReal.ofReal (D * Real.exp (-c * L)) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hstep)
    _ = ENNReal.ofReal (N₀ * (D * Real.exp (-c * L))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg N₀),
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have h5 : 0 ≤ Real.exp (c * L1) * Real.exp (-c * L) := by positivity
        rw [add_mul (Real.exp (c * L1)), mul_assoc (N₀ : ℝ)]
        linarith)

end IGBlueprint.Lib.N10_7Fin
