import IGBlueprint.S72ThresholdData
import IGBlueprint.Lib.N17_1FinWord
import IGBlueprint.Lib.N35_2Fin

/-!
# Node 72.10: the total half-plane prescription in IV 4.8

`n72_10` is the frozen statement. The word of `halfPlaneCone K α β` has one force, of weight
`c = K-6-2πα/λ'` at the old closing `π`. The law of the path is the first marginal of the disk kernel
of node 21.1, and the boundary values are a computation with `arg (1 - e^{ix}) = x/2 - π/2`.

For the last clause, `W_1 + (c/2) V_1` is a Gaussian variable with mean `(c/2)π + K μ` under the
radial law with superscript `μ`, because the force terms cancel and the path lives forever (35.2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_10Fin

open IGBlueprint IGBlueprint.Lib

variable {K α β : ℝ}

/-! ### The word -/

theorem circular_eq (K α β : ℝ) :
    (halfPlaneCone K α β).circular = .one 0 π (halfPlaneCone K α β).c := by
  have h : ∀ s, Word.bare.total s = 0 := fun s => by
    cases s <;> exact Fin.sum_univ_zero (fun i : Fin 0 => (([] : Marks).get i).2)
  show (⟨0, _⟩ : CircleWord) = ⟨0, _⟩
  congr 1
  show [] ++ [(π, (halfPlaneCone K α β).c - Word.bare.total .left - Word.bare.total .right, (0 : ℤ))] ++ [] = _
  rw [h, h, sub_zero, sub_zero]; rfl

theorem c_eq (hK : 0 < K) : (halfPlaneCone K α β).c = K - 6 - 2 * π * α / lam K := by
  have hl : 0 < lam K := N17_1Fin.lam_pos hK
  have h : period (dual K) = (K - 4) * lam K := by
    have := N17_1Fin.chi_crit hK
    unfold crit at this
    show 2 * π * QuantumZipper.chiC (dual K) = (K - 4) * InteractingSLE.sleLambda K
    linear_combination 2 * this
  show (period (dual K) - 2 * π * α) / lam K - 2 = _
  rw [h, sub_div, mul_div_assoc, div_self hl.ne']; ring

theorem one_ordered (c : ℝ) : (CircleWord.one 0 π c).ordered := by
  have hg : ∀ i, (CircleWord.one 0 π c).gap i = π := fun i => by
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    show π + 2 * π * ((0 : ℤ) : ℝ) - 0 = π
    simp
  exact ⟨fun i j _ => by rw [hg, hg], fun i => by
    rw [hg]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩⟩

theorem one_total (c : ℝ) : (CircleWord.one 0 π c).total = c :=
  Fin.sum_univ_one (fun i : Fin 1 => (CircleWord.one 0 π c).ρ i)

theorem one_legal {c : ℝ} (hc : -2 < c) : (CircleWord.one 0 π c).legal := by
  refine ⟨one_ordered c, fun x _ => ⟨?_, ?_⟩⟩
  · refine lt_of_lt_of_eq (b := if (CircleWord.one 0 π c).gap (0 : Fin 1) ≤ x then c else 0) ?_
      (Fin.sum_univ_one (fun i : Fin 1 => if (CircleWord.one 0 π c).gap i ≤ x
        then (CircleWord.one 0 π c).ρ i else 0)).symm
    split_ifs <;> linarith
  · refine lt_of_lt_of_eq (b := if x ≤ (CircleWord.one 0 π c).gap (0 : Fin 1) then c else 0) ?_
      (Fin.sum_univ_one (fun i : Fin 1 => if x ≤ (CircleWord.one 0 π c).gap i
        then (CircleWord.one 0 π c).ρ i else 0)).symm
    split_ifs <;> linarith

/-! ### The boundary values -/

theorem arg_one_sub_cis_mul {x v : ℝ} (h : x - v ∈ Ioo 0 (2 * π)) :
    (1 - cis x * cis (-v)).arg = (x - v) / 2 - π / 2 := by
  rw [← N21_2.cis_add, ← sub_eq_add_neg, N21_1.arg_one_sub_cis h]

theorem arg_one_sub_cis_pi {x : ℝ} (h : x ∈ Ioo 0 π) :
    (1 - cis x * cis (-π)).arg = x / 2 := by
  have h1 : cis (-π) = cis (- (-π)) := by
    rw [neg_neg, show π = -π + 2 * π * ((1 : ℤ) : ℝ) by push_cast; ring, N21_2.cis_add,
      N21_2.cis_int, mul_one]
    congr 1; push_cast; ring
  rw [h1, arg_one_sub_cis_mul ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2]⟩]
  ring

theorem arg_cis {x : ℝ} (h : x ∈ Ioo 0 π) : (cis x).arg = x := by
  unfold cis
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2]⟩

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem height (hK : 0 < K) {c : ℝ} (P b : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    (CircleWord.one 0 π c).harmonic K (3 * P / 4 + c * lam K / 2) (cis x) +
      insertion ((CircleWord.one 0 π c).strength K) b (cis x) =
      3 * P / 4 + lam K + chi K * x := by
  have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  have h1 : (CircleWord.one 0 π c).harmonic K (3 * P / 4 + c * lam K / 2) (cis x) =
      3 * P / 4 + c * lam K / 2 - (0 + (c * π) / 2) / Real.sqrt K -
        2 / Real.sqrt K * (1 - cis x * cis (-0)).arg - c / Real.sqrt K * (1 - cis x * cis (-π)).arg := by
    unfold CircleWord.harmonic
    have e1 := Fin.sum_univ_one (fun i : Fin 1 =>
      (CircleWord.one 0 π c).ρ i * (CircleWord.one 0 π c).v i)
    have e2 := Fin.sum_univ_one (fun i : Fin 1 =>
      (CircleWord.one 0 π c).ρ i / Real.sqrt K * (1 - cis x * cis (-(CircleWord.one 0 π c).v i)).arg)
    exact congrArg₂ (· - ·) (congrArg (fun y => 3 * P / 4 + c * lam K / 2 - (0 + y / 2) / Real.sqrt K -
        2 / Real.sqrt K * (1 - cis x * cis (-0)).arg) e1) e2
  have h2 : insertion ((CircleWord.one 0 π c).strength K) b (cis x) =
      (chi K + (2 + c) / (2 * Real.sqrt K)) * x := by
    unfold insertion CircleWord.strength
    rw [one_total, arg_cis hx, norm_cis, Real.log_one]; ring
  rw [h1, h2, arg_one_sub_cis_pi hx, arg_one_sub_cis_mul (v := 0)
    ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_pos]⟩]
  have h3 : lam K = π / Real.sqrt K := rfl
  rw [h3]
  field_simp
  ring

theorem chi_neg_dual (hK : 0 < K) : chi (dual K) = -chi K := by
  have h1 := N17_1Fin.chi_crit hK
  have h2 := N17_1Fin.chi_eq (N17_1Fin.dual_pos' hK)
  have h3 : dual (dual K) = K := by unfold dual; field_simp
  rw [h3] at h2
  have h4 : π * (chi (dual K) + chi K) = 0 := by
    show π * (QuantumZipper.chiC (dual K) + QuantumZipper.chiC K) = 0
    rw [mul_add, h1, h2]; unfold crit; ring
  rcases mul_eq_zero.1 h4 with h | h
  · exact absurd h Real.pi_ne_zero
  · linarith

/-! ### The two laws -/

/-- The path functional in which the force terms cancel. -/
def mix (c : ℝ) (r : Radial) : ℝ := r.W 1 + c / 2 * r.V 0 1

theorem measurable_mix (c : ℝ) : Measurable (mix c) :=
  (N35_2Fin.measurable_W 1).add ((N35_2Fin.measurable_V 0 1).const_mul _)

theorem map_mix {q μ c : ℝ} (hq : 0 < q) (hc : -2 < c) :
    (radial q μ (.one 0 π c)).map (mix c) =
      gaussianReal (c / 2 * π + q * μ) (NNReal.mk (Real.sqrt q ^ 2) (sq_nonneg _)) := by
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hμ : Real.sqrt q * μ / Real.sqrt q = μ := by field_simp
  have hex : ∃ ν, RadialLaw q μ (.one 0 π c) ν := by
    have := (N21_1Final.n21_1 q (Real.sqrt q * μ) 0 hq).1 _ (one_ordered c)
    rw [hμ] at this
    exact this.2.1.exists
  have hlife := (N35_2Fin.n35_2_of q (Real.sqrt q * μ) 0 _ hq (one_legal hc)
    (by rw [one_total]; exact hc)).1
  rw [hμ] at hlife
  obtain ⟨e, F, X, B, ⟨hP, hXm, hB, -, hsol⟩, -, hmap⟩ := Classical.epsilon_spec hex
  change e.law.map X = radial q μ (.one 0 π c) at hmap
  rw [← hmap] at hlife ⊢
  have hlife := ae_of_ae_map hXm.aemeasurable hlife
  rw [Measure.map_map (measurable_mix c) hXm]
  have hl := hB.1.toIsPreBrownianReal.hasLaw_eval 1
  have he : (mix c ∘ X) =ᵐ[e.law] fun ω => (c / 2 * π + q * μ) + Real.sqrt q * B 1 ω := by
    filter_upwards [hsol, hlife] with ω h1 h2
    have h3 := h1.2 1 (by rw [h2.1]; exact le_top)
    have h4 := (h3.2.2.1 (0 : Fin 1)).2
    have h5 := h3.2.2.2
    have e1 := Fin.sum_univ_one (fun i : Fin 1 =>
      (CircleWord.one 0 π c).ρ i * cotInt ((X ω).gap (CircleWord.one 0 π c) i) 1)
    have h6 : (X ω).V 0 1 = π + cotInt ((X ω).gap (CircleWord.one 0 π c) (0 : Fin 1)) 1 := h4
    have h7 : (X ω).W 1 = 0 + Real.sqrt q * B 1 ω + q * μ * ((1 : ℝ≥0) : ℝ) -
        c * cotInt ((X ω).gap (CircleWord.one 0 π c) (0 : Fin 1)) 1 / 2 :=
      h5.trans (congrArg (fun y => 0 + Real.sqrt q * B 1 ω + q * μ * ((1 : ℝ≥0) : ℝ) - y / 2) e1)
    show (X ω).W 1 + c / 2 * (X ω).V 0 1 = _
    rw [h6, h7, NNReal.coe_one]; ring
  rw [Measure.map_congr he]
  have hl2 := gaussianReal_const_add (gaussianReal_const_mul hl (Real.sqrt q)) (c / 2 * π + q * μ)
  refine hl2.map_eq.trans ?_
  rw [mul_zero, zero_add, mul_one]

/-- The angular drift can be read from the law. -/
theorem radial_ne {q μ μ' c : ℝ} (hq : 0 < q) (hc : -2 < c) (hμ : μ ≠ μ') :
    radial q μ (.one 0 π c) ≠ radial q μ' (.one 0 π c) := fun h => by
  have h1 := congrArg (Measure.map (mix c)) h
  rw [map_mix hq hc, map_mix hq hc] at h1
  have h2 : c / 2 * π + q * μ = c / 2 * π + q * μ' := by
    rw [← integral_id_gaussianReal (μ := c / 2 * π + q * μ), h1, integral_id_gaussianReal]
  exact hμ (mul_left_cancel₀ hq.ne' (add_left_cancel h2))

/-! ### The node -/

/-- **Node 72.10.** The total half-plane prescription of IV, Remark 4.8. -/
theorem n72_10 (K α β : ℝ) (hK : 4 < K) (_ha : α < chi (dual K)) :
    let p := halfPlaneCone K α β
    let a := p.circular
    p.c = K-6-2*π*α/lam K ∧
    (p.law.map Prod.fst = radial K (-β/Real.sqrt K) a) ∧
    (∀ x ∈ Ioo (0 : ℝ) π,
      -(a.harmonic K p.C (cis x) + insertion (a.strength K) (-β) (cis x)) =
        -lam K - 3*period (dual K)/4 + chi (dual K)*x) ∧
    radial 8 (-1/Real.sqrt 8) (halfPlaneCone 8 0 1).circular ≠
      radial 8 1 (halfPlaneCone 8 0 1).circular := by
  have hK0 : 0 < K := by linarith
  intro p a
  refine ⟨c_eq hK0, ?_, fun x hx => ?_, ?_⟩
  · have ho : a.ordered := by
      show (halfPlaneCone K α β).circular.ordered
      rw [circular_eq]; exact one_ordered _
    exact ((N35_2Fin.diskK_spec K (-β) p.C hK0).2 a ho).1.1
  · have h1 : a = .one 0 π p.c := circular_eq K α β
    have h2 : p.C = 3 * period (dual K) / 4 + p.c * lam K / 2 := rfl
    rw [h1, h2, height hK0 _ _ hx, chi_neg_dual hK0]; ring
  · rw [circular_eq]
    refine radial_ne (by norm_num) ?_ ?_
    · rw [c_eq (by norm_num)]; norm_num
    · have h : -1 / Real.sqrt 8 < 0 := div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))
      linarith

end IGBlueprint.Lib.N72_10Fin
