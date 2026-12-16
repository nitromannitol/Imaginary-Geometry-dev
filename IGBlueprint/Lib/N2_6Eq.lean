import IGBlueprint.Lib.N2_6Exit

/-!
# Node 2.6: equal right positions give equal force processes

If two right marks start at the same position, the later one stays weakly to the right
(`monotone_vR`), while its integrand `2/(V_j - W)` is at most `2/(V_i - W)` off the null
collision set of `V_i`. So the difference `V_j - V_i` is both `≥ 0` and `≤ 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_6

open IGBlueprint

/-- **Equal starting positions give equal right force processes** on an infinite lifetime. -/
theorem right_eq_of_same_start {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (hl : a.life = ⊤) (i j : Fin w.right.length) (hij : i ≤ j) (hx : w.xR i = w.xR j) :
    a.V .right i = a.V .right j := by
  obtain ⟨-, -, -, -, -, -, -, -, hRle, hmon, -, hintR, -, -, hvReq, -, hcol, -⟩ := hp
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life := fun t => by rw [hl]; exact ENNReal.coe_lt_top
  have hgi : ∀ (k : Fin w.right.length) (t : ℝ≥0), IntervalIntegrable
      (fun u : ℝ => 2 / (a.V .right k u.toNNReal - a.W u.toNNReal)) volume 0 t := by
    intro k t
    have h1 := (hintR t (hlt t) k).const_mul (-2)
    have hfun : (fun u : ℝ => 2 / (a.V .right k u.toNNReal - a.W u.toNNReal)) =
        fun u => -2 * (a.W u.toNNReal - a.V .right k u.toNNReal)⁻¹ := by
      funext u
      rw [div_eq_mul_inv, ← neg_sub, inv_neg]
      ring
    rw [hfun]
    exact h1
  have hnull : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ {s : ℝ | 0 ≤ s ∧
      (s.toNNReal : ℝ≥0∞) < a.life ∧ a.W s.toNNReal = a.V .right i s.toNNReal} :=
    measure_eq_zero_iff_ae_notMem.1 (hcol i)
  funext t
  have hle : a.V .right i t ≤ a.V .right j t := hmon t (hlt t) hij
  have hint : ∫ u in (0 : ℝ)..t, 2 / (a.V .right j u.toNNReal - a.W u.toNNReal) ≤
      ∫ u in (0 : ℝ)..t, 2 / (a.V .right i u.toNNReal - a.W u.toNNReal) := by
    refine intervalIntegral.integral_mono_ae_restrict (NNReal.coe_nonneg t) (hgi j t)
      (hgi i t) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnull] with u hu hn
    have hu0 : 0 ≤ u := hu.1
    have hne : a.W u.toNNReal ≠ a.V .right i u.toNNReal := fun h => hn ⟨hu0, hlt _, h⟩
    have hWi : a.W u.toNNReal < a.V .right i u.toNNReal :=
      lt_of_le_of_ne (hRle _ (hlt _) i) hne
    have hij' : a.V .right i u.toNNReal ≤ a.V .right j u.toNNReal := hmon _ (hlt _) hij
    exact div_le_div_of_nonneg_left zero_le_two (sub_pos.2 hWi) (by linarith)
  have e1 : a.V .right i t =
      w.xR i + ∫ u in (0 : ℝ)..t, 2 / (a.V .right i u.toNNReal - a.W u.toNNReal) :=
    hvReq t (hlt t) i
  have e2 : a.V .right j t =
      w.xR j + ∫ u in (0 : ℝ)..t, 2 / (a.V .right j u.toNNReal - a.W u.toNNReal) :=
    hvReq t (hlt t) j
  linarith

/-- Equal starting positions give equal right force processes, almost surely on a run with
infinite lifetime. -/
theorem ae_right_eq {q : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}
    (hR : Runs q w e.law X) (i j : Fin w.right.length) (hij : i ≤ j)
    (hx : w.xR i = w.xR j) :
    ∀ᵐ ω ∂e.law, (X ω).life = ⊤ → (X ω).V .right i = (X ω).V .right j := by
  obtain ⟨-, ⟨F, B, hEv⟩, -⟩ := hR
  obtain ⟨-, hevo⟩ := hEv
  filter_upwards [hevo.2.2.2.2] with ω hp hl
  exact right_eq_of_same_start (a := (X ω).toDrive) hp hl i j hij hx

end IGBlueprint.Lib.N2_6
