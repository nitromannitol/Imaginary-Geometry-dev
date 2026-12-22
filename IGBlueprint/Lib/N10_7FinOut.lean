import IGBlueprint.Lib.N10_7FinInw

/-!
# Node 10.7: a pass away from the tested end

`op_le`: when the bank from the first mark on is high, all pieces after the first one stay high, outside an
event of exponentially small probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf step_past piece_facts OnPiece Rim rim_cases rim_real count_le)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The bank from the first mark on is off the disk of radius `r`. -/
def FarHigh (p : Pass) (Φ : SphereMap) (r : ℝ) : Prop :=
  Φ pole ∉ lowC r ∧ ∀ i ∈ p.data.steps, ∀ x, i.1 ≤ x → Φ (realPt (p.side.sign * x)) ∉ lowC r

variable {p : Pass} {Φ : SphereMap}

theorem bank_after (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {r : ℝ}
    (h : FarHigh p Φ r) {n : ℕ} (hn : 0 < n) (h0 : (p.cursor n).done = false) :
    BankHigh p.side (Φ ∘ (p.cursor n).chart) r := by
  obtain ⟨t, hp, -⟩ := exists_pos hk hu hR n h0
  obtain ⟨m, hm, hmt⟩ := hp.mark hn
  intro q hq
  show Φ ((p.cursor n).chart q) ∉ _
  rcases rim_beyond hk hu hR h0 hp hq with e | ⟨x, hx, e⟩
  · rw [e]; exact h.1
  · rw [e]; exact h.2 m hm x (hmt.trans hx)

/-- The piece of the cursor `n` is off the disk of radius `r`. -/
def PieceHigh (p : Pass) (Φ : SphereMap) (r : ℝ) (n : ℕ) : Prop :=
  ∀ q ∈ (pieceOf p.k p.side (p.cursor n)).trace, Φ ((p.cursor n).chart q) ∉ lowC r

/-- **A pass away from the tested end.** -/
theorem op_le {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) (N₀ : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
      [MeasurableSpace Z] [StandardBorelSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {s : Side}
      {prior : Ω → X₀} {F : Ω → Pass}, Pass.fresh P k prior F → (∀ ω, (F ω).k = k) →
      (∀ ω, (F ω).side = s) → ∀ {e : X₀ → Z}, Measurable e → ∀ {φ : Z → BankMap}, Measurable φ →
      ∀ {r L : ℝ}, 0 < r → 0 ≤ L →
      (∀ᵐ ω ∂P, Regular (F ω) ∧ (F ω).data.valid ∧ (∀ t, 0 ≤ t → (F ω).data.val t ≤ B) ∧
        Cht (fillChart (φ (e (prior ω))))) →
      P {ω | FarHigh (F ω) (fillChart (φ (e (prior ω)))) r ∧ ¬ ∀ n ≤ N₀, 0 < n →
        ((F ω).cursor n).done = false →
          PieceHigh (F ω) (fillChart (φ (e (prior ω)))) (Real.exp (-L) * r) n} ≤
        ENNReal.ofReal (C * Real.exp (-c * L)) := by
  obtain ⟨K, c, hK, hc, h⟩ := out_le hk hB
  refine ⟨(N₀ + 1) * K, c, by positivity, hc, ?_⟩
  intro Ω X₀ Z _ _ _ _ _ P _ s prior F hF hFk hFs e he φ hφ r L hr hL hae
  calc _ ≤ P (⋃ m ∈ Finset.range (N₀ + 1), {ω | Act (F ω) m ∧
          BankHigh s (fillChart (φ (e (prior ω))) ∘ ((F ω).cursor m).chart) r ∧
          ∃ q ∈ (pth (F ω) m).trace, fillChart (φ (e (prior ω))) (((F ω).cursor m).chart q) ∈
            lowC (Real.exp (-L) * r)}) := by
        refine measure_mono_ae ?_
        filter_upwards [hae] with ω hω hbad
        obtain ⟨hfar, hn⟩ := hbad
        by_contra hc'
        refine hn fun n hn hn0 hd q hq hlow => ?_
        have hb := bank_after (p := F ω) (by rw [hFk]; exact hk) hω.2.1 hω.1 hfar hn0 hd
        by_cases hrd : ((F ω).cursor n).w.ready
        · refine hc' (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (by omega), ⟨hd, hrd⟩, by rw [← hFs ω]; exact hb,
            q, ?_, hlow⟩)
          have hpc : pieceOf (F ω).k (F ω).side ((F ω).cursor n) = pth (F ω) n := by
            unfold pieceOf pth; simp only [hrd, ite_true]
          rwa [hpc] at hq
        · refine hb q ((piece_facts fun h => absurd h hrd).2.2 hrd hq) (lowC_mono ?_ hlow)
          exact mul_le_of_le_one_left hr.le (Real.exp_le_one_iff.2 (by linarith))
    _ ≤ ∑ m ∈ Finset.range (N₀ + 1), ENNReal.ofReal (K * Real.exp (-c * L)) :=
        (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun m _ => h hF hFk hFs he hφ hr hL m hae)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc,
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (N₀ : ℝ) + 1)]
        congr 1
        rw [show ((N₀ : ℝ) + 1) = ((N₀ + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]

end IGBlueprint.Lib.N10_7Fin
