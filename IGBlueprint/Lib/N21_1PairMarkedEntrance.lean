import IGBlueprint.Lib.N21_1PairEntrancePositiveCut
import IGBlueprint.Lib.N21_1PairEntranceEquation

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Strong existence from a deterministic double corner for the full
extended marked equations, on the original Brownian space and clock. -/
theorem exists_marked_corner {Ω : Type} {ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω=0)
    {R : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRp : ∀ x > 0, 1/x ≤ 2/x+R x) (z : ℝ × (ι → ℝ)) {T : ℝ≥0} (hT : 0 < T) :
    ∃ V : IterPaths F (fun _ => (0,(0,z))), ∀ᵐ ω ∂P,
      MarkedPairPath q μ l r R dr (B · ω) (V.1 · ω) T := by
  have hExist (n : ℕ) : ∃ U : IterPaths F (fun _ => entranceStart z n), ∀ᵐ ω ∂P,
      MarkedPairPath q μ l r R dr (B · ω) (U.1 · ω) T := by
    have hp : 0 < (1/2:ℝ)^n := pow_pos (by norm_num) _
    exact exists_marked_positive_width hq hl hr hp measurable_const
      (fun _ => ⟨hp.le,hp.le⟩) (fun _ => by change (1/2:ℝ)^n ≤ (1/2:ℝ)^n+(1/2:ℝ)^n; linarith [hp.le])
      hnull hB hBc hB₀ dr hR hRb hRp T
  choose U hU using hExist
  obtain ⟨V,hV⟩ := exists_entrance_limit hq hl hr dr hR hRb hRp U hnull hB hBc hB₀ T hU
  let a (n : ℕ) : ℝ≥0 := T/(n+1:ℕ)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have haT (n : ℕ) : a n ≤ T := by
    dsimp [a]
    exact div_le_self zero_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hanti : Antitone a := by
    intro n m hnm
    apply NNReal.coe_le_coe.1
    simp only [a,NNReal.coe_div,NNReal.coe_natCast]
    exact div_le_div_of_nonneg_left (show 0 ≤ (T:ℝ) from T.2)
      (by positivity : 0 < ((n+1:ℕ):ℝ)) (by exact_mod_cast Nat.succ_le_succ hnm)
  have halim : Tendsto a atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.1
    refine ((tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)).comp (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
    change (T:ℝ)/((n+1:ℕ):ℝ)=(a n:ℝ)
    simp only [a,NNReal.coe_div,NNReal.coe_natCast]
  have hcut (n : ℕ) : ∀ᵐ ω ∂P, MarkedPairPath q μ l r R dr (fun t => B (a n+t) ω-B (a n) ω)
      (fun t => V.1 (a n+t) ω) (T-a n) :=
    entrance_limit_positive_cut hq hl hr dr hR hRb hRp U V hnull hB hBc (ha n) (haT n) hU hV
  refine ⟨V,?_⟩
  filter_upwards [ae_all_iff.2 hcut] with ω hw
  have h0 : 0 ≤ (V.1 0 ω).1 ∧ 0 ≤ (V.1 0 ω).2.1 := by rw [V.2.2.2]; simp
  exact marked_pair_of_positive_cuts (V.2.2.1 ω) (hBc ω) (hB₀ ω) hR.continuous hRp haT hanti halim h0 hw

end IGBlueprint.Lib.N21_1Pair
