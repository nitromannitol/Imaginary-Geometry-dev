import IGBlueprint.S24Order

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # Node 28.3: the parameters of the conic seed, and the reduction to a ranked tail order

The printed proof ends with "Common translations preserve the order, so Lemma rank gives
determination and Proposition proper transfers it to proper exits." Here: the parameter
identities, and the assembly of 28.3 from a ranked tail order through 24.5 (rank) and
22.1 (proper exits). -/

namespace IGBlueprint.Lib.N28_3

open IGBlueprint

lemma sqrt_facts {k : ℝ} (hk : 0 < k) :
    0 < Real.sqrt k ∧ Real.sqrt k * Real.sqrt k = k := ⟨Real.sqrt_pos.2 hk, Real.mul_self_sqrt hk.le⟩

/-- `λ(κ)·χ(κ)·√κ` identities: `(4 - κ) λ = 2π χ`. -/
lemma four_sub_mul_lam {k : ℝ} (hk : 0 < k) : (4 - k) * lam k = fullTurn * chi k := by
  obtain ⟨hs, hss⟩ := sqrt_facts hk
  show (4 - k) * (π / Real.sqrt k) = 2 * π * (2 / Real.sqrt k - Real.sqrt k / 2)
  have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  field_simp
  first | (simp only [hsq]; ring) | linear_combination (-π) * hsq | linear_combination π * hsq |
    linear_combination (-2*π) * hsq | linear_combination (2*π) * hsq

lemma flow_r (k α β : ℝ) (hk : 0 < k) : (Seed.flow k α β).r = fullTurn * (chi k + α) := by
  have hl : lam k ≠ 0 := by
    show π / Real.sqrt k ≠ 0
    exact div_ne_zero Real.pi_ne_zero (Real.sqrt_pos.2 hk).ne'
  show (2 - k + fullTurn * α / lam k + 2) * lam k = fullTurn * (chi k + α)
  have := four_sub_mul_lam hk
  field_simp
  linear_combination this

lemma flow_good (k α β : ℝ) (hk : flowing k) (ha : -chi k < α) : (Seed.flow k α β).good := by
  obtain ⟨hs, hss⟩ := sqrt_facts hk.1
  refine ⟨hk.1, ?_⟩
  show -2 < 2 - k + fullTurn * α / lam k
  have e : fullTurn * α / lam k = 2 * α * Real.sqrt k := by
    show 2 * π * α / (π / Real.sqrt k) = 2 * α * Real.sqrt k
    field_simp
  rw [e]
  have hchi : chi k * Real.sqrt k = 2 - k / 2 := by
    show (2 / Real.sqrt k - Real.sqrt k / 2) * Real.sqrt k = 2 - k / 2
    have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.1.le
    field_simp
    first | (simp only [hsq]; ring) | linear_combination (-1/2) * hsq |
      linear_combination (1/2) * hsq | linear_combination hsq | linear_combination (-1) * hsq
  have : -chi k * Real.sqrt k < α * Real.sqrt k := mul_lt_mul_of_pos_right ha hs
  nlinarith

/-- **28.3 from a ranked tail order.** -/
theorem n28_3_of_ranks (k α β : ℝ) (hk : flowing k) (ha : -chi k < α)
    (hR : ∃ lt, Ranks (Seed.flow k α β) lt) :
    let p := Seed.flow k α β
    p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ Recovers (entrance p) Prod.snd Prod.fst ∧
    ∀ U m, properData U m → ProperGraph p U m ∧
      ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
        ExitGraph p m V O U := by
  intro p
  have hp : p.good := flow_good k α β hk ha
  obtain ⟨lt, hlt⟩ := hR
  obtain ⟨hG, hrec⟩ := n24_5 p hp lt hlt
  refine ⟨hp, flow_r k α β hk.1, hG, hrec, fun U m hU => ?_⟩
  have h22 := n22_1 p U m hp hU
  refine ⟨h22.2.2.2 hG, fun V O hV hO hVO => ?_⟩
  exact ((h22.1 V hV).2.2 O hO hVO).2 hG

/-- The empty order is ranked as soon as two conditionally independent rays given the field
share their tails. (By 24.5 any ranked order forces determination, so this form of the
missing input is equivalent to the order of the printed proof.) -/
theorem ranks_empty (p : Seed) (Q : WPField p.r → Measure PlaneRay)
    (hQ : Given (entrance p) Prod.snd Prod.fst Q)
    (htail : ∀ᵐ h ∂wpField p.r, ∀ᵐ x ∂(Q h).prod (Q h), x.1.path.sameTail x.2.path) :
    Ranks p (fun _ _ _ => False) := by
  refine ⟨?_, Q, hQ, ?_⟩
  · simp only [setOf_false, MeasurableSet.empty]
  · filter_upwards [htail] with h hh
    refine ⟨?_, ae_of_all _ fun x h1 => h1.elim⟩
    filter_upwards [hh] with x hx
    exact ⟨fun h1 => h1.1.elim, fun _ _ => hx, Iff.rfl⟩

end IGBlueprint.Lib.N28_3
