import IGBlueprint.Lib.N66_1FinRCon
import IGBlueprint.Lib.N66_1FinRCar

/-!
# Node 66.1, `ReadStep`: the value at the contacts

`ae_con`: almost surely, for each bank there is a countable set of times such that at every other contact which is not in the interior of a line piece the field has one
boundary value near the contact, in every half disc along the bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)

/-- The field has one boundary value near the middle point of every half disc along the image of the bank at the time `T`. -/
def OneVal (k : ℝ) (ω : HField) (u : ℂ) (J : Curve) (T : ℝ) : Prop :=
  ∀ Ξ A r σ κ, Disc (img u J) T Ξ A r σ κ → ∃ v, ∃ r' ∈ Ioc 0 r, boundaryValue (coordField (hCap r') Ξ A (chi k) ω) (Ioo (-r') r') v

/-- One strand has countably many exceptions. -/
theorem str_val {C : Set Sample} {k : ℝ} {ω : HField} {u : ℂ} {J : Curve} (i j : ℝ) :
    ∃ B : Set ℝ, B.Countable ∧ (HasStr C k ω u J i j → ∀ T ∈ Ioo i j, T ∉ B → OneVal k ω u J T) := by
  by_cases h : HasStr C k ω u J i j
  · obtain ⟨f, θ, X, w, G, e, r₀, S₀, a₀, s, S⟩ := h
    exact ⟨_, sbad_countable (f := f) (X := X) (w := w) S.one, fun _ T hT hb Ξ A r σ κ D => strand_read S D hT hb⟩
  · exact ⟨∅, countable_empty, fun h' => absurd h' h⟩

/-- **One value at the contacts.** -/
theorem ae_con (hi : N66_3Fin.Inp) (hS : N65_1Fin.Strong) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, ∀ s a, Bnk u (joined (fusedAt K w g u) s) a → ∃ B : Set ℝ, B.Countable ∧ ∀ T ∈ Ioo (0 : ℝ) 1, T ∉ B →
      coverOut u ((joined (fusedAt K w g u) s).run T) ∈ range realPt → T ∉ interior (Rs u (joined (fusedAt K w g u) s)) →
        OneVal (dual K) (centeredOut (dual K) g) u (joined (fusedAt K w g u) s) T := by
  have hk := N47_2Fin.dual_flowing hK.1
  obtain ⟨S₀, hS₀, -⟩ := N62_8Fin.exists_read_carrier hk.1
  obtain ⟨E, hE, hf, hTst⟩ := N59_1Fin.exists_tested hk hS₀
  obtain ⟨C₁, -, hC₁, hX⟩ := exists_stage_carrier hk hE hf hS₀
  filter_upwards [N65_4Fin.lapRule'_of hi hS K hK C₁ hC₁ w hw u hu] with g hg s a B
  set J := joined (fusedAt K w g u) s with hJ
  choose Bs hBs hv using fun q : ℚ × ℚ => str_val (C := S₀) (k := dual K) (ω := centeredOut (dual K) g) (u := u) (J := J) q.1 q.2
  refine ⟨endT u J ∪ ⋃ q, Bs q, endT_countable.union (countable_iUnion hBs), fun T hT hb hr hint => ?_⟩
  obtain ⟨y, hy⟩ := hr
  obtain ⟨φ, hφ, hφm⟩ := N65_4Fin.cover_pic hu B.simple (fun r hr => B.ne_zero hr) B.cts
  have hTI := Ioo_subset_Icc_self hT
  obtain ⟨m, σ, hR, -⟩ := (hg s T hT).2 (φ T) ⟨hφ.zero ▸ hφm ⟨le_rfl, zero_le_one⟩ hTI hT.1, hφ.one ▸ hφm hTI ⟨zero_le_one, le_rfl⟩ hT.2⟩ (by
    have := hφ.part 0 T le_rfl hT.1.le hT.2.le
    rwa [hφ.zero] at this) y hy.symm
  obtain ⟨i, j, h1, h2, h3⟩ := con_str (C := S₀) (fun p hp => by
    obtain ⟨X, hXp, hXE⟩ := hX p hp
    exact ⟨X, hXp, hTst _ _ _ hXE⟩) hu B hφ hφm hT hy.symm hR hint fun h => hb (Or.inl h)
  exact hv (i, j) h3 T ⟨h1, h2⟩ fun h => hb (Or.inr (mem_iUnion.2 ⟨_, h⟩))

end IGBlueprint.Lib.N66_1Fin
