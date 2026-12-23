import IGBlueprint.Lib.N79_1ConMeetJoin
import IGBlueprint.Lib.N79_1ConMeetJunction

/-! ## `MeetOn2New` by where the contact lies on the cut `I` -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Lib IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1
  IGBlueprint.Root79Tail
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open QuantumZipper InteractingSLE
open scoped NNReal ENNReal Real Classical

/-- The contact is in the open strip of `I`, on line 1 (node 36.1). -/
def MeetOn2Line (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → ∀ i, EdgeOk p J true i → ∀ s0 s q0 q : ℝ, 0 ≤ s0 → s0 < s → s < 1 →
      0 ≤ q0 → q0 < q → q < 1 →
      H.run '' Icc s0 s = (lineOf p J (restrictField J.window h) true (.inr i)).run '' Icc q0 q →
      H.run s0 = (lineOf p J (restrictField J.window h) true (.inr i)).run q0 →
      H.run s = (lineOf p J (restrictField J.window h) true (.inr i)).run q → H.run s ∈ J.base →
      ∀ K, J.lineBefore p (restrictField J.window h) true K → ∀ a t b : ℝ, 0 < a → a < t → t < b → b < 1 →
      H.run '' Icc 0 s = K.run '' Icc 0 t → H.run s = K.run t →
      (K.part a b).subarc (lineOf p J (restrictField J.window h) true (.inr i)) →
      ¬ (∀ᶠ y : ℝ in 𝓝 (value (H.run s)).im, (Φc ((y:ℂ)*Complex.I)).re = 0) →
      0 < (Φc (value (H.run s))).re →
        ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc q 1,
          H.run '' Icc s u = (lineOf p J (restrictField J.window h) true (.inr i)).run '' Icc q v

theorem meetOn2New_of_cases (p : PairParameters) (hL : MeetOn2Line p) (hJ : MeetOn2Junction p) : MeetOn2New p := by
  intro I good s hs K hK
  filter_upwards [hL I good s hs K hK, hJ I good s hs K hK] with J e1 e2
  intro hm hs' hlaw hsep
  filter_upwards [e1 hm hs' hlaw hsep, e2 hm hs' hlaw hsep] with h r1 r2
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH i hi s0 s' q0 q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 Kc hKc a t b b1 b2 b3 b4 b5 b6 b7 b8
  have hw : value (H.run s') ∈ closedStrip J.modulus := by
    obtain ⟨z, hz, ez⟩ := a10
    have ev : value (H.run s') = z := by rw [← ez]; rfl
    refine ⟨?_, ?_⟩
    · rw [ev, show z.re = 0 from hz]
    · rw [ev, show z.re = 0 from hz, hs']; exact hs.1.le
  have h0 : 0 ≤ (Φc (value (H.run s'))).re := (hc.maps _ hw).1
  rcases h0.lt_or_eq with h1 | h1
  · exact r1 A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH i hi s0 s' q0 q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 Kc hKc a t b b1 b2 b3 b4 b5 b6 b7 b8 h1
  · exact r2 A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH i hi s0 s' q0 q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 Kc hKc a t b b1 b2 b3 b4 b5 b6 b7 b8 h1.symm

end IGBlueprint.Root79Line2
