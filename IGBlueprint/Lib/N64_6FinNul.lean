import IGBlueprint.Lib.N64_6FinCut
import IGBlueprint.Lib.N61_4Fin

/-!
# Node 64.6: the cuts of the past have null preimage

`late_ae`: what is used of almost every field. `cut_null`: by 61.4 the points which cut the past at the time `t` have a null preimage under each boundary
chart of a domain off this past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Candidate (represents)
open IGBlueprint.Lib.N60_4Fin (Good)
open IGBlueprint.Lib.N60_3Fin (Late)

/-- What is used of almost every field. -/
structure Lts (d : Fusion) : Prop where
  good : Good d
  count : (radialComparisons d.K d.w d.u).Countable
  late : ∀ c ∈ radialComparisons d.K d.w d.u, ∀ t < Fusion.time d, represents c d.K d.w d.u d.g t → Late d c t
  dense : ∀ a b : ℝ≥0, a < b → b ≤ Fusion.time d → ∃ t ∈ Ioo a b, ∃ c ∈ radialComparisons d.K d.w d.u, represents c d.K d.w d.u d.g t
  pinch : ∀ c ∈ radialComparisons d.K d.w d.u, c.available d.K d.w d.g → nullPinches (c.originalArm d.K d.w d.g)

variable {K : ℝ} {w : Word} {u : ℂ}

theorem late_ae (h35 : Open35_3) (h47 : N47_2Fin.Statement) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, Lts (fusedAt K w g u) := by
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae h47 hK hw hu
  filter_upwards [dense_ae h35 h47 hK hw hu, N51_1Fin.Tre.cut_ae h35 hK hw hu, hfam.2.2,
    N61_4Fin.n61_4 K w _ hK hw hfam.1 hfam.2.1] with g ⟨hG, hL, _⟩ ⟨_, hV, _⟩ hcm hp
  refine ⟨hG, hfam.1, hL, fun a b hab hb => ?_, hp⟩
  obtain ⟨m, h1, h2⟩ := exists_between hab
  obtain ⟨v, hv, c, h3, hrep⟩ := hcm a m h1 (fun s hs h => absurd (hV.2.1.2 h) (not_le.2 ((hs.trans_lt h2).trans_le hb)))
  exact ⟨v, ⟨hv.1, hv.2.trans h2⟩, c, h3, hrep⟩

/-- **The cuts of the past have null preimage.** -/
theorem cut_null {d : Fusion} (h : Lts d) {t : ℝ≥0} (ht : t < Fusion.time d) {F : SphereMap} {U : Region} (hF : Extended F half U)
    (hU : Disjoint U (cutAt d t).trace) : volume {x : ℝ | F (realPt x) ∈ half ∧ Piv (cutAt d t) (F (realPt x))} = 0 := by
  let B := {c ∈ radialComparisons d.K d.w d.u | c.available d.K d.w d.g ∧ (c.originalArm d.K d.w d.g .left).trace ⊆ (cutAt d t).trace}
  have hB : B.Countable := h.count.mono fun c hc => hc.1
  refine measure_mono_null (t := ⋃ c ∈ B, {x : ℝ | F (realPt x) ∈ (BankPair.contacts (c.originalArm d.K d.w d.g) ∩ half) \
    {(c.originalArm d.K d.w d.g .left).start, (c.originalArm d.K d.w d.g .left).finish}}) ?_ ((measure_biUnion_null_iff hB).2 fun c hc => ?_)
  · rintro x ⟨h1, h2⟩
    obtain ⟨v, -, c, hc, hr, ha⟩ := piv_arm h.good h.late h.dense ht h2 h1
    refine mem_iUnion₂.2 ⟨c, ⟨hc, hr.1, (ha .left).2.2.2⟩, ⟨⟨(ha .left).1, (ha .right).1⟩, h1⟩, ?_⟩
    rintro (e | e)
    · exact (ha .left).2.1 e
    · exact (ha .left).2.2.1 e
  · exact (h.pinch c hc.1 hc.2.1 .left).1 U F hF (hU.mono_right hc.2.2)

end IGBlueprint.Lib.N64_6Fin
