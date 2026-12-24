import IGBlueprint.Lib.N78_MuaPku

/-!
# Node 78.1, `heldValue_unique`: the point over `x`, and the inner chambers

`gap_turn`: no turn of a point of the gap is on the held line. `point_same`: two points of the gap over one point are equal. `inner_same`: two
chambers with a common point are equal if they stay off the outer edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.E3 (HeldPath)
open IGBlueprint.Lib.N79_1RulHld (Arm Tame)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {I : AnnularCut} {A : Curve} {second : Bool} {D D' : Chamber}

/-- The held line as an arm below its next turn. -/
theorem held_arm (hI : I.marked) (hA : HeldPath I A second) :
    ∃ e y, Arm A e I.modulus y ∧ Below (ext A) (deck 1 ∘ ext A) := by
  obtain ⟨B, o⟩ := hA
  obtain ⟨-, h2, ⟨y, P⟩, -⟩ := exists_seat hI o
  exact ⟨_, y, P, h2.1.1, h2.1.2.1⟩

theorem gap_turn (hI : I.marked) (hA : HeldPath I A second) {z : ℂ} (hz : z ∈ I.gap A second) (j : ℤ) : pt (deck j z) ∉ A.trace := by
  obtain ⟨e, y, P, hb⟩ := held_arm hI hA
  intro h
  obtain ⟨t, ht⟩ := P.range_iff.2 (Or.inr (Or.inl h))
  cases second
  · have hl : ProperLine (deck (-1) ∘ ext A) := N29_2.properLine_deck P.proper (-1)
    have e1 : deck 1 ∘ (deck (-1) ∘ ext A) = ext A := by funext t; simp only [Function.comp, deck]; push_cast; ring
    have hb' : Below (deck (-1) ∘ ext A) (deck 1 ∘ (deck (-1) ∘ ext A)) := by
      have h3 := below_deck_succ P.proper hb (-1)
      rw [show (-1 + 1 : ℤ) = 0 by norm_num, N29_5Fin.deck_zero_comp] at h3
      rwa [e1]
    refine N79_1Rul.Nea.gap_free hl hb' (z := z) ?_ (1 - j) ⟨t, ?_⟩
    · rw [e1]; exact hz
    · simp only [Function.comp, ht, deck]; push_cast; ring
  · refine N79_1Rul.Nea.gap_free P.proper hb (z := z) hz (-j) ⟨t, ?_⟩
    simp only [Function.comp, ht, deck]; push_cast; ring

/-- **Two points of the gap over one point are equal.** -/
theorem point_same (hI : I.marked) (hA : HeldPath I A second) {z w : ℂ} (hz : z ∈ I.gap A second) (hw : w ∈ I.gap A second)
    (hz' : z ∈ I.openStrip) (hw' : w ∈ I.openStrip) (h : N79_1PosSta.E I z = N79_1PosSta.E I w) : z = w := by
  obtain ⟨e, y, P, hb⟩ := held_arm hI hA
  obtain ⟨j, hj⟩ := (N79_1PosSta.map_facts hI).2.1 z hz' w hw' h
  have hj' : deck j z = w := by rw [hj]; simp only [deck, fullTurn]; push_cast; ring
  exact (N79_1RulPstVal.Ins.gap_deck (I := I) (second := second) P hb hz (j := j) (hj' ▸ subset_closure hw)).symm.trans hj'

theorem disks_region (hD : D ∈ I.disks A second) (hD' : D' ∈ I.disks A second) (hx : (D.U ∩ D'.U).Nonempty) : D.U = D'.U := by
  have key : ∀ {W : Set Sph} {U : Set Sph}, IsComp (I.strip \ W) U → U ⊆ I.strip \ W := fun ⟨z, _, e⟩ => e ▸ connectedComponentIn_subset _ _
  exact region_eq hD.1 hD'.1 (key hD.1) (key hD'.1) hx

/-- **Two chambers off the outer edge with a common point are equal.** -/
theorem inner_same (hI : I.marked) (hA : HeldPath I A second) (hD : D ∈ I.disks A second) (hD' : D' ∈ I.disks A second)
    (hx : (D.U ∩ D'.U).Nonempty) (hd : Disjoint (closure D.U) I.oneEdge) : D = D' := by
  obtain ⟨B, o⟩ := hA
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
  have hU := disks_region hD hD' hx
  obtain ⟨s, s', W, hR, a1, a2, a3⟩ := S.stage.complete_spec ⟨hD, hd⟩
  obtain ⟨t, t', W', hR', b1, b2, b3⟩ := S.stage.complete_spec ⟨hD', hU ▸ hd⟩
  have hW : W = W' := N79_1RulHld.pt_emb.injective.image_injective (a1.symm.trans (hU.trans b1))
  subst hW
  have R := S.stage.two.room_facts hR
  have R' := S.stage.two.room_facts hR'
  have c := N79_1Rul.Nea.ends_closure hD'.2.1
  have c1 := R.contact t (N79_1RulHld.closure_pt.1 (by rw [← b2, ← b1]; exact c.1)) R'.fst
  have c2 := R.contact t' (N79_1RulHld.closure_pt.1 (by rw [← b3, ← b1]; exact c.2)) R'.snd
  have h1 := R.lt
  have h2 := R'.lt
  have h3 : t = s ∧ t' = s' := by
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> constructor <;> linarith
  have e1 : D.enter = D'.enter := by rw [a2, b2, h3.1]
  have e2 : D.leave = D'.leave := by rw [a3, b3, h3.2]
  cases D; cases D'; simp only at hU e1 e2; subst hU e1 e2; rfl

end IGBlueprint.Lib.N78_Mua
