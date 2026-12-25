import IGBlueprint.Lib.PrintedP5Record

/-!
# Theorem 1.7 of Imaginary Geometry IV: two facts on records which are seen in a window

* A value which is read from the field near the set of a record can be joined to the record
  (`SeenRecord.add_read`). It is used for the ray up to a stopping time with its number of turns: the curve gives the
  ray up to whole turns, the field near the curve gives the number.
* The set of a seen record satisfies the containment condition of a local set (`SeenRecord.containment`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5.SeenRecord

open IGBlueprint IGBlueprint.Lib

variable {b : Background} {Y : Type} [MeasurableSpace Y] {Z : Fld b.U → Y} {K : Y → Set ℂ} {G : Set (Fld b.U)}

/-- **A value read near the set joins the record.** -/
theorem add_read {E : Type} [MeasurableSpace E] (R : SeenRecord b Z K G) (e : Fld b.U → E)
    (he : AEMeasurable e b.law) (G' : Set (Fld b.U)) (hG' : ∀ᵐ f ∂b.law, f ∈ G')
    (hread : ∀ W ≤ b.U, ∀ f ∈ G ∩ G', ∀ f' ∈ G ∩ G', b.gauge.localize W f = b.gauge.localize W f' →
      Disjoint (K (Z f)) (points b.U \ points W) → e f' = e f) :
    SeenRecord b (fun f => (Z f, e f)) (fun y => K y.1) (G ∩ G') where
  meas := R.meas.prodMk he
  window := R.window.comp measurable_fst
  away W := measurable_fst (R.away W)
  ae := R.ae.and hG'
  wall f hf := R.wall f hf.1
  nonempty f hf := R.nonempty f hf.1
  allowed f hf := R.allowed f hf.1
  read W hW f hf f' hf' h hd :=
    Prod.ext (R.read W hW f hf.1 f' hf'.1 h hd) (hread W hW f hf f' hf' h hd)

/-- **The set of a seen record** satisfies the containment condition. -/
theorem containment [IsProbabilityMeasure b.law] (hb : b.valid) (R : SeenRecord b Z K G) :
    Containment b b.law id (fun f => win (points b.U \ K (Z f))) := by
  intro O hO B hB E X
  set S : Set (Option Y) := some '' ((fun y : Y => win (points b.U \ K y)) ⁻¹' B) with hS
  have hSm : MeasurableSet S := N25_1.measurableSet_option_some_image (hB.preimage R.window)
  obtain ⟨c1, c2⟩ := R.condExp_seenIn hb hO hSm
  set Q : Set (Fld b.U) := {f | seenIn b.U O K (Z f) ∈ S} with hQdef
  have e : X =ᵐ[b.law] Q.indicator fun _ => (1 : ℝ) := by
    refine indicator_ae_eq_of_ae_eq_set (eventuallyEqSet_iff.2 ?_)
    filter_upwards [R.ae] with f hf
    show (b.wall (win (points b.U \ K (Z f))) ⊆ points O ∧ win (points b.U \ K (Z f)) ∈ B) ↔
      seenIn b.U O K (Z f) ∈ S
    rw [R.wall f hf]
    have hKU : K (Z f) ⊆ points b.U := R.sub hf
    have hiff : K (Z f) ⊆ points O ↔ Disjoint (K (Z f)) (points b.U \ points O) :=
      ⟨fun h => Set.disjoint_left.2 fun x hx hx' => hx'.2 (h hx),
        fun h x hx => by_contra fun hx' => Set.disjoint_left.1 h hx ⟨hKU hx, hx'⟩⟩
    rw [hiff]
    unfold seenIn
    by_cases hd : Disjoint (K (Z f)) (points b.U \ points O)
    · rw [ite_eq_left hd, hS, (Option.some_injective _).mem_set_image]
      exact ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
    · rw [ite_eq_right hd]
      exact ⟨fun h => absurd h.1 hd, fun ⟨_, _, h⟩ => (Option.some_ne_none _ h).elim⟩
  exact (condExp_congr_ae e).trans (c1.trans (c2.symm.trans (condExp_congr_ae e).symm))

end IGBlueprint.PrintedP5.SeenRecord
