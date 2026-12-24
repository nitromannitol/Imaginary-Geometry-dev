import IGBlueprint.Lib.N78_MyxStp
import IGBlueprint.Lib.N78_MxuThr
import IGBlueprint.Lib.StrongMarkovPrefix

/-!
# Node 78.1, `TrialBackStep`: the stop at the end of the stub

Two boundary lines `X₁`, `X₂` with the same record of the stop `S`. **`tip_back`**: if `S` and `S'` both cut `X₁` at the end of its stub, and `S'` cuts `X₂` at the end of the stub `B₂`, then
so does `S`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N78_Mzy
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- Two first pieces of a simple curve which end in the half plane and have the same points there are equal. -/
theorem piece_eq {X c d : Curve} (hX : X.Simple) (hc : c.Prefix X) (hd : d.Prefix X) (h1 : c.finish ∈ half) (h2 : d.finish ∈ half)
    (h : c.trace ∩ half = d.trace ∩ half) : c = d := by
  obtain ⟨a, ha, rfl⟩ := hc
  obtain ⟨b, hb, rfl⟩ := hd
  have key : ∀ {a b : ℝ}, a ∈ I → b ∈ I → (X.part 0 a).finish ∈ half → (X.part 0 a).trace ∩ half = (X.part 0 b).trace ∩ half → a ≤ b := fun {a b} ha hb h1 h => by
    have h3 : (X.part 0 a).finish ∈ (X.part 0 b).trace := (h ▸ (⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, h1⟩ : _ ∈ (X.part 0 a).trace ∩ half) :
      (X.part 0 a).finish ∈ (X.part 0 b).trace ∩ half).1
    rw [N47_3Fin.run_part_one, N47_3Fin.trace_part _ le_rfl hb.1 hb.2] at h3
    obtain ⟨v, hv, ev⟩ := h3
    rw [← hX ⟨hv.1, hv.2.trans hb.2⟩ ha ev]; exact hv.2
  rw [le_antisymm (key ha hb h1 h) (key hb ha h2 h.symm)]

theorem const_half (X : Curve) : (Stop.head none X).trace ∩ half = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro z ⟨hz, hzh⟩
  have hz : z ∈ (Curve.const (pt 0)).trace := hz
  rw [N78_Myx.const_tr] at hz
  exact StrongMarkov.pt_zero_not_mem_half (hz ▸ hzh)

theorem tip_back {S S' : Stop} (hS : S.good) (hS' : S'.good) {X₁ X₂ : Curve} (hX : X₁.Simple) {E K : Set Sph} (hK : K ⊆ E) {l : Lens} {B₁ B₂ : Curve}
    (a₂ : S.alive E X₂) (hr : (S.head X₁).through K = (S.head X₂).through K) (t₁ : TipFits l B₁ S X₁) (a₁' : S'.alive E X₁) (t₁' : TipFits l B₁ S' X₁)
    (t₂ : TipFits l B₂ S' X₂) : TipFits l B₂ S X₂ := by
  have e1 : (S.head X₁).trace ∩ half = (S'.head X₁).trace ∩ half := t₁.1.symm.trans t₁'.1
  have fin_mem : ∀ c : Curve, c.finish ∈ c.trace := fun c => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  cases S with
  | none =>
    cases S' with
    | none => exact t₂
    | some T =>
      obtain ⟨h1, -, h2⟩ := a₁'
      have h3 : (Stop.head (some T) X₁) = T.cut X₁ := ite_eq_left h1.1
      rw [const_half, h3] at e1
      have h4 : (T.cut X₁).finish ∈ (T.cut X₁).trace ∩ half := ⟨fin_mem _, h2⟩
      rw [← e1] at h4
      exact absurd h4 (notMem_empty _)
  | some Q =>
    obtain ⟨h1, h2, h3⟩ := a₂
    have g1 : (Stop.head (some Q) X₂) = Q.cut X₂ := ite_eq_left h1.1
    have g2 : (Q.cut X₂).through K = Q.cut X₂ := N78_Mxu.through_off fun ⟨p, hp, hq⟩ => disjoint_left.1 h2 hp (hK hq)
    rw [g1, g2] at hr
    have p1 : (Stop.head (some Q) X₁).Prefix X₁ := by
      show (if X₁ ∈ Q.hits then Q.cut X₁ else X₁).Prefix X₁
      split_ifs with h
      · exact (hS.1.2.2 _ h).1
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, N60_4Fin.part_all _⟩
    have p2 : (Q.cut X₂).Prefix X₁ := hr ▸ IGBlueprint.Lib.StrongMarkov.prefix_trans (N78_Mxu.through_prefix _ K) p1
    obtain ⟨p3, p4⟩ := (hS.1.2.2 _ h1.1).2 _ p2
    have g3 : (Stop.head (some Q) X₁) = Q.cut X₂ := (ite_eq_left p3).trans p4
    rw [g3] at e1
    cases S' with
    | none =>
      rw [const_half] at e1
      have h4 : (Q.cut X₂).finish ∈ (Q.cut X₂).trace ∩ half := ⟨fin_mem _, h3⟩
      rw [e1] at h4
      exact absurd h4 (notMem_empty _)
    | some T =>
      obtain ⟨k1, -, k2⟩ := a₁'
      have g4 : (Stop.head (some T) X₁) = T.cut X₁ := ite_eq_left k1.1
      rw [g4] at e1
      have e2 : Q.cut X₂ = T.cut X₁ := piece_eq hX p2 (hS'.1.2.2 _ k1.1).1 h3 k2 e1
      obtain ⟨p5, p6⟩ := (hS'.1.2.2 _ k1.1).2 X₂ (e2 ▸ (hS.1.2.2 _ h1.1).1)
      have g5 : (Stop.head (some T) X₂) = Stop.head (some Q) X₂ := by
        rw [g1, e2]; exact (ite_eq_left p5).trans p6
      obtain ⟨m1, m2⟩ := t₂
      rw [g5] at m1 m2
      exact ⟨m1, fun _ => m2 (by simp)⟩

end IGBlueprint.Lib.N78_Mzy
