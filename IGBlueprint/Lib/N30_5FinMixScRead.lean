import IGBlueprint.Lib.N30_5FinMixDefs
import IGBlueprint.Lib.N30_4FinJoiE
import IGBlueprint.Lib.N30_3FinJo

/-!
# Node 30.5, `RelMixed`: the components of compact pieces are read from the record (`ScRead`)

The pieces of a run without complete rays are compact and connected, so two of them lie in one component of their union if and
only if a chain of touching pieces joins them (`chain_iff`). The entry number `i` of the record has the closure of the piece `i`,
and contact of two closures is a countable condition on the record (`contact_iff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Relation
open scoped Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N30_2Cpl IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_3FinJo
  IGBlueprint.Lib.N30_4FinJoi IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N25_1Fin

variable {n : ℕ}

namespace Scr

/-! ### Chains of touching pieces -/

/-- Two marked points lie in one component of the union of the pieces if and only if a chain of touching pieces joins them. -/
theorem chain_iff {k : ℕ} {A : Fin k → Set ℂ} {p : Fin k → ℂ} (h : Pcs A p) {i j : Fin k} (hi : (A i).Nonempty)
    (hj : (A j).Nonempty) : Cc A ∅ (p i) (p j) ↔ ReflTransGen (fun a b => (A a ∩ A b).Nonempty) i j := by
  constructor
  · intro hc
    have hc' : p j ∈ connectedComponentIn (⋃ a, A a) (p i) := by
      have := hc.symm
      unfold Cc at this
      rwa [union_empty] at this
    let I : Set (Fin k) := {a | ReflTransGen (fun a b => (A a ∩ A b).Nonempty) i a}
    have hX : IsClosed (⋃ a ∈ I, A a) := I.toFinite.isClosed_biUnion fun a _ => h.closed a
    have hY : IsClosed (⋃ a ∈ Iᶜ, A a) := Iᶜ.toFinite.isClosed_biUnion fun a _ => h.closed a
    have hpi : p i ∈ ⋃ a, A a := mem_iUnion.2 ⟨i, (h.conn i hi).2⟩
    have hsub : connectedComponentIn (⋃ a, A a) (p i) ⊆ (⋃ a ∈ I, A a) ∪ ⋃ a ∈ Iᶜ, A a := by
      intro y hy
      obtain ⟨a, ha⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
      by_cases haI : a ∈ I
      · exact Or.inl (mem_biUnion haI ha)
      · exact Or.inr (mem_biUnion (show a ∈ Iᶜ from haI) ha)
    by_contra hn
    have hjY : p j ∈ ⋃ a ∈ Iᶜ, A a := mem_biUnion (show j ∈ Iᶜ from hn) (h.conn j hj).2
    obtain ⟨y, -, hyX, hyY⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _ hX hY hsub
      ⟨p i, mem_connectedComponentIn hpi, mem_biUnion (show i ∈ I from .refl) (h.conn i hi).2⟩ ⟨p j, hc', hjY⟩
    obtain ⟨a, haI, ha⟩ := mem_iUnion₂.1 hyX
    obtain ⟨b, hbI, hb⟩ := mem_iUnion₂.1 hyY
    exact hbI (ReflTransGen.tail haI ⟨y, ha, hb⟩)
  · intro hc
    have key : Cc A ∅ (p i) (p j) ∧ (A j).Nonempty := by
      induction hc with
      | refl => exact ⟨Cc.of_piece h (h.conn i hi).2 (h.conn i hi).2, hi⟩
      | @tail b c _ hbc ih =>
        obtain ⟨y, hb, hc⟩ := hbc
        have ih := ih ⟨y, hb⟩
        exact ⟨(ih.1.trans (Cc.of_piece h (h.conn b ih.2).2 hb)).trans (Cc.of_piece h hc (h.conn c ⟨y, hc⟩).2), ⟨y, hc⟩⟩
    exact key.1

/-! ### Reading from the record -/

/-- What the entry number `i` of the record shows. -/
def ent (z : Fin n → ℂ) (i : ℕ) (rep : Reports n) : Set ℂ := {y | ∃ e, rep[i]? = some e ∧ y ∈ seenR z e}

/-- The entry number `i` exists and is not a seed. -/
def Av (i : ℕ) : Set (Reports n) := {rep | ∃ e, rep[i]? = some e ∧ e ∈ {e : N30_3FinJo.Entry n | e.2.1 = RayCut.seed}ᶜ}

theorem measurableSet_av (i : ℕ) : MeasurableSet (Av (n := n) i) :=
  measurableSet_getElem i (MeasurableSet.compl ((measurable_fst.comp measurable_snd) measurableSet_seed))

theorem measurableSet_ent (z : Fin n → ℂ) (i : ℕ) {O : Set ℂ} (hO : MeasurableSet O) :
    MeasurableSet {rep : Reports n | (O ∩ ent z i rep).Nonempty} := by
  have h : {rep : Reports n | (O ∩ ent z i rep).Nonempty} = {rep | ∃ e, rep[i]? = some e ∧ e ∈ {e | Meets z O e}} := by
    ext rep
    constructor
    · rintro ⟨y, hyO, e, he, hy⟩
      exact ⟨e, he, (meets_iff z O e).1 ⟨y, hyO, hy⟩⟩
    · rintro ⟨e, he, hm⟩
      obtain ⟨y, hyO, hy⟩ := (meets_iff z O e).2 hm
      exact ⟨y, hyO, e, he, hy⟩
  rw [h]
  exact measurableSet_getElem i (measurableSet_meets z hO)

/-- The entries number `i` and `j` are in contact. -/
def Tch (z : Fin n → ℂ) (i j : ℕ) : Set (Reports n) :=
  Av i ∩ Av j ∩ {rep | (closure (ent z i rep) ∩ closure (ent z j rep)).Nonempty}

theorem measurableSet_tch (z : Fin n → ℂ) (i j : ℕ) : MeasurableSet (Tch z i j) := by
  refine ((measurableSet_av i).inter (measurableSet_av j)).inter ?_
  have h : {rep : Reports n | (closure (ent z i rep) ∩ closure (ent z j rep)).Nonempty} =
      ⋃ q : (ℚ × ℚ) × ℚ, ⋂ k : ℕ, ⋃ c : ℚ × ℚ, ⋃ (_ : (ball (rp c) (1 / ((k : ℝ) + 1)) ∩ rd q).Nonempty),
        {rep | (ball (rp c) (1 / ((k : ℝ) + 1)) ∩ ent z i rep).Nonempty} ∩
          {rep | (ball (rp c) (1 / ((k : ℝ) + 1)) ∩ ent z j rep).Nonempty} := by
    ext rep
    have := contact_iff isOpen_univ (ent z i rep) (ent z j rep)
    rw [univ_inter] at this
    simp only [mem_ofPred_eq, this, mem_iUnion, mem_iInter, mem_inter_iff, exists_prop, subset_univ, true_and]
  rw [h]
  exact .iUnion fun q => .iInter fun k => .iUnion fun c => .iUnion fun _ =>
    (measurableSet_ent z i isOpen_ball.measurableSet).inter (measurableSet_ent z j isOpen_ball.measurableSet)

/-- A chain of entries in contact joins the entries `i` and `j`. -/
def Chn (z : Fin n → ℂ) {k : ℕ} (i j : Fin k) : Set (Reports n) :=
  Av i ∩ Av j ∩ {rep | ReflTransGen (fun a b : Fin k => rep ∈ Tch z a b) i j}

theorem measurableSet_chn (z : Fin n → ℂ) {k : ℕ} (i j : Fin k) : MeasurableSet (Chn z i j) := by
  refine ((measurableSet_av i).inter (measurableSet_av j)).inter ?_
  have h : Measurable fun (rep : Reports n) (a b : Fin k) => rep ∈ Tch z a b :=
    measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => measurableSet_setOfPred.1 (measurableSet_tch z a b)
  exact h (Set.toFinite {R : Fin k → Fin k → Prop | ReflTransGen R i j}).measurableSet

/-! ### The record of a run -/

variable {d : Survey n} {k : ℕ} {Ω : Type} {ρ : SurveyRun d k Ω} {x : Ω}

theorem entry (ρ : SurveyRun d k Ω) (x : Ω) (l : Fin k) : ∃ (b : Bool) (j : ℤ), (ρ.Z x)[(l : ℕ)]? =
    some ((ρ.s x l).label, (ρ.s x l).atCut, b, if (ρ.s x l).atCut = .seed then default else
      Ray.addIndex ((ρ.s x l).atCut.sample (ρ.γ x (ρ.s x l).label)) (-j)) := by
  have key : ∀ F : Request n → N30_3FinJo.Entry n, ((List.ofFn (ρ.s x)).map F)[(l : ℕ)]? = some (F (ρ.s x l)) := by
    intro F
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simp : (l : ℕ) < (List.ofFn (ρ.s x)).length)]
    simp
  exact ⟨_, _, key _⟩

theorem mem_av (l : Fin k) : ρ.Z x ∈ Av (l : ℕ) ↔ ρ.active x l := by
  obtain ⟨b, j, h⟩ := entry ρ x l
  constructor
  · rintro ⟨e, he, hs⟩
    rw [h, Option.some.injEq] at he
    subst he
    exact hs
  · exact fun hl => ⟨_, h, hl⟩

theorem closure_ent (H : Reg ρ x) {l : Fin k} (hl : ρ.active x l) : closure (ent d.z l (ρ.Z x)) = ρ.pieces x l := by
  obtain ⟨b, j, h⟩ := entry ρ x l
  have h1 : ent d.z l (ρ.Z x) = seenR d.z ((ρ.s x l).label, (ρ.s x l).atCut, b, if (ρ.s x l).atCut = .seed then default else
      Ray.addIndex ((ρ.s x l).atCut.sample (ρ.γ x (ρ.s x l).label)) (-j)) := by
    ext y
    constructor
    · rintro ⟨e, he, hy⟩
      rw [h, Option.some.injEq] at he
      subst he
      exact hy
    · exact fun hy => ⟨_, h, hy⟩
  have h2 := entry_closure (ρ.s x l) j b (H.full l) (H.fits l) (H.rg _).nest
  rw [h1, show ρ.pieces x l = (ρ.s x l).seen d.b.U d.z (ρ.γ x) from ite_eq_left hl]
  exact subset_antisymm (closure_minimal h2.1 isClosed_closure |>.trans_eq (H.closed_seen l).closure_eq) h2.2

theorem mem_tch (H : Reg ρ x) (a b : Fin k) : ρ.Z x ∈ Tch d.z a b ↔ (ρ.pieces x a ∩ ρ.pieces x b).Nonempty := by
  constructor
  · rintro ⟨⟨ha, hb⟩, h⟩
    rwa [mem_ofPred_eq, closure_ent H ((mem_av a).1 ha), closure_ent H ((mem_av b).1 hb)] at h
  · intro h
    have ha := (active_iff H a).2 (h.mono inter_subset_left)
    have hb := (active_iff H b).2 (h.mono inter_subset_right)
    refine ⟨⟨(mem_av a).2 ha, (mem_av b).2 hb⟩, ?_⟩
    rwa [mem_ofPred_eq, closure_ent H ha, closure_ent H hb]

end Scr

open Scr in
/-- **The components of compact pieces are read from the record.** -/
theorem scRead (d : Survey n) : ScRead d := by
  intro k
  refine ⟨fun i j => Chn d.z i j, fun i j => measurableSet_chn d.z i j, ?_⟩
  intro Ω ρ x h1 h2 h3 h4 i j
  have H : Reg ρ x := ⟨h3, h1, h2, h4⟩
  rw [sc_iff]
  simp only [Chn, mem_inter_iff, mem_av, mem_ofPred_eq, mem_tch H, and_assoc]
  refine and_congr_right fun hi => and_congr_right fun hj => ?_
  exact chain_iff H.pcs ((active_iff H i).1 hi) ((active_iff H j).1 hj)

end IGBlueprint.Lib.N30_5FinMix
