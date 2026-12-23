import IGBlueprint.Lib.N37_4FinGrpRsp

/-!
# Node 37.4, `LocalStep`: rays which agree up to each visit of a face

`resp_of_same`: if two rays agree up to each visit of `C`, they have the same part in `C`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive)

variable {U C : Window} {q q' : Ray} {n : ℕ}

/-- The two rays are alive and agree up to the time `t`. -/
def Agr (U : Window) (q q' : Ray) (t : ℝ) : Prop := t ∈ Alive U q' ∧ ∀ s ≤ t, posAt U q' s = posAt U q s

theorem cuts_of_agr (h : Fine U q) (h' : Fine U q') {o : Option ℝ} {v : ℝ} (hv : v ∈ Alive U q) (ho : ∀ s, o = some s → s ≤ v)
    (ha : Agr U q q' v) : Ray.betweenCuts U q o v = Ray.betweenCuts U q' o v := by
  cases o with
  | none =>
    exact front_of_clk h h' hv ha.1 (φ := id) (fun _ _ _ _ h => h) (image_id _) fun t ht => ha.2 t ht
  | some s =>
    exact mid_of_clk h h' hv ha.1 (ho s rfl) (ho s rfl) (φ := id) (fun _ _ _ _ h => h) (image_id _) fun t ht => ha.2 t ht.2

theorem isLeast_end (h : Fine U q) (n : ℕ) :
    IsLeast {t | t ∈ Alive U q ∧ posAt U q t ∉ points (exhauster U n)} (Ray.endTime U q n) :=
  ⟨⟨endTime_alive n, at_exit h⟩, fun t ht => by
    by_contra! hlt
    exact ht.2 (before_exit h hlt)⟩

/-- **Rays which agree up to each visit of a face have the same part in this face.** -/
theorem resp_of_same (h : Fine U q) (h' : Fine U q') (H : ∀ t ∈ Ray.visitTimes U q C, Agr U q q' t)
    (H' : ∀ t ∈ Ray.visitTimes U q' C, Agr U q' q t) (he : Enters U q C) : resp U q C = resp U q' C := by
  have hin : Ray.inFace U q C = Ray.inFace U q' C := by
    ext t
    constructor
    · intro ht
      obtain ⟨h1, h2⟩ := H t (inFace_visit ht)
      exact mem_inFace.2 ⟨h1, by rw [h2 t le_rfl]; exact (mem_inFace.1 ht).2⟩
    · intro ht
      obtain ⟨h1, h2⟩ := H' t (inFace_visit ht)
      exact mem_inFace.2 ⟨h1, by rw [h2 t le_rfl]; exact (mem_inFace.1 ht).2⟩
  have hvis : Ray.visitTimes U q C = Ray.visitTimes U q' C := by
    ext t
    constructor
    · intro ht; exact ⟨hin ▸ ht.1, (H t ht).1⟩
    · intro ht; exact ⟨hin ▸ ht.1, (H' t ht).1⟩
  have hiff : Leaves U q C ↔ Leaves U q' C := by unfold Leaves; rw [hvis]
  have hent : entry U q C = entry U q' C := by unfold entry; rw [hvis]
  have hp : ∀ n, Ray.betweenCuts U q (entry U q C) (upto U q C n) = Ray.betweenCuts U q' (entry U q' C) (upto U q' C n) := fun n => by
    have he' : Enters U q' C := by unfold Enters; rw [← hin]; exact he
    by_cases hl : Leaves U q C
    · have e1 : upto U q C n = upto U q' C n := by
        unfold upto; rw [ite_eq_left hl, ite_eq_left (hiff.1 hl), hvis]
      obtain ⟨m, hm⟩ := id hl
      have e2 : upto U q C n = m := (ite_eq_left hl).trans hm.csSup_eq
      have h1 := upto_leaves (n := n) h he hl
      rw [← hent, ← e1]
      exact cuts_of_agr h h' h1.1 (fun s hs => (h1.2.2 s hs).le) (e2 ▸ H m hm.1)
    · have hl' : ¬ Leaves U q' C := fun hx => hl (hiff.2 hx)
      -- the visits are cofinal, so that the two rays are equal
      have cof : ∀ {r : Ray}, Enters U r C → ¬ Leaves U r C → ∀ t ∈ Alive U r, ∃ x ∈ Ray.visitTimes U r C, t ≤ x := fun {r} her hlr t ht => by
        by_contra! hn
        obtain ⟨x₀, hx₀⟩ := her
        have hne : (Ray.visitTimes U r C).Nonempty := ⟨x₀, inFace_visit hx₀⟩
        have hb : BddAbove (Ray.visitTimes U r C) := ⟨t, fun x hx => (hn x hx).le⟩
        have h1 : sSup (Ray.visitTimes U r C) ≤ t := csSup_le hne fun x hx => (hn x hx).le
        refine hlr ⟨_, ⟨?_, low_alive ht h1⟩, fun x hx => le_csSup hb hx⟩
        exact closure_minimal (fun x hx => hx.1) isClosed_closure (csSup_mem_closure hne hb)
      have A : ∀ t ∈ Alive U q, Agr U q q' t := fun t ht => by
        obtain ⟨x, hx, hxt⟩ := cof he hl t ht
        exact ⟨low_alive (H x hx).1 hxt, fun s hs => (H x hx).2 s (hs.trans hxt)⟩
      have A' : ∀ t ∈ Alive U q', Agr U q' q t := fun t ht => by
        obtain ⟨x, hx, hxt⟩ := cof he' hl' t ht
        exact ⟨low_alive (H' x hx).1 hxt, fun s hs => (H' x hx).2 s (hs.trans hxt)⟩
      have e1 : upto U q C n = upto U q' C n := by
        unfold upto
        rw [ite_eq_right hl, ite_eq_right hl', hvis]
        by_cases hb : BddBelow (Ray.visitTimes U q' C)
        · rw [ite_eq_left hb, ite_eq_left hb]
          congr 1
          ext t
          show _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
          refine and_congr_right fun _ => ?_
          rw [N27_6Fin.atPoint_zero, N27_6Fin.atPoint_zero]
          exact ⟨fun h1 => ⟨(A t h1.1).1, by rw [(A t h1.1).2 t le_rfl]; exact h1.2⟩,
            fun h1 => ⟨(A' t h1.1).1, by rw [(A' t h1.1).2 t le_rfl]; exact h1.2⟩⟩
        · rw [ite_eq_right hb, ite_eq_right hb]
          refine (isLeast_end h n).unique ?_
          have h1 := isLeast_end h' n
          have h2 : {t | t ∈ Alive U q ∧ posAt U q t ∉ points (exhauster U n)} =
              {t | t ∈ Alive U q' ∧ posAt U q' t ∉ points (exhauster U n)} := by
            ext t
            exact ⟨fun h1 => ⟨(A t h1.1).1, by rw [(A t h1.1).2 t le_rfl]; exact h1.2⟩,
              fun h1 => ⟨(A' t h1.1).1, by rw [(A' t h1.1).2 t le_rfl]; exact h1.2⟩⟩
          rw [h2]; exact h1
      have h1 := upto_stays (n := n) h he hl
      rw [← hent, ← e1]
      exact cuts_of_agr h h' h1.1 h1.2.2 (A _ h1.1)
  show (⟨_, _⟩ : Response) = ⟨_, _⟩
  rw [Response.mk.injEq]
  exact ⟨funext hp, by rw [decide_eq_decide]; exact hiff⟩

end IGBlueprint.Lib.N37_4Fin
