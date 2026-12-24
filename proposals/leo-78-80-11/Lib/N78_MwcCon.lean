import IGBlueprint.Lib.N78_MwcRed
import IGBlueprint.Lib.N78_MhdMis
import IGBlueprint.Lib.N78_2Facts

/-!
# Node 78.1, `CoverStep`: a contact of the two walls of the strip is a contact in the log plane

`contact`: a common point of the two walls of the chambers is sent by the logarithm to a common point of two neighbouring turns of the held line. If the second
path is held, the tip has to be excluded: there the walls start, but the held line has no contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwc
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N78_FlfFin (Fine)

variable {I : AnnularCut} {A B : Curve} {second : Bool} {Λ : ℂ → ℂ} {f : ℝ → ℂ} {n : ℤ} {ζ : ℂ}

/-- The turn of the lower wall. -/
def low (second : Bool) (n : ℤ) : ℤ := if second then n else n - 1

theorem sup_in {S : Set ℝ} {a b : ℝ} (h : S ⊆ Icc a b) (hn : S.Nonempty) : sSup S ∈ Icc a b := by
  obtain ⟨y, hy⟩ := hn
  exact ⟨(h hy).1.trans (le_csSup ⟨b, fun z hz => (h hz).2⟩ hy), csSup_le ⟨y, hy⟩ fun z hz => (h hz).2⟩

theorem inf_in {S : Set ℝ} {a b : ℝ} (h : S ⊆ Icc a b) (hn : S.Nonempty) : sInf S ∈ Icc a b := by
  obtain ⟨y, hy⟩ := hn
  exact ⟨le_csInf ⟨y, hy⟩ fun z hz => (h hz).1, (csInf_le ⟨a, fun z hz => (h hz).1⟩ hy).trans (h hy).2⟩

/-- The points of a turn of the held path are read on a turn of its line. -/
theorem shift_read (hΛ : Lg I Λ) (hA : ∀ z ∈ Fine I, z.re ≠ I.modulus → pt z ∈ A.trace → Λ z ∈ range (deck n ∘ f)) (hp : pole ∉ A.trace) (j : ℤ)
    (hζ : ζ ∈ Fine I) (hr : ζ.re ≠ I.modulus) (h : pt ζ ∈ (AnnularCut.liftShift A j).trace) : Λ ζ ∈ range (deck (n + j) ∘ f) := by
  have h1 := N78_Mhd.shift_back hp h
  have e : ζ - fullTurn * j * Complex.I = deck (-j) ζ := by unfold deck; push_cast; ring
  rw [e] at h1
  obtain ⟨r, hr'⟩ := hA _ (N78_FlfFin.fine_deck hζ (-j)) (by rwa [N78_FlfFin.deck_re]) h1
  rw [hΛ.turn ζ hζ] at hr'
  refine ⟨r, ?_⟩
  have h2 := congrArg (deck j) hr'
  simp only [Function.comp_apply, N78_FlfFin.deck_deck] at h2
  rw [add_neg_cancel, N78_FlfFin.deck_zero] at h2
  rw [← h2, Function.comp_apply, add_comm]

theorem contact (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hs : I.separated) (hΛ : Lg I Λ)
    (hA : ∀ z ∈ Fine I, z.re ≠ I.modulus → pt z ∈ A.trace → Λ z ∈ range (deck n ∘ f))
    (b1 : second = true → ∀ y ∈ Icc I.driver I.force, (y : ℂ) * Complex.I ∈ Fine I → Λ (y * Complex.I) ∈ range (deck n ∘ f))
    (b2 : second = true → ∀ y ∈ Icc I.force (I.driver + fullTurn), (y : ℂ) * Complex.I ∈ Fine I → Λ (y * Complex.I) ∈ range (deck (n + 1) ∘ f))
    (hζ : ζ ∈ Fine I) (hr : ζ.re ≠ I.modulus) (h : pt ζ ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace) (hB : pt ζ ∈ B.trace)
    (hst : second = false → pt ζ ≠ I.start false) :
    Λ ζ ∈ range (deck (low second n) ∘ f) ∧ Λ ζ ∈ range (deck (low second n + 1) ∘ f) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have s1 := hs.1
  have s2 := hs.2
  have inj : Function.Injective pt := OnePoint.coe_injective
  cases second
  · have o : I.ordered (B, A) := o
    obtain ⟨-, P⟩ := N78_Mhd.arms_of hm o
    have hH : IGBlueprint.Piece.N78_LastChamber.Held I.modulus I.force A := by
      obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 true
      exact ⟨q1, q2, q3, q4, q5, P.pole⟩
    have n1 := IGBlueprint.Piece.near_right hs hH
    have n2 := IGBlueprint.Piece.near_left hs hH
    have st : pt ((I.force : ℂ) * Complex.I) ∈ A.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, P.start⟩
    have st' : pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) ∈ (AnnularCut.liftShift A (-1)).trace := by
      rw [N79_1Rul.shift_trace]
      refine ⟨_, st, congrArg pt ?_⟩
      unfold deck; push_cast; ring
    have u1 : I.nearestBase A .right ∈ Icc (I.force - fullTurn) I.driver :=
      sup_in (S := {y ∈ Icc (I.force-fullTurn) I.driver | pt (y*Complex.I) ∈ (liftShift A (-1)).trace}) (fun _ h => h.1)
        ⟨_, ⟨le_rfl, by linarith⟩, st'⟩
    have u2 : I.nearestBase A .left ∈ Icc I.driver I.force :=
      inf_in (S := {y ∈ Icc I.driver I.force | pt (y*Complex.I) ∈ A.trace}) (fun _ h => h.1) ⟨_, ⟨by linarith, le_rfl⟩, st⟩
    have fin : ∀ d : Curve, d.finish ∈ d.trace := fun d => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    -- the moving path is on the left edge only at its start
    have base : ∀ y ∈ Icc (I.force - fullTurn) I.force, ζ ≠ (y : ℂ) * Complex.I := by
      rintro y hy rfl
      refine disjoint_left.1 o.2.1 ⟨hB, fun h => hst rfl ?_⟩ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact (h : _ = B.start).trans (o.1 false).2.1
    obtain ⟨h1, h2⟩ := h
    have h1 : pt ζ ∈ (((linePiece I.driver (I.nearestBase A .right)).map (atInfinity (fun z => z*Complex.I))).join
       ((AnnularCut.liftShift A (-1)).between (pt ((I.nearestBase A .right)*Complex.I)) (AnnularCut.liftShift A (-1)).finish)).trace := h1
    have h2 : pt ζ ∈ (((linePiece I.driver (I.nearestBase A .left)).map (atInfinity (fun z => z*Complex.I))).join
       (A.between (pt ((I.nearestBase A .left)*Complex.I)) A.finish)).trace := h2
    rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start (d := AnnularCut.liftShift A (-1)) n1).symm)] at h1
    rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start n2).symm)] at h2
    have h1' := h1.resolve_left fun h => by
      obtain ⟨t, ht, e⟩ := (N79_1RulHld.line_trace _ _).1 h
      rw [uIcc_of_le u1.2] at ht
      exact base t ⟨u1.1.trans ht.1, by linarith [ht.2]⟩ (inj e)
    have h2' := h2.resolve_left fun h => by
      obtain ⟨t, ht, e⟩ := (N79_1RulHld.line_trace _ _).1 h
      rw [uIcc_comm, uIcc_of_le u2.1] at ht
      exact base t ⟨by linarith [ht.1], ht.2.trans u2.2⟩ (inj e)
    have k1 := shift_read hΛ hA P.pole (-1) hζ hr (IGBlueprint.Piece.between_sub n1 (fin _) h1')
    have k2 := hA ζ hζ hr (IGBlueprint.Piece.between_sub n2 (fin _) h2')
    refine ⟨k1, ?_⟩
    show Λ ζ ∈ range (deck (n - 1 + 1) ∘ f)
    rwa [sub_add_cancel]
  · have o : I.ordered (A, B) := o
    obtain ⟨P, -⟩ := N78_Mhd.arms_of hm o
    obtain ⟨h1, h2⟩ := h
    have h1 : pt ζ ∈ (((linePiece I.force I.driver).map (atInfinity (fun z => z*Complex.I))).join A).trace := h1
    have h2 : pt ζ ∈ (((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).join
       (AnnularCut.liftShift A 1)).trace := h2
    have e2 : ((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).finish = (AnnularCut.liftShift A 1).start := by
      rw [(N79_1Rul.line_spec _ _).2.1, (P.shift 1).start]; push_cast; rw [mul_one]
    rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans P.start.symm)] at h1
    rw [N7_3Fin.trace_join e2] at h2
    constructor
    · rcases h1 with h | h
      · obtain ⟨t, ht, e⟩ := (N79_1RulHld.line_trace _ _).1 h
        rw [uIcc_of_le (by linarith)] at ht
        have e := inj e
        rw [e] at hζ ⊢
        exact b1 rfl t ht hζ
      · exact hA ζ hζ hr h
    · rcases h2 with h | h
      · obtain ⟨t, ht, e⟩ := (N79_1RulHld.line_trace _ _).1 h
        rw [uIcc_comm, uIcc_of_le (by linarith)] at ht
        have e := inj e
        rw [e] at hζ ⊢
        exact b2 rfl t ht hζ
      · exact shift_read hΛ hA P.pole 1 hζ hr h

end IGBlueprint.Lib.N78_Mwc
