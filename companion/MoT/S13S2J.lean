import IGBlueprint.Lib.N14_2Slit
import MoT.S13S2H

/-!
# 13.S2, part J: one side of one ray

`side_law`: a chain of law `ρ` with a fan in each bead, the ray `j`, a ray `j'` on its side `s`, and the sectors `i₀`, `i₁` in which the ray `j'` cuts the
side `s` of the ray `j`. The clause of 13.S1 is the hypothesis `hS1`. The outer data `A` are any function of the chain with the ray `j` alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13S2

open MoT.Anc MoT.Sk13 MoT.S13F
open MoT.S15O1 (measurable_attach)

variable {γ : ℝ} {s : Side} {n : ℕ} {j j' : Fin n}

/-- The chain of the pieces on the side `s` of the ray `j`, each with the piece of the ray `j'`; the empty places take the curves `η`. -/
def innerList (γ : ℝ) (s : Side) (q : ℕ → Curve → Pocket) (G : Curve → Curve → (ℕ → Curve) → ℕ → Curve) (j j' : Fin n)
    (p : RawChain (Dec hWin n) × (ℕ → ℕ → Curve)) : RawChain (Dec hWin 1) :=
  attach (listOut γ s q (keep j p.1), fun m _ => G (curveAt p.1 (Nat.unpair m).1 j) (curveAt p.1 (Nat.unpair m).1 j') (p.2 (Nat.unpair m).1) (Nat.unpair m).2)

theorem keep_attach (h : RawChain HField) (c : ℕ → Fin n → Curve) : keep j (attach (h, c)) = attach (h, fun i (_ : Fin 1) => c i j) := by
  funext i
  show ((h i).map _).map _ = (h i).map _
  cases h i <;> rfl

theorem curveAt_keep (r : RawChain (Dec hWin n)) (i : ℕ) : curveAt (keep j r) i 0 = curveAt r i j := by
  show (((r i).map _).map _).getD _ = ((r i).map _).getD _
  cases r i <;> rfl

theorem isSome_keep (r : RawChain (Dec hWin n)) (i : ℕ) : (keep j r i).isSome = (r i).isSome := by simp [keep, RawChain.map]

theorem forget_keep (r : RawChain (Dec hWin n)) : forget (keep j r) = forget r := by
  funext i
  show ((r i).map _).map _ = (r i).map _
  cases r i <;> rfl

theorem measurable_keep (j : Fin n) : Measurable (keep j) :=
  RawChain.measurable_map (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => (measurable_pi_apply j).comp measurable_snd))

variable {q : ℕ → Curve → Pocket} {G : Curve → Curve → (ℕ → Curve) → ℕ → Curve}

theorem measurable_innerList (hq : ∀ k, Measurable (q k)) (hG : Measurable fun p : Curve × Curve × (ℕ → Curve) => G p.1 p.2.1 p.2.2) :
    Measurable (innerList γ s q G j j') := by
  refine measurable_attach.comp (((measurable_listOut hq γ).comp ((measurable_keep j).comp measurable_fst)).prodMk ?_)
  refine measurable_pi_iff.2 fun m => measurable_pi_iff.2 fun _ => ?_
  have h1 : Measurable fun p : RawChain (Dec hWin n) × (ℕ → ℕ → Curve) =>
      (curveAt p.1 (Nat.unpair m).1 j, curveAt p.1 (Nat.unpair m).1 j', p.2 (Nat.unpair m).1) :=
    ((measurable_curveAt _ j).comp measurable_fst).prodMk (((measurable_curveAt _ j').comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd))
  exact (measurable_pi_apply (Nat.unpair m).2).comp (hG.comp h1)

/-- On fields with curves in all beads. -/
theorem innerList_attach (h : RawChain HField) (c : ℕ → Fin n → Curve) (η : ℕ → ℕ → Curve) :
    innerList γ s q G j j' (attach (h, c), η) = attach (listOut γ s q (attach (h, fun i (_ : Fin 1) => c i j)),
      fun m _ => G (c (Nat.unpair m).1 j) (c (Nat.unpair m).1 j') (η (Nat.unpair m).1) (Nat.unpair m).2) := by
  unfold innerList
  rw [keep_attach]
  funext m
  show (listOut γ s q _ m).map _ = (listOut γ s q _ m).map _
  by_cases ho : occ s q (attach (h, fun i (_ : Fin 1) => c i j)) m
  · have h1 : (h (Nat.unpair m).1).isSome := by simpa [attach] using ho.1
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h1
    have h2 : ∀ i, curveAt (attach (h, c)) (Nat.unpair m).1 i = c (Nat.unpair m).1 i := fun i => by simp [curveAt, attach, hx]
    simp only [h2]
  · have : listOut γ s q (attach (h, fun i (_ : Fin 1) => c i j)) m = none := by
      rw [← Option.not_isSome_iff_eq_none, occ_iff]; exact ho
    rw [this]; rfl

/-- **The pieces cut by the ray `j'` are the inner chain of 13.S1.** -/
theorem inner_eq {r : RawChain (Dec hWin n)} {η : ℕ → ℕ → Curve} (hG : ∀ c u, (∀ p : Pocket, p.ofChord c → p.side = s → p.follows u) →
    ∀ η k, c ∈ slot s q k → G c u η k = (q k c).branch u) (hf : ∀ i l h c, r i = some (l, h, c) → ∀ p : Pocket, p.ofChord (c j) → p.side = s →
      p.follows (c j')) {e : CutData} (he : e.out = listOut γ s q (keep j r)) (hi : e.idx = fun m => (Nat.unpair m).1)
    (hF : ∀ m, (e.out m).isSome → (e.piece m).F = (q (Nat.unpair m).2 (curveAt (keep j r) (Nat.unpair m).1 0)).chart) :
    inner e r j' = innerList γ s q G j j' (r, η) := by
  funext m
  show (e.out m).map _ = (listOut γ s q (keep j r) m).map _
  by_cases ho : occ s q (keep j r) m
  · have h1 : (r (Nat.unpair m).1).isSome := by rw [← isSome_keep (j := j)]; exact ho.1
    obtain ⟨⟨l, h, c⟩, hx⟩ := Option.isSome_iff_exists.1 h1
    have h2 : ∀ i, curveAt r (Nat.unpair m).1 i = c i := fun i => by simp [curveAt, hx]
    have h3 := ho.2
    rw [curveAt_keep, h2] at h3
    have h4 := hF m (by rw [he]; exact occ_iff.2 ho)
    rw [curveAt_keep, h2] at h4
    have h5 : Piece.branch (e.piece m) (curveAt r (e.idx m) j') =
        G (curveAt r (Nat.unpair m).1 j) (curveAt r (Nat.unpair m).1 j') (η (Nat.unpair m).1) (Nat.unpair m).2 := by
      rw [hi]
      simp only [h2]
      rw [hG _ _ (hf _ l h c hx) _ _ h3]
      unfold Piece.branch
      rw [h4]; rfl
    rw [he, h5]
  · have : listOut γ s q (keep j r) m = none := by
      rw [← Option.not_isSome_iff_eq_none, occ_iff]; exact ho
    rw [he, this]; rfl

theorem forget_innerList (p : RawChain (Dec hWin n) × (ℕ → ℕ → Curve)) : forget (innerList γ s q G j j' p) = listOut γ s q (keep j p.1) := forget_attach _

end MoT.S13S2
