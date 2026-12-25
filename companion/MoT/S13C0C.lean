import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N79_1RingUnique
import MoT.S13C0Def

/-!
# 13.C0: existence of the list
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint

namespace MoT.S13C0

variable {γ : ℝ} {K : Region} {V : Window} {n : ℕ} {A : (Fin n → Curve) → Side → Curve} {r : RawChain (Dec V n)}

theorem isClosed_trace (c : Curve) : IsClosed c.trace := Lib.N9_8.isClosed_trace c

/-- An open set of the sphere has countably many components. -/
theorem countable_comps {O : Region} (hO : IsOpen O) : {U : Region | IsComp O U}.Countable := by
  have : LocallyConnectedSpace Sph := inferInstance
  have : TopologicalSpace.SeparableSpace Sph :=
    ⟨range (fun q : ℕ => pt (TopologicalSpace.denseSeq ℂ q)), countable_range _, by
      have h1 : DenseRange (pt ∘ TopologicalSpace.denseSeq ℂ) :=
        (OnePoint.denseRange_coe (X := ℂ)).comp (TopologicalSpace.denseRange_denseSeq ℂ) OnePoint.continuous_coe
      exact h1⟩
  have h : {U : Region | IsComp O U}.PairwiseDisjoint id := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm
  refine h.countable_of_isOpen (fun U hU => ?_) ?_
  · obtain ⟨z, -, rfl⟩ := hU; exact hO.connectedComponentIn
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨z, mem_connectedComponentIn hz⟩

/-- The pieces: a bead and a domain in it. -/
def Entry (K : Region) (A : (Fin n → Curve) → Side → Curve) (r : RawChain (Dec V n)) : Set (ℕ × Region) :=
  {q | ∃ l h c p, r q.1 = some (l, h, c) ∧ IsPiece K (A c) p ∧ p.U = q.2}

theorem countable_entry (hK : IsOpen K) : (Entry K A r).Countable := by
  have h : ∀ i : ℕ, {U : Region | (i, U) ∈ Entry K A r}.Countable := fun i => by
    rcases hi : r i with _ | ⟨l, h, c⟩
    · refine countable_empty.mono ?_
      rintro U ⟨l, h, c, p, e, -⟩
      simp [hi] at e
    · refine (countable_comps (hK.sdiff ((isClosed_trace (A c .left)).union (isClosed_trace (A c .right))))).mono ?_
      rintro U ⟨l', h', c', p, e, hp, rfl⟩
      obtain ⟨-, -, rfl⟩ : l = l' ∧ h = h' ∧ c = c' := by simpa [hi] using e
      exact hp.1
  refine (countable_iUnion fun i => (h i).image (Prod.mk i)).mono ?_
  rintro ⟨i, U⟩ hq
  exact mem_iUnion.2 ⟨i, U, hq, rfl⟩

/-- **The list exists** if the beads have different labels. -/
theorem exists_list (hK : IsOpen K) (hr : Labelled r) : ∃ d : CutData, d.Of γ K A r := by
  have hq : ∀ q : Entry K A r, ∃ l h c p, r q.1.1 = some (l, h, c) ∧ IsPiece K (A c) p ∧ p.U = q.1.2 :=
    fun q => q.2
  choose l h c p h1 h2 h3 using hq
  have : Countable (Entry K A r) := (countable_entry hK).to_subtype
  obtain ⟨f, hf⟩ := exists_injective_nat (Entry K A r)
  -- the order "first the bead, then the wall", realized by real labels
  let key : Entry K A r → ℝ ×ₗ ℝ := fun q => toLex (l q, (p q).a .left)
  have : Countable (range key) := (countable_range key).to_subtype
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense (range key) ℝ
  let L : Entry K A r → ℝ := fun q => e ⟨key q, mem_range_self q⟩
  have hL : ∀ q q', L q < L q' ↔ l q < l q' ∨ (q.1.1 = q'.1.1 ∧ (p q).a .left < (p q').a .left) := by
    intro q q'
    have e1 : L q < L q' ↔ key q < key q' := e.lt_iff_lt
    rw [e1, Prod.Lex.toLex_lt_toLex]
    refine or_congr Iff.rfl (and_congr_left fun _ => ⟨fun hl => ?_, fun hi => ?_⟩)
    · refine hr _ _ (by simp [h1]) (by simp [h1]) ?_
      simpa [lab, h1] using hl
    · have := (h1 q).symm.trans ((congrArg r hi).trans (h1 q'))
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact this.1
  let g : ℕ → Option (Entry K A r) := Function.partialInv f
  have hg : ∀ q m, g m = some q ↔ f q = m := hf.isPartialInv
  let d : CutData :=
    { idx := fun m => (g m).elim 0 fun q => q.1.1
      piece := fun m => (g m).elim default p
      out := fun m => (g m).map fun q => (L q, chg γ hWin (localCoord (p q).F) (h q)) }
  have occ : ∀ m, (d.out m).isSome → ∃ q, g m = some q ∧ d.idx m = q.1.1 ∧ d.piece m = p q ∧
      lab d.out m = L q := by
    intro m hm
    obtain ⟨q, hq⟩ : ∃ q, g m = some q := by
      rw [← Option.isSome_iff_exists]; simpa [d] using hm
    exact ⟨q, hq, by simp [d, hq], by simp [d, hq], by simp [d, hq, lab]⟩
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro m l' g' hm
    obtain ⟨q, hq, e1, e2, -⟩ := occ m (by simp [hm])
    refine ⟨l q, h q, c q, e1 ▸ h1 q, e2 ▸ h2 q, ?_⟩
    have : d.out m = some (L q, chg γ hWin (localCoord (p q).F) (h q)) := by simp [d, hq]
    rw [hm] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    rw [this.2, e2]
  · intro m m' hm hm' hi hU
    obtain ⟨q, hq, e1, e2, -⟩ := occ m hm
    obtain ⟨q', hq', e1', e2', -⟩ := occ m' hm'
    have : q = q' := Subtype.ext (Prod.ext (e1.symm.trans (hi.trans e1'))
      ((h3 q).symm.trans ((e2 ▸ e2' ▸ hU : (p q).U = (p q').U).trans (h3 q'))))
    rw [← (hg _ _).1 hq, ← (hg _ _).1 hq', this]
  · intro i l' h' c' hi p' hp'
    let q : Entry K A r := ⟨(i, p'.U), l', h', c', p', hi, hp', rfl⟩
    have hq : g (f q) = some q := (hg _ _).2 rfl
    exact ⟨f q, by simp [d, hq], by simp [d, hq, q], by simp [d, hq, h3 q, q]⟩
  · intro m m' hm hm'
    obtain ⟨q, hq, e1, e2, e3⟩ := occ m hm
    obtain ⟨q', hq', e1', e2', e3'⟩ := occ m' hm'
    rw [e1, e1', e2, e2', e3, e3', hL]
    simp [lab, h1]

end MoT.S13C0
