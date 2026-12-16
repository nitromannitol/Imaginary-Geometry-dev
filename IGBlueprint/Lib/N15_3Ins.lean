import IGBlueprint.Lib.N6_3Init

/-!
# Node 15.3, step B1: zero-weight marks do not change the chord

* `chordal_del`: if the marks of `w` sit inside the marks of `w'` along order embeddings with
  the same positions and weights, and every other mark of `w'` has weight `0`, then
  `chordal k w' = chordal k w` (Leo's deletion `IsIntegratedSLEEvolution.compEmb`, then the
  uniqueness of the chordal law of node 2.1 through `N6_3.chordal_drop`).
* `insR w n z`: the word with a passive mark `(z, 0)` put at position `n` of the right side.
  `chordal_insR`: it has the chord of `w`. `cum_insR`: it has the cumulatives of `w`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N15_3

open IGBlueprint

/-- **B1, general form.** Deleting zero-weight marks along order embeddings does not change the
chord. -/
theorem chordal_del {k : ℝ} (hk : 0 < k) {w w' : Word} (hw : w.ordered) (hw' : w'.ordered)
    (eL : Fin w.left.length ↪o Fin w'.left.length) (eR : Fin w.right.length ↪o Fin w'.right.length)
    (hxL : ∀ i, w'.xL (eL i) = w.xL i) (hxR : ∀ i, w'.xR (eR i) = w.xR i)
    (hρL : ∀ i, w'.ρL (eL i) = w.ρL i) (hρR : ∀ i, w'.ρR (eR i) = w.ρR i)
    (hL : ∀ i, i ∉ Set.range eL → w'.ρL i = 0) (hR : ∀ i, i ∉ Set.range eR → w'.ρR i = 0) :
    chordal k w' = chordal k w := by
  have hS : IsStageLaw k w' (stageLaw k w') :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw')
  obtain ⟨e, X, hRn, -⟩ := hS
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hRn
  have := hE.1
  have hd := N1_1.evo_congr (xL' := w.xL) (xR' := w.xR) (ρL' := w.ρL) (ρR' := w.ρR)
    (funext hxL) (funext hxR) (funext hρL) (funext hρR) (hE.2.compEmb eL eR hL hR)
  rw [N6_3.chordal_eq_raw hk hw' ⟨hXm, ⟨F, B, hE⟩, hae⟩,
    N6_3.chordal_drop hk hw hd hXm (hae.mono fun ω h => h.2)]

/-! ### A passive mark on the right side -/

/-- The word with a passive mark `(z, 0)` at position `n` of the right side. -/
def insR (w : Word) (n : ℕ) (z : ℝ) : Word := ⟨w.left, w.right.insertIdx n (z, 0)⟩

/-- The index map skipping `n`. -/
def skip {m m' : ℕ} (n : ℕ) (h : m + 1 = m') : Fin m ↪o Fin m' :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨if (i : ℕ) < n then i else i + 1, by have := i.2; split_ifs <;> omega⟩)
    (fun i j hij => by
      have h' : (i : ℕ) < j := hij
      exact Fin.mk_lt_mk.2 (by split_ifs <;> omega))

theorem skip_val {m m' : ℕ} (n : ℕ) (h : m + 1 = m') (i : Fin m) :
    ((skip n h i : Fin m') : ℕ) = if (i : ℕ) < n then (i : ℕ) else (i : ℕ) + 1 := rfl

theorem len_insR {w : Word} {n : ℕ} (hn : n ≤ w.right.length) (z : ℝ) :
    w.right.length + 1 = (insR w n z).right.length :=
  (List.length_insertIdx_of_le_length hn _).symm

theorem ins_get {α : Type} (l : List α) (x : α) {n : ℕ} (hn : n ≤ l.length) (i : ℕ)
    (hi : i < l.length) (h : (if i < n then i else i + 1) < (l.insertIdx n x).length) :
    (l.insertIdx n x)[if i < n then i else i + 1]'h = l[i] := by
  by_cases hin : i < n
  · simp only [hin, if_true]
    exact List.getElem_insertIdx_of_lt hin _
  · simp only [hin, if_false]
    rw [List.getElem_insertIdx_of_gt (by omega)]
    rfl

theorem get_skip {w : Word} {n : ℕ} (hn : n ≤ w.right.length) (z : ℝ)
    (i : Fin w.right.length) :
    (insR w n z).right.get (skip n (len_insR hn z) i) = w.right.get i :=
  ins_get w.right (z, 0) hn i i.2 _

theorem get_insR_self {w : Word} {n : ℕ} (hn : n ≤ w.right.length) (z : ℝ) :
    (insR w n z).right.get ⟨n, by rw [← len_insR hn]; omega⟩ = (z, 0) :=
  List.getElem_insertIdx_self _

theorem range_skip {w : Word} {n : ℕ} (hn : n ≤ w.right.length) (z : ℝ)
    (j : Fin (insR w n z).right.length) (hj : j ∉ Set.range (skip n (len_insR hn z))) :
    (j : ℕ) = n := by
  by_contra hne
  have hlen := len_insR hn z
  have hjl := j.2
  apply hj
  by_cases hjn : (j : ℕ) < n
  · refine ⟨⟨j, by omega⟩, Fin.ext ?_⟩
    simp [skip_val, hjn]
  · refine ⟨⟨(j : ℕ) - 1, by omega⟩, Fin.ext ?_⟩
    have : ¬ ((j : ℕ) - 1 < n) := by omega
    simp only [skip_val, this, if_false]
    omega

theorem get_insR {w : Word} {n : ℕ} (hn : n ≤ w.right.length) (z : ℝ)
    (j : Fin (insR w n z).right.length) :
    (insR w n z).right.get j = (z, 0) ∨ ∃ i, skip n (len_insR hn z) i = j := by
  by_cases hj : j ∈ Set.range (skip n (len_insR hn z))
  · exact Or.inr hj
  · left
    have h := range_skip hn z j hj
    have : j = ⟨n, by rw [← len_insR hn]; omega⟩ := Fin.ext h
    rw [this, get_insR_self hn]

/-- The inserted word is ordered when the mark sits between its neighbours. -/
theorem ordered_insR {w : Word} (hw : w.ordered) {n : ℕ} (hn : n ≤ w.right.length) {z : ℝ}
    (hz : 0 ≤ z) (hlo : ∀ i : Fin w.right.length, (i : ℕ) < n → w.xR i ≤ z)
    (hhi : ∀ i : Fin w.right.length, n ≤ (i : ℕ) → z ≤ w.xR i) : (insR w n z).ordered := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hlen := len_insR hn z
  have hx : ∀ j : Fin (insR w n z).right.length, (insR w n z).xR j =
      if h : (j : ℕ) < n then w.xR ⟨j, by omega⟩
      else if h' : (j : ℕ) = n then z else w.xR ⟨(j : ℕ) - 1, by have := j.2; omega⟩ := by
    intro j
    have h := List.getElem_insertIdx (l := w.right) (x := ((z : ℝ), (0 : ℝ))) (i := n)
      (j := (j : ℕ)) j.2
    show ((w.right.insertIdx n (z, 0))[(j : ℕ)]'j.2).1 = _
    rw [h]
    split_ifs <;> rfl
  refine ⟨h1, h2, ?_, ?_⟩
  · intro a b hab
    have hab' : (a : ℕ) ≤ b := hab
    have ha := a.2
    have hb := b.2
    rw [hx a, hx b]
    split_ifs with c1 c2 c3 c4 c5 c6 c7 c8 <;>
      first
      | exact le_rfl
      | exact h3 (Fin.mk_le_mk.2 (by omega))
      | exact hlo _ (by simp only; omega)
      | exact hhi _ (by simp only; omega)
      | exact (hlo _ (by simp only; omega)).trans (hhi _ (by simp only; omega))
      | omega
  · intro j
    rw [hx j]
    split_ifs
    · exact h4 _
    · exact hz
    · exact h4 _

theorem cum_insR (w : Word) {n : ℕ} (hn : n ≤ w.right.length) (z : ℝ) (s : Side) (r : ℝ) :
    (insR w n z).cum s r = w.cum s r := by
  cases s with
  | left => rfl
  | right =>
    rw [N6_3.cum_eq', N6_3.cum_eq']
    have hp := List.perm_insertIdx (z, (0 : ℝ)) w.right hn
    show ((w.right.insertIdx n (z, 0)).map _).sum = (w.right.map _).sum
    rw [(hp.map _).sum_eq]
    simp

/-- **B1 on the right side.** A passive mark does not change the chord. -/
theorem chordal_insR {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {n : ℕ}
    (hn : n ≤ w.right.length) {z : ℝ} (hz : 0 ≤ z)
    (hlo : ∀ i : Fin w.right.length, (i : ℕ) < n → w.xR i ≤ z)
    (hhi : ∀ i : Fin w.right.length, n ≤ (i : ℕ) → z ≤ w.xR i) :
    chordal k (insR w n z) = chordal k w := by
  have hlen := len_insR hn z
  refine chordal_del hk hw (ordered_insR hw hn hz hlo hhi) (OrderIso.refl _).toOrderEmbedding
    (skip n hlen) (fun i => rfl) (fun i => ?_) (fun i => rfl) (fun i => ?_) ?_ ?_
  · show ((insR w n z).right.get _).1 = (w.right.get i).1
    rw [get_skip hn]
  · show ((insR w n z).right.get _).2 = (w.right.get i).2
    rw [get_skip hn]
  · intro i hi
    exact absurd ⟨i, rfl⟩ hi
  · intro j hj
    have h := range_skip hn z j hj
    have : j = ⟨n, by rw [← hlen]; omega⟩ := Fin.ext h
    show ((insR w n z).right.get j).2 = 0
    rw [this, get_insR_self hn]

/-! ### A passive mark on the left side -/

/-- The word with a passive mark `(z, 0)` at position `n` of the left side. -/
def insL (w : Word) (n : ℕ) (z : ℝ) : Word := ⟨w.left.insertIdx n (z, 0), w.right⟩

theorem len_insL {w : Word} {n : ℕ} (hn : n ≤ w.left.length) (z : ℝ) :
    w.left.length + 1 = (insL w n z).left.length :=
  (List.length_insertIdx_of_le_length hn _).symm

theorem get_skipL {w : Word} {n : ℕ} (hn : n ≤ w.left.length) (z : ℝ) (i : Fin w.left.length) :
    (insL w n z).left.get (skip n (len_insL hn z) i) = w.left.get i :=
  ins_get w.left (z, 0) hn i i.2 _

theorem get_insL_self {w : Word} {n : ℕ} (hn : n ≤ w.left.length) (z : ℝ) :
    (insL w n z).left.get ⟨n, by rw [← len_insL hn]; omega⟩ = (z, 0) :=
  List.getElem_insertIdx_self _

theorem range_skipL {w : Word} {n : ℕ} (hn : n ≤ w.left.length) (z : ℝ)
    (j : Fin (insL w n z).left.length) (hj : j ∉ Set.range (skip n (len_insL hn z))) :
    (j : ℕ) = n := by
  by_contra hne
  have hlen := len_insL hn z
  have hjl := j.2
  apply hj
  by_cases hjn : (j : ℕ) < n
  · refine ⟨⟨j, by omega⟩, Fin.ext ?_⟩
    simp [skip_val, hjn]
  · refine ⟨⟨(j : ℕ) - 1, by omega⟩, Fin.ext ?_⟩
    have : ¬ ((j : ℕ) - 1 < n) := by omega
    simp only [skip_val, this, if_false]
    omega

theorem ordered_insL {w : Word} (hw : w.ordered) {n : ℕ} (hn : n ≤ w.left.length) {z : ℝ}
    (hz : z ≤ 0) (hlo : ∀ i : Fin w.left.length, (i : ℕ) < n → z ≤ w.xL i)
    (hhi : ∀ i : Fin w.left.length, n ≤ (i : ℕ) → w.xL i ≤ z) : (insL w n z).ordered := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hlen := len_insL hn z
  have hx : ∀ j : Fin (insL w n z).left.length, (insL w n z).xL j =
      if h : (j : ℕ) < n then w.xL ⟨j, by omega⟩
      else if h' : (j : ℕ) = n then z else w.xL ⟨(j : ℕ) - 1, by have := j.2; omega⟩ := by
    intro j
    have h := List.getElem_insertIdx (l := w.left) (x := ((z : ℝ), (0 : ℝ))) (i := n)
      (j := (j : ℕ)) j.2
    show ((w.left.insertIdx n (z, 0))[(j : ℕ)]'j.2).1 = _
    rw [h]
    split_ifs <;> rfl
  refine ⟨?_, ?_, h3, h4⟩
  · intro a b hab
    have hab' : (a : ℕ) ≤ b := hab
    have ha := a.2
    have hb := b.2
    rw [hx a, hx b]
    split_ifs with c1 c2 c3 c4 c5 c6 c7 c8 <;>
      first
      | exact le_rfl
      | exact h1 (Fin.mk_le_mk.2 (by omega))
      | exact hlo _ (by simp only; omega)
      | exact hhi _ (by simp only; omega)
      | exact (hhi _ (by simp only; omega)).trans (hlo _ (by simp only; omega))
      | omega
  · intro j
    rw [hx j]
    split_ifs
    · exact h2 _
    · exact hz
    · exact h2 _

theorem cum_insL (w : Word) {n : ℕ} (hn : n ≤ w.left.length) (z : ℝ) (s : Side) (r : ℝ) :
    (insL w n z).cum s r = w.cum s r := by
  cases s with
  | right => rfl
  | left =>
    rw [N6_3.cum_eq', N6_3.cum_eq']
    have hp := List.perm_insertIdx (z, (0 : ℝ)) w.left hn
    show ((w.left.insertIdx n (z, 0)).map _).sum = (w.left.map _).sum
    rw [(hp.map _).sum_eq]
    simp

/-- **B1 on the left side.** -/
theorem chordal_insL {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {n : ℕ}
    (hn : n ≤ w.left.length) {z : ℝ} (hz : z ≤ 0)
    (hlo : ∀ i : Fin w.left.length, (i : ℕ) < n → z ≤ w.xL i)
    (hhi : ∀ i : Fin w.left.length, n ≤ (i : ℕ) → w.xL i ≤ z) :
    chordal k (insL w n z) = chordal k w := by
  have hlen := len_insL hn z
  refine chordal_del hk hw (ordered_insL hw hn hz hlo hhi) (skip n hlen)
    (OrderIso.refl _).toOrderEmbedding (fun i => ?_) (fun i => rfl) (fun i => ?_) (fun i => rfl)
    ?_ ?_
  · show ((insL w n z).left.get _).1 = (w.left.get i).1
    rw [get_skipL hn]
  · show ((insL w n z).left.get _).2 = (w.left.get i).2
    rw [get_skipL hn]
  · intro j hj
    have h := range_skipL hn z j hj
    have : j = ⟨n, by rw [← hlen]; omega⟩ := Fin.ext h
    show ((insL w n z).left.get j).2 = 0
    rw [this, get_insL_self hn]
  · intro i hi
    exact absurd ⟨i, rfl⟩ hi

end IGBlueprint.Lib.N15_3
