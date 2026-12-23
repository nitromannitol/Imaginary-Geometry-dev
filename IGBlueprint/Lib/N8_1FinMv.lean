import IGBlueprint.Lib.N8_1FinWords
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N7_3FinWall
import IGBlueprint.Walk

/-!
# Node 8.1: words and walls whose marks are moved by an increasing homeomorphism

`mvW T w`: the marks of `w` are moved by `T`. The boundary values, the sites and the word seen from
a new root are transported (`heights_mv`, `atNewRoot_mv`). `wall_mv`: two walls without zero steps
whose values correspond under `T` have corresponding steps.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint InteractingSLE PiecewiseConstantBoundaryData
open IGBlueprint.Lib.N7_3Fin (val_eq prior_eq valid_iff diff_iff)

def mvM (T : ℝ → ℝ) (l : Marks) : Marks := l.map fun m => (T m.1, m.2)

def mvW (T : ℝ → ℝ) (w : Word) : Word := ⟨mvM T w.left, mvM T w.right⟩

theorem mvW_atSide (T : ℝ → ℝ) (w : Word) (s : Side) : (mvW T w).atSide s = mvM T (w.atSide s) := by
  cases s <;> rfl

theorem mvW_snd (T : ℝ → ℝ) (w : Word) (s : Side) :
    ((mvW T w).atSide s).map Prod.snd = (w.atSide s).map Prod.snd := by
  rw [mvW_atSide, mvM, List.map_map]
  rfl

theorem mvW_position {T : ℝ → ℝ} (h0 : T 0 = 0) (w : Word) (s : Side) (i : ℕ) :
    position (mvW T w) s i = T (position w s i) := by
  unfold position
  rw [mvW_atSide, mvM]
  rcases lt_or_ge i (w.atSide s).length with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ h, h0]

theorem mvW_id (w : Word) : mvW (fun x => x) w = w := by
  simp [mvW, mvM]

theorem mvM_mvM (S T : ℝ → ℝ) (l : Marks) : mvM S (mvM T l) = mvM (S ∘ T) l := by
  simp [mvM, List.map_map, Function.comp_def]

/-- A word with the same weights is moved by any map that moves its positions. -/
theorem eq_mvW {T : ℝ → ℝ} {w v : Word}
    (h : ∀ s, (v.atSide s).map Prod.snd = (w.atSide s).map Prod.snd)
    (hp : ∀ s i, i < (w.atSide s).length → position v s i = T (position w s i)) :
    v = mvW T w := by
  have key : ∀ s, v.atSide s = mvM T (w.atSide s) := by
    intro s
    have hl : (v.atSide s).length = (w.atSide s).length := by
      simpa using congrArg List.length (h s)
    refine List.ext_getElem (by simpa [mvM] using hl) fun i h1 h2 => ?_
    have h3 : i < (w.atSide s).length := hl ▸ h1
    have e1 : (v.atSide s)[i].1 = T (w.atSide s)[i].1 := by
      have := hp s i h3
      unfold position at this
      rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h3] at this
    have e2 : (v.atSide s)[i].2 = (w.atSide s)[i].2 := by
      have := List.getElem_of_eq (h s) (i := i) (by simpa using h1)
      simpa using this
    simp only [mvM, List.getElem_map]
    exact Prod.ext e1 e2
  have h1 := key .left
  have h2 := key .right
  obtain ⟨l, r⟩ := v
  exact Word.mk.injEq .. ▸ ⟨h1, h2⟩

section Iso

variable (T : ℝ ≃o ℝ)

theorem lt_zero_iff {T : ℝ ≃o ℝ} (h0 : T 0 = 0) (y : ℝ) : T y < 0 ↔ y < 0 := by
  rw [← h0, T.lt_iff_lt, h0]

theorem heights_mv {T : ℝ ≃o ℝ} (h0 : T 0 = 0) (w : Word) (q y : ℝ) :
    (mvW T w).heights q (T y) = w.heights q y := by
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  simp only [mvW, mvM, List.map_map, lt_zero_iff h0, Function.comp_def, T.lt_iff_lt, T.le_iff_le]

theorem breaks_mv {T : ℝ ≃o ℝ} (h0 : T 0 = 0) (w : Word) :
    (mvW T w).breaks = w.breaks.map T.toEmbedding := by
  ext y
  simp only [Word.breaks, mvW, mvM, Finset.mem_insert, List.mem_toFinset, List.mem_map,
    List.mem_append, Finset.mem_map]
  constructor
  · rintro (rfl | ⟨m, ⟨m', h, rfl⟩ | ⟨m', h, rfl⟩, rfl⟩)
    · exact ⟨0, Or.inl rfl, h0⟩
    · exact ⟨m'.1, Or.inr ⟨m', Or.inl h, rfl⟩, rfl⟩
    · exact ⟨m'.1, Or.inr ⟨m', Or.inr h, rfl⟩, rfl⟩
  · rintro ⟨x, rfl | ⟨m, h | h, rfl⟩, rfl⟩
    · exact Or.inl h0
    · exact Or.inr ⟨_, Or.inl ⟨m, h, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr ⟨m, h, rfl⟩, rfl⟩

theorem map_nhdsLT (x : ℝ) : map T (𝓝[<] x) = 𝓝[<] (T x) := by
  have := T.toHomeomorph.isInducing.map_nhdsWithin_eq (Iio x) x
  rw [show (T.toHomeomorph : ℝ → ℝ) '' Iio x = Iio (T x) from T.image_Iio x] at this
  exact this

theorem map_nhdsGT (x : ℝ) : map T (𝓝[>] x) = 𝓝[>] (T x) := by
  have := T.toHomeomorph.isInducing.map_nhdsWithin_eq (Ioi x) x
  rw [show (T.toHomeomorph : ℝ → ℝ) '' Ioi x = Ioi (T x) from T.image_Ioi x] at this
  exact this

theorem leftLim_mv {T : ℝ ≃o ℝ} {b b' : ℝ → ℝ} (h : ∀ y, b' (T y) = b y) (x : ℝ) :
    leftLim b' (T x) = leftLim b x := by
  unfold leftLim limUnder
  rw [← map_nhdsLT, map_map]
  congr 2
  exact funext h

theorem rightLim_mv {T : ℝ ≃o ℝ} {b b' : ℝ → ℝ} (h : ∀ y, b' (T y) = b y) (x : ℝ) :
    rightLim b' (T x) = rightLim b x := by
  unfold rightLim limUnder
  rw [← map_nhdsGT, map_map]
  congr 2
  exact funext h

theorem jumpSet_mv {T : ℝ ≃o ℝ} {b b' : ℝ → ℝ} (h : ∀ y, b' (T y) = b y) (J : Finset ℝ) :
    jumpSet b' (J.map T.toEmbedding) = (jumpSet b J).map T.toEmbedding := by
  ext y
  simp only [jumpSet, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, by rwa [← leftLim_mv h, ← rightLim_mv h]⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    change leftLim b' (T x) ≠ rightLim b' (T x)
    rwa [leftLim_mv h, rightLim_mv h]

end Iso

/-! ### The word seen from a new root, as lists -/

/-- The mark of a genuine jump at `y`, seen from `x`. -/
def jmark (k : ℝ) (b : ℝ → ℝ) (x y : ℝ) : ℝ × ℝ :=
  (y - x, (rightLim b y - leftLim b y) / sleLambda k)

theorem word_right (b : Steps) (k x : ℝ) : (b.word k x 0).right =
    (0, (rightLim b.value x + 0 * QuantumZipper.chiC k) / sleLambda k - 1) ::
      ((jumpSet b.value b.changes).filter (x < ·)).sort.map (jmark k b.value x) := by
  show List.ofFn _ = _
  refine List.ext_getElem (by simp [flowLineNR]) fun i h1 h2 => ?_
  rw [List.getElem_ofFn]
  rcases i with _ | i
  · rfl
  · simp only [List.getElem_cons_succ, List.getElem_map]
    rfl

theorem word_left (b : Steps) (k x : ℝ) : (b.word k x 0).left =
    (0, -(leftLim b.value x + 0 * QuantumZipper.chiC k) / sleLambda k - 1) ::
      (((jumpSet b.value b.changes).filter (· < x)).sort.map (jmark k b.value x)).reverse := by
  show List.ofFn _ = _
  refine List.ext_getElem (by simp [flowLineNL]) fun i h1 h2 => ?_
  rw [List.getElem_ofFn]
  rcases i with _ | i
  · rfl
  · simp only [List.getElem_cons_succ, List.getElem_reverse, List.getElem_map, List.length_map]
    have hi : i < ((jumpSet b.value b.changes).filter (· < x)).card := by
      simpa [flowLineNL] using h1
    have e : ((Fin.rev (⟨i, hi⟩ : Fin ((jumpSet b.value b.changes).filter (· < x)).card) :
        Fin _) : ℕ) = ((jumpSet b.value b.changes).filter (· < x)).sort.length - 1 - i := by
      rw [Fin.val_rev, Finset.length_sort]
      show _ - (i + 1) = _
      omega
    have e2 : ((jumpSet b.value b.changes).filter (· < x)).orderEmbOfFin rfl (Fin.rev ⟨i, hi⟩) =
        ((jumpSet b.value b.changes).filter (· < x)).sort[
          ((jumpSet b.value b.changes).filter (· < x)).sort.length - 1 - i]'(by
            rw [Finset.length_sort]; omega) := by
      rw [Finset.orderEmbOfFin_apply]
      have hg : ∀ (L : List ℝ) (m n : ℕ) (_ : m = n) (hm : m < L.length) (hn : n < L.length),
          L[m] = L[n] := by
        rintro L m n rfl hm hn; rfl
      exact hg _ _ _ e _ _
    show (_, _) = jmark k b.value x _
    rw [← e2]
    rfl

/-- **The word seen from a new root is transported.** -/
theorem atNewRoot_mv {T : ℝ ≃o ℝ} (h0 : T 0 = 0) (w : Word) (k x : ℝ) :
    (mvW T w).atNewRoot k (T x) = mvW (fun y => T (y + x) - T x) (w.atNewRoot k x) := by
  have hb : ∀ y, (mvW T w).heights k (T y) = w.heights k y := heights_mv h0 w k
  have hJ := jumpSet_mv hb w.breaks
  rw [← breaks_mv h0] at hJ
  have hm : ∀ y, jmark k ((mvW T w).heights k) (T x) (T y) =
      ((fun y => T (y + x) - T x) (jmark k (w.heights k) x y).1,
        (jmark k (w.heights k) x y).2) := fun y => by
    simp only [jmark, sub_add_cancel, leftLim_mv hb, rightLim_mv hb]
  have hsort : ∀ S : Finset ℝ, (S.map T.toEmbedding).sort.map
      (jmark k ((mvW T w).heights k) (T x)) =
      mvM (fun y => T (y + x) - T x) (S.sort.map (jmark k (w.heights k) x)) := fun S => by
    rw [← (T.strictMono.strictMonoOn _).map_finsetSort (f := T.toEmbedding), mvM,
      List.map_map, List.map_map]
    exact List.map_congr_left fun y _ => hm y
  have hz : (0 : ℝ) = T (0 + x) - T x := by rw [zero_add, sub_self]
  have h1 : ((jumpSet ((mvW T w).heights k) (mvW T w).breaks).filter (T x < ·)) =
      ((jumpSet (w.heights k) w.breaks).filter (x < ·)).map T.toEmbedding := by
    rw [hJ, Finset.filter_map]
    congr 1
    refine Finset.filter_congr fun y _ => ?_
    exact T.lt_iff_lt
  have h2 : ((jumpSet ((mvW T w).heights k) (mvW T w).breaks).filter (· < T x)) =
      ((jumpSet (w.heights k) w.breaks).filter (· < x)).map T.toEmbedding := by
    rw [hJ, Finset.filter_map]
    congr 1
    refine Finset.filter_congr fun y _ => ?_
    exact T.lt_iff_lt
  have hl : ((mvW T w).atNewRoot k (T x)).left =
      mvM (fun y => T (y + x) - T x) (w.atNewRoot k x).left := by
    unfold Word.atNewRoot
    rw [word_left, word_left, h2, hsort, leftLim_mv hb]
    simp only [mvM, List.map_cons, List.map_reverse, ← hz]
  have hr : ((mvW T w).atNewRoot k (T x)).right =
      mvM (fun y => T (y + x) - T x) (w.atNewRoot k x).right := by
    unfold Word.atNewRoot
    rw [word_right, word_right, h1, hsort, rightLim_mv hb]
    simp only [mvM, List.map_cons, ← hz]
  calc (mvW T w).atNewRoot k (T x) = ⟨((mvW T w).atNewRoot k (T x)).left,
        ((mvW T w).atNewRoot k (T x)).right⟩ := rfl
    _ = _ := by rw [hl, hr]; rfl

end IGBlueprint.Lib.N8_1Fin
