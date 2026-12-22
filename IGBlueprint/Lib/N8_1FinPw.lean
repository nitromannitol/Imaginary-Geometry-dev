import IGBlueprint.Lib.N8_1FinWall
import IGBlueprint.Lib.N8_1FinTv
import IGBlueprint.Lib.N61_1B

/-!
# Node 8.1: the words of a pass along moving walls

`Mov.word`: if the walls `v n` move to `u`, the words of the passes along `v n` are moved from the
word of the pass along `u` by increasing homeomorphisms tending to the identity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (val_eq prior_eq valid_iff change_steps sign_ne)

/-- Increasing homeomorphisms that fix the origin and tend to the identity. -/
def Near (T : ℕ → ℝ ≃o ℝ) : Prop :=
  (∀ x, Tendsto (fun n => T n x) atTop (𝓝 x)) ∧ ∀ᶠ n in atTop, T n 0 = 0

theorem Mov.word {u : Wall} {v : ℕ → Wall} (h : Mov u v) (k : ℝ) (s : Side) :
    ∃ T : ℕ → ℝ ≃o ℝ, Near T ∧ ∀ᶠ n in atTop, passWord k s (v n) = mvW (T n) (passWord k s u) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv := (valid_iff u).1 h1
  let p : Option (Fin u.steps.length) → ℝ := fun i =>
    i.elim 0 fun i => s.sign * (u.steps.getD i (0, 0)).1
  let q : ℕ → Option (Fin u.steps.length) → ℝ := fun n i =>
    i.elim 0 fun i => s.sign * ((v n).steps.getD i (0, 0)).1
  have hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (p i)) := by
    rintro (_ | i)
    · exact tendsto_const_nhds
    · exact (h3 i).const_mul _
  have hpos : ∀ i : Fin u.steps.length, 0 < (u.steps.getD i (0, 0)).1 := fun i => by
    rw [List.getD_eq_getElem _ _ i.2]
    exact hv.2 _ (List.getElem_mem _)
  have hinj : ∀ i j, p i = p j → i = j := by
    rintro (_ | i) (_ | j) hij
    · rfl
    · exact absurd hij.symm (mul_ne_zero (sign_ne s) (hpos j).ne')
    · exact absurd hij (mul_ne_zero (sign_ne s) (hpos i).ne')
    · have h4 := mul_left_cancel₀ (sign_ne s) hij
      rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at h4
      by_contra hne
      have hne' : i ≠ j := fun e => hne (by rw [e])
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · exact (List.pairwise_iff_getElem.1 hv.1 i j i.2 j.2 hlt).ne h4
      · exact (List.pairwise_iff_getElem.1 hv.1 j i j.2 i.2 hlt).ne h4.symm
  obtain ⟨T, hT, hTq⟩ := exists_iso hq fun i j hij => by rw [hinj i j hij]; simp
  refine ⟨T, ⟨hT, hTq.mono fun n hn => hn none⟩, ?_⟩
  filter_upwards [h2, hTq] with n hn hTn
  have h0 : T n 0 = 0 := hTn none
  have hl : (v n).steps.length = u.steps.length := by
    simpa using congrArg List.length hn.2.2
  have hs : (v n).steps.map (fun x => (s.sign * x.1, x.2)) =
      mvM (T n) (u.steps.map fun x => (s.sign * x.1, x.2)) := by
    refine List.ext_getElem (by simpa [mvM] using hl) fun i h4 h5 => ?_
    have h6 : i < u.steps.length := by simpa [mvM] using h5
    have h7 : i < (v n).steps.length := hl ▸ h6
    have h8 := hTn (some ⟨i, h6⟩)
    simp only [p, q, Option.elim, List.getD_eq_getElem _ _ h6, List.getD_eq_getElem _ _ h7] at h8
    have h9 : ((v n).steps[i]).2 = (u.steps[i]).2 := by
      have := List.getElem_of_eq hn.2.2 (i := i) (by simpa using h7)
      simpa using this
    simp only [mvM, List.getElem_map]
    exact Prod.ext h8.symm h9
  unfold passWord
  rw [change_steps h1, change_steps hn.1]
  simp only [Wall.marks, hs, hn.2.1]
  cases s <;> simp [Side.select, mvW, mvM, h0]

theorem Near.comp {T : ℕ → ℝ ≃o ℝ} (h : Near T) {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) :
    Near (T ∘ ns) := ⟨fun x => (h.1 x).comp hn, hn.eventually h.2⟩

/-- The motion seen from a moving root. -/
def seen0 (T : ℝ ≃o ℝ) (x : ℝ) : ℝ ≃o ℝ :=
  ((OrderIso.addRight x).trans T).trans (OrderIso.addRight (-T x))

theorem seen0_apply (T : ℝ ≃o ℝ) (x y : ℝ) : seen0 T x y = T (y + x) - T x := by
  simp [seen0, sub_eq_add_neg]

theorem Near.seen {T : ℕ → ℝ ≃o ℝ} (h : Near T) (x : ℝ) : Near fun n => seen0 (T n) x := by
  refine ⟨fun y => ?_, Eventually.of_forall fun n => by simp [seen0_apply]⟩
  simp only [seen0_apply]
  have := (h.1 (y + x)).sub (h.1 x)
  rwa [add_sub_cancel_right] at this

theorem atNewRoot_seen {T : ℝ ≃o ℝ} (h0 : T 0 = 0) (w : Word) (k x : ℝ) :
    (mvW T w).atNewRoot k (T x) = mvW (seen0 T x) (w.atNewRoot k x) := by
  rw [atNewRoot_mv h0]
  congr 1

/-- Moved words with the same reading at the root are ready together, and make a moving word. -/
theorem mvW_ordered {T : ℝ ≃o ℝ} (h0 : T 0 = 0) {w : Word} (hw : w.ordered) :
    (mvW T w).ordered := by
  have h1 : ∀ y, y ≤ 0 → T y ≤ 0 := fun y hy => by rw [← h0]; exact T.monotone hy
  have h2 : ∀ y, 0 ≤ y → 0 ≤ T y := fun y hy => by rw [← h0]; exact T.monotone hy
  have eL : ∀ i, (mvW T w).xL i = T (w.xL ⟨i, by simpa [mvW, mvM] using i.2⟩) := fun i => by
    show ((mvM T w.left)[i.1]'(i.2)).1 = T (w.left[i.1]'(by simpa [mvW, mvM] using i.2)).1
    simp [mvM]
  have eR : ∀ i, (mvW T w).xR i = T (w.xR ⟨i, by simpa [mvW, mvM] using i.2⟩) := fun i => by
    show ((mvM T w.right)[i.1]'(i.2)).1 = T (w.right[i.1]'(by simpa [mvW, mvM] using i.2)).1
    simp [mvM]
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · rw [eL, eL]; exact T.monotone (hw.1 hij)
  · rw [eL]; exact h1 _ (hw.2.1 _)
  · rw [eR, eR]; exact T.monotone (hw.2.2.1 hij)
  · rw [eR]; exact h2 _ (hw.2.2.2 _)

theorem mvW_ready {T : ℝ ≃o ℝ} (h0 : T 0 = 0) {w : Word} (hw : w.ordered) :
    (mvW T w).ready ↔ w.ready := by
  have hp : ∀ s i, position (mvW T w) s i = 0 ↔ position w s i = 0 := fun s i => by
    rw [mvW_position h0]
    exact ⟨fun h => T.injective (h.trans h0.symm), fun h => by rw [h, h0]⟩
  have hc : ∀ s, (mvW T w).cum s 0 = w.cum s 0 := fun s => by
    refine (cum_congr (mvW_snd T w s) fun i => ?_).symm
    rw [abs_nonpos_iff, abs_nonpos_iff, hp]
  exact ⟨fun h => N61_1.ready_of hw fun s => hc s ▸ cum_of_ready h s,
    fun h => N61_1.ready_of (mvW_ordered h0 hw) fun s => (hc s).symm ▸ cum_of_ready h s⟩

end IGBlueprint.Lib.N8_1Fin
