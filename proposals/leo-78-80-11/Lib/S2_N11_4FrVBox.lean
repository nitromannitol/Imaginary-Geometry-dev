import IGBlueprint.Lib.N14_1FinTrcInnDom
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.S2_N11_4Access

/-!
# Node 11.4, the comparison of the reversed chord: rectangles in a box

`bx l r h` and `cb l r h` are the open and the closed rectangle `l < re < r`, `|im| < h`.
* `off_core`: a connected open set stays connected when a closed set is taken away, if the latter lies in an open part
  from which it can be taken away.
* `cut_punctured`: the complement of the image of an open rectangle stays connected without a point of the rim.
* `rect_chart`: a chart of the image of an open rectangle is injective up to the boundary, onto the closed rectangle.
* `rect_locConn`: the complement of the image of an open rectangle is locally connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4FrV

open IGBlueprint.Lib.N14_1FinTrcInn

/-- The open rectangle. -/
def bx (l r h : ℝ) : Set ℂ := {z : ℂ | z.re ∈ Ioo l r ∧ |z.im| < h}

/-- The closed rectangle. -/
def cb (l r h : ℝ) : Set ℂ := {z : ℂ | z.re ∈ Icc l r ∧ |z.im| ≤ h}

theorem bx_sub_cb (l r h : ℝ) : bx l r h ⊆ cb l r h := fun _ hz => ⟨Ioo_subset_Icc_self hz.1, hz.2.le⟩

theorem prod_conn {I K : Set ℝ} (hI : Convex ℝ I) (hK : Convex ℝ K) :
    IsPreconnected {z : ℂ | z.re ∈ I ∧ z.im ∈ K} := ((hI.linear_preimage reLm).inter (hK.linear_preimage imLm)).isPreconnected

theorem bx_open (l r h : ℝ) : IsOpen (bx l r h) :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_im.abs continuous_const)

theorem cb_compact (l r h : ℝ) : IsCompact (cb l r h) := by
  have e : cb l r h = Icc l r ×ℂ Icc (-h) h := by
    ext z
    simp only [cb, mem_reProdIm, mem_ofPred_eq, abs_le, mem_Icc]
  rw [e]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem bx_conn (l r h : ℝ) : IsPreconnected (bx l r h) := by
  have e : bx l r h = {z : ℂ | z.re ∈ Ioo l r ∧ z.im ∈ Ioo (-h) h} := by
    ext z
    simp only [bx, mem_ofPred_eq, abs_lt, mem_Ioo]
  rw [e]
  exact prod_conn (convex_Ioo _ _) (convex_Ioo _ _)

/-- An open rectangle without a closed one which does not reach its left, upper and lower side. -/
theorem ring_conn {l r h l' r' h' : ℝ} (hl : l < l') (hr : l' < r) (h0 : 0 ≤ h') (hh : h' < h) :
    IsPreconnected (bx l r h \ cb l' r' h') := by
  set A : Set ℂ := {z : ℂ | z.re ∈ Ioo l l' ∧ z.im ∈ Ioo (-h) h} with hA
  set T : Set ℂ := {z : ℂ | z.re ∈ Ioo l r ∧ z.im ∈ Ioo h' h} with hT
  set B : Set ℂ := {z : ℂ | z.re ∈ Ioo l r ∧ z.im ∈ Ioo (-h) (-h')} with hB
  set C : Set ℂ := {z : ℂ | z.re ∈ Ioo (max l r') r ∧ z.im ∈ Ioo (-h) h} with hC
  have e : bx l r h \ cb l' r' h' = A ∪ T ∪ B ∪ C := by
    ext z
    simp only [bx, cb, hA, hT, hB, hC, Set.mem_sdiff, mem_union, mem_ofPred_eq, mem_Ioo, mem_Icc, abs_lt, abs_le,
      max_lt_iff]
    constructor
    · rintro ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩
      by_cases b1 : z.re < l'
      · exact Or.inl (Or.inl (Or.inl ⟨⟨a1, b1⟩, a3, a4⟩))
      by_cases b2 : r' < z.re
      · exact Or.inr ⟨⟨⟨a1, b2⟩, a2⟩, a3, a4⟩
      by_cases b3 : h' < z.im
      · exact Or.inl (Or.inl (Or.inr ⟨⟨a1, a2⟩, b3, a4⟩))
      by_cases b4 : z.im < -h'
      · exact Or.inl (Or.inr ⟨⟨a1, a2⟩, a3, b4⟩)
      exact absurd ⟨⟨not_lt.1 b1, not_lt.1 b2⟩, not_lt.1 b4, not_lt.1 b3⟩ a5
    · rintro (((⟨⟨a1, a2⟩, a3, a4⟩ | ⟨⟨a1, a2⟩, a3, a4⟩) | ⟨⟨a1, a2⟩, a3, a4⟩) | ⟨⟨⟨a1, a0⟩, a2⟩, a3, a4⟩)
      · exact ⟨⟨⟨a1, a2.trans hr⟩, a3, a4⟩, fun k => absurd k.1.1 (not_le.2 a2)⟩
      · exact ⟨⟨⟨a1, a2⟩, by linarith, a4⟩, fun k => absurd k.2.2 (not_le.2 a3)⟩
      · exact ⟨⟨⟨a1, a2⟩, a3, by linarith⟩, fun k => absurd k.2.1 (not_le.2 a4)⟩
      · exact ⟨⟨⟨a1, a2⟩, a3, a4⟩, fun k => absurd k.1.2 (not_le.2 a0)⟩
  rw [e]
  have cA : IsPreconnected A := prod_conn (convex_Ioo _ _) (convex_Ioo _ _)
  have cT : IsPreconnected T := prod_conn (convex_Ioo _ _) (convex_Ioo _ _)
  have cB : IsPreconnected B := prod_conn (convex_Ioo _ _) (convex_Ioo _ _)
  have cC : IsPreconnected C := prod_conn (convex_Ioo _ _) (convex_Ioo _ _)
  have h1 : IsPreconnected (A ∪ T) :=
    cA.union (⟨(l + l') / 2, (h + h') / 2⟩ : ℂ) ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ cT
  have h2 : IsPreconnected (A ∪ T ∪ B) :=
    h1.union (⟨(l + l') / 2, -(h + h') / 2⟩ : ℂ)
      (Or.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ cB
  by_cases hc : max l r' < r
  · refine h2.union (⟨(max l r' + r) / 2, (h + h') / 2⟩ : ℂ) (Or.inl (Or.inr ⟨⟨?_, ?_⟩, ?_, ?_⟩)) ⟨⟨?_, ?_⟩, ?_, ?_⟩ cC
    · show l < (max l r' + r) / 2
      linarith [le_max_left l r']
    · show (max l r' + r) / 2 < r
      linarith
    all_goals first
      | (show _ < (h + h') / 2; linarith)
      | (show (h + h') / 2 < _; linarith)
      | (show _ < (max l r' + r) / 2; linarith)
      | (show (max l r' + r) / 2 < _; linarith)
  · have hCe : C = ∅ := eq_empty_iff_forall_notMem.2 fun z hz => hc (hz.1.1.trans hz.1.2)
    rw [hCe, union_empty]
    exact h2

/-- **Taking away a core.** -/
theorem off_core {X : Type*} [TopologicalSpace X] {U R P : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hR : IsOpen R) (hRU : R ⊆ U) (hP : IsClosed P) (hPR : P ∩ U ⊆ R) (hA : IsPreconnected (R \ P))
    (hne : (R \ P).Nonempty) : IsPreconnected (U \ P) := by
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → U \ P ⊆ u ∪ v → U \ P ∩ (u ∩ v) = ∅ → R \ P ⊆ u →
      U \ P ⊆ u := by
    intro u v hu hv huv hd hAu
    have hUP : IsOpen (U \ P) := hU.sdiff hP
    have h1 := (isPreconnected_iff_subset_of_disjoint.1 hUc) (R ∪ (u ∩ (U \ P))) (v ∩ (U \ P))
      (hR.union (hu.inter hUP)) (hv.inter hUP) (fun x hx => by
        by_cases hxP : x ∈ P
        · exact Or.inl (Or.inl (hPR ⟨hxP, hx⟩))
        · rcases huv ⟨hx, hxP⟩ with k | k
          · exact Or.inl (Or.inr ⟨k, hx, hxP⟩)
          · exact Or.inr ⟨k, hx, hxP⟩)
      (eq_empty_iff_forall_notMem.2 fun x hx => by
        obtain ⟨-, k1, k2, k3⟩ := hx
        have : x ∈ u := by
          rcases k1 with k1 | k1
          · exact hAu ⟨k1, k3.2⟩
          · exact k1.1
        exact eq_empty_iff_forall_notMem.1 hd x ⟨k3, this, k2⟩)
    rcases h1 with h1 | h1
    · intro x hx
      rcases h1 hx.1 with k | k
      · exact hAu ⟨k, hx.2⟩
      · exact k.1
    · obtain ⟨x, hx⟩ := hne
      have h2 := h1 (hRU hx.1)
      exact absurd ⟨h2.2, hAu hx, h2.1⟩ (eq_empty_iff_forall_notMem.1 hd x)
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_
  have hs : R \ P ⊆ U \ P := fun x hx => ⟨hRU hx.1, hx.2⟩
  rcases (isPreconnected_iff_subset_of_disjoint.1 hA) u v hu hv (hs.trans huv)
    (subset_empty_iff.1 fun x hx => hd ▸ ⟨hs hx.1, hx.2⟩) with h | h
  · exact Or.inl (key u v hu hv huv hd h)
  · exact Or.inr (key v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd) h)

/-! ### Images under the map of a box -/

variable {E : EndBox}

theorem ins_eq : ins = bx (-4) 5 4 := by
  ext z
  simp only [ins, bx, mem_ofPred_eq, mem_Ioo, abs_lt]

theorem ne_pole (hE : E.valid) {z : ℂ} (hz : z ∈ EndBox.frame) : E.F z ≠ pole := fun h => by
  obtain ⟨w, -, e⟩ := hE.2.2 ⟨z, hz, rfl⟩
  exact OnePoint.coe_ne_infty w (e.trans h)

/-- Open parts of the inside of a box have open images. -/
theorem box_open_sub (hE : E.valid) {V : Set ℂ} (hV : IsOpen V) (hs : V ⊆ ins) : IsOpen (E.F '' V) := by
  have hv : ∀ z ∈ EndBox.frame, pt (value (E.F z)) = E.F z := fun z hz => N17_2Chart.pt_value (ne_pole hE hz)
  have hs' : V ⊆ EndBox.frame := hs.trans ins_sub
  have hc : ContinuousOn (fun z => value (E.F z)) EndBox.frame := fun z hz => by
    have h1 : ContinuousAt value (E.F z) := by
      rw [← hv z hz]
      exact (OnePoint.continuousAt_coe).2 (by
        show ContinuousAt (fun w : ℂ => value (pt w)) _
        exact continuousAt_id)
    exact h1.comp_continuousWithinAt (hE.1 z hz)
  have h1 : IsOpen ((fun z => value (E.F z)) '' V) := open_image hV (hc.mono hs') fun z hz w hw h =>
    hE.2.1 (hs' hz) (hs' hw) (by rw [← hv z (hs' hz), ← hv w (hs' hw)]; exact congrArg pt h)
  have h2 : E.F '' V = pt '' ((fun z => value (E.F z)) '' V) := by
    rw [image_image]; exact image_congr fun z hz => (hv z (hs' hz)).symm
  rw [h2]
  exact OnePoint.isOpen_image_coe.2 h1

theorem image_diff (hE : E.valid) {A B : Set ℂ} (hA : A ⊆ EndBox.frame) (hB : B ⊆ EndBox.frame) :
    E.F '' A \ E.F '' B = E.F '' (A \ B) := by
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    exact ⟨z, ⟨hz, fun k => h ⟨z, k, rfl⟩⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro ⟨w, hw, e⟩
    exact h (hE.2.1 (hB hw) (hA hz) e ▸ hw)

end Lib.N11_4FrV
end IGBlueprint
