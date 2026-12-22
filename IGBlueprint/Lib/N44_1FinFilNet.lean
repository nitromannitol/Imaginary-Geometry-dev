import IGBlueprint.Lib.N44_1FinFilOrd
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
# Node 44.1, FillStep: the gaps between two cuts

`gap a i j` is the part of the disc between the cuts of `i` and `j`. It is connected (`gap_conn`, Janiszewski's theorem), it misses all
cuts of seeds which are not between `i` and `j` (`gap_off`), and a gap which misses the walls of the pockets near an interior point and
comes near this point is small (`trap`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint

/-- The part of the disc between the cuts of `i` and `j`. -/
def gap (a : Side → ℕ → Curve) (i j : ℕ) : Set ℂ := aft a i ∩ bef a j

variable {z : SeedList} {a : Side → ℕ → Curve}

namespace Legs

variable (L : Legs z a)
include L

theorem compact_cut (i : ℕ) : IsCompact (cutX a i) := by
  unfold cutX
  rw [ext_eq, ext_eq]
  exact (isCompact_Icc.image (L.continuous_pro _ _)).union (isCompact_Icc.image (L.continuous_pro _ _))

theorem pro_two (s : Side) (i : ℕ) : pro (a s i) 2 ∈ sphere (0 : ℂ) 2 :=
  mem_sphere_zero_iff_norm.2 (L.norm_high s i one_le_two)

/-- A common point of two cuts is joined to the outer circle inside both. -/
theorem meet_out {i j : ℕ} (h : i ≠ j) {x : ℂ} (hi : x ∈ cutX a i) (hj : x ∈ cutX a j) :
    ∃ A : Set ℂ, IsPreconnected A ∧ x ∈ A ∧ A ⊆ cutX a i ∩ cutX a j ∧ (A ∩ sphere 0 2).Nonempty := by
  have key : ∀ s : Side, x ∈ ext (a s i) → x ∈ ext (a s j) → ∃ A : Set ℂ, IsPreconnected A ∧ x ∈ A ∧ A ⊆ ext (a s i) ∩ ext (a s j) ∧
      (A ∩ sphere 0 2).Nonempty := by
    intro s h1 h2
    rw [ext_eq] at h1 h2 ⊢
    rw [ext_eq (a s j)]
    obtain ⟨t, ht, rfl⟩ := h1
    obtain ⟨u, hu, e⟩ := h2
    refine ⟨pro (a s i) '' Icc t 2, isPreconnected_Icc.image _ (L.continuous_pro s i).continuousOn, ⟨t, ⟨le_rfl, ht.2⟩, rfl⟩,
      subset_inter (image_mono (Icc_subset_Icc_left ht.1)) ?_, ⟨_, ⟨2, ⟨ht.2, le_rfl⟩, rfl⟩, L.pro_two s i⟩⟩
    rw [L.tree' s i j ht hu e.symm]
    exact image_mono (Icc_subset_Icc_left hu.1)
  have other : ∀ s : Side, x ∈ ext (a s i) → x ∉ ext (a s.opp j) := by
    intro s h1 h2
    rw [ext_eq] at h1 h2
    obtain ⟨t, ht, rfl⟩ := h1
    obtain ⟨u, hu, e⟩ := h2
    exact h (L.cross' s i j ht hu e.symm).1
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · obtain ⟨A, h1, h2, h3, h4⟩ := key .left hi hj
    exact ⟨A, h1, h2, h3.trans (inter_subset_inter subset_union_left subset_union_left), h4⟩
  · exact (other .left hi hj).elim
  · exact (other .right hi hj).elim
  · obtain ⟨A, h1, h2, h3, h4⟩ := key .right hi hj
    exact ⟨A, h1, h2, h3.trans (inter_subset_inter subset_union_right subset_union_right), h4⟩

/-- **The gap is connected.** -/
theorem gap_conn {i j : ℕ} (h : i ≠ j) : IsPreconnected (gap a i j) := by
  have hSp : IsPreconnected (sphere (0 : ℂ) 2) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0 2
  set A := cutX a i ∪ sphere (0 : ℂ) 2
  set B := cutX a j ∪ sphere (0 : ℂ) 2
  have hA : IsCompact A := (L.compact_cut i).union (isCompact_sphere _ _)
  have hB : IsCompact B := (L.compact_cut j).union (isCompact_sphere _ _)
  have hAB : IsPreconnected (A ∩ B) := by
    have e : A ∩ B = (cutX a i ∩ cutX a j) ∪ sphere 0 2 := (inter_union_distrib_right _ _ _).symm
    rw [e]
    refine isPreconnected_of_forall (2 : ℂ) fun y hy => ?_
    have h2 : (2 : ℂ) ∈ sphere (0 : ℂ) 2 := by simp
    rcases hy with hy | hy
    · obtain ⟨T, h3, h4, h5, ⟨w, h6, h7⟩⟩ := L.meet_out h hy.1 hy.2
      exact ⟨T ∪ sphere 0 2, union_subset_union_left _ h5, Or.inr h2, Or.inl h4, IsPreconnected.union w h6 h7 h3 hSp⟩
    · exact ⟨sphere 0 2, subset_union_right, h2, hy, hSp⟩
  have si := L.split i
  have sj := L.split j
  have hi : aft a i ⊆ Aᶜ := fun x hx => by
    have h1 : x ∈ ball (0 : ℂ) 2 \ cutX a i := si.cover ▸ Or.inr hx
    rintro (h2 | h2)
    · exact h1.2 h2
    · have h3 := mem_ball_zero_iff.1 h1.1
      rw [mem_sphere_zero_iff_norm.1 h2] at h3
      exact lt_irrefl _ h3
  have hj : bef a j ⊆ Bᶜ := fun x hx => by
    have h1 : x ∈ ball (0 : ℂ) 2 \ cutX a j := sj.cover ▸ Or.inl hx
    rintro (h2 | h2)
    · exact h1.2 h2
    · have h3 := mem_ball_zero_iff.1 h1.1
      rw [mem_sphere_zero_iff_norm.1 h2] at h3
      exact lt_irrefl _ h3
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have hx' : x ∉ A ∪ B := fun h1 => h1.elim (hi hx.1) (hj hx.2)
  have hy' : y ∉ A ∪ B := fun h1 => h1.elim (hi hy.1) (hj hy.2)
  have hJ := QuantumZipper.CA.Topo.janiszewski hA hB hAB hx' hy' (si.preC.subset_connectedComponentIn hx.1 hi hy.1)
    (sj.preB.subset_connectedComponentIn hx.2 hj hy.2)
  set E := connectedComponentIn (A ∪ B)ᶜ x
  have hE : IsPreconnected E := isPreconnected_connectedComponentIn
  have hEs : E ⊆ (A ∪ B)ᶜ := connectedComponentIn_subset _ _
  have hxE : x ∈ E := mem_connectedComponentIn hx'
  have hball : E ⊆ ball 0 2 := by
    have h1 : E ⊆ ball 0 2 ∪ (closedBall 0 2)ᶜ := fun w hw => by
      have h2 : w ∉ sphere (0 : ℂ) 2 := fun h3 => hEs hw (Or.inl (Or.inr h3))
      rw [mem_sphere_zero_iff_norm] at h2
      rcases lt_or_gt_of_ne h2 with h3 | h3
      · exact Or.inl (mem_ball_zero_iff.2 h3)
      · exact Or.inr fun h4 => absurd (mem_closedBall_zero_iff.1 h4) (not_le.2 h3)
    refine (hE.subset_or_subset isOpen_ball isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left ball_subset_closedBall) h1).resolve_right fun h2 => h2 hxE ?_
    exact ball_subset_closedBall ((si.cover ▸ Or.inr hx.1 : x ∈ ball (0 : ℂ) 2 \ cutX a i).1)
  refine ⟨E, subset_inter ?_ ?_, hxE, hJ, hE⟩
  · exact si.symm.sideB hE hball (disjoint_left.2 fun w hw h1 => hEs hw (Or.inl (Or.inl h1))) hxE hx.1
  · exact sj.sideB hE hball (disjoint_left.2 fun w hw h1 => hEs hw (Or.inr (Or.inl h1))) hxE hx.2

theorem gap_ball (i j : ℕ) : gap a i j ⊆ ball 0 2 := fun x hx =>
  ((L.split i).cover ▸ Or.inr hx.1 : x ∈ ball (0 : ℂ) 2 \ cutX a i).1

/-- **A gap misses the cuts of all other seeds** which are not between its two seeds. -/
theorem gap_off {i j k : ℕ} (h : ¬ (before z a i k ∧ before z a k j)) : Disjoint (gap a i j) (cutX a k) := by
  obtain ⟨-, -, total, -⟩ := L.strictDense_before
  have hi : Disjoint (gap a i j) (cutX a i) := disjoint_left.2 fun x hx =>
    ((L.split i).cover ▸ Or.inr hx.1 : x ∈ ball (0 : ℂ) 2 \ cutX a i).2
  have hj : Disjoint (gap a i j) (cutX a j) := disjoint_left.2 fun x hx =>
    ((L.split j).cover ▸ Or.inl hx.2 : x ∈ ball (0 : ℂ) 2 \ cutX a j).2
  by_cases h1 : k = i
  · rw [h1]; exact hi
  by_cases h2 : k = j
  · rw [h2]; exact hj
  rcases total k i h1 with h3 | h3
  · exact (L.nested h1 (L.before_iff.1 h3)).2.2.2.1.mono_left inter_subset_left
  · have h4 : before z a j k := (total k j h2).resolve_left fun h5 => h ⟨h3, h5⟩
    exact (L.nested (Ne.symm h2) (L.before_iff.1 h4)).2.2.1.mono_left inter_subset_right

theorem gap_left {i j : ℕ} (h : before z a i j) : seed z i ∈ closure (gap a i j) := mem_closure_iff.2 fun O hO hx => by
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 ((L.split i).clC (L.seed_mem i)) (O ∩ bef a j) (hO.inter (L.split j).openB)
    ⟨hx, L.before_iff.1 h⟩
  exact ⟨y, hy.1, hy', hy.2⟩

theorem gap_right {i j : ℕ} (h : before z a i j) : seed z j ∈ closure (gap a i j) := mem_closure_iff.2 fun O hO hx => by
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 ((L.split j).clB (L.seed_mem j)) (O ∩ aft a i) (hO.inter (L.split i).openC)
    ⟨hx, L.before_aft.1 h⟩
  exact ⟨y, hy.1, hy.2, hy'⟩

omit L in
theorem trace_cut (s : Side) (i : ℕ) : cayley '' (a s i).trace ⊆ cutX a i := by
  have : cayley '' (a s i).trace ⊆ ext (a s i) := subset_union_left
  cases s
  · exact this.trans subset_union_left
  · exact this.trans subset_union_right

/-- **A connected set near an interior point is trapped** if it misses finitely many cuts. -/
theorem trap {x : ℂ} (hx : ‖x‖ < 1) {W : Set ℂ} (hW : W ∈ 𝓝 x) : ∃ V ∈ 𝓝 x, ∃ M : Finset ℕ, ∀ G : Set ℂ, IsPreconnected G →
    (G ∩ V).Nonempty → (∀ k ∈ M, Disjoint G (cutX a k)) → G ⊆ W := by
  -- the inverse coordinate
  have hxb : x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hx
  obtain ⟨v, hv, hvx⟩ : ∃ v ∈ H, cayley (pt v) = x := by
    obtain ⟨v, hv, e⟩ := N5_3Fin.ofRound_mem_half hxb
    exact ⟨v, hv, by rw [e]; exact N5_3Fin.toRound_ofRound x⟩
  let φ : ℂ → ℂ := fun u => cayley (pt u)
  have hφ : ContinuousOn φ H :=
    (N5_3Fin.continuousOn_toRound.mono subset_closure).comp OnePoint.continuous_coe.continuousOn fun u hu => ⟨u, hu, rfl⟩
  have hφi : InjOn φ H := fun u hu w hw e =>
    OnePoint.coe_injective (cayley_inj (subset_closure ⟨u, hu, rfl⟩) (subset_closure ⟨w, hw, rfl⟩) e)
  have hopen : ∀ O ⊆ H, IsOpen O → IsOpen (φ '' O) := fun O hO ho => by
    have e : φ '' O = ball 0 1 ∩ N5_3Fin.ofRound ⁻¹' (pt '' O) := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        have h1 : pt u ∈ half := ⟨u, hO hu, rfl⟩
        exact ⟨N5_3Fin.toRound_mem_ball h1, u, hu, (N5_3Fin.ofRound_toRound (subset_closure h1)).symm⟩
      · rintro ⟨-, u, hu, e⟩
        exact ⟨u, hu, by show N5_3Fin.toRound (pt u) = y; rw [e]; exact N5_3Fin.toRound_ofRound y⟩
    rw [e]
    exact (N5_3Fin.continuousOn_ofRound.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ ho)
  -- a compact neighbourhood in the half-plane whose image is in `W`
  have h1 : φ ⁻¹' W ∩ H ∈ 𝓝 v := inter_mem ((hφ.continuousAt (N1_1.isOpen_H.mem_nhds hv)) (by show W ∈ 𝓝 (cayley (pt v)); rw [hvx]; exact hW)) (N1_1.isOpen_H.mem_nhds hv)
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds h1
  obtain ⟨M, S, hS, hSp⟩ := L.pocket v hv K hK
  refine ⟨φ '' interior (⋃₀ (S : Set (Set ℂ)) ∩ K), ?_, M, fun G hG hne hoff => ?_⟩
  · refine (hopen _ (interior_subset.trans (inter_subset_right.trans (hKs.trans inter_subset_right))) isOpen_interior).mem_nhds ?_
    exact ⟨v, mem_interior_iff_mem_nhds.2 (inter_mem hS hK), hvx⟩
  obtain ⟨y, hyG, u, hu, rfl⟩ := hne
  obtain ⟨B, hB, huB⟩ := (interior_subset hu).1
  obtain ⟨hBK, hBf⟩ := hSp B hB
  have hBH : B ⊆ H := hBK.trans (hKs.trans inter_subset_right)
  have hclK : closure B ⊆ K := closure_minimal hBK hKc.isClosed
  have hclH : closure B ⊆ H := hclK.trans (hKs.trans inter_subset_right)
  have hwall : ∀ w ∈ frontier B, φ w ∉ G := fun w hw hwG => by
    obtain ⟨k, hk, s, h2⟩ : ∃ k ∈ M, ∃ s, pt w ∈ (a s k).trace := by
      have := hBf ⟨w, hw, rfl⟩
      simpa using this
    exact disjoint_left.1 (hoff k hk) hwG (trace_cut s k ⟨_, h2, rfl⟩)
  have huI : u ∈ interior B := by
    by_contra h2
    exact hwall u ⟨subset_closure huB, h2⟩ hyG
  have hcomp : IsClosed (φ '' closure B) :=
    ((hKc.of_isClosed_subset isClosed_closure hclK).image_of_continuousOn (hφ.mono hclH)).isClosed
  have h3 : G ⊆ φ '' interior B ∪ (φ '' closure B)ᶜ := fun w hw => by
    by_cases h4 : w ∈ φ '' closure B
    · obtain ⟨q, hq, rfl⟩ := h4
      left
      by_contra h5
      exact hwall q ⟨hq, fun h6 => h5 ⟨q, h6, rfl⟩⟩ hw
    · exact Or.inr h4
  have h4 : G ⊆ φ '' interior B := by
    refine (hG.subset_or_subset (hopen _ (interior_subset.trans hBH) isOpen_interior) hcomp.isOpen_compl
      (disjoint_left.2 fun w hw hw' => hw' (image_mono (interior_subset.trans subset_closure) hw)) h3).resolve_right fun h5 => ?_
    exact h5 hyG ⟨u, subset_closure huB, rfl⟩
  refine h4.trans ?_
  rintro _ ⟨q, hq, rfl⟩
  exact (hKs (hBK (interior_subset hq))).1

end Legs

end IGBlueprint.Lib.N44_1Fin
