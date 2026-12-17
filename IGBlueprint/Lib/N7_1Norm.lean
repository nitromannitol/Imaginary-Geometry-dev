import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N5_2T
import IGBlueprint.Lib.N5_2F
import IGBlueprint.Lib.N1_1Stage
import InteractingSLE.Spec.Supplement.LPAmalgamate
import InteractingSLE.Spec.Sec4.ZeroMarks
import InteractingSLE.Spec.Sec5.CfFinishJumps

/-!
# Node 7.1: the flow-line word of a word has the same chord

For an ordered word `w`, the steps `N7_1H.stepsOf k w` (the heights of `w` with the marks of `w`)
give the flow-line word `B = (stepsOf k w).word k 0 0`: a mark at `0` on each side, then one mark
at each genuine jump, its weight the sum of the weights of `w` there. This file shows

* `norm_word`: `B` is ordered, has the cumulatives of `w`, and `chordal k B = chordal k w`.

Route: put zero-weight marks at `0` in front of `w` (`N6_3.seeded`, same chord), merge the marks of
equal position (Leo's `IsIntegratedSLEEvolution.amalgamate`), delete the merged marks of zero
weight (Leo's `IsIntegratedSLEEvolution.compEmb`), and read the result as `B`
(`N6_3.chordal_drop`). The positions and weights of `B` come from Leo's jump formulas for the
force boundary data (`Sec5.CfFinish.jump_force_of_neg`, `leftLim_force_of_nonpos`, ...).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Finset
open scoped Classical

namespace IGBlueprint.Lib.N7_1N

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.LP (amXL amClsL amRepL amPos amCls amRep amWeight amXL_amClsL
  strictAnti_amXL apply_amRepL amPos_amCls strictMono_amPos apply_amRep sum_mul_comp_eq)

/-! ### Merging and deleting, abstractly -/

section Abstract

variable {n m : ℕ}

/-- The weight sitting at a position. -/
def S (x ρ : Fin n → ℝ) (y : ℝ) : ℝ := ∑ j ∈ univ.filter (fun j => x j = y), ρ j

theorem amWeight_L (x ρ : Fin n → ℝ) (t : Fin (Finset.univ.image x).card) :
    amWeight (amClsL x) ρ t = S x ρ (amXL x t) := by
  unfold amWeight S
  refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
  constructor
  · intro h
    rw [← h, amXL_amClsL]
  · intro h
    exact StrictAnti.injective (strictAnti_amXL x) (by rw [amXL_amClsL, h])

theorem amWeight_R (x ρ : Fin n → ℝ) (t : Fin (Finset.univ.image x).card) :
    amWeight (amCls x) ρ t = S x ρ (amPos x t) := by
  unfold amWeight S
  refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
  constructor
  · intro h
    rw [← h, amPos_amCls]
  · intro h
    exact StrictMono.injective (strictMono_amPos x) (by rw [amPos_amCls, h])

/-- **Left side: the merged word embeds the target word, with zero weight elsewhere.** -/
theorem embL (x ρ : Fin n → ℝ) (y σ : Fin m → ℝ) (hy : StrictAnti y) (hM : ∀ i, ∃ j, x j = y i)
    (hW : ∀ i, σ i = S x ρ (y i)) (hR : ∀ j, S x ρ (x j) ≠ 0 → ∃ i, y i = x j) :
    ∃ e : Fin m ↪o Fin (Finset.univ.image x).card, (∀ i, amXL x (e i) = y i) ∧
      (∀ i, amWeight (amClsL x) ρ (e i) = σ i) ∧
      ∀ t, t ∉ Set.range e → amWeight (amClsL x) ρ t = 0 := by
  choose r hr using hM
  have hxe : ∀ i, amXL x (amClsL x (r i)) = y i := fun i => by rw [amXL_amClsL, hr]
  have hmono : StrictMono (fun i => amClsL x (r i)) := fun i i' h => by
    have h' := hy h
    rw [← hxe, ← hxe] at h'
    exact (StrictAnti.lt_iff_gt (strictAnti_amXL x)).1 h'
  refine ⟨OrderEmbedding.ofStrictMono _ hmono, fun i => hxe i, fun i => ?_, fun t ht => ?_⟩
  · show amWeight (amClsL x) ρ (amClsL x (r i)) = σ i
    rw [amWeight_L, hxe, hW]
  · rw [amWeight_L]
    by_contra hne
    have hj := apply_amRepL x t
    obtain ⟨i, hi⟩ := hR (amRepL x t) (by rw [hj]; exact hne)
    apply ht
    refine ⟨i, StrictAnti.injective (strictAnti_amXL x) ?_⟩
    show amXL x (amClsL x (r i)) = amXL x t
    rw [hxe, hi, hj]

/-- **Right side: the merged word embeds the target word, with zero weight elsewhere.** -/
theorem embR (x ρ : Fin n → ℝ) (y σ : Fin m → ℝ) (hy : StrictMono y) (hM : ∀ i, ∃ j, x j = y i)
    (hW : ∀ i, σ i = S x ρ (y i)) (hR : ∀ j, S x ρ (x j) ≠ 0 → ∃ i, y i = x j) :
    ∃ e : Fin m ↪o Fin (Finset.univ.image x).card, (∀ i, amPos x (e i) = y i) ∧
      (∀ i, amWeight (amCls x) ρ (e i) = σ i) ∧
      ∀ t, t ∉ Set.range e → amWeight (amCls x) ρ t = 0 := by
  choose r hr using hM
  have hxe : ∀ i, amPos x (amCls x (r i)) = y i := fun i => by rw [amPos_amCls, hr]
  have hmono : StrictMono (fun i => amCls x (r i)) := fun i i' h => by
    have h' := hy h
    rw [← hxe, ← hxe] at h'
    exact (StrictMono.lt_iff_lt (strictMono_amPos x)).1 h'
  refine ⟨OrderEmbedding.ofStrictMono _ hmono, fun i => hxe i, fun i => ?_, fun t ht => ?_⟩
  · show amWeight (amCls x) ρ (amCls x (r i)) = σ i
    rw [amWeight_R, hxe, hW]
  · rw [amWeight_R]
    by_contra hne
    have hj := apply_amRep x t
    obtain ⟨i, hi⟩ := hR (amRep x t) (by rw [hj]; exact hne)
    apply ht
    refine ⟨i, StrictMono.injective (strictMono_amPos x) ?_⟩
    show amPos x (amCls x (r i)) = amPos x t
    rw [hxe, hi, hj]

/-- Sums over the target word are sums over the merged word. -/
theorem sum_emb {k : ℕ} (cls : Fin n → Fin k) (pos : Fin k → ℝ) (x ρ : Fin n → ℝ)
    (hcls : ∀ j, pos (cls j) = x j) (y σ : Fin m → ℝ) (e : Fin m ↪o Fin k)
    (h1 : ∀ i, pos (e i) = y i) (h2 : ∀ i, amWeight cls ρ (e i) = σ i)
    (h3 : ∀ t, t ∉ Set.range e → amWeight cls ρ t = 0) (f : ℝ → ℝ) :
    ∑ i, f (y i) * σ i = ∑ j, f (x j) * ρ j := by
  calc ∑ i, f (y i) * σ i = ∑ i, (fun t => f (pos t) * amWeight cls ρ t) (e i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [h1, h2]
    _ = ∑ t, f (pos t) * amWeight cls ρ t := by
        refine (Finset.sum_map univ e.toEmbedding
          (fun t => f (pos t) * amWeight cls ρ t)).symm.trans ?_
        refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
        have : t ∉ Set.range e := fun ⟨i, hi⟩ => ht (Finset.mem_map.2 ⟨i, Finset.mem_univ _, hi⟩)
        rw [h3 t this, mul_zero]
    _ = ∑ j, f (x j) * ρ j := by
        have := sum_mul_comp_eq cls ρ (fun t => f (pos t))
        simp only [hcls] at this
        rw [Finset.sum_congr rfl fun t _ => mul_comm _ _, ← this]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Abstract

/-! ### The chord through merging and deleting -/

/-- **Merging and deleting zero-weight marks keeps the chord.** -/
theorem chordal_merge {k : ℝ} (hk : 0 < k) {W w' : Word} (hW : W.ordered) (hw' : w'.ordered)
    (eL : Fin w'.left.length ↪o Fin (Finset.univ.image W.xL).card)
    (eR : Fin w'.right.length ↪o Fin (Finset.univ.image W.xR).card)
    (hxL : ∀ i, amXL W.xL (eL i) = w'.xL i) (hxR : ∀ i, amPos W.xR (eR i) = w'.xR i)
    (hρL : ∀ i, amWeight (amClsL W.xL) W.ρL (eL i) = w'.ρL i)
    (hρR : ∀ i, amWeight (amCls W.xR) W.ρR (eR i) = w'.ρR i)
    (hL : ∀ t, t ∉ Set.range eL → amWeight (amClsL W.xL) W.ρL t = 0)
    (hR : ∀ t, t ∉ Set.range eR → amWeight (amCls W.xR) W.ρR t = 0) :
    chordal k w' = chordal k W := by
  have hS : IsStageLaw k W (stageLaw k W) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hW)
  obtain ⟨e, X, hRn, -⟩ := hS
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hRn
  have := hE.1
  have ham := (hE.2.amalgamate hW).compEmb eL eR hL hR
  have hd := N1_1.evo_congr (xL' := w'.xL) (xR' := w'.xR) (ρL' := w'.ρL) (ρR' := w'.ρR)
    (funext hxL) (funext hxR) (funext hρL) (funext hρR) ham
  rw [N6_3.chordal_eq_raw hk hW ⟨hXm, ⟨F, B, hE⟩, hae⟩,
    N6_3.chordal_drop hk hw' hd hXm (hae.mono fun ω h => h.2)]

/-! ### The seeded word -/

theorem S_seeded_L (w : Word) (y : ℝ) :
    S (N6_3.seeded w).xL (N6_3.seeded w).ρL y = S w.xL w.ρL y := by
  unfold S
  have h1 := N7_1H.sum_filter_get (N6_3.seeded w).left (· = y)
  have h2 := N7_1H.sum_filter_get w.left (· = y)
  refine (h1.trans ?_).trans h2.symm
  show (((0, 0) :: w.left).map fun m => if m.1 = y then m.2 else 0).sum = _
  rw [List.map_cons, List.sum_cons]
  simp

theorem S_seeded_R (w : Word) (y : ℝ) :
    S (N6_3.seeded w).xR (N6_3.seeded w).ρR y = S w.xR w.ρR y := by
  unfold S
  have h1 := N7_1H.sum_filter_get (N6_3.seeded w).right (· = y)
  have h2 := N7_1H.sum_filter_get w.right (· = y)
  refine (h1.trans ?_).trans h2.symm
  show (((0, 0) :: w.right).map fun m => if m.1 = y then m.2 else 0).sum = _
  rw [List.map_cons, List.sum_cons]
  simp

theorem seeded_xL_zero (w : Word) : (N6_3.seeded w).xL ⟨0, by simp [N6_3.seeded]⟩ = 0 := rfl

theorem seeded_xR_zero (w : Word) : (N6_3.seeded w).xR ⟨0, by simp [N6_3.seeded]⟩ = 0 := rfl

theorem seeded_xL_succ (w : Word) (j : Fin w.left.length) :
    (N6_3.seeded w).xL ⟨j + 1, by simp [N6_3.seeded]⟩ = w.xL j := rfl

theorem seeded_xR_succ (w : Word) (j : Fin w.right.length) :
    (N6_3.seeded w).xR ⟨j + 1, by simp [N6_3.seeded]⟩ = w.xR j := rfl

theorem exists_xL_of_S {w : Word} {y : ℝ} (h : S w.xL w.ρL y ≠ 0) : ∃ j, w.xL j = y := by
  by_contra hn
  push Not at hn
  apply h
  unfold S
  rw [Finset.filter_false_of_mem fun j _ => hn j, Finset.sum_empty]

theorem exists_xR_of_S {w : Word} {y : ℝ} (h : S w.xR w.ρR y ≠ 0) : ∃ j, w.xR j = y := by
  by_contra hn
  push Not at hn
  apply h
  unfold S
  rw [Finset.filter_false_of_mem fun j _ => hn j, Finset.sum_empty]

theorem mem_marksF_L (w : Word) (j : Fin w.left.length) : w.xL j ∈ N7_1H.marksF w := by
  unfold N7_1H.marksF
  refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
  rw [List.mem_toFinset]
  exact List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩

theorem mem_marksF_R (w : Word) (j : Fin w.right.length) : w.xR j ∈ N7_1H.marksF w := by
  unfold N7_1H.marksF
  refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
  rw [List.mem_toFinset]
  exact List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩

/-! ### The jumps of the heights -/

section Jumps

open InteractingSLE.PiecewiseConstantBoundaryData

variable {k : ℝ} (hk : 0 < k) (w : Word)
include hk

theorem lam_ne : InteractingSLE.sleLambda k ≠ 0 := (InteractingSLE.Sec4.sleLambda_pos hk).ne'

theorem jump_neg {y : ℝ} (hy : y < 0) :
    rightLim (w.heights k) y - leftLim (w.heights k) y = InteractingSLE.sleLambda k * S w.xL w.ρL y := by
  have := InteractingSLE.Sec5.CfFinish.jump_force_of_neg k w.ρL w.ρR w.xL w.xR hy
  rw [Word.heights, this]
  rfl

theorem jump_pos {y : ℝ} (hy : 0 < y) :
    rightLim (w.heights k) y - leftLim (w.heights k) y = InteractingSLE.sleLambda k * S w.xR w.ρR y := by
  have := InteractingSLE.Sec5.CfFinish.jump_force_of_pos k w.ρL w.ρR w.xL w.xR hy
  rw [Word.heights, this]
  rfl

/-- The negative genuine jumps are the negative positions with nonzero weight. -/
theorem mem_SL {y : ℝ} :
    y ∈ (jumpSet (w.heights k) (N7_1H.marksF w)).filter (· < 0) ↔ y < 0 ∧ S w.xL w.ρL y ≠ 0 := by
  unfold jumpSet
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨-, hne⟩, hy⟩
    refine ⟨hy, fun h0 => hne ?_⟩
    have := jump_neg hk w hy
    rw [h0, mul_zero, sub_eq_zero] at this
    exact this.symm
  · rintro ⟨hy, hS⟩
    obtain ⟨j, rfl⟩ := exists_xL_of_S hS
    refine ⟨⟨mem_marksF_L w j, fun he => ?_⟩, hy⟩
    have := jump_neg hk w hy
    rw [he, sub_self] at this
    exact hS ((mul_eq_zero.1 this.symm).resolve_left (lam_ne hk))

/-- The positive genuine jumps are the positive positions with nonzero weight. -/
theorem mem_SR {y : ℝ} :
    y ∈ (jumpSet (w.heights k) (N7_1H.marksF w)).filter (0 < ·) ↔ 0 < y ∧ S w.xR w.ρR y ≠ 0 := by
  unfold jumpSet
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨-, hne⟩, hy⟩
    refine ⟨hy, fun h0 => hne ?_⟩
    have := jump_pos hk w hy
    rw [h0, mul_zero, sub_eq_zero] at this
    exact this.symm
  · rintro ⟨hy, hS⟩
    obtain ⟨j, rfl⟩ := exists_xR_of_S hS
    refine ⟨⟨mem_marksF_R w j, fun he => ?_⟩, hy⟩
    have := jump_pos hk w hy
    rw [he, sub_self] at this
    exact hS ((mul_eq_zero.1 this.symm).resolve_left (lam_ne hk))

theorem seed_L (hw : w.ordered) :
    -(leftLim (w.heights k) 0 + 0 * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1 =
      S w.xL w.ρL 0 := by
  have hl := InteractingSLE.Sec5.CfFinish.leftLim_force_of_nonpos k w.ρL w.ρR w.xL w.xR
    (le_refl (0 : ℝ))
  rw [Word.heights, hl, zero_mul, add_zero]
  have hlam := lam_ne hk
  have e : (∑ i ∈ univ.filter (fun i => 0 ≤ w.xL i), w.ρL i) = S w.xL w.ρL 0 := by
    unfold S
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    exact ⟨fun h => le_antisymm (hw.2.1 i) h, fun h => h.ge⟩
  rw [← e]
  field_simp
  ring

theorem seed_R (hw : w.ordered) :
    (rightLim (w.heights k) 0 + 0 * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1 =
      S w.xR w.ρR 0 := by
  have hl := InteractingSLE.Sec5.CfFinish.rightLim_force_of_nonneg k w.ρL w.ρR w.xL w.xR
    (le_refl (0 : ℝ))
  rw [Word.heights, hl, zero_mul, add_zero]
  have hlam := lam_ne hk
  have e : (∑ j ∈ univ.filter (fun j => w.xR j ≤ 0), w.ρR j) = S w.xR w.ρR 0 := by
    unfold S
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    exact ⟨fun h => le_antisymm h (hw.2.2.2 i), fun h => h.le⟩
  rw [← e]
  field_simp
  ring

end Jumps

/-! ### The flow-line word of a word -/

section Flow

open InteractingSLE.PiecewiseConstantBoundaryData

variable {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
include hk hw

/-- The flow-line word of `w`. -/
abbrev fw (k : ℝ) (w : Word) : Word := (N7_1H.stepsOf k w).word k 0 0

theorem XL_facts :
    (∀ i, ∃ j, (N6_3.seeded w).xL j =
        InteractingSLE.flowLineXL (w.heights k) (N7_1H.marksF w) 0 i) ∧
    (∀ i, InteractingSLE.flowLineRhoL k (w.heights k) (N7_1H.marksF w) 0 0 i =
        S (N6_3.seeded w).xL (N6_3.seeded w).ρL
          (InteractingSLE.flowLineXL (w.heights k) (N7_1H.marksF w) 0 i)) ∧
    (∀ j, S (N6_3.seeded w).xL (N6_3.seeded w).ρL ((N6_3.seeded w).xL j) ≠ 0 →
        ∃ i, InteractingSLE.flowLineXL (w.heights k) (N7_1H.marksF w) 0 i = (N6_3.seeded w).xL j) ∧
    (∀ i, InteractingSLE.flowLineXL (w.heights k) (N7_1H.marksF w) 0 i ≤ 0) := by
  set SL := (jumpSet (w.heights k) (N7_1H.marksF w)).filter (· < 0) with hSL
  have hmem : ∀ t : Fin SL.card, SL.orderEmbOfFin rfl t < 0 ∧
      S w.xL w.ρL (SL.orderEmbOfFin rfl t) ≠ 0 := fun t =>
    (mem_SL hk w).1 (SL.orderEmbOfFin_mem rfl t)
  refine ⟨fun i => ?_, fun i => ?_, fun j hj => ?_, fun i => ?_⟩
  · change Fin (SL.card + 1) at i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨⟨0, by simp [N6_3.seeded]⟩, rfl⟩
    · obtain ⟨j, hj⟩ := exists_xL_of_S (hmem (Fin.rev i)).2
      refine ⟨⟨j + 1, by simp [N6_3.seeded]⟩, ?_⟩
      show w.xL j = SL.orderEmbOfFin rfl (Fin.rev i) - 0
      rw [sub_zero, hj]
  · change Fin (SL.card + 1) at i
    refine Fin.cases ?_ (fun i => ?_) i
    · show -(leftLim (w.heights k) 0 + 0 * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1 =
        S (N6_3.seeded w).xL (N6_3.seeded w).ρL 0
      rw [seed_L hk w hw, S_seeded_L]
    · show (rightLim (w.heights k) (SL.orderEmbOfFin rfl (Fin.rev i)) -
          leftLim (w.heights k) (SL.orderEmbOfFin rfl (Fin.rev i))) / InteractingSLE.sleLambda k =
        S (N6_3.seeded w).xL (N6_3.seeded w).ρL (SL.orderEmbOfFin rfl (Fin.rev i) - 0)
      rw [jump_neg hk w (hmem _).1, sub_zero, S_seeded_L, mul_div_assoc,
        mul_div_cancel₀ _ (lam_ne hk)]
  · have hle : (N6_3.seeded w).xL j ≤ 0 := (N6_3.ordered_more hw).2.1 j
    rcases hle.lt_or_eq with hlt | heq
    · rw [S_seeded_L] at hj
      have hin : (N6_3.seeded w).xL j ∈ SL := (mem_SL hk w).2 ⟨hlt, hj⟩
      have hin' : _ ∈ (SL : Set ℝ) := hin
      rw [← Finset.range_orderEmbOfFin SL rfl] at hin'
      obtain ⟨t, ht⟩ := hin'
      refine ⟨(Fin.rev t).succ, ?_⟩
      show SL.orderEmbOfFin rfl (Fin.rev (Fin.rev t)) - 0 = _
      rw [Fin.rev_rev, sub_zero, ht]
    · exact ⟨(0 : Fin (SL.card + 1)), heq.symm⟩
  · change Fin (SL.card + 1) at i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact le_rfl
    · show SL.orderEmbOfFin rfl (Fin.rev i) - 0 ≤ 0
      rw [sub_zero]
      exact (hmem _).1.le

theorem XR_facts :
    (∀ i, ∃ j, (N6_3.seeded w).xR j =
        InteractingSLE.flowLineXR (w.heights k) (N7_1H.marksF w) 0 i) ∧
    (∀ i, InteractingSLE.flowLineRhoR k (w.heights k) (N7_1H.marksF w) 0 0 i =
        S (N6_3.seeded w).xR (N6_3.seeded w).ρR
          (InteractingSLE.flowLineXR (w.heights k) (N7_1H.marksF w) 0 i)) ∧
    (∀ j, S (N6_3.seeded w).xR (N6_3.seeded w).ρR ((N6_3.seeded w).xR j) ≠ 0 →
        ∃ i, InteractingSLE.flowLineXR (w.heights k) (N7_1H.marksF w) 0 i = (N6_3.seeded w).xR j) ∧
    (∀ i, 0 ≤ InteractingSLE.flowLineXR (w.heights k) (N7_1H.marksF w) 0 i) := by
  set SR := (jumpSet (w.heights k) (N7_1H.marksF w)).filter (0 < ·) with hSR
  have hmem : ∀ t : Fin SR.card, 0 < SR.orderEmbOfFin rfl t ∧
      S w.xR w.ρR (SR.orderEmbOfFin rfl t) ≠ 0 := fun t =>
    (mem_SR hk w).1 (SR.orderEmbOfFin_mem rfl t)
  refine ⟨fun i => ?_, fun i => ?_, fun j hj => ?_, fun i => ?_⟩
  · change Fin (SR.card + 1) at i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨⟨0, by simp [N6_3.seeded]⟩, rfl⟩
    · obtain ⟨j, hj⟩ := exists_xR_of_S (hmem i).2
      refine ⟨⟨j + 1, by simp [N6_3.seeded]⟩, ?_⟩
      show w.xR j = SR.orderEmbOfFin rfl i - 0
      rw [sub_zero, hj]
  · change Fin (SR.card + 1) at i
    refine Fin.cases ?_ (fun i => ?_) i
    · show (rightLim (w.heights k) 0 + 0 * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1 =
        S (N6_3.seeded w).xR (N6_3.seeded w).ρR 0
      rw [seed_R hk w hw, S_seeded_R]
    · show (rightLim (w.heights k) (SR.orderEmbOfFin rfl i) -
          leftLim (w.heights k) (SR.orderEmbOfFin rfl i)) / InteractingSLE.sleLambda k =
        S (N6_3.seeded w).xR (N6_3.seeded w).ρR (SR.orderEmbOfFin rfl i - 0)
      rw [jump_pos hk w (hmem _).1, sub_zero, S_seeded_R, mul_div_assoc,
        mul_div_cancel₀ _ (lam_ne hk)]
  · have hle : 0 ≤ (N6_3.seeded w).xR j := (N6_3.ordered_more hw).2.2.2 j
    rcases hle.lt_or_eq with hlt | heq
    · rw [S_seeded_R] at hj
      have hin : (N6_3.seeded w).xR j ∈ SR := (mem_SR hk w).2 ⟨hlt, hj⟩
      have hin' : _ ∈ (SR : Set ℝ) := hin
      rw [← Finset.range_orderEmbOfFin SR rfl] at hin'
      obtain ⟨t, ht⟩ := hin'
      refine ⟨t.succ, ?_⟩
      show SR.orderEmbOfFin rfl t - 0 = _
      rw [sub_zero, ht]
    · exact ⟨(0 : Fin (SR.card + 1)), heq⟩
  · change Fin (SR.card + 1) at i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact le_rfl
    · show 0 ≤ SR.orderEmbOfFin rfl i - 0
      rw [sub_zero]
      exact (hmem _).1.le

/-- **The flow-line word of an ordered word: ordered, same cumulatives, same chord.** -/
theorem norm_word : (fw k w).ordered ∧ (∀ s r, (fw k w).cum s r = w.cum s r) ∧
    chordal k (fw k w) = chordal k w := by
  obtain ⟨LM, LW, LR, LN⟩ := XL_facts hk hw
  obtain ⟨RM, RW, RR, RN⟩ := XR_facts hk hw
  set W := N6_3.seeded w with hWdef
  have hW : W.ordered := N6_3.ordered_more hw
  have exL := N5_2.word_xL (N7_1H.stepsOf k w) k 0 0
  have exR := N5_2.word_xR (N7_1H.stepsOf k w) k 0 0
  have erL := N5_2.word_ρL (N7_1H.stepsOf k w) k 0 0
  have erR := N5_2.word_ρR (N7_1H.stepsOf k w) k 0 0
  have hlL := N5_2.word_left_length (N7_1H.stepsOf k w) k 0 0
  have hlR := N5_2.word_right_length (N7_1H.stepsOf k w) k 0 0
  have hyL : StrictAnti (fw k w).xL := fun i i' h => by
    rw [exL]
    exact InteractingSLE.Theorem14.GW0.flowLineXL_lt _ _ _ h
  have hyR : StrictMono (fw k w).xR := fun i i' h => by
    rw [exR]
    exact InteractingSLE.Theorem14.GW0.flowLineXR_lt _ _ _ h
  have hord : (fw k w).ordered := by
    refine ⟨hyL.antitone, fun i => ?_, hyR.monotone, fun i => ?_⟩
    · rw [exL]
      exact LN _
    · rw [exR]
      exact RN _
  obtain ⟨eL, h1L, h2L, h3L⟩ := embL W.xL W.ρL (fw k w).xL (fw k w).ρL hyL
    (fun i => by rw [exL]; exact LM _) (fun i => by rw [erL, exL]; exact LW _)
    (fun j hj => by
      obtain ⟨i, hi⟩ := LR j hj
      refine ⟨Fin.cast hlL.symm i, ?_⟩
      rw [exL]
      exact (congrArg (InteractingSLE.flowLineXL (w.heights k) (N7_1H.marksF w) 0)
        (Fin.ext rfl)).trans hi)
  obtain ⟨eR, h1R, h2R, h3R⟩ := embR W.xR W.ρR (fw k w).xR (fw k w).ρR hyR
    (fun i => by rw [exR]; exact RM _) (fun i => by rw [erR, exR]; exact RW _)
    (fun j hj => by
      obtain ⟨i, hi⟩ := RR j hj
      refine ⟨Fin.cast hlR.symm i, ?_⟩
      rw [exR]
      exact (congrArg (InteractingSLE.flowLineXR (w.heights k) (N7_1H.marksF w) 0)
        (Fin.ext rfl)).trans hi)
  refine ⟨hord, fun s r => ?_, ?_⟩
  · have hf : ∀ (a b : ℝ), (if |a| ≤ r then b else 0) = (if |a| ≤ r then 1 else 0) * b :=
      fun a b => by split_ifs <;> ring
    rw [← N6_3.cum_more w s r]
    cases s
    · show (∑ i : Fin (fw k w).left.length, if |(fw k w).xL i| ≤ r then (fw k w).ρL i else 0) =
        ∑ i : Fin W.left.length, if |W.xL i| ≤ r then W.ρL i else 0
      exact (Finset.sum_congr rfl fun i _ => hf _ _).trans ((sum_emb (amClsL W.xL) (amXL W.xL)
        W.xL W.ρL (amXL_amClsL W.xL) _ _ eL h1L h2L h3L (fun a => if |a| ≤ r then 1 else 0)).trans
        (Finset.sum_congr rfl fun i _ => (hf _ _).symm))
    · show (∑ i : Fin (fw k w).right.length, if |(fw k w).xR i| ≤ r then (fw k w).ρR i else 0) =
        ∑ i : Fin W.right.length, if |W.xR i| ≤ r then W.ρR i else 0
      exact (Finset.sum_congr rfl fun i _ => hf _ _).trans ((sum_emb (amCls W.xR) (amPos W.xR)
        W.xR W.ρR (amPos_amCls W.xR) _ _ eR h1R h2R h3R (fun a => if |a| ≤ r then 1 else 0)).trans
        (Finset.sum_congr rfl fun i _ => (hf _ _).symm))
  · rw [chordal_merge hk hW hord eL eR h1L h1R h2L h2R h3L h3R, N6_3.chordal_more hk hw]

end Flow

end IGBlueprint.Lib.N7_1N
