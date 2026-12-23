import IGBlueprint.Lib.N69_2FinVal
import IGBlueprint.Lib.N64_4FinHgt
import IGBlueprint.Lib.N47_2FinWalWrd

/-!
# Node 69.2: the word of a copy is legal

`mid_val`: the heights of a copy, without the angle: above `-λ - P/2` on the right, below `λ` on the left. `wrd_legal`: the inward word of a copy is legal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (hf)

variable {a : Arrival} {i : ℕ}

/-- `legal_of` of 62.5 without the upper bound for the parameter. -/
theorem legal_of' {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) {F : Set ℝ} (hF : F.Finite)
    (h : ∀ x ∉ F, (0 < x → -lam k < b.value x) ∧ (x < 0 → b.value x < lam k)) : (b.word k 0 0).legal := by
  have hl : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  refine ⟨N5_2.word_ordered b k 0 0, fun s r hr => ?_⟩
  have hfin : ∀ y : ℝ, (F \ {y})ᶜ ∈ 𝓝 y := fun y => (hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  cases s
  · have h1 := N5_2Fin.cum_left_lim (k := k) hk hb 0 0 hr
    rw [zero_mul, add_zero, add_zero] at h1
    obtain ⟨z, ⟨⟨-, h2⟩, h3⟩, h4⟩ := (((N5_2Fin.eventually_limL hb (-r)).and (nhdsWithin_le_nhds (hfin (-r)))).and self_mem_nhdsWithin).exists
    have h4 : z < -r := h4
    have h5 := (h z fun h' => h3 ⟨h', h4.ne⟩).2 (by linarith)
    rw [h2, ← h1] at h5
    nlinarith
  · have h1 := N5_2Fin.cum_right_lim (k := k) hk hb 0 0 hr
    rw [zero_mul, add_zero, add_zero] at h1
    obtain ⟨z, ⟨⟨-, h2⟩, h3⟩, h4⟩ := (((N5_2Fin.eventually_limR hb r).and (nhdsWithin_le_nhds (hfin r))).and self_mem_nhdsWithin).exists
    have h4 : r < z := h4
    have h5 := (h z fun h' => h3 ⟨h', h4.ne'⟩).1 (by linarith)
    rw [h2, ← h1] at h5
    nlinarith

/-- The heights of the slit. -/
theorem slit_cases (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) {c d : ℝ} (hc : ∀ y ∉ a.b.changes, a.b.value y + a.θ * chi a.k ∈ Ioo c d)
    {v : ℝ} (hv : v ∉ a.slitData.changes) :
    (v < a.port .left ∧ a.slitData.value v ∈ Ioo c d) ∨ (a.port .right < v ∧ a.slitData.value v ∈ Ioo c d) ∨
    (v ∈ Ioo (a.port .left) a.seam ∧ a.slitData.value v = lam a.k - period a.k + a.index * period a.k) ∨
    (v ∈ Ioo a.seam (a.port .right) ∧ a.slitData.value v = -lam a.k + a.index * period a.k) := by
  have hv' : v ∉ insert a.corners.1 (insert a.seam (insert a.corners.2 (a.angleData.changes.image a.oldVertex))) := hv
  simp only [Finset.mem_insert, not_or] at hv'
  obtain ⟨h1, h2, h3, h4⟩ := hv'
  have hm : a.corners.1 < a.seam ∧ a.seam < a.corners.2 := hz.mid
  have hgen : v < a.corners.1 ∨ a.corners.2 < v → a.slitData.value v ∈ Ioo c d := fun h => by
    have h7 : v ∉ Icc (a.port .left) (a.port .right) := fun h' => by
      rcases h with h6 | h6
      · exact absurd h'.1 (not_le.2 h6)
      · exact absurd h'.2 (not_le.2 h6)
    have h8 : (value (a.stem.hydroChart (realPt v))).re ∉ a.b.changes := fun h' => h4 (Finset.mem_image.2 ⟨_, h', N62_7Fin.old_eq hz h7 rfl⟩)
    show (if v < a.corners.1 ∨ a.corners.2 < v then _ else _) ∈ _
    rw [ite_eq_left h]
    exact hc _ h8
  have hin : a.corners.1 < v → v < a.corners.2 → a.slitData.value v = arriveHeight a.k a.index (if v < a.seam then .left else .right) := fun h h' =>
    ite_eq_right (not_or.2 ⟨not_lt.2 h.le, not_lt.2 h'.le⟩)
  rcases lt_or_gt_of_ne h1 with h | h
  · exact Or.inl ⟨h, hgen (Or.inl h)⟩
  rcases lt_or_gt_of_ne h3 with h' | h'
  · rcases lt_or_gt_of_ne h2 with h5 | h5
    · refine Or.inr (Or.inr (Or.inl ⟨⟨h, h5⟩, ?_⟩))
      rw [hin h h', ite_eq_left h5]; rfl
    · refine Or.inr (Or.inr (Or.inr ⟨⟨h5, h'⟩, ?_⟩))
      rw [hin h h', ite_eq_right (not_lt.2 h5.le)]; rfl
  · exact Or.inr (Or.inl ⟨h', hgen (Or.inr h')⟩)

/-- What is used about the numbers. -/
structure Nums (l P : ℝ) : Prop where
  lam : 0 < l
  per : 0 < P

/-- **The heights of a copy on the two sides of its source.** -/
theorem mid_val (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hn : Nums (lam a.k) (period a.k)) (hi : i ≤ a.index.natAbs) (hg : gapV a i ≠ 0)
    (hc : ∀ y ∉ a.b.changes, a.b.value y + a.θ * chi a.k ∈ Ioo (-lam a.k - period a.k / 2) (lam a.k)) {y : ℝ} (hf : fin a i y)
    (hy : imR a i y ∉ a.slitData.changes) :
    (0 < y → -lam a.k - period a.k / 2 < a.slitData.value (imR a i y) - turnN a i y * period a.k) ∧
    (y < 0 → a.slitData.value (imR a i y) - turnN a i y * period a.k < lam a.k) := by
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have hl := hn.lam
  have hP := hn.per
  have hs := slit_cases hz hc hy
  revert hs
  generalize hV : a.slitData.value (imR a i y) = V
  generalize hv : imR a i y = v
  intro hs
  unfold imR at hv
  by_cases hlast : i = a.index.natAbs
  · -- the last copy
    have h0 : turnN a i y = 0 := by
      unfold turnN turnV
      rw [ite_eq_left hlast]; split_ifs <;> omega
    rw [h0, Int.cast_zero, zero_mul, sub_zero]
    rw [ite_eq_left hlast] at hv
    unfold srcV at hv
    rcases lt_trichotomy a.index 0 with h | h | h
    · have hi0 : i ≠ 0 := by omega
      have hn1 : (a.index : ℝ) ≤ -1 := by exact_mod_cast (by omega : a.index ≤ -1)
      rw [ite_eq_right hi0, ite_eq_left h] at hv
      have h5 : (a.index:ℝ) * period a.k ≤ -period a.k := by nlinarith
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ => h2.1, fun _ => h2.2⟩
      · exact ⟨fun _ => h2.1, fun _ => h2.2⟩
      · exact ⟨fun h => by linarith [h1.2, hm.2], fun _ => by linarith⟩
      · exact ⟨fun h => by linarith [h1.2], fun _ => by linarith⟩
    · have hi0 : i = 0 := by omega
      rw [ite_eq_left hi0] at hv
      have h5 : (a.index:ℝ) = 0 := by rw [h]; simp
      rw [h5] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ => h2.1, fun _ => h2.2⟩
      · exact ⟨fun _ => h2.1, fun _ => h2.2⟩
      · exact ⟨fun h => by linarith [h1.2], fun _ => by linarith⟩
      · exact ⟨fun _ => by linarith, fun h => by linarith [h1.1]⟩
    · have hi0 : i ≠ 0 := by omega
      have hn1 : (1:ℝ) ≤ a.index := by exact_mod_cast (by omega : 1 ≤ a.index)
      rw [ite_eq_right hi0, ite_eq_right (by omega : ¬ a.index < 0)] at hv
      have h5 : period a.k ≤ (a.index:ℝ) * period a.k := by nlinarith
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ => h2.1, fun _ => h2.2⟩
      · exact ⟨fun _ => h2.1, fun _ => h2.2⟩
      · exact ⟨fun _ => by linarith, fun h => by linarith [h1.1]⟩
      · exact ⟨fun _ => by linarith, fun h => by linarith [h1.1]⟩
  · rw [ite_eq_right hlast] at hv
    have h0 : gapV a i + y ≠ 0 := fun h1 => hf.resolve_left hlast (by linarith)
    have hv1 : v - clsV a = -(gapV a i * gapV a i) / (gapV a i + y) := by
      rw [← hv]
      have : clsV a = gapV a i + srcV a i := by unfold gapV; ring
      rw [this]; field_simp; ring
    have hv2 : v - srcV a i = gapV a i * y / (gapV a i + y) := by rw [← hv]; ring
    have hgg : 0 < gapV a i * gapV a i := mul_self_pos.2 hg
    have hneg : -(gapV a i * gapV a i) < 0 := by linarith
    unfold turnN turnV
    rw [ite_eq_right hlast]
    have hge : gapV a i = clsV a - srcV a i := rfl
    unfold clsV at hv1 hge
    by_cases hi1 : a.index < 0
    · -- to the east
      have hsrc : a.seam ≤ srcV a i ∧ (srcV a i = a.seam ∧ i = 0 ∨ srcV a i = a.port .right ∧ 1 ≤ i) := by
        unfold srcV
        by_cases h : i = 0
        · rw [ite_eq_left h]; exact ⟨le_rfl, Or.inl ⟨rfl, h⟩⟩
        · rw [ite_eq_right h, ite_eq_left hi1]; exact ⟨hm.2.le, Or.inr ⟨rfl, by omega⟩⟩
      rw [ite_eq_left hi1] at hv1 hge ⊢
      have hgn : gapV a i < 0 := by rw [hge]; linarith [hsrc.1]
      have e2 : ¬ (0 < gapV a i ∧ y + gapV a i < 0) := fun h => by linarith [h.1]
      rw [ite_eq_right e2]
      have ht : (a.index:ℝ) + i ≤ -1 := by exact_mod_cast (by omega : a.index + (i:ℤ) ≤ -1)
      have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
      have hiP : 0 ≤ (i:ℝ) * period a.k := mul_nonneg hi0 hP.le
      have htP : ((a.index:ℝ) + i) * period a.k ≤ -period a.k := by nlinarith
      rcases lt_or_gt_of_ne h0 with h3 | h3
      · have e1 : ¬ (gapV a i < 0 ∧ 0 < y + gapV a i) := fun h => by linarith [h.2]
        rw [ite_eq_right e1]
        have hvl : 0 < v - a.port .left := by rw [hv1]; exact div_pos_of_neg_of_neg hneg h3
        push_cast
        constructor
        · intro hy0
          have hvs : 0 < v - srcV a i := by rw [hv2]; exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hgn hy0) h3
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · linarith
          · linarith [h2.1]
          · linarith [h1.2, hsrc.1]
          · rcases hsrc.2 with ⟨h6, h7⟩ | ⟨h6, h7⟩
            · rw [h2, h7]; push_cast; nlinarith
            · linarith [h1.2]
        · intro hy0
          have hvs : v - srcV a i < 0 := by rw [hv2]; exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hgn hy0) h3
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · linarith
          · rcases hsrc.2 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> linarith [hm.2]
          · rw [h2]; nlinarith
          · rw [h2]; nlinarith
      · have e1 : gapV a i < 0 ∧ 0 < y + gapV a i := ⟨hgn, by linarith⟩
        rw [ite_eq_left e1]
        have hvl : v - a.port .left < 0 := by rw [hv1]; exact div_neg_of_neg_of_pos hneg h3
        push_cast
        refine ⟨fun _ => ?_, fun h => by linarith⟩
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · nlinarith [h2.1]
        · linarith [hm.1, hm.2]
        · linarith [h1.1]
        · linarith [h1.1, hm.1]
    · -- to the west
      have hidx : 1 ≤ a.index := by omega
      have hsrc : srcV a i ≤ a.seam ∧ (srcV a i = a.seam ∧ i = 0 ∨ srcV a i = a.port .left ∧ 1 ≤ i) := by
        unfold srcV
        by_cases h : i = 0
        · rw [ite_eq_left h]; exact ⟨le_rfl, Or.inl ⟨rfl, h⟩⟩
        · rw [ite_eq_right h, ite_eq_right hi1]; exact ⟨hm.1.le, Or.inr ⟨rfl, by omega⟩⟩
      rw [ite_eq_right hi1] at hv1 hge ⊢
      have hgn : 0 < gapV a i := by rw [hge]; linarith [hsrc.1]
      have e1 : ¬ (gapV a i < 0 ∧ 0 < y + gapV a i) := fun h => by linarith [h.1]
      rw [ite_eq_right e1]
      have ht : (1:ℝ) ≤ (a.index:ℝ) - i := by exact_mod_cast (by omega : 1 ≤ a.index - (i:ℤ))
      have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
      have hiP : 0 ≤ (i:ℝ) * period a.k := mul_nonneg hi0 hP.le
      have htP : period a.k ≤ ((a.index:ℝ) - i) * period a.k := by nlinarith
      rcases lt_or_gt_of_ne h0 with h3 | h3
      · have e2 : 0 < gapV a i ∧ y + gapV a i < 0 := ⟨hgn, by linarith⟩
        rw [ite_eq_left e2]
        have hvl : 0 < v - a.port .right := by rw [hv1]; exact div_pos_of_neg_of_neg hneg h3
        push_cast
        refine ⟨fun h => by linarith, fun _ => ?_⟩
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · linarith [hm.1, hm.2]
        · nlinarith [h2.2]
        · linarith [h1.2, hm.2]
        · linarith [h1.2]
      · have e2 : ¬ (0 < gapV a i ∧ y + gapV a i < 0) := fun h => by linarith [h.2]
        rw [ite_eq_right e2]
        have hvl : v - a.port .right < 0 := by rw [hv1]; exact div_neg_of_neg_of_pos hneg h3
        push_cast
        constructor
        · intro hy0
          have hvs : 0 < v - srcV a i := by rw [hv2]; exact div_pos (mul_pos hgn hy0) h3
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hsrc.2 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> linarith [hm.1]
          · linarith
          · rcases hsrc.2 with ⟨h6, h7⟩ | ⟨h6, h7⟩
            · linarith [h1.2]
            · have h8 : (1:ℝ) ≤ i := by exact_mod_cast h7
              rw [h2]; nlinarith
          · rw [h2]; nlinarith
        · intro hy0
          have hvs : v - srcV a i < 0 := by rw [hv2]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hgn hy0) h3
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · linarith [h2.2]
          · linarith
          · rcases hsrc.2 with ⟨h6, h7⟩ | ⟨h6, h7⟩
            · rw [h2, h7]; push_cast; nlinarith
            · linarith [h1.1]
          · linarith [h1.1, hsrc.1]

/-- **The inward word of a copy is legal.** -/
theorem wrd_legal {K : ℝ} (hK : narrow K) (hk : a.k = dual K) (hθ : a.θ = Side.right.θ) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam)
    (hb : a.b.valid) (hi : i ≤ a.index.natAbs) (hg : gapV a i ≠ 0)
    (hc : ∀ y ∉ a.b.changes, a.b.value y + a.θ * chi a.k ∈ Ioo (-lam a.k - period a.k / 2) (lam a.k)) : (wrdV a i K).legal := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨h1, h2, -⟩ := N64_4Fin.per_facts hK
  have hl := N64_4Fin.lam_dual hK
  have hp : π * chi (dual K) = period (dual K) / 2 := by unfold period; ring
  have ht : a.θ * chi a.k = -(period (dual K) / 4) := by
    rw [hθ, hk]; unfold Side.θ Side.sign period; simp; ring
  have hv := stp_valid hz hb hg
  have hv' : ((stp a i).exchangeBanks (π * chi (dual K))).valid := by
    rw [N47_2Fin.Wal.ret_eq]; exact N19_1Cor.retS_valid hv
  refine legal_of' hK0 hv' (F := ((stp a i).exchangeBanks (π * chi (dual K))).changes) (Finset.finite_toSet _) fun x hx => ?_
  have hx' : x ∉ insert 0 ((stp a i).changes.image fun x => -x⁻¹) := hx
  simp only [Finset.mem_insert, not_or] at hx'
  have hy : -x⁻¹ ∉ (stp a i).changes := fun h => hx'.2 (Finset.mem_image.2 ⟨_, h, by rw [inv_neg, inv_inv, neg_neg]⟩)
  obtain ⟨hf, -⟩ := fin_off hy
  have hm := mid_val hz (hk ▸ ⟨h1, h2⟩) hi hg hc hf fun h => hy (stp_changes hg hf h)
  have hval : ((stp a i).exchangeBanks (π * chi (dual K))).value x = -(stp a i).value (-x⁻¹) + (if x < 0 then -(π * chi (dual K)) else π * chi (dual K)) := rfl
  rw [hval, stp_val hg hf, ht, hp, hl]
  rw [hk] at hm ⊢
  constructor
  · intro h
    rw [ite_eq_right (not_lt.2 h.le)]
    linarith [hm.2 (neg_neg_of_pos (inv_pos.2 h))]
  · intro h
    rw [ite_eq_left h]
    linarith [hm.1 (neg_pos.2 (inv_lt_zero.2 h))]

end IGBlueprint.Lib.N69_2Fin
