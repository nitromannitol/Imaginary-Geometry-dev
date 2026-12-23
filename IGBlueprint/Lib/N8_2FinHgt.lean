import IGBlueprint.Lib.N8_2FinCong
import IGBlueprint.Lib.N8_1FinWall
import IGBlueprint.Lib.N7_3FinConn

/-!
# Node 8.2: the words at the start of the last piece

`cw k β p q l`: the word with the left mark `-p` of the avoidance weight, a right mark `q` of weight `β`
and the right marks `l`. `root_rel`: the word of a pass along a wall which vanishes up to `p`, seen from
the root `p`, is related to such a word. `site_first`: the first site of the pass is `p`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (heights_cum cum_right_cont not_spot spots cum_eq valid_iff val_eq
  passWord_heights change_steps sign_ne passWord_ordered lam_pos breaks_valid)
open IGBlueprint.Lib.N5_2Fin (limL limR limL_eq limR_eq mem_sites_word heights_value)

variable {k : ℝ}

theorem ne_of_finite {F : Set ℝ} (hF : F.Finite) (r : ℝ) : ∀ᶠ z in 𝓝[>] r, z ∉ F := by
  have h1 : ((F \ {r})ᶜ : Set ℝ) ∈ 𝓝 r := (hF.sdiff.isClosed).isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hr hzF
  exact hz ⟨hzF, ne_of_gt hr⟩

theorem ne_of_finite' {F : Set ℝ} (hF : F.Finite) (r : ℝ) : ∀ᶠ z in 𝓝[<] r, z ∉ F := by
  have h1 : ((F \ {r})ᶜ : Set ℝ) ∈ 𝓝 r := (hF.sdiff.isClosed).isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hr hzF
  exact hz ⟨hzF, ne_of_lt hr⟩

/-- Ordered words with the same heights have the same cumulatives. -/
theorem cum_of_heights (hk : 0 < k) {w v : Word} (hw : w.ordered) (hv : v.ordered) {F : Set ℝ}
    (hF : F.Finite) (h : ∀ y ∉ F, w.heights k y = v.heights k y) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    w.cum s r = v.cum s r := by
  have hfin : ((fun z : ℝ => s.sign * z) ⁻¹' (F ∪ spots w s ∪ spots v s)).Finite :=
    ((hF.union (Finset.finite_toSet _)).union (Finset.finite_toSet _)).preimage
      fun a _ b _ e => mul_left_cancel₀ (sign_ne s) e
  obtain ⟨z, h1, h2, h3, h4⟩ := ((cum_right_cont hw s r).and ((cum_right_cont hv s r).and
    ((ne_of_finite hfin r).and self_mem_nhdsWithin))).exists
  have hz : 0 < z := hr.trans_lt h4
  have hss : s.sign * (s.sign * z) = z := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  simp only [mem_preimage, mem_union, not_or, Finset.mem_coe] at h3
  have h5 := h _ h3.1.1
  rw [heights_cum hw s (by rw [hss]; exact hz) (not_spot h3.1.2),
    heights_cum hv s (by rw [hss]; exact hz) (not_spot h3.2), hss, h1, h2] at h5
  have h6 := mul_left_cancel₀ (mul_ne_zero (sign_ne s) (lam_pos hk).ne') h5
  linarith

/-- The word with a left mark at `-p` and the right marks `(q, β) :: l`. -/
def cw (k β p q : ℝ) (l : Marks) : Word := ⟨[(-p, avoid k)], (q, β) :: l⟩

variable {β p q : ℝ} {l : Marks}

theorem cw_ordered (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : l.Pairwise fun a b => a.1 < b.1)
    (hlq : ∀ m ∈ l, q ≤ m.1) : (cw k β p q l).ordered := by
  have h1 : ((q, β) :: l).Pairwise fun a b => a.1 ≤ b.1 :=
    List.pairwise_cons.2 ⟨fun m hm => hlq m hm, hl.imp fun h => h.le⟩
  have h2 : ∀ m ∈ (q, β) :: l, 0 ≤ m.1 := fun m hm => by
    rcases List.mem_cons.1 hm with rfl | h
    · exact hq
    · exact hq.trans (hlq m h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    have : i = j := Subsingleton.elim (α := Fin 1) i j
    rw [this]
  · intro i
    have h3 : (cw k β p q l).left.get i = (-p, avoid k) := by
      have := List.get_mem (cw k β p q l).left i
      simpa [cw] using this
    show ((cw k β p q l).left.get i).1 ≤ 0
    rw [h3]
    exact neg_nonpos.2 hp
  · intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · exact List.pairwise_iff_get.1 h1 i j hij
  · exact fun i => h2 _ (List.get_mem _ _)

theorem cw_left (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : l.Pairwise fun a b => a.1 < b.1)
    (hlq : ∀ m ∈ l, q ≤ m.1) (r : ℝ) :
    (cw k β p q l).cum .left r = if p ≤ r then avoid k else 0 := by
  rw [cum_eq (cw_ordered hp hq hl hlq)]
  simp [cw, Word.atSide, Side.sign, Side.select]

theorem cw_right (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : l.Pairwise fun a b => a.1 < b.1)
    (hlq : ∀ m ∈ l, q ≤ m.1) (r : ℝ) :
    (cw k β p q l).cum .right r = (((q, β) :: l).map fun m => if m.1 ≤ r then m.2 else 0).sum := by
  rw [cum_eq (cw_ordered hp hq hl hlq)]
  simp [cw, Word.atSide, Side.sign, Side.select]

theorem avoid_nonpos (hk : ordinary k) : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]

theorem avoid_gt (hk : ordinary k) : -2 < avoid k := by unfold avoid; linarith [hk.1]

theorem cw_opp (hk : ordinary k) (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : l.Pairwise fun a b => a.1 < b.1)
    (hlq : ∀ m ∈ l, q ≤ m.1) (r : ℝ) : avoid k ≤ (cw k β p q l).cum .left r := by
  rw [cw_left hp hq hl hlq]
  split_ifs
  exacts [le_rfl, avoid_nonpos hk]

theorem sum_none {l : Marks} {r : ℝ} (h : ∀ m ∈ l, r < m.1) :
    (l.map fun m => if m.1 ≤ r then m.2 else 0).sum = 0 := by
  rw [show (l.map fun m => if m.1 ≤ r then m.2 else 0) = l.map fun _ => (0 : ℝ) from
    List.map_congr_left fun m hm => ite_eq_right (not_le.2 (h m hm))]
  simp

theorem cw_ready (hk : ordinary k) (hβ : -2 < β) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hl : l.Pairwise fun a b => a.1 < b.1) (hlq : ∀ m ∈ l, q < m.1) : (cw k β p q l).ready := by
  have hlq' : ∀ m ∈ l, q ≤ m.1 := fun m hm => (hlq m hm).le
  refine N5_2Fin.ready_of_cum (cw_ordered hp hq hl hlq') fun s => ?_
  cases s
  · exact (avoid_gt hk).trans_le (cw_opp hk hp hq hl hlq' 0)
  · rw [cw_right hp hq hl hlq', List.map_cons, List.sum_cons,
      sum_none fun m hm => hq.trans_lt (hlq m hm)]
    dsimp only
    split_ifs <;> linarith

/-! ### The word of a pass seen from its first site -/

section Root

variable {v : Wall}

theorem root_heights (hk : 0 < k) (hv : v.valid) (hp : 0 < p) (hq : 0 ≤ q)
    (hl : l.Pairwise fun a b => a.1 < b.1) (hlq : ∀ m ∈ l, q ≤ m.1)
    (h0 : ∀ r, 0 ≤ r → r < p → v.val r = 0)
    (h1 : ∀ y, 0 < y → v.val (y + p) = 2 + (((q, β) :: l).map fun m => if m.1 ≤ y then m.2 else 0).sum) :
    ∃ F : Set ℝ, F.Finite ∧ ∀ y ∉ F, (passWord k .right v).heights k (y + p) = (cw k β p q l).heights k y ∧
      ((passWord k .right v).atNewRoot k p).heights k y = (cw k β p q l).heights k y := by
  have ho := cw_ordered (k := k) (β := β) hp.le hq hl hlq
  set w := passWord k .right v with hw
  set F₁ : Set ℝ := {0, -p} ∪ (spots (cw k β p q l) .right ∪ spots (cw k β p q l) .left) ∪
    (fun y => |y + p|) ⁻¹' ((v.steps.map Prod.fst).toFinset : Set ℝ) with hF₁
  set F₂ : Set ℝ := insert 0 ((fun y : ℝ => y + p) ⁻¹' (w.breaks : Set ℝ)) with hF₂
  have hf1 : F₁.Finite := by
    refine ((toFinite _).union ((Finset.finite_toSet _).union (Finset.finite_toSet _))).union ?_
    have h2 : ((fun y => |y + p|) ⁻¹' ((v.steps.map Prod.fst).toFinset : Set ℝ)) ⊆
        (fun y => y + p) ⁻¹' ((v.steps.map Prod.fst).toFinset : Set ℝ) ∪
          (fun y => -(y + p)) ⁻¹' ((v.steps.map Prod.fst).toFinset : Set ℝ) := fun y hy => by
      rcases abs_choice (y + p) with h | h
      · exact .inl (by simpa only [mem_preimage, h] using hy)
      · exact .inr (by simpa only [mem_preimage, h] using hy)
    refine (((Finset.finite_toSet _).preimage (add_left_injective p).injOn).union
      ((Finset.finite_toSet _).preimage ?_)).subset h2
    exact (neg_injective.comp (add_left_injective p)).injOn
  have hf2 : F₂.Finite := ((Finset.finite_toSet _).preimage (add_left_injective p).injOn).insert 0
  refine ⟨F₁ ∪ F₂, hf1.union hf2, fun y hy => ?_⟩
  rw [mem_union, not_or, hF₁, mem_union, not_or, mem_union, not_or, mem_union, not_or] at hy
  obtain ⟨⟨⟨h2, h3, h4⟩, h5⟩, h6⟩ := hy
  rw [hF₂] at h6
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h2 h6
  have e2 : (w.atNewRoot k p).heights k y = w.heights k (y + p) := by
    have h9 := heights_value hk (breaks_valid w k) p 0 h6.1 h6.2
    rw [zero_mul, add_zero] at h9
    exact h9
  have hyp : y + p ≠ 0 := fun h => h2.2 (by linarith)
  have hst : ∀ m ∈ v.steps, m.1 ≠ |y + p| := fun m hm e => h5 (by
    show |y + p| ∈ ((v.steps.map Prod.fst).toFinset : Set ℝ)
    rw [← e]
    exact Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hm)))
  obtain ⟨g1, g2⟩ := passWord_heights (k := k) (s := .right) hv hyp hst
  have key : w.heights k (y + p) = (cw k β p q l).heights k y := by
    simp only [Side.sign, one_mul] at g1 g2
    rcases lt_or_gt_of_ne h2.1 with hy0 | hy0
    · have h7 : 0 < Side.left.sign * y := by simp only [Side.sign]; linarith
      rw [heights_cum ho .left h7 (not_spot h4), cw_left hp.le hq hl hlq]
      simp only [Side.sign, neg_mul, one_mul]
      rcases lt_or_gt_of_ne hyp with h8 | h8
      · rw [ite_eq_left (by linarith)]
        exact g2 h8
      · rw [ite_eq_right (by linarith), show w.heights k (y + p) = _ from g1 h8, abs_of_pos h8,
          h0 _ h8.le (by linarith)]
        ring
    · have h7 : 0 < Side.right.sign * y := by simpa only [Side.sign, one_mul] using hy0
      have h8 : 0 < y + p := by linarith
      rw [heights_cum ho .right h7 (not_spot h3), cw_right hp.le hq hl hlq,
        show w.heights k (y + p) = _ from g1 h8, abs_of_pos h8, h1 y hy0]
      simp only [Side.sign, one_mul]
      ring
  exact ⟨key, e2.trans key⟩

/-- **The word of a pass seen from its first site.** -/
theorem root_rel (hk : ordinary k) (hv : v.valid) (hβ : -2 < β) (hp : 0 < p) (hq : 0 ≤ q)
    (hl : l.Pairwise fun a b => a.1 < b.1) (hlq : ∀ m ∈ l, q < m.1 ∧ m.2 ≠ 0)
    (h0 : ∀ r, 0 ≤ r → r < p → v.val r = 0)
    (h1 : ∀ y, 0 < y → v.val (y + p) = 2 + (((q, β) :: l).map fun m => if m.1 ≤ y then m.2 else 0).sum) :
    Rel k .right ((passWord k .right v).atNewRoot k p) (cw k β p q l) := by
  have hlq' : ∀ m ∈ l, q ≤ m.1 := fun m hm => (hlq m hm).1.le
  have ho := cw_ordered (k := k) (β := β) hp.le hq hl hlq'
  have ho' : ((passWord k .right v).atNewRoot k p).ordered := N5_2.word_ordered _ _ _ _
  obtain ⟨F, hF, hh⟩ := root_heights hk.1 hv hp hq hl hlq' h0 h1
  have hcum : ∀ s r, 0 ≤ r → ((passWord k .right v).atNewRoot k p).cum s r = (cw k β p q l).cum s r :=
    fun s r hr => cum_of_heights hk.1 ho' ho hF (fun y hy => (hh y hy).2) s hr
  refine ⟨ho', ho, hcum, fun r hr => ?_, fun x hx => ?_⟩
  · rw [hcum _ r hr]
    exact cw_opp hk hp.le hq hl hlq' r
  · have hx : 0 < x := by simpa [Side.ray, Side.sign] using hx
    have hcr : ∀ r, 0 ≤ r → ((passWord k .right v).atNewRoot k p).cum .right r = _ := fun r hr =>
      (hcum .right r hr).trans (cw_right hp.le hq hl hlq' r)
    by_cases hxq : x ≤ q
    · refine .inr fun r hr hrx => ?_
      rw [abs_of_pos hx] at hrx
      rw [hcr r hr, List.map_cons, List.sum_cons, sum_none fun m hm => (hrx.trans hxq).trans_lt (hlq m hm).1]
      dsimp only
      split_ifs <;> linarith
    · have hxq := not_le.1 hxq
      left
      -- the heights on the two sides of `x`
      set S := ((q, β) :: l) with hS
      have hSp : S.Pairwise fun a b => a.1 < b.1 := List.pairwise_cons.2 ⟨fun m hm => (hlq m hm).1, hl⟩
      set b := (passWord k .right v).heights k with hb
      have hval : ∀ z, 0 < z → z ∉ F → z ∉ (spots (cw k β p q l) .right : Set ℝ) → b (z + p) =
          lam k * (1 + (S.map fun m => if m.1 ≤ z then m.2 else 0).sum) := fun z hz hzF hzs => by
        rw [show b (z + p) = _ from (hh z hzF).1, heights_cum ho .right (by simpa [Side.sign] using hz) (not_spot hzs),
          cw_right hp.le hq hl hlq']
        simp only [Side.sign, one_mul]
        rfl
      have hfin := hF.union (Finset.finite_toSet (spots (cw k β p q l) .right))
      have hR : limR b (x + p) = lam k * (1 + (S.map fun m => if m.1 ≤ x then m.2 else 0).sum) := by
        refine limR_eq ?_
        have h2 : Tendsto (fun z => z - p) (𝓝[>] (x + p)) (𝓝[>] x) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have := (continuous_sub_right p).tendsto (x + p)
            rw [add_sub_cancel_right] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with z hz
            exact lt_sub_iff_add_lt.2 (mem_Ioi.1 hz)
        filter_upwards [h2.eventually ((ne_of_finite hfin x).and ((N7_3Fin.val_right ⟨0, S⟩ x).and
          self_mem_nhdsWithin))] with z ⟨h3, h4, h5⟩
        rw [mem_union, not_or] at h3
        have h6 := hval (z - p) (hx.trans h5) h3.1 h3.2
        rw [sub_add_cancel] at h6
        rw [h6]
        rw [val_eq, val_eq] at h4
        simp only [zero_add] at h4
        rw [h4]
      have hL : limL b (x + p) = lam k * (1 + (S.map fun m => if m.1 < x then m.2 else 0).sum) := by
        refine limL_eq ?_
        have h2 : Tendsto (fun z => z - p) (𝓝[<] (x + p)) (𝓝[<] x) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have := (continuous_sub_right p).tendsto (x + p)
            rw [add_sub_cancel_right] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with z hz
            exact sub_lt_iff_lt_add.2 (mem_Iio.1 hz)
        filter_upwards [h2.eventually ((ne_of_finite' hfin x).and ((prior_left ⟨0, S⟩ x).and
          (nhdsWithin_le_nhds (Ioi_mem_nhds hx))))] with z ⟨h3, h4, h5⟩
        rw [mem_union, not_or] at h3
        have h6 := hval (z - p) h5 h3.1 h3.2
        rw [sub_add_cancel] at h6
        rw [h6]
        rw [val_eq, N7_3Fin.prior_eq] at h4
        simp only [zero_add] at h4
        rw [h4]
      have hj := jump_eq hSp x
      have hx' : ¬ x = 0 := hx.ne'
      have e1 : x ∈ ((passWord k .right v).atNewRoot k p).sites .right ↔
          limL b (x + p) ≠ limR b (x + p) := by
        have h2 : x ∈ ((passWord k .right v).atNewRoot k p).sites .right ↔ x = 0 ∨
          (0 < Side.right.sign * x ∧ limL b (x + p) ≠ limR b (x + p) ∧
            x + p ∈ (passWord k .right v).breaks) := mem_sites_word
        rw [h2]
        refine ⟨fun h => (h.resolve_left hx').2.1, fun h => .inr ⟨by simpa [Side.sign] using hx, h, ?_⟩⟩
        by_contra hn
        have h4 := breaks_valid (passWord k .right v) k _ hn
        exact h ((limL_eq (nhdsWithin_le_nhds h4)).trans (limR_eq (nhdsWithin_le_nhds h4)).symm)
      rw [e1, hL, hR]
      constructor
      · intro h2
        by_contra hn
        have h3 : ∀ m ∈ S, m.1 ≠ x := fun m hm e => hn ⟨m.2, by rw [← e]; exact hm⟩
        exact h2 (by rw [hj.2 h3])
      · rintro ⟨d, hd⟩ h2
        have hd : (x, d) ∈ S := hd
        have h3 := hj.1 _ hd rfl
        have h4 := mul_left_cancel₀ (lam_pos hk.1).ne' h2
        have h5 : d = 0 := by dsimp only at h3; linarith
        rcases List.mem_cons.1 hd with h6 | h6
        · exact hxq.ne' (congrArg Prod.fst h6)
        · exact (hlq _ h6).2 h5

/-- **The first site of a pass.** -/
theorem site_first {S : Marks} {d : ℝ} (hv : (⟨0, (p, d) :: S⟩ : Wall).valid) :
    ¬ (passWord k .right ⟨0, (p, d) :: S⟩).ready ∧ sit .right (passWord k .right ⟨0, (p, d) :: S⟩) ≠ ∅ ∧
      nxt .right (passWord k .right ⟨0, (p, d) :: S⟩) = p := by
  obtain ⟨h1, h2⟩ := (valid_iff _).1 hv
  have hp : 0 < p := h2 _ List.mem_cons_self
  have h3 : ∀ m ∈ S, p < m.1 := (List.pairwise_cons.1 h1).1
  have e : (passWord k .right ⟨0, (p, d) :: S⟩).right = (0, -2) :: (p, d) :: S := by
    unfold passWord
    rw [change_steps hv]
    simp [Side.select, Wall.marks, Side.sign]
  have hsit : sit .right (passWord k .right ⟨0, (p, d) :: S⟩) = {x | ∃ m ∈ (p, d) :: S, m.1 = x} := by
    ext x
    constructor
    · rintro ⟨⟨b, hb⟩, hx⟩
      have hb : (x, b) ∈ (passWord k .right ⟨0, (p, d) :: S⟩).right := hb
      rw [e] at hb
      rcases List.mem_cons.1 hb with h4 | h4
      · have h5 : x = 0 := congrArg Prod.fst h4
        simp [Side.ray, h5] at hx
      · exact ⟨_, h4, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      refine ⟨⟨m.2, ?_⟩, ?_⟩
      · show (m.1, m.2) ∈ (passWord k .right ⟨0, (p, d) :: S⟩).right
        rw [e]
        exact List.mem_cons_of_mem _ hm
      · simpa [Side.ray, Side.sign] using h2 m hm
  have hmem : p ∈ sit .right (passWord k .right ⟨0, (p, d) :: S⟩) := by
    rw [hsit]; exact ⟨_, List.mem_cons_self, rfl⟩
  refine ⟨fun h => ?_, nonempty_iff_ne_empty.1 ⟨p, hmem⟩, ?_⟩
  · have h4 := ((N42_1Fin.ready_iff).1 h).2 .right
    rw [cum_eq h.1] at h4
    have h5 : (((passWord k .right ⟨0, (p, d) :: S⟩).atSide .right).map fun m =>
        if Side.right.sign * m.1 ≤ 0 then m.2 else 0).sum = -2 := by
      show ((passWord k .right ⟨0, (p, d) :: S⟩).right.map _).sum = -2
      rw [e, List.map_cons, List.sum_cons]
      have h6 := sum_none (l := (p, d) :: S) (r := 0) h2
      simp only [Side.sign, one_mul, le_refl, ite_true]
      rw [h6, add_zero]
    linarith
  · unfold nxt
    have h4 : sInf (abs '' sit .right (passWord k .right ⟨0, (p, d) :: S⟩)) = p := by
      refine IsLeast.csInf_eq ⟨⟨p, hmem, abs_of_pos hp⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [hsit] at hx
      obtain ⟨m, hm, rfl⟩ := hx
      rw [abs_of_pos (h2 m hm)]
      rcases List.mem_cons.1 hm with rfl | h4
      · exact le_rfl
      · exact (h3 m h4).le
    rw [h4]
    simp [Side.sign]

end Root

end IGBlueprint.Lib.N8_2Fin
