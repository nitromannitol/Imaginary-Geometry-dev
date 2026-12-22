import IGBlueprint.Lib.N44_1FinFilArc
import IGBlueprint.Lib.N44_1FinCut

/-!
# Node 44.1, FillStep: the order of the seeds

The cut at the seed `i` splits the disc of radius two into `bef a i` (next to `-2`) and `aft a i` (next to `2`). Different cuts share
only end pieces, so these sides are nested and the order of the seeds is strict and dense (`strictDense_before`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint
open InteractingSLE.Foundations.ThetaCurve (IsArcFrom arc arcInt)

/-- The side of the opening at the seed `i`. -/
abbrev bef (a : Side → ℕ → Curve) (i : ℕ) : Set ℂ := early (a .left i) (a .right i)

/-- The side of the closing at the seed `i`. -/
def aft (a : Side → ℕ → Curve) (i : ℕ) : Set ℂ := connectedComponentIn (ball (0 : ℂ) 2 \ cutX a i) 1

theorem Split.compB {X B C : Set ℂ} {p q x : ℂ} (h : Split 2 X B C p q) (hx : x ∈ B) : connectedComponentIn (ball 0 2 \ X) x = B := by
  have hB : B ⊆ ball 0 2 \ X := h.cover ▸ subset_union_left
  refine Subset.antisymm ?_ (h.preB.subset_connectedComponentIn hx hB)
  have h1 := connectedComponentIn_subset (ball (0 : ℂ) 2 \ X) x
  exact h.sideB isPreconnected_connectedComponentIn (h1.trans sdiff_subset) (disjoint_left.2 fun y hy => (h1 hy).2)
    (mem_connectedComponentIn (hB hx)) hx

/-- Two cuts of which the first is, off the second, on one side of it. -/
theorem nest {X B C X' B' C' : Set ℂ} {p q p' q' e : ℂ} (S : Split 2 X B C p q) (S' : Split 2 X' B' C' p' q') (h : (X ∩ ball 0 2) \ X' ⊆ B')
    (he : e ∈ C) (he' : e ∈ C') : C' ⊆ C ∧ B ⊆ B' ∧ Disjoint B X' := by
  have hC' : C' ⊆ ball 0 2 \ X' := S'.cover ▸ subset_union_right
  have hB : B ⊆ ball 0 2 \ X := S.cover ▸ subset_union_left
  have h1 : C' ⊆ C := S.symm.sideB S'.preC (hC'.trans sdiff_subset)
    (disjoint_left.2 fun y hy hy' => disjoint_left.1 S'.disj (h ⟨⟨hy', (hC' hy).1⟩, (hC' hy).2⟩) hy) he' he
  have h2 : Disjoint B X' := disjoint_left.2 fun y hy hy' => by
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 (closure_mono h1 (S'.clC hy')) B S.openB hy
    exact disjoint_left.1 S.disj hw hw'
  refine ⟨h1, fun y hy => ?_, h2⟩
  have h3 : y ∈ B' ∪ C' := by rw [S'.cover]; exact ⟨(hB hy).1, disjoint_left.1 h2 hy⟩
  exact h3.resolve_right fun h4 => disjoint_left.1 S.disj hy (h1 h4)

variable {z : SeedList} {a : Side → ℕ → Curve}

namespace Legs

variable (L : Legs z a)
include L

/-- The two arms as one arc across the disc. -/
theorem exists_arc (i : ℕ) : ∃ w : ℝ → ℂ, IsArcFrom w (pro (a .left i) 2) (pro (a .right i) 2) ∧ arc w = cutX a i ∧
    arcInt w ⊆ ball 0 2 := by
  have hc := L.continuous_pro
  let w : ℝ → ℂ := fun t => if t ≤ 1 / 2 then pro (a .left i) (2 - 4 * t) else pro (a .right i) (4 * t - 2)
  have hl : ∀ {t : ℝ}, t ≤ 1 / 2 → w t = pro (a .left i) (2 - 4 * t) := fun ht => ite_eq_left ht
  have hr : ∀ {t : ℝ}, 1 / 2 ≤ t → w t = pro (a .right i) (4 * t - 2) := fun {t} ht => by
    rcases ht.eq_or_lt with h | h
    · rw [← h, hl le_rfl]; norm_num
      rw [L.pro_zero, L.pro_zero]
    · exact ite_eq_right (not_le.2 h)
  have hw : Continuous w := by
    refine Continuous.if_le ((hc _ _).comp (by fun_prop)) ((hc _ _).comp (by fun_prop)) continuous_id continuous_const fun t ht => ?_
    subst ht; norm_num
    rw [L.pro_zero, L.pro_zero]
  have mixed : ∀ {t u : ℝ}, 0 ≤ t → t ≤ 1 / 2 → 1 / 2 ≤ u → u ≤ 1 → w t = w u → t = u := by
    intro t u h0 h1 h2 h3 h
    rw [hl h1, hr h2] at h
    obtain ⟨-, h4, h5⟩ := L.cross' .left i i (t := 2 - 4 * t) (u := 4 * u - 2) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ h
    linarith
  refine ⟨w, ⟨hw.continuousOn, ?_, by rw [hl (by norm_num)]; norm_num, by rw [hr (by norm_num)]; norm_num⟩, ?_, ?_⟩
  · intro t ht u hu h
    rcases le_total t (1 / 2) with h1 | h1 <;> rcases le_total u (1 / 2) with h2 | h2
    · rw [hl h1, hl h2] at h
      have := L.inj_pro .left i (x₁ := 2 - 4 * t) (x₂ := 2 - 4 * u) ⟨by linarith, by linarith [ht.1]⟩
        ⟨by linarith, by linarith [hu.1]⟩ h
      linarith
    · exact mixed ht.1 h1 h2 hu.2 h
    · exact (mixed hu.1 h2 h1 ht.2 h.symm).symm
    · rw [hr h1, hr h2] at h
      have := L.inj_pro .right i (x₁ := 4 * t - 2) (x₂ := 4 * u - 2) ⟨by linarith, by linarith [ht.2]⟩
        ⟨by linarith, by linarith [hu.2]⟩ h
      linarith
  · unfold cutX; rw [ext_eq, ext_eq]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases le_total t (1 / 2) with h1 | h1
      · left; rw [hl h1]; exact ⟨_, ⟨by linarith, by linarith [ht.1]⟩, rfl⟩
      · right; rw [hr h1]; exact ⟨_, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨(2 - t) / 4, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
        rw [hl (by linarith [ht.1])]; congr 1; ring
      · refine ⟨(2 + t) / 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        rw [hr (by linarith [ht.1])]; congr 1; ring
  · have hn : ∀ s : Side, ∀ t : ℝ, t < 2 → ‖pro (a s i) t‖ < 2 := fun s t ht => by
      rcases le_total t 1 with h | h
      · exact (L.norm_low s i h).trans_lt one_lt_two
      · rw [L.norm_high s i h]; exact ht
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_ball_zero_iff]
    rcases le_total t (1 / 2) with h1 | h1
    · rw [hl h1]; exact hn _ _ (by linarith [ht.1])
    · rw [hr h1]; exact hn _ _ (by linarith [ht.2])

/-- The real points outside the open unit disc are not on a cut. -/
theorem real_off (i : ℕ) {r : ℝ} (hr : 1 ≤ |r|) : (r : ℂ) ∉ cutX a i := by
  have key : ∀ s : Side, (r : ℂ) ∉ ext (a s i) := fun s h => by
    rw [ext_eq] at h
    obtain ⟨t, ht, h⟩ := h
    have h0 : (pro (a s i) t).im = 0 := by rw [h]; exact Complex.ofReal_im r
    rcases lt_or_ge t 1 with h1 | h1
    · rcases L.norm_lt s i ht.1 h1 with h2 | h2
      · rw [h, Complex.norm_real, Real.norm_eq_abs] at h2; linarith
      · rw [h0] at h2; linarith
    · have := L.im_high s i h1; rw [h0] at this; linarith
  rintro (h | h)
  · exact key _ h
  · exact key _ h

theorem split_all (i : ℕ) : Split 2 (cutX a i) (bef a i) (aft a i) (-2) 2 ∧ -1 ∈ bef a i ∧ 1 ∈ aft a i := by
  obtain ⟨w, hw, hX, hin⟩ := L.exists_arc i
  have hl : ∀ z : ℂ, ell (-2) 2 z = 4 * z.im := fun z => by
    unfold ell; simp; ring
  have i1 := L.im_high .left i one_le_two
  have i2 := L.im_high .right i one_le_two
  simp only [Side.sign] at i1 i2
  obtain ⟨B, C, S⟩ := split_of (p := -2) (q := 2) hw (L.norm_high _ _ one_le_two) (L.norm_high _ _ one_le_two) hin (by simp) (by simp)
    (by rw [hl]; linarith) (by rw [hl]; linarith)
  rw [hX] at S
  -- the two real segments
  have seg : ∀ e : ℝ, |e| = 1 → IsPreconnected ((fun r : ℝ => ((e * r : ℝ) : ℂ)) '' Ico 1 2) ∧
      (fun r : ℝ => ((e * r : ℝ) : ℂ)) '' Ico 1 2 ⊆ ball 0 2 ∧ Disjoint ((fun r : ℝ => ((e * r : ℝ) : ℂ)) '' Ico 1 2) (cutX a i) ∧
      ((e * 2 : ℝ) : ℂ) ∈ closure ((fun r : ℝ => ((e * r : ℝ) : ℂ)) '' Ico 1 2) ∧
      ((e : ℝ) : ℂ) ∈ (fun r : ℝ => ((e * r : ℝ) : ℂ)) '' Ico 1 2 := by
    intro e he
    have hc : Continuous fun r : ℝ => ((e * r : ℝ) : ℂ) := by fun_prop
    refine ⟨isPreconnected_Ico.image _ hc.continuousOn, ?_, disjoint_left.2 ?_, ?_, ⟨1, ⟨le_rfl, one_lt_two⟩, by simp⟩⟩
    · rintro _ ⟨r, hr, rfl⟩
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, he, one_mul, abs_of_pos (by linarith [hr.1])]
      exact hr.2
    · rintro _ ⟨r, hr, rfl⟩
      exact L.real_off i (by rw [abs_mul, he, one_mul, abs_of_pos (by linarith [hr.1])]; exact hr.1)
    · refine image_closure_subset_closure_image hc ⟨2, ?_, rfl⟩
      rw [closure_Ico (by norm_num)]; exact ⟨one_le_two, le_rfl⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := seg (-1) (by simp)
  obtain ⟨b1, b2, b3, b4, b5⟩ := seg 1 (by simp)
  have m1 : (-1 : ℂ) ∈ B := by
    rcases S.side a1 a2 a3 with h | h
    · have := h a5; push_cast at this; exact this
    · refine absurd (closure_mono h a4) ?_
      have := S.pC; push_cast; norm_num; exact this
  have m2 : (1 : ℂ) ∈ C := by
    rcases S.side b1 b2 b3 with h | h
    · refine absurd (closure_mono h b4) ?_
      have := S.qB; push_cast; norm_num; exact this
    · have := h b5; push_cast at this; exact this
  have e1 : bef a i = B := S.compB m1
  have e2 : aft a i = C := by
    have := S.symm.compB m2
    exact this
  rw [e1, e2]
  exact ⟨S, m1, m2⟩

theorem split (i : ℕ) : Split 2 (cutX a i) (bef a i) (aft a i) (-2) 2 := (L.split_all i).1

theorem seed_mem (i : ℕ) : seed z i ∈ cutX a i :=
  Or.inl (by rw [ext_eq, ← L.pro_zero .left i]; exact ⟨0, ⟨le_rfl, zero_le_two⟩, rfl⟩)

theorem seed_off {i j : ℕ} (h : i ≠ j) : seed z i ∉ cutX a j := by
  have key : ∀ s : Side, seed z i ∉ ext (a s j) := fun s hs => by
    rw [ext_eq] at hs
    obtain ⟨t, ht, e⟩ := hs
    have e' : pro (a s j) t = pro (a s.opp i) 0 := by rw [e, L.pro_zero]
    exact h (L.cross' s j i ht ⟨le_rfl, zero_le_two⟩ e').1.symm
  rintro (h | h)
  · exact key _ h
  · exact key _ h

theorem seed_ball (i : ℕ) : seed z i ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.2 ((L.seed_norm i).trans one_lt_two)

theorem ext_ball (s : Side) (i : ℕ) : ext (a s i) ∩ ball 0 2 = pro (a s i) '' Ico 0 2 := by
  rw [ext_eq]
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hx⟩
    refine ⟨t, ⟨ht.1, ht.2.lt_of_ne fun h => ?_⟩, rfl⟩
    have := mem_ball_zero_iff.1 hx
    rw [L.norm_high s i (by linarith), h] at this
    exact lt_irrefl _ this
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, mem_ball_zero_iff.2 ?_⟩
    rcases le_total t 1 with h | h
    · exact (L.norm_low s i h).trans_lt one_lt_two
    · rw [L.norm_high s i h]; exact ht.2

/-- **A cut without another one is connected**, since they share only end pieces. -/
theorem diff_conn {i j : ℕ} (h : i ≠ j) : IsPreconnected ((cutX a i ∩ ball 0 2) \ cutX a j) := by
  have key : ∀ s : Side, IsPreconnected ((ext (a s i) ∩ ball 0 2) \ cutX a j) := fun s => by
    have e : (ext (a s i) ∩ ball 0 2) \ cutX a j = pro (a s i) '' {t ∈ Ico (0 : ℝ) 2 | pro (a s i) t ∉ cutX a j} := by
      rw [L.ext_ball]
      ext x
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hx⟩; exact ⟨t, ⟨ht, hx⟩, rfl⟩
      · rintro ⟨t, ⟨ht, hx⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, hx⟩
    rw [e]
    refine IsPreconnected.image ?_ _ (L.continuous_pro s i).continuousOn
    refine OrdConnected.isPreconnected ⟨fun t ht u hu r hr => ⟨⟨ht.1.1.trans hr.1, hr.2.trans_lt hu.1.2⟩, fun hx => hu.2 ?_⟩⟩
    have hr2 : r ∈ Icc (0 : ℝ) 2 := ⟨ht.1.1.trans hr.1, (hr.2.trans_lt hu.1.2).le⟩
    have same : pro (a s i) r ∈ ext (a s j) → pro (a s i) u ∈ ext (a s j) := fun hy => by
      rw [ext_eq] at hy
      obtain ⟨v, hv, e'⟩ := hy
      have h1 : pro (a s i) u ∈ pro (a s i) '' Icc r 2 := ⟨u, ⟨hr.2, hu.1.2.le⟩, rfl⟩
      rw [L.tree' s i j hr2 hv e'.symm] at h1
      rw [ext_eq]
      exact image_mono (Icc_subset_Icc_left hv.1) h1
    have other : pro (a s i) r ∉ ext (a s.opp j) := fun hy => by
      rw [ext_eq] at hy
      obtain ⟨v, hv, e'⟩ := hy
      exact h (L.cross' s i j hr2 hv e'.symm).1
    cases s
    · rcases hx with hx | hx
      · exact Or.inl (same hx)
      · exact (other hx).elim
    · rcases hx with hx | hx
      · exact (other hx).elim
      · exact Or.inr (same hx)
  have hs : ∀ s : Side, seed z i ∈ (ext (a s i) ∩ ball 0 2) \ cutX a j := fun s =>
    ⟨⟨by rw [ext_eq, ← L.pro_zero s i]; exact ⟨0, ⟨le_rfl, zero_le_two⟩, rfl⟩, L.seed_ball i⟩, L.seed_off h⟩
  show IsPreconnected (((ext (a .left i) ∪ ext (a .right i)) ∩ ball 0 2) \ cutX a j)
  rw [union_inter_distrib_right, union_sdiff_distrib]
  exact IsPreconnected.union _ (hs .left) (hs .right) (key .left) (key .right)

/-! ### The order -/

theorem before_iff {i j : ℕ} : before z a i j ↔ seed z i ∈ bef a j := ⟨fun h => h.2, fun h => ⟨L.seed_half i, h⟩⟩

theorem side_cases {i j : ℕ} (h : i ≠ j) : seed z i ∈ bef a j ∨ seed z i ∈ aft a j := by
  have h1 : seed z i ∈ bef a j ∪ aft a j := by rw [(L.split j).cover]; exact ⟨L.seed_ball i, L.seed_off h⟩
  exact h1

theorem not_both {i j : ℕ} (h : seed z i ∈ bef a j) (h' : seed z i ∈ aft a j) : False := disjoint_left.1 (L.split j).disj h h'

theorem side_of {i j : ℕ} (h : i ≠ j) {T T' : Set ℂ} {p q : ℂ} (S : Split 2 (cutX a j) T T' p q) (hT : seed z i ∈ T) :
    (cutX a i ∩ ball 0 2) \ cutX a j ⊆ T :=
  S.sideB (L.diff_conn h) (sdiff_subset.trans inter_subset_right) (disjoint_left.2 fun _ hx => hx.2)
    ⟨⟨L.seed_mem i, L.seed_ball i⟩, L.seed_off h⟩ hT

/-- **Nested sides.** -/
theorem nested {i j : ℕ} (h : i ≠ j) (hb : seed z i ∈ bef a j) :
    aft a j ⊆ aft a i ∧ bef a i ⊆ bef a j ∧ Disjoint (bef a i) (cutX a j) ∧ Disjoint (aft a j) (cutX a i) ∧ seed z j ∈ aft a i := by
  have h1 := L.side_of h (L.split j) hb
  obtain ⟨n1, n2, n3⟩ := nest (L.split i) (L.split j) h1 (L.split_all i).2.2 (L.split_all j).2.2
  have h3 : seed z j ∉ bef a i := fun h4 => disjoint_left.1 n3 h4 (L.seed_mem j)
  refine ⟨n1, n2, n3, disjoint_left.2 fun x hx hx' => ?_, (L.side_cases h.symm).resolve_left h3⟩
  have hx2 : x ∈ ball (0 : ℂ) 2 \ cutX a j := (L.split j).cover ▸ Or.inr hx
  exact disjoint_left.1 (L.split j).disj (h1 ⟨⟨hx', hx2.1⟩, hx2.2⟩) hx

theorem dual {i j : ℕ} (h : i ≠ j) (hb : seed z i ∈ aft a j) : seed z j ∈ bef a i := by
  have h1 := L.side_of h (L.split j).symm hb
  obtain ⟨-, -, n3⟩ := nest (L.split i).symm (L.split j).symm h1 (L.split_all i).2.1 (L.split_all j).2.1
  exact (L.side_cases h.symm).resolve_right fun h4 => disjoint_left.1 n3 h4 (L.seed_mem j)

theorem irrefl (i : ℕ) : seed z i ∉ bef a i := fun h => by
  have : seed z i ∈ ball (0 : ℂ) 2 \ cutX a i := (L.split i).cover ▸ Or.inl h
  exact this.2 (L.seed_mem i)

theorem irrefl' (i : ℕ) : seed z i ∉ aft a i := fun h => by
  have : seed z i ∈ ball (0 : ℂ) 2 \ cutX a i := (L.split i).cover ▸ Or.inr h
  exact this.2 (L.seed_mem i)

theorem before_aft {i j : ℕ} : before z a i j ↔ seed z j ∈ aft a i := by
  rw [L.before_iff]
  constructor
  · intro h
    exact (L.nested (fun e => L.irrefl i (by rw [← e] at h; exact h)) h).2.2.2.2
  · intro h
    exact L.dual (fun e => L.irrefl' i (by rw [e] at h; exact h)) h

theorem ne_of_before {i j : ℕ} (h : before z a i j) : i ≠ j := fun e => L.irrefl i (by
  have := L.before_iff.1 h; rw [← e] at this; exact this)

/-- The seeds are dense in the unit disc. -/
theorem exists_seed {O : Set ℂ} (hO : IsOpen O) {x : ℂ} (hx : x ∈ O) (hx' : ‖x‖ ≤ 1) : ∃ l, seed z l ∈ O := by
  have h1 : x ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hx'
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h1 O hO hx
  have h2 : y ∈ cayley '' half := ⟨N5_3Fin.ofRound y, N5_3Fin.ofRound_mem_half hy', N5_3Fin.toRound_ofRound y⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := h2
  have h3 : ContinuousWithinAt (fun u : ℂ => cayley (pt u)) H v :=
    (N5_3Fin.continuousOn_toRound.mono subset_closure).comp OnePoint.continuous_coe.continuousOn (fun u hu => ⟨u, hu, rfl⟩) v hv
  have h4 : ContinuousAt (fun u : ℂ => cayley (pt u)) v := h3.continuousAt (N1_1.isOpen_H.mem_nhds hv)
  obtain ⟨_, h5, l, rfl⟩ := mem_closure_iff_nhds.1 (L.seeds.1.2 hv) _ (h4 (hO.mem_nhds hy))
  exact ⟨l, h5⟩

theorem seed_le (i : ℕ) : ‖seed z i‖ ≤ 1 := (L.seed_norm i).le

/-- A seed near the seed `i` on a given side of its cut. -/
theorem near_seed (i : ℕ) {O T : Set ℂ} (hO : IsOpen O) (hx : seed z i ∈ O) (hT : IsOpen T) (hc : cutX a i ⊆ closure T) :
    ∃ l, seed z l ∈ O ∧ seed z l ∈ T := by
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (hc (L.seed_mem i)) (O ∩ ball 0 1) (hO.inter isOpen_ball)
    ⟨hx, mem_ball_zero_iff.2 (L.seed_norm i)⟩
  exact L.exists_seed (hO.inter hT) ⟨hy.1, hy'⟩ (mem_ball_zero_iff.1 hy.2).le

/-- **The order of the seeds is strict and dense.** -/
theorem strictDense_before : strictDense (before z a) := by
  refine ⟨fun i h => L.irrefl i (L.before_iff.1 h), fun i j l h1 h2 => ?_, fun i j h => ?_, fun i j h => ?_, fun i => ?_⟩
  · exact L.before_iff.2 ((L.nested (L.ne_of_before h2) (L.before_iff.1 h2)).2.1 (L.before_iff.1 h1))
  · rcases L.side_cases h with h1 | h1
    · exact Or.inl (L.before_iff.2 h1)
    · exact Or.inr (L.before_aft.2 h1)
  · obtain ⟨l, h1, h2⟩ := L.near_seed i (L.split j).openB (L.before_iff.1 h) (L.split i).openC (L.split i).clC
    exact ⟨l, L.before_aft.2 h2, L.before_iff.2 h1⟩
  · obtain ⟨j, -, h1⟩ := L.near_seed i isOpen_univ trivial (L.split i).openB (L.split i).clB
    obtain ⟨l, -, h2⟩ := L.near_seed i isOpen_univ trivial (L.split i).openC (L.split i).clC
    exact ⟨j, l, L.before_iff.2 h1, L.before_aft.2 h2⟩

end Legs

end IGBlueprint.Lib.N44_1Fin
