import IGBlueprint.Lib.N77_3FinFirstSid
import IGBlueprint.Lib.N5_1Full

/-!
# Node 77.3, first clause: a word without small weights beyond the gap

`gap_step`: let `F` be an inclusion with its gap on the side `s.opp`, and let `v` be a legal word whose weights on
that side have total zero and whose marks there, except the origin, are not in the image of `F`. Then there is a legal
word `w`, with the marks of `v` on the side `s` read through `F`, whose chord has an image dominated by the chord of `v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.N6_4Fin IGBlueprint.Lib.N13_2Fin
open IGBlueprint.Lib.N8_1Fin (mvM)
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_sq)

variable {s : Side} {F : SphereMap} {a b k : ℝ}

/-- A word with given lists of marks. -/
def onSides (f : Side → Marks) : Word := ⟨f .left, f .right⟩

theorem onSides_atSide (f : Side → Marks) (e : Side) : (onSides f).atSide e = f e := by cases e <;> rfl

theorem total_list (w : Word) (e : Side) : w.total e = ((w.atSide e).map Prod.snd).sum := by
  unfold Word.total
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (w.atSide e) fun p => p.2

theorem ordered_of {w : Word} (h1 : ∀ e, ∀ m ∈ w.atSide e, 0 ≤ e.sign * m.1)
    (h2 : ∀ e, (w.atSide e).Pairwise fun m m' => e.sign * m.1 ≤ e.sign * m'.1) : w.ordered := by
  have p : ∀ e : Side, ∀ i j : Fin (w.atSide e).length, i ≤ j →
      e.sign * ((w.atSide e).get i).1 ≤ e.sign * ((w.atSide e).get j).1 := fun e i j hij => by
    rcases hij.eq_or_lt with h | h
    · rw [h]
    · exact List.pairwise_iff_get.1 (h2 e) i j h
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · have := p .left i j hij
    simp only [Side.sign, neg_one_mul, neg_le_neg_iff] at this
    exact this
  · have := h1 .left _ (List.get_mem w.left i)
    simp only [Side.sign, neg_one_mul] at this
    show (w.left.get i).1 ≤ 0
    linarith
  · have := p .right i j hij
    simp only [Side.sign, one_mul] at this
    exact this
  · have := h1 .right _ (List.get_mem w.right i)
    simp only [Side.sign, one_mul] at this
    exact this

theorem pairwise_of {w : Word} (hw : w.ordered) (e : Side) :
    (w.atSide e).Pairwise fun m m' => e.sign * m.1 ≤ e.sign * m'.1 := by
  refine List.pairwise_iff_get.2 fun i j hij => ?_
  cases e
  · have := hw.1 (show (i : Fin w.left.length) ≤ j from hij.le)
    simp only [Side.sign, neg_one_mul, neg_le_neg_iff]
    exact this
  · have := hw.2.2.1 (show (i : Fin w.right.length) ≤ j from hij.le)
    simp only [Side.sign, one_mul]
    exact this

section Move

variable {T : ℝ ≃o ℝ} (h0 : T 0 = 0)
include h0

theorem symm_zero : T.symm 0 = 0 := T.injective (by rw [T.apply_symm_apply, h0])

theorem side_symm {e : Side} {x : ℝ} (hx : 0 ≤ e.sign * x) : 0 ≤ e.sign * T.symm x := by
  cases e
  · simp only [Side.sign, neg_one_mul] at hx ⊢
    have := T.symm.monotone (show x ≤ 0 by linarith)
    rw [symm_zero h0] at this; linarith
  · simp only [Side.sign, one_mul] at hx ⊢
    have := T.symm.monotone hx
    rwa [symm_zero h0] at this

theorem side_move {e : Side} {x : ℝ} (hx : 0 ≤ e.sign * x) : 0 ≤ e.sign * T x := by
  cases e
  · simp only [Side.sign, neg_one_mul] at hx ⊢
    have := T.monotone (show x ≤ 0 by linarith)
    rw [h0] at this; linarith
  · simp only [Side.sign, one_mul] at hx ⊢
    have := T.monotone hx
    rwa [h0] at this

omit h0 in
theorem symm_le {e : Side} {x y : ℝ} (h : e.sign * x ≤ e.sign * y) : e.sign * T.symm x ≤ e.sign * T.symm y := by
  cases e
  · simp only [Side.sign, neg_one_mul, neg_le_neg_iff] at h ⊢
    exact T.symm.monotone h
  · simp only [Side.sign, one_mul] at h ⊢
    exact T.symm.monotone h

theorem abs_le_iff {e : Side} {m y : ℝ} (hm : 0 ≤ e.sign * m) (hy : 0 ≤ e.sign * y) :
    |T.symm m| ≤ |y| ↔ |m| ≤ |T y| := by
  rw [abs_side (side_symm h0 hm), abs_side hy, abs_side hm, abs_side (side_move h0 hy)]
  cases e
  · simp only [Side.sign, neg_one_mul, neg_le_neg_iff]
    exact (T.le_symm_apply).trans Iff.rfl
  · simp only [Side.sign, one_mul]
    exact T.symm_apply_le

theorem cum_symm {w v : Word} (hv : v.ordered) {e : Side} (hw : w.atSide e = mvM T.symm (v.atSide e)) {y : ℝ}
    (hy : 0 ≤ e.sign * y) : w.cum e |y| = v.cum e |T y| := by
  rw [N14_1.cum_list', N14_1.cum_list', hw, mvM, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  simp only [Function.comp_apply]
  exact if_congr (abs_le_iff h0 (side_nonneg hv hm) hy) rfl rfl

end Move

/-- **A legal word whose partial sum is zero from `a` on: the chord misses the ray from `a` on.** -/
theorem miss_ray (hk : ordinary k) {w : Word} (hw : w.legal) {e : Side} (ha : 0 < a)
    (h : ∀ r, a ≤ r → w.cum e r = 0) :
    ∀ᵐ c ∂chordal k w, ∀ y, a ≤ e.sign * y → realPt y ∉ c.trace := by
  have hσ : e.sign * e.sign = 1 := sign_sq _
  have hav : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  have h1 := N14_2.ordinary_polar hk hw (x := e.sign * a) (mul_ne_zero (N7_3Fin.sign_ne _) ha.ne')
  have hJ : OpenReading w e {y | a < e.sign * y} 0 := by
    refine ⟨isOpen_lt continuous_const (continuous_const.mul continuous_id), ?_, fun y hy => ?_, fun y hy => ?_⟩
    · have e1 : {y | a < e.sign * y} = (fun x => e.sign * x) '' Ioi a := by
        ext y
        constructor
        · intro hy; exact ⟨e.sign * y, hy, by simp only; rw [← mul_assoc, hσ, one_mul]⟩
        · rintro ⟨x, hx, rfl⟩
          show a < e.sign * (e.sign * x)
          rw [← mul_assoc, hσ, one_mul]; exact hx
      rw [e1]
      exact isConnected_Ioi.image _ (continuous_const.mul continuous_id).continuousOn
    · exact ha.trans hy
    · have hy' : a < e.sign * y := hy
      exact h _ (by rw [abs_side (ha.trans hy').le]; exact hy'.le)
  have h2 := Lib.N5_1Full.n5_1_full k w e _ 0 hk (N5_2.ready_of_legal hw) hJ hav
  filter_upwards [h1, h2] with c h3 h4 y hy hyc
  rcases hy.eq_or_lt with h5 | h5
  · refine h3 ?_
    show realPt (e.sign * a) ∈ c.trace
    rw [h5, ← mul_assoc, hσ, one_mul]; exact hyc
  · exact disjoint_left.1 h4 (show realPt y ∈ c.trace from hyc) h5

/-- **One gap.** -/
theorem gap_step (hk : ordinary k) {T : ℝ ≃o ℝ} (hF : Inc s F T a b) {v : Word} (hv : v.legal)
    (ht : v.total s.opp = 0) (hm : ∀ m ∈ v.atSide s.opp, m.1 ≠ 0 → realPt m.1 ∉ F '' closure half) :
    ∃ w : Word, w.legal ∧ w.atSide s = mvM T.symm (v.atSide s) ∧
      (v.cum s.opp 0 = 0 → ∀ m ∈ w.atSide s.opp, m.2 = 0) ∧ (chordal k w).map (fun c => c.map F) ≪ chordal k v := by
  have ha := hF.incl.apos
  have hab := hF.incl.ab
  have hne : s.opp ≠ s := by cases s <;> simp [Side.opp]
  have hse : ∀ e : Side, e = s ∨ e = s.opp := fun e => by cases e <;> cases s <;> simp [Side.opp]
  set σ := v.cum s.opp 0 with hσ0
  have hσ : -2 < σ := hv.2 _ 0 le_rfl
  have hsq : s.opp.sign * s.opp.sign = 1 := sign_sq _
  set w := onSides fun e => if e = s then mvM T.symm (v.atSide s) else [(0, σ), (s.opp.sign * a, -σ)] with hw
  have w1 : w.atSide s = mvM T.symm (v.atSide s) := by rw [hw, onSides_atSide, ite_eq_left rfl]
  have w2 : w.atSide s.opp = [(0, σ), (s.opp.sign * a, -σ)] := by rw [hw, onSides_atSide, ite_eq_right hne]
  have hord : w.ordered := by
    refine ordered_of (fun e m hm' => ?_) fun e => ?_
    · rcases hse e with rfl | rfl
      · rw [w1] at hm'
        obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm'
        exact side_symm hF.zero (side_nonneg hv.1 hn)
      · rw [w2] at hm'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
        rcases hm' with rfl | rfl
        · simp
        · simp only
          rw [← mul_assoc, hsq, one_mul]; exact ha.le
    · rcases hse e with rfl | rfl
      · rw [w1]
        exact List.pairwise_map.2 ((pairwise_of hv.1 _).imp fun h => symm_le h)
      · rw [w2]
        refine List.pairwise_pair.2 ?_
        simp only [mul_zero]
        rw [← mul_assoc, hsq, one_mul]; exact ha.le
  have c2 : ∀ r, 0 ≤ r → w.cum s.opp r = if a ≤ r then 0 else σ := fun r hr => by
    have e1 : |s.opp.sign * a| = a := by rw [abs_side (e := s.opp)] <;> rw [← mul_assoc, hsq, one_mul]; exact ha.le
    rw [N14_1.cum_list', w2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_zero, hr, ite_true, e1]
    by_cases h : a ≤ r <;> simp [h]
  have hleg : w.legal := by
    refine ⟨hord, fun e r hr => ?_⟩
    rcases hse e with rfl | rfl
    · have h1 : 0 ≤ e.sign * (e.sign * r) := by rw [← mul_assoc, sign_sq, one_mul]; exact hr
      have h2 : |e.sign * r| = r := by rw [abs_side h1, ← mul_assoc, sign_sq, one_mul]
      rw [← h2, cum_symm hF.zero hv.1 w1 h1]
      exact hv.2 _ _ (abs_nonneg _)
    · rw [c2 r hr]
      split_ifs
      · norm_num
      · exact hσ
  refine ⟨w, hleg, w1, fun h m hm' => ?_, side_low hk hF hleg hv (fun y hy hy0 => ?_) (miss_ray hk hleg ha fun r hr => by
    rw [c2 r (ha.le.trans hr), ite_eq_left hr])⟩
  · rw [w2] at hm'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with rfl | rfl
    · exact h
    · show -σ = 0
      rw [h, neg_zero]
  -- the marks of `v` on the side of the gap are read inside the gap
  have hgap : ∀ m ∈ v.atSide s.opp, m.1 ≠ 0 → T.symm m.1 ∈ Gap s a b := fun m hm1 hm0 => by
    by_contra hn
    refine hm m hm1 hm0 ⟨_, N7_3Fin.realPt_mem (T.symm m.1), ?_⟩
    rw [hF.real _ hn, T.apply_symm_apply]
  have hsy : ∀ e : Side, y ∈ e.ray → 0 ≤ e.sign * y := fun e h => le_of_lt h
  have hmk : ∀ (u : Word) (x : ℝ), x ∈ u.marks ↔ x = 0 ∨ ∃ e : Side, ∃ m ∈ u.atSide e, m.1 = x := fun u x => by
    rw [N7_1H.mem_marks]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro (⟨m, h⟩ | ⟨m, h⟩)
      · exact ⟨.left, m, h⟩
      · exact ⟨.right, m, h⟩
    · rintro ⟨e, m, h⟩
      cases e
      · exact .inl ⟨m, h⟩
      · exact .inr ⟨m, h⟩
  have hTy : T y ≠ 0 := fun h => hy0 (T.injective (h.trans hF.zero.symm))
  refine ⟨?_, fun e he => ?_⟩
  · rw [hmk, hmk]
    constructor
    · rintro (h | ⟨e, m, hm1, h⟩)
      · exact absurd h hy0
      · rcases hse e with rfl | rfl
        · rw [w1] at hm1
          obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm1
          exact .inr ⟨e, n, hn, by rw [← h]; exact (T.apply_symm_apply _).symm⟩
        · rw [w2] at hm1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1
          rcases hm1 with rfl | rfl
          · exact absurd h.symm hy0
          · exfalso
            refine hy ?_
            show s.opp.sign * y ∈ Icc a b
            rw [← h, ← mul_assoc, hsq, one_mul]
            exact ⟨le_rfl, hab.le⟩
    · rintro (h | ⟨e, m, hm1, h⟩)
      · exact absurd h hTy
      · rcases hse e with rfl | rfl
        · refine .inr ⟨e, _, by rw [w1]; exact List.mem_map.2 ⟨m, hm1, rfl⟩, ?_⟩
          simp only
          rw [h, T.symm_apply_apply]
        · exfalso
          have := hgap m hm1 (by rw [h]; exact hTy)
          rw [h, T.symm_apply_apply] at this
          exact hy this
  · rcases hse e with rfl | rfl
    · exact cum_symm hF.zero hv.1 w1 (hsy _ he)
    · have hy2 : 0 < s.opp.sign * y := he
      rw [c2 _ (abs_nonneg _), abs_side hy2.le, N14_1.cum_list']
      have hle : ∀ m ∈ v.atSide s.opp, (|m.1| ≤ |T y| ↔ |T.symm m.1| ≤ |y|) := fun m hm1 =>
        (abs_le_iff hF.zero (side_nonneg hv.1 hm1) hy2.le).symm
      by_cases h : a ≤ s.opp.sign * y
      · have h1 : b < s.opp.sign * y := not_le.1 fun h' => hy ⟨h, h'⟩
        rw [ite_eq_left h, ← ht, total_list]
        refine congrArg List.sum (List.map_congr_left fun m hm1 => ?_)
        have : |m.1| ≤ |T y| := by
          rw [hle m hm1]
          by_cases hm0 : m.1 = 0
          · rw [hm0, symm_zero hF.zero, abs_zero]; exact abs_nonneg _
          · rw [abs_side (side_symm hF.zero (side_nonneg hv.1 hm1)), abs_side hy2.le]
            exact (hgap m hm1 hm0).2.trans h1.le
        rw [ite_eq_left this]
      · rw [ite_eq_right h, hσ0, N14_1.cum_list']
        refine congrArg List.sum (List.map_congr_left fun m hm1 => ?_)
        refine if_congr ?_ rfl rfl
        by_cases hm0 : m.1 = 0
        · rw [hm0]; simp
        · refine ⟨fun h' => absurd (abs_nonpos_iff.1 h') hm0, fun h' => ?_⟩
          rw [hle m hm1, abs_side (side_symm hF.zero (side_nonneg hv.1 hm1)), abs_side hy2.le] at h'
          exact absurd ((hgap m hm1 hm0).1.trans h') h

end IGBlueprint.Lib.N77_3Fin.Sup
