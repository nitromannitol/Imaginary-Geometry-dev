import IGBlueprint.Lib.N6_4FinIncl
import IGBlueprint.Lib.N5_3FinWord
import IGBlueprint.Lib.N6_3Leg
import IGBlueprint.Lib.N5_2FinC

/-!
# Node 6.4: the words of the comparison

* `wa l β a b`: the marks `l` on the left, the weight `β` on the right off `[a, b)`;
* `wb F l β`: the same marks read through an inclusion, the weight `β` on the whole right side;
* `wh`: one word in the finite coordinate of `N6_4FinIncl`, with heights the common coordinate change of
  the heights of both.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin

/-- Strictly sorted marks on the left. -/
def LeftList (l : Marks) : Prop :=
  l.Pairwise (fun p q => q.1 < p.1) ∧ ∀ p ∈ l, p.1 ≤ 0

def wa (l : Marks) (β a b : ℝ) : Word := ⟨l, [(0, β), (a, -β), (b, β)]⟩
def wb (F : SphereMap) (l : Marks) (β : ℝ) : Word := ⟨l.map fun p => (rl F p.1, p.2), [(0, β)]⟩

/-- The weight of the image of infinity in the finite coordinate. -/
def whRho (k : ℝ) (l : Marks) (β : ℝ) : ℝ :=
  -2 - β - (l.map Prod.snd).sum - 2 * π * chi k / lam k

def wh (k : ℝ) (l : Marks) (β j : ℝ) : Word :=
  ⟨l.map (fun p => (hi j p.1, p.2)) ++ [(-j, whRho k l β)], [(0, β)]⟩

theorem mem_marks {w : Word} {x : ℝ} : x ∈ w.marks ↔
    x = 0 ∨ (∃ p ∈ w.left, p.1 = x) ∨ ∃ p ∈ w.right, p.1 = x := by
  have h1 : ∀ l : Marks, (∃ i : Fin l.length, (l.get i).1 = x) ↔ ∃ p ∈ l, p.1 = x := fun l =>
    ⟨fun ⟨i, hi⟩ => ⟨_, List.get_mem l i, hi⟩, fun ⟨p, hp, hx⟩ => by
      obtain ⟨i, rfl⟩ := List.get_of_mem hp
      exact ⟨i, hx⟩⟩
  show x = 0 ∨ (∃ i, w.xL i = x) ∨ (∃ i, w.xR i = x) ↔ _
  exact or_congr Iff.rfl (or_congr (h1 w.left) (h1 w.right))

/-- The cumulative weight of a list. -/
def cl (l : Marks) (r : ℝ) : ℝ := (l.map fun m => if |m.1| ≤ r then m.2 else 0).sum

theorem cum_cl (w : Word) (s : Side) (r : ℝ) : w.cum s r = cl (w.atSide s) r := cum_list w s r

theorem cl_congr {l : Marks} {f : ℝ → ℝ} {r r' : ℝ}
    (h : ∀ p ∈ l, |f p.1| ≤ r ↔ |p.1| ≤ r') : cl (l.map fun p => (f p.1, p.2)) r = cl l r' := by
  unfold cl
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp_apply, h p hp]

theorem cl_append (l l' : Marks) (r : ℝ) : cl (l ++ l') r = cl l r + cl l' r := by
  unfold cl
  rw [List.map_append, List.sum_append]

theorem cl_all {l : Marks} {r : ℝ} (h : ∀ p ∈ l, |p.1| ≤ r) : cl l r = (l.map Prod.snd).sum := by
  unfold cl
  congr 1
  exact List.map_congr_left fun p hp => ite_eq_left (h p hp)

theorem cl_one (x ρ r : ℝ) : cl [(x, ρ)] r = if |x| ≤ r then ρ else 0 := by simp [cl]

/-- Order preserving maps of the marks keep legal lists legal. -/
theorem cl_legal {l : Marks} (hl : LeftList l) {f : ℝ → ℝ} (hf : ∀ p ∈ l, f p.1 ≤ 0)
    (hm : ∀ p ∈ l, ∀ q ∈ l, p.1 < q.1 → f p.1 < f q.1) (h : ∀ r, 0 ≤ r → -2 < cl l r) (r : ℝ) :
    -2 < cl (l.map fun p => (f p.1, p.2)) r := by
  have e : ∀ (g : ℝ → ℝ) (r : ℝ), cl (l.map fun p => (g p.1, p.2)) r =
      ∑ i : Fin l.length, if |g (l.get i).1| ≤ r then (l.get i).2 else 0 := fun g r => by
    unfold cl
    rw [List.map_map]
    exact (Fin.sum_univ_fun_getElem l fun p => if |g p.1| ≤ r then p.2 else 0).symm
  have hp := List.pairwise_iff_get.1 hl.1
  have key := N6_3.sum_tie (fun i : Fin l.length => |(l.get i).1|) (fun i => |f (l.get i).1|)
    (fun i => (l.get i).2) (fun i i' hi => ?_) (fun i i' hi => ?_) (fun i i' hi => ?_) r
  · rw [e f]
    rcases key with h0 | ⟨i, hi⟩
    · rw [h0]; norm_num
    · rw [hi]
      have h1 := h |(l.get i).1| (abs_nonneg _)
      have h2 := e id |(l.get i).1|
      rw [show (l.map fun p => (id p.1, p.2)) = l by simp] at h2
      rwa [h2] at h1
  · rcases hi.lt_or_eq with hi | rfl
    · have := hp i i' hi
      simp only [abs_of_nonpos (hl.2 _ (List.get_mem l i)), abs_of_nonpos (hl.2 _ (List.get_mem l i'))]
      linarith
    · exact le_rfl
  · rcases hi.lt_or_eq with hi | rfl
    · have := hm _ (List.get_mem l i') _ (List.get_mem l i) (hp i i' hi)
      simp only [abs_of_nonpos (hf _ (List.get_mem l i)), abs_of_nonpos (hf _ (List.get_mem l i'))]
      linarith
    · exact le_rfl
  · simp only [abs_of_nonpos (hl.2 _ (List.get_mem l i)),
      abs_of_nonpos (hl.2 _ (List.get_mem l i'))] at hi
    simp only [show (l.get i).1 = (l.get i').1 by linarith]

variable {F : SphereMap} {a b j β k : ℝ} {l : Marks}

theorem ordered_wa (hl : LeftList l) (ha : 0 < a) (hab : a < b) : (wa l β a b).ordered := by
  refine ordered_of_sorted (fun s => ?_) fun s m hm => ?_ <;> cases s
  · show l.Pairwise _
    refine hl.1.imp fun h => ?_
    simp only [Side.sign]
    linarith
  · show List.Pairwise _ [((0 : ℝ), β), (a, -β), (b, β)]
    simp [Side.sign, ha, hab, ha.trans hab]
  · have := hl.2 m hm
    simp only [Side.sign]
    linarith
  · have hm' : m ∈ [((0 : ℝ), β), (a, -β), (b, β)] := hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    simp only [Side.sign, one_mul]
    rcases hm' with rfl | rfl | rfl
    · exact le_rfl
    · exact ha.le
    · exact (ha.trans hab).le

theorem rl_nonpos (I : Incl F a b) {x : ℝ} (hx : x ≤ 0) : rl F x ≤ 0 := by
  rw [← rl_zero I]
  exact (rl_mono I).monotoneOn (show x < a from hx.trans_lt I.apos) I.apos hx

theorem ordered_map {f : ℝ → ℝ} (hf : ∀ p ∈ l, f p.1 ≤ 0)
    (hm : ∀ p ∈ l, ∀ q ∈ l, p.1 < q.1 → f p.1 < f q.1) (hl : LeftList l) :
    LeftList (l.map fun p => (f p.1, p.2)) := by
  refine ⟨List.pairwise_map.2 ?_, fun p hp => ?_⟩
  · exact hl.1.imp_of_mem fun hp hq h => hm _ hq _ hp h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hf q hq

theorem ordered_leftList {l r : Marks} (hl : LeftList l) (hr : r = [(0, β)]) :
    (Word.mk l r).ordered := by
  subst hr
  refine ordered_of_sorted (fun s => ?_) fun s m hm => ?_ <;> cases s
  · show l.Pairwise _
    refine hl.1.imp fun h => ?_
    simp only [Side.sign]
    linarith
  · show List.Pairwise _ [((0 : ℝ), β)]
    simp
  · have := hl.2 m hm
    simp only [Side.sign]
    linarith
  · have hm' : m ∈ [((0 : ℝ), β)] := hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    rw [hm']
    simp

theorem rl_list (I : Incl F a b) (hl : LeftList l) :
    (∀ p ∈ l, rl F p.1 ≤ 0) ∧ ∀ p ∈ l, ∀ q ∈ l, p.1 < q.1 → rl F p.1 < rl F q.1 :=
  ⟨fun p hp => rl_nonpos I (hl.2 p hp), fun p hp q hq h => rl_mono I
    ((hl.2 p hp).trans_lt I.apos) ((hl.2 q hq).trans_lt I.apos) h⟩

theorem ordered_wb (I : Incl F a b) (hl : LeftList l) : (wb F l β).ordered :=
  ordered_leftList (ordered_map (rl_list I hl).1 (rl_list I hl).2 hl) rfl

theorem hi_eq (y : ℝ) : hi j y = -j + j ^ 2 / (j - y) := by
  unfold hi
  rw [show y - j = -(j - y) by ring, div_neg]
  ring

theorem hi_mono (hj : 0 < j) : StrictMonoOn (hi j) (Iio j) := by
  intro x hx y hy h
  rw [hi_eq, hi_eq]
  have := div_lt_div_of_pos_left (show 0 < j ^ 2 by positivity) (show 0 < j - y from sub_pos.2 hy)
    (show j - y < j - x by linarith)
  linarith

theorem hi_zero (hj : 0 < j) : hi j 0 = 0 := by
  rw [hi_eq, sub_zero, pow_two, mul_div_assoc, div_self hj.ne']
  ring

theorem hi_gt (hj : 0 < j) {x : ℝ} (hx : x < j) : -j < hi j x := by
  rw [hi_eq]
  have : 0 < j ^ 2 / (j - x) := div_pos (by positivity) (by linarith)
  linarith

theorem hi_list (hj : 0 < j) (hl : LeftList l) :
    (∀ p ∈ l, hi j p.1 ≤ 0) ∧ ∀ p ∈ l, ∀ q ∈ l, p.1 < q.1 → hi j p.1 < hi j q.1 :=
  ⟨fun p hp => by
    rw [← hi_zero hj]
    exact (hi_mono hj).monotoneOn ((hl.2 p hp).trans_lt hj) hj (hl.2 p hp),
   fun p hp q hq h => hi_mono hj ((hl.2 p hp).trans_lt hj) ((hl.2 q hq).trans_lt hj) h⟩

theorem ordered_wh (hj : 0 < j) (hl : LeftList l) : (wh k l β j).ordered := by
  have h := ordered_map (hi_list hj hl).1 (hi_list hj hl).2 hl
  refine ordered_leftList ⟨List.pairwise_append.2 ⟨h.1, List.pairwise_singleton _ _, ?_⟩, ?_⟩ rfl
  · intro p hp q hq
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    rw [List.mem_singleton.1 hq]
    exact hi_gt hj ((hl.2 p' hp').trans_lt hj)
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h.2 p hp
    · rw [List.mem_singleton.1 hp]
      show -j ≤ 0
      linarith

/-! ### The right cumulatives -/

theorem wa_right (r : ℝ) (hr : 0 ≤ r) (ha : 0 < a) (hab : a < b) :
    (wa l β a b).cum .right r = if a ≤ r ∧ r < b then 0 else β := by
  rw [cum_cl]
  show cl [((0 : ℝ), β), (a, -β), (b, β)] r = _
  have e : cl [((0 : ℝ), β), (a, -β), (b, β)] r =
      (if |(0 : ℝ)| ≤ r then β else 0) + ((if |a| ≤ r then -β else 0) + if |b| ≤ r then β else 0) := by
    simp [cl]
  rw [e, abs_zero, ite_eq_left hr, abs_of_pos ha, abs_of_pos (ha.trans hab)]
  by_cases h1 : a ≤ r
  · by_cases h2 : r < b
    · rw [ite_eq_left h1, ite_eq_right (not_le.2 h2), ite_eq_left ⟨h1, h2⟩]; ring
    · rw [ite_eq_left h1, ite_eq_left (not_lt.1 h2), ite_eq_right fun h => h2 h.2]; ring
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 (hab.le.trans h), ite_eq_right fun h => h1 h.1]; ring

theorem one_right (l : Marks) (r : ℝ) (hr : 0 ≤ r) :
    (Word.mk l [((0 : ℝ), β)]).cum .right r = β := by
  rw [cum_cl]
  show cl [((0 : ℝ), β)] r = _
  rw [cl_one, abs_zero, ite_eq_left hr]

theorem legal_wa (hl : LeftList l) (ha : 0 < a) (hab : a < b) (hβ : -2 < β)
    (h : ∀ r, 0 ≤ r → -2 < cl l r) : (wa l β a b).legal := by
  refine ⟨ordered_wa hl ha hab, fun s r hr => ?_⟩
  cases s
  · rw [cum_cl]
    exact h r hr
  · rw [wa_right r hr ha hab]
    split_ifs
    · norm_num
    · exact hβ

theorem legal_wb (I : Incl F a b) (hl : LeftList l) (hβ : -2 < β)
    (h : ∀ r, 0 ≤ r → -2 < cl l r) : (wb F l β).legal := by
  refine ⟨ordered_wb I hl, fun s r hr => ?_⟩
  cases s
  · rw [cum_cl]
    exact cl_legal hl (rl_list I hl).1 (rl_list I hl).2 h r
  · rw [show wb F l β = Word.mk _ [((0 : ℝ), β)] from rfl, one_right _ r hr]
    exact hβ

/-! ### The left cumulatives -/

theorem map_left {f : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) (hfx : f x ≤ 0) (hf : ∀ p ∈ l, f p.1 ≤ 0)
    (hl : LeftList l) (hm : ∀ p ∈ l, f x ≤ f p.1 ↔ x ≤ p.1) :
    cl (l.map fun p => (f p.1, p.2)) |f x| = cl l |x| := by
  refine cl_congr fun p hp => ?_
  rw [abs_of_nonpos hfx, abs_of_nonpos hx, abs_of_nonpos (hf p hp), abs_of_nonpos (hl.2 p hp),
    neg_le_neg_iff, neg_le_neg_iff]
  exact hm p hp

theorem wb_left (I : Incl F a b) (hl : LeftList l) {x : ℝ} (hx : x ≤ 0) :
    (wb F l β).cum .left |rl F x| = (wa l β a b).cum .left |x| := by
  rw [cum_cl, cum_cl]
  exact map_left hx (rl_nonpos I hx) (rl_list I hl).1 hl fun p hp =>
    (rl_mono I).le_iff_le (hx.trans_lt I.apos) ((hl.2 p hp).trans_lt I.apos)

theorem wh_left (hj : 0 < j) (hl : LeftList l) {x : ℝ} (hx : x ≤ 0) :
    (wh k l β j).cum .left |hi j x| = (wa l β a b).cum .left |x| := by
  have hx0 : hi j x ≤ 0 := by
    rw [← hi_zero hj]
    exact (hi_mono hj).monotoneOn (hx.trans_lt hj) hj hx
  rw [cum_cl, cum_cl]
  show cl (l.map (fun p => (hi j p.1, p.2)) ++ [(-j, whRho k l β)]) _ = cl l _
  rw [cl_append, cl_one, ite_eq_right, add_zero]
  · exact map_left hx hx0 (hi_list hj hl).1 hl fun p hp =>
      (hi_mono hj).le_iff_le (hx.trans_lt hj) ((hl.2 p hp).trans_lt hj)
  · rw [abs_neg, abs_of_pos hj, abs_of_nonpos hx0, not_le]
    linarith [hi_gt hj (hx.trans_lt hj)]

theorem wh_far (hj : 0 < j) (hl : LeftList l) {t : ℝ} (ht : t < -j) :
    (wh k l β j).cum .left |t| = (l.map Prod.snd).sum + whRho k l β := by
  rw [cum_cl]
  show cl (l.map (fun p => (hi j p.1, p.2)) ++ [(-j, whRho k l β)]) _ = _
  have ht' : |t| = -t := abs_of_neg (by linarith)
  rw [cl_append, cl_one, ite_eq_left (by rw [ht', abs_neg, abs_of_pos hj]; linarith), cl_all]
  · rw [List.map_map]
    rfl
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have h1 := hi_gt hj ((hl.2 q hq).trans_lt hj)
    have h2 := (hi_list hj hl).1 q hq
    show |hi j q.1| ≤ _
    rw [ht', abs_of_nonpos h2]
    linarith

end IGBlueprint.Lib.N6_4Fin
