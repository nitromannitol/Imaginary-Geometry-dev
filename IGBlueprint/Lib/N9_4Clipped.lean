import IGBlueprint.S06
import IGBlueprint.S07
import IGBlueprint.Lib.N9_4CutLower
import IGBlueprint.Lib.N9_4CutCompare
import IGBlueprint.Lib.N9_4CutIndep
import IGBlueprint.Lib.N9_4AllCuts
import IGBlueprint.Lib.N9_1_Four
import IGBlueprint.Lib.N9_3_BothTails
import IGBlueprint.Lib.N9_3_Radius
import IGBlueprint.Lib.N9_3_StationaryCap
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N6_3Stub
import IGBlueprint.Lib.N6_3Term
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N7_4Assembly
import IGBlueprint.Lib.N4_5I

/-!
# Node 9.4, piece `clipped`: the laws of partially cut profiles converge setwise
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_4

/-! ## Products over the sites of one wall -/

section Lists

variable {α β : Type*}

def pairProd (g : α → α → ℝ) : List α → ℝ
  | [] => 1
  | h :: t => (t.map (g h)).prod * pairProd g t

theorem pairProd_fin (g : α → α → ℝ) (l : List α) :
    (∏ i : Fin l.length, ∏ j : Fin l.length, if i < j then g (l.get i) (l.get j) else 1)
      = pairProd g l := by
  induction l with
  | nil => simp [pairProd]
  | cons h t ih =>
    change (∏ i : Fin (t.length + 1), ∏ j : Fin (t.length + 1),
      if i < j then g ((h :: t).get i) ((h :: t).get j) else 1) = _
    rw [Fin.prod_univ_succ]
    congr 1
    · rw [Fin.prod_univ_succ, if_neg (lt_irrefl _), one_mul]
      simp only [Fin.succ_pos, if_true]
      exact Fin.prod_univ_fun_getElem t (g h)
    · rw [← ih]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_succ, if_neg (Fin.not_lt_zero _), one_mul]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Fin.succ_lt_succ_iff]
      rfl

theorem pairProd_map (g : β → β → ℝ) (f : α → β) (l : List α) :
    pairProd g (l.map f) = pairProd (fun x y => g (f x) (f y)) l := by
  induction l with
  | nil => rfl
  | cons h t ih => simp only [List.map_cons, pairProd, List.map_map, ih]; rfl

theorem pairProd_append_single (g : α → α → ℝ) (l : List α) (z : α) :
    pairProd g (l ++ [z]) = pairProd g l * (l.map fun x => g x z).prod := by
  induction l with
  | nil => simp [pairProd]
  | cons h t ih =>
    simp only [List.cons_append, pairProd, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, ih]
    ring

theorem pairProd_bounds {R : α → α → Prop} {g g' : α → α → ℝ} {l : List α} (hl : l.Pairwise R)
    (h : ∀ x y, R x y → x ∈ l → y ∈ l → 0 ≤ g x y ∧ g x y ≤ g' x y) :
    0 ≤ pairProd g l ∧ pairProd g l ≤ pairProd g' l := by
  induction l with
  | nil => simp [pairProd]
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    have ht := ih hl.2 fun x y hxy hx hy => h x y hxy (List.mem_cons_of_mem _ hx)
      (List.mem_cons_of_mem _ hy)
    have key : ∀ s : List α, (∀ y ∈ s, y ∈ t) →
        0 ≤ (s.map (g a)).prod ∧ (s.map (g a)).prod ≤ (s.map (g' a)).prod := by
      intro s
      induction s with
      | nil => simp
      | cons b s ihs =>
        intro hs
        have hb := h a b (hl.1 b (hs b List.mem_cons_self)) List.mem_cons_self
          (List.mem_cons_of_mem _ (hs b List.mem_cons_self))
        have hr := ihs fun y hy => hs y (List.mem_cons_of_mem _ hy)
        simp only [List.map_cons, List.prod_cons]
        exact ⟨mul_nonneg hb.1 hr.1, mul_le_mul hb.2 hr.2 hr.1 (hb.1.trans hb.2)⟩
    have hk := key t fun _ h => h
    exact ⟨mul_nonneg hk.1 ht.1, mul_le_mul hk.2 ht.2 ht.1 (hk.1.trans hk.2)⟩

end Lists

/-- A site, its displacement and its protected displacement. -/
abbrev Tri := ℝ × ℝ × ℝ

def sf (k : ℝ) (c : Curve) (x : Tri) : ℝ :=
  sideD c x.1 ^ (hExponent k x.2.1 - hExponent k x.2.2)

def pe (k : ℝ) (x y : Tri) : ℝ := (x.2.1 * y.2.1 - x.2.2 * y.2.2) / (2 * k)

def pf (k : ℝ) (c : Curve) (x y : Tri) : ℝ := (1 - sideRatio c x.1 y.1) ^ pe k x y

def lf (k : ℝ) (c : Curve) (l : List Tri) : ℝ := (l.map (sf k c)).prod * pairProd (pf k c) l

def tri (u : Wall) (s : Side) (x : ℝ × ℝ) : Tri :=
  (s.sign * x.1, x.2, |u.val x.1| - |u.prior x.1|)

def triples (u : Wall) (s : Side) : List Tri := u.steps.map (tri u s)

theorem factor_eq_lf (p : Profile) (k : ℝ) (s : Side) (c : Curve) (hs : p.required s) :
    p.factor k s c = lf k c (triples (p.wall s) s) := by
  unfold Profile.factor lf triples
  rw [if_pos hs, List.map_map, pairProd_map]
  congr 1
  · exact Fin.prod_univ_fun_getElem (p.wall s).steps (sf k c ∘ tri (p.wall s) s)
  · exact pairProd_fin (fun x y => pf k c (tri (p.wall s) s x) (tri (p.wall s) s y))
      (p.wall s).steps

theorem lf_cons (k : ℝ) (c : Curve) (h : Tri) (t : List Tri) :
    lf k c (h :: t) = sf k c h * (t.map (pf k c h)).prod * lf k c t := by
  simp only [lf, List.map_cons, List.prod_cons, pairProd]
  ring

theorem lf_append_single (k : ℝ) (c : Curve) (l : List Tri) (z : Tri) :
    lf k c (l ++ [z]) = lf k c l * sf k c z * (l.map fun x => pf k c x z).prod := by
  simp only [lf, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, pairProd_append_single]
  ring

/-- Factors of the pairs which contain an added site. -/
def newPairs (k : ℝ) (c : Curve) (A T B : List Tri) : ℝ :=
  (A.map fun a => ((T ++ B).map (pf k c a)).prod).prod *
    (B.map fun z => (T.map fun x => pf k c x z).prod).prod

theorem lf_added (k : ℝ) (c : Curve) (A T B : List Tri) (hA : A.length ≤ 1) (hB : B.length ≤ 1) :
    lf k c (A ++ T ++ B) = lf k c T * ((A ++ B).map (sf k c)).prod * newPairs k c A T B := by
  match A, B, hA, hB with
  | [], [], _, _ => simp [newPairs]
  | [a], [], _, _ => simp [newPairs, lf_cons]; ring
  | [], [z], _, _ => simp [newPairs, lf_append_single]
  | [a], [z], _, _ =>
    simp only [List.cons_append, List.nil_append]
    rw [lf_cons, lf_append_single]
    simp only [newPairs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  | _ :: _ :: _, _, h, _ => simp at h
  | _, _ :: _ :: _, _, h => simp at h

/-! ## One cut wall -/

def cutWall (u : Wall) (l h : Bool) (a b : ℝ) : Wall :=
  let v := if l = true ∧ u.bottom < 0 then u.changeBottom a else u
  if h = true ∧ u.top < 0 then v.changeTop b else v

theorem partialCut_wall (p : Profile) (lo hi : Side → Bool) (a b : Side → ℝ) (s : Side) :
    (partialCut p lo hi a b).wall s = cutWall (p.wall s) (lo s) (hi s) (a s) (b s) := rfl

def lowStep (u : Wall) (l : Bool) (a : ℝ) : List (ℝ × ℝ) :=
  if l = true ∧ u.bottom < 0 then [(a, 2 * u.bottom)] else []

def highStep (u : Wall) (h : Bool) (b : ℝ) : List (ℝ × ℝ) :=
  if h = true ∧ u.top < 0 then [(b, -2 * u.top)] else []

def lowB (u : Wall) (l : Bool) : ℝ := if l = true ∧ u.bottom < 0 then -u.bottom else u.bottom

private theorem top_eq'' (u : Wall) : u.top = u.bottom + (u.steps.map Prod.snd).sum :=
  N8_2Wall.top_eq u

theorem cutWall_steps (u : Wall) (l h : Bool) (a b : ℝ) :
    (cutWall u l h a b).steps = lowStep u l a ++ u.steps ++ highStep u h b := by
  have hvt : (if l = true ∧ u.bottom < 0 then u.changeBottom a else u).top = u.top := by
    split_ifs
    · rw [top_eq'', top_eq'']
      simp only [Wall.changeBottom, List.map_cons, List.sum_cons]
      ring
    · rfl
  unfold cutWall lowStep highStep
  dsimp only
  by_cases h1 : l = true ∧ u.bottom < 0 <;> by_cases h2 : h = true ∧ u.top < 0
  all_goals
    simp only [h1, h2, and_self, if_true, if_false] at hvt ⊢
  · simp only [Wall.changeTop, hvt]
    rfl
  · simp [Wall.changeBottom]
  · simp [Wall.changeTop]
  · simp

theorem cutWall_bottom (u : Wall) (l h : Bool) (a b : ℝ) :
    (cutWall u l h a b).bottom = lowB u l := by
  unfold cutWall lowB
  dsimp only
  split_ifs <;> rfl

theorem val_list (u : Wall) (r : ℝ) :
    u.val r = u.bottom + (u.steps.map fun x => if x.1 ≤ r then x.2 else 0).sum := by
  unfold Wall.val
  congr 1
  exact Fin.sum_univ_fun_getElem u.steps fun x => if x.1 ≤ r then x.2 else 0

theorem prior_list (u : Wall) (r : ℝ) :
    u.prior r = u.bottom + (u.steps.map fun x => if x.1 < r then x.2 else 0).sum := by
  unfold Wall.prior
  congr 1
  exact Fin.sum_univ_fun_getElem u.steps fun x => if x.1 < r then x.2 else 0

theorem mem_of_endCuts {u : Wall} {a b : ℝ} (h : u.endCuts a b) :
    ∀ x ∈ u.steps, a < x.1 ∧ x.1 < b := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  exact h.2.2 i

private theorem sum_zero_of {l : List (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 :=
  List.sum_eq_zero fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact h x hx

theorem cut_val_mid {u : Wall} {l h : Bool} {a b r : ℝ} (hc : u.endCuts a b) (ha : a ≤ r)
    (hb : r < b) : (cutWall u l h a b).val r = u.val r := by
  rw [val_list, val_list, cutWall_steps, cutWall_bottom]
  simp only [List.map_append, List.sum_append, lowStep, highStep, lowB]
  split_ifs <;> simp [ha, not_le.2 hb] <;> ring

theorem cut_prior_mid {u : Wall} {l h : Bool} {a b r : ℝ} (hc : u.endCuts a b) (ha : a < r)
    (hb : r ≤ b) : (cutWall u l h a b).prior r = u.prior r := by
  rw [prior_list, prior_list, cutWall_steps, cutWall_bottom]
  simp only [List.map_append, List.sum_append, lowStep, highStep, lowB]
  split_ifs <;> simp [ha, not_lt.2 hb] <;> ring

theorem cut_val_low {u : Wall} {l h : Bool} {a b r : ℝ} (hc : u.endCuts a b) (ha : r < a) :
    (cutWall u l h a b).val r = lowB u l ∧ u.val r = u.bottom := by
  have h0 : (u.steps.map fun x => if x.1 ≤ r then x.2 else 0).sum = 0 :=
    sum_zero_of fun x hx => if_neg (not_le.2 (ha.trans (mem_of_endCuts hc x hx).1))
  have hb : r < b := ha.trans hc.2.1
  refine ⟨?_, by rw [val_list, h0, add_zero]⟩
  rw [val_list, cutWall_steps, cutWall_bottom]
  simp only [List.map_append, List.sum_append, h0, lowStep, highStep]
  split_ifs <;> simp [not_le.2 ha, not_le.2 hb]

theorem cut_val_high {u : Wall} {l h : Bool} {a b r : ℝ} (hc : u.endCuts a b) (hb : b ≤ r) :
    (cutWall u l h a b).val r = (if h = true ∧ u.top < 0 then -u.top else u.top) ∧
      u.val r = u.top := by
  have h0 : (u.steps.map fun x => if x.1 ≤ r then x.2 else 0) = u.steps.map Prod.snd :=
    List.map_congr_left fun x hx => if_pos ((mem_of_endCuts hc x hx).2.le.trans hb)
  have ha : a ≤ r := hc.2.1.le.trans hb
  refine ⟨?_, by rw [val_list, h0, ← top_eq'']⟩
  rw [val_list, cutWall_steps, cutWall_bottom]
  have ht := top_eq'' u
  simp only [List.map_append, List.sum_append, h0, lowStep, highStep, lowB]
  split_ifs <;> simp [ha, hb] <;> linarith

theorem cut_abs_val {u : Wall} {l h : Bool} {a b : ℝ} (hc : u.endCuts a b) (r : ℝ) :
    |(cutWall u l h a b).val r| = |u.val r| := by
  rcases lt_or_ge r a with ha | ha
  · rw [(cut_val_low hc ha).1, (cut_val_low (l := l) (h := h) hc ha).2]
    unfold lowB
    split_ifs <;> simp
  rcases lt_or_ge r b with hb | hb
  · rw [cut_val_mid hc ha hb]
  · rw [(cut_val_high hc hb).1, (cut_val_high (l := l) (h := h) hc hb).2]
    split_ifs <;> simp

theorem cutWall_valid {u : Wall} (hu : u.valid) {l h : Bool} {a b : ℝ} (hc : u.endCuts a b) :
    (cutWall u l h a b).valid := by
  obtain ⟨ha, hab, hpos⟩ := hc
  unfold cutWall
  set v : Wall := if l = true ∧ u.bottom < 0 then u.changeBottom a else u with hv
  have hvv : v.valid := by
    rw [hv]
    split_ifs
    · exact N8_4.changeBottom_valid hu ha fun i => (hpos i).1
    · exact hu
  have hvpos : ∀ i : v.Idx, v.pos i < b := by
    have hmem : ∀ x ∈ v.steps, x.1 < b := by
      intro x hx
      have hu' : ∀ y ∈ u.steps, y.1 < b := fun y hy =>
        (mem_of_endCuts ⟨ha, hab, hpos⟩ y hy).2
      rw [hv] at hx
      split_ifs at hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hab
        · exact hu' x hx
      · exact hu' x hx
    exact fun i => hmem _ (List.get_mem _ _)
  dsimp only
  split_ifs
  · exact N8_2Wall.changeTop_valid hvv (ha.trans hab) hvpos
  · exact hvv

theorem cut_triples {u : Wall} {l h : Bool} {a b : ℝ} (hc : u.endCuts a b) (s : Side) :
    triples (cutWall u l h a b) s =
      (lowStep u l a).map (fun x => ((s.sign * x.1, x.2, 0) : Tri)) ++ triples u s ++
        (highStep u h b).map (fun x => ((s.sign * x.1, x.2, 0) : Tri)) := by
  unfold triples
  rw [cutWall_steps]
  simp only [List.map_append]
  congr 1
  congr 1
  · refine List.map_congr_left fun x hx => ?_
    unfold lowStep at hx
    split_ifs at hx with hl
    swap
    · simp at hx
    rw [List.mem_singleton] at hx
    subst hx
    have hab := hc.2.1
    have h1 : (cutWall u l h a b).val a = u.bottom := by
      rw [cut_val_mid hc le_rfl hab, val_list,
        sum_zero_of fun x hx => if_neg (not_le.2 (mem_of_endCuts hc x hx).1), add_zero]
    have h2 : (cutWall u l h a b).prior a = -u.bottom := by
      rw [prior_list, cutWall_steps, cutWall_bottom]
      have h0 : (u.steps.map fun x => if x.1 < a then x.2 else 0).sum = 0 :=
        sum_zero_of fun x hx => if_neg (not_lt.2 (mem_of_endCuts hc x hx).1.le)
      have h3 : lowB u l = -u.bottom := if_pos hl
      simp only [List.map_append, List.sum_append, h0, h3, lowStep, highStep, if_pos hl]
      split_ifs <;> simp [hab.le, not_lt.2 hab.le]
    simp only [tri, h1, h2, abs_neg, sub_self]
  · refine List.map_congr_left fun x hx => ?_
    have hx' := mem_of_endCuts hc x hx
    simp only [tri]
    rw [cut_val_mid hc hx'.1.le hx'.2, cut_prior_mid hc hx'.1 hx'.2.le]
  · refine List.map_congr_left fun x hx => ?_
    unfold highStep at hx
    split_ifs at hx with hh
    swap
    · simp at hx
    rw [List.mem_singleton] at hx
    subst hx
    have hab := hc.2.1
    have h1 : (cutWall u l h a b).val b = -u.top := by
      rw [(cut_val_high hc le_rfl).1, if_pos hh]
    have h2 : (cutWall u l h a b).prior b = u.top := by
      rw [cut_prior_mid hc hab le_rfl, prior_list, top_eq'']
      congr 2
      exact List.map_congr_left fun x hx => if_pos (mem_of_endCuts hc x hx).2
    simp only [tri, h1, h2, abs_neg, sub_self]

/-! ## Facts on a middle curve -/

def Mid (p : Profile) : Set Curve := {c | p.isMiddle c}

theorem mid_disj {p : Profile} (hn : p.one = none) {c : Curve} (hc : c ∈ Mid p) (s : Side) :
    Disjoint c.trace s.physicalRay := hc.2.2.2 s (Or.inl hn)

theorem mem_ray {s : Side} {t : ℝ} (ht : 0 < t) : s.sign * t ∈ s.ray := by
  show 0 < s.sign * (s.sign * t)
  have : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  rw [← mul_assoc, this, one_mul]
  exact ht

theorem abs_side (s : Side) {t : ℝ} (ht : 0 < t) : |s.sign * t| = t := by
  cases s <;> simp [Side.sign, abs_of_pos ht]

theorem ratio_bounds {p : Profile} (hn : p.one = none) {c : Curve} (hc : c ∈ Mid p) {s : Side}
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    0 ≤ sideRatio c (s.sign * x) (s.sign * y) ∧
      sideRatio c (s.sign * x) (s.sign * y) ≤ x / y := by
  have hy := hx.trans hxy
  have habs : |s.sign * x| < |s.sign * y| := by rw [abs_side s hx, abs_side s hy]; exact hxy
  refine ⟨?_, ?_⟩
  · exact (N7_2Pocket.sideRatio_mem_Ioo_of_avoid hc.2.1 hc.1 (mid_disj hn hc s) (mem_ray hx)
      (mem_ray hy) habs).1.le
  · have := sideRatio_le_div hc.2.1 hc.1
      (show Disjoint c.realTrace s.ray from Set.disjoint_left.2 fun t ht htr =>
        Set.disjoint_left.1 (mid_disj hn hc s) ht ⟨t, htr, rfl⟩)
      (mid_disj hn hc s) (mem_ray hx) (mem_ray hy) habs
    rwa [abs_side s hx, abs_side s hy] at this

theorem one_le_D {p : Profile} (hn : p.one = none) {c : Curve} (hc : c ∈ Mid p) {s : Side}
    {x : ℝ} (hx : 0 < x) : 1 ≤ sideD c (s.sign * x) :=
  one_le_sideD hc.2.1 hc.1
    (Set.disjoint_left.2 fun t ht htr =>
      Set.disjoint_left.1 (mid_disj hn hc s) ht ⟨t, htr, rfl⟩)
    (mid_disj hn hc s) (mem_ray hx)

/-- A new pair factor tends to one, uniformly over middle curves. -/
theorem pair_tendsto {p : Profile} (hn : p.one = none) (s : Side) {x y : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hxy : ∀ n, x n < y n) (h0 : Tendsto (fun n => x n / y n) atTop (𝓝 0)) (e : ℝ) :
    Tendsto (fun z : ℕ × Curve => (1 - sideRatio z.2 (s.sign * x z.1) (s.sign * y z.1)) ^ e)
      (atTop ×ˢ 𝓟 (Mid p)) (𝓝 1) := by
  have hr : Tendsto (fun z : ℕ × Curve => sideRatio z.2 (s.sign * x z.1) (s.sign * y z.1))
      (atTop ×ˢ 𝓟 (Mid p)) (𝓝 0) := by
    have hm : ∀ᶠ z : ℕ × Curve in atTop ×ˢ 𝓟 (Mid p), z.2 ∈ Mid p :=
      tendsto_snd.eventually (eventually_principal.2 fun _ h => h)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h0.comp tendsto_fst) (hm.mono fun z hz => ?_) (hm.mono fun z hz => ?_)
    · exact (ratio_bounds hn hz (hx z.1) (hxy z.1)).1
    · exact (ratio_bounds hn hz (hx z.1) (hxy z.1)).2
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
  simp only [sub_zero] at this
  simpa using this.rpow_const (p := e) (Or.inl one_ne_zero)

local instance : BorelSpace Sph := ⟨rfl⟩

theorem measurableSet_mid (p : Profile) : MeasurableSet (Mid p) := by
  have h1 : ∀ s : Side,
      MeasurableSet {c : Curve | p.required s → Disjoint c.trace s.physicalRay} := by
    intro s
    by_cases h : p.required s
    · simp only [h, forall_const]
      exact N7_4.measurableSet_disjoint_ray s
    · simp [h]
  have e : Mid p = {c : Curve | c.run 0 = pt 0} ∩ ({c : Curve | c.run 1 = pole} ∩
      ({c : Curve | c.trace ⊆ closure half} ∩ ({c : Curve | c.Simple} ∩
      ({c : Curve | c.finish = pole} ∩
      ({c : Curve | p.required .left → Disjoint c.trace Side.left.physicalRay} ∩
        {c : Curve | p.required .right → Disjoint c.trace Side.right.physicalRay}))))) := by
    ext c
    simp only [Mid, Profile.isMiddle, Profile.avoids, halfChord, IsChord, Set.mem_setOf_eq,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨a, b, t⟩, d, e, f⟩
      exact ⟨a, b, t, d, e, f .left, f .right⟩
    · rintro ⟨a, b, t, d, e, f, g⟩
      exact ⟨⟨a, b, t⟩, d, e, fun s => by cases s <;> assumption⟩
  rw [e]
  exact (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
    ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
    ((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.inter
    (N4_5I.measurableSet_simple.inter
    ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter ((h1 .left).inter (h1 .right))))))

/-! ## Agreement of curves near their start -/

theorem agree_near {c c' : Curve} (hs : c.Simple) (hs' : c'.Simple) (h0 : c.start = c'.start)
    {r : ℝ} (hr : 0 < r) (h : c.stub r = c'.stub r) :
    ∀ᶠ y in 𝓝 c.start, (y ∈ c.trace ↔ y ∈ c'.trace) := by
  have key : ∀ d : Curve, d.Simple → ∃ τ : ℝ, (d.stub r).trace = d.run '' Set.Icc 0 τ ∧
      τ ≤ 1 ∧ ∀ᶠ y in 𝓝 d.start, (y ∈ d.trace ↔ y ∈ (d.stub r).trace) := by
    intro d hd
    set τ := d.firstTime (N6_3.outside d.start r) with hτ
    have h0τ : 0 < τ := N6_3.firstTime_outside_pos d hr
    have h1τ : τ ≤ 1 := N2_9.firstTime_le_one d _
    have htr : (d.stub r).trace = d.run '' Set.Icc 0 τ := by
      rw [N6_3.stub_eq, ← hτ]
      exact N15_1.trace_part d le_rfl h0τ.le h1τ
    refine ⟨τ, htr, h1τ, ?_⟩
    have hR : IsClosed (d.run '' Set.Icc τ 1) :=
      (isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run d).mono
        (Set.Icc_subset_Icc h0τ.le le_rfl))).isClosed
    have hs0 : d.start ∉ d.run '' Set.Icc τ 1 := by
      rintro ⟨t, ht, he⟩
      have htI : t ∈ unitInterval := ⟨h0τ.le.trans ht.1, ht.2⟩
      have := hd htI ⟨le_rfl, zero_le_one⟩ he
      exact (h0τ.trans_le ht.1).ne' this
    filter_upwards [hR.isOpen_compl.mem_nhds hs0] with y hy
    rw [htr]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases le_or_gt t τ with h | h
      · exact ⟨t, ⟨ht.1, h⟩, rfl⟩
      · exact absurd ⟨t, ⟨h.le, ht.2⟩, rfl⟩ hy
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ⟨ht.1, ht.2.trans h1τ⟩, rfl⟩
  obtain ⟨τ, -, -, h1⟩ := key c hs
  obtain ⟨τ', -, -, h2⟩ := key c' hs'
  rw [← h0] at h2
  filter_upwards [h1, h2] with y hy hy'
  rw [hy, hy', h]

theorem ball_of_nhds {c c' : Curve} (h : ∀ᶠ y in 𝓝 (pt 0), (y ∈ c.trace ↔ y ∈ c'.trace)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ Metric.ball (0 : ℂ) ρ, (z ∈ c.finiteTrace ↔ z ∈ c'.finiteTrace) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  exact Metric.eventually_nhds_iff_ball.1 (hpt.continuousAt.eventually h)

/-- Equal stubs give derivative ratios tending to one at the lower end. -/
theorem low_ratio {p : Profile} (hn : p.one = none) {x y : Curve} (hx : x ∈ Mid p) (hy : y ∈ Mid p)
    {r : ℝ} (hr : 0 < r) (h : x.stub r = y.stub r) (s : Side) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (h0 : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => sideD x (s.sign * a n) / sideD y (s.sign * a n)) atTop (𝓝 1) := by
  have hfree : ∀ d ∈ Mid p, Disjoint d.realTrace s.ray := fun d hd =>
    Set.disjoint_left.2 fun t ht htr => Set.disjoint_left.1 (mid_disj hn hd s) ht ⟨t, htr, rfl⟩
  have hag : ∀ᶠ z in 𝓝 (pt 0), (z ∈ y.trace ↔ z ∈ x.trace) := by
    have := agree_near hy.2.1 hx.2.1 (hy.1.1.trans hx.1.1.symm) hr h.symm
    rwa [hy.1.1] at this
  have ht := sideD_ratio_tendsto (c := y) (c' := x) (s := s) hy.2.1 hy.1 (hfree y hy)
    (mid_disj hn hy s) hx.2.1 hx.1 (hfree x hx) (mid_disj hn hx s) (ball_of_nhds hag)
  refine ht.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => mem_ray (ha n)⟩)
  simpa using h0.const_mul s.sign

/-- The same at the upper end, after inversion. -/
theorem high_ratio {p : Profile} (hn : p.one = none) {x y : Curve} (hx : x ∈ Mid p)
    (hy : y ∈ Mid p) {r : ℝ} (hr : 0 < r) (h : x.rev.stub r = y.rev.stub r) (s : Side)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (h0 : Tendsto b atTop atTop) :
    Tendsto (fun n => sideD x (s.sign * b n) / sideD y (s.sign * b n)) atTop (𝓝 1) := by
  have hmid : ∀ d ∈ Mid p, (changeEnds d).Simple ∧ halfChord (changeEnds d) ∧
      Disjoint (changeEnds d).realTrace s.opp.ray ∧
      Disjoint (changeEnds d).trace s.opp.physicalRay := by
    intro d hd
    have hdisj : Disjoint (changeEnds d).trace s.opp.physicalRay := by
      rw [N6_6Pocket.trace_changeEnds, ← N7_2Pocket.exchange_physicalRay_eq_opp]
      exact Set.disjoint_image_of_injective
        (Function.LeftInverse.injective N3_2.exchange_exchange) (mid_disj hn hd s)
    exact ⟨N6_6Pocket.simple_changeEnds hd.2.1, N6_5.halfChord_changeEnds hd.1,
      Set.disjoint_left.2 fun t ht htr => Set.disjoint_left.1 hdisj ht ⟨t, htr, rfl⟩, hdisj⟩
  have hfin : ∀ d ∈ Mid p, d.rev.start = pole := fun d hd => (N31_6.start_rev d).trans hd.1.2.1
  have hag : ∀ᶠ z in 𝓝 (pt 0), (z ∈ (changeEnds y).trace ↔ z ∈ (changeEnds x).trace) := by
    have h1 := agree_near (N14_1.simple_rev hy.2.1) (N14_1.simple_rev hx.2.1)
      ((hfin y hy).trans (hfin x hx).symm) hr h.symm
    rw [hfin y hy] at h1
    have h2 : Tendsto exchange (𝓝 (pt 0)) (𝓝 pole) := by
      have := N17_2Rev.continuous_exchange.tendsto (pt 0)
      rwa [N7_1C.exchange_zero] at this
    filter_upwards [h2.eventually h1] with z hz
    have key : ∀ d : Curve, z ∈ (changeEnds d).trace ↔ exchange z ∈ d.rev.trace := by
      intro d
      rw [N6_6Pocket.trace_changeEnds, N7_3Base.curve_trace_rev]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rwa [N3_2.exchange_exchange]
      · exact fun hz => ⟨_, hz, N3_2.exchange_exchange z⟩
    rw [key, key, hz]
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hmid y hy
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hmid x hx
  have ht := sideD_ratio_tendsto (c := changeEnds y) (c' := changeEnds x) (s := s.opp) hy1 hy2 hy3
    hy4 hx1 hx2 hx3 hx4 (ball_of_nhds hag)
  have hpt : ∀ n, -(s.sign * b n)⁻¹ ∈ s.opp.ray := fun n => by
    show 0 < s.opp.sign * (-(s.sign * b n)⁻¹)
    have : s.opp.sign * (-(s.sign * b n)⁻¹) = (b n)⁻¹ := by
      cases s <;> simp [Side.sign, Side.opp]
    rw [this]; exact inv_pos.2 (hb n)
  have hlim : Tendsto (fun n => -(s.sign * b n)⁻¹) atTop (𝓝[s.opp.ray] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hpt⟩
    have := ((tendsto_inv_atTop_zero.comp h0).const_mul s.sign⁻¹).neg
    simp only [mul_zero, neg_zero, Function.comp_def] at this
    simpa only [mul_inv] using this
  refine (ht.comp hlim).congr fun n => ?_
  simp only [Function.comp_apply]
  rw [N7_2Pocket.sideD_changeEnds hx.2.1 hx.1 (mid_disj hn hx s) (mem_ray (hb n)),
    N7_2Pocket.sideD_changeEnds hy.2.1 hy.1 (mid_disj hn hy s) (mem_ray (hb n))]

/-! ## Laws given by a density -/

theorem tilt_integral {X : Type} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ}
    (hw : Integrable w μ) (h0 : ∀ᵐ x ∂μ, 0 ≤ w x) (f : X → ℝ) :
    ∫ x, f x ∂normalize (weight μ w) = (∫ x, f x * w x ∂μ) / ∫ x, w x ∂μ := by
  have hm : (weight μ w) Set.univ = ENNReal.ofReal (∫ x, w x ∂μ) := by
    unfold weight
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hw h0]
  unfold normalize
  rw [integral_smul_measure, hm, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae h0), smul_eq_mul, div_eq_inv_mul]
  congr 1
  unfold weight
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (h0.mono fun x hx => ?_)
  simp only [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

theorem tilt_prob {X : Type} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ}
    (hw : Integrable w μ) (h0 : ∀ᵐ x ∂μ, 0 ≤ w x) (hpos : 0 < ∫ x, w x ∂μ) :
    IsProbabilityMeasure (normalize (weight μ w)) := by
  have hm : (weight μ w) Set.univ = ENNReal.ofReal (∫ x, w x ∂μ) := by
    unfold weight
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hw h0]
  constructor
  unfold normalize
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel]
  · rw [hm]; exact (ENNReal.ofReal_pos.2 hpos).ne'
  · rw [hm]; exact ENNReal.ofReal_ne_top

/-! ## Union bounds over finitely many sites -/

theorem list_union_le {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (D : ℝ → X → ℝ) (M ε : ℝ) (L : List ℝ) (h : ∀ x ∈ L, μ.real {c | M < D x c} ≤ ε) :
    μ.real {c | ∃ x ∈ L, M < D x c} ≤ L.length * ε := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have he : {c | ∃ x ∈ a :: t, M < D x c} = {c | M < D a c} ∪ {c | ∃ x ∈ t, M < D x c} := by
      ext c; simp
    rw [he]
    refine (measureReal_union_le _ _).trans ?_
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-! ## Uniform tails of the derivative -/

theorem D_tails (k : ℝ) (hk : ordinary k) (n : ℕ) (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ p : Profile, p.valid → p.one = none → p.bounded n B →
      ∀ μ, p.stationary k μ → ∀ x : ℝ, x ≠ 0 → μ.real {c | M < sideD c x} < ε := by
  obtain ⟨C, a, hC, ha, hcap⟩ := Lib.N9_3.StationaryCap k hk n B hB
  obtain ⟨q, hq, hsmall⟩ := Lib.N9_3.Radius hC ha he
  obtain ⟨δ, M, -, hM, h⟩ := Lib.N9_3.BothTails k hk n B hB ε he hq hsmall (hcap q hq)
  exact ⟨M, hM, fun p hp hn hb μ hμ x hx => (h p hp hn hb μ hμ x hx).2⟩

/-! ## The absolute profile: its density is one and the reference law is stationary -/

def absProfile (p : Profile) : Profile := ⟨fun s => (p.wall s).change abs, p.one, p.r⟩

theorem absProfile_valid {p : Profile} (hp : p.valid) : (absProfile p).valid :=
  ⟨fun s => N7_2Algebra.Wall.valid_change (hp.1 s) _, hp.2⟩

theorem abs_stationary {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid)
    (hn : p.one = none) : (absProfile p).stationary k (p.reference k) := by
  have hq := absProfile_valid hp
  have hval : ∀ s r, ((absProfile p).wall s).val r = |(p.wall s).val r| := fun s r =>
    N7_2Algebra.Wall.val_change_eq (hp.1 s) abs r
  have hend : (absProfile p).endsOK := fun s _ => by
    refine ⟨abs_nonneg _, ?_⟩
    show 0 ≤ ((p.wall s).change abs).top
    rw [N7_2Algebra.Wall.top_change_eq (hp.1 s)]
    exact abs_nonneg _
  have hw := N7_2Algebra.Profile.protectedWord_legal hp hk.1
  have heq : ∀ f : ℝ → ℝ, (∀ t : ℝ, f |t| = |t|) →
      chordal k ((absProfile p).wordFor k f) = p.reference k := by
    intro f hf
    refine N14_1.chordal_eq_of_cum hk.1 (N7_2Algebra.Profile.wordFor_ordered hq k f) hw.1
      fun s r hr => ?_
    rw [IGBlueprint.Profile.protectedWord, N7_2Algebra.Profile.wordFor_cum hq k f s hr,
      N7_2Algebra.Profile.wordFor_cum hp k abs s hr]
    have hreq : (absProfile p).required s := Or.inl hn
    have hreq' : p.required s := Or.inl hn
    rw [if_pos hreq, if_pos hreq', hval, hf]
  have h1 : chordal k ((absProfile p).actual k) = p.reference k := heq id fun _ => rfl
  have h2 : (absProfile p).reference k = p.reference k := heq abs fun t => abs_abs t
  have hprob : IsProbabilityMeasure (p.reference k) :=
    N7_2Pocket.isProbabilityMeasure_reference hk hp
  have hmid : ∀ᵐ c ∂p.reference k, (absProfile p).isMiddle c := by
    rw [← h2]
    exact N7_2Pocket.ae_isMiddle_reference hk hq
  have hlaw : (absProfile p).ordinaryLaw k = p.reference k := by
    unfold Profile.ordinaryLaw Profile.restricted
    rw [h1, Measure.restrict_eq_self_of_ae_mem (s := {c | (absProfile p).avoids c})
      (hmid.mono fun c hc => hc.2.2)]
    simp [normalize]
  have := (n7_4 k (absProfile p) hk hq hend).2.2
  rwa [hlaw] at this

/-! ## Independence from the two ends -/

theorem stubs_indep {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid)
    (U : ℕ → Curve → ℝ) (hU : ∀ n, Measurable (U n)) {K : ℝ} (hK : ∀ n x, |U n x| ≤ K)
    (hloc : ∀ r : ℝ, 0 < r → ∀ x ∈ Mid p, ∀ y ∈ Mid p, x.stub r = y.stub r →
      x.rev.stub r = y.rev.stub r → Tendsto (fun n => U n x - U n y) atTop (𝓝 0))
    {Y : Curve → ℝ} (hY : Measurable Y) {C : ℝ} (hC : ∀ x, |Y x| ≤ C) :
    Tendsto (fun n => (∫ x, Y x * U n x ∂p.reference k) -
      (∫ x, Y x ∂p.reference k) * ∫ x, U n x ∂p.reference k) atTop (𝓝 0) := by
  set P := p.reference k with hP
  have hprob : IsProbabilityMeasure P := N7_2Pocket.isProbabilityMeasure_reference hk hp
  have : Nonempty Curve := nonempty_of_isProbabilityMeasure P
  set r : ℕ → ℝ := fun m => 1 / (m + 1) with hr
  have hr0 : ∀ m, 0 < r m := fun m => Nat.one_div_pos_of_nat
  have hrmono : ∀ {m n}, m ≤ n → r n ≤ r m := fun h => Nat.one_div_le_one_div h
  have hrev : Measurable fun c : Curve => c.rev := (N6_3.measurable_stubRev 0).snd
  set S : ℕ → Curve → Curve × Curve := fun m c => stubs (r m) (c, c.rev) with hS
  have hstubs : ∀ t : ℝ, Measurable (stubs t) := fun t =>
    ((N6_3.measurable_stub t).comp measurable_fst).prodMk
      ((N6_3.measurable_stub t).comp measurable_snd)
  have hpair : Measurable fun c : Curve => (c, c.rev) := measurable_id.prodMk hrev
  have hSm : ∀ m, Measurable (S m) := fun m => (hstubs _).comp hpair
  have hnest : ∀ {t t' : ℝ}, 0 < t → t ≤ t' → ∀ q, stubs t (stubs t' q) = stubs t q := by
    intro t t' ht htt q
    simp only [stubs, N6_3.stub_stub _ ht htt]
  have hanti : ∀ m n, m ≤ n → MeasurableSpace.comap (S n) inferInstance ≤
      MeasurableSpace.comap (S m) inferInstance := by
    intro m n hmn
    have e : S n = stubs (r n) ∘ S m :=
      funext fun c => (hnest (hr0 n) (hrmono hmn) _).symm
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hstubs _).comap_le
  have htriv : ∀ A, (∀ m, MeasurableSet[MeasurableSpace.comap (S m) inferInstance] A) →
      P A = 0 ∨ P A = 1 := by
    intro A hA
    choose E hE hEA using hA
    have hAm : MeasurableSet A := by rw [← hEA 0]; exact hSm 0 (hE 0)
    set B : Set (Curve × Curve) := stubs (r 0) ⁻¹' E 0 with hB
    have hBm : MeasurableSet B := hstubs _ (hE 0)
    have hBA : (fun c : Curve => (c, c.rev)) ⁻¹' B = A := hEA 0
    have hgerm : JointGerm (twoEnds P) B := by
      intro t ht
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt ht
      refine ⟨stubs t ⁻¹' (stubs (r m) ⁻¹' E m), ⟨_, hstubs _ (hE m), rfl⟩, ?_⟩
      have hB'm : MeasurableSet (stubs t ⁻¹' (stubs (r m) ⁻¹' E m)) :=
        hstubs _ (hstubs _ (hE m))
      unfold twoEnds
      rw [ae_map_iff hpair.aemeasurable]
      swap
      · exact (hBm.mem.iff hB'm.mem).setOf
      refine Eventually.of_forall fun c => ?_
      show (c, c.rev) ∈ B ↔ stubs (r m) (stubs t (c, c.rev)) ∈ E m
      rw [hnest (hr0 m) hm.le]
      have e1 : (c, c.rev) ∈ B ↔ c ∈ A := by rw [← hBA]; rfl
      rw [e1, ← hEA m]
      rfl
    have h01 := Lib.N9_1.n9_1_of_n6_3 n6_3 k p hk hp B hgerm
    have e : twoEnds P B = P A := by
      unfold twoEnds
      rw [Measure.map_apply hpair hBm, hBA]
    unfold ZeroOne at h01
    rwa [e] at h01
  refine cov_tendsto_zero S hSm hanti htriv (Mid p) (measurableSet_mid p)
    (N7_2Pocket.ae_isMiddle_reference hk hp) U hU
    hK (fun m x hx y hy h => ?_) hY hC
  have h' := Prod.ext_iff.1 h
  exact hloc (r m) (hr0 m) x hx y hy h'.1 h'.2

/-! ## The clipped density and its limit -/

/-- The factor of the new single sites on one side. -/
def Wside (k : ℝ) (p : Profile) (lo hi : Side → Bool) (a b : ℝ) (s : Side) (c : Curve) : ℝ :=
  (if lo s = true ∧ (p.wall s).bottom < 0 then
    N7_2Pocket.sideDMeas s (s.sign * a) c ^ hExponent k (2 * (p.wall s).bottom) else 1) *
  (if hi s = true ∧ (p.wall s).top < 0 then
    N7_2Pocket.sideDMeas s (s.sign * b) c ^ hExponent k (-2 * (p.wall s).top) else 1)

def lowTri (p : Profile) (lo : Side → Bool) (a : ℝ) (s : Side) : List Tri :=
  (lowStep (p.wall s) (lo s) a).map fun x => (s.sign * x.1, x.2, 0)

def highTri (p : Profile) (hi : Side → Bool) (b : ℝ) (s : Side) : List Tri :=
  (highStep (p.wall s) (hi s) b).map fun x => (s.sign * x.1, x.2, 0)

def Nside (k : ℝ) (p : Profile) (lo hi : Side → Bool) (a b : ℝ) (s : Side) (c : Curve) : ℝ :=
  newPairs k c (lowTri p lo a s) (triples (p.wall s) s) (highTri p hi b s)

theorem h_zero (k : ℝ) : hExponent k 0 = 0 := by simp [hExponent]

theorem factor_cut {k : ℝ} {p : Profile} (hn : p.one = none) (lo hi : Side → Bool)
    {a b : Side → ℝ} (hc : ∀ s, (p.wall s).endCuts (a s) (b s)) (s : Side) {c : Curve}
    (hm : c ∈ Mid p) :
    (partialCut p lo hi a b).factor k s c =
      p.factor k s c * Wside k p lo hi (a s) (b s) s c * Nside k p lo hi (a s) (b s) s c := by
  have hreq : p.required s := Or.inl hn
  have hreq' : (partialCut p lo hi a b).required s := Or.inl hn
  rw [factor_eq_lf _ _ _ _ hreq', factor_eq_lf _ _ _ _ hreq, partialCut_wall, cut_triples (hc s)]
  have hA : (lowTri p lo (a s) s).length ≤ 1 := by
    unfold lowTri lowStep; split_ifs <;> simp
  have hB : (highTri p hi (b s) s).length ≤ 1 := by
    unfold highTri highStep; split_ifs <;> simp
  refine (lf_added k c _ _ _ hA hB).trans ?_
  unfold Nside
  congr 2
  have ha := (hc s).1
  have hb := ha.trans (hc s).2.1
  unfold Wside lowTri highTri lowStep highStep
  rw [List.map_append, List.prod_append]
  congr 1
  · split_ifs
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, sf, h_zero,
        sub_zero]
      rw [N7_2Pocket.sideDMeas_eq hm.2.1 hm.1 (mid_disj hn hm s) (mem_ray ha)]
    · simp
  · split_ifs
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, sf, h_zero,
        sub_zero]
      rw [N7_2Pocket.sideDMeas_eq hm.2.1 hm.1 (mid_disj hn hm s) (mem_ray hb)]
    · simp

/-- Exponent bound of the old and new single factors of one side. -/
def Eside (k : ℝ) (p : Profile) (s : Side) : ℝ :=
  ((triples (p.wall s) s).map fun x => |hExponent k x.2.1 - hExponent k x.2.2|).sum +
    |hExponent k (2 * (p.wall s).bottom)| + |hExponent k (-2 * (p.wall s).top)|

def oldSites (p : Profile) (s : Side) : List ℝ := (triples (p.wall s) s).map Prod.fst

theorem single_bound {k : ℝ} {c : Curve} {M : ℝ} (hM : 1 ≤ M) (l : List Tri)
    (h : ∀ x ∈ l, 1 ≤ sideD c x.1 ∧ sideD c x.1 ≤ M) :
    0 ≤ (l.map (sf k c)).prod ∧
      (l.map (sf k c)).prod ≤ M ^ (l.map fun x => |hExponent k x.2.1 - hExponent k x.2.2|).sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h0 : 0 ≤ sf k c x := Real.rpow_nonneg (zero_le_one.trans hx.1) _
    have h1 : sf k c x ≤ M ^ |hExponent k x.2.1 - hExponent k x.2.2| :=
      (Real.rpow_le_rpow_of_exponent_le hx.1 (le_abs_self _)).trans
        (Real.rpow_le_rpow (zero_le_one.trans hx.1) hx.2 (abs_nonneg _))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨mul_nonneg h0 ht.1, ?_⟩
    rw [Real.rpow_add (zero_lt_one.trans_le hM)]
    exact mul_le_mul h1 ht.2 ht.1 (Real.rpow_nonneg (zero_le_one.trans hM) _)

def cpair (k : ℝ) (x y : Tri) : ℝ := max 1 ((1 - |x.1| / |y.1|) ^ pe k x y)

theorem triples_pairwise {u : Wall} (hu : u.valid) (s : Side) :
    (triples u s).Pairwise fun x y => 0 < |x.1| ∧ |x.1| < |y.1| := by
  unfold triples
  rw [List.pairwise_map, List.pairwise_iff_get]
  intro i j hij
  have hi := hu.2 i
  have hj := hu.2 j
  have h := hu.1 hij
  show 0 < |s.sign * u.pos i| ∧ |s.sign * u.pos i| < |s.sign * u.pos j|
  rw [abs_side s hi, abs_side s hj]
  exact ⟨hi, h⟩

theorem mem_triples {u : Wall} (hu : u.valid) {s : Side} {x : Tri} (hx : x ∈ triples u s) :
    ∃ t : ℝ, 0 < t ∧ x.1 = s.sign * t := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, rfl⟩ := List.get_of_mem hy
  exact ⟨_, hu.2 i, rfl⟩

theorem factor_bound {k : ℝ} {p : Profile} (hp : p.valid) (hn : p.one = none) {c : Curve}
    (hm : c ∈ Mid p) (s : Side) {M : ℝ} (hM : 1 ≤ M) (h : ∀ x ∈ oldSites p s, sideD c x ≤ M) :
    p.factor k s c ≤ pairProd (cpair k) (triples (p.wall s) s) *
      M ^ ((triples (p.wall s) s).map fun x => |hExponent k x.2.1 - hExponent k x.2.2|).sum := by
  rw [factor_eq_lf _ _ _ _ (show p.required s from Or.inl hn)]
  have h1 := single_bound (k := k) (c := c) hM (triples (p.wall s) s) fun x hx => by
    obtain ⟨t, ht, e⟩ := mem_triples (hp.1 s) hx
    refine ⟨?_, h _ (List.mem_map_of_mem hx)⟩
    rw [e]; exact one_le_D hn hm ht
  have h2 := pairProd_bounds (g := pf k c) (g' := cpair k) (triples_pairwise (hp.1 s) s)
    fun x y hxy hx hy => by
      obtain ⟨t, ht, e⟩ := mem_triples (hp.1 s) hx
      obtain ⟨t', ht', e'⟩ := mem_triples (hp.1 s) hy
      have htt : t < t' := by
        have := hxy.2
        rwa [e, e', abs_side s ht, abs_side s ht'] at this
      have hr := ratio_bounds hn hm (s := s) ht htt
      rw [← e, ← e'] at hr
      have habs : |x.1| / |y.1| = t / t' := by rw [e, e', abs_side s ht, abs_side s ht']
      have hlt : t / t' < 1 := (div_lt_one ht').2 htt
      have hpos : 0 < 1 - sideRatio c x.1 y.1 := by linarith [hr.2]
      refine ⟨Real.rpow_nonneg hpos.le _, ?_⟩
      unfold pf cpair
      rw [habs]
      rcases le_total 0 (pe k x y) with he | he
      · exact (Real.rpow_le_one hpos.le (by linarith [hr.1]) he).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hr.2]) he).trans
          (le_max_right _ _)
  unfold lf
  rw [mul_comm]
  exact mul_le_mul h2.2 h1.2 h1.1 (h2.1.trans h2.2)

theorem factor_nonneg' {k : ℝ} {p : Profile} (hp : p.valid) {c : Curve} (hm : c ∈ Mid p)
    (s : Side) : 0 ≤ p.factor k s c :=
  (N7_2Pocket.factor_pos_of_isMiddle hp hm s).le

theorem Dpow_bounds {d M e E : ℝ} (hd : 1 ≤ d) (hdM : d ≤ M) (he : |e| ≤ E) :
    d ^ e ≤ M ^ E ∧ (M ^ E)⁻¹ ≤ d ^ e := by
  have h0 : 0 < d := zero_lt_one.trans_le hd
  have hE : 0 ≤ E := (abs_nonneg _).trans he
  have hM : M ^ E ≥ d ^ |e| :=
    (Real.rpow_le_rpow_of_exponent_le (hd.trans hdM) he |> fun h =>
      (Real.rpow_le_rpow h0.le hdM (abs_nonneg _)).trans h)
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hd (le_abs_self _)).trans hM, ?_⟩
  calc (M ^ E)⁻¹ ≤ (d ^ |e|)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos h0 _) hM
    _ = d ^ (-|e|) := (Real.rpow_neg h0.le _).symm
    _ ≤ d ^ e := Real.rpow_le_rpow_of_exponent_le hd (neg_abs_le e)

theorem Wside_bounds {k : ℝ} {p : Profile} (hn : p.one = none) (lo hi : Side → Bool)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : Side) {c : Curve} (hm : c ∈ Mid p) {M : ℝ}
    (hM : 1 ≤ M) (h1 : sideD c (s.sign * a) ≤ M) (h2 : sideD c (s.sign * b) ≤ M) :
    let E1 := |hExponent k (2 * (p.wall s).bottom)|
    let E2 := |hExponent k (-2 * (p.wall s).top)|
    Wside k p lo hi a b s c ≤ M ^ (E1 + E2) ∧ (M ^ (E1 + E2))⁻¹ ≤ Wside k p lo hi a b s c := by
  intro E1 E2
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hfac : ∀ (P : Prop) [Decidable P] (x e E : ℝ), 0 < x → 1 ≤ sideD c x → sideD c x ≤ M →
      N7_2Pocket.sideDMeas s x c = sideD c x → |e| ≤ E →
      (if P then N7_2Pocket.sideDMeas s x c ^ e else 1) ≤ M ^ E ∧
        (M ^ E)⁻¹ ≤ (if P then N7_2Pocket.sideDMeas s x c ^ e else 1) ∨ True :=
    fun _ _ _ _ _ _ _ _ _ _ => Or.inr trivial
  have key : ∀ (P : Prop) [Decidable P] (t e : ℝ), 0 < t → sideD c (s.sign * t) ≤ M →
      (if P then N7_2Pocket.sideDMeas s (s.sign * t) c ^ e else 1) ≤ M ^ |e| ∧
        (M ^ |e|)⁻¹ ≤ (if P then N7_2Pocket.sideDMeas s (s.sign * t) c ^ e else 1) := by
    intro P _ t e ht htM
    have h1M : 1 ≤ M ^ |e| := Real.one_le_rpow hM (abs_nonneg _)
    split_ifs
    · rw [N7_2Pocket.sideDMeas_eq hm.2.1 hm.1 (mid_disj hn hm s) (mem_ray ht)]
      exact Dpow_bounds (one_le_D hn hm ht) htM le_rfl
    · exact ⟨h1M, inv_le_one_of_one_le₀ h1M⟩
  have k1 := key (lo s = true ∧ (p.wall s).bottom < 0) a (hExponent k (2 * (p.wall s).bottom)) ha h1
  have k2 := key (hi s = true ∧ (p.wall s).top < 0) b (hExponent k (-2 * (p.wall s).top)) hb h2
  have hnn : ∀ e : ℝ, 0 ≤ (M ^ |e|)⁻¹ := fun e => inv_nonneg.2 (Real.rpow_nonneg hM0.le _)
  unfold Wside
  rw [Real.rpow_add hM0, mul_inv]
  exact ⟨mul_le_mul k1.1 k2.1 ((hnn _).trans k2.2) (Real.rpow_nonneg hM0.le _),
    mul_le_mul k1.2 k2.2 (hnn _) ((hnn _).trans k1.2)⟩

theorem Wside_pos {k : ℝ} {p : Profile} (hn : p.one = none) (lo hi : Side → Bool)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : Side) {c : Curve} (hm : c ∈ Mid p) :
    0 < Wside k p lo hi a b s c := by
  have key : ∀ (P : Prop) [Decidable P] (t e : ℝ), 0 < t →
      0 < (if P then N7_2Pocket.sideDMeas s (s.sign * t) c ^ e else 1) := by
    intro P _ t e ht
    split_ifs
    · rw [N7_2Pocket.sideDMeas_eq hm.2.1 hm.1 (mid_disj hn hm s) (mem_ray ht)]
      exact Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_D hn hm ht)) _
    · exact one_pos
  exact mul_pos (key _ a _ ha) (key _ b _ hb)

theorem Wside_ratio {k : ℝ} {p : Profile} (hn : p.one = none) (lo hi : Side → Bool)
    {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (ha0 : Tendsto a atTop (𝓝 0))
    (hbt : Tendsto b atTop atTop) (s : Side) {x y : Curve} (hx : x ∈ Mid p) (hy : y ∈ Mid p)
    {r : ℝ} (hr : 0 < r) (h1 : x.stub r = y.stub r) (h2 : x.rev.stub r = y.rev.stub r) :
    Tendsto (fun n => Wside k p lo hi (a n) (b n) s x / Wside k p lo hi (a n) (b n) s y)
      atTop (𝓝 1) := by
  have key : ∀ (P : Prop) [Decidable P] (t : ℕ → ℝ) (e : ℝ), (∀ n, 0 < t n) →
      Tendsto (fun n => sideD x (s.sign * t n) / sideD y (s.sign * t n)) atTop (𝓝 1) →
      Tendsto (fun n => (if P then N7_2Pocket.sideDMeas s (s.sign * t n) x ^ e else 1) /
        (if P then N7_2Pocket.sideDMeas s (s.sign * t n) y ^ e else 1)) atTop (𝓝 1) := by
    intro P _ t e ht hlim
    by_cases hP : P
    · have := hlim.rpow_const (p := e) (Or.inl one_ne_zero)
      rw [Real.one_rpow] at this
      refine this.congr fun n => ?_
      rw [if_pos hP, if_pos hP,
        N7_2Pocket.sideDMeas_eq hx.2.1 hx.1 (mid_disj hn hx s) (mem_ray (ht n)),
        N7_2Pocket.sideDMeas_eq hy.2.1 hy.1 (mid_disj hn hy s) (mem_ray (ht n)),
        Real.div_rpow (zero_le_one.trans (one_le_D hn hx (ht n)))
          (zero_le_one.trans (one_le_D hn hy (ht n)))]
    · simp [hP]
  have k1 := key (lo s = true ∧ (p.wall s).bottom < 0) a (hExponent k (2 * (p.wall s).bottom)) ha
    (low_ratio hn hx hy hr h1 s ha ha0)
  have k2 := key (hi s = true ∧ (p.wall s).top < 0) b (hExponent k (-2 * (p.wall s).top)) hb
    (high_ratio hn hx hy hr h2 s hb hbt)
  have := k1.mul k2
  rw [mul_one] at this
  refine this.congr fun n => ?_
  unfold Wside
  rw [mul_div_mul_comm]

theorem Nside_tendsto {k : ℝ} {p : Profile} (hp : p.valid) (hn : p.one = none)
    (lo hi : Side → Bool) {a b : ℕ → ℝ} {s : Side} (hc : ∀ n, (p.wall s).endCuts (a n) (b n))
    (ha0 : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop atTop) :
    Tendsto (fun z : ℕ × Curve => Nside k p lo hi (a z.1) (b z.1) s z.2)
      (atTop ×ˢ 𝓟 (Mid p)) (𝓝 1) := by
  have ha : ∀ n, 0 < a n := fun n => (hc n).1
  have hab : ∀ n, a n < b n := fun n => (hc n).2.1
  have hb : ∀ n, 0 < b n := fun n => (ha n).trans (hab n)
  have hbinv : Tendsto (fun n => (b n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hbt
  have hstep : ∀ y ∈ (p.wall s).steps, (∀ n, a n < y.1) ∧ (∀ n, y.1 < b n) ∧ 0 < y.1 :=
    fun y hy => ⟨fun n => (mem_of_endCuts (hc n) y hy).1, fun n => (mem_of_endCuts (hc n) y hy).2,
      (ha 0).trans (mem_of_endCuts (hc 0) y hy).1⟩
  have hprod : ∀ (l : List (ℝ × ℝ)) (F : ℝ × ℝ → ℕ × Curve → ℝ),
      (∀ y ∈ l, Tendsto (F y) (atTop ×ˢ 𝓟 (Mid p)) (𝓝 1)) →
      Tendsto (fun z => (l.map fun y => F y z).prod) (atTop ×ˢ 𝓟 (Mid p)) (𝓝 1) := by
    intro l F hF
    have := tendsto_list_prod l (f := F) (a := fun _ => (1 : ℝ)) hF
    simpa using this
  -- pairs of an added site with an old one or with the other added site
  have low_old : ∀ y ∈ (p.wall s).steps, ∀ e1 e2 e3 e4 : ℝ,
      Tendsto (fun z : ℕ × Curve => pf k z.2 (s.sign * a z.1, e1, e2) (s.sign * y.1, e3, e4))
        (atTop ×ˢ 𝓟 (Mid p)) (𝓝 1) := fun y hy e1 e2 e3 e4 => by
    change Tendsto (fun z : ℕ × Curve => (1 - sideRatio z.2 (s.sign * a z.1) (s.sign * y.1)) ^
      ((e1 * e3 - e2 * e4) / (2 * k))) (atTop ×ˢ 𝓟 (Mid p)) (𝓝 1)
    refine pair_tendsto hn s ha (y := fun _ => y.1) (hstep y hy).1 ?_ _
    simpa using ha0.div_const y.1
  have old_high : ∀ y ∈ (p.wall s).steps, ∀ e1 e2 e3 e4 : ℝ,
      Tendsto (fun z : ℕ × Curve => pf k z.2 (s.sign * y.1, e1, e2) (s.sign * b z.1, e3, e4))
        (atTop ×ˢ 𝓟 (Mid p)) (𝓝 1) := fun y hy e1 e2 e3 e4 => by
    change Tendsto (fun z : ℕ × Curve => (1 - sideRatio z.2 (s.sign * y.1) (s.sign * b z.1)) ^
      ((e1 * e3 - e2 * e4) / (2 * k))) (atTop ×ˢ 𝓟 (Mid p)) (𝓝 1)
    refine pair_tendsto hn s (x := fun _ => y.1) (fun _ => (hstep y hy).2.2) (hstep y hy).2.1 ?_ _
    simpa [div_eq_mul_inv] using hbinv.const_mul y.1
  have low_high : ∀ e1 e2 e3 e4 : ℝ,
      Tendsto (fun z : ℕ × Curve => pf k z.2 (s.sign * a z.1, e1, e2) (s.sign * b z.1, e3, e4))
        (atTop ×ˢ 𝓟 (Mid p)) (𝓝 1) := fun e1 e2 e3 e4 => by
    change Tendsto (fun z : ℕ × Curve => (1 - sideRatio z.2 (s.sign * a z.1) (s.sign * b z.1)) ^
      ((e1 * e3 - e2 * e4) / (2 * k))) (atTop ×ˢ 𝓟 (Mid p)) (𝓝 1)
    refine pair_tendsto hn s ha hab ?_ _
    simpa [div_eq_mul_inv] using ha0.mul hbinv
  have hA : ∀ e1 : ℝ, Tendsto (fun z : ℕ × Curve =>
      ((triples (p.wall s) s ++ highTri p hi (b z.1) s).map
        (pf k z.2 (s.sign * a z.1, e1, 0))).prod) (atTop ×ˢ 𝓟 (Mid p)) (𝓝 1) := by
    intro e1
    simp only [List.map_append, List.prod_append, triples, highTri, highStep, List.map_map]
    have h1 := hprod (p.wall s).steps
      (fun y z => pf k z.2 (s.sign * a z.1, e1, 0) (tri (p.wall s) s y))
      fun y hy => low_old y hy _ _ _ _
    have h2 : Tendsto (fun z : ℕ × Curve =>
        ((if hi s = true ∧ (p.wall s).top < 0 then [(b z.1, -2 * (p.wall s).top)] else []).map
          (pf k z.2 (s.sign * a z.1, e1, 0) ∘ fun x => ((s.sign * x.1, x.2, 0) : Tri))).prod)
        (atTop ×ˢ 𝓟 (Mid p)) (𝓝 1) := by
      split_ifs
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          Function.comp_apply]
        exact low_high _ _ _ _
      · simp only [List.map_nil, List.prod_nil]
        exact tendsto_const_nhds
    have := h1.mul h2
    rwa [mul_one] at this
  have hB : ∀ e2 : ℝ, Tendsto (fun z : ℕ × Curve =>
      ((triples (p.wall s) s).map fun x => pf k z.2 x (s.sign * b z.1, e2, 0)).prod)
      (atTop ×ˢ 𝓟 (Mid p)) (𝓝 1) := by
    intro e2
    simp only [triples, List.map_map]
    exact hprod (p.wall s).steps
      (fun y z => pf k z.2 (tri (p.wall s) s y) (s.sign * b z.1, e2, 0)) fun y hy => old_high y hy _ _ _ _
  unfold Nside newPairs
  rw [show (1 : ℝ) = 1 * 1 by ring]
  refine Tendsto.mul ?_ ?_
  · unfold lowTri lowStep
    split_ifs
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact hA _
    · simp only [List.map_nil, List.prod_nil]
      exact tendsto_const_nhds
  · unfold highTri highStep
    split_ifs
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact hB _
    · simp only [List.map_nil, List.prod_nil]
      exact tendsto_const_nhds

/-- Factor of all new single sites. -/
def Wall2 (k : ℝ) (p : Profile) (lo hi : Side → Bool) (a b : Side → ℝ) (c : Curve) : ℝ :=
  Wside k p lo hi (a .left) (b .left) .left c * Wside k p lo hi (a .right) (b .right) .right c

def Nall (k : ℝ) (p : Profile) (lo hi : Side → Bool) (a b : Side → ℝ) (c : Curve) : ℝ :=
  Nside k p lo hi (a .left) (b .left) .left c * Nside k p lo hi (a .right) (b .right) .right c

theorem measurable_Wall2 (k : ℝ) (p : Profile) (lo hi : Side → Bool) (a b : Side → ℝ) :
    Measurable (Wall2 k p lo hi a b) := by
  have h : ∀ s, Measurable (Wside k p lo hi (a s) (b s) s) := by
    intro s
    unfold Wside
    refine Measurable.mul ?_ ?_
    · split_ifs
      · exact (N7_2Pocket.measurable_sideDMeas _ _).pow_const _
      · exact measurable_const
    · split_ifs
      · exact (N7_2Pocket.measurable_sideDMeas _ _).pow_const _
      · exact measurable_const
  exact (h .left).mul (h .right)

theorem density_cut {k : ℝ} {p : Profile} (hn : p.one = none) (lo hi : Side → Bool)
    {a b : Side → ℝ} (hc : ∀ s, (p.wall s).endCuts (a s) (b s)) {c : Curve} (hm : c ∈ Mid p) :
    (partialCut p lo hi a b).density k c =
      p.density k c * Wall2 k p lo hi a b c * Nall k p lo hi a b c := by
  unfold Profile.density Wall2 Nall
  rw [factor_cut hn lo hi hc .left hm, factor_cut hn lo hi hc .right hm]
  ring

theorem cut_valid {p : Profile} (hp : p.valid) (lo hi : Side → Bool) {a b : Side → ℝ}
    (hc : ∀ s, (p.wall s).endCuts (a s) (b s)) : (partialCut p lo hi a b).valid :=
  ⟨fun s => cutWall_valid (hp.1 s) (hc s), hp.2⟩

theorem cut_reference {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (lo hi : Side → Bool)
    {a b : Side → ℝ} (hc : ∀ s, (p.wall s).endCuts (a s) (b s)) :
    (partialCut p lo hi a b).reference k = p.reference k := by
  have hv := cut_valid hp lo hi hc
  refine N14_1.chordal_eq_of_cum hk.1 (N7_2Algebra.Profile.wordFor_ordered hv k abs)
    (N7_2Algebra.Profile.wordFor_ordered hp k abs) fun s r hr => ?_
  rw [IGBlueprint.Profile.protectedWord, IGBlueprint.Profile.protectedWord,
    N7_2Algebra.Profile.wordFor_cum hv k abs s hr, N7_2Algebra.Profile.wordFor_cum hp k abs s hr,
    partialCut_wall, cut_abs_val (hc s)]
  rfl

theorem clipped {k : ℝ} (hk : ordinary k) : CutLimit k := by
  intro p hp hn lo hi a b hsh hgood
  set P := p.reference k with hP
  have hprob : IsProbabilityMeasure P := N7_2Pocket.isProbabilityMeasure_reference hk hp
  have hc : ∀ n s, (p.wall s).endCuts (a n s) (b n s) := hsh.1
  have ha : ∀ n s, 0 < a n s := fun n s => (hc n s).1
  have hb : ∀ n s, 0 < b n s := fun n s => (ha n s).trans (hc n s).2.1
  set v : ℕ → Profile := fun n => partialCut p lo hi (a n) (b n) with hv
  have hvv : ∀ n, (v n).valid := fun n => cut_valid hp lo hi (hc n)
  have hvn : ∀ n, (v n).one = none := fun _ => hn
  have hmid : ∀ᵐ c ∂P, c ∈ Mid p := N7_2Pocket.ae_isMiddle_reference hk hp
  -- the old density and the added factors
  set T : Curve → ℝ := fun c => max (N7_2Pocket.densityMeas p k c) 0 with hT
  set W : ℕ → Curve → ℝ := fun n c => max (Wall2 k p lo hi (a n) (b n) c) 0 with hW
  set B : ℕ → Curve → ℝ := fun n c =>
    max (N7_2Pocket.densityMeas (v n) k c / (T c * W n c)) 0 with hB
  have hTm : Measurable T := (N7_2Pocket.measurable_densityMeas p k).max measurable_const
  have hWm : ∀ n, Measurable (W n) := fun n => (measurable_Wall2 _ _ _ _ _ _).max measurable_const
  have hBm : ∀ n, Measurable (B n) := fun n =>
    ((N7_2Pocket.measurable_densityMeas (v n) k).div (hTm.mul (hWm n))).max measurable_const
  have hval : ∀ c ∈ Mid p, T c = p.density k c ∧ 0 < T c ∧ ∀ n,
      W n c = Wall2 k p lo hi (a n) (b n) c ∧ 0 < W n c ∧
      (v n).density k c = T c * W n c * B n c ∧ B n c = Nall k p lo hi (a n) (b n) c := by
    intro c hm
    have hd : 0 < p.density k c := N7_2Pocket.density_pos_of_isMiddle hp hm
    have hTc : T c = p.density k c := by
      simp only [hT, N7_2Pocket.densityMeas_eq_of_isMiddle hp hm, max_eq_left hd.le]
    refine ⟨hTc, hTc ▸ hd, fun n => ?_⟩
    have hWp : 0 < Wall2 k p lo hi (a n) (b n) c :=
      mul_pos (Wside_pos hn lo hi (ha n _) (hb n _) _ hm)
        (Wside_pos hn lo hi (ha n _) (hb n _) _ hm)
    have hWc : W n c = Wall2 k p lo hi (a n) (b n) c := max_eq_left hWp.le
    have hm' : (v n).isMiddle c := ⟨hm.1, hm.2.1, hm.2.2⟩
    have hdv : 0 < (v n).density k c := N7_2Pocket.density_pos_of_isMiddle (hvv n) hm'
    have hBc : B n c = (v n).density k c / (T c * W n c) := by
      simp only [hB, N7_2Pocket.densityMeas_eq_of_isMiddle (hvv n) hm']
      exact max_eq_left (div_nonneg hdv.le
        (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
    have hne : T c * W n c ≠ 0 := by rw [hTc, hWc]; exact (mul_pos hd hWp).ne'
    refine ⟨hWc, hWc ▸ hWp, ?_, ?_⟩
    · rw [hBc, mul_div_cancel₀ _ hne]
    · rw [hBc, density_cut hn lo hi (hc n) hm, hTc, hWc,
        mul_div_cancel_left₀ _ (mul_pos hd hWp).ne']
  have hae : ∀ n, (fun c => (v n).density k c) =ᵐ[P] fun c => T c * W n c * B n c :=
    fun n => hmid.mono fun c hm => ((hval c hm).2.2 n).2.2.1
  -- integrability of the cut densities and their laws
  have htilt : ∀ n, Integrable (fun c => T c * W n c * B n c) P ∧
      0 < ∫ c, T c * W n c * B n c ∂P ∧
      (v n).Q k = normalize (weight P fun c => T c * W n c * B n c) := by
    intro n
    have href : (v n).reference k = P := cut_reference hk hp lo hi (hc n)
    obtain ⟨⟨hint, -, hpos, hQ⟩, -⟩ := (hgood n).1
    rw [href] at hint hpos hQ
    refine ⟨hint.congr (hae n), integral_congr_ae (hae n) ▸ hpos, hQ.trans ?_⟩
    unfold weight
    congr 1
    exact withDensity_congr_ae ((hae n).mono fun c hc => congrArg ENNReal.ofReal hc)
  have hfi := fun n => (htilt n).1
  have hZ := fun n => (htilt n).2.1
  have hnn : ∀ n, ∀ᵐ c ∂P, 0 ≤ T c * W n c * B n c := fun n => Eventually.of_forall fun c =>
    mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  -- sizes of the profiles
  set nb : ℕ := (p.wall .left).steps.length + (p.wall .right).steps.length + 2 with hnb
  obtain ⟨Bd, hBd0, hBd⟩ : ∃ Bd : ℝ, 0 ≤ Bd ∧ ∀ s r, |(p.wall s).val r| ≤ Bd := by
    have h1 : ∀ s, ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |(p.wall s).val r| ≤ C := by
      intro s
      refine ⟨|(p.wall s).bottom| + ∑ i, |(p.wall s).diff i|,
        add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun r => ?_⟩
      unfold Wall.val
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => ?_)))
      split_ifs <;> simp
    obtain ⟨C1, h10, h11⟩ := h1 .left
    obtain ⟨C2, h20, h21⟩ := h1 .right
    refine ⟨max C1 C2, le_max_of_le_left h10, fun s r => ?_⟩
    cases s
    · exact (h11 r).trans (le_max_left _ _)
    · exact (h21 r).trans (le_max_right _ _)
  have hlen : ∀ s : Side, (p.wall s).steps.length + 2 ≤ nb := by
    intro s; cases s <;> omega
  have hbd : ∀ n, (v n).bounded nb Bd := by
    intro n s
    refine ⟨?_, fun r _ => ?_⟩
    · show (cutWall (p.wall s) (lo s) (hi s) (a n s) (b n s)).steps.length ≤ nb
      rw [cutWall_steps]
      have h1 : (lowStep (p.wall s) (lo s) (a n s)).length ≤ 1 := by
        unfold lowStep; split_ifs <;> simp
      have h2 : (highStep (p.wall s) (hi s) (b n s)).length ≤ 1 := by
        unfold highStep; split_ifs <;> simp
      simp only [List.length_append]
      have := hlen s
      omega
    · show |(cutWall (p.wall s) (lo s) (hi s) (a n s) (b n s)).val r| ≤ Bd
      rw [cut_abs_val (hc n s)]
      exact hBd s r
  have habd : (absProfile p).bounded nb Bd := by
    intro s
    refine ⟨?_, fun r _ => ?_⟩
    · show ((p.wall s).change abs).steps.length ≤ nb
      simp only [Wall.change, List.length_map]
      have := hlen s
      omega
    · show |((p.wall s).change abs).val r| ≤ Bd
      rw [N7_2Algebra.Wall.val_change_eq (hp.1 s), abs_abs]
      exact hBd s r
  -- the finitely many sites
  set X : ℕ → List ℝ := fun n =>
    oldSites p .left ++ oldSites p .right ++
      [Side.left.sign * a n .left, Side.left.sign * b n .left,
        Side.right.sign * a n .right, Side.right.sign * b n .right] with hX
  set N : ℕ := (oldSites p .left).length + (oldSites p .right).length + 4 with hN
  have hXlen : ∀ n, (X n).length = N := fun n => by
    simp only [hX, hN, List.length_append, List.length_cons, List.length_nil]
  have hX0 : ∀ n, ∀ x ∈ X n, x ≠ 0 := by
    intro n x hx
    have hne : ∀ (s : Side) (t : ℝ), 0 < t → s.sign * t ≠ 0 := fun s t ht => by
      cases s <;> simp [Side.sign, ht.ne']
    have hold : ∀ s, ∀ y ∈ oldSites p s, y ≠ 0 := by
      intro s y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      obtain ⟨t, ht, e⟩ := mem_triples (hp.1 s) hz
      rw [e]; exact hne s t ht
    simp only [hX, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h | h) | h | h | h | h
    · exact hold _ _ h
    · exact hold _ _ h
    all_goals subst h
    · exact hne _ _ (ha n _)
    · exact hne _ _ (hb n _)
    · exact hne _ _ (ha n _)
    · exact hne _ _ (hb n _)
  set E : ℝ := Eside k p .left + Eside k p .right with hE
  set C0 : ℝ := max 1 (pairProd (cpair k) (triples (p.wall .left) .left)) *
    max 1 (pairProd (cpair k) (triples (p.wall .right) .right)) with hC0
  have hC01 : 1 ≤ C0 := by
    have := mul_le_mul (le_max_left (1 : ℝ) (pairProd (cpair k) (triples (p.wall .left) .left)))
      (le_max_left (1 : ℝ) (pairProd (cpair k) (triples (p.wall .right) .right))) zero_le_one
      (zero_le_one.trans (le_max_left _ _))
    rwa [one_mul] at this
  have hsum0 : ∀ s, 0 ≤ ((triples (p.wall s) s).map
      fun x => |hExponent k x.2.1 - hExponent k x.2.2|).sum := fun s =>
    List.sum_nonneg fun y hy => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      exact abs_nonneg _
  have hE0 : 0 ≤ E := by
    have h : ∀ s, 0 ≤ Eside k p s := fun s =>
      add_nonneg (add_nonneg (hsum0 s) (abs_nonneg _)) (abs_nonneg _)
    exact add_nonneg (h _) (h _)
  -- if all derivatives at the sites are at most `M` then both factors are controlled
  have hcontrol : ∀ n, ∀ c ∈ Mid p, ∀ M : ℝ, 1 ≤ M → (∀ x ∈ X n, sideD c x ≤ M) →
      T c ≤ C0 * M ^ E ∧ W n c ≤ M ^ E ∧ (M ^ E)⁻¹ ≤ W n c := by
    intro n c hm M hM hD
    have hM0 : 0 < M := zero_lt_one.trans_le hM
    have hold : ∀ s, ∀ x ∈ oldSites p s, sideD c x ≤ M := by
      intro s x hx
      refine hD x ?_
      cases s <;> simp [hX, hx]
    have hnew : ∀ s : Side, sideD c (s.sign * a n s) ≤ M ∧ sideD c (s.sign * b n s) ≤ M := by
      intro s
      cases s <;> exact ⟨hD _ (by simp [hX]), hD _ (by simp [hX])⟩
    have hF : ∀ s, p.factor k s c ≤
        max 1 (pairProd (cpair k) (triples (p.wall s) s)) * M ^ Eside k p s := by
      intro s
      refine (factor_bound hp hn hm s hM (hold s)).trans ?_
      refine mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hM ?_)
        (Real.rpow_nonneg hM0.le _) (zero_le_one.trans (le_max_left _ _))
      unfold Eside
      linarith [abs_nonneg (hExponent k (2 * (p.wall s).bottom)),
        abs_nonneg (hExponent k (-2 * (p.wall s).top))]
    have hWs : ∀ s : Side, Wside k p lo hi (a n s) (b n s) s c ≤ M ^ Eside k p s ∧
        (M ^ Eside k p s)⁻¹ ≤ Wside k p lo hi (a n s) (b n s) s c := by
      intro s
      have h := Wside_bounds (k := k) hn lo hi (ha n s) (hb n s) s hm hM (hnew s).1 (hnew s).2
      have hle : |hExponent k (2 * (p.wall s).bottom)| + |hExponent k (-2 * (p.wall s).top)| ≤
          Eside k p s := by
        unfold Eside
        linarith [hsum0 s]
      have hp' := Real.rpow_le_rpow_of_exponent_le hM hle
      exact ⟨h.1.trans hp', (inv_anti₀ (Real.rpow_pos_of_pos hM0 _) hp').trans h.2⟩
    have hsplit : M ^ E = M ^ Eside k p .left * M ^ Eside k p .right := Real.rpow_add hM0 _ _
    have hpos : ∀ s, 0 < Wside k p lo hi (a n s) (b n s) s c := fun s =>
      Wside_pos hn lo hi (ha n s) (hb n s) s hm
    refine ⟨?_, ?_, ?_⟩
    · rw [(hval c hm).1, hsplit, hC0]
      unfold Profile.density
      refine (mul_le_mul (hF .left) (hF .right) (factor_nonneg' hp hm _)
        (mul_nonneg (zero_le_one.trans (le_max_left _ _))
          (Real.rpow_nonneg hM0.le _))).trans_eq ?_
      ring
    · rw [((hval c hm).2.2 n).1, hsplit]
      exact mul_le_mul (hWs _).1 (hWs _).1 (hpos _).le (Real.rpow_nonneg hM0.le _)
    · rw [((hval c hm).2.2 n).1, hsplit, mul_inv]
      exact mul_le_mul (hWs _).2 (hWs _).2 (inv_nonneg.2 (Real.rpow_nonneg hM0.le _)) (hpos _).le
  -- tightness under the cut laws
  have htight : ∀ ε > 0, ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ n,
      ∫ c in {c | K < T c ∨ K < W n c}, T c * W n c * B n c ∂P ≤
        ε * ∫ c, T c * W n c * B n c ∂P := by
    intro ε hε
    have hε' : 0 < ε / (N + 1) := div_pos hε (by positivity)
    obtain ⟨M, hM0, hM⟩ := D_tails k hk nb Bd hBd0 _ hε'
    set M' := max M 1 with hM'
    have hM1 : 1 ≤ M' := le_max_right _ _
    refine ⟨C0 * M' ^ E, fun K hK n => ?_⟩
    set F := {c : Curve | ∃ x ∈ X n, M' < sideD c x} with hF
    have hsub : {c | K < T c ∨ K < W n c} ≤ᵐ[P] F := by
      refine hmid.mono fun c hm hcK => ?_
      by_contra hcF
      have hD : ∀ x ∈ X n, sideD c x ≤ M' := fun x hx =>
        not_lt.1 fun h => hcF ⟨x, hx, h⟩
      have h := hcontrol n c hm M' hM1 hD
      have h2 : M' ^ E ≤ C0 * M' ^ E :=
        le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hM1) _) hC01
      rcases hcK with h' | h'
      · exact absurd (h.1.trans hK) (not_le.2 h')
      · exact absurd ((h.2.1.trans h2).trans hK) (not_le.2 h')
    have hQp : IsProbabilityMeasure ((v n).Q k) := (hgood n).1.2
    have hQF : ((v n).Q k).real F ≤ N * (ε / (N + 1)) := by
      rw [← hXlen n]
      refine list_union_le _ (fun x c => sideD c x) M' _ (X n) fun x hx => ?_
      rw [hXlen n]
      refine (measureReal_mono (fun c (hc : M' < sideD c x) => ?_)).trans
        (hM (v n) (hvv n) (hvn n) (hbd n) _ (hgood n).2.1 x (hX0 n x hx)).le
      exact (le_max_left M 1).trans_lt hc
    have hint : ∫ c in F, T c * W n c * B n c ∂P =
        ((v n).Q k).real F * ∫ c, T c * W n c * B n c ∂P := by
      have hmF : MeasurableSet (toMeasurable ((v n).Q k) F) := measurableSet_toMeasurable _ _
      have h1 : ((v n).Q k).real F =
          (∫ c in F, T c * W n c * B n c ∂P) / ∫ c, T c * W n c * B n c ∂P := by
        have hm : (weight P fun c => T c * W n c * B n c) Set.univ =
            ENNReal.ofReal (∫ c, T c * W n c * B n c ∂P) := by
          unfold weight
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            ofReal_integral_eq_lintegral_ofReal (hfi n) (hnn n)]
        have hmF : (weight P fun c => T c * W n c * B n c) F =
            ENNReal.ofReal (∫ c in F, T c * W n c * B n c ∂P) := by
          unfold weight
          rw [withDensity_apply' _ F, ofReal_integral_eq_lintegral_ofReal (hfi n).integrableOn
            (ae_restrict_of_ae (hnn n))]
        rw [(htilt n).2.2]
        unfold normalize
        rw [measureReal_def, Measure.smul_apply, smul_eq_mul, hm, hmF, ENNReal.toReal_mul,
          ENNReal.toReal_inv, ENNReal.toReal_ofReal (hZ n).le,
          ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae (hnn n))),
          div_eq_inv_mul]
      rw [h1, div_mul_cancel₀ _ (hZ n).ne']
    refine (setIntegral_mono_set (hfi n).integrableOn (ae_restrict_of_ae (hnn n)) hsub).trans ?_
    rw [hint]
    refine mul_le_mul_of_nonneg_right (hQF.trans ?_) (hZ n).le
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  -- reciprocal tightness under the reference law
  obtain ⟨c0, hc0, hlow⟩ : ∃ c0 : ℝ, 0 < c0 ∧ ∀ n, P.real {c | W n c < c0} ≤ 1/2 := by
    have hε' : (0 : ℝ) < 1 / (2 * (N + 1)) := by positivity
    obtain ⟨M, hM0, hM⟩ := D_tails k hk nb Bd hBd0 _ hε'
    set M' := max M 1 with hM'
    have hM1 : 1 ≤ M' := le_max_right _ _
    refine ⟨(M' ^ E)⁻¹, inv_pos.2 (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM1) _), fun n => ?_⟩
    set F := {c : Curve | ∃ x ∈ X n, M' < sideD c x} with hF
    have hsub : {c | W n c < (M' ^ E)⁻¹} ≤ᵐ[P] F := by
      refine hmid.mono fun c hm hcK => ?_
      by_contra hcF
      have hD : ∀ x ∈ X n, sideD c x ≤ M' := fun x hx =>
        not_lt.1 fun h => hcF ⟨x, hx, h⟩
      exact absurd (hcontrol n c hm M' hM1 hD).2.2 (not_le.2 hcK)
    have hPF : P.real F ≤ N * (1 / (2 * (N + 1))) := by
      rw [← hXlen n]
      refine list_union_le _ (fun x c => sideD c x) M' _ (X n) fun x hx => ?_
      rw [hXlen n]
      have hap : (absProfile p).valid := absProfile_valid hp
      refine (measureReal_mono (fun c (hc : M' < sideD c x) => ?_)).trans
        (hM (absProfile p) hap hn habd _ (abs_stationary hk hp hn) x (hX0 n x hx)).le
      exact (le_max_left M 1).trans_lt hc
    refine le_trans ?_ (hPF.trans ?_)
    · exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    · rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
  -- the pair factors tend to one uniformly
  have hNt : Tendsto (fun z : ℕ × Curve => Nall k p lo hi (a z.1) (b z.1) z.2)
      (atTop ×ˢ 𝓟 (Mid p)) (𝓝 1) := by
    have h := fun s => Nside_tendsto (k := k) (s := s) hp hn lo hi (a := fun n => a n s)
      (b := fun n => b n s) (fun n => hc n s) (hsh.2 s).1 (hsh.2 s).2
    have := (h .left).mul (h .right)
    rwa [mul_one] at this
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ c ∈ Mid p, Nall k p lo hi (a n) (b n) c ≤ 2 := by
    have h2 : ∀ᶠ z : ℕ × Curve in atTop ×ˢ 𝓟 (Mid p),
        Nall k p lo hi (a z.1) (b z.1) z.2 ≤ 2 := hNt.eventually_le_const one_lt_two
    rw [eventually_prod_principal_iff, eventually_atTop] at h2
    exact h2
  have hB1 : ∀ᵐ c ∂P, Tendsto (fun n => B n c) atTop (𝓝 1) := by
    refine hmid.mono fun c hm => ?_
    have h : Tendsto (fun n : ℕ => (n, c)) atTop (atTop ×ˢ 𝓟 (Mid p)) :=
      tendsto_id.prodMk (tendsto_principal.2 (Eventually.of_forall fun _ => hm))
    exact (hNt.comp h).congr fun n => (((hval c hm).2.2 n).2.2.2).symm
  -- independence of the added factors
  have hind : ∀ K : ℝ, 0 < K → ∀ Y : Curve → ℝ, Measurable Y → (∃ C : ℝ, ∀ x, |Y x| ≤ C) →
      Tendsto (fun n => (∫ x, Y x * min (W n x) K ∂P) -
        (∫ x, Y x ∂P) * ∫ x, min (W n x) K ∂P) atTop (𝓝 0) := by
    intro K hK0 Y hY ⟨C, hC⟩
    refine stubs_indep hk hp (fun n c => min (W n c) K)
      (fun n => (hWm n).min measurable_const) (K := K) (fun n x => ?_) ?_ hY hC
    · rw [abs_of_nonneg (le_min (le_max_right _ _) hK0.le)]
      exact min_le_right _ _
    intro r hr x hx y hy h1 h2
    have hρ : Tendsto (fun n => W n x / W n y) atTop (𝓝 1) := by
      have h := fun s => Wside_ratio (k := k) hn lo hi (a := fun n => a n s) (b := fun n => b n s)
        (fun n => ha n s) (fun n => hb n s) (hsh.2 s).1 (hsh.2 s).2 s hx hy hr h1 h2
      have := (h .left).mul (h .right)
      rw [mul_one] at this
      refine this.congr fun n => ?_
      rw [((hval x hx).2.2 n).1, ((hval y hy).2.2 n).1]
      unfold Wall2
      rw [mul_div_mul_comm]
    have hbound : ∀ n, |min (W n x) K - min (W n y) K| ≤ |W n x / W n y - 1| * K := by
      intro n
      have hwx := ((hval x hx).2.2 n).2.1
      have hwy := ((hval y hy).2.2 n).2.1
      set ρ := W n x / W n y with hρd
      have hρ0 : 0 ≤ ρ := (div_pos hwx hwy).le
      have e : W n x = ρ * W n y := (div_mul_cancel₀ _ hwy.ne').symm
      rw [e]
      set w := W n y
      have hm0 : 0 ≤ min w K := le_min hwy.le hK0.le
      have hmK : min w K ≤ K := min_le_right _ _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hmK (abs_nonneg _))
      rcases le_total ρ 1 with h | h
      · have h1' : ρ * min w K ≤ min (ρ * w) K := by
          refine le_min (mul_le_mul_of_nonneg_left (min_le_left _ _) hρ0) ?_
          exact (mul_le_of_le_one_left hm0 h).trans hmK
        have h2' : min (ρ * w) K ≤ min w K :=
          min_le_min (mul_le_of_le_one_left hwy.le h) le_rfl
        rw [abs_of_nonpos (by linarith : ρ - 1 ≤ 0), abs_of_nonpos (by linarith)]
        nlinarith
      · have h1' : min w K ≤ min (ρ * w) K :=
          min_le_min (le_mul_of_one_le_left hwy.le h) le_rfl
        have h2' : min (ρ * w) K ≤ ρ * min w K := by
          rcases le_total w K with hw | hw
          · rw [min_eq_left hw]; exact min_le_left _ _
          · rw [min_eq_right hw]
            exact (min_le_right _ _).trans (le_mul_of_one_le_left hK0.le h)
        rw [abs_of_nonneg (by linarith : 0 ≤ ρ - 1), abs_of_nonneg (by linarith)]
        nlinarith
    have h0 : Tendsto (fun n => |W n x / W n y - 1| * K) atTop (𝓝 0) := by
      simpa using ((hρ.sub_const 1).abs.mul_const K)
    exact squeeze_zero_norm hbound h0
  -- apply the clipped comparison to the tail of the sequence
  have hshift := tendsto_add_atTop_nat n0
  have hlim := clipped_limit (μ := P) T (fun n => W (n + n0)) (fun n => B (n + n0))
    (b := 2) (c := c0) hTm (fun n => hWm _) (fun n => hBm _)
    (fun _ => le_max_right _ _) (fun _ _ => le_max_right _ _) (fun _ _ => le_max_right _ _)
    (hmid.mono fun c hm => (hval c hm).2.1) (fun n => hfi _) (fun n => hZ _)
    (fun ε hε => by
      obtain ⟨K₀, h⟩ := htight ε hε
      exact ⟨K₀, fun K hK n => h K hK _⟩)
    (fun n => hmid.mono fun c hm => by
      rw [((hval c hm).2.2 _).2.2.2]
      exact hn0 _ (Nat.le_add_left _ _) c hm)
    (hB1.mono fun c h => h.comp hshift) hc0 (fun n => hlow _)
    (fun K hK Y hY hC => (hind K hK Y hY hC).comp hshift)
  obtain ⟨hTint, hconv⟩ := hlim
  have hTd : T =ᵐ[P] fun c => p.density k c := hmid.mono fun c hm => (hval c hm).1
  have hdint : Integrable (fun c => p.density k c) P := hTint.congr hTd
  have hd0 : ∀ᵐ c ∂P, 0 ≤ p.density k c :=
    hmid.mono fun c hm => (N7_2Pocket.density_pos_of_isMiddle hp hm).le
  have hdpos : 0 < ∫ c, p.density k c ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae hd0 hdint]
    have : P (Function.support fun c => p.density k c) = 1 := by
      rw [← measure_univ (μ := P)]
      exact measure_congr (eventuallyEq_univ.2 (hmid.mono fun c hm =>
        (N7_2Pocket.density_pos_of_isMiddle hp hm).ne'))
    rw [this]; exact one_pos
  have hQ : p.Q k = normalize (weight P fun c => p.density k c) := rfl
  refine ⟨⟨⟨hdint, hd0, hdpos, hQ⟩, hQ ▸ tilt_prob hdint hd0 hdpos⟩, fun f hf hfb => ?_⟩
  rw [← tendsto_add_atTop_iff_nat n0]
  have hlim := hconv f hf hfb
  have e1 : ∫ c, f c ∂p.Q k = (∫ c, f c * T c ∂P) / ∫ c, T c ∂P := by
    rw [hQ, tilt_integral hdint hd0, integral_congr_ae hTd.symm]
    congr 1
    exact integral_congr_ae (hTd.mono fun c h => by simp only [h])
  rw [e1]
  refine hlim.congr fun n => ?_
  show _ = ∫ c, f c ∂(v (n + n0)).Q k
  rw [(htilt _).2.2, tilt_integral (hfi _) (hnn _)]

end IGBlueprint.Lib.N9_4
