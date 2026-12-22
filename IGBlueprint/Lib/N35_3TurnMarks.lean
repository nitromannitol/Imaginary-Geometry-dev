import IGBlueprint.Lib.N35_3TurnMaps
import IGBlueprint.Lib.N35_3TurnWord

/-!
# Node 35.3: the marks of a turned word

The marks of the circular word of `w` at `u`, in their order, refine the marks of the retargeted
word at the moved point: every block of equal marks keeps its position up to a common shift.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N35_3

/-! ### Refinements of lists of marks -/

abbrev CMark := ℝ × ℝ × ℤ

/-- The marks `l` refine the marks `l'`, whose positions are smaller by `c`. -/
def Refines (c : ℝ) (l l' : List CMark) : Prop :=
  ∃ σ : ℕ → ℕ, (∀ i < l.length, σ i < l'.length) ∧
    (∀ i j, i ≤ j → j < l.length → σ i ≤ σ j) ∧
    (∀ i < l.length, (l.getD i (0,0,0)).1 = (l'.getD (σ i) (0,0,0)).1 + c) ∧
    ∀ j < l'.length, (l'.getD j (0,0,0)).2.1 =
      ∑ i ∈ Finset.range l.length, if σ i = j then (l.getD i (0,0,0)).2.1 else 0

theorem sum_getD {α : Type} (d : α) (f : α → ℝ) (l : List α) :
    ∑ i ∈ Finset.range l.length, f (l.getD i d) = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
    rfl

theorem refines_group {c v w : ℝ} {k : ℤ} {l : List CMark} (h : ∀ m ∈ l, m.1 = v + c)
    (hs : (l.map fun m => m.2.1).sum = w) : Refines c l [(v,w,k)] := by
  refine ⟨fun _ => 0, fun i _ => Nat.one_pos, fun i j _ _ => le_rfl, fun i hi => ?_, fun j hj => ?_⟩
  · rw [List.getD_eq_getElem l _ hi]
    exact h _ (List.getElem_mem hi)
  · have hj0 : j = 0 := Nat.lt_one_iff.1 hj
    subst hj0
    simp only [ite_true]
    rw [sum_getD (0,0,0) (fun m : CMark => m.2.1) l, hs]
    rfl

theorem refines_one {c : ℝ} {m m' : CMark} (h : m.1 = m'.1 + c) (hs : m.2.1 = m'.2.1) :
    Refines c [m] [m'] :=
  refines_group (fun x hx => by rw [List.mem_singleton.1 hx]; exact h) (by simpa using hs)

theorem Refines.append {c : ℝ} {l₁ l₁' l₂ l₂' : List CMark} (h₁ : Refines c l₁ l₁')
    (h₂ : Refines c l₂ l₂') : Refines c (l₁ ++ l₂) (l₁' ++ l₂') := by
  obtain ⟨σ, a1, a2, a3, a4⟩ := h₁
  obtain ⟨τ, b1, b2, b3, b4⟩ := h₂
  refine ⟨fun i => if i < l₁.length then σ i else l₁'.length + τ (i - l₁.length),
    fun i hi => ?_, fun i j hij hj => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · rw [List.length_append] at hi ⊢
    dsimp only
    split_ifs with h
    · have := a1 i h
      omega
    · have := b1 (i - l₁.length) (by omega)
      omega
  · rw [List.length_append] at hj
    dsimp only
    split_ifs with h h' h'
    · exact a2 i j hij h'
    · have := a1 i h
      omega
    · omega
    · have := b2 (i - l₁.length) (j - l₁.length) (by omega) (by omega)
      omega
  · rw [List.length_append] at hi
    dsimp only
    split_ifs with h
    · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (a1 i h)]
      exact a3 i h
    · rw [List.getD_append_right _ _ _ _ (not_lt.1 h),
        List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact b3 _ (by omega)
  · rw [List.length_append] at hj
    have e1 : (∑ i ∈ Finset.range l₁.length,
        if (if i < l₁.length then σ i else l₁'.length + τ (i - l₁.length)) = j then
          ((l₁ ++ l₂).getD i (0,0,0)).2.1 else 0) =
        ∑ i ∈ Finset.range l₁.length, if σ i = j then (l₁.getD i (0,0,0)).2.1 else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.mem_range.1 hi
      rw [List.getD_append _ _ _ _ h, ite_eq_left (c := i < l₁.length) h]
    have e2 : (∑ i ∈ Finset.range l₂.length,
        if (if l₁.length + i < l₁.length then σ (l₁.length + i) else
          l₁'.length + τ (l₁.length + i - l₁.length)) = j then
          ((l₁ ++ l₂).getD (l₁.length + i) (0,0,0)).2.1 else 0) =
        ∑ i ∈ Finset.range l₂.length,
          if l₁'.length + τ i = j then (l₂.getD i (0,0,0)).2.1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        ite_eq_right (c := l₁.length + i < l₁.length) (by omega)]
    rw [List.length_append, Finset.sum_range_add, e1, e2]
    rcases lt_or_ge j l₁'.length with h | h
    · rw [List.getD_append _ _ _ _ h, a4 j h,
        Finset.sum_eq_zero (s := Finset.range l₂.length) fun i _ => ite_eq_right (by omega),
        add_zero]
    · rw [List.getD_append_right _ _ _ _ h, b4 _ (by omega),
        Finset.sum_eq_zero (s := Finset.range l₁.length) fun i hi => ite_eq_right (by
          have := a1 i (Finset.mem_range.1 hi)
          omega), zero_add]
      exact Finset.sum_congr rfl fun i _ => ite_iff (by omega) _ _

theorem refines_map {α : Type} {c : ℝ} (l : List α) {f f' : α → CMark}
    (h : ∀ m ∈ l, (f m).1 = (f' m).1 + c ∧ (f m).2.1 = (f' m).2.1) :
    Refines c (l.map f) (l.map f') := by
  induction l with
  | nil =>
    exact ⟨id, fun i hi => hi, fun i j hij _ => hij, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons m l ih =>
    have h1 := h m List.mem_cons_self
    exact (refines_one h1.1 h1.2).append (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- A refinement of the data of two words without turns is a splitting. -/
theorem Refines.splits {c : ℝ} {a a' : CircleWord} (h : Refines c a.data a'.data)
    (hw : a.w = a'.w + c) (ht : ∀ m ∈ a.data, m.2.2 = 0) (ht' : ∀ m ∈ a'.data, m.2.2 = 0) :
    ∃ σ : a.Idx → a'.Idx, Splits a a' c σ := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := h
  have ho (b : CircleWord) (hb : ∀ m ∈ b.data, m.2.2 = 0) (i : b.Idx) : b.offset i = 0 := by
    have h5 : b.turns i = 0 := hb _ (List.get_mem _ _)
    unfold CircleWord.offset
    rw [h5, Int.cast_zero, mul_zero]
  refine ⟨fun i => ⟨σ i.val, h1 _ i.isLt⟩, hw, fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
  · exact h2 _ _ hij j.isLt
  · have h5 := h3 _ i.isLt
    rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ (h1 _ i.isLt)] at h5
    have h6 : a.v i = a'.v ⟨σ i.val, h1 _ i.isLt⟩ + c := h5
    unfold CircleWord.gap
    rw [ho a ht, ho a' ht', h6, hw]
    ring
  · have h5 := h4 _ j.isLt
    rw [List.getD_eq_getElem _ _ j.isLt, Finset.sum_range] at h5
    refine (show a'.ρ j = _ from h5).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact ite_iff (Fin.ext_iff (a := ⟨σ i.val, h1 _ i.isLt⟩) (b := j)).symm _ _

/-! ### The position of a moved mark -/

theorem loc_back {e : ℝ} (he : e ≠ 0) {u : ℂ} (hu : u ∈ H) {x : ℝ} (hx : x ≠ e) :
    loc (backChart e u) (e*x/(e-x)) = loc u x - loc u e + if x < e then fullTurn else 0 := by
  have hu' : 0 < u.im := hu
  have him (y : ℝ) : 0 < (u-y).im := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hu'
  have hne (y : ℝ) : u-y ≠ 0 := fun h => by
    have h1 := him y
    rw [h, Complex.zero_im] at h1
    exact lt_irrefl _ h1
  have hx' : (e : ℂ)-x ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hx.symm)
  have hue : (e : ℂ)-u ≠ 0 := fun h => hne e (by rw [← neg_sub, h, neg_zero])
  have b1 := loc_mem hu x
  have b2 := loc_mem hu e
  have hf : fullTurn = 2*π := rfl
  unfold loc at b1 b2 ⊢
  rw [hf] at b1 b2 ⊢
  have key : backChart e u - ((e*x/(e-x) : ℝ) : ℂ) =
      ((e^2/(e-x) : ℝ) : ℂ)*((u-x)*((e : ℂ)-u)⁻¹) := by
    unfold backChart
    push_cast
    field_simp
    ring
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : (e : ℂ)-u = -(u-e) := by ring
    have h2 : ((e : ℂ)-u).arg ≠ π := fun h => by
      have h3 := (Complex.arg_eq_pi_iff.1 h).2
      rw [h1, Complex.neg_im] at h3
      linarith [him e]
    have h3 : (((e : ℂ)-u)⁻¹).arg = π - (u-e).arg := by
      rw [Complex.arg_inv, ite_eq_right h2, h1, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (him e)]
      ring
    have h4 := loc_mono hu h.le
    unfold loc at h4
    rw [key, Complex.arg_real_mul _ (div_pos (by positivity) (sub_pos.2 h)),
      Complex.arg_mul (hne x) (inv_ne_zero hue) (by rw [h3]; constructor <;> linarith), h3,
      ite_eq_left h]
    ring
  · have key2 : ((e^2/(e-x) : ℝ) : ℂ)*((u-x)*((e : ℂ)-u)⁻¹) =
        ((e^2/(x-e) : ℝ) : ℂ)*((u-x)*(u-e)⁻¹) := by
      have h5 : ((x : ℂ)-e) ≠ 0 := fun h => hx' (by rw [← neg_sub, h, neg_zero])
      have h6 := hne e
      push_cast
      field_simp
      ring
    have h2 : (u-e).arg ≠ π := fun h => by
      have h3 := (Complex.arg_eq_pi_iff.1 h).2
      linarith [him e]
    have h3 : ((u-e)⁻¹).arg = -(u-e).arg := by rw [Complex.arg_inv, ite_eq_right h2]
    rw [key, key2, Complex.arg_real_mul _ (div_pos (by positivity) (sub_pos.2 h)),
      Complex.arg_mul (hne x) (inv_ne_zero (hne e)) (by rw [h3]; constructor <;> linarith), h3,
      ite_eq_right (not_lt.2 h.le)]
    ring

theorem loc_back_pole {e : ℝ} (he : e ≠ 0) {u : ℂ} (hu : u ∈ H) :
    loc (backChart e u) (-e) = fullTurn - loc u e := by
  have h1 := arg_back he hu
  have hf : fullTurn = 2*π := rfl
  unfold loc
  rw [Complex.ofReal_neg, sub_neg_eq_add, h1, hf]
  ring

/-! ### Cutting an ordered list at a level -/

theorem split_at (f : ℝ × ℝ → ℝ) (T : ℝ) (l : List (ℝ × ℝ))
    (hl : l.Pairwise fun p q => f p ≤ f q) :
    ∃ l₁ l₂ l₃, l = l₁ ++ (l₂ ++ l₃) ∧
      (∀ q : ℝ × ℝ → Bool, (∀ p, q p = true ↔ f p < T) → l.filter q = l₁) ∧
      (∀ q : ℝ × ℝ → Bool, (∀ p, q p = true ↔ T < f p) → l.filter q = l₃) ∧
      (∀ p ∈ l₁, f p < T) ∧ (∀ p ∈ l₂, f p = T) ∧ ∀ p ∈ l₃, T < f p := by
  induction l with
  | nil =>
    exact ⟨[], [], [], rfl, fun _ _ => rfl, fun _ _ => rfl, by simp, by simp, by simp⟩
  | cons m l ih =>
    obtain ⟨hm, hl'⟩ := List.pairwise_cons.1 hl
    obtain ⟨l₁, l₂, l₃, h0, h1, h3, m1, m2, m3⟩ := ih hl'
    have hmem {p} (hp : p ∈ l₁ ++ (l₂ ++ l₃)) : f m ≤ f p := hm p (by rw [h0]; exact hp)
    rcases lt_trichotomy (f m) T with h | h | h
    · refine ⟨m :: l₁, l₂, l₃, by rw [h0]; rfl, fun q hq => ?_, fun q hq => ?_, fun p hp => ?_,
        m2, m3⟩
      · rw [List.filter_cons_of_pos ((hq m).2 h), h1 q hq]
      · rw [List.filter_cons_of_neg fun h4 => absurd ((hq m).1 h4) (not_lt.2 h.le), h3 q hq]
      · rcases List.mem_cons.1 hp with rfl | hp
        exacts [h, m1 p hp]
    · have e1 : l₁ = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp =>
        absurd (m1 p hp) (not_lt.2 (h ▸ hmem (List.mem_append_left _ hp)))
      subst e1
      refine ⟨[], m :: l₂, l₃, by rw [h0]; rfl, fun q hq => ?_, fun q hq => ?_, m1,
        fun p hp => ?_, m3⟩
      · rw [List.filter_cons_of_neg fun h4 => absurd ((hq m).1 h4) (not_lt.2 h.ge), h1 q hq]
      · rw [List.filter_cons_of_neg fun h4 => absurd ((hq m).1 h4) (not_lt.2 h.le), h3 q hq]
      · rcases List.mem_cons.1 hp with rfl | hp
        exacts [h, m2 p hp]
    · have e1 : l₁ = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp =>
        absurd (m1 p hp) (not_lt.2 (h.le.trans (hmem (List.mem_append_left _ hp))))
      have e2 : l₂ = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp =>
        absurd (m2 p hp) (h.trans_le
          (hmem (List.mem_append_right _ (List.mem_append_left _ hp)))).ne'
      subst e1 e2
      refine ⟨[], [], m :: l₃, by rw [h0]; rfl, fun q hq => ?_, fun q hq => ?_, m1, m2,
        fun p hp => ?_⟩
      · rw [List.filter_cons_of_neg fun h4 => absurd ((hq m).1 h4) (not_lt.2 h.le), h1 q hq]
      · rw [List.filter_cons_of_pos ((hq m).2 h), h3 q hq]
      · rcases List.mem_cons.1 hp with rfl | hp
        exacts [h, m3 p hp]

theorem right_sorted {w : Word} (hw : w.ordered) : w.right.Pairwise fun p q => p.1 ≤ q.1 :=
  List.pairwise_iff_get.2 fun _ _ h => hw.2.2.1 h.le

theorem left_sorted {w : Word} (hw : w.ordered) : w.left.Pairwise fun p q => -p.1 ≤ -q.1 :=
  List.pairwise_iff_get.2 fun _ _ h => neg_le_neg (hw.1 h.le)

/-! ### The marks of the retargeted word -/

theorem circular_turns (w : Word) (K : ℝ) (u : ℂ) : ∀ m ∈ (w.circular K u).data, m.2.2 = 0 := by
  intro m hm
  rcases List.mem_append.1 hm with hm | hm
  · rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hm
      rfl
    · rw [List.mem_singleton.1 hm]
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hm
    rfl

/-- The data of a circular word in six blocks. -/
theorem circular_data (w : Word) (K : ℝ) (u : ℂ) : (w.circular K u).data =
    [(loc u 0,0,0)] ++ (w.right.map (fun p => (loc u p.1,p.2,0)) ++ ([(fullTurn,w.balance K,0)] ++
      (w.left.reverse.map (fun p => (loc u p.1+fullTurn,p.2,0)) ++
        [(loc u 0+fullTurn,0,0)]))) := by
  change (((0,0) :: w.right).map (fun p : ℝ × ℝ => ((loc u p.1,p.2,0) : CMark)) ++
    [((fullTurn,w.balance K,0) : CMark)]) ++ ((0,0) :: w.left).reverse.map
      (fun p : ℝ × ℝ => ((loc u p.1+fullTurn,p.2,0) : CMark)) = _
  rw [List.reverse_cons, List.map_append, List.map_cons]
  simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]

def turnMark (e : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (e*p.1/(e-p.1),p.2)

theorem marks_turn35 (K : ℝ) (w : Word) (hw : w.ordered) (e : ℝ) (he : e ≠ 0) (u : ℂ)
    (hu : u ∈ H) : ∃ σ : (w.circular K u).Idx →
      ((w.retarget K e).circular K (backChart e u)).Idx,
      Splits (w.circular K u) ((w.retarget K e).circular K (backChart e u)) (turnC u e) σ := by
  have hf : fullTurn = 2*π := rfl
  have hc : turnC u e = loc u e - if 0 < e then fullTurn else 0 := rfl
  have h0 := loc_back he hu (x := 0) he.symm
  rw [mul_zero, zero_div] at h0
  have hp := loc_back_pole he hu
  have hbal (v : Word) : v.balance K =
      K-6-(v.left.map Prod.snd).sum-(v.right.map Prod.snd).sum := by
    change K-6-v.total .left-v.total .right = _
    rw [N7_1H.total_eq, N7_1H.total_eq]
    rfl
  have hsum (l : List (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) :
      ((l.map fun p => ((g p,p.2,0) : CMark)).map fun m => m.2.1).sum =
        (l.map Prod.snd).sum := by
    rw [List.map_map]
    rfl
  refine Refines.splits ?_ ?_ (circular_turns _ _ _) (circular_turns _ _ _)
  · rcases lt_or_gt_of_ne he with h | h
    · obtain ⟨L₁, L₂, L₃, hL, f1, f3, m1, m2, m3⟩ :=
        split_at (fun p => -p.1) (-e) w.left (left_sorted hw)
      have hw' : w.retarget K e = ⟨L₁.map (turnMark e),
          w.right.map (turnMark e) ++ [(-e,w.balance K)] ++ L₃.reverse.map (turnMark e)⟩ := by
        have hT (p : ℝ × ℝ) : -(-e*(-p.1)/(-e-(-p.1))) = e*p.1/(e-p.1) := by
          rw [show -e-(-p.1) = -(e-p.1) by ring, show -e*(-p.1) = e*p.1 by ring, div_neg, neg_neg]
        have hb : w.swap.balance K = w.balance K := by
          rw [hbal, hbal]
          simp only [Word.swap, List.map_map, Function.comp_def]
          ring
        unfold Word.retarget
        rw [ite_eq_right (not_lt.2 h.le)]
        unfold Word.positiveTarget
        rw [hb]
        simp only [Word.swap, List.filter_map, List.map_append, List.map_map, List.map_cons,
          List.map_nil, ← List.map_reverse]
        rw [f1 _ fun p => by simp, f3 _ fun p => by simp]
        simp only [Function.comp_def, hT, neg_neg]
        rfl
      have hb' : (w.retarget K e).balance K = (L₂.map Prod.snd).sum := by
        rw [hbal, hw', hbal, hL]
        simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, List.map_reverse, List.sum_reverse, Function.comp_def,
          turnMark]
        ring
      rw [circular_data, circular_data, hb', hw', hL]
      simp only [List.map_append, List.reverse_append, List.append_assoc, List.map_map,
        List.map_cons, List.map_nil, ← List.map_reverse]
      rw [ite_eq_right (not_lt.2 h.le)] at h0 hc
      refine Refines.append (refines_one ?_ (by rfl)) (Refines.append
        (refines_map _ fun p hp' => ⟨?_, by rfl⟩) (Refines.append (refines_one ?_ (by rfl))
        (Refines.append (refines_map _ fun p hp' => ⟨?_, by rfl⟩) (Refines.append
        (refines_group ?_ ?_) (Refines.append (refines_map _ fun p hp' => ⟨?_, by rfl⟩)
        (refines_one ?_ (by rfl)))))))
      · change loc u 0 = loc (backChart e u) 0 + turnC u e
        rw [h0, hc]; ring
      · have h1 := N14_1.right_nonneg hw hp'
        change loc u p.1 = loc (backChart e u) (e*p.1/(e-p.1)) + turnC u e
        rw [loc_back he hu (h.trans_le h1).ne', ite_eq_right (not_lt.2 (h.trans_le h1).le), hc]
        ring
      · change fullTurn = loc (backChart e u) (-e) + turnC u e
        rw [hp, hc]; ring
      · have h1 : p.1 < e := neg_lt_neg_iff.1 (m3 p (List.mem_reverse.1 hp'))
        change loc u p.1 + fullTurn = loc (backChart e u) (e*p.1/(e-p.1)) + turnC u e
        rw [loc_back he hu h1.ne, ite_eq_left h1, hc]
        ring
      · intro m hm
        obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hm
        have h1 : p.1 = e := neg_inj.1 (m2 p (List.mem_reverse.1 hp'))
        change loc u p.1 + fullTurn = fullTurn + turnC u e
        rw [h1, hc]; ring
      · rw [hsum L₂.reverse fun p => loc u p.1+fullTurn, List.map_reverse, List.sum_reverse]
      · have h1 : e < p.1 := neg_lt_neg_iff.1 (m1 p (List.mem_reverse.1 hp'))
        change loc u p.1 + fullTurn = loc (backChart e u) (e*p.1/(e-p.1)) + fullTurn + turnC u e
        rw [loc_back he hu h1.ne', ite_eq_right (not_lt.2 h1.le), hc]
        ring
      · change loc u 0 + fullTurn = loc (backChart e u) 0 + fullTurn + turnC u e
        rw [h0, hc]; ring
    · obtain ⟨R₁, R₂, R₃, hR, f1, f3, m1, m2, m3⟩ :=
        split_at (fun p => p.1) e w.right (right_sorted hw)
      have hw' : w.retarget K e = ⟨w.left.map (turnMark e) ++ [(-e,w.balance K)] ++
          R₃.reverse.map (turnMark e), R₁.map (turnMark e)⟩ := by
        unfold Word.retarget
        rw [ite_eq_left h]
        unfold Word.positiveTarget
        dsimp only
        rw [f3 _ fun p => by simp, f1 _ fun p => by simp]
        rfl
      have hb' : (w.retarget K e).balance K = (R₂.map Prod.snd).sum := by
        rw [hbal, hw', hbal, hR]
        simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, List.map_reverse, List.sum_reverse, Function.comp_def,
          turnMark]
        ring
      rw [circular_data, circular_data, hb', hw', hR]
      simp only [List.map_append, List.reverse_append, List.append_assoc, List.map_map,
        List.map_cons, List.map_nil, ← List.map_reverse, List.reverse_reverse,
        List.reverse_cons, List.reverse_nil, List.nil_append]
      rw [ite_eq_left h] at h0 hc
      refine Refines.append (refines_one ?_ (by rfl)) (Refines.append
        (refines_map _ fun p hp' => ⟨?_, by rfl⟩) (Refines.append (refines_group ?_ ?_)
        (Refines.append (refines_map _ fun p hp' => ⟨?_, by rfl⟩) (Refines.append
        (refines_one ?_ (by rfl)) (Refines.append (refines_map _ fun p hp' => ⟨?_, by rfl⟩)
        (refines_one ?_ (by rfl)))))))
      · change loc u 0 = loc (backChart e u) 0 + turnC u e
        rw [h0, hc]; ring
      · have h1 : p.1 < e := m1 p hp'
        change loc u p.1 = loc (backChart e u) (e*p.1/(e-p.1)) + turnC u e
        rw [loc_back he hu h1.ne, ite_eq_left h1, hc]
        ring
      · intro m hm
        obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hm
        have h1 : p.1 = e := m2 p hp'
        change loc u p.1 = fullTurn + turnC u e
        rw [h1, hc]; ring
      · exact hsum R₂ fun p => loc u p.1
      · have h1 : e < p.1 := m3 p hp'
        change loc u p.1 = loc (backChart e u) (e*p.1/(e-p.1)) + fullTurn + turnC u e
        rw [loc_back he hu h1.ne', ite_eq_right (not_lt.2 h1.le), hc]
        ring
      · change fullTurn = loc (backChart e u) (-e) + fullTurn + turnC u e
        rw [hp, hc]; ring
      · have h1 := N14_1.left_nonpos hw (List.mem_reverse.1 hp')
        have h2 : p.1 < e := h1.trans_lt h
        change loc u p.1 + fullTurn = loc (backChart e u) (e*p.1/(e-p.1)) + fullTurn + turnC u e
        rw [loc_back he hu h2.ne, ite_eq_left h2, hc]
        ring
      · change loc u 0 + fullTurn = loc (backChart e u) 0 + fullTurn + turnC u e
        rw [h0, hc]; ring
  · change loc u 0 = loc (backChart e u) 0 + turnC u e
    rw [h0, hc]
    by_cases h : 0 < e
    · rw [ite_eq_left h]; ring
    · rw [ite_eq_right h]; ring

end IGBlueprint.Lib.N35_3
