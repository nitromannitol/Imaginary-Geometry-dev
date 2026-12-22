import IGBlueprint.Lib.N61_2FinDefs
import IGBlueprint.Lib.N61_2FinAng
import IGBlueprint.Lib.N61_2FinDrp
import IGBlueprint.Lib.N35_3Circular

/-!
# Node 61.2, `WordStep`: a circle word as the word of an interior target
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N35_3 (wt wt_reverse wt_congr wt_false wt_not ite_yes ite_no ite_iff circ_data loc)

/-- The weight of the marks of a circle word whose gap satisfies `p`. -/
def cw (w : ℝ) (l : List (ℝ × ℝ × ℤ)) (p : ℝ → Prop) : ℝ := (l.map fun d => if p (d.1 - w) then d.2.1 else 0).sum

theorem cw_append (w : ℝ) (l l' : List (ℝ × ℝ × ℤ)) (p : ℝ → Prop) : cw w (l ++ l') p = cw w l p + cw w l' p := by
  unfold cw; rw [List.map_append, List.sum_append]

theorem cw_congr {w : ℝ} {l : List (ℝ × ℝ × ℤ)} {p q : ℝ → Prop} (h : ∀ d ∈ l, (p (d.1 - w) ↔ q (d.1 - w))) : cw w l p = cw w l q :=
  congrArg List.sum (List.map_congr_left fun d hd => ite_iff (h d hd) _ _)

theorem cw_zero {w : ℝ} {l : List (ℝ × ℝ × ℤ)} {p : ℝ → Prop} (h : ∀ d ∈ l, ¬ p (d.1 - w)) : cw w l p = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  exact ite_no (h d hd) _ _

theorem cw_not (w : ℝ) (l : List (ℝ × ℝ × ℤ)) (p : ℝ → Prop) : cw w l p + cw w l (fun x => ¬ p x) = (l.map fun d => d.2.1).sum := by
  induction l with
  | nil => simp [cw]
  | cons d l ih =>
    unfold cw at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    by_cases hp : p (d.1 - w)
    · rw [ite_yes hp, ite_no (not_not.2 hp)]; ring
    · rw [ite_no hp, ite_yes hp]; ring

/-- A little above a value. -/
theorem above (γ : ℝ × ℝ × ℤ → ℝ) (X : ℝ) (l : List (ℝ × ℝ × ℤ)) : ∃ X' > X, ∀ d ∈ l, X < γ d → X' ≤ γ d := by
  induction l with
  | nil => exact ⟨X + 1, by linarith, by simp⟩
  | cons a l ih =>
    obtain ⟨X', h1, h2⟩ := ih
    by_cases h : X < γ a
    · refine ⟨min X' (γ a), lt_min h1 h, fun d hd hx => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h2 d hd hx)
    · refine ⟨X', h1, fun d hd hx => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact absurd hx h
      · exact h2 d hd hx

/-- A sorted list splits at a value. -/
theorem split_at (w g : ℝ) : ∀ l : List (ℝ × ℝ × ℤ), l.Pairwise (fun a b => a.1 - w ≤ b.1 - w) → (∀ d ∈ l, d.1 - w ≠ g) →
    ∃ R L, l = R ++ L ∧ (∀ d ∈ R, d.1 - w < g) ∧ ∀ d ∈ L, g < d.1 - w
  | [], _, _ => ⟨[], [], rfl, by simp, by simp⟩
  | a :: l, hp, hn => by
    rw [List.pairwise_cons] at hp
    rcases lt_or_gt_of_ne (hn a List.mem_cons_self) with h | h
    · obtain ⟨R, L, rfl, h1, h2⟩ := split_at w g l hp.2 fun d hd => hn d (List.mem_cons_of_mem _ hd)
      refine ⟨a :: R, L, rfl, fun d hd => ?_, h2⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact h
      · exact h1 d hd
    · refine ⟨[], a :: l, rfl, by simp, fun d hd => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact h
      · exact h.trans_le (hp.1 d hd)

/-- The sums of a class in terms of lists. -/
theorem sum_cw {b : CircleWord} (h0 : ∀ i, b.offset i = 0) (p : ℝ → Prop) :
    (∑ i, if p (b.gap i) then b.ρ i else 0) = cw b.w b.data p := by
  refine Eq.trans ?_ (Fin.sum_univ_fun_getElem b.data (fun d : ℝ × ℝ × ℤ => if p (d.1 - b.w) then d.2.1 else 0))
  refine Finset.sum_congr rfl fun i _ => ite_iff ?_ _ _
  have : b.gap i = b.v i - b.w := by unfold CircleWord.gap; rw [h0]; ring
  rw [this]; rfl

variable {u : ℂ}

theorem loc_eq (x : ℝ) : loc u x = ang u x := rfl

/-- The word of the two lists of marks. -/
def wordOf (u : ℂ) (c : ℝ) (R L : List (ℝ × ℝ × ℤ)) : Word :=
  ⟨(L.map fun d => (pos u (d.1 + c - fullTurn), d.2.1)).reverse, R.map fun d => (pos u (d.1 + c), d.2.1)⟩

section Pack
variable {K g w c : ℝ} {R L : List (ℝ × ℝ × ℤ)}

/-- The two lists in a turn. -/
structure Two (u : ℂ) (g w c : ℝ) (R L : List (ℝ × ℝ × ℤ)) : Prop where
  hu : u ∈ H
  ar : 2 * u.arg = fullTurn - g
  gg : g ∈ Ioo 0 fullTurn
  hc : c = 2 * u.arg - w
  hR : ∀ d ∈ R, d.1 - w ∈ Ioo 0 g
  hL : ∀ d ∈ L, d.1 - w ∈ Ioo g fullTurn
  hp : (R ++ L).Pairwise fun a b => a.1 - w ≤ b.1 - w
  hz : ∀ d ∈ R ++ L, d.2.2 = 0

namespace Two
variable (h : Two u g w c R L)
include h

theorem r_in {d} (hd : d ∈ R) : d.1 + c ∈ Ioo 0 (2 * π) ∧ 2 * u.arg < d.1 + c := by
  have h1 := h.hR d hd
  have h2 := h.ar; have h3 := h.gg; have h4 := h.hc
  unfold fullTurn at *
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith [h1.1, h1.2, h3.1, h3.2]

theorem l_in {d} (hd : d ∈ L) : d.1 + c - fullTurn ∈ Ioo 0 (2 * π) ∧ d.1 + c - fullTurn < 2 * u.arg := by
  have h1 := h.hL d hd
  have h2 := h.ar; have h3 := h.gg; have h4 := h.hc
  unfold fullTurn at *
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith [h1.1, h1.2, h3.1, h3.2]

theorem r_pos {d} (hd : d ∈ R) : 0 < pos u (d.1 + c) := by
  have := h.r_in hd
  have h1 := pos_mono h.hu (ang_zero (u := u) ▸ ang_mem h.hu 0) this.1 this.2
  rwa [← ang_zero, pos_ang h.hu] at h1

theorem l_neg {d} (hd : d ∈ L) : pos u (d.1 + c - fullTurn) < 0 := by
  have := h.l_in hd
  have h1 := pos_mono h.hu this.1 (ang_zero (u := u) ▸ ang_mem h.hu 0) this.2
  rwa [← ang_zero, pos_ang h.hu] at h1

theorem ordered : (wordOf u c R L).ordered := by
  have hpp := List.pairwise_append.1 h.hp
  refine (N7_1K.ordered_iff _).2 ⟨⟨?_, fun m hm => ?_⟩, ?_, fun m hm => ?_⟩
  · refine List.pairwise_reverse.2 (List.pairwise_map.2 (hpp.2.1.imp_of_mem fun {a b} ha hb hab => ?_))
    exact (pos_mono h.hu).monotoneOn (h.l_in ha).1 (h.l_in hb).1 (by linarith)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hm)
    exact (h.l_neg hd).le
  · refine List.pairwise_map.2 (hpp.1.imp_of_mem fun {a b} ha hb hab => ?_)
    exact (pos_mono h.hu).monotoneOn (h.r_in ha).1 (h.r_in hb).1 (by linarith)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
    exact (h.r_pos hd).le

theorem cum_right (r : ℝ) : (wordOf u c R L).cum .right r = cw w (R ++ L) fun x => x ≤ ang u r - 2 * u.arg := by
  rw [N35_3.cum_wt, cw_append, cw_zero (l := L) fun d hd => ?_, add_zero]
  · show ((R.map fun d => (pos u (d.1 + c), d.2.1)).map fun m => if |m.1| ≤ r then m.2 else 0).sum = _
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun d hd => ite_iff ?_ _ _)
    show |pos u (d.1 + c)| ≤ r ↔ _
    rw [abs_of_pos (h.r_pos hd)]
    constructor
    · intro h1
      have := (ang_mono h.hu).monotone h1
      rw [ang_pos h.hu (h.r_in hd).1] at this
      linarith [h.hc]
    · intro h1
      have := (pos_mono h.hu).monotoneOn (h.r_in hd).1 (ang_mem h.hu r) (by linarith [h.hc])
      rwa [pos_ang h.hu] at this
  · have h1 := (ang_mem h.hu r).2
    have h2 := (h.hL d hd).1
    have h3 := h.ar
    unfold fullTurn at h3
    exact not_le.2 (by linarith)

theorem cum_left (r : ℝ) : (wordOf u c R L).cum .left r = cw w (R ++ L) fun x => ang u (-r) + g ≤ x := by
  rw [N35_3.cum_wt, cw_append, cw_zero (l := R) fun d hd => ?_, zero_add]
  · show wt (L.map fun d => (pos u (d.1 + c - fullTurn), d.2.1)).reverse (fun x => |x| ≤ r) = _
    rw [wt_reverse]
    show ((L.map fun d => (pos u (d.1 + c - fullTurn), d.2.1)).map fun m => if |m.1| ≤ r then m.2 else 0).sum = _
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun d hd => ite_iff ?_ _ _)
    show |pos u (d.1 + c - fullTurn)| ≤ r ↔ _
    rw [abs_of_neg (h.l_neg hd)]
    constructor
    · intro h1
      have := (ang_mono h.hu).monotone (neg_le.1 h1)
      rw [ang_pos h.hu (h.l_in hd).1] at this
      linarith [h.hc, h.ar]
    · intro h1
      have := (pos_mono h.hu).monotoneOn (ang_mem h.hu (-r)) (h.l_in hd).1 (by linarith [h.hc, h.ar])
      rw [pos_ang h.hu] at this
      linarith
  · have h1 := (ang_mem h.hu (-r)).1
    have h2 := (h.hR d hd).2
    exact not_le.2 (by linarith)

theorem marks {x : ℝ} (hx : x ∈ (wordOf u c R L).marks) (h0 : x ≠ 0) : ∃ d ∈ R ++ L, roundIn u (realPt x) = cpt (d.1 + c) := by
  rw [N7_1H.mem_marks] at hx
  rcases hx with hx | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact absurd hx h0
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hm)
    refine ⟨d, List.mem_append_right _ hd, ?_⟩
    rw [roundIn_real h.hu, ang_pos h.hu (h.l_in hd).1, ← cpt_two_pi]
    congr 1; ring
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
    refine ⟨d, List.mem_append_left _ hd, ?_⟩
    rw [roundIn_real h.hu, ang_pos h.hu (h.r_in hd).1]

theorem data (hb : (wordOf u c R L).balance K = 0) : (wordOf u c R L).circular K u =
    ⟨2 * u.arg, [] ++ (2 * u.arg, 0, 0) :: ((R.map fun d => (d.1 + c, d.2)) ++ (fullTurn, 0, 0) ::
      ((L.map fun d => (d.1 + c, d.2)) ++ (2 * u.arg + fullTurn, 0, 0) :: []))⟩ := by
  have e1 : ((wordOf u c R L).circular K u).w = 2 * u.arg := ang_zero
  have e2 : ((wordOf u c R L).circular K u).data = [] ++ (2 * u.arg, 0, 0) :: ((R.map fun d => (d.1 + c, d.2)) ++ (fullTurn, 0, 0) ::
      ((L.map fun d => (d.1 + c, d.2)) ++ (2 * u.arg + fullTurn, 0, 0) :: [])) := by
    have a1 : (R.map fun d => (pos u (d.1 + c), d.2.1)).map (fun q : ℝ × ℝ => (loc u q.1, q.2, (0 : ℤ))) = R.map fun d => (d.1 + c, d.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun d hd => ?_
      show (ang u (pos u (d.1 + c)), d.2.1, (0 : ℤ)) = _
      rw [ang_pos h.hu (h.r_in hd).1, ← h.hz d (List.mem_append_left _ hd)]
    have a2 : (L.map fun d => (pos u (d.1 + c - fullTurn), d.2.1)).map (fun q : ℝ × ℝ => (loc u q.1 + fullTurn, q.2, (0 : ℤ))) =
        L.map fun d => (d.1 + c, d.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun d hd => ?_
      show (ang u (pos u (d.1 + c - fullTurn)) + fullTurn, d.2.1, (0 : ℤ)) = _
      rw [ang_pos h.hu (h.l_in hd).1, ← h.hz d (List.mem_append_right _ hd), sub_add_cancel]
    have a0 : loc u 0 = 2 * u.arg := ang_zero
    rw [circ_data, hb]
    show ((0, 0) :: R.map fun d => (pos u (d.1 + c), d.2.1)).map _ ++ _ ++ ((0, 0) :: (L.map fun d => (pos u (d.1 + c - fullTurn), d.2.1)).reverse).reverse.map _ = _
    rw [List.map_cons, a1, List.reverse_cons, List.reverse_reverse, List.map_append, a2, List.map_singleton, a0]
    simp
  calc _ = (⟨((wordOf u c R L).circular K u).w, ((wordOf u c R L).circular K u).data⟩ : CircleWord) := rfl
    _ = _ := by rw [e1, e2]

end Two
end Pack

end IGBlueprint.Lib.N61_2Fin
