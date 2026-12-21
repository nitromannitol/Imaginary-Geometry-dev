import IGBlueprint.Walk
import IGBlueprint.Updates

/-!
# Node 8.2: wall algebra of the top change (C1 board draft, not yet compiled)

IG.tex 3248-3256. `Wall.changeTop u b` appends the step `(b, -2 * u.top)`, turning the last
displacement `-w = u.top < 0` into `+w` beyond position `b`. This file records the deterministic
facts used by the 8.2 proof:

* `sum_get`: sums over `Fin l.length` are list sums.
* `top_eq`, `changeTop_top`: the new top is `-u.top`.
* `val_changeTop`, `prior_changeTop`, `val_sub_prior_at_top`: below `b` the profile is
  unchanged and at `b` it jumps by `-2 * u.top`.
* `passWord_changeTop_left`: the left pass word of the changed wall is the old one with the single
  extra left mark `(-b, -2 * u.top)` appended (the extra active ray from `-X_n` of the proof).

* `top_inSide`, `inSide_changeTop`: pocket coordinates keep the top and commute with the change,
  moving `b` to `|p.realInv (p.side.sign * b)|`.
* `changeTop_valid`: validity is kept when `b > 0` exceeds every position.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N8_2Wall
open IGBlueprint

theorem sum_get (l : Marks) (f : ℝ × ℝ → ℝ) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem l f

theorem top_eq (u : Wall) : u.top = u.bottom + (u.steps.map Prod.snd).sum := by
  have h := sum_get u.steps Prod.snd
  unfold Wall.top Wall.diff
  rw [← h]

theorem val_eq (u : Wall) (r : ℝ) :
    u.val r = u.bottom + (u.steps.map fun x => if x.1 ≤ r then x.2 else 0).sum := by
  have h := sum_get u.steps (fun x => if x.1 ≤ r then x.2 else 0)
  unfold Wall.val Wall.pos Wall.diff
  rw [← h]

theorem prior_eq (u : Wall) (r : ℝ) :
    u.prior r = u.bottom + (u.steps.map fun x => if x.1 < r then x.2 else 0).sum := by
  have h := sum_get u.steps (fun x => if x.1 < r then x.2 else 0)
  unfold Wall.prior Wall.pos Wall.diff
  rw [← h]

theorem changeTop_top (u : Wall) (b : ℝ) : (u.changeTop b).top = -u.top := by
  rw [top_eq, top_eq]
  simp only [Wall.changeTop, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, top_eq]
  ring

/-- Below the new position the profile is unchanged. -/
theorem val_changeTop (u : Wall) {b r : ℝ} (hr : r < b) : (u.changeTop b).val r = u.val r := by
  rw [val_eq, val_eq]
  simp only [Wall.changeTop, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, if_neg (not_le.2 hr)]
  ring

theorem prior_changeTop (u : Wall) {b r : ℝ} (hr : r ≤ b) :
    (u.changeTop b).prior r = u.prior r := by
  rw [prior_eq, prior_eq]
  simp only [Wall.changeTop, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, if_neg (not_lt.2 hr)]
  ring

/-- At the new position the profile jumps by `-2 * u.top`, when `b` exceeds every position. -/
theorem val_sub_prior_at_top (u : Wall) {b : ℝ} (hb : ∀ x ∈ u.steps, x.1 < b) :
    (u.changeTop b).val b - (u.changeTop b).prior b = -2 * u.top := by
  rw [val_eq, prior_eq]
  have h1 : (u.steps.map fun x => if x.1 ≤ b then x.2 else 0) = u.steps.map Prod.snd :=
    List.map_congr_left fun x hx => if_pos (hb x hx).le
  have h2 : (u.steps.map fun x => if x.1 < b then x.2 else 0) = u.steps.map Prod.snd :=
    List.map_congr_left fun x hx => if_pos (hb x hx)
  simp only [Wall.changeTop, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, le_refl, lt_irrefl, ↓reduceIte, h1, h2]
  ring

/-- The left pass word, unfolded. -/
theorem passWord_left (k : ℝ) (u : Wall) :
    passWord k .left u = ⟨(u.change fun x => -2 + x).marks .left, [(0, avoid k)]⟩ := rfl

/-- **The left pass word of the changed wall**: one extra left mark `(-b, -2 * u.top)`. -/
theorem passWord_changeTop_left (k : ℝ) (u : Wall) {b : ℝ} (hb : ∀ x ∈ u.steps, x.1 < b) :
    passWord k .left (u.changeTop b) =
      ⟨(passWord k .left u).left ++ [(-b, -2 * u.top)], (passWord k .left u).right⟩ := by
  have hold : ∀ x ∈ u.steps,
      ((x.1, (-2 + (u.changeTop b).val x.1) - (-2 + (u.changeTop b).prior x.1)) : ℝ × ℝ) =
        (x.1, (-2 + u.val x.1) - (-2 + u.prior x.1)) := by
    intro x hx
    rw [val_changeTop u (hb x hx), prior_changeTop u (hb x hx).le]
  have hnew : (-2 + (u.changeTop b).val b) - (-2 + (u.changeTop b).prior b) = -2 * u.top := by
    rw [← val_sub_prior_at_top u hb]
    ring
  have e1 : ((u.changeTop b).change fun x => -2 + x) =
      ⟨-2 + u.bottom, (u.steps ++ [(b, -2 * u.top)]).map fun x =>
        (x.1, (-2 + (u.changeTop b).val x.1) - (-2 + (u.changeTop b).prior x.1))⟩ := rfl
  have e2 : (u.steps ++ [(b, -2 * u.top)]).map (fun x =>
        ((x.1, (-2 + (u.changeTop b).val x.1) - (-2 + (u.changeTop b).prior x.1)) : ℝ × ℝ)) =
      u.steps.map (fun x => ((x.1, (-2 + u.val x.1) - (-2 + u.prior x.1)) : ℝ × ℝ)) ++
        [(b, -2 * u.top)] := by
    rw [List.map_append, List.map_congr_left hold]
    simp only [List.map_cons, List.map_nil, hnew]
  rw [passWord_left, passWord_left, e1, e2]
  simp only [Wall.marks, Wall.change, List.map_append, List.map_cons, List.map_nil,
    List.cons_append, Side.sign, neg_one_mul]

/-- Pocket coordinates keep the displacements, hence the top. -/
theorem top_inSide (u : Wall) (p : Pocket) : (u.inSide p).top = u.top := by
  rw [top_eq, top_eq]
  have e : ((u.steps.map fun m => (|p.realInv (p.side.sign * m.1)|, m.2)).map Prod.snd) =
      u.steps.map Prod.snd := by
    first
      | (rw [List.map_map]; rfl)
      | (rw [List.map_map]; done)
      | simp [Function.comp_def]
  show u.bottom + ((u.steps.map fun m => (|p.realInv (p.side.sign * m.1)|, m.2)).map
    Prod.snd).sum = u.bottom + (u.steps.map Prod.snd).sum
  rw [e]

/-- **Pocket coordinates commute with the top change**, moving the new position `b` to
`|p.realInv (p.side.sign * b)|`. -/
theorem inSide_changeTop (u : Wall) (p : Pocket) (b : ℝ) :
    (u.changeTop b).inSide p = (u.inSide p).changeTop |p.realInv (p.side.sign * b)| := by
  have ht := top_inSide u p
  show (⟨u.bottom, (u.steps ++ [(b, -2 * u.top)]).map
      fun m => (|p.realInv (p.side.sign * m.1)|, m.2)⟩ : Wall) =
    ⟨u.bottom, (u.steps.map fun m => (|p.realInv (p.side.sign * m.1)|, m.2)) ++
      [(|p.realInv (p.side.sign * b)|, -2 * (u.inSide p).top)]⟩
  rw [ht, List.map_append]
  all_goals first
    | rfl
    | simp only [List.map_cons, List.map_nil]

/-- The top change keeps validity when the new position exceeds every old one. -/
theorem changeTop_valid {u : Wall} (hu : u.valid) {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ i, u.pos i < b) : (u.changeTop b).valid := by
  have hlen : (u.changeTop b).steps.length = u.steps.length + 1 := by
    simp [Wall.changeTop]
  have hpos : ∀ i : (u.changeTop b).Idx, (u.changeTop b).pos i =
      if h : i.1 < u.steps.length then u.pos ⟨i.1, h⟩ else b := by
    intro i
    have hi2 : i.1 < u.steps.length + 1 := lt_of_lt_of_eq i.2 hlen
    split_ifs with h
    · have e1 : (u.steps ++ [(b, -2 * u.top)])[i.1]'(lt_of_lt_of_eq i.2 rfl) = u.steps[i.1]'h :=
        List.getElem_append_left h
      show ((u.steps ++ [(b, -2 * u.top)])[i.1]'i.2).1 = (u.steps[i.1]'h).1
      exact congrArg Prod.fst e1
    · have hi : i.1 = u.steps.length := by omega
      have e1 : (u.steps ++ [(b, -2 * u.top)])[i.1]'(lt_of_lt_of_eq i.2 rfl) = (b, -2 * u.top) :=
        List.getElem_concat_length hi _
      show ((u.steps ++ [(b, -2 * u.top)])[i.1]'i.2).1 = b
      exact congrArg Prod.fst e1
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [hpos i, hpos j]
    have hij' : i.1 < j.1 := hij
    split_ifs with hi hj hj
    · exact hu.1 (show (⟨i.1, hi⟩ : u.Idx) < ⟨j.1, hj⟩ from hij')
    · exact hb _
    · exfalso; omega
    · exfalso
      have := lt_of_lt_of_eq j.2 hlen; omega
  · rw [hpos i]
    split_ifs with hi
    · exact hu.2 _
    · exact hb0

end IGBlueprint.Lib.N8_2Wall
