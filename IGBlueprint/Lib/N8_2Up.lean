import IGBlueprint.Lib.N8_2Wall

/-!
# Node 8.2, C1: the fixed marked prefix of the upward pass (C1 board draft, not compiled)

The upward pass of `u.changeTop b` reads the word of `u` with one more left mark at `-b`
(`passWord_changeTop`). Its marks before that one form a fixed prefix. The far mark leaves this
prefix alone:
* `reword_farLeft`: restarting after a stage transports the prefix exactly as for the original word,
  and the far mark goes along as the last left mark;
* `sites_farLeft`, `cum_farLeft`: sites and cumulatives seen nearer than the far mark are unchanged;
* `ready_farLeft`: a far mark beyond all left marks keeps a ready word ready (order kept; no weight at
  zero), so the step's branch is the same on the fixed prefix;
* `connectSites_farLeft`, `sInf_abs_insert`, `abs_le_of_far`: a connector of the changed walk crosses to
  the same nearest site as the original while the original still has a site on the ray. When the
  original has none (it completes along the ray), the changed walk connects to the far mark: the
  last connector;
* `NewRootFar k` (open algebraic input, justified from `flowLineXL`/`flowLineRhoL`): re-rooting keeps
  the far mark as the last left mark with its weight.

`FarStage k` is the stage-level analytic input of C1 (IG.tex 3263-3276, Girsanov as in 6.1). Stage
laws for `w` and for `w` with a far left mark at `x n → -∞` couple so that, with probability tending
to one, the stages agree for as long as the original trace stays within any fixed radius `R`. This
covers trace, driver, life and the forces of the common marks. The 6.1 proof framework is
`N6_1Tilt.GirsanovSetup`; here the stop is the exit of a fixed disk, not the boxes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Up

open IGBlueprint

/-- A word with one more left mark after its left marks. -/
def farLeft (w : Word) (x c : ℝ) : Word := ⟨w.left ++ [(x, c)], w.right⟩

/-- The changed wall's upward word is the original one with a far left mark. -/
theorem passWord_changeTop (k : ℝ) (u : Wall) {b : ℝ} (hb : ∀ x ∈ u.steps, x.1 < b) :
    passWord k .left (u.changeTop b) = farLeft (passWord k .left u) (-b) (-2 * u.top) :=
  N8_2Wall.passWord_changeTop_left k u hb

/-- **Restarting keeps the marked prefix.** -/
theorem reword_farLeft (a : Stage) (w : Word) (x c : ℝ) (t : ℝ≥0) :
    a.reword (farLeft w x c) t =
      farLeft (a.reword w t) (a.V .left w.left.length t - a.W t) c := by
  have e : ∀ {L₁ L₂ R₁ R₂ : Marks}, L₁ = L₂ → R₁ = R₂ → Word.mk L₁ R₁ = Word.mk L₂ R₂ := by
    rintro _ _ _ _ rfl rfl
    rfl
  refine e ?_ rfl
  apply List.ext_getElem
  · simp [Stage.reword, farLeft]
  · intro n h1 h2
    by_cases hn : n < w.left.length
    · simp [Stage.reword, farLeft, Drive.left, Word.ρL, List.getElem_append, hn, -List.ofFn_succ,
        List.getElem_ofFn]
    · have hn' : n = w.left.length := by
        simp [Stage.reword, farLeft] at h1
        omega
      subst hn'
      simp [Stage.reword, farLeft, Drive.left, Word.ρL, List.getElem_append, -List.ofFn_succ,
        List.getElem_ofFn]

theorem atSide_left' (w : Word) : w.atSide .left = w.left := by
  simp [Word.atSide, Side.select]

theorem atSide_right' (w : Word) : w.atSide .right = w.right := by
  simp [Word.atSide, Side.select]

theorem sites_farLeft_left (w : Word) (x c : ℝ) :
    (farLeft w x c).sites .left = insert x (w.sites .left) := by
  ext y
  simp only [Word.sites, atSide_left', farLeft, mem_setOf_eq, mem_insert_iff]
  constructor
  · rintro ⟨b, hb⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact Or.inr ⟨b, hb⟩
    · exact Or.inl (Prod.mk.inj (List.mem_singleton.1 hb)).1
  · rintro (rfl | ⟨b, hb⟩)
    · exact ⟨c, List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))⟩
    · exact ⟨b, List.mem_append.2 (Or.inl hb)⟩

theorem sites_farLeft_right (w : Word) (x c : ℝ) :
    (farLeft w x c).sites .right = w.sites .right := by
  simp only [Word.sites, atSide_right']
  rfl

theorem cum_eq' (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun p => if |p.1| ≤ r then p.2 else 0).sum := by
  unfold Word.cum
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (w.atSide s) (fun p => if |p.1| ≤ r then p.2 else 0)

/-- **Cumulatives nearer than the far mark are unchanged.** -/
theorem cum_farLeft (w : Word) (x c : ℝ) (s : Side) {r : ℝ} (hr : r < |x|) :
    (farLeft w x c).cum s r = w.cum s r := by
  have hx : ¬ |x| ≤ r := not_le.2 hr
  cases s
  · rw [cum_eq', cum_eq', atSide_left', atSide_left']
    show ((w.left ++ [(x, c)]).map fun p => if |p.1| ≤ r then p.2 else 0).sum = _
    simp [hx]
  · rw [cum_eq', cum_eq', atSide_right', atSide_right']
    rfl

/-- Appending a mark at or beyond all earlier positions keeps left positions decreasing. -/
theorem antitone_append {l : Marks} {a : ℝ × ℝ} (hl : Antitone fun i : Fin l.length => (l.get i).1)
    (ha : ∀ p ∈ l, a.1 ≤ p.1) :
    Antitone fun i : Fin (l ++ [a]).length => ((l ++ [a]).get i).1 := by
  intro i j hij
  have hij' : (i : ℕ) ≤ j := hij
  simp only [List.get_eq_getElem]
  rw [List.getElem_append, List.getElem_append]
  by_cases hj : (j : ℕ) < l.length
  · have hi : (i : ℕ) < l.length := lt_of_le_of_lt hij' hj
    simp only [hj, hi, ↓reduceDIte]
    have h := hl (show (⟨i.1, hi⟩ : Fin l.length) ≤ ⟨j.1, hj⟩ from hij')
    simpa only [List.get_eq_getElem] using h
  · by_cases hi : (i : ℕ) < l.length
    · simp only [hj, hi, ↓reduceDIte, List.getElem_singleton]
      exact ha _ (List.getElem_mem hi)
    · simp only [hj, hi, ↓reduceDIte, List.getElem_singleton, le_refl]

/-- Appending a nonpositive mark keeps left positions nonpositive. -/
theorem nonpos_append {l : Marks} {a : ℝ × ℝ} (hl : ∀ i : Fin l.length, (l.get i).1 ≤ 0)
    (ha : a.1 ≤ 0) : ∀ i : Fin (l ++ [a]).length, ((l ++ [a]).get i).1 ≤ 0 := by
  intro i
  simp only [List.get_eq_getElem]
  rw [List.getElem_append]
  by_cases hi : (i : ℕ) < l.length
  · simp only [hi, ↓reduceDIte]
    simpa only [List.get_eq_getElem] using hl ⟨i.1, hi⟩
  · simp only [hi, ↓reduceDIte, List.getElem_singleton]
    exact ha

/-- A mark away from zero does not enter the threshold sum at zero. -/
theorem thresholdSum_append (l : Marks) (a : ℝ × ℝ) (ha : a.1 ≠ 0) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (l ++ [a]).length => ((l ++ [a]).get i).1 = 0),
        ((l ++ [a]).get i).2) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin l.length => (l.get i).1 = 0), (l.get i).2 := by
  rw [Finset.sum_filter, Finset.sum_filter,
    N8_2Wall.sum_get (l ++ [a]) (fun p => if p.1 = 0 then p.2 else 0),
    N8_2Wall.sum_get l (fun p => if p.1 = 0 then p.2 else 0)]
  simp [ha]

/-- **A far left mark keeps a ready word ready.** -/
theorem ready_farLeft {w : Word} (hw : w.ready) {x c : ℝ} (hx : ∀ p ∈ w.left, x ≤ p.1)
    (hx0 : x < 0) : (farLeft w x c).ready := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hw
  refine ⟨⟨antitone_append (l := w.left) (a := (x, c)) h1 hx,
    nonpos_append (l := w.left) (a := (x, c)) h2 hx0.le, h3, h4⟩,
    fun h => h5 ?_⟩
  rcases h with h | h
  · exact Or.inl ((thresholdSum_append w.left (x, c) hx0.ne).symm.trans_le h)
  · exact Or.inr h

/-! ### Connectors on the fixed marked prefix -/

/-- On the left ray the changed word has one more site, the far mark. -/
theorem connectSites_farLeft (w : Word) {x : ℝ} (hx : x < 0) (c : ℝ) :
    (farLeft w x c).sites .left ∩ Side.left.ray = insert x (w.sites .left ∩ Side.left.ray) := by
  have hm : x ∈ Side.left.ray := by
    show 0 < Side.left.sign * x
    simp only [Side.sign]
    linarith
  rw [sites_farLeft_left]
  exact Set.insert_inter_of_mem hm

/-- A farther site does not move the nearest one. -/
theorem sInf_abs_insert {E : Set ℝ} (hE : E.Nonempty) {x : ℝ} (hx : ∀ e ∈ E, |e| ≤ |x|) :
    sInf (abs '' insert x E) = sInf (abs '' E) := by
  have hb : BddBelow (abs '' E) := ⟨0, by
    rintro _ ⟨e, -, rfl⟩
    exact abs_nonneg e⟩
  have hne : (abs '' E).Nonempty := hE.image _
  obtain ⟨e, he⟩ := hE
  rw [Set.image_insert_eq, csInf_insert hb hne]
  exact inf_eq_right.2 ((csInf_le hb ⟨e, he, rfl⟩).trans (hx e he))

/-- Left sites of a word whose marks all lie beyond `x < 0` are nearer than `x`. -/
theorem abs_le_of_far {w : Word} {x : ℝ} (hL : ∀ p ∈ w.left, x < p.1) :
    ∀ e ∈ w.sites .left ∩ Side.left.ray, |e| ≤ |x| := by
  rintro e ⟨⟨b, hb⟩, he⟩
  rw [atSide_left'] at hb
  have h1 : x < e := hL _ hb
  have h2 : 0 < Side.left.sign * e := he
  simp only [Side.sign] at h2
  have he0 : e < 0 := by linarith
  have hx0 : x < 0 := by linarith
  rw [abs_of_neg he0, abs_of_neg hx0]
  linarith

/-- **Re-rooting keeps the far mark (open algebraic input).** Re-rooting at a point `x` nearer than
the far mark `xf` keeps the far mark as the last left mark, moved to `xf - x`, with its weight.

Justification (IG.tex Definition of the new root; `InteractingSLE.flowLineXL`/`flowLineRhoL`):
* The heights of `farLeft w xf c` and `w` agree on `(xf, ∞)`, since in `forceBoundaryData` the far
  mark only enters the sum at `q < xf`.
* The breaks gain `xf`. There the height jumps by `sleLambda k * c`, which is nonzero for `0 < k`, so
  the jump set gains exactly `xf`, its minimum.
* So the left list of the new word gains `(xf - x, (sleLambda k * c) / sleLambda k) = (xf - x, c)`
  last (`Fin.rev` order). The leading mark (left limit at `x > xf`) and the right list are unchanged.
  The order statement follows from `Finset.orderEmbOfFin_unique` applied to `Fin.cons xf (T.orderEmbOfFin rfl)`. -/
def NewRootFar (k : ℝ) : Prop :=
  0 < k → ∀ (w : Word) (xf c x : ℝ), c ≠ 0 → xf < 0 → xf < x → (∀ p ∈ w.left, xf < p.1) →
    (∀ p ∈ w.right, xf < p.1) →
    (farLeft w xf c).atNewRoot k x = farLeft (w.atNewRoot k x) (xf - x) c

/-- `b` follows `a` while the trace of `a` stays within radius `R`: life, trace, driver and the
forces of the marks of `w` agree up to each such time, and `b` ends when `a` does there. -/
def AgreeWithin (w : Word) (R : ℝ) (a b : Stage) : Prop :=
  ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → (∀ u ≤ t, ‖a.η u‖ ≤ R) →
    (t : ℝ≥0∞) ≤ b.life ∧ b.η t = a.η t ∧ b.W t = a.W t ∧
    (∀ s i, i < (w.atSide s).length → b.V s i t = a.V s i t) ∧
    ((t : ℝ≥0∞) = a.life → b.life = a.life)

/-- **C1, stage level (open analytic input).** A far left mark does not affect the stage within any
fixed radius, with probability tending to one. -/
def FarStage (k : ℝ) : Prop :=
  ∀ (w : Word) (c : ℝ) (x : ℕ → ℝ), w.ready → (∀ n, (farLeft w (x n) c).ready) →
    Tendsto x atTop atBot → ∀ R : ℝ, ∃ J : ℕ → Measure (Stage × Stage),
      (∀ n, Coupling (J n) (stageLaw k w) (stageLaw k (farLeft w (x n) c))) ∧
      Tendsto (fun n => J n {p | ¬ AgreeWithin w R p.1 p.2}) atTop (𝓝 0)

end IGBlueprint.Lib.N8_2Up
