import IGBlueprint.Lib.N42_4FinSub

/-!
# Node 42.4: programs which run along an arc

`Flw k ps g Γ S S' U`: the program `ps` in the field `g` runs along the arc `Γ [S, S']`, its cuts are at the parameters `U`.
`Flw.same`: two such programs with the same angles and the same first parameters have the same states. `Flw.near`: the parameter
of the next cut controls the time of the next cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg Geo Good)
open IGBlueprint.Lib.N40_1Fin (Inc cut tm Al same_cut)

variable {k : ℝ} {ps ps' : ℕ → Switch} {g : HField} {Γ Γ' : ℝ → Sph} {S S₁ S₁' : ℝ} {U U' : List ℝ}

/-- The point `X r` of a strand. -/
def pnt (k : ℝ) (c : SwitchState) (θ : ℝ) (r : ℝ≥0) : Sph := c.chart (pt ((c.strand k θ).η r))

/-- The cut time of a switch. -/
def cta (k : ℝ) (c : SwitchState) (i : Switch) : ℝ≥0∞ := i.2 c.record (c.strand k i.1)

/-- The state after `m` instructions. -/
abbrev sta (k : ℝ) (ps : ℕ → Switch) (g : HField) (m : ℕ) : SwitchState := (gst k g).run k (seg ps m)

theorem sta_succ (k : ℝ) (ps : ℕ → Switch) (g : HField) (m : ℕ) : sta k ps g (m + 1) = (sta k ps g m).step k (ps m) :=
  run_seg _ _ _

structure Flw (k : ℝ) (ps : ℕ → Switch) (g : HField) (Γ : ℝ → Sph) (S S' : ℝ) (U : List ℝ) : Prop where
  cont : ContinuousOn Γ (Icc S S')
  inj : InjOn Γ (Icc S S')
  mem : ∀ x ∈ S :: U, x ∈ Ico S S'
  st : ∀ i (hi : i < (S :: U).length), (sta k ps g i).done = false ∧ (sta k ps g i).past.trace = Γ '' Icc S (S :: U)[i]
  last : (sta k ps g (U.length + 1)).done = true ∧ (sta k ps g (U.length + 1)).past.trace = Γ '' Icc S S'

/-- The state is good and its strand of angle `θ` is good. -/
def Sound (k : ℝ) (c : SwitchState) (θ : ℝ) : Prop :=
  Geo c.chart c.past ∧ (c.runs k θ → Good k (c.turn k θ) (c.strand k θ))

theorem time_inj {c : SwitchState} {θ : ℝ} (h : Sound k c θ) (hr : c.runs k θ) {t t' : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ (c.strand k θ).life) (ht' : (t' : ℝ≥0∞) ≤ (c.strand k θ).life)
    (he : c.past.trace ∪ pnt k c θ '' Iic t = c.past.trace ∪ pnt k c θ '' Iic t') : t = t' := by
  have key : ∀ {t t' : ℝ≥0}, (t : ℝ≥0∞) ≤ (c.strand k θ).life → (t' : ℝ≥0∞) ≤ (c.strand k θ).life →
      c.past.trace ∪ pnt k c θ '' Iic t = c.past.trace ∪ pnt k c θ '' Iic t' → t' ≤ t := by
    intro t t' ht ht' he
    by_contra hlt
    have hreg := (h.2 hr).ok.reg
    obtain ⟨r, h1, h2⟩ := strand_int hreg (not_le.1 hlt) ht'
    have h3 : pnt k c θ r ∈ c.past.trace ∪ pnt k c θ '' Iic t := by rw [he]; exact Or.inr ⟨r, h1.2.le, rfl⟩
    rcases h3 with h3 | ⟨r', h3, h4⟩
    · exact (point_new h.1 h2).2 h3
    · exact point_ne h.1 hreg h2 ((ENNReal.coe_le_coe.2 h1.2.le).trans ht') ((ENNReal.coe_le_coe.2 h3).trans ht)
        (lt_of_le_of_lt h3 h1.1).ne h4
  exact le_antisymm (key ht' ht he.symm) (key ht ht' he)

/-- A step which does not finish the program. -/
theorem live_step {c : SwitchState} {i : Switch} (h : Sound k c i.1) (hd : (c.step k i).done = false) :
    c.runs k i.1 ∧ cta k c i < (c.strand k i.1).life ∧ c.step k i = cut c k i ∧
      (c.step k i).past.trace = c.past.trace ∪ pnt k c i.1 '' Iic (cta k c i).toNNReal := by
  obtain ⟨hr, hlt⟩ := step_live hd
  have hg := (h.2 hr).ok
  have e := step_eq hr hlt
  refine ⟨hr, hlt, e, ?_⟩
  rw [e]
  exact cut_past (Geo.inc h.1) hg.reg hg.pos (((ENNReal.coe_toNNReal hlt.ne_top).trans_lt hlt).le)

/-- The last step runs through all points of the strand. -/
theorem dead_step {c : SwitchState} {i : Switch} (h : Sound k c i.1) (hd : (c.step k i).done = true) (hr : c.runs k i.1) :
    ∀ s : ℝ≥0, (s : ℝ≥0∞) < (c.strand k i.1).life → pnt k c i.1 s ∈ (c.step k i).past.trace := by
  intro s hs
  have hg := (h.2 hr).ok
  obtain ⟨e, he, h1, h2⟩ := N40_1Fin.step_past hr hg.reg hg.pos
  have hle : (c.strand k i.1).life ≤ i.2 c.record (c.strand k i.1) := by
    by_contra hlt
    rw [step_eq hr (not_le.1 hlt)] at hd
    exact Bool.noConfusion hd
  rw [h1, (N40_1Fin.inc_join (Geo.inc h.1) he).1]
  exact Or.inr ⟨_, (h2 hle).2 s hs, rfl⟩

theorem Fair.sound (hF : Fair k ps g) {m : ℕ} (hd : (sta k ps g m).done = false) : Sound k (sta k ps g m) (ps m).1 := hF m hd

theorem image_top {Γ : ℝ → Sph} {a b : ℝ} (hi : InjOn Γ (Icc S S₁)) (ha : a ∈ Icc S S₁) (hb : b ∈ Icc S S₁)
    (h : Γ '' Icc S a = Γ '' Icc S b) : a = b := by
  have key : ∀ {a b : ℝ}, a ∈ Icc S S₁ → b ∈ Icc S S₁ → Γ '' Icc S a = Γ '' Icc S b → a ≤ b := by
    intro a b ha hb h
    have h1 : Γ a ∈ Γ '' Icc S b := by rw [← h]; exact ⟨a, ⟨ha.1, le_rfl⟩, rfl⟩
    obtain ⟨x, hx, he⟩ := h1
    rw [← hi ⟨hx.1, hx.2.trans hb.2⟩ ha he]; exact hx.2
  exact le_antisymm (key ha hb h) (key hb ha h.symm)

/-- **The same start gives the same states.** -/
theorem Flw.same (F : Flw k ps g Γ S S₁ U) (F' : Flw k ps' g Γ' S S₁' U') (hF : Fair k ps g) (hF' : Fair k ps' g) {N : ℕ}
    (h1 : N ≤ U.length) (h2 : N ≤ U'.length) (hU : ∀ i, i ≤ N → (S :: U)[i]? = (S :: U')[i]?) (ha : ∀ i < N, (ps i).1 = (ps' i).1)
    (hΓ : ∀ i (_ : i ≤ N) (hi : i < (S :: U).length), Γ '' Icc S (S :: U)[i] = Γ' '' Icc S (S :: U)[i]) :
    ∀ i ≤ N, sta k ps g i = sta k ps' g i ∧ ∀ j < i, cta k (sta k ps g j) (ps j) = cta k (sta k ps g j) (ps' j) := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ i ih =>
    intro hi
    obtain ⟨e1, e2⟩ := ih (by omega)
    have l1 : i + 1 < (S :: U).length := by simp; omega
    have l1' : i + 1 < (S :: U').length := by simp; omega
    have a0 := F.st i (by simp; omega)
    have a1 := F.st (i + 1) l1
    have b1 := F'.st (i + 1) l1'
    have eU : (S :: U)[i + 1] = (S :: U')[i + 1] := by
      have := hU (i + 1) hi
      rw [List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l1'] at this
      exact Option.some.inj this
    have s1 := hF.sound a0.1
    have s2 := hF'.sound (m := i) (by rw [← e1]; exact a0.1)
    rw [sta_succ] at a1 b1
    obtain ⟨c1, c2, c3, c4⟩ := live_step s1 a1.1
    obtain ⟨d1, d2, d3, d4⟩ := live_step s2 b1.1
    have han := ha i (by omega)
    rw [← e1] at d1 d2 d3 d4 b1
    rw [← han] at d1 d2 d4
    have e3 : (cta k (sta k ps g i) (ps i)).toNNReal = (cta k (sta k ps g i) (ps' i)).toNNReal := by
      refine time_inj s1 c1 (by rw [ENNReal.coe_toNNReal c2.ne_top]; exact c2.le) (by rw [ENNReal.coe_toNNReal d2.ne_top]; exact d2.le) ?_
      rw [← c4, ← d4]
      exact a1.2.trans ((hΓ (i + 1) hi l1).trans (by rw [eU]; exact b1.2.symm))
    have e4 : cta k (sta k ps g i) (ps i) = cta k (sta k ps g i) (ps' i) := by
      rw [← ENNReal.coe_toNNReal c2.ne_top, e3, ENNReal.coe_toNNReal d2.ne_top]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [sta_succ, sta_succ]
      refine c3.trans (Eq.trans ?_ (d3.symm.trans (congrArg (fun c : SwitchState => c.step k (ps' i)) e1)))
      have h5 : ps' i = ((ps i).1, (ps' i).2) := by rw [han]
      rw [h5]
      refine (same_cut (c := sta k ps g i) (θ := (ps i).1) (T := (ps i).2) (T' := (ps' i).2) ?_).2
      have h6 : cta k (sta k ps g i) (ps' i) = (ps' i).2 (sta k ps g i).record ((sta k ps g i).strand k (ps i).1) := by
        unfold cta; rw [han]
      exact e4.trans h6
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact e2 j h
      · exact e4

end IGBlueprint.Lib.N42_4Fin
