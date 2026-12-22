import IGBlueprint.Lib.N12_1FinWal
import IGBlueprint.Lib.N8_4FinSplit
import IGBlueprint.Lib.N8_4FinTwo

/-!
# Node 12.1: words with a wall on one side and a protected shore on the other

`gw s l u`: the word with the wall `u` (minus `2`) on the side `s` and the marks `l` on the other side.
`Opp k s l`: the marks `l` are ordered and their partial sums are at least `avoid k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (valid_iff val_eq)

theorem sgn (s : Side) : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]

theorem sgn_abs (s : Side) (x : ℝ) : |s.sign * x| = |x| := by
  rcases sgn s with h | h <;> rw [h] <;> simp

theorem side_cases (s σ : Side) : σ = s ∨ σ = s.opp := by cases s <;> cases σ <;> simp [Side.opp]

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem sgn_opp (s : Side) : s.opp.sign = -s.sign := by cases s <;> simp [Side.sign, Side.opp]

/-- The marks of the wall. -/
def wm (s : Side) (u : Wall) : Marks := (0, -2 + u.bottom) :: u.steps.map fun x => (s.sign * x.1, x.2)

def gw (s : Side) (l : Marks) (u : Wall) : Word := s.select ⟨wm s u, l⟩ ⟨l, wm s u⟩

/-- The partial sums of a list of marks. -/
def cml (l : Marks) (r : ℝ) : ℝ := (l.map fun p => if |p.1| ≤ r then p.2 else 0).sum

structure Opp (k : ℝ) (s : Side) (l : Marks) : Prop where
  ord : l.Pairwise fun a b => s.opp.sign * a.1 ≤ s.opp.sign * b.1
  side : ∀ m ∈ l, 0 ≤ s.opp.sign * m.1
  low : ∀ r, 0 ≤ r → avoid k ≤ cml l r

theorem opp_avoid (k : ℝ) (s : Side) : Opp k s [(0, avoid k)] :=
  ⟨List.pairwise_singleton _ _, fun m hm => by rw [List.mem_singleton.1 hm]; simp,
    fun r hr => by simp [cml, hr]⟩

variable {k : ℝ} {s : Side} {l : Marks} {u : Wall}

theorem gw_side (s : Side) (l : Marks) (u : Wall) : (gw s l u).atSide s = wm s u ∧ (gw s l u).atSide s.opp = l := by
  cases s <;> exact ⟨rfl, rfl⟩

theorem passWord_gw (k : ℝ) (s : Side) (hu : u.valid) : passWord k s u = gw s [(0, avoid k)] u := by
  obtain ⟨h1, h2⟩ := N8_4Fin.pw_side (k := k) s hu
  exact N8_4Fin.tw_ext s (h1.trans (gw_side s _ u).1.symm) (h2.trans (gw_side s _ u).2.symm)

theorem gw_cum (s : Side) (l : Marks) (hu : u.valid) {r : ℝ} (hr : 0 ≤ r) :
    (gw s l u).cum s r = -2 + u.val r ∧ (gw s l u).cum s.opp r = cml l r := by
  constructor
  · have h := (N8_4Fin.pw_cum (k := (0 : ℝ)) s hu hr).1
    rw [N14_1.cum_list', (N8_4Fin.pw_side (k := (0 : ℝ)) s hu).1] at h
    rw [N14_1.cum_list', (gw_side s l u).1]
    exact h
  · rw [N14_1.cum_list', (gw_side s l u).2]; rfl

theorem gw_ordered (hl : Opp k s l) (hu : u.valid) : (gw s l u).ordered := by
  rw [N8_4Fin.ordered_iff]
  intro σ
  rcases side_cases s σ with rfl | rfl
  · have h := (N8_4Fin.ordered_iff _).1 (N7_3Fin.passWord_ordered (k := k) (s := σ) hu) σ
    rw [passWord_gw k σ hu, (gw_side σ _ u).1] at h
    rw [(gw_side σ l u).1]
    exact h
  · rw [(gw_side s l u).2]
    exact ⟨hl.ord, hl.side⟩

theorem gw_low (hk : ordinary k) (hl : Opp k s l) (hu : u.valid) {r : ℝ} (hr : 0 ≤ r) :
    -2 < (gw s l u).cum s.opp r := by
  rw [(gw_cum s l hu hr).2]
  have := hl.low r hr
  unfold avoid at this
  linarith [hk.1]

theorem gw_ready (hk : ordinary k) (hl : Opp k s l) (hu : u.valid) : (gw s l u).ready ↔ 0 < u.bottom := by
  constructor
  · intro h
    have := N8_1Fin.cum_of_ready h s
    rw [(gw_cum s l hu le_rfl).1, N8_1Fin.val_zero hu] at this
    linarith
  · intro h
    refine N5_2Fin.ready_of_cum (gw_ordered hl hu) fun σ => ?_
    rcases side_cases s σ with rfl | rfl
    · rw [(gw_cum σ l hu le_rfl).1, N8_1Fin.val_zero hu]; linarith
    · exact gw_low hk hl hu le_rfl

theorem gw_marks (hl : Opp k s l) {x : ℝ} (hx : x ∈ (gw s l u).marks) :
    (∃ m ∈ u.steps, x = s.sign * m.1) ∨ s.sign * x ≤ 0 := by
  have h3 : ∀ σ : Side, ∀ b, (x, b) ∈ (gw s l u).atSide σ → (∃ m ∈ u.steps, x = s.sign * m.1) ∨ s.sign * x ≤ 0 := by
    intro σ b hb
    rcases side_cases s σ with rfl | rfl
    · rw [(gw_side σ l u).1] at hb
      rcases List.mem_cons.1 hb with h | h
      · right; rw [show x = 0 from congrArg Prod.fst h, mul_zero]
      · obtain ⟨m, hm, he⟩ := List.mem_map.1 h
        exact .inl ⟨m, hm, (congrArg Prod.fst he).symm⟩
    · rw [(gw_side s l u).2] at hb
      have := hl.side _ hb
      rw [sgn_opp] at this
      right; simp only at this; linarith
  rcases N6_4Fin.mem_marks.1 hx with h | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · right; rw [h, mul_zero]
  · exact h3 .left _ hm
  · exact h3 .right _ hm

/-- A list of marks far out. -/
theorem cml_far (l : Marks) : ∃ b : ℝ, 0 < b ∧ ∀ x, b ≤ x → cml l x = (l.map Prod.snd).sum := by
  obtain ⟨b, hb, h⟩ : ∃ b : ℝ, 0 < b ∧ ∀ m ∈ l, |m.1| ≤ b := by
    induction l with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons a l ih =>
      obtain ⟨b, hb, h⟩ := ih
      refine ⟨max b |a.1|, lt_max_of_lt_left hb, fun m hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact le_max_right _ _
      · exact (h m hm).trans (le_max_left _ _)
  refine ⟨b, hb, fun x hx => ?_⟩
  unfold cml
  congr 1
  exact List.map_congr_left fun m hm => ite_eq_left ((h m hm).trans hx)

/-- The mirror image. -/
theorem opp_neg (hl : Opp k .left l) : Opp k .right (l.map fun p => (-p.1, p.2)) where
  ord := by
    refine List.pairwise_map.2 (hl.ord.imp fun {a b} h => ?_)
    simpa [Side.sign, Side.opp] using h
  side := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    simpa [Side.sign, Side.opp] using hl.side p hp
  low := by
    intro r hr
    have := hl.low r hr
    unfold cml at this ⊢
    simpa [List.map_map, Function.comp_def] using this

theorem gw_swap (l : Marks) (u : Wall) : gw .left l u = (gw .right (l.map fun p => (-p.1, p.2)) u).swap := by
  unfold gw Word.swap Side.select wm
  simp [Side.sign, List.map_map, Function.comp_def]

end IGBlueprint.Lib.N12_1Fin
