import IGBlueprint.Lib.N7_2FinNrm
import IGBlueprint.Lib.N61_1B

/-!
# Node 7.2: words with separated marks, given by the values of the partial sums

`Shp` records the positions of the separated marks of the two shores, `Vals S` the value of the
partial sum of the weights before the first mark and after every mark. `S.word σ` is the word. Its
cumulative weights are values of `σ`, so legality is a bound on `σ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib

/-- Positions of separated marks on the two shores. -/
structure Shp where
  n : Side → ℕ
  x : ∀ s, Fin (n s) → ℝ
  mem : ∀ s i, x s i ∈ s.ray
  mono : ∀ s, StrictMono fun i => |x s i|

/-- The partial sums. -/
abbrev Vals (S : Shp) := ∀ s, Fin (S.n s + 1) → ℝ

/-- The increments. -/
def jmp {n : ℕ} (σ : Fin (n + 1) → ℝ) (i : Fin n) : ℝ := σ i.succ - σ i.castSucc

theorem tele {n : ℕ} (σ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    ∑ i : Fin n, (if i.castSucc < j then jmp σ i else 0) = σ j - σ 0 := by
  induction j using Fin.induction with
  | zero => simp
  | succ m ih =>
    have h : ∀ i : Fin n, (if i.castSucc < m.succ then jmp σ i else 0) =
        (if i.castSucc < m.castSucc then jmp σ i else 0) + if i = m then jmp σ i else 0 := by
      intro i
      rcases lt_trichotomy i m with h | h | h
      · have h1 : i.castSucc < m.succ := by simp only [Fin.lt_def] at h ⊢; simp; omega
        have h2 : i.castSucc < m.castSucc := by simpa using h
        simp [h1, h2, h.ne]
      · subst h
        have h1 : i.castSucc < i.succ := Fin.castSucc_lt_succ
        simp [h1]
      · have h1 : ¬ i.castSucc < m.succ := by simp only [Fin.lt_def] at h ⊢; simp; omega
        have h2 : ¬ i.castSucc < m.castSucc := by simpa using h.le
        simp [h1, h2, h.ne']
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ih]
    simp [jmp]

theorem tele_lt {n : ℕ} (σ : Fin (n + 1) → ℝ) (j : Fin n) :
    ∑ i : Fin n, (if i < j then jmp σ i else 0) = σ j.castSucc - σ 0 := by
  rw [← tele]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem tele_all {n : ℕ} (σ : Fin (n + 1) → ℝ) : ∑ i, jmp σ i = σ (Fin.last n) - σ 0 := by
  rw [← tele]
  exact Finset.sum_congr rfl fun i _ => by simp [Fin.castSucc_lt_last]

/-- The marks below a level form an initial segment. -/
theorem initial {n : ℕ} {p : Fin n → ℝ} (hp : StrictMono p) (r : ℝ) :
    ∃ j : Fin (n + 1), ∀ i : Fin n, p i ≤ r ↔ i.castSucc < j := by
  classical
  by_cases h : ∀ i, p i ≤ r
  · exact ⟨Fin.last n, fun i => ⟨fun _ => Fin.castSucc_lt_last i, fun _ => h i⟩⟩
  · push Not at h
    have hne : (Finset.univ.filter fun i => r < p i).Nonempty := by
      obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [hi]⟩
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ (fun i => i) hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hmin
    refine ⟨m.castSucc, fun i => ?_⟩
    rw [Fin.castSucc_lt_castSucc_iff]
    constructor
    · intro hi
      by_contra hn
      exact absurd (hp.monotone (not_lt.1 hn)) (by linarith)
    · intro hi
      by_contra hn
      exact absurd (hmin i (not_le.1 hn)) (not_le.2 hi)

namespace Shp

variable (S : Shp)

/-- The marks of one shore. -/
def side (σ : Vals S) (s : Side) : Marks :=
  (0, σ s 0) :: List.ofFn fun i => (S.x s i, jmp (σ s) i)

/-- The word with the given partial sums. -/
def word (σ : Vals S) : Word := ⟨S.side σ .left, S.side σ .right⟩

theorem atSide (σ : Vals S) (s : Side) : (S.word σ).atSide s = S.side σ s := by cases s <;> rfl

theorem sum_side (σ : Vals S) (s : Side) (φ : ℝ × ℝ → ℝ) :
    ∑ i : Fin (S.side σ s).length, φ ((S.side σ s).get i) =
      φ (0, σ s 0) + ∑ i, φ (S.x s i, jmp (σ s) i) := by
  have := Fin.sum_univ_fun_getElem (S.side σ s) φ
  simp only [List.get_eq_getElem]
  rw [this]
  simp [side, List.map_ofFn, List.sum_ofFn, Function.comp_def]

/-- The positions of the marks of one shore. -/
def posn (s : Side) : Fin (S.n s + 1) → ℝ := Fin.cons 0 (S.x s)
/-- The weights of one shore. -/
def wgt {n : ℕ} (σ : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := Fin.cons (σ 0) (jmp σ)

theorem length_side (σ : Vals S) (s : Side) : S.n s + 1 = (S.side σ s).length := by simp [side]

theorem get_side (σ : Vals S) (s : Side) (j : Fin (S.n s + 1)) :
    (S.side σ s).get (finCongr (S.length_side σ s) j) = (S.posn s j, wgt (σ s) j) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rfl
  · show (List.ofFn fun i => (S.x s i, jmp (σ s) i)).get ⟨i.1, by simp⟩ = _
    simp [posn, wgt]

theorem cum_eq (σ : Vals S) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (S.word σ).cum s r = σ s 0 + ∑ i, if |S.x s i| ≤ r then jmp (σ s) i else 0 := by
  have : (S.word σ).cum s r = ∑ i : Fin (S.side σ s).length,
      (fun m : ℝ × ℝ => if |m.1| ≤ r then m.2 else 0) ((S.side σ s).get i) := by
    unfold Word.cum; rw [S.atSide]
  rw [this]
  refine (S.sum_side σ s fun m : ℝ × ℝ => if |m.1| ≤ r then m.2 else 0).trans ?_
  simp [hr]

theorem cum_val (σ : Vals S) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    ∃ j, (S.word σ).cum s r = σ s j := by
  obtain ⟨j, hj⟩ := initial (S.mono s) r
  refine ⟨j, ?_⟩
  rw [S.cum_eq σ s hr, Finset.sum_congr rfl fun i _ => if_congr (hj i) rfl rfl, tele]
  ring

theorem total_eq (σ : Vals S) (s : Side) : (S.word σ).total s = σ s (Fin.last _) := by
  have : (S.word σ).total s = ∑ i : Fin (S.side σ s).length,
      (fun m : ℝ × ℝ => m.2) ((S.side σ s).get i) := by
    unfold Word.total; rw [S.atSide]
  rw [this, sum_side, tele_all]
  ring

theorem posn_mono (s : Side) : Monotone fun j => |S.posn s j| := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro _; exact le_rfl
  · intro _; simp [posn]
  · intro h; simp at h
  · intro h
    simpa [posn] using (S.mono s).monotone (by simpa using h)

theorem posn_ray (s : Side) (j : Fin (S.n s + 1)) : 0 ≤ s.sign * S.posn s j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [posn]
  · simpa [posn] using (S.mem s i).le

theorem posn_abs (s : Side) (j : Fin (S.n s + 1)) : |S.posn s j| = s.sign * S.posn s j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [posn]
  · simpa [posn] using abs_ray (S.mem s i)

theorem xL_eq (σ : Vals S) (j : Fin (S.n .left + 1)) :
    (S.word σ).xL (finCongr (S.length_side σ .left) j) = S.posn .left j :=
  congrArg Prod.fst (S.get_side σ .left j)
theorem xR_eq (σ : Vals S) (j : Fin (S.n .right + 1)) :
    (S.word σ).xR (finCongr (S.length_side σ .right) j) = S.posn .right j :=
  congrArg Prod.fst (S.get_side σ .right j)
theorem ρL_eq (σ : Vals S) (j : Fin (S.n .left + 1)) :
    (S.word σ).ρL (finCongr (S.length_side σ .left) j) = wgt (σ .left) j :=
  congrArg Prod.snd (S.get_side σ .left j)
theorem ρR_eq (σ : Vals S) (j : Fin (S.n .right + 1)) :
    (S.word σ).ρR (finCongr (S.length_side σ .right) j) = wgt (σ .right) j :=
  congrArg Prod.snd (S.get_side σ .right j)

theorem ordered (σ : Vals S) : (S.word σ).ordered := by
  have hm := S.posn_mono
  have ha := S.posn_abs
  have hn := S.posn_ray
  refine ⟨fun i i' h => ?_, fun i => ?_, fun i i' h => ?_, fun i => ?_⟩
  · obtain ⟨j, rfl⟩ := (finCongr (S.length_side σ .left)).surjective i
    obtain ⟨j', rfl⟩ := (finCongr (S.length_side σ .left)).surjective i'
    rw [S.xL_eq, S.xL_eq]
    have := hm .left (show j ≤ j' from h)
    simp only [ha, Side.sign] at this
    linarith
  · obtain ⟨j, rfl⟩ := (finCongr (S.length_side σ .left)).surjective i
    rw [S.xL_eq]
    have := hn .left j
    simp only [Side.sign] at this
    linarith
  · obtain ⟨j, rfl⟩ := (finCongr (S.length_side σ .right)).surjective i
    obtain ⟨j', rfl⟩ := (finCongr (S.length_side σ .right)).surjective i'
    rw [S.xR_eq, S.xR_eq]
    have := hm .right (show j ≤ j' from h)
    simp only [ha, Side.sign] at this
    linarith
  · obtain ⟨j, rfl⟩ := (finCongr (S.length_side σ .right)).surjective i
    rw [S.xR_eq]
    have := hn .right j
    simp only [Side.sign] at this
    linarith

theorem legal {σ : Vals S} (h : ∀ s j, -2 < σ s j) : (S.word σ).legal :=
  ⟨S.ordered σ, fun s r hr => by obtain ⟨j, hj⟩ := S.cum_val σ s hr; rw [hj]; exact h s j⟩

theorem ready {σ : Vals S} (h : ∀ s, -2 < σ s 0) : (S.word σ).ready := by
  refine N61_1.ready_of (S.ordered σ) fun s => ?_
  rw [S.cum_eq σ s le_rfl, Finset.sum_eq_zero fun i _ => ite_eq_right ?_]
  · simpa using h s
  · exact not_le.2 (abs_pos.2 (ray_ne (S.mem s i)))

theorem same (σ τ : Vals S) : Same (S.word σ) (S.word τ) where
  left := by simp [word, side, List.map_ofFn, Function.comp_def]
  right := by simp [word, side, List.map_ofFn, Function.comp_def]

theorem ρL'_eq (σ τ : Vals S) (j : Fin (S.n .left + 1)) :
    (S.same σ τ).ρL' (finCongr (S.length_side σ .left) j) = wgt (τ .left) j :=
  S.ρL_eq τ j
theorem ρR'_eq (σ τ : Vals S) (j : Fin (S.n .right + 1)) :
    (S.same σ τ).ρR' (finCongr (S.length_side σ .right) j) = wgt (τ .right) j :=
  S.ρR_eq τ j

theorem sum_wgt {n : ℕ} (σ : Fin (n + 1) → ℝ) : ∑ j, wgt σ j = σ (Fin.last n) := by
  rw [Fin.sum_univ_succ]
  simp only [wgt, Fin.cons_zero, Fin.cons_succ]
  rw [tele_all]; ring

/-- The words agree at `0` and in total. -/
theorem stat {ι : Type} [Fintype ι] {s : Side} (e : Fin (S.n s + 1) ≃ ι) {x ρ ρ' : ι → ℝ}
    {σ τ : Fin (S.n s + 1) → ℝ} (hx : ∀ j, x (e j) = S.posn s j) (hρ : ∀ j, ρ (e j) = wgt σ j)
    (hρ' : ∀ j, ρ' (e j) = wgt τ j) (h0 : σ 0 = τ 0) (h1 : σ (Fin.last _) = τ (Fin.last _)) :
    Stat x ρ ρ' := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← e.sum_comp, ← e.sum_comp, Finset.sum_congr rfl fun j _ => hρ j,
      Finset.sum_congr rfl fun j _ => hρ' j, sum_wgt, sum_wgt, h1]
  · obtain ⟨j, rfl⟩ := e.surjective i
    rw [hρ, hρ'] at hi
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
    · exact absurd (by simpa [wgt] using h0) hi
    have hm : S.posn s m.succ = S.x s m := by simp [posn]
    refine ⟨by rw [hx, hm]; exact ray_ne (S.mem s m), fun i' hi' => ?_⟩
    obtain ⟨j', rfl⟩ := e.surjective i'
    rw [hx, hx, hm]
    rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨m', rfl⟩
    · simpa [posn] using ray_ne (S.mem s m)
    · intro he
      have : S.posn s m'.succ = S.x s m' := by simp [posn]
      rw [this] at he
      have := (S.mono s).injective (show |S.x s m| = |S.x s m'| by rw [he])
      exact hi' (by rw [this])

end Shp

end IGBlueprint.Lib.N7_2Fin
