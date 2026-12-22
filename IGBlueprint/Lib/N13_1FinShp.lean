import IGBlueprint.Lib.N7_2FinOne
import IGBlueprint.Lib.N7_2FinProf
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Bridges

/-!
# Node 13.1: the words after the first and after the second cut

`cutS`: the marks after a cut, all of them away from the origin. `tl`: the word of a shape without its mark at the
origin. `afterA_eq` and `fromB_eq`: the words of the node are words of this kind. `slit_ofFn`, `full_ofFn`: the
products of the node over the marks of a side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin

/-! ### Shapes -/

theorem posn_strict (S : Shp) (s : Side) : StrictMono fun j => |S.posn s j| := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro h; exact absurd h (lt_irrefl _)
  · intro _
    simpa [Shp.posn] using ray_ne (S.mem s j)
  · intro h; simp at h
  · intro h
    simpa [Shp.posn] using S.mono s (by simpa using h)

theorem abs_sign_mul (s : Side) (x : ℝ) : |s.sign * x| = |x| := by
  cases s <;> simp [Side.sign]

/-- The marks after a cut. -/
def cutS (S : Shp) (r : Side → ℝ → ℝ) (hr : ∀ s m, 0 ≤ m → 0 < r s m) (hm : ∀ s, StrictMonoOn (r s) (Ici 0)) :
    Shp where
  n s := S.n s + 1
  x s j := s.sign * r s |S.posn s j|
  mem s j := by
    show 0 < s.sign * (s.sign * r s |S.posn s j|)
    have h1 : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
    rw [← mul_assoc, h1, one_mul]
    exact hr s _ (abs_nonneg _)
  mono s := by
    intro i j h
    have h1 := hm s (mem_Ici.2 (abs_nonneg (S.posn s i))) (mem_Ici.2 (abs_nonneg (S.posn s j))) (posn_strict S s h)
    show |s.sign * r s (|S.posn s i|)| < |s.sign * r s (|S.posn s j|)|
    rw [abs_sign_mul, abs_sign_mul, abs_of_pos (hr s _ (abs_nonneg _)), abs_of_pos (hr s _ (abs_nonneg _))]
    exact h1

/-- The partial sums after a cut. -/
def cutV {n : ℕ} (σ : Fin (n + 1) → ℝ) : Fin (n + 1 + 1) → ℝ := Fin.cons 0 σ

/-- The partial sums after a cut, on both sides. -/
def cutW {S : Shp} {r : Side → ℝ → ℝ} {hr : ∀ s m, 0 ≤ m → 0 < r s m} {hm : ∀ s, StrictMonoOn (r s) (Ici 0)}
    (σ : Vals S) : Vals (cutS S r hr hm) := fun s => cutV (σ s)

theorem jmp_cutV {n : ℕ} (σ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : jmp (cutV σ) j = Shp.wgt σ j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [jmp, cutV, Shp.wgt]
  · unfold jmp cutV Shp.wgt
    rw [Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
    rfl

/-- The word of a shape without the marks at the origin. -/
def tl (S : Shp) (σ : Vals S) : Word :=
  ⟨List.ofFn fun i => (S.x .left i, jmp (σ .left) i), List.ofFn fun i => (S.x .right i, jmp (σ .right) i)⟩

theorem tl_side (S : Shp) (σ : Vals S) (s : Side) :
    (tl S σ).atSide s = List.ofFn fun i => (S.x s i, jmp (σ s) i) := by cases s <;> rfl

theorem cum_list (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun m => if |m.1| ≤ r then m.2 else 0).sum := by
  unfold Word.cum
  exact Fin.sum_univ_fun_getElem (w.atSide s) fun m => if |m.1| ≤ r then m.2 else 0

theorem tl_ordered (S : Shp) (σ : Vals S) : (tl S σ).ordered := by
  have key : ∀ s, (∀ i j : Fin ((tl S σ).atSide s).length, i ≤ j →
      |(((tl S σ).atSide s).get i).1| ≤ |(((tl S σ).atSide s).get j).1|) ∧
      ∀ i : Fin ((tl S σ).atSide s).length, 0 < s.sign * (((tl S σ).atSide s).get i).1 := by
    intro s
    rw [tl_side]
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · simp only [List.get_eq_getElem, List.getElem_ofFn]
      exact (S.mono s).monotone (show (⟨i, _⟩ : Fin _) ≤ ⟨j, _⟩ from h)
    · simp only [List.get_eq_getElem, List.getElem_ofFn]
      exact S.mem s _
  have hL := key .left
  have hR := key .right
  refine ⟨fun i j h => ?_, fun i => ?_, fun i j h => ?_, fun i => ?_⟩
  · have h1 := hL.1 i j h
    have h2 := hL.2 i
    have h3 := hL.2 j
    simp only [Side.sign] at h2 h3
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h1
    exact neg_le_neg_iff.1 h1
  · have h2 := hL.2 i
    simp only [Side.sign] at h2
    show (((tl S σ).atSide .left).get i).1 ≤ 0
    linarith
  · have h1 := hR.1 i j h
    have h2 := hR.2 i
    have h3 := hR.2 j
    simp only [Side.sign] at h2 h3
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h1
    exact h1
  · have h2 := hR.2 i
    simp only [Side.sign] at h2
    show 0 ≤ (((tl S σ).atSide .right).get i).1
    linarith

/-- **A mark of weight zero at the origin does not matter.** -/
theorem tl_chordal {k : ℝ} (hk : 0 < k) (S : Shp) {σ : Vals S} (h0 : ∀ s, σ s 0 = 0) :
    chordal k (tl S σ) = chordal k (S.word σ) := by
  refine N14_1.chordal_eq_of_cum hk (tl_ordered S σ) (S.ordered σ) fun s r _ => ?_
  rw [cum_list, cum_list, tl_side, S.atSide]
  simp [Shp.side, h0]

variable {S : Shp} {σ : Vals S}

theorem side_ofFn (S : Shp) (σ : Vals S) (s : Side) :
    S.side σ s = List.ofFn fun j => (S.posn s j, Shp.wgt (σ s) j) := by
  rw [List.ofFn_succ]
  simp [Shp.side, Shp.posn, Shp.wgt]

/-- **The word after the first stub.** -/
theorem afterA_eq {A : SphereMap} {r : Side → ℝ → ℝ} (hr : ∀ s m, 0 ≤ m → 0 < r s m)
    (hm : ∀ s, StrictMonoOn (r s) (Ici 0))
    (h : ∀ s j, preMark A s (realPt (S.posn s j)) = s.sign * r s |S.posn s j|) :
    (S.word σ).afterA A = tl (cutS S r hr hm) (cutW σ) := by
  have key : ∀ s, (S.word σ).atA A s =
      List.ofFn fun i => ((cutS S r hr hm).x s i, jmp (cutV (σ s)) i) := fun s => by
    unfold Word.atA
    rw [S.atSide, side_ofFn, List.map_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    show (preMark A s (realPt (S.posn s j)), Shp.wgt (σ s) j) = _
    rw [h, jmp_cutV]
    rfl
  show Word.mk _ _ = Word.mk _ _
  rw [key, key]
  rfl

/-- **The word between the stubs.** -/
theorem fromB_eq {B : SphereMap} {r₁ r₂ : Side → ℝ → ℝ} (hr₁ : ∀ s m, 0 ≤ m → 0 < r₁ s m)
    (hm₁ : ∀ s, StrictMonoOn (r₁ s) (Ici 0)) (hr₂ : ∀ s m, 0 ≤ m → 0 < r₂ s m)
    (hm₂ : ∀ s, StrictMonoOn (r₂ s) (Ici 0)) (h0 : ∀ s, preMark B s pole = s.sign * r₂ s 0)
    (h : ∀ s j, preMark B s (realPt (S.posn s.opp j)) = s.sign * r₂ s (r₁ s.opp |S.posn s.opp j|)⁻¹) :
    (S.word σ).fromB B = tl (cutS (cutS S r₁ hr₁ hm₁).turn r₂ hr₂ hm₂) (cutW (turnV (cutW σ))) := by
  have key : ∀ s, (S.word σ).atBoth B s =
      List.ofFn fun i => ((cutS (cutS S r₁ hr₁ hm₁).turn r₂ hr₂ hm₂).x s i,
        jmp (cutW (r := r₂) (hr := hr₂) (hm := hm₂)
          (turnV (cutW (r := r₁) (hr := hr₁) (hm := hm₁) σ)) s) i) := fun s => by
    unfold Word.atBoth
    rw [S.atSide, S.total_eq, side_ofFn, map_reverse_ofFn, h0]
    symm
    refine (List.ofFn_succ (n := S.n s.opp + 1)).trans ?_
    refine congrArg₂ List.cons ?_ ?_
    · refine Prod.ext ?_ ?_
      · show s.sign * r₂ s |(cutS S r₁ hr₁ hm₁).turn.posn s 0| = _
        simp [Shp.posn]
      · refine (jmp_cutV _ _).trans ?_
        show cutV (σ s.opp) (Fin.rev 0) = _
        rw [Fin.rev_zero, ← Fin.succ_last]
        exact Fin.cons_succ _ _ _
    · refine congrArg List.ofFn (funext fun i => ?_)
      refine Prod.ext ?_ ?_
      · show s.sign * r₂ s |(cutS S r₁ hr₁ hm₁).turn.posn s i.succ| = _
        have e1 : (cutS S r₁ hr₁ hm₁).turn.posn s i.succ = -(s.opp.sign * r₁ s.opp |S.posn s.opp i.rev|)⁻¹ := by
          simp only [Shp.posn]; rfl
        rw [e1, abs_neg, abs_inv, abs_sign_mul, abs_of_pos (hr₁ _ _ (abs_nonneg _)), h]
      · refine (jmp_cutV _ _).trans ?_
        have e2 : Shp.wgt (turnV (cutW (r := r₁) (hr := hr₁) (hm := hm₁) σ) s) i.succ =
            jmp (fun j => cutV (σ s.opp) j.rev) i := by
          simp only [Shp.wgt]; rfl
        refine e2.trans ?_
        rw [jmp_rev, jmp_cutV]
  show Word.mk _ _ = Word.mk _ _
  rw [key, key]

/-! ### Products over a list given by a function -/

theorem prod_get {α : Type} {n : ℕ} (f : Fin n → α) (φ : Fin n → α → ℝ) :
    ∏ i : Fin (List.ofFn f).length, φ (Fin.cast (List.length_ofFn (f := f)) i) ((List.ofFn f).get i) = ∏ i, φ i (f i) := by
  rw [← (finCongr (List.length_ofFn (f := f))).prod_comp]
  exact Finset.prod_congr rfl fun i _ => by simp; rfl

theorem sum_get {α : Type} {n : ℕ} (f : Fin n → α) (φ : Fin n → α → ℝ) :
    ∑ i : Fin (List.ofFn f).length, φ (Fin.cast (List.length_ofFn (f := f)) i) ((List.ofFn f).get i) = ∑ i, φ i (f i) := by
  rw [← (finCongr (List.length_ofFn (f := f))).sum_comp]
  exact Finset.sum_congr rfl fun i _ => by simp; rfl

theorem slit_ofFn (k : ℝ) {n : ℕ} (x b : Fin n → ℝ) (c : Curve) :
    slitPower k (List.ofFn fun i => (x i, b i)) c = ∏ i, sideD c (x i) ^ ((4 - k) * b i / (2 * k)) :=
  prod_get (fun i => (x i, b i)) fun _ m => sideD c m.1 ^ ((4 - k) * m.2 / (2 * k))

theorem full_ofFn (k : ℝ) {n : ℕ} (x b : Fin n → ℝ) (c : Curve) :
    fullF k (List.ofFn fun i => (x i, b i)) c =
      (∏ i, sideD c (x i) ^ hExponent k (b i)) *
      (∏ i, ∏ j, if i < j then (1 - sideRatio c (x i) (x j)) ^ (b i * b j / (2 * k)) else 1) *
      (∏ i : Fin n, ∏ j : Fin n, if i.val + 1 = j.val then
        sideRatio c (x i) (x j) ^ hExponent k (∑ l, if l ≤ i then b l else 0) else 1) := by
  set f : Fin n → ℝ × ℝ := fun i => (x i, b i) with hf
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact prod_get f fun _ m => sideD c m.1 ^ hExponent k m.2
  · rw [← prod_get f fun i m => ∏ j, if i < j then (1 - sideRatio c m.1 (x j)) ^ (m.2 * b j / (2 * k)) else 1]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← prod_get f fun j m => if Fin.cast (List.length_ofFn (f := f)) i < j then
      (1 - sideRatio c ((List.ofFn f).get i).1 m.1) ^ (((List.ofFn f).get i).2 * m.2 / (2 * k)) else 1]
    rfl
  · rw [← prod_get f fun i m => ∏ j : Fin n, if i.val + 1 = j.val then
        sideRatio c m.1 (x j) ^ hExponent k (∑ l, if l ≤ i then b l else 0) else 1]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← prod_get f fun j m => if (Fin.cast (List.length_ofFn (f := f)) i).val + 1 = j.val then
        sideRatio c ((List.ofFn f).get i).1 m.1 ^
          hExponent k (∑ l, if l ≤ Fin.cast (List.length_ofFn (f := f)) i then b l else 0) else 1]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← sum_get f fun l m => if l ≤ Fin.cast (List.length_ofFn (f := f)) i then m.2 else 0]
    rfl

end IGBlueprint.Lib.N13_1Fin
