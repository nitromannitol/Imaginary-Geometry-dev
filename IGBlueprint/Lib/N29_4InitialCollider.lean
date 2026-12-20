import IGBlueprint.Lib.N29_4ShiftEntrance
import IGBlueprint.Lib.N29_4AugmentedOrder

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Sec7.PocketTraversal
open InteractingSLE.Sec7.Aux117

/-- When the separated marks cannot meet the driver, a colliding group
has exactly its total initial zero-site mass, including the support end. -/
theorem initial_collider_sum {w : Word} (s : Side) (e : ℝ) (v : Fin ((w.atSide s).length+1) → ℝ) (W : ℝ)
    (hzero : ∀ i, augX w s i = 0 → v i = v 0)
    (hsep : ∀ i, augX w s i ≠ 0 → v i ≠ W) :
    (∑ i ∈ Finset.univ.filter (fun i => v i = W), augRho w s e i) =
      if v 0 = W then s.sign*e+w.cum s 0 else 0 := by
  have he (i : Fin ((w.atSide s).length+1)) : v i = W ↔ augX w s i = 0 ∧ v 0 = W := by
    by_cases hi : augX w s i = 0
    · rw [hzero i hi]; simp [hi]
    · exact iff_of_false (hsep i hi) (fun h => hi h.1)
  rw [Finset.sum_filter]
  have hrewrite : (∑ i : Fin ((w.atSide s).length+1), if v i = W then augRho w s e i else 0) =
      ∑ i : Fin ((w.atSide s).length+1), if augX w s i = 0 ∧ v 0 = W then augRho w s e i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : v i = W
    · rw [if_pos h,if_pos ((he i).1 h)]
    · rw [if_neg h,if_neg (fun hh => h ((he i).2 hh))]
  rw [hrewrite]
  by_cases h : v 0 = W
  · simp only [h,and_true,ite_true]
    rw [Fin.sum_univ_succ]
    simp only [augX,augRho,Fin.cases_zero,Fin.cases_succ,ite_true,Word.cum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hh : ((w.atSide s).get i).1 = 0 ↔ |((w.atSide s).get i).1| ≤ 0 := by
      constructor
      · intro hi; rw [hi,abs_zero]
      · intro hi; rw [abs_le] at hi; linarith
    change (if ((w.atSide s).get i).1 = 0 then _ else _) = _
    by_cases hi : ((w.atSide s).get i).1 = 0
    · rw [if_pos hi,if_pos (hh.1 hi)]
    · rw [if_neg hi,if_neg (fun h => hi (hh.2 h))]
  · simp [h]

/-- For a nonzero integer shift in the permitted small-cumulative regime,
neither initial colliding group has total weight `−2`. -/
theorem initial_collider_ne {w : Word} {p : ℝ} (hp : 0 < p)
    (hsmall : ∀ s, 2+w.cum s 0 ∈ Ioc 0 (p/2)) {n : ℤ} (hn : n ≠ 0)
    (s : Side) (v : Fin ((w.atSide s).length+1) → ℝ) (W : ℝ)
    (hzero : ∀ i, augX w s i = 0 → v i = v 0)
    (hsep : ∀ i, augX w s i ≠ 0 → v i ≠ W) :
    (∑ i ∈ Finset.univ.filter (fun i => v i = W), augRho w s ((n:ℝ)*p) i) ≠ -2 := by
  rw [initial_collider_sum s _ v W hzero hsep]
  split_ifs
  · have h := hsmall s
    have hn' : n ≤ -1 ∨ 1 ≤ n := by omega
    rcases hn' with hn'|hn'
    · have h' : (n:ℝ) ≤ -1 := by exact_mod_cast hn'
      cases s <;> simp only [Side.sign] <;> nlinarith [h.1,h.2]
    · have h' : (1:ℝ) ≤ n := by exact_mod_cast hn'
      cases s <;> simp only [Side.sign] <;> nlinarith [h.1,h.2]
  · norm_num

/-- The colliding groups cannot attain weight `−2` while all the
nonzero sites stay outside a small common interval around the driver. -/
theorem small_driver_colliderNe {Ω : Type} {W : ℝ≥0 → Ω → ℝ} (hWc : ∀ x, Continuous (W · x))
    (hW0 : ∀ x, W 0 x = 0) {w : Word} (hw : w.legal)
    {p : ℝ} (hp : 0 < p) (hsmall : ∀ s, 2+w.cum s 0 ∈ Ioc 0 (p/2)) {n : ℤ} (hn : n ≠ 0)
    {δ : ℝ} (hδ : ∀ s i, augX w s i ≠ 0 → δ < |augX w s i|) {x : Ω} {t : ℝ≥0}
    (hbound : |W t x| ≤ δ) :
    ColliderNe (augRho w .left ((n:ℝ)*p)) (W · x) (fun i t => geomLW W (fun _ => augX w .left) i t x) t ∧
    ColliderNe (augRho w .right ((n:ℝ)*p)) (W · x) (fun j t => geomRW W (fun _ => augX w .right) j t x) t := by
  constructor
  · apply initial_collider_ne hp hsmall hn .left
    · intro i hi
      simp only [geomLW,hi,show augX w .left 0 = 0 from rfl]
    · intro i hi he
      have hh := antitone_geomLW hWc (fun _ => augX w .left) x i (zero_le (a := t))
      change geomLW W (fun _ => augX w .left) i t x ≤ geomLW W (fun _ => augX w .left) i 0 x at hh
      change geomLW W (fun _ => augX w .left) i t x = W t x at he
      rw [geomLW_zero (xL := fun _ => augX w .left) hWc hW0 (by simpa [Side.sign] using augX_side hw .left i),he] at hh
      have hs : augX w .left i ≤ 0 := by simpa [Side.sign] using augX_side hw .left i
      have hd := hδ .left i hi
      rw [abs_of_nonpos hs] at hd
      linarith [(abs_le.mp hbound).1]
  · apply initial_collider_ne hp hsmall hn .right
    · intro i hi
      simp only [geomRW,hi,show augX w .right 0 = 0 from rfl]
    · intro i hi he
      have hh := monotone_geomRW hWc (fun _ => augX w .right) x i (zero_le (a := t))
      change geomRW W (fun _ => augX w .right) i 0 x ≤ geomRW W (fun _ => augX w .right) i t x at hh
      change geomRW W (fun _ => augX w .right) i t x = W t x at he
      rw [geomRW_zero (xR := fun _ => augX w .right) hWc hW0 (by simpa [Side.sign] using augX_side hw .right i),he] at hh
      have hs : 0 ≤ augX w .right i := by simpa [Side.sign] using augX_side hw .right i
      have hd := hδ .right i hi
      rw [abs_of_nonneg hs] at hd
      linarith [(abs_le.mp hbound).2]

end IGBlueprint.Lib.N29_4
