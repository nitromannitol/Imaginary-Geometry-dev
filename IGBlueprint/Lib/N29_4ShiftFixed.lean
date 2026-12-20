import IGBlueprint.Lib.N29_4ShiftContradiction
import IGBlueprint.Lib.N29_4Driven
import IGBlueprint.Lib.N29_4ShiftLocalize

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- No positive probability initial event can carry a fixed permitted
nonzero integer shift. The radius of the common stop is chosen so that
every separated force site stays away from the driver and the bounded
remote drift is dominated by the Jacobi drift. -/
theorem fixed_shift_impossible {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ) {M : ChordMeans Ω} (hc : GreenBrackets P F X M)
    {S : Ω → Set ℝ≥0} {V : Ω → ℝ≥0 → ℝ} {p : ℝ} (hp : 0 < p)
    (hsmall : ∀ s, 2+w.cum s 0 ∈ Ioc 0 (p/2)) {n : ℤ} (hn : n ≠ 0)
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ (X x).capContinuous (V x) ∧
      ∀ t ∈ S x, (X x).formula q w b t (V x t) ((n:ℝ)*p) (M x t))
    (hVa : ∀ t, ∃ v : Ω → ℝ, Measurable[usualAugmentation F P t] v ∧ (fun x => V x t) =ᵐ[P] v) : False := by
  let e := (n:ℝ)*p
  let f : Fin (w.left.length+1) ⊕ Fin (w.right.length+1) → ℝ := Sum.elim
    (fun i => if augX w .left i = 0 then 1 else |augX w .left i|/2)
    (fun j => if augX w .right j = 0 then 1 else |augX w .right j|/2)
  have hf (i : Fin (w.left.length+1) ⊕ Fin (w.right.length+1)) : 0 < f i := by
    cases i with
    | inl i =>
      dsimp [f]
      split_ifs with hi
      · norm_num
      · exact div_pos (abs_pos.2 hi) two_pos
    | inr j =>
      dsimp [f]
      split_ifs with hi
      · norm_num
      · exact div_pos (abs_pos.2 hi) two_pos
  obtain ⟨δ,hδ,hfδ⟩ := Sec2.Assembly.exists_pos_forall_lt' f hf
  have hsite (s : Side) (i : Fin ((w.atSide s).length+1)) (hi : augX w s i ≠ 0) : 2*δ ≤ |augX w s i| := by
    cases s
    · have hh := hfδ (Sum.inl i)
      change δ < (if augX w .left i = 0 then 1 else |augX w .left i|/2) at hh
      rw [if_neg hi] at hh; linarith
    · have hh := hfδ (Sum.inr i)
      change δ < (if augX w .right i = 0 then 1 else |augX w .right i|/2) at hh
      rw [if_neg hi] at hh; linarith
  let A := (∑ i, |augRho w .left e i|)+(∑ j, |augRho w .right e j|)
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  let R := min (δ/6) (p*δ/(12*(A+1)))
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hsmallW : 6*R ≤ δ := by have := min_le_left (δ/6) (p*δ/(12*(A+1))); dsimp [R]; linarith
  have hsmallD : A/δ*(12*R) ≤ p := by
    have hh : R ≤ p*δ/(12*(A+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ hδ]
    nlinarith [mul_nonneg hR.le (by norm_num : (0:ℝ) ≤ 12)]
  have hS : ∀ᵐ x ∂P, Dense (S x) ∧ Continuous (V x) ∧ |e| ≤ |e| ∧
      ∀ t ∈ S x, (X x).formula q w b t (V x t) e (M x t) := by
    filter_upwards [hX,hs] with x hx hS
    exact ⟨hS.1,capContinuous_continuous hx hS.2.1,le_rfl,hS.2.2⟩
  have hd := green_driven hX hA hq hw b hc (e := fun _ => e) (abs_nonneg e) hS hVa (hs.mono fun _ hx => hx.2.1)
  obtain ⟨τ,hτ,hτT,hτe,U,Z,hU,hZ,hUZ⟩ := green_stopped_first_moment hX hA hw b hc (e := fun _ => e)
    (abs_nonneg e) hS hR (1:ℝ≥0)
  have hg : ∀ᵐ x ∂P, (X x).valid ∧ Continuous (V x) ∧ (X x).driven (V x) ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ x → (X x).track t ⊆ closedBall 0 R ∧
        fillH ((X x).track t) ⊆ closedBall 0 R ∧ V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t) := by
    filter_upwards [hX,hd,hS,hτe] with x hx hv hS he
    have hbetween := continuous_driver_between_edges hx hS.1 hS.2.1 (fun t ht => (hS.2.2.2 t ht).1)
    refine ⟨hx,hS.2.1,hv,fun t ht => ?_⟩
    have ht' : (t : ℝ≥0∞) ≤ exitTime (ball 0 R) (X x).η := by rw [he] at ht; exact_mod_cast ht.trans (min_le_left _ _)
    exact ⟨track_bounded_of_before_exit hx hR ht',hull_bounded_of_before_exit hx hR ht',hbetween t⟩
  have hτ0 : ∀ᵐ x ∂P, 0 < τ x := by
    filter_upwards [hX,hτe] with x hx he
    rw [he]; apply lt_min
    · exact exitTime_pos isOpen_ball hx.1 (by rw [hx.2.1]; exact mem_ball_self hR)
    · exact WithTop.coe_lt_coe.2 (by norm_num : (0:ℝ≥0)<1)
  obtain ⟨G,W,C,hWc,hW0,hWs,hWa,hC,hM,hM2,hMs,hEq⟩ := actual_force_window hq hw b e hτ hτT hR hg hVa hU hZ hUZ
  have hC0 : ∀ᵐ x ∂P, 0 < C x := by
    filter_upwards [hX,hEq,hτ0] with x hx he ht
    rw [he.1]; apply cap_pos_of_time_pos hx
    apply WithTop.coe_lt_coe.1
    rw [coe_cutAt,WithTop.coe_zero]
    exact lt_min (WithTop.coe_lt_coe.2 (by norm_num : (0:ℝ≥0)<1)) ht
  have hg' : ∀ᵐ x ∂P, (X x).valid ∧ (X x).driven (V x) ∧ ∀ t ≤ cutAt τ 1 x,
      (X x).track t ⊆ closedBall 0 R ∧ fillH ((X x).track t) ⊆ closedBall 0 R ∧
        V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t) := by
    filter_upwards [hg] with x hx
    exact ⟨hx.1,hx.2.2.1,fun t ht => hx.2.2.2 t ((WithTop.coe_le_coe.2 ht).trans (by rw [coe_cutAt]; exact min_le_right _ _))⟩
  obtain ⟨K,hK,hb⟩ := sampled_window_bounds hw e hR hWc hW0 hWs hg' hEq
  exact shifted_window_impossible hq hw hp hsmall hn hδ hR hsite hsmallW (le_refl A) hA0 hsmallD hWc hW0 hWa hC hC0 hM hM2 hMs hK
    (hb.mono fun x hx => hx.2)

end IGBlueprint.Lib.N29_4
