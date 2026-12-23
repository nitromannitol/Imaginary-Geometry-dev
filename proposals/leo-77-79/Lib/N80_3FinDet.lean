import IGBlueprint.Lib.N80_3FinPts
import IGBlueprint.Lib.N26_1FinPast

/-!
# Node 80.3: two deterministic facts

`driver_bound`: a bounded slope bounds the lift of the driver. `testCircle_of_diam`: the size estimate of 80.1 puts the hull into the disk
of the test circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

theorem turn_pos : 0 < fullTurn := by unfold fullTurn; positivity

theorem lam_pos {p : PairParameters} (hp : p.good) : 0 < lam p.q := by
  unfold lam InteractingSLE.sleLambda
  exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)

theorem r_pos {p : PairParameters} (hp : p.good) : 0 < p.r := hp.2.1.trans hp.2.2

/-- The turn of a height: `y = c + 2 π n + t` with `t` in one turn. -/
theorem turn_split (c y : ℝ) : ∃ t ∈ Ico 0 fullTurn, y = c + fullTurn * (⌊(y - c) / fullTurn⌋ : ℤ) + t := by
  have h := turn_pos
  refine ⟨y - c - fullTurn * (⌊(y - c) / fullTurn⌋ : ℤ), ⟨?_, ?_⟩, by ring⟩
  · have := Int.floor_le ((y - c) / fullTurn)
    rw [le_div_iff₀ h] at this
    linarith
  · have := Int.lt_floor_add_one ((y - c) / fullTurn)
    rw [div_lt_iff₀ h] at this
    linarith

theorem left_near {p : PairParameters} (hp : p.good) (I : AnnularCut) (y : ℝ) :
    |I.leftHeight p y + AnnularCut.γ p * y - AnnularCut.γ p * I.driver| ≤ π * |chi p.q| / 2 + (2 * lam p.q + p.r) + p.r := by
  obtain ⟨t, ht, e⟩ := turn_split I.driver y
  have hr := r_pos hp
  have hl := lam_pos hp
  have hT := turn_pos
  set n : ℤ := ⌊(y - I.driver) / fullTurn⌋
  have e1 : AnnularCut.γ p * y - AnnularCut.γ p * I.driver = n * p.r + p.r * (t / fullTurn) := by
    unfold AnnularCut.γ; rw [e]; field_simp; ring
  have e2 : 0 ≤ p.r * (t / fullTurn) := mul_nonneg hr.le (div_nonneg ht.1 hT.le)
  have e3 : p.r * (t / fullTurn) ≤ p.r := mul_le_of_le_one_right hr.le ((div_le_one hT).2 ht.2.le)
  have e4 := abs_le.1 (le_refl |chi p.q|)
  have hpi := Real.pi_pos
  have e5 : |π * chi p.q / 2| = π * |chi p.q| / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (two_pos (α := ℝ))]
  have e6 := abs_le.1 e5.le
  have key : I.leftHeight p y + AnnularCut.γ p * y - AnnularCut.γ p * I.driver =
      -(π * chi p.q / 2) + (if y - fullTurn * n < I.force then -lam p.q else lam p.q - p.r) + p.r * (t / fullTurn) := by
    show -π * chi p.q / 2 + (if y - fullTurn * n < I.force then -lam p.q else lam p.q - p.r) - n * p.r + _ - _ = _
    linear_combination e1
  rw [key, abs_le]
  split_ifs <;> constructor <;> linarith [e6.1, e6.2]

theorem measurable_left (p : PairParameters) (I : AnnularCut) : Measurable (I.leftHeight p) := by
  have h1 : Measurable fun y : ℝ => ((⌊(y - I.driver) / fullTurn⌋ : ℤ) : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (Int.measurable_floor.comp ((measurable_id.sub_const _).div_const _))
  unfold AnnularCut.leftHeight
  exact (measurable_const.add (Measurable.ite (measurableSet_lt (measurable_id.sub (h1.const_mul _)) measurable_const)
    measurable_const measurable_const)).sub (h1.mul_const _)

theorem left_mean {p : PairParameters} (hp : p.good) (I : AnnularCut) :
    |AnnularCut.bankMean (fun y => I.leftHeight p y + AnnularCut.γ p * y) - AnnularCut.γ p * I.driver| ≤
      π * |chi p.q| / 2 + (2 * lam p.q + p.r) + p.r := by
  set A := π * |chi p.q| / 2 + (2 * lam p.q + p.r) + p.r
  set c := AnnularCut.γ p * I.driver
  have hT := turn_pos
  have hf : Measurable fun y => I.leftHeight p y + AnnularCut.γ p * y := (measurable_left p I).add (measurable_id.const_mul _)
  have hb : ∀ y, ‖I.leftHeight p y + AnnularCut.γ p * y - c‖ ≤ A := left_near hp I
  have hi : IntervalIntegrable (fun y => I.leftHeight p y + AnnularCut.γ p * y - c) volume 0 fullTurn :=
    (intervalIntegrable_const (c := A)).mono_fun (hf.sub_const c).aestronglyMeasurable
      (ae_of_all _ fun y => (hb y).trans (le_abs_self A))
  have e : ∫ y in (0 : ℝ)..fullTurn, (I.leftHeight p y + AnnularCut.γ p * y) =
      (∫ y in (0 : ℝ)..fullTurn, (I.leftHeight p y + AnnularCut.γ p * y - c)) + fullTurn * c := by
    have h1 := intervalIntegral.integral_add hi (intervalIntegrable_const (c := c))
    simp only [sub_add_cancel] at h1
    rw [h1, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := fullTurn) (C := A) fun y _ => hb y
  rw [sub_zero, abs_of_pos hT, Real.norm_eq_abs] at h2
  unfold AnnularCut.bankMean
  rw [e, add_div, mul_div_cancel_left₀ _ hT.ne', add_sub_cancel_right, abs_div, abs_of_pos hT, div_le_iff₀ hT]
  exact h2

/-- A bound for the outer datum. -/
def jumpSum (M : OuterObservation) : ℝ := (M.jumps.map fun m => |m.2|).sum

theorem boundary_le (M : OuterObservation) (x : ℝ) : |M.boundary.value x| ≤ jumpSum M := by
  show |(M.jumps.map fun m => if m.1 ≤ x then m.2 else 0).sum| ≤ (M.jumps.map fun m => |m.2|).sum
  induction M.jumps with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs <;> simp

theorem jumpSum_nonneg (M : OuterObservation) : 0 ≤ jumpSum M := (abs_nonneg _).trans (boundary_le M 0)

theorem right_mean {p : PairParameters} (hp : p.good) (I : AnnularCut) :
    |AnnularCut.bankMean (fun y => I.rightHeight p y + AnnularCut.γ p * y)| ≤ jumpSum I.outer + p.r := by
  have hT := turn_pos
  have hr := r_pos hp
  have hb : ∀ y, ‖I.rightHeight p y + AnnularCut.γ p * y‖ ≤ jumpSum I.outer + p.r := fun y => by
    obtain ⟨t, ht, e⟩ := turn_split 0 y
    rw [sub_zero, zero_add] at e
    set n : ℤ := ⌊y / fullTurn⌋
    have e1 : AnnularCut.γ p * y = n * p.r + p.r * (t / fullTurn) := by
      unfold AnnularCut.γ; rw [e]; field_simp
    have e2 : 0 ≤ p.r * (t / fullTurn) := mul_nonneg hr.le (div_nonneg ht.1 hT.le)
    have e3 : p.r * (t / fullTurn) ≤ p.r := mul_le_of_le_one_right hr.le ((div_le_one hT).2 ht.2.le)
    have e4 : I.rightHeight p y + AnnularCut.γ p * y = I.rightBank.value (y - fullTurn * n) + p.r * (t / fullTurn) := by
      show I.rightBank.value (y - fullTurn * n) - n * p.r + _ = _
      rw [e1]; ring
    rw [e4]
    refine (norm_add_le _ _).trans (add_le_add ?_ (by rwa [Real.norm_eq_abs, abs_of_nonneg e2]))
    show |if y - fullTurn * n ∈ Ioo 0 fullTurn then I.outer.boundary.value (I.edgeAngle (y - fullTurn * n)) else 0| ≤ _
    split_ifs
    · exact boundary_le _ _
    · rw [abs_zero]; exact jumpSum_nonneg _
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := fullTurn) (C := jumpSum I.outer + p.r) fun y _ => hb y
  rw [sub_zero, abs_of_pos hT, Real.norm_eq_abs] at h2
  unfold AnnularCut.bankMean
  rwa [abs_div, abs_of_pos hT, div_le_iff₀ hT]

/-- **A bounded slope bounds the driver.** -/
theorem driver_bound {p : PairParameters} (hp : p.good) (M : OuterObservation) (b C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, ∀ I : AnnularCut, I.outer = M → 0 < I.modulus → I.modulus ≤ b → |I.slope p| ≤ C → |I.driver| ≤ K := by
  have hg : 0 < AnnularCut.γ p := div_pos (r_pos hp) turn_pos
  refine ⟨(C * b + (jumpSum M + p.r) + (π * |chi p.q| / 2 + (2 * lam p.q + p.r) + p.r)) / AnnularCut.γ p, fun I hI h0 hb hs => ?_⟩
  have h1 := left_mean hp I
  have h2 := right_mean hp I
  rw [hI] at h2
  set x := AnnularCut.bankMean (fun y => I.leftHeight p y + AnnularCut.γ p * y)
  set y := AnnularCut.bankMean (fun y => I.rightHeight p y + AnnularCut.γ p * y)
  have h3 : |x - y| ≤ C * b := by
    have e : I.slope p = (x - y) / I.modulus := rfl
    rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hb hC)
  have e : |I.driver| * AnnularCut.γ p = |AnnularCut.γ p * I.driver| := by rw [abs_mul, abs_of_pos hg, mul_comm]
  rw [le_div_iff₀ hg, e]
  have h4 := abs_le.1 h1
  have h5 := abs_le.1 h2
  have h6 := abs_le.1 h3
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

/-- **The hull is inside the test circle.** -/
theorem testCircle_of_diam {I : AnnularCut} (hI : I.marked) {a : ℝ}
    (hd : Metric.diam ((localCoord (InverseOn I.outer.diskChart disc)) '' (pt ⁻¹' I.fill)) < a) : testCircle I a := by
  obtain ⟨hg, hsub, -, -, -, -, -, ⟨e, he, hst, -⟩, -⟩ := hI
  set f := I.outer.diskChart
  have hbij : BijOn f disc I.outer.region := hg.2.2.2.1.1.2.2.1
  have hinv : ∀ x ∈ I.outer.region, InverseOn f disc x ∈ disc ∧ f (InverseOn f disc x) = x := fun x hx =>
    Classical.epsilon_spec (p := fun u => u ∈ disc ∧ f u = x) (hbij.surjOn hx)
  have h0 : pt 0 ∈ I.fill := by
    have h1 : pt 0 ∈ I.stub.trace := by
      have h2 : (0 : ℂ) ∈ (e.prefixTo I.time).finiteTrace := by
        rw [N26_1Fin.finiteTrace_prefix (he I.time)]
        exact mem_insert _ _
      rw [hst]; exact h2
    exact fun h => connectedComponentIn_subset _ _ h h1
  have h00 : InverseOn f disc (pt 0) = pt 0 := by
    have h1 := hinv _ (hsub h0)
    exact hbij.injOn h1.1 ⟨0, by simp [D], rfl⟩ (h1.2.trans hg.2.2.1.symm)
  have hD : (localCoord (InverseOn f disc)) '' (pt ⁻¹' I.fill) ⊆ D := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu, e1⟩ := (hinv _ (hsub hz)).1
    show value (InverseOn f disc (pt z)) ∈ D
    rw [← e1]; exact hu
  have hb : Bornology.IsBounded ((localCoord (InverseOn f disc)) '' (pt ⁻¹' I.fill)) := Metric.isBounded_ball.subset hD
  intro x hx
  have hxr := hsub hx
  have hp : x ≠ pole := by
    rintro rfl
    refine connectedComponentIn_subset _ _ hxr (Or.inl ?_)
    rw [← hg.1]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z, pt z = x := OnePoint.ne_infty_iff_exists.1 hp
  obtain ⟨u, hu, e1⟩ := (hinv _ hxr).1
  refine ⟨pt u, ⟨u, ?_, rfl⟩, by rw [e1]; exact (hinv _ hxr).2⟩
  have h1 := Metric.dist_le_diam_of_mem hb (mem_image_of_mem _ hx) (mem_image_of_mem _ (show (0 : ℂ) ∈ pt ⁻¹' I.fill from h0))
  have e2 : localCoord (InverseOn f disc) z = u := by show value (InverseOn f disc (pt z)) = u; rw [← e1]; rfl
  have e3 : localCoord (InverseOn f disc) 0 = 0 := by show value (InverseOn f disc (pt 0)) = 0; rw [h00]; rfl
  rw [e2, e3] at h1
  exact Metric.mem_ball.2 (h1.trans_lt hd)

end IGBlueprint.Lib.N80_3Fin
