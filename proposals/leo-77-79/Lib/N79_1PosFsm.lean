import IGBlueprint.Lib.N79_1PosFsmEdg
import IGBlueprint.Lib.N79_1PosFldCut
import IGBlueprint.Lib.N79_1PosStaCut
import IGBlueprint.Lib.N80_3FinDet

/-!
# `StripMeanStep` (part 3 of `FieldStep`, step 1a of 79.1)

`mean_le`: the mean of the regular field is at most the larger one of the bounds of the two edge data. The function of
`N79_2.exists_strip_harmonic` has this bound, and `N79_2.isCylinder_unique` says that it is `regularMean`. `mean_right`: the limit at the
outer edge from the whole strip. `stripMeanStep` puts these together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos.Fsm

open IGBlueprint IGBlueprint.Lib.N79_1Pos IGBlueprint.Lib.N79_1Pos.Fld
open IGBlueprint.Lib.N79_2 (IsCylinder strip)
open IGBlueprint.Lib.N79_1PosSta (cylinder_iff mean_spec mean_left)
open IGBlueprint.Lib.N80_3Fin (left_near measurable_left jumpSum boundary_le jumpSum_nonneg r_pos turn_pos turn_split)

variable {I : AnnularCut} {p : PairParameters}

theorem bank_zero (I : AnnularCut) : (0 : ℝ) ∈ (I.rightBank.changes : Set ℝ) := Finset.mem_insert_self _ _

theorem bank_const (hI : I.marked) : ∀ v ∈ Ioo (0 : ℝ) (2 * π), v ∉ (I.rightBank.changes : Set ℝ) →
    ∀ᶠ z in 𝓝 v, I.rightBank.value z = I.rightBank.value v := fun _ hv hn =>
  N79_2.eventually_readSteps (N79_2.valid_of_jumps I.outer.jumps) (I.edgeAngle_continuous hI).continuousOn
    (I.edgeAngle_mono hI).injective.injOn hv hn

theorem bank_measurable (hI : I.marked) : Measurable I.rightBank.value :=
  Measurable.ite measurableSet_Ioo ((N79_2.measurable_jumpSteps I.outer.jumps).comp (I.edgeAngle_continuous hI).measurable) measurable_const

/-- The mean of the field at a height of the outer edge, as a limit from the whole strip. -/
theorem mean_right (p : PairParameters) (hI : I.marked) {y : ℝ} (hy : y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes) :
    Tendsto (I.regularMean p) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (I.rightHeight p y + AnnularCut.γ p * y)) :=
  tendsto_cylinder_right hI.2.2.2.1 ((cylinder_iff p I _).2 (mean_spec p hI)) (bank_zero I) (bank_const hI) hy

theorem right_near (hp : p.good) (I : AnnularCut) (y : ℝ) : |I.rightHeight p y + AnnularCut.γ p * y| ≤ jumpSum I.outer + p.r := by
  have hT := turn_pos
  have hr := r_pos hp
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
  refine (abs_add_le _ _).trans (add_le_add ?_ (by rwa [abs_of_nonneg e2]))
  show |if y - fullTurn * n ∈ Ioo 0 fullTurn then I.outer.boundary.value (I.edgeAngle (y - fullTurn * n)) else 0| ≤ _
  split_ifs
  · exact boundary_le _ _
  · rw [abs_zero]; exact jumpSum_nonneg _

/-- **The mean is bounded by its edge data.** -/
theorem mean_le (hI : I.marked) {C : ℝ} (hL : ∀ y, |I.leftHeight p y + AnnularCut.γ p * y| ≤ C)
    (hR : ∀ y, |I.rightHeight p y + AnnularCut.γ p * y| ≤ C) : ∀ z ∈ I.openStrip, |I.regularMean p z| ≤ C := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hmR : Measurable fun y => I.rightHeight p y + AnnularCut.γ p * y :=
    (N79_2.measurable_rightData p.r (bank_measurable hI)).add (measurable_id.const_mul _)
  obtain ⟨u, hu, hper, hub, hl, hr⟩ := N79_2.exists_strip_harmonic hm
    ((measurable_left p I).add (measurable_id.const_mul (AnnularCut.γ p))) hmR hL hR (T := 2 * π)
    (N79_2.leftData_periodic p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r))
    (N79_2.rightData_periodic p.r I.rightBank.value)
  have hc : IsCylinder I.modulus p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) I.rightBank u :=
    ⟨hu, fun z _ => hper z, ⟨C, hub⟩, fun y hy => hl y (N79_2.continuousAt_leftData hy),
      fun y hy => hr y (N79_2.continuousAt_rightData (bank_zero I)
        (fun v hv hn => continuousAt_const.congr ((bank_const hI v hv hn).mono fun _ h => h.symm)) hy)⟩
  intro z hz
  rw [N79_2.isCylinder_unique hm ((cylinder_iff p I _).2 (mean_spec p hI)) hc z hz]
  exact hub z hz

theorem edge_data (p : PairParameters) (hI : I.marked) (m : Bool → ℝ) (η : ℝ) (j : Bool) : EdgeData p I m η j (stripMean p I j) := by
  set R := 2 * η * I.modulus
  set F₁ := {y : ℝ | |y - mark I j| < R ∧ ∃ i : ℤ, y = I.driver + 2 * π * i} ∪ {y : ℝ | |y - mark I j| < R ∧ ∃ i : ℤ, y = I.force + 2 * π * i}
  set F₂ := ⋃ c ∈ I.rightBank.changes, {y : ℝ | |y - goal I m j| < R ∧ ∃ i : ℤ, y = c + 2 * π * i}
  have hsub : band I m j (2 * η) ⊆ I.openStrip := inter_subset_left
  have him : ∀ (x y : ℝ) (V : Set ℂ), Tendsto (fun w : ℂ => AnnularCut.γ p * w.im) (𝓝[V] ((x : ℂ) + y * Complex.I)) (𝓝 (AnnularCut.γ p * y)) := fun x y V => by
    have h := (Complex.continuous_im.const_mul (AnnularCut.γ p)).tendsto ((x : ℂ) + y * Complex.I)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ⟨F₁ ∪ F₂, ((finite_turns _ _ _).union (finite_turns _ _ _)).union
    (I.rightBank.changes.finite_toSet.biUnion fun c _ => finite_turns c _ _), fun y hy hyR => ?_, fun y hy hyR => ?_⟩
  · have h1 := (mean_left p hI (y := y) fun i => ⟨fun h => hy (Or.inl (Or.inl ⟨hyR, i, h⟩)), fun h => hy (Or.inl (Or.inr ⟨hyR, i, h⟩))⟩).mono_left
      (nhdsWithin_mono _ hsub)
    have h2 := him 0 y (band I m j (2 * η))
    rw [Complex.ofReal_zero, zero_add] at h2
    have h3 := (h1.sub h2).add_const (turn p j)
    rwa [add_sub_cancel_right] at h3
  · have h1 := (mean_right p hI (y := y) fun h => hy (Or.inr (mem_biUnion h ⟨hyR, ⌊y / fullTurn⌋, by
      show y = y - fullTurn * _ + fullTurn * _; ring⟩))).mono_left (nhdsWithin_mono _ hsub)
    have h3 := (h1.sub (him I.modulus y (band I m j (2 * η)))).add_const (turn p j)
    rwa [add_sub_cancel_right] at h3

theorem harmonic_strip (p : PairParameters) (hI : I.marked) (j : Bool) : Harmonic I.openStrip (stripMean p I j) := by
  have him : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => w.im) I.openStrip := fun z _ => by
    have h : InnerProductSpace.HarmonicAt (fun w : ℂ => (w : ℂ).im) z := analyticAt_id.harmonicAt_im
    exact h
  have hc : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => turn p j) I.openStrip := fun z _ => InnerProductSpace.harmonicAt_const _
  have h1 : InnerProductSpace.HarmonicOnNhd (I.regularMean p) I.openStrip := (mean_spec p hI).1
  exact (h1.sub (him.const_smul (c := AnnularCut.γ p))).add hc

/-- **Part 3 of `FieldStep`.** -/
theorem stripMeanStep : StripMeanStep := by
  intro p hp M _ _ a b K η m ha hab hη
  have hγ : 0 < AnnularCut.γ p := div_pos (r_pos hp) turn_pos
  set A := π * |chi p.q| / 2 + (2 * lam p.q + p.r) + p.r with hA
  set C := max (AnnularCut.γ p * K + A) (jumpSum M + p.r)
  set H : ℝ := K + fullTurn + ((|m false| + |m true|) + 15 / 8 * η) * b with hHd
  refine ⟨C + AnnularCut.γ p * H + |p.d|, fun I hI j => ?_⟩
  have hs : 0 < I.modulus := hI.marked.2.2.2.1
  have hsub : ∀ δ, band I m j δ ⊆ I.openStrip := fun _ => inter_subset_left
  have hT := turn_pos
  refine ⟨fun z hz => harmonic_strip p hI.marked j z (hsub _ hz), fun w hw => ?_, edge_data p hI.marked m η j⟩
  have hC : |I.regularMean p w| ≤ C := by
    refine mean_le hI.marked (fun y => ?_) (fun y => ?_) w (hsub _ hw)
    · have h1 := left_near hp I y
      have h2 : |AnnularCut.γ p * I.driver| ≤ AnnularCut.γ p * K := by
        rw [abs_mul, abs_of_pos hγ]; exact mul_le_mul_of_nonneg_left hI.drv hγ.le
      refine le_trans ?_ (le_max_left _ _)
      have h3 := abs_add_le (I.leftHeight p y + AnnularCut.γ p * y - AnnularCut.γ p * I.driver) (AnnularCut.γ p * I.driver)
      rw [sub_add_cancel] at h3
      linarith [hA]
    · have h1 := right_near hp I y
      rw [hI.out] at h1
      exact h1.trans (le_max_right _ _)
  have hH : |w.im| ≤ H := by
    have h1 := (band_box hw).2
    have h2 : |mark I j| ≤ K + fullTurn := by
      have h3 := abs_le.1 hI.drv
      have h4 := hI.sep
      cases j
      · exact hI.drv.trans (by linarith)
      · show |I.force| ≤ _
        rw [abs_le]; constructor <;> linarith [h4.1, h4.2]
    have h3 : (|m j| + 15 / 8 * η) * I.modulus ≤ ((|m false| + |m true|) + 15 / 8 * η) * b := by
      refine mul_le_mul ?_ hI.size.2 hs.le (by positivity)
      cases j <;> linarith [abs_nonneg (m false), abs_nonneg (m true)]
    have h4 := abs_le.1 h2
    have h5 : w.im ∈ Icc _ _ := h1
    rw [abs_le]; constructor <;> linarith [h5.1, h5.2, hHd]
  have ht : |turn p j| ≤ |p.d| := by
    cases j
    · show |(0 : ℝ)| ≤ _
      rw [abs_zero]; exact abs_nonneg _
    · exact le_rfl
  have h1 : |AnnularCut.γ p * w.im| ≤ AnnularCut.γ p * H := by
    rw [abs_mul, abs_of_pos hγ]; exact mul_le_mul_of_nonneg_left hH hγ.le
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hC h1)) ht)

end IGBlueprint.Lib.N79_1Pos.Fsm
