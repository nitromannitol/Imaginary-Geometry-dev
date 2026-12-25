import MoT.Sk04Def
import MoT.S04B1K
import MoT.S04B2

/-!
# 4.B3c, part C: the excursion measure in the Bessel clock is invariant under reversal

`revMark (e, ζ) = (e(ζ - ·), ζ)`. An excursion `f` with finite total clock, read backwards on the line, `x ↦ f(-x)`, is in the Bessel clock the
reversed excursion (`excClock_neg`). With `S04B2.reversal` the measure `excLaw` is invariant (`map_revMark`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.S04B1 MoT.S04B2
open scoped NNReal ENNReal

namespace MoT.S04B3C

/-- The mark (path, lifetime) read backwards. -/
def revMark (e : C(ℝ≥0, ℝ) × ℝ≥0) : C(ℝ≥0, ℝ) × ℝ≥0 := (⟨fun r => e.1 (e.2 - r), by fun_prop⟩, e.2)

theorem revMark_apply (e : C(ℝ≥0, ℝ) × ℝ≥0) (r : ℝ≥0) : (revMark e).1 r = e.1 (e.2 - r) := rfl

theorem measurable_revMark : Measurable revMark := by
  refine Continuous.measurable (Continuous.prodMk ?_ continuous_snd)
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (C(ℝ≥0, ℝ) × ℝ≥0) × ℝ≥0 => p.1.1 (p.1.2 - p.2)
  fun_prop

variable {γ v : ℝ} {f : ℝ → ℝ}

theorem clock_iic (x : ℝ) : clock γ v univ f x = ∫ y in Iic x, speed γ v f y := by rw [clock, univ_inter]

theorem speed_pos (hγ : 0 < γ) (hv : 0 < v) (x : ℝ) : 0 < speed γ v f x := by unfold speed; positivity

theorem clock_lt (hγ : 0 < γ) (hv : 0 < v) (hi : Integrable (speed γ v f)) {x y : ℝ} (hxy : x < y) :
    clock γ v univ f x < clock γ v univ f y := by
  rw [clock_iic, clock_iic, ← sub_pos, intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  exact intervalIntegral.intervalIntegral_pos_of_pos hi.intervalIntegrable (fun x => speed_pos hγ hv x) hxy

theorem clock_nonneg (hγ : 0 < γ) (hv : 0 < v) (x : ℝ) : 0 ≤ clock γ v univ f x := by
  rw [clock_iic]; exact integral_nonneg fun y => (speed_pos hγ hv y).le

theorem clock_pos' (hγ : 0 < γ) (hv : 0 < v) (hi : Integrable (speed γ v f)) (x : ℝ) : 0 < clock γ v univ f x :=
  (clock_nonneg hγ hv _).trans_lt (clock_lt hγ hv hi (sub_one_lt x))

/-- The clock of the path read backwards. -/
theorem clock_neg (hi : Integrable (speed γ v f)) (x : ℝ) :
    clock γ v univ (fun y => f (-y)) x = (∫ y, speed γ v f y) - clock γ v univ f (-x) := by
  rw [clock_iic, clock_iic]
  have h1 := integral_comp_neg_Iic x (speed γ v f)
  have h2 := intervalIntegral.integral_Iic_add_Ioi (b := -x) hi.integrableOn hi.integrableOn
  have h3 : ∫ y in Iic x, speed γ v (fun y => f (-y)) y = ∫ y in Iic x, speed γ v f (-y) := rfl
  rw [h3, h1]; linarith

theorem integrable_neg (hi : Integrable (speed γ v f)) : Integrable (speed γ v fun y => f (-y)) := hi.comp_neg

theorem total_neg : ∫ y, speed γ v (fun y => f (-y)) y = ∫ y, speed γ v f y := integral_neg_eq_self (speed γ v f) volume

theorem inClock_eq (hγ : 0 < γ) (hv : 0 < v) (hi : Integrable (speed γ v f)) {x : ℝ} {s : ℝ≥0} (h : clock γ v univ f x = s) :
    inClock γ v univ f s = Real.exp (γ / 2 * f x) := by
  have hex : ∃ x ∈ univ, clock γ v univ f x = s := ⟨x, trivial, h⟩
  have hinj : StrictMono (clock γ v univ f) := fun _ _ => clock_lt hγ hv hi
  rw [inClock, dite_eq_left hex, hinj.injective (hex.choose_spec.2.trans h.symm)]

theorem inClock_none {s : ℝ≥0} (h : ∀ x, clock γ v univ f x ≠ s) : inClock γ v univ f s = 0 := by
  rw [inClock, dite_eq_right]; rintro ⟨x, -, hx⟩; exact h x hx

/-- The clock never reaches the total clock. -/
theorem clock_lt_total (hγ : 0 < γ) (hv : 0 < v) (hi : Integrable (speed γ v f)) (x : ℝ) : clock γ v univ f x < ∫ y, speed γ v f y := by
  have h := clock_pos' (f := fun y => f (-y)) hγ hv (integrable_neg hi) (-x)
  rw [clock_neg hi, neg_neg] at h
  linarith

/-- The path read backwards, in its clock. -/
theorem inClock_neg (hγ : 0 < γ) (hv : 0 < v) (hi : Integrable (speed γ v f)) (s : ℝ≥0) :
    inClock γ v univ (fun y => f (-y)) s = inClock γ v univ f ((∫ y, speed γ v f y).toNNReal - s) := by
  set Z := ∫ y, speed γ v f y with hZ
  have hZ0 : 0 ≤ Z := (clock_nonneg hγ hv 0).trans (clock_lt_total hγ hv hi 0).le
  by_cases h : ∃ x, clock γ v univ (fun y => f (-y)) x = s
  · obtain ⟨x, hx⟩ := h
    have hs : clock γ v univ f (-x) = ((Z.toNNReal - s : ℝ≥0) : ℝ) := by
      have h1 := clock_neg hi x
      rw [hx] at h1
      have h2 := clock_nonneg (f := f) hγ hv (-x)
      rw [NNReal.coe_sub (NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal Z hZ0]; linarith)), Real.coe_toNNReal Z hZ0]
      linarith
    rw [inClock_eq hγ hv (integrable_neg hi) hx, inClock_eq hγ hv hi hs]
  · push Not at h
    rw [inClock_none h, inClock_none]
    intro x hx
    rcases le_total Z.toNNReal s with hle | hle
    · rw [tsub_eq_zero_of_le hle] at hx
      exact (clock_pos' hγ hv hi x).ne' hx
    · refine h (-x) ?_
      rw [clock_neg hi, neg_neg, hx, NNReal.coe_sub hle, Real.coe_toNNReal Z hZ0]
      ring

theorem inClock_ge (hγ : 0 < γ) (hv : 0 < v) (hi : Integrable (speed γ v f)) {s : ℝ≥0} (hs : (∫ y, speed γ v f y).toNNReal ≤ s) :
    inClock γ v univ f s = 0 := by
  refine inClock_none fun x hx => ?_
  have h1 := clock_lt_total hγ hv hi x
  have h2 := Real.le_coe_toNNReal (∫ y, speed γ v f y)
  have h3 := NNReal.coe_le_coe.2 hs
  linarith

/-- **An excursion read backwards on the line is, in the Bessel clock, the reversed mark.** -/
theorem excClock_neg (hγ : 0 < γ) (hv : 0 < v) (hi : Integrable (speed γ v f)) :
    Sk04.excClock γ v (fun y => f (-y)) = revMark (Sk04.excClock γ v f) := by
  set Z := (∫ y, speed γ v f y).toNNReal with hZ
  have h1 : inClock γ v univ (fun y => f (-y)) = fun s => inClock γ v univ f (Z - s) := funext fun s => inClock_neg hγ hv hi s
  refine Prod.ext ?_ (congrArg Real.toNNReal total_neg)
  ext s
  show Lev.toC (inClock γ v univ fun y => f (-y)) s = Lev.toC (inClock γ v univ f) (Z - s)
  rw [h1]
  by_cases hc : Continuous (inClock γ v univ f)
  · have hc' : Continuous fun s => inClock γ v univ f (Z - s) := by fun_prop
    rw [Lev.toC, dite_eq_left hc', Lev.toC, dite_eq_left hc]; rfl
  · have hc' : ¬ Continuous fun s => inClock γ v univ f (Z - s) := fun h => hc (by
      have h2 : inClock γ v univ f = fun s => inClock γ v univ f (Z - (Z - s)) := funext fun s => by
        rcases le_total s Z with hs | hs
        · rw [tsub_tsub_cancel_of_le hs]
        · rw [inClock_ge hγ hv hi hs, tsub_eq_zero_of_le hs, tsub_zero, inClock_ge hγ hv hi le_rfl]
      rw [h2]
      exact h.comp (by fun_prop : Continuous fun s : ℝ≥0 => Z - s))
    rw [Lev.toC, dite_eq_right hc', Lev.toC, dite_eq_right hc]; rfl

/-- The clock of the bead is finite. -/
theorem ae_integrable_speed {c : ℝ} (hγ : 0 < γ) (hv : 0 < v) : ∀ᵐ q ∂excM v c, Integrable (speed γ v (exc v c q)) := by
  have h := ae_integrableOn_exp_condPos hv c hγ
  have h1 : ∀ᵐ b ∂twoSided, IntegrableOn (fun t : ℝ => Real.exp (-γ * condPos v c b.2.1 t.toNNReal)) (Ici 0) :=
    (measurePreserving_fst.comp measurePreserving_snd).quasiMeasurePreserving.ae h
  have h2 : ∀ᵐ b ∂twoSided, IntegrableOn (fun t : ℝ => Real.exp (-γ * condPos v c b.2.2 t.toNNReal)) (Ici 0) :=
    (measurePreserving_snd.comp measurePreserving_snd).quasiMeasurePreserving.ae h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h1.and h2)] with ⟨b, m⟩ ⟨h3, h4⟩
  have e : ∀ r : ℝ, speed γ v (fun _ => m - r) 0 = γ ^ 2 * v / 4 * Real.exp (γ * m) * Real.exp (-γ * r) := fun r => by
    rw [speed, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · have h5 : IntegrableOn (fun t : ℝ => Real.exp (-γ * condPos v c b.2.1 (-t).toNNReal)) (Iic 0) := by
      have := h3.mono_set Ioi_subset_Ici_self
      refine (integrableOn_Iic_iff_integrableOn_Iio (by simp)).2 ?_
      have h6 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun t : ℝ => Real.exp (-γ * condPos v c b.2.1 t.toNNReal)) (s := Ioi 0)
      have h7 : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio 0 := by ext y; simp
      rw [h7] at h6
      exact h6.2 this
    have h8 : IntegrableOn (fun t : ℝ => γ ^ 2 * v / 4 * Real.exp (γ * m) * Real.exp (-γ * condPos v c b.2.1 (-t).toNNReal)) (Iio 0) :=
      Integrable.const_mul (h5.mono_set Iio_subset_Iic_self) _
    refine h8.congr_fun (fun x hx => ?_) measurableSet_Iio
    show _ = γ ^ 2 * v / 4 * Real.exp (γ * exc v c (b, m) x)
    rw [exc, hat, ite_eq_right (not_le.2 hx), ← sub_eq_add_neg]
    exact (e _).symm
  · have h8 : IntegrableOn (fun t : ℝ => γ ^ 2 * v / 4 * Real.exp (γ * m) * Real.exp (-γ * condPos v c b.2.2 t.toNNReal)) (Ici 0) :=
      Integrable.const_mul h4 _
    refine h8.congr_fun (fun x hx => ?_) measurableSet_Ici
    show _ = γ ^ 2 * v / 4 * Real.exp (γ * exc v c (b, m) x)
    rw [exc, hat, ite_eq_left (show 0 ≤ x from hx), ← sub_eq_add_neg]
    exact (e _).symm

/-- **The excursion measure in the Bessel clock is invariant under reversal.** -/
theorem map_revMark {c : ℝ} (hγ : 0 < γ) (hv : 0 < v)
    (hm : AEMeasurable (fun q : TwoSided × ℝ => Sk04.excClock γ v fun x => q.2 + hat v c q.1 x) (twoSided.prod (maxInt v c))) :
    (Sk04.excLaw γ v c).map revMark = Sk04.excLaw γ v c := by
  obtain ⟨hr, hr'⟩ := reversal v c
  have hm' : AEMeasurable (fun q => Sk04.excClock γ v (exc v c q)) (excM v c) := hm
  have h0 : Sk04.excLaw γ v c = (excM v c).map fun q => Sk04.excClock γ v (exc v c q) := rfl
  rw [h0, AEMeasurable.map_map_of_aemeasurable measurable_revMark.aemeasurable hm']
  have h1 : (revMark ∘ fun q => Sk04.excClock γ v (exc v c q)) =ᵐ[excM v c] (fun q => Sk04.excClock γ v (exc v c q)) ∘ swapHalves := by
    filter_upwards [hr', ae_integrable_speed (c := c) hγ hv] with q hq hi
    show revMark (Sk04.excClock γ v (exc v c q)) = Sk04.excClock γ v (exc v c (swapHalves q))
    rw [show exc v c (swapHalves q) = fun x => exc v c q (-x) from funext hq.1, excClock_neg hγ hv hi]
  rw [Measure.map_congr h1, ← AEMeasurable.map_map_of_aemeasurable (by rw [hr.map_eq]; exact hm') hr.measurable.aemeasurable, hr.map_eq]

/-- The marks which exceed the level `ε` have finite mass. -/
theorem excLaw_level {c : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hc : 0 < c)
    (hm : AEMeasurable (fun q : TwoSided × ℝ => Sk04.excClock γ v fun x => q.2 + hat v c q.1 x) (twoSided.prod (maxInt v c)))
    {ε : ℝ} (hε : 0 < ε) : Sk04.excLaw γ v c {e | ∃ s, ε < e.1 s} < ⊤ := by
  have hU : MeasurableSet {e : C(ℝ≥0, ℝ) × ℝ≥0 | ∃ s, ε < e.1 s} := by
    rw [ofPred_exists]
    exact (isOpen_iUnion fun s => isOpen_lt continuous_const (by fun_prop)).measurableSet
  rw [Sk04.excLaw, Measure.map_apply_of_aemeasurable hm hU]
  set r := 2 / γ * Real.log ε
  have hsub : (fun q : TwoSided × ℝ => Sk04.excClock γ v fun x => q.2 + hat v c q.1 x) ⁻¹' {e | ∃ s, ε < e.1 s} ⊆ univ ×ˢ Ici r := by
    rintro ⟨b, m⟩ ⟨s, hs⟩
    refine ⟨trivial, ?_⟩
    have h1 : ε < Lev.toC (inClock γ v univ fun x => m + hat v c b x) s := hs
    unfold Lev.toC at h1
    split_ifs at h1
    · have h2 : ε < inClock γ v univ (fun x => m + hat v c b x) s := h1
      unfold inClock at h2
      split_ifs at h2 with h3
      · have h4 := Real.log_lt_log hε h2
        rw [Real.log_exp] at h4
        have h5 := hat_nonpos v c b h3.choose
        have h6 : Real.log ε < γ / 2 * m := h4.trans_le (by gcongr; linarith)
        show 2 / γ * Real.log ε ≤ m
        calc 2 / γ * Real.log ε ≤ 2 / γ * (γ / 2 * m) := by gcongr
          _ = m := by field_simp
      · exact absurd h2 (not_lt.2 hε.le)
    · exact absurd h1 (not_lt.2 hε.le)
  refine (measure_mono hsub).trans_lt ?_
  rw [Measure.prod_prod, measure_univ, one_mul, mass_ge hv hc]
  exact ENNReal.ofReal_lt_top

end MoT.S04B3C
