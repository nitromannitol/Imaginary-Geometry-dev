import IGBlueprint.Lib.PrintedP16U1MarkCis

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

/-! # From the direction of the mark to the mark

The direction tells every value of the mark apart but `0` and `2π`. The mark is continuous, so
one time at which it is off the tip settles every later value. -/

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin

variable {p : Seed} {J : Measure (PlanePair p)}

/-- Two continuous marks with the same directions, one of them off the tip once, agree later. -/
theorem unique_of_cis {X Y : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y)
    (mX : ∀ v, X v ∈ Icc 0 (2 * π)) (mY : ∀ v, Y v ∈ Icc 0 (2 * π)) {t : ℝ}
    (h : ∀ v ≤ t, cis (X v) = cis (Y v)) (h1 : ∃ v ≤ t, cis (X v) ≠ 1) : X t = Y t := by
  have turns : ∀ v ≤ t, ∃ n : ℤ, X v - Y v = n * (2 * π) := by
    intro v hv
    have h2 := h v hv
    unfold cis at h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    refine ⟨n, ?_⟩
    have h3 := congrArg Complex.im hn
    simp at h3
    linarith
  have small : ∀ v ≤ t, X v - Y v ≠ π ∧ X v - Y v ≠ -π := by
    intro v hv
    obtain ⟨n, hn⟩ := turns v hv
    constructor <;> intro h0 <;> rw [h0] at hn
    · have : (2 * (n : ℝ) - 1) * π = 0 := by linear_combination -hn
      rcases mul_eq_zero.1 this with h3 | h3
      · have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (n : ℝ)) = 1)
        omega
      · exact Real.pi_ne_zero h3
    · have : (2 * (n : ℝ) + 1) * π = 0 := by linear_combination -hn
      rcases mul_eq_zero.1 this with h3 | h3
      · have : (2 * n : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * (n : ℝ)) = -1)
        omega
      · exact Real.pi_ne_zero h3
  obtain ⟨v, hv, hv1⟩ := h1
  have h0 : X v - Y v = 0 := by
    obtain ⟨n, hn⟩ := turns v hv
    have hπ := Real.pi_pos
    have hx := mX v
    have hy := mY v
    have hn1 : (n : ℝ) ≤ 1 := by nlinarith [hx.2, hy.1]
    have hn2 : (-1 : ℝ) ≤ n := by nlinarith [hx.1, hy.2]
    have hn1' : n ≤ 1 := by exact_mod_cast hn1
    have hn2' : -1 ≤ n := by exact_mod_cast hn2
    rcases (show n = -1 ∨ n = 0 ∨ n = 1 by omega) with h | h | h
    · have h4 : X v = 0 := by rw [h] at hn; push_cast at hn; linarith [hx.1, hy.2]
      exact absurd (by rw [h4]; simp [cis]) hv1
    · rw [hn, h]; simp
    · have h4 : X v = 2 * π := by rw [h] at hn; push_cast at hn; linarith [hx.2, hy.1]
      refine absurd ?_ hv1
      rw [h4]; unfold cis; push_cast; exact Complex.exp_two_pi_mul_I
  by_contra hne
  have hD : ContinuousOn (fun u => X u - Y u) (Icc v t) := (hX.sub hY).continuousOn
  obtain ⟨n, hn⟩ := turns t le_rfl
  have hn0 : n ≠ 0 := fun h => by
    rw [h] at hn
    simp at hn
    exact hne (by linarith)
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne hn0 with h | h
  · have h5 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hm : -π ∈ Icc (X t - Y t) (X v - Y v) := ⟨by nlinarith, by rw [h0]; linarith⟩
    obtain ⟨u, hu, h6⟩ := intermediate_value_Icc' hv hD hm
    exact (small u hu.2).2 h6
  · have h5 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hm : π ∈ Icc (X v - Y v) (X t - Y t) := ⟨by rw [h0]; linarith, by nlinarith⟩
    obtain ⟨u, hu, h6⟩ := intermediate_value_Icc hv hD hm
    exact (small u hu.2).1 h6

/-- The mark is a function of the unmarked past, at every law whose mark has been off the tip
before each time. -/
theorem mark_of_cis (hr : 0 < p.r) [IsProbabilityMeasure J]
    (hadm : ∀ᵐ x ∂J, x.1.admissible)
    (hc : ∀ s : ℝ, ∃ g : Curve → ℂ, Measurable g ∧
      ∀ᵐ x ∂J, cis (x.1.X s) = g (x.1.prefixTo s))
    (hoff : ∀ s : ℝ, ∀ᵐ x ∂J, ∃ v ≤ s, cis (x.1.X v) ≠ 1) (t : ℝ) :
    ∃ f : (ℝ → ℂ × ℂ) → ℝ, Measurable f ∧ ∀ᵐ x ∂J, x.1.X t = f (x.1.unmarked t) := by
  have hgood : ∀ᵐ x ∂J, x.1 ∈ Good := hadm.mono fun _ h => good_of_admissible h
  have hstd : StdAe J := stdAe_plane hr hgood
  choose g hg hgX using fun q : ℚ => hc q
  obtain ⟨gt, hgt, hgtX⟩ := hc t
  set E : Set (PlanePair p) :=
    {x | x.1.admissible ∧ (∀ q : ℚ, cis (x.1.X q) = g q (x.1.prefixTo q)) ∧
      cis (x.1.X t) = gt (x.1.prefixTo t) ∧ ∃ v ≤ t, cis (x.1.X v) ≠ 1}
  have hE : ∀ᵐ x ∂J, x ∈ E := by
    filter_upwards [hadm, ae_all_iff.2 hgX, hgtX, hoff t] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hinj : ∀ x ∈ E, ∀ y ∈ E, (fun q : ℚ => x.1.unmarked t q) = (fun q : ℚ => y.1.unmarked t q) →
      x.1.X t = y.1.X t := by
    rintro x ⟨hax, hqx, htx, hox⟩ y ⟨hay, hqy, hty, -⟩ hxy
    have hcx := good_of_admissible hax
    have hcy := good_of_admissible hay
    have hmin : (fun s => x.1.η (min s t)) = fun s => y.1.η (min s t) := by
      refine Rat.denseRange_cast.equalizer
        (hcx.2.1.comp (continuous_id.min continuous_const))
        (hcy.2.1.comp (continuous_id.min continuous_const)) (funext fun q => ?_)
      exact congrArg Prod.snd (congrFun hxy q)
    have hη : EqOn x.1.η y.1.η (Iic t) := fun s hs => by
      have h := congrFun hmin s
      simpa only [min_eq_left (show s ≤ t from hs)] using h
    have hpre : ∀ s ≤ t, x.1.prefixTo s = y.1.prefixTo s := fun s hs =>
      (prefix_congr (hax.2 s).1 (hη.mono (Iic_subset_Iic.2 hs))).symm
    have hXq : ∀ q : ℚ, (q : ℝ) < t → cis (x.1.X q) = cis (y.1.X q) := fun q hq => by
      rw [hqx q, hqy q, hpre q hq.le]
    have hcis : ∀ v ≤ t, cis (x.1.X v) = cis (y.1.X v) := by
      have hcl : IsClosed {s | cis (x.1.X s) = cis (y.1.X s)} :=
        isClosed_eq (continuous_cis.comp hcx.2.2) (continuous_cis.comp hcy.2.2)
      have hsub : closure (Iio t ∩ range ((↑) : ℚ → ℝ)) ⊆
          {s | cis (x.1.X s) = cis (y.1.X s)} := by
        refine closure_minimal ?_ hcl
        rintro s ⟨hs, q, rfl⟩
        exact hXq q hs
      intro v hv
      refine hsub ?_
      have hd : closure (Iio t) ⊆ closure (Iio t ∩ range ((↑) : ℚ → ℝ)) :=
        closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio)
          isClosed_closure
      rw [closure_Iio] at hd
      exact hd hv
    exact unique_of_cis hcx.2.2 hcy.2.2 (fun v => (hax.2 v).1.2.2.2 v le_rfl |>.1)
      (fun v => (hay.2 v).1.2.2.2 v le_rfl |>.1) hcis hox
  have hX : Measurable fun x : PlanePair p => x.1.X t :=
    (N22_1Fin.measurable_rayX t).comp measurable_fst
  have hR : Measurable fun (f : ℝ → ℂ × ℂ) (q : ℚ) => f q :=
    measurable_pi_iff.2 fun q => measurable_pi_apply _
  have : Nonempty ℝ := ⟨0⟩
  obtain ⟨f, hf, hfX⟩ := inj_factor (P := J) hstd
    ((hR.comp (measurable_unmarked t)).comp measurable_fst).aemeasurable hX.aemeasurable
    (c := id) (d := id) measurable_id measurable_id (ae_of_all _ fun _ => rfl) hE hinj
  exact ⟨fun u => f fun q : ℚ => u q, hf.comp hR, hfX⟩

end IGBlueprint.PrintedIV
