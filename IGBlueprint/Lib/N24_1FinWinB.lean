import IGBlueprint.Lib.N24_1FinWin

/-!
# Node 24.1: the two logarithms and the profile of the pole along a window

`logDeriv_window` and `poleInt_window`: see `N24_1FinWin`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open QuantumZipper (fwdMap fwdHull)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.N21_1Pair

section Window

variable {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ}

/-- The radial image read from the pole. -/
def hp (W : Angle) (θ : ℝ → ℝ) (ζ : ℂ) (s : ℝ) : ℂ := radialMap W s.toNNReal ζ * cis (-θ s)

/-- The chordal image of the chart point at a radial time. -/
def Ph (W : Angle) (T : ℝ) (θ A C u : ℝ → ℝ) (ζ : ℂ) (s : ℝ) : ℂ :=
  fwdMap (chordDriver A C θ W u T) (u s) (mob (A 0) (C 0) (cis (θ 0)) ζ)

theorem dom_of_le {t : ℝ≥0} {ζ : ℂ} (hζ : ζ ∈ radialDomain W t) {s : ℝ}
    (hs : s ∈ Icc 0 (t : ℝ)) : ζ ∈ radialDomain W s.toNNReal := by
  obtain ⟨y, hy⟩ := hζ
  exact ⟨y, IGBlueprint.Lib.N21_3.diskSol_restrict hy (Real.toNNReal_le_iff_le_coe.2 hs.2)⟩

theorem uderiv_eq (s : ℝ) : ((udot A θ W s : ℝ) : ℂ) = (A s * (1 + (zc θ W s : ℂ) ^ 2)) ^ 2 / 4 := by
  rw [udot]; push_cast; ring

/-- A function with zero derivative on the interval is constant. -/
theorem const_of_deriv {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, HasDerivWithinAt f 0 (Icc 0 t) s) : f t = f 0 :=
  constant_of_has_deriv_right_zero (fun s hs => (hf s hs).continuousWithinAt)
    (fun s hs => (hf s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    t ⟨ht, le_rfl⟩

theorem hasDerivWithinAt_radialMap {t : ℝ≥0} {ζ : ℂ} (hζ : ζ ∈ radialDomain W t) {s : ℝ}
    (hs : s ∈ Icc 0 (t : ℝ)) :
    HasDerivWithinAt (fun s : ℝ => radialMap W s.toNNReal ζ)
      (radialMap W s.toNNReal ζ * radQ (radialImageFactor W s ζ)) (Icc 0 (t : ℝ)) s := by
  obtain ⟨y, hy⟩ := hζ
  have h := hy.2.2 s hs
  have e : ∀ r ∈ Icc 0 (t : ℝ), radialMap W r.toNNReal ζ = y r := fun r hr =>
    IGBlueprint.Lib.N21_3.radialMap_toNNReal hy hr
  rw [radialImageFactor, e s hs]
  exact h.congr e (e s hs)

theorem norm_hp_lt {t : ℝ≥0} {ζ : ℂ} (hζ : ζ ∈ radialDomain W t) {s : ℝ}
    (hs : s ∈ Icc 0 (t : ℝ)) : ‖hp W θ ζ s‖ < 1 := by
  rw [hp, norm_mul, norm_cis, mul_one]
  exact mem_ball_zero_iff.1 (radialMap_mem (dom_of_le hζ hs))

variable (hw : IsWindow W T θ A C u)
include hw

/-- The relations between the kernels at one time. -/
theorem point_facts {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {ζ : ℂ} (hζ : ζ ∈ radialDomain W t) {s : ℝ}
    (hs : s ∈ Icc 0 (t : ℝ)) :
    let Z := zc θ W s
    let K := A s * (1 + (Z : ℂ) ^ 2) / Ph W T θ A C u ζ s
    1 - hp W θ ζ s ≠ 0 ∧ Ph W T θ A C u ζ s ≠ 0 ∧
    radQ (radialImageFactor W s ζ) = Complex.I * (K + Z) ∧
    Complex.I * K * (1 + hp W θ ζ s) / (1 - hp W θ ζ s) = 1 + Z ^ 2 + K * Z := by
  intro Z K
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht⟩
  have hcs : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1
  have hd := dom_of_le hζ hs
  have hn := norm_hp_lt (θ := θ) hζ hs
  have hh : 1 - hp W θ ζ s ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hn
    exact lt_irrefl _ hn
  have hA : A s ≠ 0 := (hw.A_pos s hsT).ne'
  have hY := cis_two_mul_half (Y := θ s - W s.toNNReal) (Z := Z) (hw.sep s hsT) rfl
  have hη : hp W θ ζ s * cis (θ s - W s.toNNReal) = radialImageFactor W s ζ := by
    rw [hp, radialImageFactor, mul_assoc]
    congr 1
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  have hη1 : 1 - hp W θ ζ s * cis (θ s - W s.toNNReal) ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    have : ‖hp W θ ζ s * cis (θ s - W s.toNNReal)‖ = 1 := by rw [← h, norm_one]
    rw [norm_mul, norm_cis, mul_one] at this
    exact hn.ne this
  have hPh : Ph W T θ A C u ζ s * (1 - hp W θ ζ s) =
      A s * (Complex.I * (1 + hp W θ ζ s) - Z * (1 - hp W θ ζ s)) := by
    have h1 := hw.fwdMap_chart (t := s.toNNReal) (by rw [hcs]; exact hsT.2) hd
    rw [hcs] at h1
    rw [Ph, h1, mob_eq, wch, cay]
    set y := radialMap W s.toNNReal ζ
    have hp0 : cis (θ s) ≠ 0 := cis_ne_zero _
    have hh' : hp W θ ζ s = y / cis (θ s) := by rw [hp, cis_neg]; rfl
    have hpy : cis (θ s) - y ≠ 0 := by
      intro h
      apply hh
      rw [hh', sub_eq_zero, eq_div_iff hp0, one_mul]
      exact sub_eq_zero.1 h
    rw [hh']
    have hZ : (zc θ W s : ℝ) = Z := rfl
    rw [hZ]
    push_cast
    field_simp
    ring
  obtain ⟨h0, hr⟩ := radQ_eq hA hh hY.1 hY.2 hη1 hPh
  rw [hη] at hr
  exact ⟨hh, h0, hr, kernel_rel hA hh h0 hPh rfl⟩

theorem hasDerivWithinAt_hp {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {ζ : ℂ} (hζ : ζ ∈ radialDomain W t)
    {s : ℝ} (hs : s ∈ Icc 0 (t : ℝ)) :
    HasDerivWithinAt (hp W θ ζ) (hp W θ ζ s * (Complex.I *
      (A s * (1 + (zc θ W s : ℂ) ^ 2) / Ph W T θ A C u ζ s))) (Icc 0 (t : ℝ)) s := by
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht⟩
  have h1 := hasDerivWithinAt_radialMap hζ hs
  have h2 : HasDerivWithinAt θ (zc θ W s) (Icc 0 (t : ℝ)) s :=
    (hw.pole s hsT).mono (Icc_subset_Icc_right ht)
  have h3 : HasDerivWithinAt (fun s => cis (-θ s)) (cis (-θ s) * (-(zc θ W s : ℂ) * Complex.I))
      (Icc 0 (t : ℝ)) s := by
    unfold cis
    exact ((h2.neg.ofReal_comp.mul_const Complex.I).cexp).congr_deriv (by
      simp only [Pi.neg_apply]; push_cast; rfl)
  have h := h1.mul h3
  refine h.congr_deriv ?_
  obtain ⟨-, -, hr, -⟩ := point_facts hw ht hζ hs
  rw [hr, hp]
  ring

/-- The logarithm at the pole. -/
theorem hasDerivWithinAt_log_hp {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {ζ : ℂ} (hζ : ζ ∈ radialDomain W t)
    {s : ℝ} (hs : s ∈ Icc 0 (t : ℝ)) :
    HasDerivWithinAt (fun s => Complex.log (1 - hp W θ ζ s)) (-(hp W θ ζ s * (Complex.I *
      (A s * (1 + (zc θ W s : ℂ) ^ 2) / Ph W T θ A C u ζ s))) / (1 - hp W θ ζ s))
      (Icc 0 (t : ℝ)) s := by
  have hsl : 1 - hp W θ ζ s ∈ Complex.slitPlane := by
    have h := Complex.mem_slitPlane_of_norm_lt_one (z := -hp W θ ζ s)
      (by rw [norm_neg]; exact norm_hp_lt hζ hs)
    simpa [sub_eq_add_neg] using h
  exact HasDerivWithinAt.clog_real ((hasDerivWithinAt_hp hw ht hζ hs).const_sub 1) hsl

/-- An integral read at the chordal clock. -/
theorem hasDerivWithinAt_clock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} {t : ℝ} (ht : t ∈ Icc 0 T) (hg : ContinuousOn g (Icc 0 (u t)))
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (fun s => ∫ v in (0 : ℝ)..u s, g v) (udot A θ W s • g (u s)) (Icc 0 t) s := by
  have hwt := hw.restrict ht
  have hus : u s ∈ Icc 0 (u t) := hwt.u_mem hs
  have : Fact (u s ∈ Icc 0 (u t)) := ⟨hus⟩
  have h1 : HasDerivWithinAt (fun v => ∫ r in (0 : ℝ)..v, g r) (g (u s)) (Icc 0 (u t)) (u s) :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hg.mono (Icc_subset_Icc_right hus.2)).intervalIntegrable_of_Icc hus.1)
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc _) (hg _ hus)
  exact h1.scomp s (hwt.u_deriv s hs) fun r hr => hwt.u_mem hr

end Window

end IGBlueprint.Lib.N24_1Fin
