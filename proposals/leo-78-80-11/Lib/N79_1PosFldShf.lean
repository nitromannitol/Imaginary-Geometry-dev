import IGBlueprint.Lib.N79_1PosFldBnd

/-!
# `FieldStep`: comparison of the fields in one band and in two bands

`band_shift`: the zero boundary field of the wide band, read in the window, against the same field plus a harmonic function of cost at most `q`.
`two_shift`: the same for two independent fields, for events, in both directions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Fld

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Pos LQGMetric N25_2

variable {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} {j : Bool}

theorem wide_adm : ZBAdmissible (wide I m η j) := zbAdmissible_of_isBounded (by
  rw [wide, band_coe]; exact band_bounded)

theorem win_le (hη : 0 < η) (hs : 0 < I.modulus) : bandWin I m η j ≤ wide I m η j := band_le hs (by linarith)

theorem wide_prob : IsProbabilityMeasure (gffLaw (wide I m η j) fun _ => 0) :=
  isProbabilityMeasure_gffLaw wide_adm (m := fun _ => 0) locallyIntegrableOn_zero

theorem harm_cont {U : Set ℂ} {k : ℂ → ℝ} (hk : Harmonic U k) : ContinuousOn k U := fun x hx => (hk x hx).1.continuousAt.continuousWithinAt

theorem loc_win {k : ℂ → ℝ} (hk : ContinuousOn k (band I m j (3 / 2 * η))) : LocallyIntegrableOn k (points (bandWin I m η j)) := by
  have e : points (bandWin I m η j) = band I m j (3 / 2 * η) := band_coe I m j _
  rw [e]
  exact hk.locallyIntegrableOn (isOpen_band I m j _).measurableSet

/-- The part of the window away from the true edges. -/
def inner (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) (n : ℕ) : Window :=
  ⟨band I m j (3 / 2 * η) ∩ {z | I.modulus < (n + 1) * z.re ∧ I.modulus < (n + 1) * (I.modulus - z.re)},
    (isOpen_band I m j _).inter ((isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)).inter
      (isOpen_lt continuous_const (continuous_const.mul (continuous_const.sub Complex.continuous_re))))⟩

theorem inner_le (n : ℕ) : inner I m η j n ≤ bandWin I m η j := fun z hz => by
  show z ∈ ((win (band I m j (3 / 2 * η)) : Window) : Set ℂ)
  rw [band_coe]
  exact hz.1

theorem inner_mono : Monotone (inner I m η j) := fun n k h z hz => by
  have h1 : (n : ℝ) ≤ k := by exact_mod_cast h
  obtain ⟨h2, h3, h4⟩ := hz
  have h5 : 0 < z.re := h2.1.1
  have h6 : 0 < I.modulus - z.re := by linarith [h2.1.2]
  exact ⟨h2, h3.trans_le (by gcongr), h4.trans_le (by gcongr)⟩

theorem inner_all (φ : Test (bandWin I m η j)) : ∃ n, tsupport (φ : ℂ → ℝ) ⊆ (inner I m η j n : Set ℂ) := by
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
  have hs : tsupport (φ : ℂ → ℝ) ⊆ band I m j (3 / 2 * η) := by
    have h : tsupport (φ : ℂ → ℝ) ⊆ ((win (band I m j (3 / 2 * η)) : Window) : Set ℂ) := φ.tsupport_subset
    rwa [band_coe] at h
  refine hK.elim_directed_cover (fun n => (inner I m η j n : Set ℂ)) (fun n => (inner I m η j n).isOpen) ?_
    (Monotone.directed_le fun n k h => inner_mono h)
  intro z hz
  have h1 : 0 < z.re := (hs hz).1.1
  have h2 : 0 < I.modulus - z.re := by linarith [(hs hz).1.2]
  obtain ⟨n, hn⟩ := exists_nat_gt (I.modulus / z.re + I.modulus / (I.modulus - z.re))
  have hm : 0 < I.modulus := h1.trans (hs hz).1.2
  have a1 : 0 < I.modulus / z.re := div_pos hm h1
  have a2 : 0 < I.modulus / (I.modulus - z.re) := div_pos hm h2
  refine mem_iUnion.2 ⟨n, hs hz, ?_, ?_⟩
  · show I.modulus < (n + 1) * z.re
    rw [← div_lt_iff₀ h1]; linarith
  · show I.modulus < (n + 1) * (I.modulus - z.re)
    rw [← div_lt_iff₀ h2]; linarith

/-- **Comparison in one band**, for functions of the field in the window. -/
theorem band_shift (m : Bool → ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : AnnularCut), 0 < I.modulus → ∀ (j : Bool) (d : ℂ → ℝ),
    Harmonic (band I m j (7 / 4 * η)) d → ∀ q : ℝ, 0 ≤ q → cost I m η j d ≤ ENNReal.ofReal q →
      ∀ g : Fld (bandWin I m η j) → ℝ≥0∞, Measurable g →
        (∫⁻ T, g (restrictField (bandWin I m η j) T) ∂gffLaw (wide I m η j) fun _ => 0) ^ 2 ≤
          ENNReal.ofReal (Real.exp (C * q)) *
            ∫⁻ T, g (restrictField (bandWin I m η j) T + regular (bandWin I m η j) d) ^ 2 ∂gffLaw (wide I m η j) fun _ => 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_cut m hη
  refine ⟨C, hC0, fun I hs j d hd q hq hQ g hg => ?_⟩
  have hne : (points (wide I m η j)).Nonempty := by
    show ((wide I m η j : Window) : Set ℂ).Nonempty
    rw [wide, band_coe]; exact band_nonempty hs (by positivity)
  refine Gen.shift_lim wide_adm hne (win_le hη hs)
    (loc_win ((harm_cont hd).mono (band_mono hs (by linarith)))) inner_le inner_mono inner_all (fun n => ?_) hg
  obtain ⟨f, hf, hfd, hfE⟩ := hC I hs j d hd q hq hQ (n + 1) (by positivity)
  have hsub : band I m j (7 / 4 * η) ⊆ ((wide I m η j : Window) : Set ℂ) := by
    rw [wide, band_coe]; exact band_mono hs (by linarith)
  refine ⟨f, ⟨hf.1, hf.2.1, hf.2.2.trans hsub⟩, fun z hz => hfd z hz.1 hz.2.1.le hz.2.2.le, ?_⟩
  rw [QuantumZipper.K3.energy_eq_of_tsupport_subset (hf.2.2.trans hsub)]
  exact hfE

theorem cost_neg (d : ℂ → ℝ) : cost I m η j (-d) = cost I m η j d := by
  unfold cost
  simp only [Pi.neg_apply, neg_sq]

/-- The law of the pair of fields in the two windows, each shifted by a fixed field. -/
def both (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (u : Fld (bandWin I m η false) × Fld (bandWin I m η true))
    (S : Set (Fld (bandWin I m η false) × Fld (bandWin I m η true))) : ℝ≥0∞ :=
  ((gffLaw (wide I m η false) fun _ => 0).prod (gffLaw (wide I m η true) fun _ => 0))
    {z | (restrictField (bandWin I m η false) z.1 + u.1, restrictField (bandWin I m η true) z.2 + u.2) ∈ S}

/-- **Comparison in two bands.** The second pair of fields is the first plus harmonic functions of cost at most `q`. -/
theorem two_shift (m : Bool → ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : AnnularCut), 0 < I.modulus → ∀ (d : Bool → ℂ → ℝ),
    (∀ j, Harmonic (band I m j (7 / 4 * η)) (d j)) → ∀ q : ℝ, 0 ≤ q → (∀ j, cost I m η j (d j) ≤ ENNReal.ofReal q) →
      ∀ (u : Fld (bandWin I m η false) × Fld (bandWin I m η true)) S, MeasurableSet S →
        both I m η u S ^ 2 ≤ ENNReal.ofReal (Real.exp (C * q)) *
          both I m η (u.1 + regular (bandWin I m η false) (d false), u.2 + regular (bandWin I m η true) (d true)) S := by
  obtain ⟨C, hC0, hC⟩ := band_shift m hη
  refine ⟨C + C, by positivity, fun I hs d hd q hq hQ u S hS => ?_⟩
  have hP0 : IsProbabilityMeasure (gffLaw (wide I m η false) fun _ => 0) := wide_prob
  have hP1 : IsProbabilityMeasure (gffLaw (wide I m η true) fun _ => 0) := wide_prob
  have hR : ∀ j, Measurable (restrictField (bandWin I m η j) : Fld (wide I m η j) → _) := fun j =>
    measurable_restrictField (win_le hη hs)
  have hone : ∀ (j : Bool) (v : Fld (bandWin I m η j)) (g : Fld (bandWin I m η j) → ℝ≥0∞), Measurable g →
      (∫⁻ T, g (restrictField (bandWin I m η j) T + v) ∂gffLaw (wide I m η j) fun _ => 0) ^ 2 ≤
        ENNReal.ofReal (Real.exp (C * q)) * ∫⁻ T, g (restrictField (bandWin I m η j) T + (v + regular (bandWin I m η j) (d j))) ^ 2
          ∂gffLaw (wide I m η j) fun _ => 0 := by
    intro j v g hg
    have h := hC I hs j (d j) (hd j) q hq (hQ j) (fun T => g (T + v)) (hg.comp (measurable_add_fld v))
    refine h.trans (le_of_eq ?_)
    congr 1
    refine lintegral_congr fun T => ?_
    rw [add_assoc, add_comm (regular _ (d j)) v]
  have h := Gen.pair_sq (μ := gffLaw (wide I m η false) fun _ => 0) (ν := gffLaw (wide I m η true) fun _ => 0)
    ((measurable_add_fld u.1).comp (hR false)) ((measurable_add_fld (u.1 + regular (bandWin I m η false) (d false))).comp (hR false))
    ((measurable_add_fld u.2).comp (hR true)) ((measurable_add_fld (u.2 + regular (bandWin I m η true) (d true))).comp (hR true))
    ENNReal.ofReal_ne_top (hone false u.1) (hone true u.2) hS
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← add_mul] at h
  exact h

end IGBlueprint.Lib.N79_1Pos.Fld
