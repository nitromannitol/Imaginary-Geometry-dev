import IGBlueprint.Lib.N25_1FinSeed

/-!
# Node 25.1: the germ of the plane field at finitely many points

`seed_plane`: the zero-one law of `seed_core` for the plane field modulo a period. The characters of
tests of nonzero mass are killed by translations of arbitrarily small energy.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {r : ℝ} {h : Ω → PlaneField}

/-- The indicator of an event. -/
def ind (S : Set Ω) (x : Ω) : ℝ := S.indicator (fun _ => (1 : ℝ)) x

omit [IsProbabilityMeasure P] in
theorem integral_ind {S : Set Ω} (hS : MeasurableSet S) (g : Ω → ℂ) :
    ∫ x, (ind S x : ℂ) * g x ∂P = ∫ x in S, g x ∂P := by
  rw [← integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show ((S.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) * g x = _
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, indicator_of_mem hx, Complex.ofReal_one, one_mul]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, Complex.ofReal_zero, zero_mul]

/-- An event seen near `T` reacts to translations supported off `T` as the constants do. -/
theorem farW_ind (hr : 0 < r) (hh : Measurable h) (hl : PlaneChar r P h) {T : Set ℂ}
    {hT : IsClosed T} (hi : (interior T).Nonempty) {S : Set Ω}
    (hS : MeasurableSet[sees (Background.plane r) h (win (points (⊤ : Window) ∩ T))] S)
    (hSm : MeasurableSet S) : FarW (Background.plane r) P h r T hT (ind S) := by
  intro f
  show ∀ χ : TestC, resonant r χ → _
  intro χ hχ
  have hO : points (win (points (⊤ : Window) ∩ T)) = interior T := by
    rw [win_inter]; exact univ_inter _
  have hne : (points (win (points (⊤ : Window) ∩ T))).Nonempty := by rw [hO]; exact hi
  let ψ : TestC := cmTestOn (upU f)
  let c : TestC → ℂ := fun χ =>
    ((Real.exp (-(‖gd (up f)‖ ^ 2 / 2) - ∫ z, extC (⊤ : Opens ℂ) χ z * f.1 z) : ℝ) : ℂ)
  have hm : ∀ φ : TestC, Measurable fun x => cis (h x φ) := fun φ =>
    measurable_cis.comp ((InteractingSLE.Sobolev.measurable_distOn_apply φ).comp hh)
  have hi1 : ∀ φ : TestC, Integrable (fun x => cis (h x φ)) P := fun φ =>
    Integrable.of_bound (hm φ).aestronglyMeasurable 1 (ae_of_all _ fun x => (norm_cis _).le)
  have hi2 : ∀ φ : TestC, Integrable (fun x => cis (h x φ) * cis (h x ψ)) P := fun φ =>
    (hi1 φ).mul_bdd (hm ψ).aestronglyMeasurable (ae_of_all _ fun x => (norm_cis _).le)
  have hfar : ∀ χ : TestC, resonant r χ →
      ∫ x, cis (h x χ) * cis (h x ψ) ∂P = c χ * ∫ x, cis (h x χ) ∂P := fun χ hχ => by
    have h1 := plane_far hr hh hl f χ hχ
    simp only [Complex.ofReal_one, one_mul] at h1
    exact h1
  have h2 := plane_complete (P := P) hr hh hne (g := fun x => cis (h x χ) * cis (h x ψ) -
    c χ * cis (h x χ)) ((hi2 χ).sub ((hi1 χ).const_mul _)) (fun φ hφ hs => by
      have e : (fun x => (cis (h x χ) * cis (h x ψ) - c χ * cis (h x χ)) * cis (h x φ)) =
          fun x => cis (h x (χ + φ)) * cis (h x ψ) - c χ * cis (h x (χ + φ)) := funext fun x => by
        rw [map_add, cis_add]; ring
      have hr' : resonant r (χ + φ) := N22_1Fin.resonant_add hχ hφ
      have hz : ∫ z, φ z * f.1 z = 0 := by
        rw [hO] at hs
        refine integral_mul_zero_of_disjoint (hs.trans interior_subset) ?_
        exact Set.disjoint_left.2 fun z hz => (f.2.2.2 hz).2
      have i1 : ∀ χ : TestC, Integrable (fun z => χ z * f.1 z) := fun χ =>
        (χ.continuous.mul f.2.1.continuous).integrable_of_hasCompactSupport
          (f.2.2.1.mul_left (f := (χ : ℂ → ℝ)))
      have hc : c (χ + φ) = c χ := by
        show ((Real.exp _ : ℝ) : ℂ) = ((Real.exp _ : ℝ) : ℂ)
        rw [extC_top, extC_top]
        congr 3
        have e2 : (fun z => (χ + φ) z * f.1 z) = fun z => χ z * f.1 z + φ z * f.1 z :=
          funext fun z => add_mul _ _ _
        rw [e2, integral_add (i1 χ) (i1 φ), hz, add_zero]
      rw [e, integral_sub (hi2 _) ((hi1 _).const_mul _), integral_const_mul, hfar _ hr', hc,
        sub_self]) hS
  have h3 : ∫ x, (ind S x : ℂ) * (cis (h x χ) * cis (h x ψ)) ∂P =
      c χ * ∫ x, (ind S x : ℂ) * cis (h x χ) ∂P := by
    rw [integral_ind hSm, integral_ind hSm, ← integral_const_mul, ← sub_eq_zero,
      ← integral_sub (hi2 χ).integrableOn ((hi1 χ).const_mul _).integrableOn]
    exact h2
  exact h3

/-- Characters of nonzero mass vanish on seen events. -/
theorem seed_mass (hr : 0 < r) (hh : Measurable h) (hl : PlaneChar r P h) {K : Set ℂ}
    (hK : K.Finite) (hK0 : K.Nonempty) {S : Set Ω}
    (hS : ∀ n, Known P (sees (Background.plane r) h (seedWin ⊤ K n)) S) {χ : TestC}
    (hχ : resonant r χ) (h0 : mass χ ≠ 0) : ∫ x in S, cis (h x χ) ∂P = 0 := by
  by_contra hne
  set q := ‖∫ x in S, cis (h x χ) ∂P‖ with hq
  have hq0 : 0 < q := norm_pos_iff.2 hne
  have hm0 : 0 < |mass χ| := abs_pos.2 h0
  obtain ⟨n, f, h1, h2⟩ := exists_blow χ h0 hK (ε := |mass χ| * q / 4) (by positivity)
  have hA : ZBAdmissible (off (⊤ : Opens ℂ) (gset K n) (isClosed_gset K n)) :=
    N25_3Fin.adm_off _ (interior_gset hK0 n)
  obtain ⟨S', hS', hSS⟩ := hS n
  have hF := (isoPlane hr hh hl)
  have hSm : MeasurableSet S' :=
    sees_le_plane hr hh (O := seedWin ⊤ K n) (by
      show (points (win (points (⊤ : Window) ∩ gset K n))).Nonempty
      rw [win_inter]
      obtain ⟨z, hz⟩ := interior_gset hK0 n
      exact ⟨z, trivial, hz⟩) _ hS'
  have hW : Measurable (ind S') := measurable_const.indicator hSm
  have hW1 : ∀ x, |ind S' x| ≤ 1 := fun x => by
    show |S'.indicator (fun _ => (1 : ℝ)) x| ≤ 1
    by_cases hx : x ∈ S'
    · rw [indicator_of_mem hx, abs_one]
    · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one
  set a : HH := rv (off (⊤ : Opens ℂ) (gset K n) (isClosed_gset K n)) χ with ha
  have h3 : ∫ x, (ind S' x : ℂ) * (cis (h x χ) * cis (hF.L (-a) x)) ∂P =
      ((Real.exp (-(‖-a‖ ^ 2 / 2) - ⟪a, -a⟫) : ℝ) : ℂ) *
        ∫ x, (ind S' x : ℂ) * cis (h x χ) ∂P := by
    have h3 := FarW.ext (b := Background.plane r) hF hh hA hW hW1
      (farW_ind hr hh hl (interior_gset hK0 n) hS' hSm) hχ (neg_mem (rv_mem _ χ))
    have e : extC (Background.plane r).U χ = χ := extC_top χ
    rw [e] at h3
    exact h3
  have h4 : ‖∫ x, (ind S' x : ℂ) * (cis (h x χ) * cis (hF.L (-a) x)) ∂P‖ ≤ 1 := by
    have h5 := norm_integral_le_of_norm_le_const (μ := P) (C := 1)
      (f := fun x => (ind S' x : ℂ) * (cis (h x χ) * cis (hF.L (-a) x))) (ae_of_all _ fun x => by
        rw [norm_mul, norm_mul, norm_cis, norm_cis, mul_one, mul_one, Complex.norm_real]
        exact hW1 x)
    simpa using h5
  have h5 : ∫ x, (ind S' x : ℂ) * cis (h x χ) ∂P = ∫ x in S, cis (h x χ) ∂P := by
    rw [integral_ind hSm, setIntegral_known hSS]
  have h6 : Real.exp (-(‖-a‖ ^ 2 / 2) - ⟪a, -a⟫) * q ≤ 1 := by
    have h7 := h4
    rw [h3] at h7
    have h8 : ∫ x, (ind S' x : ℂ) * cis ((h x) χ) ∂P = ∫ x in S, cis (h x χ) ∂P := h5
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h7
    rw [hq, ← h8]
    exact h7
  rw [norm_neg, inner_neg_right, real_inner_self_eq_norm_sq] at h6
  -- the norm of `a` is large
  have h7 : ⟪a, gd (up f)⟫ = ∫ z, χ z * f.1 z := inner_rv_gd hA χ f
  have h8 : |mass χ| / 2 ≤ ‖a‖ * (|mass χ| * q / 4) := by
    refine h2.trans ?_
    rw [← h7]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  have h9 : 2 ≤ ‖a‖ * q := by
    by_contra hc
    have : ‖a‖ * (|mass χ| * q / 4) = |mass χ| / 4 * (‖a‖ * q) := by ring
    rw [this] at h8
    have := mul_lt_mul_of_pos_left (not_le.1 hc) (by positivity : 0 < |mass χ| / 4)
    linarith
  have h10 : -(‖a‖ ^ 2 / 2) - -‖a‖ ^ 2 = ‖a‖ ^ 2 / 2 := by ring
  rw [h10] at h6
  have h11 := Real.add_one_le_exp (‖a‖ ^ 2 / 2)
  have h12 := mul_le_mul_of_nonneg_right h11 hq0.le
  have hq1 : q ≤ 1 := by
    have h13 := norm_integral_le_of_norm_le_const (μ := P.restrict S) (C := 1)
      (f := fun x => cis (h x χ)) (ae_of_all _ fun x => (norm_cis _).le)
    refine h13.trans ?_
    rw [one_mul, measureReal_restrict_apply_univ]
    exact measureReal_le_one
  have h14 : 2 ≤ ‖a‖ := by nlinarith [norm_nonneg a]
  nlinarith [norm_nonneg a]

/-- **The plane case.** -/
theorem seed_plane (hr : 0 < r) (hh : Measurable h) (hl : P.map h = (Background.plane r).law)
    {K : Set ℂ} (hK : K.Finite) {S : Set Ω}
    (hS : ∀ n, Known P (sees (Background.plane r) h (seedWin ⊤ K n)) S) :
    P S = 0 ∨ P Sᶜ = 0 := by
  have hl' := planeChar_of_law hr hh hl
  rcases K.eq_empty_or_nonempty with rfl | hK0
  · -- the windows are empty
    obtain ⟨S', ⟨D, hD, rfl⟩, hSS⟩ := hS 0
    have hO : points (seedWin ⊤ ∅ 0) = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      rcases gset_cases (interior_subset hz).2 with ⟨u, hu, -⟩ | ⟨h1, -⟩
      · exact hu
      · exact h1 Bornology.isBounded_empty
    have hsub : ∀ g k : Fld (seedWin ⊤ ∅ 0), g = k := fun g k => N25_2.fld_ext fun φ => by
      have h0 : φ = 0 := by
        ext z
        exact image_eq_zero_of_notMem_tsupport fun hz => by
          have : z ∈ points (seedWin ⊤ ∅ 0) := φ.tsupport_subset hz
          rw [hO] at this; exact this
      rw [h0, map_zero, map_zero]
    by_cases h0 : (0 : Fld (seedWin ⊤ ∅ 0)) ∈ D
    · right
      refine measure_mono_null (t := {x | ¬ (x ∈ S ↔ (Background.plane r).gauge.localize
        (seedWin ⊤ ∅ 0) (h x) ∈ D)}) (fun x hx hx' => hx (hx'.2 ?_)) (ae_iff.1 hSS)
      rw [hsub ((Background.plane r).gauge.localize (seedWin ⊤ ∅ 0) (h x)) 0]; exact h0
    · left
      refine measure_mono_null (t := {x | ¬ (x ∈ S ↔ (Background.plane r).gauge.localize
        (seedWin ⊤ ∅ 0) (h x) ∈ D)}) (fun x hx hx' => h0 ?_) (ae_iff.1 hSS)
      have h1 := hx'.1 hx
      rw [← hsub _ (0 : Fld (seedWin ⊤ ∅ 0))]; exact h1
  · refine seed_core (b := Background.plane r) (fdPlane hr hh hl) hK hS fun χ hχ => ?_
    by_cases h0 : mass χ = 0
    · refine Or.inl ⟨pr (mk0 χ h0), pr_mem _, 0, ?_⟩
      have e : (isoPlane hr hh hl').L (pr (mk0 χ h0)) = (plane_memLp hh hl' (mk0 χ h0)).toLp _ :=
        plL_pr hh hl' (mk0 χ h0)
      show ((isoPlane hr hh hl').L (pr (mk0 χ h0)) : Ω → ℝ) =ᵐ[P] _
      rw [e]
      exact (plane_memLp hh hl' (mk0 χ h0)).coeFn_toLp.trans (ae_of_all _ fun x => (sub_zero _).symm)
    · exact Or.inr ⟨seed_mass hr hh hl' hK hK0 hS hχ h0, char_zero_of_mass hl' hχ h0⟩

end IGBlueprint.Lib.N25_1Fin
