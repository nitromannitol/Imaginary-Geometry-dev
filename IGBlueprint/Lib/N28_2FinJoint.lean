import IGBlueprint.Lib.N25_2Harm
import IGBlueprint.Lib.N28_2FinAC
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N9_4FinJnt
import IGBlueprint.S27CommonData
import IGBlueprint.Lib.N25_6FinCollar

/-!
# Node 28.2: samples over a larger space, small sheets, restriction of the field of a sheet
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint N25_2

/-! ### Samples over a larger space -/

section Pull

variable {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W] {P : Measure Ω} {J : Measure W}
  {X : W → Ω}

theorem hasLawOn_comp {E : Type} [MeasurableSpace E] {F : Ω → E} {μ : Measure E}
    (hX : Measurable X) (hJ : J.map X = P) (h : HasLawOn P F μ) :
    HasLawOn J (fun w => F (X w)) μ := by
  subst hJ
  have h1 := h.1.comp_measurable hX
  exact ⟨h1, by rw [← h.2, AEMeasurable.map_map_of_aemeasurable h.1 hX.aemeasurable]; rfl⟩

theorem raySample_comp {b : Background} {p : Seed} {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hX : Measurable X) (hJ : J.map X = P) (hs : RaySample b p P z θ h γ) :
    RaySample b p J z θ (fun w => h (X w)) (fun w => γ (X w)) := by
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨h1, by subst hJ; exact h2.comp_measurable hX, ?_⟩
  by_cases hU : b.U = ⊤
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ h3 : ∃ e : Ω → PlaneRay, _)
    refine (ite_eq_left hU).mpr ⟨fun w => e (X w), hasLawOn_comp hX hJ he, ?_⟩
    subst hJ
    exact ae_of_ae_map hX.aemeasurable hal
  · have h3' := (ite_eq_right hU ▸ h3 : HasLawOn P _ _)
    exact (ite_eq_right hU).mpr (hasLawOn_comp hX hJ h3')

theorem onSheet_comp {k : ℝ} {b : Background} {p : Seed} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    {O : Window} {l : Sheet} (hX : Measurable X) (hJ : J.map X = P)
    (hs : OnSheet P k b p θ h γ O l) :
    OnSheet J k b p θ (fun w => h (X w)) (fun w => γ (X w)) O l :=
  ⟨hs.1, hs.2.1, hs.2.2.1, hasLawOn_comp hX hJ hs.2.2.2.1, raySample_comp hX hJ hs.2.2.2.2.1,
    hs.2.2.2.2.2⟩

theorem ordinaryFamily_comp {b : Background} {k : ℝ} {z : ℕ → ℂ} {θ : ℕ → ℝ} {h : Ω → Fld b.U}
    {γ : Ω → ℕ → Ray} [IsProbabilityMeasure J] (hX : Measurable X) (hJ : J.map X = P)
    (hh : Measurable h) (hγ : Measurable γ) (hs : OrdinaryFamily b k P z θ h γ) :
    OrdinaryFamily b k J z θ (fun w => h (X w)) (fun w => γ (X w)) := by
  obtain ⟨h0, h1, -, h3, h4, K, h5, h6⟩ := hs
  refine ⟨h0, h1, inferInstance, hasLawOn_comp hX hJ h3, fun i => raySample_comp hX hJ (h4 i), K, ?_, ?_⟩
  · subst hJ
    exact (N9_4Fin.given_map hX hh hγ).1 h5
  · have e : J.map (fun w => h (X w)) = P.map h := by
      subst hJ; rw [Measure.map_map hh hX]; rfl
    rw [e]; exact h6

end Pull

/-! ### Restriction of the field of a sheet -/

theorem continuousOn_insertion {l : Sheet} {O : Window} (hl : l.over O) (p : Seed) :
    ContinuousOn (l.insertion p) (points O) := continuousOn_of_harmonic (harmonic_insertion hl p)

theorem over_mono {l : Sheet} {B O : Window} (hB : B ≤ O) (hl : l.over O) : l.over B :=
  ⟨hl.1.mono hB, fun w hw => hl.2 w (hB hw)⟩

theorem restrict_field {l : Sheet} {B O U : Window} (hB : B ≤ O) (hO : O ≤ U) (hl : l.over O)
    (p : Seed) (h : Fld U) : restrictField B (l.field O p h) = l.field B p h := by
  have hf : LocallyIntegrableOn (l.insertion p) (points O) :=
    (continuousOn_insertion hl p).locallyIntegrableOn O.isOpen.measurableSet
  refine N25_2.fld_ext fun φ => ?_
  rw [restrictField_eq hB]
  show restrictField O h (InteractingSLE.GFF.testIncl B O φ) +
      regular O (l.insertion p) (InteractingSLE.GFF.testIncl B O φ) =
    restrictField B h φ + regular B (l.insertion p) φ
  rw [regular_apply hf, regular_apply (hf.mono_set hB), restrictField_eq hO,
    restrictField_eq (hB.trans hO)]
  simp only [InteractingSLE.GFF.restrictDist_apply]
  have e : InteractingSLE.GFF.testIncl O U (InteractingSLE.GFF.testIncl B O φ) =
      InteractingSLE.GFF.testIncl B U φ := by
    ext w
    rw [InteractingSLE.GFF.coe_testIncl hO, InteractingSLE.GFF.coe_testIncl hB,
      InteractingSLE.GFF.coe_testIncl (hB.trans hO)]
  rw [e, InteractingSLE.GFF.coe_testIncl hB]

theorem restrict_restrict {B O U : Window} (hB : B ≤ O) (hO : O ≤ U) (h : Fld U) :
    restrictField B (restrictField O h) = restrictField B h := by
  rw [restrictField_eq hB, restrictField_eq hO, restrictField_eq (hB.trans hO)]
  exact restrictDist_restrictDist hB hO h

theorem flow_field {k : ℝ} (hk : 0 < k) (l : Sheet) (O : Window) {U : Window} (h : Fld U) :
    l.field O (.flow k 0 0) h = restrictField O h := by
  have e : l.insertion (.flow k 0 0) = fun _ => 0 := by
    funext w
    show -(Seed.flow k 0 0).A * (l.log w).im - 0 * (l.log w).re = 0
    rw [N25_6Fin.flow_A hk]; ring
  unfold Sheet.field
  rw [e, regular_zero, add_zero]

/-! ### Small sheets -/

/-- The logarithm of `w - z` on a disc around `q` which does not contain `z`. -/
def discSheet (z q : ℂ) (N : ℤ) : Sheet :=
  ⟨z, fun w => Complex.log (q - z) + Complex.log ((w - z) / (q - z)) + fullTurn * N * Complex.I⟩

theorem discSheet_over {z q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hz : z ∉ Metric.ball q ρ) (N : ℤ) :
    (discSheet z q N).over (ballWin q ρ) := by
  have h1 : q - z ≠ 0 := fun h => hz (by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, h, norm_zero]; exact hρ)
  have h2 : ∀ w ∈ points (ballWin q ρ), (w - z) / (q - z) ∈ Complex.slitPlane := by
    intro w hw
    have hw' : w ∈ Metric.ball q ρ := by
      rw [ballWin, N25_2.points_ballWin] at hw; exact hw
    left
    have e : (w - z) / (q - z) = 1 + (w - q) / (q - z) := by field_simp; ring
    have h3 : ‖(w - q) / (q - z)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 h1)]
      rw [Metric.mem_ball, dist_eq_norm] at hw' hz
      rw [norm_sub_rev q z]
      linarith
    have h4 := (abs_le.1 (Complex.abs_re_le_norm ((w - q) / (q - z)))).1
    rw [e, Complex.add_re, Complex.one_re]
    linarith
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · refine DifferentiableAt.differentiableWithinAt ?_
    show DifferentiableAt ℂ (fun w => Complex.log (q - z) + Complex.log ((w - z) / (q - z)) +
      fullTurn * N * Complex.I) w
    refine DifferentiableAt.add_const _ (DifferentiableAt.const_add _ ?_)
    exact ((differentiableAt_id.sub_const z).div_const _).clog (h2 w hw)
  · show Complex.exp (Complex.log (q - z) + Complex.log ((w - z) / (q - z)) +
      fullTurn * N * Complex.I) = w - z
    have e1 : Complex.exp ((fullTurn : ℂ) * N * Complex.I) = 1 := by
      have : (fullTurn : ℂ) * N * Complex.I = N * (2 * π * Complex.I) := by
        unfold fullTurn; push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [Complex.exp_add, Complex.exp_add, e1, mul_one, Complex.exp_log h1,
      Complex.exp_log (Complex.slitPlane_ne_zero (h2 w hw))]
    field_simp

/-- One of the small sheets carries a given mark. -/
theorem exists_marked {U : Window} {γ : Ray} {z q : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hz : z ∉ Metric.ball q ρ) (h : Fine (around U z) γ) {t : ℝ} (ht : t ∈ N25_6Fin.Alive (around U z) γ)
    (hq : Ray.atPoint U z γ t ∈ points (ballWin q ρ)) (j : ℤ) :
    ∃ N, (discSheet z q N).marked U γ t j := by
  set lp := Ray.logPath (around U z) γ t with hlp
  have h1 := (discSheet_over hρ hz 0).2 _ hq
  have h2 : Complex.exp (deck j lp) = Ray.atPoint U z γ t - z := by
    rw [N29_1.exp_deck, hlp, h.walks.exp_logPath ht (h.ne_zero ht)]
    show _ = N25_6Fin.posAt (around U z) γ t + z - z
    ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h2.trans h1.symm)
  refine ⟨n, ?_⟩
  show (discSheet z q n).log (Ray.atPoint U z γ t) = deck j lp
  rw [hn]
  show Complex.log (q - z) + Complex.log ((_ - z) / (q - z)) + fullTurn * n * Complex.I =
    Complex.log (q - z) + Complex.log ((_ - z) / (q - z)) + fullTurn * (0 : ℤ) * Complex.I + _
  unfold fullTurn
  push_cast
  ring

end IGBlueprint.Lib.N28_2Fin
