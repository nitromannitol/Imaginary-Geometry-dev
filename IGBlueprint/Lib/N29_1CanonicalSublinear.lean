import IGBlueprint.Lib.N29_1DyadicIterate
import IGBlueprint.Lib.N29_1DriverDrift
import IGBlueprint.Lib.N29_1Sublinear
import IGBlueprint.Lib.N29_2CanonicalSandwich

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- A measurable canonical ray has the stationary whole-plane marginal. -/
theorem map_planeVersion {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) : (wpField p.r).map F = p.rayLaw := by
  have h := N24_5.map_fst_entrance hp
  rw [entrance_eq_map hp hF] at h
  have hm : Measurable (fun y : WPField p.r => (F y,y)) := hF.1.prodMk measurable_id
  rw [Measure.map_map measurable_fst hm] at h
  exact h

/-- The centered raw driver of any canonical field version is sublinear in probability
under its whole-plane marginal. -/
theorem canonical_driver_sublinear {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) {c : ℝ} (hc : 0 < c) :
    SublinearInProbability (wpField p.r) (fun n y => (F y).U (n*c)-(F y).U 0-driverDrift p*(n*c)) := by
  intro ε hε
  refine (plane_driver_sublinear hp hc hε).congr ?_
  intro n
  rw [← map_planeVersion hp hF]
  have hU (s : ℝ) : Measurable fun e : PlaneRay => e.U s :=
    (measurable_pi_apply _).comp N21_3.measurable_planeU
  let E : Set PlaneRay := {e | ε*n ≤ |e.U (n*c)-e.U 0-driverDrift p*(n*c)|}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (((hU (n*c)).sub (hU 0)).sub_const _))
  exact Measure.map_apply hF.1 hE

/-- The relative integer normalizations have sublinear error because the two
real drivers have the same linear drift and the canonical height readings
are finite stationary observations. -/
theorem canonical_sublinear_covariance {p : Seed} (hp : p.good) (d : ℝ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (J : WPField p.r → ℤ) (hJ : Measurable J) (L : WPField p.r → ℝ → ℂ)
    (hgen : ∀ᵐ y ∂wpField p.r, (F y).generated ∧ ∀ t, (F y).η t ≠ 0)
    (hline : ∀ y, (F y).generated → (∀ t, (F y).η t ≠ 0) → L y = deck (J y) ∘ (F y).tipLog) :
    let G := fun y => deck (angleOffset p d y) ∘ L (y.raise d)
    ∃ R : ℕ → WPField p.r → ℤ, (∀ n, Measurable (R n)) ∧
      (∀ n : ℕ, ∀ᵐ y ∂wpField p.r, ∃ w : ℂ, ∃ a b : ℤ, R n y = a-b ∧
        (∀ t, L ((dyadicField p)^[n] y) t = deck a (L y (t+n*Real.log 2)+w)) ∧
        (∀ t, G ((dyadicField p)^[n] y) t = deck b (G y (t+n*Real.log 2)+w))) ∧
      SublinearInProbability (wpField p.r) (fun n y => (R n y : ℝ)) := by
  intro G
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  let T := dyadicField p
  let S := fun y : WPField p.r => y.raise d
  let A := J
  let B := fun y : WPField p.r => J (S y)+angleOffset p d y
  let a := fun (n : ℕ) y => rawTurn (F y) (n*c)+A ((T^[n]) y)-A y
  let b := fun (n : ℕ) y => rawTurn (F (S y)) (n*c)+B ((T^[n]) y)-B y
  let R := fun (n : ℕ) y => a n y-b n y
  have hr := N21_2.seed_r_pos hp
  have hwp : IsWPField (wpField p.r) := Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hp).exists
  haveI := hwp.1
  have hT : MeasurePreserving T (wpField p.r) (wpField p.r) :=
    ⟨N24_5.measurable_inChart_scale hr two_ne_zero _,wpField_map_dyadic hp hInv⟩
  have hS : MeasurePreserving S (wpField p.r) (wpField p.r) :=
    ⟨measurable_modField_raise hr d,wpField_map_raise hp d⟩
  have hB : Measurable B := (hJ.comp hS.measurable).add (measurable_angleOffset hp d)
  refine ⟨R,fun n => ?_,fun n => ?_,?_⟩
  · exact (((measurable_rawTurn hF.1 _).add (hJ.comp (hT.iterate n).measurable)).sub hJ).sub
      (((measurable_rawTurn (hF.1.comp hS.measurable) _).add (hB.comp (hT.iterate n).measurable)).sub hB)
  · have hgenT : ∀ᵐ y ∂wpField p.r, (F ((T^[n]) y)).generated ∧ ∀ t, (F ((T^[n]) y)).η t ≠ 0 := by
      apply ae_of_ae_map (hT.iterate n).measurable.aemeasurable (p := fun y => (F y).generated ∧ ∀ t, (F y).η t ≠ 0)
      rwa [(hT.iterate n).map_eq]
    have hgenS : ∀ᵐ y ∂wpField p.r, (F (S y)).generated ∧ ∀ t, (F (S y)).η t ≠ 0 := by
      apply ae_of_ae_map hS.measurable.aemeasurable (p := fun y => (F y).generated ∧ ∀ t, (F y).η t ≠ 0)
      rwa [hS.map_eq]
    have hgenST : ∀ᵐ y ∂wpField p.r, (F (S ((T^[n]) y))).generated ∧ ∀ t, (F (S ((T^[n]) y))).η t ≠ 0 := by
      apply ae_of_ae_map (hT.iterate n).measurable.aemeasurable (p := fun y => (F (S y)).generated ∧ ∀ t, (F (S y)).η t ≠ 0)
      rwa [(hT.iterate n).map_eq]
    have hiterS : ∀ᵐ y ∂wpField p.r, F ((T^[n]) (S y)) = (F (S y)).viewedAt (n*c) := by
      apply ae_of_ae_map hS.measurable.aemeasurable (p := fun y => F ((T^[n]) y) = (F y).viewedAt (n*c))
      rw [hS.map_eq]
      exact ae_planeVersion_iterate hp hF hInv n
    filter_upwards [hgen,hgenT,hgenS,hgenST,ae_planeVersion_iterate hp hF hInv n,hiterS]
      with y he he' hf hf' hdy hdyS
    have heq : F (S ((T^[n]) y)) = (F (S y)).viewedAt (n*c) := by
      change F (((dyadicField p)^[n] y).raise d) = _
      rw [← dyadic_iterate_raise hp d n y]
      exact hdyS
    have htip := (rawTurn_eq he.1 (n*c)).2
    have htipS := (rawTurn_eq hf.1 (n*c)).2
    refine ⟨-(n*c : ℝ),a n y,b n y,rfl,fun t => ?_,fun t => ?_⟩
    · rw [hline _ he'.1 he'.2,hline _ he.1 he.2]
      simp only [Function.comp_apply]
      rw [show F (T^[n] y) = (F y).viewedAt (n*c) from hdy,htip]
      dsimp [a,A]
      unfold deck
      push_cast
      ring
    · have h1 := hline _ hf'.1 hf'.2
      have h2 := hline _ hf.1 hf.2
      dsimp [G]
      rw [h1,h2]
      simp only [Function.comp_apply,heq,htipS]
      dsimp [b,B,S]
      unfold deck
      push_cast
      ring
  · have hX := canonical_driver_sublinear hp hF hc
    have hXS : SublinearInProbability (wpField p.r)
        (fun n y => (F (S y)).U (n*c)-(F (S y)).U 0-driverDrift p*(n*c)) := by
      intro ε hε
      refine (hX ε hε).congr ?_
      intro n
      have hU (s : ℝ) := (measurable_pi_apply s).comp (N21_3.measurable_planeU.comp hF.1)
      have hE : MeasurableSet {y | ε*n ≤ |(F y).U (n*c)-(F y).U 0-driverDrift p*(n*c)|} :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp (((hU _).sub (hU 0)).sub_const _))
      exact (hS.measure_preimage hE.nullMeasurableSet).symm
    have hAreal : Measurable fun y => (A y : ℝ) := (measurable_of_countable _).comp hJ
    have hBreal : Measurable fun y => (B y : ℝ) := (measurable_of_countable _).comp hB
    have hΔA := (SublinearInProbability.stationary hT hAreal).sub (SublinearInProbability.fixed hAreal)
    have hΔB := (SublinearInProbability.stationary hT hBreal).sub (SublinearInProbability.fixed hBreal)
    have hfrac : SublinearInProbability (wpField p.r) (fun n y => fracTurn ((F y).U (n*c))) :=
      SublinearInProbability.bounded (M := π) (fun _ => Eventually.of_forall fun _ => Complex.abs_arg_le_pi _)
    have hfracS : SublinearInProbability (wpField p.r) (fun n y => fracTurn ((F (S y)).U (n*c))) :=
      SublinearInProbability.bounded (M := π) (fun _ => Eventually.of_forall fun _ => Complex.abs_arg_le_pi _)
    have hU₀ : Measurable fun y => (F y).U 0 := (measurable_pi_apply 0).comp (N21_3.measurable_planeU.comp hF.1)
    have hu := SublinearInProbability.fixed (P := wpField p.r) hU₀
    have hv := SublinearInProbability.fixed (P := wpField p.r) (hU₀.comp hS.measurable)
    have hraw := (((((hfrac.sub hfracS).sub hX).add hXS).sub hu).add hv).const_mul fullTurn⁻¹
    have hraw' : SublinearInProbability (wpField p.r)
        (fun n y => ((rawTurn (F y) (n*c)-rawTurn (F (S y)) (n*c) : ℤ) : ℝ)) := by
      apply hraw.congr
      intro n
      have hgenS : ∀ᵐ y ∂wpField p.r, (F (S y)).generated ∧ ∀ t, (F (S y)).η t ≠ 0 := by
        apply ae_of_ae_map hS.measurable.aemeasurable (p := fun y => (F y).generated ∧ ∀ t, (F y).η t ≠ 0)
        rwa [hS.map_eq]
      filter_upwards [hgen,hgenS] with y he hf
      have h1 := (rawTurn_eq he.1 (n*c)).1
      have h2 := (rawTurn_eq hf.1 (n*c)).1
      simp only [Function.comp_apply,Int.cast_sub]
      field_simp [show fullTurn ≠ 0 by unfold fullTurn; positivity]
      linear_combination h1-h2
    refine ((hraw'.add hΔA).sub hΔB).congr ?_
    intro n
    exact Eventually.of_forall fun y => by dsimp [R,a,b]; push_cast; ring

end IGBlueprint.Lib.N29_1
