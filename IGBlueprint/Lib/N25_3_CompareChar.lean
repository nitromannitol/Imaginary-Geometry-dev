import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PinCharacter
import IGBlueprint.Lib.N25_3_FreeLimit
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N30_2ReadIndependence

/-! 25.3: the event and its local conditional probability weigh characters equally. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem exists_test_of_support {O : Window} (θ : PlaneTest)
    (h : tsupport (θ : ℂ → ℝ) ⊆ points O) :
    ∃ γ : Test O, InteractingSLE.GFF.testIncl O ⊤ γ = θ := by
  refine ⟨⟨(θ : ℂ → ℝ), θ.contDiff, θ.hasCompactSupport, h⟩, ?_⟩
  apply DFunLike.coe_injective
  rw [InteractingSLE.GFF.coe_testIncl (le_top : O ≤ ⊤)]
  rfl

theorem CompareChar {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {F : Ω → Fld ⊤} (hm : Measurable F)
    (hl : P.map F = g.planeLaw ⊤) {A : Ω → Window} (ha : Measurable A)
    {M : Ω → Fld ⊤} (hM : Measurable M) (hs : LocalMean (⟨⊤, 0, g⟩ : Background) P F A M)
    {O : Window} (ho : (points O).Nonempty) {B : Set Window} (hB : MeasurableSet B)
    {q : Ω → ℝ} (hq : Measurable[observed (g.localize O ∘ F)] q)
    (hq1 : ∀ᵐ x ∂P, ‖q x‖ ≤ 1)
    (hqE : q =ᵐ[P] condExp (observed (g.localize O ∘ F)) P ((A ⁻¹' B).indicator (1 : Ω → ℝ)))
    {ψ : PlaneTest} (hp : g.frequencies ψ)
    {ξ : ℕ → TestC0} {k : ℕ → ℕ} {s : ℝ} {Z Y : Ω → ℝ} (hz : Measurable Z)
    (hloc : ∀ n, tsupport (ψ - (ξ n).1) ⊆ points O)
    (hZ : ∀ᵐ x ∂P, Tendsto (fun n => F x (ξ (k n)).1) atTop (𝓝 (Z x)))
    (he : ∀ᵐ x ∂P, x ∈ (A ⁻¹' B) → Z x = Y x)
    (hf : ∀ u : Ω → ℂ, Measurable[observed (g.localize O ∘ F)] u →
      (∀ᵐ x ∂P, ‖u x‖ ≤ 1) →
      (∫ x, u x * IGBlueprint.cis (Z x) ∂P) = (Real.exp (-s / 2) : ℂ) * ∫ x, u x ∂P)
    (hn : ∀ S : Set Ω, MeasurableSet[(readSigma P (fun x => (A x, g.pin (M x))))] S →
      ∀ {θ : PlaneTest}, tsupport θ ⊆ points O → g.frequencies θ → ∀ t : ℝ,
      (∫ x in S ∩ (A ⁻¹' B), IGBlueprint.cis (t * Y x + F x θ) ∂P) =
        (Real.exp (-(t ^ 2 * s) / 2) : ℂ) *
          ∫ x in S ∩ (A ⁻¹' B), IGBlueprint.cis (F x θ) ∂P) :
    (∫ x in (A ⁻¹' B), IGBlueprint.cis (F x ψ) ∂P) =
      ∫ x, (q x : ℂ) * IGBlueprint.cis (F x ψ) ∂P := by
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have hres : Measurable fun x => restrictField O (F x) :=
    (N2_3R.measurable_restrictField (show O ≤ ⊤ from le_top)).comp hm
  have hLm : Measurable (g.localize O ∘ F) := (N25_2Pin.measurable_pin ho hg).comp hres
  have hσ : observed (g.localize O ∘ F) ≤ mΩ := hLm.comap_le
  set E := A ⁻¹' B with hE
  have hEm : MeasurableSet E := ha hB
  have hrec : Measurable fun x => (A x, g.pin (M x)) :=
    ha.prodMk ((N25_2Pin.measurable_pin htop hg).comp hM)
  set θ : ℕ → PlaneTest := fun n => ψ - (ξ (k n)).1 with hθ
  have hmass : ∀ n, IGBlueprint.mass (θ n) = IGBlueprint.mass ψ := by
    intro n
    have h0 : IGBlueprint.mass (ξ (k n)).1 = 0 := (ξ (k n)).2
    rw [N21_2.mass_eq_window, map_sub, ← N21_2.mass_eq_window, ← N21_2.mass_eq_window,
      h0, sub_zero]
  have hθp : ∀ n, g.frequencies (θ n) := fun n => frequencies_of_mass hg (hmass n) hp
  have hθs : ∀ n, tsupport (θ n : ℂ → ℝ) ⊆ points O := fun n => hloc (k n)
  have hev : ∀ φ : PlaneTest, Measurable fun x => F x φ := fun φ =>
    (measurable_distOn_apply φ).comp hm
  set u : ℕ → Ω → ℂ := fun n x => IGBlueprint.cis (F x (θ n)) with hu
  have hum : ∀ n, Measurable[observed (g.localize O ∘ F)] (u n) := by
    intro n
    obtain ⟨γ, hγ⟩ := exists_test_of_support (θ n) (hθs n)
    have hγp : g.frequencies γ := by
      refine frequencies_of_mass hg ?_ (hθp n)
      rw [← hγ, N25_2.mass_testIncl]
    have e : u n = (fun T : Fld O => IGBlueprint.cis (T γ)) ∘ (g.localize O ∘ F) := by
      funext x
      change IGBlueprint.cis (F x (θ n)) = IGBlueprint.cis (g.pin (restrictField O (F x)) γ)
      rw [(PinCharacter hg ho hγp _).1, N25_2.restrictField_eq (le_top : O ≤ ⊤),
        InteractingSLE.GFF.restrictDist_apply, hγ]
    rw [e]
    exact ((continuous_cis'.measurable).comp (measurable_distOn_apply γ)).comp
      (comap_measurable _)
  have hun : ∀ n x, ‖u n x‖ = 1 := fun n x => Complex.norm_exp_ofReal_mul_I _
  have hqC : Measurable[observed (g.localize O ∘ F)] fun x => (q x : ℂ) :=
    Complex.measurable_ofReal.comp hq
  have hqa : Measurable q := hq.mono hσ le_rfl
  have hZc : Measurable fun x => IGBlueprint.cis (Z x) := (continuous_cis'.measurable).comp hz
  have hfix : ∀ n, (∫ x in E, IGBlueprint.cis (F x (θ n) + Z x) ∂P) =
      ∫ x, (q x : ℂ) * IGBlueprint.cis (F x (θ n) + Z x) ∂P := by
    intro n
    have h1 := hn univ (@MeasurableSet.univ Ω (readSigma P (fun x => (A x, g.pin (M x)))))
      (hθs n) (hθp n) 1
    rw [univ_inter] at h1
    have ec : (Real.exp (-((1 : ℝ) ^ 2 * s) / 2) : ℂ) = (Real.exp (-s / 2) : ℂ) := by
      rw [one_pow, one_mul]
    rw [ec] at h1
    have h1' : (∫ x in E, IGBlueprint.cis (F x (θ n) + Z x) ∂P) =
        (Real.exp (-s / 2) : ℂ) * ∫ x in E, u n x ∂P := by
      refine (integral_congr_ae ?_).trans h1
      filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hEm] with x hx hxE
      rw [hx hxE, one_mul, add_comm]
    have h2 := hf (fun x => (q x : ℂ) * u n x)
      (Measurable.mul (m := observed (g.localize O ∘ F)) hqC (hum n)) (by
        filter_upwards [hq1] with x hx
        rw [norm_mul, hun, mul_one, Complex.norm_real]
        exact hx)
    have h3 : (∫ x, (q x : ℂ) * u n x ∂P) = ∫ x in E, u n x ∂P := by
      set B₂ : ℂ →L[ℝ] ℝ →L[ℝ] ℂ :=
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip with hB₂
      have hua : Measurable (u n) := (hum n).mono hσ le_rfl
      have hind : Integrable (E.indicator (1 : Ω → ℝ)) P :=
        (integrable_const (1 : ℝ)).indicator hEm
      have hprod : Integrable (fun x => B₂ (u n x) (E.indicator (1 : Ω → ℝ) x)) P := by
        refine Integrable.mono' hind.norm ?_ (ae_of_all _ fun x => ?_)
        · exact hind.aestronglyMeasurable.smul hua.aestronglyMeasurable
        · change ‖E.indicator (1 : Ω → ℝ) x • u n x‖ ≤ _
          rw [norm_smul, hun, mul_one]
      have hpull : P[fun x => B₂ (u n x) (E.indicator (1 : Ω → ℝ) x)|
            observed (g.localize O ∘ F)] =ᵐ[P]
          fun x => B₂ (u n x) ((P[E.indicator (1 : Ω → ℝ)|observed (g.localize O ∘ F)]) x) :=
        condExp_bilin_of_stronglyMeasurable_left B₂ (hum n).stronglyMeasurable hprod hind
      have h4 : (∫ x, B₂ (u n x) (E.indicator (1 : Ω → ℝ) x) ∂P) =
          ∫ x, (q x : ℂ) * u n x ∂P := by
        rw [← integral_condExp hσ]
        refine integral_congr_ae ?_
        filter_upwards [hpull, hqE] with x a b
        rw [a, ← b]
        change (q x) • u n x = _
        rw [Complex.real_smul]
      rw [← h4, ← integral_indicator hEm]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change E.indicator (1 : Ω → ℝ) x • u n x = E.indicator (u n) x
      by_cases hx : x ∈ E
      · simp [hx]
      · simp [hx]
    rw [h1', ← h3, ← h2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (q x : ℂ) * IGBlueprint.cis (F x (θ n)) * IGBlueprint.cis (Z x) =
      (q x : ℂ) * IGBlueprint.cis (F x (θ n) + Z x)
    rw [cis_add', mul_assoc]
  have hlim : ∀ᵐ x ∂P, Tendsto (fun n => F x (θ n) + Z x) atTop (𝓝 (F x ψ)) := by
    filter_upwards [hZ] with x hx
    have h := ((tendsto_const_nhds (x := F x ψ)).sub hx).add_const (Z x)
    rw [sub_add_cancel] at h
    refine h.congr fun n => ?_
    change F x ψ - F x (ξ (k n)).1 + Z x = F x (ψ - (ξ (k n)).1) + Z x
    rw [map_sub]
  have hmsum : ∀ n, Measurable fun x => F x (θ n) + Z x := fun n => (hev (θ n)).add hz
  have l1 : Tendsto (fun n => ∫ x in E, IGBlueprint.cis (F x (θ n) + Z x) ∂P) atTop
      (𝓝 (∫ x in E, IGBlueprint.cis (F x ψ) ∂P)) :=
    tendsto_integral_cis hmsum (ae_restrict_of_ae hlim)
  have l2 : Tendsto (fun n => ∫ x, (q x : ℂ) * IGBlueprint.cis (F x (θ n) + Z x) ∂P) atTop
      (𝓝 (∫ x, (q x : ℂ) * IGBlueprint.cis (F x ψ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
      (integrable_const _) (fun n => ?_) ?_
    · exact ((Complex.measurable_ofReal.comp hqa).mul
        ((continuous_cis'.measurable).comp (hmsum n))).aestronglyMeasurable
    · filter_upwards [hq1] with x hx
      rw [norm_mul, show ‖IGBlueprint.cis (F x (θ n) + Z x)‖ = 1 from
        Complex.norm_exp_ofReal_mul_I _, mul_one, Complex.norm_real]
      exact hx
    · filter_upwards [hlim] with x hx
      exact ((continuous_cis'.tendsto _).comp hx).const_mul _
  exact tendsto_nhds_unique (l1.congr hfix) l2

end IGBlueprint.Lib.N25_3
