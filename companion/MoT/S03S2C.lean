import MoT.S03S2B

/-!
# 3.S2, part C: the local class is stable under charts

`conf_core`: a zero boundary field on a bounded window, read in a chart `ψ : B → D`, is a zero boundary field on `B` plus a
harmonic function (Markov property for `ψ(B) ⊆ D`, then conformal invariance). `domGFF_chg`: the interior class.
`domMixed_chg`: the class at a free edge, for charts which are symmetric under `z ↦ z̄`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03S2
open MoT.Anc

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B D V : Window}

/-- Markov property of the zero boundary field, for an open subset. -/
theorem markov_core (hD : Bornology.IsBounded (points D)) (hV : V ≤ D) {Z : Ω → Fld D} (hZ : GFF P Z fun _ => 0) :
    ∃ (Z' : Ω → Fld V) (g : Ω → ℂ → ℝ), GFF P Z' (fun _ => 0) ∧ (∀ ω, ContinuousOn (g ω) (points V)) ∧
      ∀ᵐ ω ∂P, restrictField V (Z ω) = Z' ω + regular V (g ω) := by
  obtain ⟨hP, hz⟩ := gff_iff_zb.1 hZ
  obtain ⟨G, -, hG⟩ := InteractingSLE.GFF.exists_markovMap hV (LQGMetric.zbAdmissible_of_isBounded hD)
  have H := hG hz
  let p : Ω → (ℂ → ℝ) → Prop := fun ω g => InnerProductSpace.HarmonicOnNhd g (V : Set ℂ) ∧
    ∀ φ : Test V, InteractingSLE.GFF.restrictDist V (Z ω - G (Z ω)) φ = ∫ x, g x * φ x
  refine ⟨fun ω => InteractingSLE.GFF.restrictDist V (G (Z ω)), fun ω => if h : ∃ g, p ω g then h.choose else fun _ => 0,
    gff_iff_zb.2 ⟨hP, H.isZeroBoundaryGFF⟩, fun ω => ?_, ?_⟩
  · by_cases h : ∃ g, p ω g
    · simp only [h, ↓reduceDIte]
      exact fun z hz => (h.choose_spec.1 z hz).1.continuousAt.continuousWithinAt
    · simp only [h, ↓reduceDIte]
      exact continuousOn_const
  · filter_upwards [H.ae_harmonic] with ω h
    have h' : ∃ g, p ω g := h
    simp only [h', ↓reduceDIte]
    rw [← S03F2.eq_regular h'.choose_spec.2, ← Lib.N25_2.restrictField_eq hV, ← Lib.N25_2.restrictField_eq hV,
      ← rest_add hV, add_sub_cancel]

theorem comp_zb {ψ : ℂ → ℂ} (hψ : Conf ψ B V) (hs : ψ '' points B = points V) {Z : Ω → Fld V} (hZ : GFF P Z fun _ => 0) :
    GFF P (fun ω => S03F1.comp B ψ (Z ω)) fun _ => 0 := by
  obtain ⟨hP, hz⟩ := gff_iff_zb.1 hZ
  have hb : SupercriticalConformalCovariance.IsConformalBijection ψ (B : Set ℂ) (V : Set ℂ) :=
    ⟨hψ.diff, by have := hψ.inj.bijOn_image; rwa [hs] at this⟩
  refine gff_iff_zb.2 ⟨hP, ?_⟩
  have h1 := SupercriticalConformalCovariance.ZBConformal.isZeroBoundaryGFF_distPullback hb hz
  convert h1 using 2 with ω
  refine fext fun φ => ?_
  have hp : Lib.N21_2Fin.IsPush ψ B φ (SupercriticalConformalCovariance.confPushTest hb φ) := by
    have hi : ∀ w ∈ points B, Function.invFunOn ψ (points B) (ψ w) = w := fun w hw => hψ.inj.leftInvOn_invFunOn hw
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · exact S03F1.test_off (U := V) _ fun h => hy (by rw [hs]; exact h)
    · have hd : deriv (Function.invFunOn ψ (points B)) (ψ z) = (deriv ψ z)⁻¹ := by
        have hh := SmallGammaGeodesics.CC.hasDerivAt_leftInv B.isOpen hψ.diff hψ.inj hi ⟨z, hz, rfl⟩
        rw [hi z hz] at hh
        exact hh.deriv
      change (points V).indicator (fun w => ‖deriv (Function.invFunOn ψ (points B)) w‖ ^ 2 *
        φ (Function.invFunOn ψ (points B) w)) (ψ z) * ‖deriv ψ z‖ ^ 2 = φ z
      rw [indicator_of_mem (hψ.maps hz), hd, hi z hz, norm_inv]
      field_simp [norm_ne_zero_iff.2 (hψ.deriv_ne hz)]
  unfold S03F1.comp
  rw [hp.apply hψ.diff hψ.inj hψ.maps continuousOn_const]
  simp [SupercriticalConformalCovariance.ZBConformal.distPullback_apply]

theorem conf_core (hD : Bornology.IsBounded (points D)) {ψ : ℂ → ℂ} (hψ : Conf ψ B D) {Z : Ω → Fld D}
    (hZ : GFF P Z fun _ => 0) :
    ∃ (Z' : Ω → Fld B) (g : Ω → ℂ → ℝ), GFF P Z' (fun _ => 0) ∧ (∀ ω, ContinuousOn (g ω) (points B)) ∧
      ∀ᵐ ω ∂P, S03F1.comp B ψ (Z ω) = Z' ω + regular B (g ω) := by
  let W : Window := ⟨ψ '' points B, SmallGammaGeodesics.CC.isOpen_image_conf B.isOpen hψ.diff hψ.inj⟩
  have hW : W ≤ D := image_subset_iff.2 hψ.maps
  have hψ' : Conf ψ B W := ⟨hψ.diff, hψ.inj, mapsTo_image _ _⟩
  obtain ⟨Z₁, g, h1, h2, h3⟩ := markov_core hD hW hZ
  refine ⟨fun ω => S03F1.comp B ψ (Z₁ ω), fun ω z => g ω (ψ z), comp_zb hψ' rfl h1,
    fun ω => (h2 ω).comp hψ.diff.continuousOn (mapsTo_image _ _), ?_⟩
  filter_upwards [h3] with ω h
  rw [← comp_rest hψ' hW, h, comp_add hψ' _ (h2 ω)]

theorem domGFF_chg (γ : ℝ) (hD : Bornology.IsBounded (points D)) {ψ : ℂ → ℂ} (hψ : Conf ψ B D) {μ : Measure (Fld D)}
    (H : DomGFF D μ) : DomGFF B (μ.map (chg γ B ψ)) := by
  obtain ⟨Ω, _, P, Z, u, h1, h2, h3, h4⟩ := H
  obtain ⟨Z', g, k1, k2, k3⟩ := conf_core hD hψ h1
  have hm := measurable_chg γ hψ
  have hc := hψ.corr_cont γ
  have hu : ∀ ω, ContinuousOn (fun z => u ω (ψ z)) (points B) := fun ω => (h2 ω).comp hψ.diff.continuousOn hψ.maps
  have he : (fun ω => chg γ B ψ (Z ω + regular D (u ω))) =ᵐ[P]
      fun ω => Z' ω + regular B fun z => g ω z + (corr γ ψ z + u ω (ψ z)) := by
    filter_upwards [k3] with ω h
    rw [chg_add γ hψ _ (h2 ω), chg_eq γ hψ, h, reg_add3 (loc_cont (k2 ω)) (loc_cont hc) (loc_cont (hu ω)), add_assoc, add_assoc]
  refine ⟨Ω, _, P, Z', fun ω z => g ω z + (corr γ ψ z + u ω (ψ z)), k1, fun ω => (k2 ω).add (hc.add (hu ω)), (hm.comp_aemeasurable h3).congr he, ?_⟩
  rw [← Measure.map_congr he]
  have := h4.map hm
  rwa [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h3] at this

/-! ## The even part -/

theorem ball_star {x r : ℝ} : MapsTo star (points (ballW x r)) (points (ballW x r)) := fun z hz => by
  change star z ∈ Metric.ball (x : ℂ) r
  have h' : z ∈ Metric.ball (x : ℂ) r := hz
  rw [mem_ball_iff_norm] at h' ⊢
  have e : star z - (x : ℂ) = star (z - x) := by simp
  rwa [e, norm_star]

theorem half_le (x r : ℝ) : halfBallW x r ≤ ballW x r := inf_le_left

theorem evenTest_app {U V : Window} (hU : MapsTo star (points U) (points U)) (hVU : V ≤ U) (φ : Test V) (z : ℂ) :
    S03F1.evenTest U φ z = (√2)⁻¹ * (φ z + φ (star z)) := by
  show (√2)⁻¹ * (asTest U φ z + asTest U (fun z => φ (star z)) z) = _
  rw [S03F1.asTest_apply hVU, S03F1.exists_flip hU hVU]

theorem even_add {U V : Window} (hU : MapsTo star (points U) (points U)) (hVU : V ≤ U) (a b : Fld U) :
    S03F1.evenFld V (a + b) = S03F1.evenFld V a + S03F1.evenFld V b :=
  fext fun φ => by
    rw [add_app, S03F1.evenFld_eval hU hVU, S03F1.evenFld_eval hU hVU, S03F1.evenFld_eval hU hVU, add_app]

/-- The even part of a function. -/
def evenFn (g : ℂ → ℝ) (z : ℂ) : ℝ := (√2)⁻¹ * (g z + g (star z))

theorem evenFn_cont {A : Set ℂ} (hA : MapsTo star A A) {g : ℂ → ℝ} (hg : ContinuousOn g A) : ContinuousOn (evenFn g) A :=
  continuousOn_const.mul (hg.add (hg.comp continuous_star.continuousOn hA))

theorem even_reg {U V : Window} (hU : MapsTo star (points U) (points U)) (hVU : V ≤ U) {g : ℂ → ℝ}
    (hg : ContinuousOn g (points U)) : S03F1.evenFld V (regular U g) = regular V (evenFn g) := by
  refine fext fun φ => ?_
  have hg' : ContinuousOn (fun z => g (star z)) (points U) := hg.comp continuous_star.continuousOn hU
  have h1 := int_test (loc_cont hg) (asTest U φ)
  have h2 := int_test (loc_cont hg') (asTest U φ)
  simp only [S03F1.asTest_apply hVU] at h1 h2
  have h3 : Integrable fun z => g z * φ (star z) := by
    have h4 := S03F1.measurePreserving_star.integrable_comp_of_integrable h2
    simpa [Function.comp_def] using h4
  rw [S03F1.evenFld_eval hU hVU, reg_apply (loc_cont hg), reg_apply (loc_cont ((evenFn_cont hU hg).mono hVU))]
  simp only [evenTest_app hU hVU, evenFn]
  have e1 : ∀ z, g z * ((√2)⁻¹ * (φ z + φ (star z))) = (√2)⁻¹ * (g z * φ z) + (√2)⁻¹ * (g z * φ (star z)) := fun z => by ring
  have e2 : ∀ z, (√2)⁻¹ * (g z + g (star z)) * φ z = (√2)⁻¹ * (g z * φ z) + (√2)⁻¹ * (g (star z) * φ z) := fun z => by ring
  simp only [e1, e2]
  rw [integral_add (h1.const_mul _) (h3.const_mul _), integral_add (h1.const_mul _) (h2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  congr 2
  have := S03F1.integral_star fun z => g (star z) * φ z
  simpa using this

/-- A symmetric chart commutes with the even part. -/
theorem even_comp {x r y s : ℝ} {Ψ : ℂ → ℂ} (h : Conf Ψ (ballW y s) (ballW x r))
    (h' : Conf Ψ (halfBallW y s) (halfBallW x r)) (hs : ∀ z ∈ Metric.ball (y : ℂ) s, Ψ (star z) = star (Ψ z))
    (Z : Fld (ballW x r)) :
    S03F1.comp (halfBallW y s) Ψ (S03F1.evenFld (halfBallW x r) Z) =
      S03F1.evenFld (halfBallW y s) (S03F1.comp (ballW y s) Ψ Z) := by
  refine fext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push h'.diff h'.inj h'.maps φ
  have hder : ∀ z ∈ points (ballW y s), ‖deriv Ψ (star z)‖ = ‖deriv Ψ z‖ := fun z hz => by
    have h1 := (h.diff.differentiableAt ((ballW y s).isOpen.mem_nhds hz)).hasDerivAt.conj_conj
    have h2 : HasDerivAt Ψ (star (deriv Ψ z)) (star z) := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(ballW y s).isOpen.mem_nhds (ball_star hz)] with w hw
      have h3 := hs (star w) (ball_star hw)
      rw [star_star] at h3
      exact h3
    rw [h2.deriv, norm_star]
  have key : ∀ z ∈ points (ballW y s), ψ (Ψ z) * ‖deriv Ψ z‖ ^ 2 = φ z := fun z hz => by
    by_cases hz' : z ∈ points (halfBallW y s)
    · exact hψ.val z hz'
    · rw [hψ.off _ (by
        rintro ⟨w, hw, he⟩
        exact hz' (h.inj (half_le _ _ hw) hz he ▸ hw)), S03F1.test_off φ hz', zero_mul]
  have hp : Lib.N21_2Fin.IsPush Ψ (ballW y s) (S03F1.evenTest (ballW y s) φ) (S03F1.evenTest (ballW x r) ψ) := by
    refine ⟨fun w hw => ?_, fun z hz => ?_⟩
    · rw [evenTest_app ball_star (half_le _ _)]
      have h1 : ψ w = 0 := hψ.off _ fun ⟨z, hz, he⟩ => hw ⟨z, half_le _ _ hz, he⟩
      have h2 : ψ (star w) = 0 := hψ.off _ fun ⟨z, hz, he⟩ =>
        hw ⟨star z, ball_star (half_le _ _ hz), by rw [hs z (half_le _ _ hz), he, star_star]⟩
      rw [h1, h2]; simp
    · rw [evenTest_app ball_star (half_le _ _), evenTest_app ball_star (half_le _ _), ← key z hz, ← key _ (ball_star hz),
        hder z hz, hs z hz]
      ring
  unfold S03F1.comp
  rw [hψ.apply h'.diff h'.inj h'.maps continuousOn_const, S03F1.evenFld_eval ball_star (half_le _ _),
    S03F1.evenFld_eval ball_star (half_le _ _), hp.apply h.diff h.inj h.maps continuousOn_const]
  simp

theorem domMixed_chg (γ : ℝ) {x r y s : ℝ} {Ψ : ℂ → ℂ} (h : Conf Ψ (ballW y s) (ballW x r))
    (h' : MapsTo Ψ (Metric.ball (y : ℂ) s ∩ {z | 0 ≤ z.im}) (Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im}))
    (h'' : MapsTo Ψ (points (halfBallW y s)) (points (halfBallW x r)))
    (hs : ∀ z ∈ Metric.ball (y : ℂ) s, Ψ (star z) = star (Ψ z)) {μ : Measure (Fld (halfBallW x r))} (H : DomMixed x r μ) :
    DomMixed y s (μ.map (chg γ (halfBallW y s) Ψ)) := by
  obtain ⟨Ω, _, P, Z, u, h1, h2, h3, h4⟩ := H
  have hc : Conf Ψ (halfBallW y s) (halfBallW x r) :=
    ⟨h.diff.mono (half_le _ _), h.inj.mono (half_le _ _), h''⟩
  obtain ⟨Z', g, k1, k2, k3⟩ := conf_core (D := ballW x r) (show Bornology.IsBounded (Metric.ball (x : ℂ) r) from Metric.isBounded_ball) h h1
  have hm := measurable_chg γ hc
  set A := Metric.ball (y : ℂ) s ∩ {z : ℂ | 0 ≤ z.im}
  have hA : A ⊆ points (ballW y s) := inter_subset_left
  have hH : points (halfBallW y s) ⊆ A := fun z hz => ⟨hz.1, le_of_lt (show 0 < z.im from hz.2)⟩
  have hH' : points (halfBallW x r) ⊆ Metric.ball (x : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} :=
    fun z hz => ⟨hz.1, le_of_lt (show 0 < z.im from hz.2)⟩
  have c1 : ∀ ω, ContinuousOn (evenFn (g ω)) A := fun ω => (evenFn_cont ball_star (k2 ω)).mono hA
  have c2 : ContinuousOn (corr γ Ψ) A := (h.corr_cont γ).mono hA
  have c3 : ∀ ω, ContinuousOn (fun z => u ω (Ψ z)) A := fun ω => (h2 ω).comp (h.diff.continuousOn.mono hA) h'
  have he : (fun ω => chg γ (halfBallW y s) Ψ (S03F1.evenFld (halfBallW x r) (Z ω) + regular (halfBallW x r) (u ω))) =ᵐ[P]
      fun ω => S03F1.evenFld (halfBallW y s) (Z' ω) +
        regular (halfBallW y s) fun z => evenFn (g ω) z + (corr γ Ψ z + u ω (Ψ z)) := by
    filter_upwards [k3] with ω hω
    rw [chg_add γ hc _ ((h2 ω).mono hH'), chg_eq γ hc, even_comp h hc hs, hω, even_add ball_star (half_le _ _),
      even_reg ball_star (half_le _ _) (k2 ω), reg_add3 (loc_cont ((c1 ω).mono hH)) (loc_cont (c2.mono hH))
        (loc_cont ((c3 ω).mono hH)), add_assoc, add_assoc]
  refine ⟨Ω, _, P, Z', fun ω z => evenFn (g ω) z + (corr γ Ψ z + u ω (Ψ z)), k1, fun ω => (c1 ω).add (c2.add (c3 ω)), (hm.comp_aemeasurable h3).congr he, ?_⟩
  rw [← Measure.map_congr he]
  have := h4.map hm
  rwa [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h3] at this

end MoT.S03S2
