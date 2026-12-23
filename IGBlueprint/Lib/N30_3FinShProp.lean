import IGBlueprint.Lib.N30_3FinSh
import IGBlueprint.Lib.N30_2FinB1One

/-!
# Node 30.3, one ray under a translation: proper windows

`turn_step`: the turn identity as a formula for integrals. `two_turns`: a function which is the integer `c`
near the closed window is `(c - 1) g₁ + g₂` with two plateaus of height one, so two turns give the translation
by `r w`. `one_proper`: moved back to the seed; the density is identified by the law of the field alone
(`dens_unique`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_3FinSh

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N30_3Fin LQGMetric
  LQGMetric.MarkovHarm LQGMetric.MarkovZB QuantumZipper
open IGBlueprint.Lib.N28_2Fin (bk bk_apply mass_bk maps_around around_maps measurable_moveField moveField_apply
  move_back_self)

/-- **A density which carries the translation is unique.** -/
theorem dens_unique {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Y} (hh : Measurable h) {T T' : Y → Y} (hT' : Measurable T') (hTT : ∀ y, T' (T y) = y)
    {L L' : Y → ℝ≥0∞} (hL : Measurable L) (hL' : Measurable L')
    (h1 : ∀ G : Y → ℝ≥0∞, Measurable G → ∫⁻ x, G (h x) ∂P = ∫⁻ x, L (h x) * G (T (h x)) ∂P)
    (h2 : ∀ G : Y → ℝ≥0∞, Measurable G → ∫⁻ x, G (h x) ∂P = ∫⁻ x, L' (h x) * G (T (h x)) ∂P) :
    ∀ᵐ x ∂P, L (h x) = L' (h x) := by
  have e : ∀ φ : Y → ℝ≥0∞, Measurable φ → ∫⁻ x, L (h x) * φ (h x) ∂P = ∫⁻ x, L' (h x) * φ (h x) ∂P :=
    fun φ hφ => by
      have a1 := h1 (fun y => φ (T' y)) (hφ.comp hT')
      have a2 := h2 (fun y => φ (T' y)) (hφ.comp hT')
      simp only [hTT] at a1 a2
      rw [← a1, ← a2]
  have hfin : ∫⁻ y, L y ∂P.map h ≠ ⊤ := by
    rw [lintegral_map hL hh]
    have a1 := h1 (fun _ => 1) measurable_const
    simp only [mul_one, lintegral_const, measure_univ] at a1
    rw [← a1]; exact ENNReal.one_ne_top
  have hw : (P.map h).withDensity L = (P.map h).withDensity L' := by
    ext A hA
    rw [withDensity_apply _ hA, withDensity_apply _ hA, ← lintegral_indicator hA, ← lintegral_indicator hA,
      lintegral_map (hL.indicator hA) hh, lintegral_map (hL'.indicator hA) hh]
    have a := e (A.indicator fun _ => 1) (measurable_const.indicator hA)
    have a3 : ∀ (l : Y → ℝ≥0∞) y, l y * A.indicator (fun _ => (1 : ℝ≥0∞)) y = A.indicator l y := fun l y => by
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy, indicator_of_mem hy, mul_one]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
    simp only [a3] at a
    exact a
  exact ae_of_ae_map hh.aemeasurable
    ((withDensity_eq_iff hL.aemeasurable hL'.aemeasurable hfin).1 hw)

section Turns

variable {p : Seed} {U V : Window} {m : ℂ → ℝ} {J : Measure (ExitPair U)}

/-- **One turn.** -/
theorem turn_step (hU : properData U m) (hV : exitWindow V U) (hq : 0 < p.q) (hJ : ExitPrescription p m V J)
    (hQ : UniqueExit p U m V) {g : ℂ → ℝ} (hg : plateau (closure (points V)) U g 1) (n : ℤ)
    {H : ExitPair U → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, H y ∂J = ∫⁻ y, ENNReal.ofReal (dens m (⟨g, zs_plateau hg⟩ : zsSub (U : Set ℂ)) (-(n * p.r)) y.2) *
      H (y.1.addIndex n, y.2 + (n * p.r) • regular U g) ∂J := by
  have hT := measurable_turnPair (U := U) (p := p) g n
  conv_lhs => rw [← turn_identity hU hV hq hJ hQ hg n]
  rw [lintegral_map hH hT]
  exact lint_dens ((measurable_densE m _ _).comp measurable_snd) (hH.comp hT)

/-- **Two turns.** The density is not named. -/
theorem two_turns (hU : properData U m) (hV : exitWindow V U) (hq : 0 < p.q) (hJ : ExitPrescription p m V J)
    (hQ : UniqueExit p U m V) {w : ℂ → ℝ} (hw : w ∈ zeroSpace (U : Set ℂ)) (c : ℤ)
    (hc : ∃ O : Set ℂ, IsOpen O ∧ closure (points V) ⊆ O ∧ ∀ y ∈ O, w y = c) :
    ∃ L : Fld U → ℝ≥0∞, Measurable L ∧ ∀ H : ExitPair U → ℝ≥0∞, Measurable H →
      ∫⁻ y, H y ∂J = ∫⁻ y, L y.2 * H (y.1.addIndex c, y.2 + p.r • regular U w) ∂J := by
  obtain ⟨g₁, hg₁⟩ := exists_plateau (U := U) hV.2.2.1 hV.2.2.2
  obtain ⟨O, hO, hVO, hOc⟩ := hc
  obtain ⟨a1, a2, a3, O₁, hO₁, hVO₁, ha⟩ := id hg₁
  let f₁ : zsSub (U : Set ℂ) := ⟨g₁, zs_plateau hg₁⟩
  let f₂ : zsSub (U : Set ℂ) := ⟨w, hw⟩ - ((c : ℝ) - 1) • f₁
  have hf₂ : ∀ y, f₂.1 y = w y - ((c : ℝ) - 1) * g₁ y := fun y => rfl
  have hg₂ : plateau (closure (points V)) U f₂.1 1 := by
    refine ⟨f₂.2.1, f₂.2.2.1, f₂.2.2.2, O ∩ O₁, hO.inter hO₁, subset_inter hVO hVO₁, fun y hy => ?_⟩
    rw [hf₂, hOc y hy.1, show g₁ y = 1 from ha hy.2]
    show _ = (1 : ℝ)
    ring
  have hreg : ∀ T : Fld U, T + ((1 : ℤ) * p.r) • regular U f₂.1 + (((c - 1 : ℤ) : ℝ) * p.r) • regular U g₁ =
      T + p.r • regular U w := fun T => by
    refine N25_2.fld_ext fun φ => ?_
    simp only [fld_add_apply, fld_smul_apply]
    rw [regular_zs f₂.2.1.continuous, regular_zs f₁.2.1.continuous (f := g₁), regular_zs hw.1.continuous]
    have i1 : Integrable (fun y => w y * φ y) :=
      (hw.1.continuous.mul φ.contDiff.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have i2 : Integrable (fun y => g₁ y * φ y) :=
      (f₁.2.1.continuous.mul φ.contDiff.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have : ∫ y, f₂.1 y * φ y = (∫ y, w y * φ y) - ((c : ℝ) - 1) * ∫ y, g₁ y * φ y := by
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      show f₂.1 y * φ y = w y * φ y - ((c : ℝ) - 1) * (g₁ y * φ y)
      rw [hf₂]; ring
    rw [this]; push_cast; ring
  have hsh : Measurable fun T : Fld U => T + ((1 : ℤ) * p.r) • regular U f₂.1 := N25_2.measurable_add_fld _
  have hd₁ := measurable_densE m f₁ (-(((c - 1 : ℤ) : ℝ) * p.r))
  have hd₂ := measurable_densE m f₂ (-(((1 : ℤ) : ℝ) * p.r))
  refine ⟨fun T => ENNReal.ofReal (dens m f₂ (-(((1 : ℤ) : ℝ) * p.r)) T) *
    ENNReal.ofReal (dens m f₁ (-(((c - 1 : ℤ) : ℝ) * p.r)) (T + ((1 : ℤ) * p.r) • regular U f₂.1)),
    hd₂.mul (hd₁.comp hsh), fun H hH => ?_⟩
  have hm : Measurable fun y : ExitPair U => ENNReal.ofReal (dens m f₁ (-(((c - 1 : ℤ) : ℝ) * p.r)) y.2) *
      H (y.1.addIndex (c - 1), y.2 + (((c - 1 : ℤ) : ℝ) * p.r) • regular U g₁) :=
    (hd₁.comp measurable_snd).mul (hH.comp (measurable_turnPair (U := U) (p := p) g₁ (c - 1)))
  refine (turn_step hU hV hq hJ hQ hg₁ (c - 1) hH).trans ((turn_step hU hV hq hJ hQ hg₂ 1 hm).trans ?_)
  refine lintegral_congr fun y => ?_
  show _ * (_ * H ((y.1.addIndex 1).addIndex (c - 1), y.2 + ((1 : ℤ) * p.r) • regular U f₂.1 +
    (((c - 1 : ℤ) : ℝ) * p.r) • regular U g₁)) = _
  rw [hreg, N25_1Fin.addIndex_addIndex, add_sub_cancel, ← mul_assoc]

end Turns

section Proper

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {U V : Window} {m : ℂ → ℝ} {z : ℂ} {θ σ : ℝ}
  {h : Ω → Fld U} {γ : Ω → Ray}

/-- A direction seen from the seed. -/
theorem zs_move {v : ℂ → ℝ} (hv : v ∈ zeroSpace (U : Set ℂ)) :
    (fun w => v (w + z)) ∈ zeroSpace (around U z : Set ℂ) := by
  refine ⟨hv.1.comp (contDiff_id.add contDiff_const), hv.2.1.comp_homeomorph (Homeomorph.addRight z), ?_⟩
  rw [N30_2Around.tsupport_translate]
  exact fun w hw => N25_1Fin.mem_around.2 (hv.2.2 hw)

/-- The translation, moved back. -/
theorem back_regular {v : ℂ → ℝ} (hv : v ∈ zeroSpace (U : Set ℂ)) (g : Fld U) (r : ℝ) :
    moveField U (-z) (-σ) (moveField (around U z) z σ g + r • regular (around U z) fun w => v (w + z)) =
      g + r • regular U v := by
  refine N25_2.fld_ext fun φ => ?_
  have e0 := congrArg (fun k : Fld U => k φ) (move_back_self (U := U) (z := z) (c := σ) g)
  simp only [moveField_apply maps_around] at e0 ⊢
  simp only [fld_add_apply, fld_smul_apply]
  rw [regular_zs (f := fun w => v (w + z)) (hv.1.continuous.comp (continuous_id.add continuous_const)),
    regular_zs hv.1.continuous]
  have e1 : ∫ w, v (w + z) * bk (-z) maps_around φ w = ∫ w, v w * φ w := by
    rw [← integral_add_right_eq_self (fun w => v w * φ w) z]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show v (w + z) * bk (-z) maps_around φ w = _
    rw [bk_apply, sub_neg_eq_add]
  rw [e1, ← e0]; ring

/-- **Proper windows.** -/
theorem one_proper [IsProbabilityMeasure P] (hp : p.good) (hD : N27_3K1.Dom U m) (hh : Measurable h)
    (hl : P.map h = gffLaw U m) (hs : RaySample (.proper U m) p P z θ h γ) (v : zsSub (U : Set ℂ)) (c : ℤ)
    (hV : exitWindow V (around U z))
    (hc : ∃ O : Set ℂ, IsOpen O ∧ (∀ w ∈ closure (points V), w + z ∈ O) ∧ ∀ y ∈ O, v.1 y = c)
    {F : Fld U × PlaneRay → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (h x, Ray.stop (around U z) V (γ x)) ∂P =
      ∫⁻ x, ENNReal.ofReal (dens m v (-p.r) (h x)) *
        F (h x + p.r • regular U v.1, (Ray.stop (around U z) V (γ x)).addIndex c) ∂P := by
  have hE := N30_2FinB1.laws hp hD hs.1 (θ * p.σ)
  have hlaw := N25_1Fin.law_stop hE (N27_3K1.sample_law hD.2.2.1 hs) hV
  have hJ := hE.pres V hV
  have hQ : UniqueExit p (around U z) (fun w => m (w + z) + θ * p.σ) V := fun J J' a a' =>
    (((n22_1_of p _ _ hp hE.data).1 V hV).1).unique a a'
  set J := exitJoint p (fun w => m (w + z) + θ * p.σ) V (around U z)
  obtain ⟨O, hO, hVO, hOc⟩ := hc
  obtain ⟨L, hL, hLH⟩ := two_turns hE.data hV hp.1 hJ hQ (zs_move (z := z) v.2) c
    ⟨(· + z) ⁻¹' O, hO.preimage (continuous_id.add continuous_const), hVO, fun y hy => hOc _ hy⟩
  have hmv : Measurable (moveField (around U z) z (θ * p.σ) : Fld U → Fld (around U z)) :=
    measurable_moveField around_maps
  have hbk : Measurable (moveField U (-z) (-(θ * p.σ)) : Fld (around U z) → Fld U) :=
    measurable_moveField maps_around
  -- the formula with the unnamed density
  have key : ∀ F : Fld U × PlaneRay → ℝ≥0∞, Measurable F →
      ∫⁻ x, F (h x, Ray.stop (around U z) V (γ x)) ∂P =
        ∫⁻ x, L (moveField (around U z) z (θ * p.σ) (h x)) *
          F (h x + p.r • regular U v.1, (Ray.stop (around U z) V (γ x)).addIndex c) ∂P := by
    intro F hF
    have hH : Measurable fun y : ExitPair (around U z) => F (moveField U (-z) (-(θ * p.σ)) y.2, y.1) :=
      hF.comp ((hbk.comp measurable_snd).prodMk measurable_fst)
    have hsh : Measurable fun y : ExitPair (around U z) =>
        (y.1.addIndex c, y.2 + p.r • regular (around U z) fun w => v.1 (w + z)) :=
      ((measurable_addIndex c).comp measurable_fst).prodMk
        ((N25_2.measurable_add_fld _).comp measurable_snd)
    have a := hLH _ hH
    rw [← hlaw.2, lintegral_map' hH.aemeasurable hlaw.1] at a
    replace a := a.trans (lintegral_map' ((hL.comp measurable_snd).mul (hH.comp hsh)).aemeasurable hlaw.1)
    simp only [move_back_self, back_regular v.2] at a
    exact a
  have hT' : Measurable fun g : Fld U => g + -(p.r • regular U v.1) := N25_2.measurable_add_fld _
  have hu := dens_unique (P := P) hh (T := fun g => g + p.r • regular U v.1) hT'
    (fun g => add_neg_cancel_right g _) (hL.comp hmv) (measurable_densE m v (-p.r))
    (fun G hG => key (fun y => G y.1) (hG.comp measurable_fst))
    (fun G hG => field_proper hD.1.2 hD.2.2.2 hh hl v p.r hG)
  refine (key F hF).trans (lintegral_congr_ae (hu.mono fun x hx => ?_))
  exact congrArg (· * F (h x + p.r • regular U v.1, (Ray.stop (around U z) V (γ x)).addIndex c)) hx

end Proper

end IGBlueprint.Lib.N30_3FinSh
