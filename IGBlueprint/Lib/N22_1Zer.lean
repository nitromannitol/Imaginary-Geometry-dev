import IGBlueprint.Lib.N22_1ZerCanon
import IGBlueprint.Lib.N22_1ZerLaw
import IGBlueprint.Lib.N22_1FinCharDef

/-!
# Node 22.1, weight zero: the canonical separator of a stopped ray is passive

`passive_zero`: at zero weight the separator of a ray stopped at its exit, prescribed at the
collisions by the old boundary (`passiveTo`), follows the separator equation up to the exit, almost
surely, when the centre value has the increments of a Brownian motion stopped at the exit.

From a cut `S` before the exit the equation has a solution driven by the centre value continued by
an independent Brownian motion (`ae_exists_gap`); it agrees with the separator (`canon_from`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Zer

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N22_1Noise

variable {V : Window} {p : Seed}

/-- **A ray whose separator equation can be solved from a cut solves it itself.** -/
theorem WP_of_gap (hp : p.good) (hρ : p.ρ = 0) {e : PlaneRay} (he : Adm p V e) {S : ℝ}
    (hS : S ≤ e.exitTime V) {B G : Angle}
    (hB : ∀ u : ℝ≥0, S + u ≤ e.exitTime V → B u = centerValue e p (S + u) - centerValue e p S)
    (hG : OneRad.GoodGap p.q p.ρ p.μ (e.X S) B G) : WP e.U e.X S (e.exitTime V) := by
  set T := e.exitTime V with hT
  have hXI : ∀ t ≤ T, e.X t ∈ Icc 0 fullTurn := fun t ht => (he.2.1.1.2.2.2 t ht).1
  obtain ⟨g1, g2, g3, g4⟩ := hG
  have hB0 : B 0 = 0 := by
    have := hB 0 (by simpa using hS)
    simpa using this
  have hG0 : G 0 = e.X S := by
    have := g4 0
    simpa [hB0, OneRad.cotInt_zero] using this
  -- the solution and a driver for which it is passive from the cut
  let Y : ℝ → ℝ := fun v => G (v - S).toNNReal
  let U' : ℝ → ℝ := fun v =>
    e.U S + (e.X S - G (v - S).toNNReal + cotInt G (v - S).toNNReal)
  have hr : ∀ t : ℝ≥0, (S + (t : ℝ) - S).toNNReal = t := fun t => by
    rw [add_sub_cancel_left, Real.toNNReal_coe]
  have hYS : ∀ t : ℝ≥0, Y (S + t) = G t := fun t => by simp only [Y, hr]
  have hU'S : ∀ t : ℝ≥0, U' (S + t) = e.U S + (e.X S - G t + cotInt G t) := fun t => by
    simp only [U', hr]
  have hU'0 : U' S = e.U S := by
    simp only [U', sub_self, Real.toNNReal_zero, hG0, OneRad.cotInt_zero, add_zero]
  have hP : PassiveFrom U' Y S := by
    unfold PassiveFrom
    simp only [hYS, hU'S, hU'0]
    refine ⟨g1, g2 0, fun t => ⟨g2 t, g3 t, ?_⟩⟩
    beta_reduce
    rw [hG0, Real.sqrt_one]
    ring
  have hW := WP_of_passive hS hP
  have hq := Real.sqrt_pos.2 hp.1
  have hq2 : Real.sqrt p.q ^ 2 = p.q := Real.sq_sqrt hp.1.le
  have hb : p.q * p.μ = -(Real.sqrt p.q * p.b) := by
    unfold Seed.μ; field_simp; rw [hq2]; ring
  have hd : Real.sqrt p.q * dco p = 1 := by
    unfold dco; rw [hρ]; field_simp; norm_num
  have hu : uco p = 0 := by unfold uco; rw [hρ]; simp
  have hUU : ∀ v ∈ Icc S T, U' v = e.U v := fun v hv => by
    obtain ⟨u, rfl⟩ : ∃ u : ℝ≥0, v = S + u :=
      ⟨⟨v - S, sub_nonneg.2 hv.1⟩, (add_sub_cancel S v).symm⟩
    rw [hU'S]
    have h5 := g4 u
    rw [hB u hv.2, centerValue_eq, centerValue_eq, hu, hb, hρ] at h5
    linear_combination (-1 : ℝ) * h5 + (e.U (S + u) - e.U S) * hd
  have hYc : Continuous Y :=
    g1.comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
  have hW' : WP e.U Y S T := WP_congr hS hW hUU fun _ _ => rfl
  have h0 : e.X S = Y S := by
    simp only [Y, sub_self, Real.toNNReal_zero, hG0]
  have hXY : ∀ v ∈ Icc S T, Y v = e.X v := fun v hv =>
    (canon_from he.continuous_U hXI (he.2.2 hρ) hYc.continuousOn (fun _ _ => g2 _) hW' h0 hv).symm
  exact WP_congr hS hW' (fun _ _ => rfl) hXY

/-- The separator of a coded ray at a time. -/
theorem measurable_Xv (S : ℝ) : Measurable fun s : RayPath => (rayDecode s).X S :=
  (measurable_pi_apply S).comp (measurable_planeX'.comp measurable_rayDecode)

/-- **At zero weight the canonical separator of a stopped ray follows the separator equation.** -/
theorem passive_zero (hp : p.good) (hρ : p.ρ = 0) (hV0 : (0 : ℂ) ∈ points V)
    (hVc : IsCompact (closure (points V))) {S₀ T₀ : ℝ} {P : Measure RayPath}
    (hadm : ∀ᵐ s ∂P, Adm p V (rayDecode s))
    (hexit : ∀ᵐ s ∂P, S₀ ≤ (rayDecode s).exitTime V ∧ (rayDecode s).exitTime V ≤ T₀)
    (hlevel : ∀ S ≤ S₀, P.map (fun s => centerValue (rayDecode s) p S) = volume)
    (hnoise : ∀ a b : ℝ, a ≤ b → ∀ (ξ : ℝ) (w : ℝ × PlaneRay → ℂ), Measurable w →
      (∃ C, ∀ y, ‖w y‖ ≤ C) → Integrable (fun s => w (capRec V a (rayDecode s))) P →
      ∫ s, w (capRec V a (rayDecode s)) * capExp p V ξ a b (rayDecode s) ∂P =
        ∫ s, w (capRec V a (rayDecode s)) ∂P) :
    ∀ᵐ s ∂P, PassiveUp (rayDecode s) ((rayDecode s).exitTime V) := by
  obtain ⟨Ω₀, _, W₀, _, β, hβ, hβm, hβc⟩ := exists_brown
  have hT : ∀ᵐ s ∂P, S₀ ≤ Tx V s := hexit.mono fun s hs => hs.1
  -- the equation from one cut, on an event of finite measure
  have key : ∀ S ≤ S₀, ∀ R : ℝ, ∀ᵐ s ∂P, |Nv p S s| ≤ R →
      WP (rayDecode s).U (rayDecode s).X S ((rayDecode s).exitTime V) := by
    intro S hS R
    set E : Set RayPath := {s | |Nv p S s| ≤ R} with hE
    have hEm : MeasurableSet E := measurableSet_le (measurable_Nv p S).abs measurable_const
    have hEf : P E < ⊤ := by
      have h1 : P.map (Nv p S) = volume := hlevel S hS
      have h2 : MeasurableSet {x : ℝ | |x| ≤ R} := measurableSet_le (by fun_prop) measurable_const
      have h3 := Measure.map_apply (μ := P) (measurable_Nv p S) h2
      have h4 : {x : ℝ | |x| ≤ R} = Icc (-R) R := Set.ext fun x => abs_le (a := x) (b := R)
      show P (Nv p S ⁻¹' {x : ℝ | |x| ≤ R}) < ⊤
      rw [← h3, h1, h4, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (P.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hZ := measurable_Xv S
    have hZI : ∀ᵐ s ∂P.restrict E, (rayDecode s).X S ∈ Icc 0 (2 * π) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hadm, hT] with s hs hsT
      exact (hs.2.1.1.2.2.2 S (hS.trans hsT)).1
    have hQ : ∀ B : Set ℝ, MeasurableSet B → ∀ (t : ℕ → ℝ), Monotone t → t 0 = S →
        ∀ (n : ℕ) (ξ : ℕ → ℝ),
        ∫ s in (fun s : RayPath => (rayDecode s).X S) ⁻¹' B,
          ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) ∂P.restrict E =
        ∫ _ in (fun s : RayPath => (rayDecode s).X S) ⁻¹' B, (1 : ℂ) ∂P.restrict E := by
      intro B hB t ht h0 n ξ
      set A : Set PlaneRay := {e | |noiseN p S e| ≤ R ∧ e.X S ∈ B} with hA
      have hAm : MeasurableSet A :=
        (measurableSet_le (measurable_noiseN p S).abs measurable_const).inter
          (((measurable_pi_apply S).comp measurable_planeX') hB)
      have hAE : (fun s : RayPath => (rayDecode s).X S) ⁻¹' B ∩ E = rayDecode ⁻¹' A := by
        ext s
        show ((rayDecode s).X S ∈ B ∧ |Nv p S s| ≤ R) ↔
          (|noiseN p S (rayDecode s)| ≤ R ∧ (rayDecode s).X S ∈ B)
        rw [Nv_eq]; exact and_comm
      have hDm : MeasurableSet (rayDecode ⁻¹' A) := measurable_rayDecode hAm
      have hDf : P (rayDecode ⁻¹' A) < ⊤ := by
        rw [← hAE]; exact (measure_mono inter_subset_right).trans_lt hEf
      have hw := integral_weight (p := p) (V := V) (P := P) (S := S)
        (hT.mono fun s hs => hS.trans hs) hnoise
        (F := A.indicator fun _ => 1) (measurable_const.indicator hAm)
        (fun e => by
          by_cases he : e ∈ A
          · rw [indicator_of_mem he]; simp
          · rw [indicator_of_notMem he]; simp)
        (fun s c hc => by
          have h1 : (rayDecode s).absolute c ∈ A ↔ rayDecode s ∈ A := by
            show (|noiseN p S ((rayDecode s).absolute c)| ≤ R ∧ (rayDecode s).X (min c S) ∈ B) ↔
              (|noiseN p S (rayDecode s)| ≤ R ∧ (rayDecode s).X S ∈ B)
            rw [noiseN_absolute p s hc, Nv_eq, min_eq_right hc]
          by_cases he : rayDecode s ∈ A
          · rw [indicator_of_mem he, indicator_of_mem (h1.2 he)]
          · rw [indicator_of_notMem he, indicator_of_notMem fun hh => he (h1.1 hh)])
        (by
          have : (fun s : RayPath => A.indicator (fun _ => (1 : ℂ)) (rayDecode s)) =
              (rayDecode ⁻¹' A).indicator fun _ => 1 := rfl
          rw [this]
          exact (integrable_indicator_iff hDm).2 (integrableOn_const hDf.ne))
        ht h0.ge n ξ
      rw [Measure.restrict_restrict (hZ hB), hAE, ← integral_indicator hDm,
        ← integral_indicator hDm]
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun s => ?_)) hw
      by_cases he : rayDecode s ∈ A
      · have he' : s ∈ rayDecode ⁻¹' A := he
        rw [indicator_of_mem he', indicator_of_mem he, one_mul]
      · have he' : s ∉ rayDecode ⁻¹' A := he
        rw [indicator_of_notMem he', indicator_of_notMem he, zero_mul]
    have h := ae_exists_gap (p := p) (V := V) (S₀ := S₀) (q := p.q) (ρ := p.ρ) (μ := p.μ)
      hβ hβm hβc (ae_restrict_of_ae hT) hZ hZI hQ hp.1 hp.2
    rw [ae_restrict_iff' hEm] at h
    filter_upwards [h, hadm, hT] with s hs hsa hsT hsE
    obtain ⟨ω, G, hG⟩ := hs hsE
    refine WP_of_gap hp hρ hsa (hS.trans hsT) (fun u hu => ?_) hG
    unfold incP
    rw [Bv_of_le (show S + (u : ℝ) ≤ Tx V (s, ω).1 from hu),
      Bv_of_le (show S ≤ Tx V (s, ω).1 from hS.trans hsT)]
    rfl
  -- all cuts
  have hall : ∀ᵐ s ∂P, ∀ n : ℕ, ∀ R : ℕ, |Nv p (S₀ - n) s| ≤ R →
      WP (rayDecode s).U (rayDecode s).X (S₀ - n) ((rayDecode s).exitTime V) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun R => key _ (by simp) R
  filter_upwards [hall, hadm] with s hs hsa
  refine passiveUp_of_WP hsa.continuous_X fun S _ => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (S₀ - S)
  obtain ⟨R, hR⟩ := exists_nat_ge |Nv p (S₀ - n) s|
  exact ⟨S₀ - n, by linarith, hs n R hR⟩

end IGBlueprint.Lib.N22_1Zer
