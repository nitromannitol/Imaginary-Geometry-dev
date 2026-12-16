import IGBlueprint.Lib.N1_1
import IGBlueprint.Lib.N1_1Evolve
import IGBlueprint.Lib.N1_1QV
import IGBlueprint.Lib.N1_1Zero

/-!
# Node 1.1, step 6: the conclusion for one starting point

From a run of the drive (`Runs`) whose driver is `σ B + ∫ g` with `B` a Brownian motion, the
image law of the run gives the body of `OneForceConclusion` at one point `x`
(`body_of_run`). The quadratic variation is `N1_1QV.qv_of_decomp`, moved to the image law
(`qvBody_map`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint

open Classical in
theorem measurable_stage_W (t : ℝ≥0) : Measurable fun a : Stage => a.W t := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have hDr : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  exact (measurable_pi_apply t).comp (measurable_fst.comp (hDr.comp (measurable_fst.comp hS)))

/-- Quadratic variation on the sample space moves to the image law. -/
theorem qvBody_map {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Stage}
    (hX : Measurable X) {q : ℝ}
    (h : ∀ T m u, Fine T m u → TendstoInMeasure P
      (fun n ω => ∑ i ∈ range (m n), ((X ω).W (u n (i+1)) - (X ω).W (u n i)) ^ 2)
      atTop (fun _ => q * T)) :
    N1_2.QVBody (P.map X) q := by
  intro T m u hu hmesh ε hε
  refine (h T m u ⟨hu, hmesh⟩ ε hε).congr' (Eventually.of_forall fun n => ?_)
  have hm : MeasurableSet {a : Stage | ε ≤ edist
      (∑ i ∈ Finset.range (m n), (a.W (u n (i+1)) - a.W (u n i)) ^ 2) (q * T)} :=
    measurableSet_le measurable_const
      ((Finset.measurable_sum _ fun i _ =>
        ((measurable_stage_W _).sub (measurable_stage_W _)).pow_const 2).edist measurable_const)
  show P _ = (P.map X) _
  rw [Measure.map_apply hX hm]
  rfl

/-- **The body at one point.** `ν` is the image law of the run. -/
theorem body_of_run {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {σ x ρ : ℝ} {G : Measure Curve}
    (hrun : Runs (σ ^ 2) (.one .right x ρ) P X)
    (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hdec : ∀ᵐ ω ∂P, Continuous (fun t => B t ω) ∧ ∃ g : ℝ → ℝ,
      (∀ T : ℝ≥0, IntervalIntegrable g volume 0 T) ∧
      ∀ t : ℝ≥0, (X ω).W t = σ * B t ω + ∫ s in (0 : ℝ)..t, g s)
    (hlaw : HasLawOn (P.map X) Stage.path G)
    (hlt : ∀ᵐ a ∂(P.map X), a.life = ⊤ ∧ a.toDrive.transports (.one .right x ρ))
    (hzero : σ ^ 2 = 0 → Deterministic G ∧ ∀ᵐ a ∂(P.map X),
      ∀ t : ℝ≥0, (a.V .right 0 t - a.W t) ^ 2 = x ^ 2 + 2 * (ρ + 2) * (t : ℝ)) :
    ∃ ν, IsStageLaw (σ ^ 2) (.one .right x ρ) ν ∧ HasLawOn ν Stage.path G ∧
      N1_2.QVBody ν (σ ^ 2) ∧
      (∀ᵐ a ∂ν, a.life = ⊤ ∧ a.toDrive.transports (.one .right x ρ)) ∧
      (σ ^ 2 = 0 → Deterministic G ∧
        ∀ᵐ a ∂ν, ∀ t : ℝ≥0, (a.V .right 0 t - a.W t) ^ 2 = x ^ 2 + 2 * (ρ + 2) * (t : ℝ)) := by
  refine ⟨P.map X, ⟨⟨Ω, mΩ, P⟩, X, hrun, hrun.1.aemeasurable, rfl⟩, hlaw, ?_, hlt, hzero⟩
  exact qvBody_map hrun.1 fun T m u hF =>
    qv_of_decomp hB hBm (fun t => (measurable_stage_W t).comp hrun.1) hdec hF

/-- The driver of a path is `σ b + ∫ ρ / (W - V)`. -/
theorem decomp_of_path {σ x ρ : ℝ} {a : Drive} {b : ℝ≥0 → ℝ} (h : OneRightPath σ x ρ a b) :
    (∀ T : ℝ≥0, IntervalIntegrable
      (fun s : ℝ => ρ / (a.W s.toNNReal - a.V .right 0 s.toNNReal)) volume 0 T) ∧
    ∀ t : ℝ≥0, a.W t = σ * b t +
      ∫ s in (0 : ℝ)..t, ρ / (a.W s.toNNReal - a.V .right 0 s.toNNReal) := by
  have e1 : ∀ s : ℝ, ρ / (a.W s.toNNReal - a.V .right 0 s.toNNReal) =
      (-ρ) * (a.V .right 0 s.toNNReal - a.W s.toNNReal)⁻¹ := fun s => by
    rw [show a.W s.toNNReal - a.V .right 0 s.toNNReal =
      -(a.V .right 0 s.toNNReal - a.W s.toNNReal) by ring, div_neg, div_eq_mul_inv]
    ring
  have hint : ∀ T : ℝ≥0, IntervalIntegrable
      (fun s : ℝ => ρ / (a.W s.toNNReal - a.V .right 0 s.toNNReal)) volume 0 T := fun T => by
    simp_rw [e1]
    exact (h.integrable T).const_mul (-ρ)
  refine ⟨hint, fun t => ?_⟩
  have hint2 : IntervalIntegrable
      (fun s : ℝ => 2 / (a.V .right 0 s.toNNReal - a.W s.toNNReal)) volume 0 t := by
    simpa [div_eq_mul_inv] using (h.integrable t).const_mul 2
  have hintρ : IntervalIntegrable
      (fun s : ℝ => (ρ + 2) / (a.V .right 0 s.toNNReal - a.W s.toNNReal)) volume 0 t := by
    simpa [div_eq_mul_inv] using (h.integrable t).const_mul (ρ + 2)
  have e2 : ∀ s : ℝ, 2 / (a.V .right 0 s.toNNReal - a.W s.toNNReal) -
      (ρ + 2) / (a.V .right 0 s.toNNReal - a.W s.toNNReal) =
      ρ / (a.W s.toNNReal - a.V .right 0 s.toNNReal) := fun s => by
    rw [show a.W s.toNNReal - a.V .right 0 s.toNNReal =
      -(a.V .right 0 s.toNNReal - a.W s.toNNReal) by ring, div_neg]
    ring
  have hv := h.v_eq t
  have hg := h.gap_eq t
  calc a.W t = a.V .right 0 t - (a.V .right 0 t - a.W t) := by ring
    _ = σ * b t + ((∫ s in (0 : ℝ)..t, 2 / (a.V .right 0 s.toNNReal - a.W s.toNNReal))
        - ∫ s in (0 : ℝ)..t, (ρ + 2) / (a.V .right 0 s.toNNReal - a.W s.toNNReal)) := by
        rw [hg]
        nth_rewrite 1 [hv]
        ring
    _ = _ := by
        rw [← intervalIntegral.integral_sub hint2 hintρ]
        simp_rw [e2]

/-- The `q = 0` identity on a path: with no noise the squared gap grows at rate `2(ρ+2)`. -/
theorem gap_sq_of_path {x ρ : ℝ} {a : Drive} {b : ℝ≥0 → ℝ} (hρ : -2 < ρ)
    (h : OneRightPath 0 x ρ a b) :
    ∀ t : ℝ≥0, (a.V .right 0 t - a.W t) ^ 2 = x ^ 2 + 2 * (ρ + 2) * (t : ℝ) := by
  refine sq_of_gap (X := fun t => a.V .right 0 t - a.W t) (by linarith) (h.cont_v.sub h.cont_w)
    (fun t => sub_nonneg.2 (h.le t)) h.integrable (fun t => ?_) ?_
  · rw [h.gap_eq t, zero_mul, sub_zero]
  · have e : {s : ℝ | 0 ≤ s ∧ a.V .right 0 s.toNNReal - a.W s.toNNReal = 0} =
        {s : ℝ | 0 ≤ s ∧ a.W s.toNNReal = a.V .right 0 s.toNNReal} := by
      ext s
      simp only [mem_setOf_eq, sub_eq_zero]
      exact and_congr_right fun _ => eq_comm
    rw [e]
    exact h.null

open Classical in
/-- **Node 1.1 for a right mark, from its runs.** What remains of the printed proof is exactly
the existence, for each `x ≥ 0`, of the data below (steps 1-5 of the card 025 report). -/
theorem oneBody_right_of_runs {G : ℝ → Measure Curve} {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : -2 < ρ)
    (hrun : ∀ x : ℝ, 0 ≤ x → ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 mΩ) (X : Ω → Stage)
      (B : ℝ≥0 → Ω → ℝ),
      Measurable X ∧ (∀ ω, (X ω).life = ⊤) ∧
      Adapted 𝓕 (fun t ω => (X ω).W t) ∧ Adapted 𝓕 (fun t ω => (X ω).V .right 0 t) ∧
      StronglyAdapted 𝓕 B ∧ (∀ ω, Continuous fun t => B t ω) ∧ (∀ ω, B 0 ω = 0) ∧
      IsLocalMartingale B 𝓕 P ∧ IsLocalMartingale (fun t ω => B t ω ^ 2 - (t : ℝ)) 𝓕 P ∧
      (∀ᵐ ω ∂P, OneRightPath σ x ρ (X ω).toDrive (fun t => B t ω) ∧
        (X ω).toDrive.frozen (.one .right x ρ) ∧ (X ω).generated) ∧
      HasLawOn (P.map X) Stage.path (G x) ∧
      (∀ᵐ a ∂(P.map X), a.toDrive.transports (.one .right x ρ)) ∧
      (σ = 0 → Deterministic (G x) ∧ ∀ᵐ a ∂(P.map X), OneRightPath 0 x ρ a.toDrive 0)) :
    OneBody .right G (σ ^ 2) ρ := by
  refine ⟨sq_nonneg σ, hρ, fun x hx => ?_⟩
  obtain ⟨Ω, mΩ, P, hP, 𝓕, X, B, hX, hlife, hW, hV, hBa, hBc, hB0, hB, hB2, hpath, hlaw,
    htr, hzero⟩ := hrun x hx
  have hsx : Side.right.sign * x = x := by
    show (1 : ℝ) * x = x
    ring
  rw [hsx]
  have hBB := MathFin.LevyCharacterization.isBrownianReal_of_localMartingale hBa hBc hB0 hB hB2
  have hev := evolves_one_right (X := Stage.toDrive ∘ X) B hσ hρ (fun ω => hlife ω) hW hV hBa
    hBc hB0 hB hB2 (hpath.mono fun ω h => h.1)
  have hR : Runs (σ ^ 2) (.one .right x ρ) P X :=
    ⟨hX, ⟨𝓕, B, hev⟩, hpath.mono fun ω h => ⟨h.2.1, h.2.2⟩⟩
  have hlifeν : ∀ᵐ a ∂(P.map X), a.life = ⊤ := by
    have hm : MeasurableSet {a : Stage | a.life = ⊤} := by
      have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
        comap_measurable _
      have hDr : Measurable (fun d : Drive =>
          (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
        comap_measurable _
      have hl : Measurable fun a : Stage => a.life :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (hDr.comp (measurable_fst.comp hS))))
      exact hl (measurableSet_singleton ⊤)
    rw [ae_map_iff hX.aemeasurable hm]
    exact Eventually.of_forall hlife
  refine body_of_run (B := B) hR hBB.toIsPreBrownianReal
    (fun t => ((hBa t).mono (𝓕.le t)).measurable) ?_ hlaw (hlifeν.and htr) fun h0 => ?_
  · filter_upwards [hpath] with ω h
    exact ⟨hBc ω, _, (decomp_of_path h.1).1, (decomp_of_path h.1).2⟩
  · have hσ0 : σ = 0 := by simpa using h0
    obtain ⟨hdet, hp⟩ := hzero hσ0
    exact ⟨hdet, hp.mono fun a ha => by
      have := gap_sq_of_path hρ ha
      exact this⟩

end IGBlueprint.Lib.N1_1
