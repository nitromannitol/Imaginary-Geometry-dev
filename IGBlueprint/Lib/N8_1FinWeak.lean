import IGBlueprint.Lib.N8_1FinLaw
import IGBlueprint.S08Data
import IGBlueprint.Lib.N6_5FinRef

/-!
# Node 8.1: weak convergence of the shields

`clause_two`: along moving walls the laws of the shield converge weakly, directly and in the pocket of a
middle path. The means of nonnegative tests are lower semicontinuous, and a bounded test and its
complement together give convergence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- Lower semicontinuity on nonnegative tests gives weak convergence. -/
theorem weak_of_lower {μ : Measure Curve} [IsProbabilityMeasure μ] {ν : ℕ → Measure Curve}
    [∀ n, IsProbabilityMeasure (ν n)]
    (h : ∀ g : Curve → ℝ≥0∞, Continuous g → ∀ M : ℝ≥0∞, M ≠ ⊤ → (∀ c, g c ≤ M) → ∀ a < ∫⁻ c, g c ∂μ,
      ∀ᶠ n in atTop, a < ∫⁻ c, g c ∂ν n) {f : Curve → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ c, |f c| ≤ C) : Tendsto (fun n => ∫ c, f c ∂ν n) atTop (𝓝 (∫ c, f c ∂μ)) := by
  have low : ∀ f : Curve → ℝ, Continuous f → (∀ c, |f c| ≤ C) → ∀ ε > 0,
      ∀ᶠ n in atTop, ∫ c, f c ∂μ - ε < ∫ c, f c ∂ν n := by
    intro f hf hC ε hε
    have hpos : ∀ c, 0 ≤ f c + C := fun c => by linarith [(abs_le.1 (hC c)).1]
    have hint : ∀ (ρ : Measure Curve) [IsProbabilityMeasure ρ], Integrable f ρ := fun ρ _ =>
      Integrable.of_bound hf.measurable.aestronglyMeasurable C (.of_forall hC)
    have hl : ∀ (ρ : Measure Curve) [IsProbabilityMeasure ρ],
        ∫⁻ c, ENNReal.ofReal (f c + C) ∂ρ = ENNReal.ofReal (∫ c, f c ∂ρ + C) := fun ρ _ => by
      have h1 := ofReal_integral_eq_lintegral_ofReal (f := fun c => f c + C)
        ((hint ρ).add (integrable_const C)) (.of_forall hpos)
      rw [← h1, integral_add (hint ρ) (integrable_const C)]
      simp
    have h0 : ∀ (ρ : Measure Curve) [IsProbabilityMeasure ρ], 0 ≤ ∫ c, f c ∂ρ + C := fun ρ _ => by
      have : ∫ c, (f c + C) ∂ρ = ∫ c, f c ∂ρ + C := by
        rw [integral_add (hint ρ) (integrable_const C)]; simp
      rw [← this]
      exact integral_nonneg hpos
    rcases le_or_gt (∫ c, f c ∂μ + C) 0 with h1 | h1
    · refine .of_forall fun n => ?_
      have := h0 (ν n)
      linarith
    · have h2 := h (fun c => ENNReal.ofReal (f c + C))
        (ENNReal.continuous_ofReal.comp (hf.add continuous_const)) (ENNReal.ofReal (C + C))
        ENNReal.ofReal_ne_top
        (fun c => ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hC c)).2]))
        (ENNReal.ofReal (∫ c, f c ∂μ + C - ε)) (by
          rw [hl μ]
          exact (ENNReal.ofReal_lt_ofReal_iff h1).2 (by linarith))
      filter_upwards [h2] with n hn
      rw [hl (ν n)] at hn
      by_contra hcon
      exact absurd hn (not_lt.2 (ENNReal.ofReal_le_ofReal (by linarith [not_lt.1 hcon])))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [low f hf hC ε hε, low (fun c => -f c) hf.neg (fun c => by rw [abs_neg]; exact hC c)
    ε hε] with n h1 h2
  rw [integral_neg, integral_neg] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem cont_of_fd {f : Curve → ℝ} (h : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y, Curve.fd x y < δ → |f x - f y| < ε) : Continuous f := by
  refine Metric.continuous_iff.2 fun x ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := h x ε hε
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [dist_comm, Real.dist_eq]
  refine h1 y ?_
  rw [← CurveBorel.dist_eq_fd, dist_comm]
  exact hy

theorem continuous_shield : Continuous Curve.rev := N17_2Rev.continuous_rev

theorem measurable_shield : Measurable shield := continuous_shield.measurable.comp measurable_snd

variable {k : ℝ} {s : Side} {u : Wall}

/-- The law of the shield of the direct double pass. -/
def dirLaw (k : ℝ) (s : Side) (u : Wall) : Measure Curve := (directWalkLaw k s u).map shield

theorem dirLaw_eq (hD : Dbl k s u) :
    dirLaw k s u = ((passWord k s u).field k).map fun h => shield (bothPasses k s u h) := by
  unfold dirLaw directWalkLaw
  rw [AEMeasurable.map_map_of_aemeasurable measurable_shield.aemeasurable hD.meas]
  rfl

theorem aem_shield (hD : Dbl k s u) :
    AEMeasurable (fun h => shield (bothPasses k s u h)) ((passWord k s u).field k) :=
  measurable_shield.comp_aemeasurable hD.meas

theorem dirLaw_prob (hD : Dbl k s u) : IsProbabilityMeasure (dirLaw k s u) := by
  have := hD.prob
  rw [dirLaw_eq hD]
  exact (Measure.isProbabilityMeasure_map_iff (aem_shield hD)).2 hD.prob

theorem dirLaw_test (hD : Dbl k s u) {g : Curve → ℝ≥0∞} (hg : Continuous g) :
    ∫⁻ c, g c ∂dirLaw k s u = E k s g u := by
  rw [dirLaw_eq hD, lintegral_map' hg.measurable.aemeasurable (aem_shield hD)]
  rfl

/-- **The direct laws converge.** -/
theorem dir_tendsto (H : ∀ u : Wall, u.valid → Base k s u) (hk : ordinary k) (hF : ∀ s, AeFit k s)
    {v : ℕ → Wall} (hv : Mov u v)
    (hvv : ∀ n, (v n).valid) {f : Curve → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ c, |f c| ≤ C) :
    Tendsto (fun n => ∫ c, f c ∂dirLaw k s (v n)) atTop (𝓝 (∫ c, f c ∂dirLaw k s u)) := by
  have hD : Dbl k s u := dbl_of (H u hv.1)
  have hDv : ∀ n, Dbl k s (v n) := fun n => dbl_of (H _ (hvv n))
  have := dirLaw_prob hD
  have := fun n => dirLaw_prob (hDv n)
  refine weak_of_lower (fun g hg M hM hgM a ha => ?_) hf hC
  rw [dirLaw_test hD hg] at ha
  filter_upwards [lower hk hF hg hM hgM hv hD hDv ha] with n hn
  rwa [dirLaw_test (hDv n) hg]

/-! ### In the pocket of a middle path -/

/-- The fold of the sphere onto the closed half-plane. -/
def fold : SphereMap := atInfinity fun z => ⟨z.re, |z.im|⟩

theorem continuous_fold : Continuous fold := by
  have h1 : Continuous fun z : ℂ => (⟨z.re, |z.im|⟩ : ℂ) := by
    have : (fun z : ℂ => (⟨z.re, |z.im|⟩ : ℂ)) = fun z : ℂ => (z.re : ℂ) + (|z.im| : ℝ) * Complex.I := by
      funext z
      exact (Complex.re_add_im (⟨z.re, |z.im|⟩ : ℂ)).symm
    rw [this]
    fun_prop
  refine OnePoint.continuous_map h1 ?_
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_norm_cobounded_atTop.congr fun z => ?_
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
  simp

theorem fold_mem (p : Sph) : fold p ∈ closure half := by
  induction p using OnePoint.rec with
  | infty => exact N17_2Chart.pole_mem
  | coe z => exact StrongMarkov.pt_mem_closure_half' (abs_nonneg z.im)

theorem fold_eq {p : Sph} (hp : p ∈ closure half) : fold p = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have h := N1_1.mem_closure_half hp
    show pt ⟨z.re, |z.im|⟩ = pt z
    rw [abs_of_nonneg h]

/-- **The shield in the pocket of a middle path** is the image of the direct shield. -/
theorem shieldLaw_eq (H : ∀ u : Wall, u.valid → Base k s u) {c : Curve} {T : ℝ ≃o ℝ} (h0 : T 0 = 0)
    (hT : ∀ u : Wall, u.valid → u.inSide (incident c s.sign) = mvU T u)
    (hc : ContinuousOn (incident c s.sign).chart (closure half)) (hu : u.valid) :
    shieldLaw k s u c = (dirLaw k s (mvU T u)).map fun d =>
      (d.rev.map ((incident c s.sign).chart ∘ fold)).rev := by
  set χ := (incident c s.sign).chart with hχ
  have hv := mvU_valid h0 hu
  have hD : Dbl k s (mvU T u) := dbl_of (H _ hv)
  have hfc : Continuous (χ ∘ fold) := hc.comp_continuous continuous_fold fold_mem
  have hm : Continuous fun d : Curve => d.map (χ ∘ fold) := N17_2Chart.continuous_mapCurve hfc
  have hmap : ∀ {d : Curve}, d.trace ⊆ closure half → d.map χ = d.map (χ ∘ fold) := fun hd =>
    N17_2Chart.map_congr hd fun p hp => by
      show χ p = χ (fold p)
      rw [fold_eq hp]
  let F : WalkPair → WalkPair := fun ab => (ab.1.map χ, ab.2.map χ)
  let F' : WalkPair → WalkPair := fun ab => (ab.1.map (χ ∘ fold), ab.2.map (χ ∘ fold))
  have hF' : Measurable F' := (hm.measurable.comp measurable_fst).prodMk (hm.measurable.comp measurable_snd)
  have hFF : F' =ᵐ[directWalkLaw k s (mvU T u)] F := by
    have hcl := (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
    have hS : MeasurableSet {ab : WalkPair | ab.1.trace ⊆ closure half ∧ ab.2.trace ⊆ closure half} :=
      (measurable_fst hcl).inter (measurable_snd hcl)
    have h1 : ∀ᵐ ab ∂directWalkLaw k s (mvU T u), ab ∈ {ab : WalkPair | ab.1.trace ⊆ closure half ∧
        ab.2.trace ⊆ closure half} := by
      unfold directWalkLaw
      refine (ae_map_iff hD.meas hS).2 ?_
      filter_upwards [down_facts (H _ hv)] with h hh using ⟨hh.1, hh.2.1⟩
    filter_upwards [h1] with ab hab
    exact Prod.ext (hmap hab.1).symm (hmap hab.2).symm
  have hF : AEMeasurable F (directWalkLaw k s (mvU T u)) := hF'.aemeasurable.congr hFF
  have hh : Measurable fun d : Curve => (d.rev.map (χ ∘ fold)).rev :=
    (continuous_shield.comp (hm.comp continuous_shield)).measurable
  unfold dirLaw
  show ((directWalkLaw k s (u.inSide (incident c s.sign))).map F).map shield = _
  rw [hT u hu]
  show ((directWalkLaw k s (mvU T u)).map F).map shield = _
  rw [Measure.map_congr hFF.symm, Measure.map_map measurable_shield hF',
    Measure.map_map hh measurable_shield]
  congr 1
  funext ab
  show (ab.2.map (χ ∘ fold)).rev = (ab.2.rev.rev.map (χ ∘ fold)).rev
  rw [N6_5Fin.rev_rev]

/-- **The second clause of node 8.1.** -/
theorem clause_two (H : ∀ u : Wall, u.valid → Base k s u) (hk : ordinary k) (hF : ∀ s, AeFit k s)
    {v : ℕ → Wall} (hv : u.moving v) :
    WeakFor Curve.fd atTop (fun n => (directWalkLaw k s (v n)).map shield)
      ((directWalkLaw k s u).map shield) ∧ ∀ c, Middle c → u.shieldLimit v k s c := by
  refine ⟨fun f hf ⟨C, hC⟩ => dir_tendsto H hk hF (mov_of_moving hv) (fun n => (hv.2.1 n).1)
    (cont_of_fd hf) hC, fun c hc f hf ⟨C, hC⟩ => ?_⟩
  obtain ⟨T, h0, hT⟩ := inSide_eq_mv hc s
  have h1 := N9_3Fin.middle_side1 hc s.opp
  have e : s.opp.opp = s := by cases s <;> rfl
  rw [e] at h1
  have hcc := h1.emb.cont
  have hfc : Continuous ((incident c s.sign).chart ∘ fold) :=
    hcc.comp_continuous continuous_fold fold_mem
  have hh : Continuous fun d : Curve => (d.rev.map ((incident c s.sign).chart ∘ fold)).rev :=
    continuous_shield.comp ((N17_2Chart.continuous_mapCurve hfc).comp continuous_shield)
  have hf' := cont_of_fd hf
  have key : ∀ w : Wall, w.valid → ∫ d, f d ∂shieldLaw k s w c =
      ∫ d, f ((d.rev.map ((incident c s.sign).chart ∘ fold)).rev) ∂dirLaw k s (mvU T w) := fun w hw => by
    rw [shieldLaw_eq H h0 hT hcc hw, integral_map hh.measurable.aemeasurable
      hf'.measurable.aestronglyMeasurable]
  simp only [key _ (hv.2.1 _).1, key u hv.1]
  exact dir_tendsto H hk hF (mov_mvU_comp h0 (mov_of_moving hv))
    (fun n => mvU_valid h0 (hv.2.1 n).1) (hf'.comp hh) fun d => hC _

end IGBlueprint.Lib.N8_1Fin
