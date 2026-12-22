import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N24_5H

/-!
# Companion of node 28.4: rotation invariance of the whole-plane path

`eta_rotate`: adding a constant to the driver of a generated plane ray rotates its trace.
`rayLaw_rotate`: the law of the trace of the whole-plane path is rotation invariant.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0
open QuantumZipper.RS (CPath)

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem finiteExteriorTip_eq {a : PlaneRay} {s t : ℝ} (hst : s ≤ t) :
    finiteExteriorTip a.U s t =
      (Real.exp s : ℂ) * (radialTip (exteriorDriver a.U s) (t - s).toNNReal)⁻¹ := by
  have hu : s + ((t - s).toNNReal : ℝ) = t := by rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)]; ring
  unfold finiteExteriorTip finiteExterior radialTip
  simp only [exteriorDriver, hu]

theorem exteriorDriver_generated {a : PlaneRay} (ha : a.generated) (s : ℝ) (u : ℝ≥0) :
    diskGenerated (exteriorDriver a.U s) u :=
  (diskGenerated_of_cis (inward_cis_exteriorDriver a s) u).1
    (((ha (s+u)).2.2.2 s (by linarith [u.coe_nonneg])).2.2.2 u le_rfl).1

theorem eta_rotate {a b : PlaneRay} (ha : a.generated) (hb : b.generated) {c : ℝ}
    (hU : ∀ t, b.U t = a.U t + c) (t : ℝ) : b.η t = cis c * a.η t := by
  have hd (s : ℝ) : exteriorDriver b.U s = fun u => -c + exteriorDriver a.U s u := by
    funext u; simp only [exteriorDriver, hU]; ring
  have hUa : Continuous a.U := N24_5.continuous_U_of_generated ha
  have hfin (s : ℝ) (hst : s ≤ t) : finiteExteriorTip b.U s t = cis c * finiteExteriorTip a.U s t := by
    rw [finiteExteriorTip_eq hst, finiteExteriorTip_eq hst, hd s,
      N20_1.radialTip_rotate (continuous_exteriorDriver hUa s) (exteriorDriver_generated ha s _) (-c)
        (hd s ▸ exteriorDriver_generated hb s _), mul_inv]
    have h1 : (cis (-c))⁻¹ = cis c := by
      rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_left]
      rw [cis_mul_cis]; simp [cis]
    rw [h1]; ring
  have hle (s : ℝ) (hst : s ≤ t) : ‖b.η t - cis c * a.η t‖ ≤ 10 * Real.exp s := by
    have h1 := trace_finiteExteriorTip_distance hb hst
    have h2 := trace_finiteExteriorTip_distance ha hst
    rw [hfin s hst] at h1
    calc ‖b.η t - cis c * a.η t‖ = ‖(b.η t - cis c * finiteExteriorTip a.U s t) -
          cis c * (a.η t - finiteExteriorTip a.U s t)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 5 * Real.exp s + 5 * Real.exp s := by
        refine add_le_add h1 ?_
        rw [norm_mul, ArcNonconstancy.norm_cis, one_mul]; exact h2
      _ = _ := by ring
  have hlim : Tendsto (fun s : ℝ => 10 * Real.exp s) atBot (𝓝 0) := by
    have := Real.tendsto_exp_atBot.const_mul 10
    rwa [mul_zero] at this
  have h0 : ‖b.η t - cis c * a.η t‖ ≤ 0 :=
    ge_of_tendsto hlim ((eventually_le_atBot t).mono hle)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- The driver of the construction with a rotated seed. -/
theorem raw_rotate (q ρ μ α : ℝ) (x : EntranceSample) : ∃ c : ℝ, cis c = cis α ∧ ∀ t,
    (rawEntranceRay q ρ μ (x.1, x.2 + (α : AddCircle fullTurn))).U t =
      (rawEntranceRay q ρ μ x).U t + c := by
  let X := entranceGap q ρ μ bilateralNoise x.1
  let B := fun t => bilateralNoise t x.1
  let θ := phaseAngle x.2
  let θ' := phaseAngle (x.2 + (α : AddCircle fullTurn))
  have hθ : cis θ' = cis (θ + α) := by
    rw [← circlePhase_coe, ← circlePhase_coe, AddCircle.coe_add]
    dsimp [θ, θ']
    rw [phaseAngle_coe, phaseAngle_coe]
  let A := phaseDriver q ρ μ θ B X
  let A' := phaseDriver q ρ μ θ' B X
  have hA (t : ℝ) : A' t = A t + (θ' - θ) := by dsimp [A, A', phaseDriver]; ring
  refine ⟨fracTurn (A' 0) - fracTurn (A 0), ?_, fun t => ?_⟩
  · have h1 : cis (θ' - θ) = cis α := by
      rw [sub_eq_add_neg, ← cis_mul_cis, hθ, cis_mul_cis]; congr 1; ring
    rw [sub_eq_add_neg, ← cis_mul_cis, cis_fracTurn_view]
    have h2 : cis (-fracTurn (A 0)) = cis (-A 0) := by
      have h3 : cis (fracTurn (A 0)) * cis (-fracTurn (A 0)) = cis (A 0) * cis (-A 0) := by
        rw [cis_mul_cis, cis_mul_cis, add_neg_cancel, add_neg_cancel]
      rw [cis_fracTurn_view] at h3
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) h3
    rw [h2, cis_mul_cis, hA, ← h1]; congr 1; ring
  · change A' t + fracTurn (A' 0) - A' 0 = (A t + fracTurn (A 0) - A 0) + _
    rw [hA t, hA 0]; ring

theorem measurable_eta : Measurable PlaneRay.η := Measurable.of_eval fun t => N24_5.measurable_rayη t

/-- **The law of the trace is rotation invariant.** -/
theorem rayLaw_rotate {p : Seed} (hp : p.good) (α : ℝ) :
    p.rayLaw.map (fun e t => cis α * e.η t) = p.rayLaw.map PlaneRay.η := by
  obtain ⟨W, hWp, hB, hW₀⟩ := RadTransfer.exists_wiener
  let _ : IsProbabilityMeasure W := hWp
  let _ : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  obtain ⟨R, hm, hc, he, -, hg⟩ := exists_entranceRay_version (μ := p.μ) hp.1 hp.2 hB hW₀
  let Q := (W.prod W).prod circleAngleLaw
  have hlaw : p.rayLaw = Q.map R := planeLaw_unique hp.1 hp.2 (N24_5.planeLaw_rayLaw hp)
    (entranceRay_planeLaw hp.1 hp.2 hB hW₀ hm hc he hg)
  let F : EntranceSample → ℝ → ℂ := fun x => (rawEntranceRay p.q p.ρ p.μ x).η
  have hF : Measurable F := (rawEntranceRay_measurable_paths hp.2).2.2
  let T : EntranceSample → EntranceSample := fun x => (x.1, x.2 + (α : AddCircle fullTurn))
  have hT : MeasurePreserving T Q Q :=
    (MeasurePreserving.id (W.prod W)).prod ⟨measurable_id.add_const _, circleAngleLaw_shift _⟩
  have hgen := rawEntranceRay_ae_generated (μ := p.μ) hp.1 hp.2 hB
  have hgen' := hT.quasiMeasurePreserving.ae hgen
  have hrot : ∀ᵐ x ∂Q, F (T x) = fun t => cis α * F x t := by
    filter_upwards [hgen, hgen'] with x h1 h2
    obtain ⟨c, hcα, hU⟩ := raw_rotate p.q p.ρ p.μ α x
    funext t
    rw [← hcα]
    exact eta_rotate h1.1 h2.1 hU t
  have hmul : Measurable fun (f : ℝ → ℂ) t => cis α * f t :=
    Measurable.of_eval fun t => (measurable_pi_apply t).const_mul _
  have hη : p.rayLaw.map PlaneRay.η = Q.map F := by
    rw [hlaw, Measure.map_map measurable_eta hm]
    exact Measure.map_congr (he.mono fun x hx => congrArg PlaneRay.η hx)
  calc p.rayLaw.map (fun e t => cis α * e.η t)
      = (p.rayLaw.map PlaneRay.η).map (fun (f : ℝ → ℂ) t => cis α * f t) :=
        (Measure.map_map hmul measurable_eta).symm
    _ = Q.map (fun x t => cis α * F x t) := by rw [hη, Measure.map_map hmul hF]; rfl
    _ = Q.map (F ∘ T) := (Measure.map_congr hrot).symm
    _ = Q.map F := by rw [← Measure.map_map hF hT.measurable, hT.map_eq]
    _ = _ := hη.symm

/-- The law of the trace is scale invariant up to a change of clock. -/
theorem rayLaw_scale {p : Seed} (hp : p.good) (s : ℝ) :
    p.rayLaw.map (fun e t => (Real.exp (-s) : ℂ) * e.η (t + s)) = p.rayLaw.map PlaneRay.η := by
  have h := ((N24_5.planeLaw_rayLaw hp).2.2 s).1
  conv_rhs => rw [← h]
  rw [Measure.map_map measurable_eta (N24_5.measurable_viewedAt s)]
  rfl

end IGBlueprint.Lib.N28_4Fin
