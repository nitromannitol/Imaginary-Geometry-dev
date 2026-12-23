import IGBlueprint.Lib.N28_4FinRot
import IGBlueprint.Lib.N24_5Closed
import IGBlueprint.Lib.N24_4View

/-!
# Node 50.2, step `LowStep`: the rotation of a plane ray

`rot α e`: the ray `e` turned by the angle `α`, with the normalized driver. `rot_law`: the law of the ray is invariant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin.LowY
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N28_4Fin
open QuantumZipper.RS (CPath)

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

/-- The ray turned by the angle `α`. -/
def rot (α : ℝ) (e : PlaneRay) : PlaneRay := ⟨fun s => fracTurn (e.U 0 + α) + (e.U s - e.U 0), e.X, fun s => cis α * e.η s⟩

theorem rot_normalized (α : ℝ) (e : PlaneRay) : (rot α e).normalized := by
  show fracTurn (e.U 0 + α) + (e.U 0 - e.U 0) = fracTurn (fracTurn (e.U 0 + α) + (e.U 0 - e.U 0))
  rw [sub_self, add_zero]
  exact (N24_5Scale.fracTurn_congr (N24_5Scale.cis_fracTurn _)).symm

theorem cis_neg_mul (α : ℝ) : cis (-α) * cis α = 1 := by rw [cis_mul_cis, neg_add_cancel]; simp [cis]
theorem cis_mul_neg (α : ℝ) : cis α * cis (-α) = 1 := by rw [cis_mul_cis, add_neg_cancel]; simp [cis]
theorem cis_ne (α : ℝ) : cis α ≠ 0 := Complex.exp_ne_zero _

theorem rot_U (α : ℝ) (e : PlaneRay) : ∃ n : ℤ, ∀ s, (rot α e).U s = e.U s + α + 2 * π * n := by
  obtain ⟨n, h⟩ := Complex.exp_eq_exp_iff_exists_int.mp (N24_5Scale.cis_fracTurn (e.U 0 + α))
  refine ⟨n, fun s => ?_⟩
  have he := congrArg Complex.im h
  norm_num [Complex.mul_re, Complex.mul_im] at he
  show fracTurn (e.U 0 + α) + (e.U s - e.U 0) = _
  linarith

theorem cis_rot (α : ℝ) (e : PlaneRay) (s : ℝ) : cis ((rot α e).U s) = cis α * cis (e.U s) := by
  obtain ⟨n, h⟩ := rot_U α e
  rw [h, ← cis_mul_cis, ← cis_mul_cis, N21_2.cis_int, mul_one, mul_comm]

theorem rot_undo {e : PlaneRay} (he : e.normalized) (α : ℝ) : rot (-α) (rot α e) = e := by
  have h0 : (rot α e).U 0 = fracTurn (e.U 0 + α) := by show _ + (_ - _) = _; rw [sub_self, add_zero]
  have h1 : fracTurn ((rot α e).U 0 + -α) = e.U 0 := by
    refine Eq.trans (N24_5Scale.fracTurn_congr ?_) he.symm
    rw [← cis_mul_cis, cis_rot, mul_assoc, mul_comm (cis α), mul_assoc, cis_neg_mul, mul_one]
  cases e with | mk U X η => ?_
  refine (PlaneRay.mk.injEq ..).mpr ⟨funext fun s => ?_, rfl, funext fun s => ?_⟩
  · rw [h1]
    show U 0 + ((rot α ⟨U, X, η⟩).U s - (rot α ⟨U, X, η⟩).U 0) = U s
    show U 0 + (_ + (U s - U 0) - (_ + (U 0 - U 0))) = U s
    ring
  · show cis (-α) * (cis α * η s) = η s
    rw [← mul_assoc, cis_neg_mul, one_mul]

theorem measurable_rot (α : ℝ) : Measurable (rot α) := by
  have hO : Measurable fun a : PlaneRay =>
      (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
    Measurable.of_comap_le le_rfl
  have hU : Measurable fun a : PlaneRay => a.U := measurable_fst.comp hO
  have hX : Measurable fun a : PlaneRay => a.X := measurable_fst.comp (measurable_snd.comp hO)
  have hη : Measurable fun a : PlaneRay => a.η :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hO))
  have hF1 : Measurable fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hO)))
  have hF2 : Measurable fun a : PlaneRay => decide (Continuous a.X) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hO)))
  have hfr : Measurable fracTurn := Complex.measurable_arg.comp N21_2.continuous_cis.measurable
  refine measurable_comap_iff.2 ?_
  have cU : ∀ a : PlaneRay, Continuous (rot α a).U ↔ Continuous a.U := fun a => by
    constructor
    · intro hc
      have e : a.U = fun s => (rot α a).U s - fracTurn (a.U 0 + α) + a.U 0 := by
        funext s; simp only [rot]; ring
      rw [e]
      exact (hc.sub continuous_const).add continuous_const
    · intro hc
      show Continuous fun s => fracTurn (a.U 0 + α) + (a.U s - a.U 0)
      fun_prop
  have cη : ∀ a : PlaneRay, Continuous (rot α a).η ↔ Continuous a.η := fun a => by
    constructor
    · intro hc
      have e : a.η = fun s => cis (-α) * (rot α a).η s := by
        funext s
        show _ = cis (-α) * (cis α * a.η s)
        rw [← mul_assoc, cis_neg_mul, one_mul]
      rw [e]
      exact continuous_const.mul hc
    · intro hc
      show Continuous fun s => cis α * a.η s
      fun_prop
  have e : (fun a : PlaneRay => ((rot α a).U, (rot α a).X, (rot α a).η,
      decide (Continuous (rot α a).U ∧ Continuous (rot α a).η), decide (Continuous (rot α a).X))) = fun a : PlaneRay =>
      ((rot α a).U, (rot α a).X, (rot α a).η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) := by
    funext a
    simp only [cU, cη]; rfl
  change Measurable fun a : PlaneRay => ((rot α a).U, (rot α a).X, (rot α a).η,
      decide (Continuous (rot α a).U ∧ Continuous (rot α a).η), decide (Continuous (rot α a).X))
  rw [e]
  refine Measurable.prodMk ?_ (Measurable.prodMk hX (Measurable.prodMk ?_ (hF1.prodMk hF2)))
  · refine Measurable.of_eval fun s => ?_
    show Measurable fun a : PlaneRay => fracTurn (a.U 0 + α) + (a.U s - a.U 0)
    exact (hfr.comp (((measurable_pi_apply 0).comp hU).add_const α)).add
      (((measurable_pi_apply s).comp hU).sub ((measurable_pi_apply 0).comp hU))
  · refine Measurable.of_eval fun s => ?_
    exact ((measurable_pi_apply s).comp hη).const_mul (cis α)

/-- **The law of the ray is rotation invariant.** -/
theorem rot_law {p : Seed} (hp : p.good) (α : ℝ) : p.rayLaw.map (rot α) = p.rayLaw := by
  obtain ⟨W, hWp, hB, hW₀⟩ := RadTransfer.exists_wiener
  let _ : IsProbabilityMeasure W := hWp
  let _ : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  obtain ⟨R, hm, hc, he, -, hg⟩ := exists_entranceRay_version (μ := p.μ) hp.1 hp.2 hB hW₀
  let Q := (W.prod W).prod circleAngleLaw
  have hlaw : p.rayLaw = Q.map R := planeLaw_unique hp.1 hp.2 (N24_5.planeLaw_rayLaw hp)
    (entranceRay_planeLaw hp.1 hp.2 hB hW₀ hm hc he hg)
  let T : EntranceSample → EntranceSample := fun x => (x.1, x.2 + (α : AddCircle fullTurn))
  have hT : MeasurePreserving T Q Q :=
    (MeasurePreserving.id (W.prod W)).prod ⟨measurable_id.add_const _, circleAngleLaw_shift _⟩
  have hgR : ∀ᵐ x ∂Q, (R x).generated ∧ Continuous (R x).X ∧ (R x).U 0 = fracTurn ((R x).U 0) := ae_of_ae_map hm.aemeasurable hg
  have hrot : ∀ᵐ x ∂Q, R (T x) = rot α (R x) := by
    filter_upwards [he, hT.quasiMeasurePreserving.ae he, hgR, hT.quasiMeasurePreserving.ae hgR] with x h1 h2 h3 h4
    obtain ⟨c, hcα, hU⟩ := raw_rotate p.q p.ρ p.μ α x
    have hU' : ∀ t, (R (T x)).U t = (R x).U t + c := fun t => by rw [h1, h2]; exact hU t
    have hη := eta_rotate h3.1 h4.1 hU'
    have hX : (R (T x)).X = (R x).X := by rw [h1, h2]; rfl
    have h0 : (R (T x)).U 0 = fracTurn ((R x).U 0 + α) := by
      rw [h4.2.2]
      refine N24_5Scale.fracTurn_congr ?_
      rw [hU', ← cis_mul_cis, ← cis_mul_cis, hcα]
    have e1 : (R (T x)).U = (rot α (R x)).U := funext fun t => by
      show _ = fracTurn ((R x).U 0 + α) + ((R x).U t - (R x).U 0)
      rw [← h0, hU', hU']; ring
    have e2 : (R (T x)).η = (rot α (R x)).η := funext fun t => by rw [hη t, hcα]; rfl
    generalize R (T x) = a at *
    cases a
    exact (PlaneRay.mk.injEq ..).mpr ⟨e1, hX, e2⟩
  rw [hlaw, Measure.map_map (measurable_rot α) hm]
  calc Q.map (rot α ∘ R) = Q.map (R ∘ T) := (Measure.map_congr hrot).symm
    _ = Q.map R := by rw [← Measure.map_map hm hT.measurable, hT.map_eq]

end IGBlueprint.Lib.N50_2Fin.LowY
