import IGBlueprint.Lib.N25_2
import LQGMetric.Papers.MQ.ZBCM

/-!
# Node 25.2, (R3): Cameron–Martin for the Dirichlet field

For a zero-boundary field `h` on an admissible nonempty window `W` and `f` smooth with compact
support in `W`, the laws of `h + f` and `h` on `Fld W` are equivalent (`equivalent_shift_zb`).

Route: Leo's `LQGMetric.MQ.map_tiltMeasure_cmSigma` (the law of the shifted pairings is the law of
the pairings under the tilt `exp(⟨h, −Δf/2π⟩ − (f,f)_∇/2) · P`); a tilt by a positive density is
equivalent to `P`; the cylinder σ-algebra of `Fld W` is the pull-back of the product σ-algebra by
the pairings, so equivalence of the laws of the pairings is equivalence on `Fld W` (`ac_of_map_ev`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N25_2

open LQGMetric QuantumZipper.CameronMartin

variable {W : Window}

/-- The distribution of a locally integrable function. -/
theorem regular_apply {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points W)) (φ : Test W) :
    regular W f φ = ∫ z, f z * φ z := by
  have hex : ∃ k : Fld W, ∀ φ : Test W, k φ = ∫ z, f z * φ z :=
    ⟨Distribution.ofFun W f volume ⊤, fun φ => by
      rw [Distribution.ofFun_apply hf]
      simp only [smul_eq_mul, mul_comm]⟩
  unfold regular
  exact Classical.epsilon_spec hex φ

/-- The pairings of a field. -/
def ev (T : Fld W) : Test W → ℝ := fun φ => T φ

theorem measurable_ev : Measurable (ev (W := W)) := fun _ hs => ⟨_, hs, rfl⟩

/-- The cylinder σ-algebra is pulled back by the pairings. -/
theorem ac_of_map_ev {μ ν : Measure (Fld W)} (h : μ.map ev ≪ ν.map ev) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hνs => ?_
  rcases hs with ⟨B, hB, rfl⟩
  have h1 : ν.map ev B = ν (ev ⁻¹' B) := Measure.map_apply measurable_ev hB
  have h2 : μ.map ev B = μ (ev ⁻¹' B) := Measure.map_apply measurable_ev hB
  show μ (ev ⁻¹' B) = 0
  rw [← h2]
  exact h (by rw [h1]; exact hνs)

theorem measurable_add_fld (c : Fld W) : Measurable fun T : Fld W => T + c :=
  measurable_distOn_iff.2 fun φ => (measurable_distOn_apply φ).add_const (c φ)

/-- **Cameron–Martin for the Dirichlet field** on `Fld W`. -/
theorem equivalent_shift_zb (hadm : ZBAdmissible W) (hne : (points W).Nonempty)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld W}
    (hh : IsZeroBoundaryGFF W h P) (f : MarkovZB.zsSub (W : Set ℂ)) :
    Equivalent ((P.map h).map (· + regular W f.1)) (P.map h) := by
  set X : Test W → Ω → ℝ := fun φ ω => h ω φ with hXdef
  have hX : IsZBGFFProcess W X P := hh.process
  have hloc : LocallyIntegrableOn f.1 (points W) :=
    f.2.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hadd := measurable_add_fld (regular W f.1)
  have hpath : Measurable fun ω (j : Test W) => X j ω := measurable_ev.comp hh.measurable
  have L1 : ((P.map h).map (· + regular W f.1)).map ev =
      P.map (fun ω j => X j ω + ∫ x, f.1 x * j x) := by
    rw [Measure.map_map measurable_ev hadd, Measure.map_map (measurable_ev.comp hadd)
      hh.measurable]
    congr 1
    funext ω j
    show (h ω + regular W f.1) j = h ω j + ∫ x, f.1 x * j x
    rw [show (h ω + regular W f.1) j = h ω j + regular W f.1 j from rfl, regular_apply hloc]
  have L2 : (P.map h).map ev = P.map (fun ω j => X j ω) := by
    rw [Measure.map_map measurable_ev hh.measurable]
    rfl
  have hcm := MQ.map_tiltMeasure_cmSigma hadm hne hX f
  have hdens : Measurable fun ω => ((tiltDensity X P (MQ.cmSigma f) ω).toNNReal : ℝ≥0∞) :=
    (measurable_tiltDensity hX.gaussian hX.measurable _).real_toNNReal.coe_nnreal_ennreal
  have hT1 : tiltMeasure X P (MQ.cmSigma f) ≪ P := withDensity_absolutelyContinuous _ _
  have hT2 : P ≪ tiltMeasure X P (MQ.cmSigma f) :=
    withDensity_absolutelyContinuous' hdens.aemeasurable
      (Filter.Eventually.of_forall fun ω => by
        simp only [ne_eq, ENNReal.coe_eq_zero, Real.toNNReal_eq_zero, not_le]
        exact Real.exp_pos _)
  refine ⟨ac_of_map_ev ?_, ac_of_map_ev ?_⟩
  · rw [L1, L2, ← hcm]
    exact hT1.map hpath
  · rw [L1, L2, ← hcm]
    exact hT2.map hpath

end IGBlueprint.Lib.N25_2
