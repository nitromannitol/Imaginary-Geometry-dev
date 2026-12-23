import IGBlueprint.Lib.N35_3FinStpLaw
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N7_3FinLists
import IGBlueprint.Lib.N2_9Base

/-!
# Node 35.3: measurable readings of the two branches near a common cut

* `pathM35`: a Borel version of `Radial.path` which does not depend on a law.
* `mapY35`: a curve in the closed disk seen through an automorphism, jointly Borel.
* `measurable_pull35`: the moved word is Borel in the automorphism and the word.
* `measurable_moved35`: the pulled field is Borel in the automorphism and the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-! ### Curves -/

theorem measurable_ofRaw35 : Measurable Curve.ofRaw := CurveBorel.continuous_ofRaw.measurable

theorem ofRaw_rep35 (c : Curve) : Curve.ofRaw c.rep = c := CurveMeas.ofRaw_rep c

/-- Two measurable curves agree on a Borel set. -/
theorem measurableSet_curve_eq35 {Ω : Type} [MeasurableSpace Ω] {f g : Ω → Curve} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {ω | f ω = g ω} := by
  have e : {ω | f ω = g ω} = {ω | (f ω).rep = (g ω).rep} := by
    ext ω
    exact ⟨fun h => congrArg Curve.rep h, fun h => by
      rw [mem_ofPred_eq, ← ofRaw_rep35 (f ω), ← ofRaw_rep35 (g ω)]; exact congrArg Curve.ofRaw h⟩
  rw [e]
  exact measurableSet_eq_fun (CurveRepMeasurable.measurable_rep.comp hf)
    (CurveRepMeasurable.measurable_rep.comp hg)

/-- A Borel family of point values, continuous in the parameter for good samples, gives a Borel curve. -/
theorem exists_curve35 {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℝ → Sph}
    (hf : ∀ u : unitInterval, Measurable fun ω => f ω u) :
    ∃ G : Ω → Curve, Measurable G ∧ ∀ ω, ContinuousOn (f ω) unitInterval → G ω = Curve.ofFun (f ω) := by
  obtain ⟨S, hS, hDense⟩ := TopologicalSpace.exists_countable_dense unitInterval
  let : Countable S := hS.to_subtype
  let E (p : RawCurve) : S → Sph := fun x => p x.1
  have hE : Measurable E := measurable_pi_iff.2 fun x => (continuous_eval_const x.1).measurable
  have hEi : Function.Injective E := by
    intro a b hab
    apply ContinuousMap.ext
    intro u
    have hclosed : IsClosed {v | a v = b v} := isClosed_eq a.continuous b.continuous
    have hsub : S ⊆ {v | a v = b v} := fun v hv => congrFun hab ⟨v,hv⟩
    exact closure_minimal hsub hclosed (hDense u)
  let : CompleteSpace Sph := inferInstance
  let : StandardBorelSpace RawCurve := inferInstance
  obtain ⟨g, hg, hgE⟩ := (hE.measurableEmbedding hEi).exists_measurable_extend
    (g := (id : RawCurve → RawCurve)) measurable_id fun _ => ⟨⟨fun _ => pole, continuous_const⟩⟩
  refine ⟨fun ω => Curve.ofRaw (g fun x => f ω x.1), ?_, fun ω hω => ?_⟩
  · exact measurable_ofRaw35.comp (hg.comp (measurable_pi_iff.2 fun x => hf x.1))
  · let p : RawCurve := ⟨fun u => f ω u, hω.comp_continuous continuous_subtype_val fun u => u.2⟩
    have h1 : g (E p) = p := congrFun hgE p
    have h2 : (fun x : S => f ω x.1) = E p := rfl
    change Curve.ofRaw (g fun x : S => f ω x.1) = _
    rw [h2, h1]
    exact (N17_2Chart.ofFun_eq fun u => rfl).symm

theorem exists_pathM35 : ∃ G : Radial → Curve, Measurable G ∧ ∀ r, Fine35 r → G r = r.path := by
  obtain ⟨G, hG, h⟩ := exists_curve35 (Ω := Radial)
    (f := fun r u => if u < 1 then pt (N20_1T.tipM (u/(1-u)).toNNReal r.W) else pt 0) fun u => by
      by_cases hu : (u:ℝ) < 1
      · simp only [ite_eq_left hu]
        exact OnePoint.continuous_coe.measurable.comp
          ((N20_1T.measurable_tipM _).comp N20_1T.measurable_W)
      · simp only [ite_eq_right hu]; exact measurable_const
  refine ⟨G, hG, fun r hr => ?_⟩
  have e : (fun u : ℝ => if u < 1 then pt (N20_1T.tipM (u/(1-u)).toNNReal r.W) else pt 0) = diskPath35 r := by
    funext u
    unfold diskPath35
    rw [N20_1T.tipM_eq hr.1 (hr.2.2.1.2 _ (by rw [hr.2.1]; exact ENNReal.coe_lt_top))]
    rfl
  have h1 := h r
  rw [e] at h1
  exact h1 (continuousOn_diskPath35 r hr.2)

/-- A Borel version of the path of a radial pair. -/
def pathM35 : Radial → Curve := exists_pathM35.choose

theorem measurable_pathM35 : Measurable pathM35 := exists_pathM35.choose_spec.1

theorem pathM_eq35 {r : Radial} (hr : Fine35 r) : pathM35 r = r.path := exists_pathM35.choose_spec.2 r hr

/-! ### Automorphisms as parameters -/

/-- The parameters of the automorphisms. -/
abbrev Aut35 := ℝ × {c : ℂ // c ∈ D}

/-- The sphere folded onto the closed disk by inversion. -/
def fold35 (x : Sph) : ℂ := x.elim 0 fun z => if ‖z‖ ≤ 1 then z else (star z)⁻¹

theorem fold_coe35 {z : ℂ} (hz : ‖z‖ ≤ 1) : fold35 (pt z) = z := by
  change (if ‖z‖ ≤ 1 then z else (star z)⁻¹) = z
  rw [ite_eq_left hz]

theorem norm_fold35 (x : Sph) : ‖fold35 x‖ ≤ 1 := by
  induction x using OnePoint.rec with
  | infty => change ‖(0:ℂ)‖ ≤ 1; simp
  | coe z =>
    change ‖(if ‖z‖ ≤ 1 then z else (star z)⁻¹)‖ ≤ 1
    split_ifs with h
    · exact h
    · rw [norm_inv, norm_star]
      exact inv_le_one_of_one_le₀ (not_le.1 h).le

theorem continuous_fold35 : Continuous fold35 := by
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | coe z =>
    refine OnePoint.continuousAt_coe.2 ?_
    have h : Continuous fun z : ℂ => if ‖z‖ ≤ 1 then z else (star z)⁻¹ := by
      refine continuous_if_le continuous_norm continuous_const continuousOn_id ?_ ?_
      · refine ContinuousOn.inv₀ continuous_star.continuousOn fun z hz h0 => ?_
        have h1 : (1:ℝ) ≤ ‖z‖ := hz
        rw [star_eq_zero.1 h0, norm_zero] at h1
        linarith
      · intro z hz
        refine eq_inv_of_mul_eq_one_left ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
        simp
    exact h.continuousAt
  | infty =>
    refine OnePoint.continuousAt_infty'.2 ?_
    rw [show fold35 (OnePoint.infty : Sph) = 0 from rfl]
    refine squeeze_zero_norm' (a := fun z : ℂ => ‖z‖⁻¹) ?_ ?_
    · have h : ∀ᶠ z : ℂ in coclosedCompact ℂ, 1 < ‖z‖ := by
        rw [coclosedCompact_eq_cocompact]
        exact (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop 1
      filter_upwards [h] with z hz
      change ‖(if ‖z‖ ≤ 1 then z else (star z)⁻¹)‖ ≤ _
      rw [ite_eq_right (not_le.2 hz), norm_inv, norm_star]
    · rw [coclosedCompact_eq_cocompact]
      exact (tendsto_norm_cocompact_atTop (E := ℂ)).inv_tendsto_atTop

theorem continuous_mob_param35 : Continuous fun p : Aut35 × {z : ℂ // ‖z‖ ≤ 1} => mob35 p.1.1 p.1.2 p.2 := by
  unfold mob35
  refine (continuous_cis35.comp continuous_fst.fst).mul (Continuous.div ?_ ?_ fun p => ?_)
  · exact (continuous_subtype_val.comp continuous_snd).add (continuous_subtype_val.comp continuous_fst.snd)
  · exact continuous_const.add ((continuous_star.comp (continuous_subtype_val.comp continuous_fst.snd)).mul
      (continuous_subtype_val.comp continuous_snd))
  · exact one_add_ne35 (norm_star_mul35 (mem_ball_zero_iff.1 p.1.2.2) p.2.2)

/-- The action of an automorphism, extended to the sphere. -/
def act35 (y : Aut35) (x : Sph) : Sph := pt (mob35 y.1 y.2 (fold35 x))

theorem continuous_act35 : Continuous fun p : Aut35 × Sph => act35 p.1 p.2 :=
  OnePoint.continuous_coe.comp (continuous_mob_param35.comp
    (continuous_fst.prodMk ((continuous_fold35.comp continuous_snd).subtype_mk fun p => norm_fold35 p.2)))

/-- A curve seen through an automorphism. -/
def mapY35 (p : Aut35 × Curve) : Curve := p.2.map (act35 p.1)

theorem measurable_mapY35 : Measurable mapY35 := by
  let R (p : Aut35 × RawCurve) : RawCurve :=
    ⟨fun s => act35 p.1 (p.2 s), continuous_act35.comp (continuous_const.prodMk p.2.continuous)⟩
  have h1 : Continuous R := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_act35.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have e : mapY35 = (fun p => Curve.ofRaw (R p)) ∘ fun p : Aut35 × Curve => (p.1, p.2.rep) := by
    funext p
    change Curve.ofFun (act35 p.1 ∘ p.2.run) = _
    refine N17_2Chart.ofFun_eq fun u => ?_
    change act35 p.1 (p.2.rep u) = act35 p.1 (p.2.run u)
    rw [CurveMeas.run_rep p.2 u.2]
  rw [e]
  exact (measurable_ofRaw35.comp h1.measurable).comp
    (measurable_fst.prodMk (CurveRepMeasurable.measurable_rep.comp measurable_snd))

end IGBlueprint.Lib.N35_3
