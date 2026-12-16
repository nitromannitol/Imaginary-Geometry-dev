import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Glue
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Derivatives

/-!
# Node 17.2: the reversed law is dilation invariant

Item 3 of report 1691. Reversal of raw curves `p ↦ p ∘ σ` does not increase `matchCost`, so
`Curve.rev` is `1`-Lipschitz for `fd` and `(Curve.ofRaw p).rev = Curve.ofRaw (p ∘ σ)`.
With `exchange ∘ dilation a⁻¹ = dilation a ∘ exchange` this gives
`(changeEnds c).map (dilation a) = changeEnds (c.map (dilation a⁻¹))`, hence `reverseLaw_dil`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory unitInterval

namespace IGBlueprint.Lib.N17_2Rev

open IGBlueprint IGBlueprint.Lib.N17_2Chart

/-! ### Reversal of raw curves -/

/-- The reversed raw curve. -/
def revRaw (p : RawCurve) : RawCurve := p.comp ⟨σ, continuous_symm⟩

theorem revRaw_apply (p : RawCurve) (u : unitInterval) : revRaw p u = p (σ u) := rfl

/-- Conjugation of a matching by the reversal. -/
def conjIso (e : unitInterval ≃o unitInterval) : unitInterval ≃o unitInterval where
  toFun u := σ (e (σ u))
  invFun u := σ (e.symm (σ u))
  left_inv u := by simp [symm_symm]
  right_inv u := by simp [symm_symm]
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk]
    rw [symm_le_symm, e.le_iff_le, symm_le_symm]

theorem matchCost_revRaw_le (p q : RawCurve) : matchCost (revRaw p) (revRaw q) ≤ matchCost p q := by
  by_contra h
  push_neg at h
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt h
  have h1 : CurveBorel.mc (revRaw p) (revRaw q) (conjIso e) ≤ CurveBorel.mc p q e :=
    CurveBorel.mc_le _ _ _ fun u => by
      have h2 := CurveBorel.le_mc p q e (σ u)
      have e2 : revRaw q (conjIso e u) = q (e (σ u)) := by
        show q (σ (σ (e (σ u)))) = q (e (σ u))
        rw [symm_symm]
      rw [revRaw_apply, e2]
      exact h2
  linarith [CurveBorel.matchCost_le_mc (revRaw p) (revRaw q) (conjIso e)]

theorem matchCost_rep_ofRaw (p : RawCurve) : matchCost (Curve.ofRaw p).rep p = 0 := by
  rw [← CurveBorel.fd_ofRaw, ofRaw_rep]
  exact dist_self (Curve.ofRaw p)

theorem rev_eq (c : Curve) : c.rev = Curve.ofRaw (revRaw c.rep) := by
  show c.part 1 0 = _
  rw [N17_2Glue.part_eq]
  congr 1
  ext s
  rw [N17_2Glue.partRaw_apply, revRaw_apply, ← run_coe, coe_symm_eq]
  congr 1
  ring

theorem rev_ofRaw (p : RawCurve) : (Curve.ofRaw p).rev = Curve.ofRaw (revRaw p) := by
  rw [rev_eq]
  exact Quot.sound (le_antisymm ((matchCost_revRaw_le _ _).trans (matchCost_rep_ofRaw p).le)
    (CurveBorel.matchCost_nonneg _ _))

theorem dist_rev_le (a b : Curve) : dist a.rev b.rev ≤ dist a b := by
  rw [rev_eq, rev_eq, CurveBorel.dist_ofRaw]
  refine (matchCost_revRaw_le _ _).trans (le_of_eq ?_)
  rw [← CurveBorel.dist_ofRaw, ofRaw_rep, ofRaw_rep]

theorem continuous_rev : Continuous Curve.rev :=
  (LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one, one_mul]
    exact dist_rev_le a b).continuous

/-! ### `exchange` and dilations -/

theorem continuous_dilation_neg_one : Continuous (dilation (-1)) := by
  refine OnePoint.continuous_map (continuous_const.mul continuous_id) ?_
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  simpa using tendsto_norm_cobounded_atTop (E := ℂ)

theorem continuous_exchange : Continuous exchange :=
  continuous_dilation_neg_one.comp SphereTopology.continuous_invert

theorem continuous_dilation {a : ℝ} (ha : 0 < a) : Continuous (dilation a) := by
  rw [dilation_eq]
  exact continuous_aff ha 0

theorem dilation_exchange {a : ℝ} (ha : 0 < a) (x : Sph) :
    dilation a (exchange x) = exchange (dilation a⁻¹ x) := by
  have hdil : ∀ (b : ℝ) (z : ℂ), dilation b (pt z) = pt ((b : ℂ) * z) := fun _ _ => rfl
  have hdilp : ∀ b : ℝ, dilation b pole = pole := fun _ => rfl
  have hex : ∀ y : Sph, exchange y = dilation (-1) (invert y) := fun _ => rfl
  induction x using OnePoint.rec with
  | infty =>
    rw [show (OnePoint.infty : Sph) = pole from rfl, hex, hex, hdilp, SphereTopology.invert_pole,
      hdil, hdil]
    simp
  | coe z =>
    rw [show (z : Sph) = pt z from rfl]
    by_cases hz : z = 0
    · subst hz
      rw [hex, hex, hdil a⁻¹ 0, mul_zero, SphereTopology.invert_pt_zero, hdilp, hdilp]
    · have hz' : ((a⁻¹ : ℝ) : ℂ) * z ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (inv_pos.2 ha).ne') hz
      rw [hex, hex, SphereTopology.invert_pt_of_ne hz, hdil a⁻¹ z,
        SphereTopology.invert_pt_of_ne hz']
      simp only [hdil]
      congr 1
      push_cast
      rw [mul_inv, inv_inv]
      ring

theorem changeEnds_dil {a : ℝ} (ha : 0 < a) (c : Curve) :
    (changeEnds c).map (dilation a) = changeEnds (c.map (dilation a⁻¹)) := by
  have hd := continuous_dilation ha
  have hd' := continuous_dilation (inv_pos.2 ha)
  have hx := continuous_exchange
  unfold changeEnds
  rw [rev_eq c, map_ofRaw isCompact_univ (fun _ => mem_univ _) hx.continuousOn,
    map_ofRaw isCompact_univ (fun _ => mem_univ _) hd.continuousOn,
    map_eq isCompact_univ (subset_univ _) hd'.continuousOn, rev_ofRaw,
    map_ofRaw isCompact_univ (fun _ => mem_univ _) hx.continuousOn]
  congr 1
  ext u
  exact dilation_exchange ha _

theorem measurable_changeEnds : Measurable changeEnds :=
  ((continuous_mapCurve continuous_exchange).comp continuous_rev).measurable

/-- **The reversed law is dilation invariant.** -/
theorem reverseLaw_dil (P : Measure Curve) (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) P = P) :
    ∀ a : ℝ, 0 < a → inChart (dilation a) (reverseLaw P) = reverseLaw P := by
  intro a ha
  show (P.map changeEnds).map (fun c : Curve => c.map (dilation a)) = P.map changeEnds
  have hm1 : Measurable fun c : Curve => c.map (dilation a) :=
    (continuous_mapCurve (continuous_dilation ha)).measurable
  have hm2 : Measurable fun c : Curve => c.map (dilation a⁻¹) :=
    (continuous_mapCurve (continuous_dilation (inv_pos.2 ha))).measurable
  rw [Measure.map_map hm1 measurable_changeEnds]
  have e : (fun c : Curve => c.map (dilation a)) ∘ changeEnds =
      changeEnds ∘ fun c : Curve => c.map (dilation a⁻¹) :=
    funext fun c => changeEnds_dil ha c
  rw [e, ← Measure.map_map measurable_changeEnds hm2]
  have h : P.map (fun c : Curve => c.map (dilation a⁻¹)) = P := hdil a⁻¹ (inv_pos.2 ha)
  rw [h]

end IGBlueprint.Lib.N17_2Rev
