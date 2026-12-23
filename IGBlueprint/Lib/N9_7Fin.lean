import IGBlueprint.Lib.N9_7FinDrv
import IGBlueprint.Lib.N9_7FinCst
import IGBlueprint.Lib.N9_4Fin
import IGBlueprint.Lib.N7_4Proof
import IGBlueprint.Lib.N3_2Closed
import IGBlueprint.Lib.N14_3

/-!
# Node 9.7: two conventions for the reversed weights that fail

`first`: at `κ = 2` the reversal of the chord with adjacent weights `(0, 1)` is the chord with adjacent weights
`(1, 0)`. Its driver has a positive drift, while a force on the right gives a nonpositive drift.
`second`: the reversed proposal is the signed law of the wall with displacements `-a, a`. Both signed laws have the
same reference law, with the densities `D ^ h(-2a)` and `D ^ h(2a)` for the side derivative `D` at `1`. If they
agreed, `D` would be almost surely constant, and the scale invariant reference law would be a point mass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N9_7Fin

open IGBlueprint IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N9_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The reversal of an adjacent law. -/
theorem rev_adj {k a b : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b) :
    reverseLaw (adjLaw k a b) = adjLaw k b a := by
  have h := (N3_2.Closed.n3_2 k a b hk ha hb).1
  have e : (fun c : Curve => c.map exchange) = N1_1.cmap N6_3.iso_exchange :=
    funext fun c => N1_1.map_eq_cmap N6_3.iso_exchange c
  have hm : Measurable fun c : Curve => c.map exchange := by rw [e]; exact N1_1.measurable_cmap _
  have h1 : reverseLaw (adjLaw k a b) = inChart exchange (backwards (adjLaw k a b)) :=
    (Measure.map_map hm N17_2Rev.continuous_rev.measurable).symm
  rw [h1, h]
  unfold inChart
  rw [Measure.map_map hm hm, e, show N1_1.cmap N6_3.iso_exchange ∘ N1_1.cmap N6_3.iso_exchange = id from
    funext N6_5Fin.invol, Measure.map_id]

/-- **The first convention fails.** -/
theorem first (x : ℝ) (hx : 0 ≤ x) : reverseLaw (adjLaw 2 0 1) ≠ chordal 2 (.one .right x 1) := by
  have hk : flowing 2 := ⟨by norm_num, by norm_num⟩
  rw [rev_adj hk (by norm_num) (by norm_num)]
  refine ne_of_signs ⟨hk.1, hk.2.le⟩ one_pos (N14_3.legal_one_right hx (by norm_num)) (fun i => i.elim0) fun i => ?_
  fin_cases i
  exact zero_le_one

/-! ### The second convention -/

/-- The wall with displacements `b, -b` changing at `1`. -/
def wl (b : ℝ) : Wall := ⟨b, [(1, -2 * b)]⟩

def pr (b : ℝ) : Profile := twoWalls (.constant 0) (wl b)

theorem wl_valid (b : ℝ) : (wl b).valid :=
  ⟨fun i j h => by fin_cases i; fin_cases j; exact absurd h (lt_irrefl _), fun i => by fin_cases i; exact one_pos⟩

theorem pr_valid (b : ℝ) : (pr b).valid :=
  ⟨fun s => by cases s; exacts [zero_valid, wl_valid b], fun h => absurd rfl h⟩

theorem wl_rev (b : ℝ) : (wl b).reverse = wl (-b) := by
  have h : (wl b).top = -b := by
    have h1 : ∑ i : Fin 1, (wl b).diff i = -2 * b := Fin.sum_univ_one _
    show b + ∑ i : Fin 1, (wl b).diff i = -b
    rw [h1]; ring
  unfold Wall.reverse
  rw [h]
  simp [wl]

theorem wl_flip (b : ℝ) : (wl b).flip = wl b := by
  unfold Wall.flip
  rw [wl_rev]
  have h1 : (wl (-b)).val 1 = b := by
    show -b + ∑ i : Fin 1, _ = _
    rw [Fin.sum_univ_one]; show -b + (if (1 : ℝ) ≤ 1 then -2 * -b else 0) = b; simp; ring
  have h2 : (wl (-b)).prior 1 = -b := by
    show -b + ∑ i : Fin 1, _ = _
    rw [Fin.sum_univ_one]; show -b + (if (1 : ℝ) < 1 then -2 * -b else 0) = -b; simp
  show (⟨-(-b), [(1, -(wl (-b)).val 1 - -(wl (-b)).prior 1)]⟩ : Wall) = _
  rw [h1, h2]
  unfold wl
  congr 1
  · ring
  · congr 2; ring

theorem zero_flip : (Wall.constant 0).flip = Wall.constant 0 := by
  have h : (Wall.constant 0).top = 0 :=
    (congrArg ((0 : ℝ) + ·) (Fin.sum_univ_zero (Wall.constant 0).diff)).trans (add_zero _)
  unfold Wall.flip Wall.reverse
  rw [h]
  simp [Wall.change, Wall.constant]

/-- The proposal is the turned profile of `pr (-a)`. -/
theorem turned_eq (a : ℝ) : (twoWalls (wl a).reverse (.constant 0)).turned = pr (-a) := by
  unfold Profile.turned pr twoWalls
  congr 1
  funext s
  cases s
  · exact zero_flip
  · show ((wl a).reverse).flip = wl (-a)
    rw [wl_rev, wl_flip]

theorem hExp_zero (k : ℝ) : hExponent k 0 = 0 := by simp [hExponent]

theorem density_pr (k b : ℝ) (c : Curve) : (pr b).density k c = sideD c 1 ^ hExponent k (-2 * b) := by
  have hr : ∀ s, (pr b).required s := fun s => Or.inl rfl
  have h1 : (pr b).factor k .left c = 1 := by
    unfold Profile.factor
    simp only [ite_eq_left (hr .left)]
    show (∏ i : Fin 0, _) * (∏ i : Fin 0, _) = (1 : ℝ)
    simp
  have hv : (wl b).val 1 = -b := by
    show b + ∑ i : Fin 1, _ = _
    rw [Fin.sum_univ_one]; show b + (if (1 : ℝ) ≤ 1 then -2 * b else 0) = -b; simp; ring
  have hp : (wl b).prior 1 = b := by
    show b + ∑ i : Fin 1, _ = _
    rw [Fin.sum_univ_one]; show b + (if (1 : ℝ) < 1 then -2 * b else 0) = b; simp
  have h2 : (pr b).factor k .right c = sideD c 1 ^ hExponent k (-2 * b) := by
    unfold Profile.factor
    simp only [ite_eq_left (hr .right)]
    show (∏ i : Fin 1, sideD c (1 * (wl b).pos i) ^ (hExponent k ((wl b).diff i) - hExponent k ((wl b).protectedDiff i))) *
      (∏ i : Fin 1, ∏ j : Fin 1, if i < j then _ else 1) = _
    have e : (wl b).protectedDiff (0 : Fin 1) = 0 := by
      show |(wl b).val 1| - |(wl b).prior 1| = 0
      rw [hv, hp, abs_neg, sub_self]
    simp only [Fin.prod_univ_one, lt_irrefl, ite_false, mul_one, e, hExp_zero, sub_zero]
    show sideD c (1 * 1) ^ hExponent k (-2 * b) = _
    rw [one_mul]
  unfold Profile.density
  rw [h1, h2, one_mul]

theorem ref_pr {k : ℝ} (hk : ordinary k) (b : ℝ) : (pr b).reference k = adjLaw k (avoid k) (avoid k + |b|) := by
  unfold Profile.reference Profile.protectedWord adjLaw
  have ho : ((pr b).wordFor k abs).ordered := by rw [wordFor_eq (pr_valid b)]; exact Shp.ordered _ _
  refine N14_1.chordal_eq_of_cum hk.1 ho (N3_2.ordered_adj _ _) fun s r hr => ?_
  rw [cum_word (pr_valid b) (Or.inl rfl) k _ hr]
  have h0 : ∀ x : ℝ, (∑ i : Fin 1, if |([((0 : ℝ), x)].get i).1| ≤ r then ([((0 : ℝ), x)].get i).2 else 0) = x :=
    fun x => by rw [Fin.sum_univ_one]; simp [hr]
  cases s
  · refine Eq.trans ?_ (h0 _).symm
    show avoid k + |(Wall.constant 0).val r| = _
    have : (Wall.constant 0).val r = 0 := by
      show (0 : ℝ) + ∑ i : Fin 0, _ = 0
      simp
    rw [this, abs_zero, add_zero]
  · refine Eq.trans ?_ (h0 _).symm
    show avoid k + |(wl b).val r| = _
    congr 1
    show |b + ∑ i : Fin 1, _| = _
    rw [Fin.sum_univ_one]
    show |b + (if (1 : ℝ) ≤ r then -2 * b else 0)| = _
    split_ifs
    · rw [show b + -2 * b = -b by ring, abs_neg]
    · rw [add_zero]

/-- **Two powers with proportional densities.** -/
theorem const_of_tilt {P : Measure Curve} {f : Curve → ℝ} {α β : ℝ} (hne : α ≠ β)
    (hf : ∀ᵐ c ∂P, 0 < f c) (h1 : Integrable (fun c => f c ^ α) P) (h2 : Integrable (fun c => f c ^ β) P)
    (p1 : 0 < ∫ c, f c ^ α ∂P) (p2 : 0 < ∫ c, f c ^ β ∂P)
    (h : normalize (weight P fun c => f c ^ α) = normalize (weight P fun c => f c ^ β)) :
    ∃ p : ℝ, ∀ᵐ c ∂P, f c = p := by
  have key : ∀ {γ : ℝ}, Integrable (fun c => f c ^ γ) P → 0 < ∫ c, f c ^ γ ∂P → normalize (weight P fun c => f c ^ γ) =
      P.withDensity fun c => (ENNReal.ofReal (∫ c, f c ^ γ ∂P))⁻¹ * ENNReal.ofReal (f c ^ γ) := fun {γ} hi hp => by
    have h0 : 0 ≤ᵐ[P] fun c => f c ^ γ := hf.mono fun c hc => (Real.rpow_pos_of_pos hc γ).le
    have hu : (weight P fun c => f c ^ γ) univ = ENNReal.ofReal (∫ c, f c ^ γ ∂P) := by
      unfold weight
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ofReal_integral_eq_lintegral_ofReal hi h0]
    unfold normalize
    rw [hu]
    exact (withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hp).ne')).symm
  rw [key h1 p1, key h2 p2] at h
  have hfin : ∀ {γ : ℝ}, Integrable (fun c => f c ^ γ) P → 0 < ∫ c, f c ^ γ ∂P →
      ∫⁻ c, (ENNReal.ofReal (∫ c, f c ^ γ ∂P))⁻¹ * ENNReal.ofReal (f c ^ γ) ∂P ≠ ⊤ := fun {γ} hi hp => by
    rw [lintegral_const_mul'' _ hi.aemeasurable.ennreal_ofReal]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hp).ne') hi.lintegral_lt_top.ne
  have h3 := (withDensity_eq_iff (h1.aemeasurable.ennreal_ofReal.const_mul _)
    (h2.aemeasurable.ennreal_ofReal.const_mul _) (hfin h1 p1)).1 h
  set I := ∫ c, f c ^ α ∂P
  set J := ∫ c, f c ^ β ∂P
  refine ⟨(I / J) ^ (α - β)⁻¹, ?_⟩
  filter_upwards [h3, hf] with c h4 h5
  have a1 := Real.rpow_pos_of_pos h5 α
  have a2 := Real.rpow_pos_of_pos h5 β
  have h6 := congrArg ENNReal.toReal h4
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal p1.le, ENNReal.toReal_ofReal p2.le,
    ENNReal.toReal_ofReal a1.le, ENNReal.toReal_ofReal a2.le] at h6
  have h7 : f c ^ (α - β) = I / J := by
    rw [Real.rpow_sub h5, div_eq_div_iff a2.ne' p2.ne']
    field_simp at h6
    linarith
  rw [← h7, ← Real.rpow_mul h5.le, mul_inv_cancel₀ (sub_ne_zero.2 hne), Real.rpow_one]

/-- **The second convention fails.** -/
theorem second (k a : ℝ) (hk : flowing k) (ha : 0 < a) :
    reverseLaw ((pr a).Q k) ≠ (twoWalls (wl a).reverse (.constant 0)).Q k := by
  intro h
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  set v := twoWalls (wl a).reverse (.constant 0) with hv
  have vv : v.valid := ⟨fun s => by cases s; exacts [by rw [hv, show (twoWalls (wl a).reverse (.constant 0)).wall .left = _ from wl_rev a]; exact wl_valid _, zero_valid], fun h => absurd rfl h⟩
  have h1 := (n9_4_of N7_4Proof.n7_4 k v hko vv rfl).2.2.2.1.1
  rw [turned_eq, ← h] at h1
  have h2 : (pr a).Q k = (pr (-a)).Q k := by
    rw [← h1]
    unfold reverseLaw
    rw [Measure.map_map N17_2Rev.measurable_changeEnds N17_2Rev.measurable_changeEnds,
      show changeEnds ∘ changeEnds = id from funext N6_5Fin.changeEnds_invol, Measure.map_id]
  obtain ⟨⟨i1, -, p1, e1⟩, -⟩ := (n9_4_of N7_4Proof.n7_4 k (pr a) hko (pr_valid _) rfl).1
  obtain ⟨⟨i2, -, p2, e2⟩, -⟩ := (n9_4_of N7_4Proof.n7_4 k (pr (-a)) hko (pr_valid _) rfl).1
  have hmid := part_mid hko (pr_valid a)
  rw [e1, e2] at h2
  rw [ref_pr hko] at hmid i1 p1 h2
  rw [ref_pr hko, abs_neg] at i2 p2 h2
  set P := adjLaw k (avoid k) (avoid k + |a|) with hP
  have d1 : (pr a).density k = fun c => sideD c 1 ^ hExponent k (-2 * a) := funext (density_pr k a)
  have d2 : (pr (-a)).density k = fun c => sideD c 1 ^ hExponent k (-2 * -a) := funext (density_pr k (-a))
  rw [d1] at i1 p1 h2
  rw [d2] at i2 p2 h2
  have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
  have hl : (Word.adjacent (avoid k) (avoid k + |a|)).legal :=
    N7_1.legal_adj hav (by linarith [abs_nonneg a])
  have hPp : IsProbabilityMeasure P := StageLaw.isProbabilityMeasure_chordal hk.1 hl.1
  have hM : ∀ᵐ c ∂P, Middle c := hmid.mono fun c hc => (isMiddle_iff rfl).1 hc.1
  have hD : ∀ᵐ c ∂P, 0 < sideD c 1 := hM.mono fun c hc =>
    (N13_1Fin.nrm_of_middle hc .right).sideD_pos (show 0 < (1 : ℝ) * 1 by norm_num)
  have hne : hExponent k (-2 * a) ≠ hExponent k (-2 * -a) := fun e => by
    have hk0 := hk.1.ne'
    unfold hExponent at e
    field_simp at e
    nlinarith [mul_pos ha (sub_pos.2 hk.2)]
  obtain ⟨p, hp⟩ := const_of_tilt hne hD i1 i2 p1 p2 h2
  obtain ⟨c₀, hc₀⟩ := dirac_of_const hM (ChartChoice.adjLaw_dil hk.1 _ _) hp
  exact not_dirac hko hl c₀ hc₀

/-- **Node 9.7.** -/
theorem n9_7 :
    (∀ x : ℝ, 0 ≤ x → reverseLaw (adjLaw 2 0 1) ≠ chordal 2 (.one .right x 1)) ∧
    (∀ k a : ℝ, flowing k → 0 < a → a < k/2 →
      let u : Wall := ⟨a,[(1,-2*a)]⟩
      let p := twoWalls (.constant 0) u
      let v := twoWalls u.reverse (.constant 0)
      reverseLaw (p.Q k) ≠ v.Q k) :=
  ⟨first, fun k a hk ha _ => second k a hk ha⟩

end IGBlueprint.Lib.N9_7Fin
