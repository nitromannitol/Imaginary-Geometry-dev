import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N17_2

/-!
# Associativity of the join of curves (support for node 8.2, card 33)

`Curve.join` is associative on incident curves: the two bracketings differ by a piecewise linear
change of clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N8_2Arc

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem tail_conc_low {f g : RawCurve} (hm : f 1 = g 0) (u : unitInterval)
    (hu : (u : ℝ) ≤ 1 / 2) :
    N1_1J.conc (f, g) u = f ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ := by
  unfold N1_1J.conc
  rw [dif_pos (show (f, g).1 1 = (f, g).2 0 from hm)]
  show N1_1J.concF f g u = _
  unfold N1_1J.concF
  rw [if_pos hu, Set.projIcc_of_mem _
    (⟨by linarith [u.2.1], by linarith⟩ : 2 * (u : ℝ) ∈ Icc (0 : ℝ) 1)]

theorem tail_conc_high {f g : RawCurve} (hm : f 1 = g 0) (u : unitInterval)
    (hu : ¬ (u : ℝ) ≤ 1 / 2) :
    N1_1J.conc (f, g) u =
      g ⟨2 * (u : ℝ) - 1, by linarith [not_le.1 hu], by linarith [u.2.2]⟩ := by
  unfold N1_1J.conc
  rw [dif_pos (show (f, g).1 1 = (f, g).2 0 from hm)]
  show N1_1J.concF f g u = _
  unfold N1_1J.concF
  rw [if_neg hu, Set.projIcc_of_mem _
    (⟨by linarith [not_le.1 hu], by linarith [u.2.2]⟩ : 2 * (u : ℝ) - 1 ∈ Icc (0 : ℝ) 1)]

theorem tail_conc_one {f g : RawCurve} (hm : f 1 = g 0) : N1_1J.conc (f, g) 1 = g 1 := by
  rw [tail_conc_high hm 1 (by norm_num)]
  exact congrArg g (Subtype.ext (by norm_num))

theorem tail_conc_zero {f g : RawCurve} (hm : f 1 = g 0) : N1_1J.conc (f, g) 0 = f 0 := by
  rw [tail_conc_low hm 0 (by norm_num)]
  exact congrArg f (Subtype.ext (by norm_num))

/-- Two clocks glued at the midpoint. -/
def tailGlue (e₁ e₂ : unitInterval ≃o unitInterval) (t : unitInterval) : unitInterval :=
  if h : (t : ℝ) ≤ 1 / 2 then
    ⟨(e₁ ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩ : ℝ) / 2, by
      have h1 := (e₁ ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩).2
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
  else
    ⟨(1 + (e₂ ⟨2 * (t : ℝ) - 1, by linarith [not_le.1 h], by linarith [t.2.2]⟩ : ℝ)) / 2, by
      have h1 := (e₂ ⟨2 * (t : ℝ) - 1, by linarith [not_le.1 h], by linarith [t.2.2]⟩).2
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩

theorem tailGlue_low (e₁ e₂ : unitInterval ≃o unitInterval) (t : unitInterval)
    (h : (t : ℝ) ≤ 1 / 2) :
    (tailGlue e₁ e₂ t : ℝ) =
      (e₁ ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩ : ℝ) / 2 := by
  unfold tailGlue
  rw [dif_pos h]

theorem tailGlue_high (e₁ e₂ : unitInterval ≃o unitInterval) (t : unitInterval)
    (h : ¬ (t : ℝ) ≤ 1 / 2) :
    (tailGlue e₁ e₂ t : ℝ) =
      (1 + (e₂ ⟨2 * (t : ℝ) - 1, by linarith [not_le.1 h], by linarith [t.2.2]⟩ : ℝ)) / 2 := by
  unfold tailGlue
  rw [dif_neg h]

theorem tailGlue_monotone (e₁ e₂ : unitInterval ≃o unitInterval) :
    Monotone (tailGlue e₁ e₂) := by
  intro a b hab
  have hab' : (a : ℝ) ≤ b := hab
  show (tailGlue e₁ e₂ a : ℝ) ≤ (tailGlue e₁ e₂ b : ℝ)
  by_cases ha : (a : ℝ) ≤ 1 / 2
  · rw [tailGlue_low e₁ e₂ a ha]
    by_cases hb : (b : ℝ) ≤ 1 / 2
    · rw [tailGlue_low e₁ e₂ b hb]
      have h := e₁.monotone (show
        (⟨2 * (a : ℝ), by linarith [a.2.1], by linarith⟩ : unitInterval) ≤
          ⟨2 * (b : ℝ), by linarith [b.2.1], by linarith⟩ from
        Subtype.mk_le_mk.2 (by linarith))
      have h' := Subtype.coe_le_coe.2 h
      linarith
    · rw [tailGlue_high e₁ e₂ b hb]
      have h1 := (e₁ ⟨2 * (a : ℝ), by linarith [a.2.1], by linarith⟩).2.2
      have h2 := (e₂ ⟨2 * (b : ℝ) - 1, by linarith [not_le.1 hb], by linarith [b.2.2]⟩).2.1
      linarith
  · have hb : ¬ (b : ℝ) ≤ 1 / 2 := fun h => ha (hab'.trans h)
    rw [tailGlue_high e₁ e₂ a ha, tailGlue_high e₁ e₂ b hb]
    have h := e₂.monotone (show
      (⟨2 * (a : ℝ) - 1, by linarith [not_le.1 ha], by linarith [a.2.2]⟩ : unitInterval) ≤
        ⟨2 * (b : ℝ) - 1, by linarith [not_le.1 hb], by linarith [b.2.2]⟩ from
      Subtype.mk_le_mk.2 (by linarith))
    have h' := Subtype.coe_le_coe.2 h
    linarith

theorem tail_clock_zero (e : unitInterval ≃o unitInterval) : e 0 = 0 := by
  have h := e.monotone (show (0 : unitInterval) ≤ e.symm 0 from (e.symm 0).2.1)
  rw [e.apply_symm_apply] at h
  exact le_antisymm h (e 0).2.1

theorem tailGlue_leftInverse (e₁ e₂ : unitInterval ≃o unitInterval) :
    Function.LeftInverse (tailGlue e₁.symm e₂.symm) (tailGlue e₁ e₂) := by
  intro t
  apply Subtype.ext
  by_cases h : (t : ℝ) ≤ 1 / 2
  · have ht := tailGlue_low e₁ e₂ t h
    have h1 := (e₁ ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩).2.2
    have hle : (tailGlue e₁ e₂ t : ℝ) ≤ 1 / 2 := by
      rw [ht]
      linarith
    rw [tailGlue_low _ _ _ hle]
    have e : (⟨2 * (tailGlue e₁ e₂ t : ℝ), by linarith [(tailGlue e₁ e₂ t).2.1], by linarith⟩ :
        unitInterval) = e₁ ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩ :=
      Subtype.ext (by
        show 2 * (tailGlue e₁ e₂ t : ℝ) = _
        rw [ht]
        ring)
    rw [e, e₁.symm_apply_apply]
    show 2 * (t : ℝ) / 2 = t
    ring
  · have ht := tailGlue_high e₁ e₂ t h
    have hpos : (0 : ℝ) < (e₂ ⟨2 * (t : ℝ) - 1, by linarith [not_le.1 h],
        by linarith [t.2.2]⟩ : ℝ) := by
      have hs : (0 : unitInterval) < ⟨2 * (t : ℝ) - 1, by linarith [not_le.1 h],
          by linarith [t.2.2]⟩ :=
        show (0 : ℝ) < 2 * (t : ℝ) - 1 by linarith [not_le.1 h]
      have := e₂.strictMono hs
      rw [tail_clock_zero] at this
      exact this
    have hgt : ¬ (tailGlue e₁ e₂ t : ℝ) ≤ 1 / 2 := by
      rw [ht]
      intro hc
      linarith
    rw [tailGlue_high _ _ _ hgt]
    have e : (⟨2 * (tailGlue e₁ e₂ t : ℝ) - 1, by linarith [not_le.1 hgt],
        by linarith [(tailGlue e₁ e₂ t).2.2]⟩ : unitInterval) =
          e₂ ⟨2 * (t : ℝ) - 1, by linarith [not_le.1 h], by linarith [t.2.2]⟩ :=
      Subtype.ext (by
        show 2 * (tailGlue e₁ e₂ t : ℝ) - 1 = _
        rw [ht]
        ring)
    rw [e, e₂.symm_apply_apply]
    show (1 + (2 * (t : ℝ) - 1)) / 2 = t
    ring

/-- The glued clock as an order isomorphism. -/
def tailGlueIso (e₁ e₂ : unitInterval ≃o unitInterval) : unitInterval ≃o unitInterval where
  toFun := tailGlue e₁ e₂
  invFun := tailGlue e₁.symm e₂.symm
  left_inv := tailGlue_leftInverse e₁ e₂
  right_inv t := by
    have h := tailGlue_leftInverse e₁.symm e₂.symm t
    rwa [OrderIso.symm_symm, OrderIso.symm_symm] at h
  map_rel_iff' := by
    intro a b
    refine ⟨fun h => ?_, fun h => tailGlue_monotone e₁ e₂ h⟩
    have h' := tailGlue_monotone e₁.symm e₂.symm h
    change tailGlue e₁.symm e₂.symm (tailGlue e₁ e₂ a) ≤
      tailGlue e₁.symm e₂.symm (tailGlue e₁ e₂ b) at h'
    rwa [tailGlue_leftInverse e₁ e₂ a, tailGlue_leftInverse e₁ e₂ b] at h'

/-- Gluing respects representatives of the same curve. -/
theorem tail_matchCost_conc {f g f' g' : RawCurve} (hm : f 1 = g 0) (hm' : f' 1 = g' 0)
    (h1 : matchCost f f' = 0) (h2 : matchCost g g' = 0) :
    matchCost (N1_1J.conc (f, g)) (N1_1J.conc (f', g')) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (CurveBorel.matchCost_nonneg _ _)
  obtain ⟨e₁, he₁⟩ := CurveBorel.exists_mc_lt (h1.trans_lt hε)
  obtain ⟨e₂, he₂⟩ := CurveBorel.exists_mc_lt (h2.trans_lt hε)
  refine (CurveBorel.matchCost_le_mc _ _ (tailGlueIso e₁ e₂)).trans ?_
  refine (CurveBorel.mc_le _ _ _ (r := ε) fun u => ?_).trans (by linarith)
  have hg : tailGlueIso e₁ e₂ u = tailGlue e₁ e₂ u := rfl
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · have hv := tailGlue_low e₁ e₂ u hu
    have hle : (tailGlue e₁ e₂ u : ℝ) ≤ 1 / 2 := by
      rw [hv]
      linarith [(e₁ ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩).2.2]
    have hR : N1_1J.conc (f', g') (tailGlue e₁ e₂ u) =
        f' (e₁ ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩) := by
      rw [tail_conc_low hm' _ hle]
      refine congrArg f' (Subtype.ext ?_)
      show 2 * (tailGlue e₁ e₂ u : ℝ) = _
      rw [hv]
      ring
    rw [hg, tail_conc_low hm u hu, hR]
    exact (CurveBorel.le_mc _ _ e₁ _).trans he₁.le
  · have hv := tailGlue_high e₁ e₂ u hu
    have hpos : (0 : ℝ) < (e₂ ⟨2 * (u : ℝ) - 1, by linarith [not_le.1 hu],
        by linarith [u.2.2]⟩ : ℝ) := by
      have hs : (0 : unitInterval) < ⟨2 * (u : ℝ) - 1, by linarith [not_le.1 hu],
          by linarith [u.2.2]⟩ :=
        show (0 : ℝ) < 2 * (u : ℝ) - 1 by linarith [not_le.1 hu]
      have := e₂.strictMono hs
      rw [tail_clock_zero] at this
      exact this
    have hgt : ¬ (tailGlue e₁ e₂ u : ℝ) ≤ 1 / 2 := by
      rw [hv]
      intro hc
      linarith
    have hR : N1_1J.conc (f', g') (tailGlue e₁ e₂ u) =
        g' (e₂ ⟨2 * (u : ℝ) - 1, by linarith [not_le.1 hu], by linarith [u.2.2]⟩) := by
      rw [tail_conc_high hm' _ hgt]
      refine congrArg g' (Subtype.ext ?_)
      show 2 * (tailGlue e₁ e₂ u : ℝ) - 1 = _
      rw [hv]
      ring
    rw [hg, tail_conc_high hm u hu, hR]
    exact (CurveBorel.le_mc _ _ e₂ _).trans he₂.le

theorem tail_ofRaw_eq_of_matchCost {p q : RawCurve} (h : matchCost p q = 0) :
    Curve.ofRaw p = Curve.ofRaw q := by
  apply Quot.sound
  exact h

theorem tail_rep_one (c : Curve) : c.rep 1 = c.finish := by simp [Curve.finish, Curve.run]

theorem tail_rep_zero (c : Curve) : c.rep 0 = c.start := by simp [Curve.start, Curve.run]

theorem tail_join_eq_conc {a b : Curve} (h : a.finish = b.start) :
    a.join b = Curve.ofRaw (N1_1J.conc (a.rep, b.rep)) :=
  (N1_1J.joinC_eq_join h).symm

theorem tail_join_start {a b : Curve} (h : a.finish = b.start) : (a.join b).start = a.start := by
  have hm : a.rep 1 = b.rep 0 := by rw [tail_rep_one, tail_rep_zero, h]
  rw [tail_join_eq_conc h, N4_3Rep.start_ofRaw, tail_conc_zero hm, tail_rep_zero]

theorem tail_join_finish {a b : Curve} (h : a.finish = b.start) : (a.join b).finish = b.finish := by
  have hm : a.rep 1 = b.rep 0 := by rw [tail_rep_one, tail_rep_zero, h]
  rw [tail_join_eq_conc h, N4_3Rep.finish_ofRaw, tail_conc_one hm, tail_rep_one]

/-- The change of clock between the two bracketings. -/
def tailAssocClock (u : unitInterval) : unitInterval :=
  ⟨if (u : ℝ) ≤ 1 / 4 then 2 * (u : ℝ) else
      if (u : ℝ) ≤ 1 / 2 then (u : ℝ) + 1 / 4 else ((u : ℝ) + 1) / 2, by
    have h := u.2
    split_ifs with h1 h2
    · exact ⟨by linarith [h.1], by linarith⟩
    · exact ⟨by linarith [h.1], by linarith⟩
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem continuous_tailAssocClock : Continuous tailAssocClock := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.if_le (continuous_const.mul continuous_subtype_val) ?_
    continuous_subtype_val continuous_const (fun u hu => ?_)
  · refine Continuous.if_le (continuous_subtype_val.add continuous_const)
      ((continuous_subtype_val.add continuous_const).div_const _)
      continuous_subtype_val continuous_const (fun u hu => ?_)
    rw [hu]
    norm_num
  · rw [if_pos (by rw [hu]; norm_num : (u : ℝ) ≤ 1 / 2), hu]
    norm_num

theorem tailAssocClock_monotone : Monotone tailAssocClock := by
  intro a b hab
  have h : (a : ℝ) ≤ b := hab
  show (tailAssocClock a : ℝ) ≤ tailAssocClock b
  unfold tailAssocClock
  dsimp only
  split_ifs <;> linarith

theorem tail_join_assoc {a b c : Curve} (hab : a.finish = b.start) (hbc : b.finish = c.start) :
    (a.join b).join c = a.join (b.join c) := by
  obtain ⟨p, hp⟩ : ∃ p, p = a.rep := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = b.rep := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = c.rep := ⟨_, rfl⟩
  have hpq : p 1 = q 0 := by rw [hp, hq, tail_rep_one, tail_rep_zero, hab]
  have hqr : q 1 = r 0 := by rw [hq, hr, tail_rep_one, tail_rep_zero, hbc]
  have h1 : (a.join b).finish = c.start := (tail_join_finish hab).trans hbc
  have h2 : a.finish = (b.join c).start := hab.trans (tail_join_start hbc).symm
  have hself : ∀ f : RawCurve, matchCost f f = 0 := fun f => matchCost_eq_zero_of_ofRaw_eq rfl
  have hL : (a.join b).join c = Curve.ofRaw (N1_1J.conc (N1_1J.conc (p, q), r)) := by
    rw [tail_join_eq_conc h1]
    refine tail_ofRaw_eq_of_matchCost (tail_matchCost_conc ?_ ?_ ?_ ?_)
    · rw [tail_rep_one, tail_rep_zero, h1]
    · rw [tail_conc_one hpq, hqr]
    · refine matchCost_eq_zero_of_ofRaw_eq ?_
      rw [N17_2Chart.ofRaw_rep, tail_join_eq_conc hab, hp, hq]
    · rw [hr]
      exact hself _
  have hR : a.join (b.join c) = Curve.ofRaw (N1_1J.conc (p, N1_1J.conc (q, r))) := by
    rw [tail_join_eq_conc h2]
    refine tail_ofRaw_eq_of_matchCost (tail_matchCost_conc ?_ ?_ ?_ ?_)
    · rw [tail_rep_one, tail_rep_zero, h2]
    · rw [tail_conc_zero hqr, hpq]
    · rw [hp]
      exact hself _
    · refine matchCost_eq_zero_of_ofRaw_eq ?_
      rw [N17_2Chart.ofRaw_rep, tail_join_eq_conc hbc, hq, hr]
  rw [hL, hR]
  have hm1 : (N1_1J.conc (p, q)) 1 = r 0 := by rw [tail_conc_one hpq, hqr]
  have hm2 : p 1 = (N1_1J.conc (q, r)) 0 := by rw [tail_conc_zero hqr, hpq]
  refine N6_3.ofRaw_comp_mono continuous_tailAssocClock tailAssocClock_monotone
    (Subtype.ext ?_) (Subtype.ext ?_) (fun u => ?_)
  · show (if ((0 : unitInterval) : ℝ) ≤ 1 / 4 then _ else _) = ((0 : unitInterval) : ℝ)
    norm_num
  · show (if ((1 : unitInterval) : ℝ) ≤ 1 / 4 then _ else _) = ((1 : unitInterval) : ℝ)
    norm_num
  have hu := u.2
  by_cases h4 : (u : ℝ) ≤ 1 / 4
  · have hv : (tailAssocClock u : ℝ) = 2 * (u : ℝ) := if_pos h4
    have hu2 : (u : ℝ) ≤ 1 / 2 := by linarith
    have hv2 : (tailAssocClock u : ℝ) ≤ 1 / 2 := by rw [hv]; linarith
    have h2u : 2 * (u : ℝ) ≤ 1 / 2 := by linarith
    rw [tail_conc_low hm1 u hu2, tail_conc_low hpq _ h2u, tail_conc_low hm2 _ hv2]
    refine congrArg p (Subtype.ext ?_)
    show 2 * (2 * (u : ℝ)) = 2 * (tailAssocClock u : ℝ)
    rw [hv]
  · by_cases h2 : (u : ℝ) ≤ 1 / 2
    · have hv : (tailAssocClock u : ℝ) = (u : ℝ) + 1 / 4 := by
        show (if (u : ℝ) ≤ 1 / 4 then _ else _) = _
        rw [if_neg h4, if_pos h2]
      have hv2 : ¬ (tailAssocClock u : ℝ) ≤ 1 / 2 := by rw [hv]; intro hc; linarith [not_le.1 h4]
      have h2u : ¬ 2 * (u : ℝ) ≤ 1 / 2 := by intro hc; linarith [not_le.1 h4]
      rw [tail_conc_low hm1 u h2, tail_conc_high hpq _ h2u, tail_conc_high hm2 _ hv2,
        tail_conc_low hqr _ (show 2 * (tailAssocClock u : ℝ) - 1 ≤ 1 / 2 by rw [hv]; linarith)]
      refine congrArg q (Subtype.ext ?_)
      show 2 * (2 * (u : ℝ)) - 1 = 2 * (2 * (tailAssocClock u : ℝ) - 1)
      rw [hv]
      ring
    · have hv : (tailAssocClock u : ℝ) = ((u : ℝ) + 1) / 2 := by
        show (if (u : ℝ) ≤ 1 / 4 then _ else _) = _
        rw [if_neg h4, if_neg h2]
      have hv2 : ¬ (tailAssocClock u : ℝ) ≤ 1 / 2 := by rw [hv]; intro hc; linarith [not_le.1 h2]
      have hv3 : ¬ 2 * (tailAssocClock u : ℝ) - 1 ≤ 1 / 2 := by
        rw [hv]; intro hc; linarith [not_le.1 h2]
      rw [tail_conc_high hm1 u h2, tail_conc_high hm2 _ hv2, tail_conc_high hqr _ hv3]
      refine congrArg r (Subtype.ext ?_)
      show 2 * (u : ℝ) - 1 = 2 * (2 * (tailAssocClock u : ℝ) - 1) - 1
      rw [hv]
      ring

end IGBlueprint.Lib.N8_2Arc
