import IGBlueprint.Lib.N11_4ShgLeg
import IGBlueprint.Lib.N4_1ClosedCurveMap

/-! # Node 11.4, the rule of a walk: the way along the flank is determined

`leg_fun`: the way along the flank as a path. `leg_det`: on two flanks with the same recorded part the ways from the same recorded point to the next stop are
the same. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Ref)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x y x' y' : Curve} {w w' : Wall} {φ φ' : SphereMap} {n : ℕ} {B Dm θ β θ' β' : ℝ}

/-- The way along the flank as a path. -/
theorem leg_fun (t : Side) (hφ : ContinuousOn φ (closure half)) (a b : ℝ) : leg t φ a b = Curve.ofFun fun s => fp t φ (a + s * (b - a)) := by
  have hc : Continuous fun s : ℝ => realPt (t.sign * a + s * (t.sign * b - t.sign * a)) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  show (Curve.ofFun fun s => realPt (t.sign * a + s * (t.sign * b - t.sign * a))).map φ = _
  rw [N4_1.map_ofFun_closed (K := closure half) isClosed_closure.isCompact hφ hc.continuousOn fun s _ => N7_3Fin.realPt_mem _]
  refine N5_2.ofFun_congr fun s _ => ?_
  show φ (realPt _) = φ (realPt _)
  congr 2; ring

theorem fp_cont' (t : Side) (hφ : ContinuousOn φ (closure half)) : Continuous (fp t φ) :=
  hφ.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))) fun _ => N7_3Fin.realPt_mem _

theorem leg_simple {t : Side} (hφ : ContinuousOn φ (closure half)) (hi : InjOn φ (closure half)) {a b : ℝ} (h : a < b) : (leg t φ a b).Simple := by
  rw [leg_fun t hφ]
  refine N11_3Fin.simple_ofFun ((fp_cont' t hφ).comp (by fun_prop)).continuousOn fun u _ v _ e => ?_
  have h1 := mul_left_cancel₀ (N7_3Fin.sign_ne t) (N7_3Fin.realPt_inj (hi (N7_3Fin.realPt_mem _) (N7_3Fin.realPt_mem _) e))
  exact mul_right_cancel₀ (sub_ne_zero.2 h.ne') (add_left_cancel h1)

/-- **On two flanks with the same recorded part the ways from the same point to the next stop are the same.** -/
theorem leg_det {g g' : ℝ → ℝ} (S : Same Φ y y' φ φ' g g' θ β θ' β') (hx : Middle x) (hx' : Middle x') (b : Bd Φ w φ n B x y) (b' : Bd Φ w' φ' n B x' y')
    {r₀ r₁ r₀' r₁' : ℝ} (h0 : 0 ≤ r₀) (h0' : 0 ≤ r₀') (m0 : g r₀ ∈ Icc θ β) (m0' : g' r₀' ∈ Icc θ' β') (e0 : fp (sd Φ) φ r₀ = fp (sd Φ) φ' r₀')
    (h : Stop Φ w φ r₀ r₁) (h' : Stop Φ w' φ' r₀' r₁') (m1 : g r₁ ≤ β) (m1' : g' r₁' ≤ β') :
    leg (sd Φ) φ r₀ r₁ = leg (sd Φ) φ' r₀' r₁' := by
  have L := lane_of hx b.bed
  have L' := lane_of hx' b'.bed
  have h1 : 0 ≤ r₁ := h0.trans h.le
  have h1' : 0 ≤ r₁' := h0'.trans h'.le
  have k1 : g r₁ ∈ Icc θ β := ⟨m0.1.trans (S.P.mono.monotoneOn h0 h1 h.le), m1⟩
  have k1' : g' r₁' ∈ Icc θ' β' := ⟨m0'.1.trans (S.P'.mono.monotoneOn h0' h1' h'.le), m1'⟩
  obtain ⟨s', hs', ms', es'⟩ := S.move h1 k1
  obtain ⟨s, hs, ms, es⟩ := S.symm.move h1' k1'
  have n1 := S.first b b' h0 h0' m0 e0 h h' m1 m1' hs' es'
  have n2 := S.symm.first b' b h0' h0 m0' e0.symm h' h m1' m1 hs es
  have q1 : s' ≤ r₁' := S.le h1 hs' hs h1' k1 ms es' es.symm (not_lt.1 n2)
  have q2 : s' = r₁' := le_antisymm q1 (not_lt.1 n1)
  subst q2
  rcases h.le.eq_or_lt with e | hlt
  · subst e
    have q3 : r₀' = s' := le_antisymm h'.le (S.le h1 hs' h0 h0' k1 m0 es' e0 le_rfl)
    subst q3
    rw [leg_fun _ L.chart.2, leg_fun _ L'.chart.2]
    refine N5_2.ofFun_congr fun s _ => ?_
    rw [sub_self, sub_self, mul_zero, add_zero, add_zero, e0]
  · have hlt' : r₀' < s' := by
      refine lt_of_le_of_ne h'.le fun e => ?_
      subst e
      exact absurd (S.symm.le h0' h1 h0' h0 m0' m0' es'.symm e0.symm le_rfl) (not_le.2 hlt)
    obtain ⟨a1, a2, a3⟩ := leg_facts (sd Φ) L.chart.2 r₀ r₁
    obtain ⟨b1, b2, b3⟩ := leg_facts (sd Φ) L'.chart.2 r₀' s'
    refine N9_4Fin.simple_eq (leg_simple L.chart.2 L.inj hlt) (leg_simple L'.chart.2 L'.inj hlt') ?_ (a1.trans (e0.trans b1.symm)) (a2.trans (es'.trans b2.symm))
    rw [a3 h.le, b3 h'.le]
    ext q
    constructor
    · rintro ⟨r, hr, rfl⟩
      have r0 := h0.trans hr.1
      have mr : g r ∈ Icc θ β := ⟨m0.1.trans (S.P.mono.monotoneOn h0 r0 hr.1), (S.P.mono.monotoneOn r0 h1 hr.2).trans m1⟩
      obtain ⟨r', hr', mr', er⟩ := S.move r0 mr
      exact ⟨r', ⟨S.le h0 h0' r0 hr' m0 mr e0 er hr.1, S.le r0 hr' h1 h1' mr k1 er es' hr.2⟩, er.symm⟩
    · rintro ⟨r, hr, rfl⟩
      have r0 := h0'.trans hr.1
      have mr : g' r ∈ Icc θ' β' := ⟨m0'.1.trans (S.P'.mono.monotoneOn h0' r0 hr.1), (S.P'.mono.monotoneOn r0 h1' hr.2).trans m1'⟩
      obtain ⟨r', hr', mr', er⟩ := S.symm.move r0 mr
      exact ⟨r', ⟨S.symm.le h0' h0 r0 hr' m0' mr e0.symm er hr.1, S.symm.le r0 hr' h1' h1 mr k1' er es'.symm hr.2⟩, er.symm⟩

end IGBlueprint.Lib.N11_4Shg
