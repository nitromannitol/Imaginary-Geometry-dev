import IGBlueprint.Lib.N7_4FinMKA

/-!
# Node 7.4: the state after the two cuts is measurable

`One`: a random first line cut at its exit time. `Two`: a second line on top. All the parts of the state after
the cuts (`wA`, `eA`, `cA`, `sgA`, `TA`, `yW`, `yE`, `alA`, `chA`) are almost everywhere measurable, and so is
the mean `GA` (`Two.mGA`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4FinMK

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_4Fin
open IGBlueprint.Lib.N8_1Fin (bk fill_bk measurable_bk imgB measurable_imgB)
open IGBlueprint.Lib.N3_2 (BankMap BankDomain fillChart)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_3Fin (farSet isClosed_farSet)
open IGBlueprint.Lib.N42_1Fin (aemeasurable_at)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {s : Side} {w : Word} {R : ℝ} {Q : Measure Ω} {X Y : Ω → Stage}

theorem zc {v : Word} {a : Stage} (h : N42_1Fin.Reg v a) {t : ℝ≥0} (ht : 0 < t) :
    ContinuousOn (a.zipChart t) (closure half) ∧ MapsTo (a.zipChart t) (closure half) (closure half) :=
  ⟨((pre_of_reg h).zips ht).1, ((pre_of_reg h).zips ht).2.1⟩

theorem affm (e : ℝ) : MapsTo (aff 1 e) (closure half) (closure half) := N17_2Chart.mapsTo_aff one_pos e

theorem affc (e : ℝ) : ContinuousOn (aff 1 e) (closure half) := (N17_2Chart.continuous_aff one_pos e).continuousOn

theorem mclh : MeasurableSet (closure half : Set Sph) := isClosed_closure.measurableSet

/-- A random first line, cut at its exit from the ball. -/
structure One (Q : Measure Ω) (w : Word) (R : ℝ) (X : Ω → Stage) : Prop where
  fam : Fam Q (fun _ => w) X
  time : ∀ᵐ ω ∂Q, 0 < cT (farSet R) (X ω) ∧ (cT (farSet R) (X ω) : ℝ≥0∞) < (X ω).life

namespace One

variable (h : One Q w R X)
include h

theorem mT : AEMeasurable (fun ω => cT (farSet R) (X ω)) Q :=
  (N10_6Fin.measurable_Tm (N4_6ClosedHit.closedHit_valid (isClosed_farSet R))).comp_aemeasurable h.fam.meas

theorem mwA : AEMeasurable (fun ω => wA k w R (X ω)) Q :=
  (N42_1Fin.measurable_atNewRoot measurable_id k measurable_const).comp_aemeasurable
    (h.fam.reword h.mT aemeasurable_const)

theorem meA : AEMeasurable (fun ω => eA s R (X ω)) Q := h.fam.loc s h.mT aemeasurable_const

theorem mow (hk : 0 < k) : AEMeasurable (fun ω => oword k s (wA k w R (X ω)) (eA s R (X ω))) Q := by
  obtain ⟨g, hg, h1⟩ := exists_ow hk s
  refine (hg.comp_aemeasurable (h.mwA.prodMk h.meA)).congr (Eventually.of_forall fun ω => h1 _ _)

theorem msg : AEMeasurable (fun ω => sgA R (X ω)) Q := h.fam.segment h.mT

theorem ccA : ∀ᵐ ω ∂Q, ContinuousOn (cA s R (X ω)) (closure half) := by
  filter_upwards [h.fam.reg, h.time] with ω h1 h2
  exact (zc h1.1 h2.1).1.comp (affc _) (affm _)

theorem mcA {p : Sph} (hp : p ∈ closure half) : AEMeasurable (fun ω => cA s R (X ω) p) Q := by
  refine aemeasurable_at (F := fun ω => (X ω).zipChart (cT (farSet R) (X ω)))
    (X := fun ω => aff 1 (eA s R (X ω)) p) mclh ?_ (fun q hq => h.fam.zip h.mT h.time hq)
    (measurable_aff.comp_aemeasurable (aemeasurable_const.prodMk h.meA)) (Eventually.of_forall fun ω => affm _ hp)
  filter_upwards [h.fam.reg, h.time] with ω h1 h2 using (zc h1.1 h2.1).1

end One

/-- Two random lines: the second one lives in the state after the exit of the first one. -/
structure Two (Q : Measure Ω) (k : ℝ) (s : Side) (w : Word) (R : ℝ) (X Y : Ω → Stage) : Prop where
  one : One Q w R X
  fam : Fam Q (fun ω => oword k s (wA k w R (X ω)) (eA s R (X ω))) Y

namespace Two

/-- **The exit time of the second line is measurable.** -/
theorem mTA (h : Two Q k s w R X Y) : AEMeasurable (fun ω => TA s R (X ω) (Y ω)) Q := by
  have h1 : AEMeasurable (fun ω => (hT (farSet R) (bk (cA s R (X ω)), Y ω)).toNNReal) Q :=
    ENNReal.measurable_toNNReal.comp_aemeasurable ((measurable_hT (isClosed_farSet R)).comp_aemeasurable
      ((aemeas_bk fun p hp => h.one.mcA hp).prodMk h.fam.meas))
  refine h1.congr ?_
  filter_upwards [h.fam.reg, h.one.ccA (s := s)] with ω h2 h3
  exact (hT_eq (pre_of_reg h2.1) h3).symm

/-- The second line is cut at a positive alive time. -/
def Cut (Q : Measure Ω) (s : Side) (R : ℝ) (X Y : Ω → Stage) : Prop :=
  ∀ᵐ ω ∂Q, 0 < TA s R (X ω) (Y ω) ∧ (TA s R (X ω) (Y ω) : ℝ≥0∞) < (Y ω).life

theorem myE (h : Two Q k s w R X Y) :
    AEMeasurable (fun ω => yE s (eA s R (X ω)) (Y ω) (TA s R (X ω) (Y ω))) Q :=
  (h.fam.loc s.opp h.mTA h.one.meA.neg).neg

theorem myW (hk : 0 < k) (h : Two Q k s w R X Y) : AEMeasurable (fun ω =>
    yW k s (wA k w R (X ω)) (eA s R (X ω)) (Y ω) (TA s R (X ω) (Y ω))) Q := by
  obtain ⟨g, hg, h1⟩ := exists_ow hk s.opp
  refine (hg.comp_aemeasurable ((h.fam.reword h.mTA (h.one.mow (s := s) hk)).prodMk h.myE.neg)).congr
    (Eventually.of_forall fun ω => ?_)
  show g (_, _) = _
  rw [h1, oword_eq, hh_opp]
  rfl

theorem msT (h : Two Q k s w R X Y) :
    AEMeasurable (fun ω => (Y ω).segment (TA s R (X ω) (Y ω))) Q := h.fam.segment h.mTA

theorem sub (h : Two Q k s w R X Y) (hc : Cut Q s R X Y) :
    ∀ᵐ ω ∂Q, ((Y ω).segment (TA s R (X ω) (Y ω))).trace ⊆ closure half := by
  filter_upwards [h.fam.reg, hc] with ω h1 h2 p hp
  obtain ⟨u, hu, rfl⟩ := (N10_7Fin.mem_seg h1.1.gen).1 hp
  exact N4_1.pt_mem_closure_half (h1.1.gen.2.1 u ((ENNReal.coe_le_coe.2 hu).trans h2.2.le))

theorem mal (h : Two Q k s w R X Y) (hc : Cut Q s R X Y) :
    AEMeasurable (fun ω => alA s R (X ω) (Y ω)) Q := by
  refine (measurable_imgB.comp_aemeasurable ((aemeas_bk fun p hp => h.one.mcA (s := s) hp).prodMk h.msT)).congr ?_
  filter_upwards [h.one.ccA (s := s), h.sub hc] with ω h1 h2
  exact imgB_bk h1 h2

theorem cyC (h : Two Q k s w R X Y) (hc : Cut Q s R X Y) : ∀ᵐ ω ∂Q,
    ContinuousOn (yC s (eA s R (X ω)) (Y ω) (TA s R (X ω) (Y ω))) (closure half) ∧
      MapsTo (yC s (eA s R (X ω)) (Y ω) (TA s R (X ω) (Y ω))) (closure half) (closure half) := by
  filter_upwards [h.fam.reg, hc] with ω h1 h2
  have h3 := zc h1.1 h2.1
  exact ⟨(affc _).comp (h3.1.comp (affc _) (affm _)) (h3.2.comp (affm _)), (affm _).comp (h3.2.comp (affm _))⟩

theorem cch (h : Two Q k s w R X Y) (hc : Cut Q s R X Y) :
    ∀ᵐ ω ∂Q, ContinuousOn (chA s R (X ω) (Y ω)) (closure half) := by
  filter_upwards [h.one.fam.reg, h.one.time, h.cyC hc] with ω h1 h2 h3
  exact (zc h1.1 h2.1).1.comp h3.1 h3.2

theorem mch (h : Two Q k s w R X Y) (hc : Cut Q s R X Y) {p : Sph} (hp : p ∈ closure half) :
    AEMeasurable (fun ω => chA s R (X ω) (Y ω) p) Q := by
  have h1 : AEMeasurable (fun ω => (Y ω).zipChart (TA s R (X ω) (Y ω))
      (aff 1 (-yE s (eA s R (X ω)) (Y ω) (TA s R (X ω) (Y ω))) p)) Q := by
    refine aemeasurable_at (F := fun ω => (Y ω).zipChart (TA s R (X ω) (Y ω))) mclh ?_
      (fun q hq => h.fam.zip h.mTA hc hq) (measurable_aff.comp_aemeasurable (aemeasurable_const.prodMk h.myE.neg))
      (Eventually.of_forall fun ω => affm _ hp)
    filter_upwards [h.fam.reg, hc] with ω h1 h2 using (zc h1.1 h2.1).1
  have h2 : AEMeasurable (fun ω => yC s (eA s R (X ω)) (Y ω) (TA s R (X ω) (Y ω)) p) Q :=
    measurable_aff.comp_aemeasurable (h1.prodMk h.one.meA)
  refine aemeasurable_at (F := fun ω => (X ω).zipChart (cT (farSet R) (X ω))) mclh ?_
    (fun q hq => h.one.fam.zip h.one.mT h.one.time hq) h2 ?_
  · filter_upwards [h.one.fam.reg, h.one.time] with ω h1 h2 using (zc h1.1 h2.1).1
  · filter_upwards [h.cyC hc] with ω h3 using h3.2 hp

/-- **The mean after both cuts is measurable.** -/
theorem mGA (hk : ordinary k) (h : Two Q k s w R X Y) (hc : Cut Q s R X Y)
    (hr : ∀ᵐ ω ∂Q, (yW k s (wA k w R (X ω)) (eA s R (X ω)) (Y ω) (TA s R (X ω) (Y ω))).ready ∧
      (oword k s (yW k s (wA k w R (X ω)) (eA s R (X ω)) (Y ω) (TA s R (X ω) (Y ω)))
        (yE s (eA s R (X ω)) (Y ω) (TA s R (X ω) (Y ω)))).ready)
    {Ψ : Curve × Curve → ℝ≥0∞} (hΨ : Measurable Ψ) :
    AEMeasurable (fun ω => GA k s w R Ψ (X ω) (Y ω)) Q := by
  have m1 := h.one.msg
  have m2 := h.mal hc
  have m3 : AEMeasurable (fun ω => bk (chA s R (X ω) (Y ω))) Q := aemeas_bk fun p hp => h.mch hc hp
  let S₁ := m1.mk _
  let S₂ := m2.mk _
  let F := m3.mk _
  let Φ : Ω × (Curve × Curve) → ℝ≥0∞ := fun p => Ψ ((S₁ p.1).join (imgB (F p.1, p.2.1)),
    (S₂ p.1).join (imgB (F p.1, p.2.2)))
  have mF : Measurable fun p : Ω × (Curve × Curve) => F p.1 := m3.measurable_mk.comp measurable_fst
  have mΦ : Measurable Φ := hΨ.comp ((CurveMeas.measurable_join.comp ((m1.measurable_mk.comp measurable_fst).prodMk
    (measurable_imgB.comp (mF.prodMk (measurable_fst.comp measurable_snd))))).prodMk
      (CurveMeas.measurable_join.comp ((m2.measurable_mk.comp measurable_fst).prodMk
        (measurable_imgB.comp (mF.prodMk (measurable_snd.comp measurable_snd))))))
  refine (jw_meas hk (h.myW hk.1) h.myE hr mΦ).congr ?_
  filter_upwards [m1.ae_eq_mk, m2.ae_eq_mk, m3.ae_eq_mk, hr, h.cch hc] with ω e1 e2 e3 h4 h5
  refine lintegral_congr_ae ?_
  filter_upwards [ae_jw_sub hk h4.1 h4.2] with z hz
  show Ψ ((S₁ ω).join (imgB (F ω, z.1)), (S₂ ω).join (imgB (F ω, z.2))) = _
  rw [show S₁ ω = sgA R (X ω) from e1.symm, show S₂ ω = alA s R (X ω) (Y ω) from e2.symm,
    show F ω = bk (chA s R (X ω) (Y ω)) from e3.symm, imgB_bk h5 hz.1, imgB_bk h5 hz.2]

end Two

end IGBlueprint.Lib.N7_4FinMK
