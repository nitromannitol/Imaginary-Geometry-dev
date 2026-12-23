import IGBlueprint.Lib.N63_1FinFix
import IGBlueprint.Lib.N63_1FinHst
import IGBlueprint.Lib.N63_1FinMeb
import IGBlueprint.Lib.N42_1FinMPiece

/-!
# Node 63.1: the arcs at the swallowing time of a point

At the first time `tsw y a` at which the stage `a` swallows the point `y`: the arc `Xsw K y s` of the side `s` of the active field, and the chart
`Psw y a` which carries the picture of the active field to the half-plane of the stage. Both are measurable (`meas_Xsw`, `meas_str`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (GoodSt ContStage)
open IGBlueprint.Lib.N50_2Fin (swE swS)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {K : ℝ} {y : ℂ} {s : Side}

/-- The time at which `y` is swallowed. -/
def tsw (y : ℂ) (a : Stage) : ℝ≥0 := (swE y a).toNNReal

/-- The word at this time. -/
def wsw (K : ℝ) (y : ℂ) (a : Stage) : Word := a.reword (criticalPair K) (tsw y a)

/-- The point is swallowed, and the word at this time has the shape of a closing chord. -/
def Cnd (K : ℝ) (y : ℂ) (a : Stage) : Prop := swE y a ≠ ⊤ ∧ wsw K y a ∈ Shp K

/-- The arc of the active field. -/
def Xs0 (K : ℝ) (y : ℂ) (s : Side) (p : Stage × HField) : Curve := arc K (dps (wsw K y p.1)) (p.1.active K p.2 (tsw y p.1)) s

/-- The arc, if the point is swallowed. -/
def Xsw (K : ℝ) (y : ℂ) (s : Side) (p : Stage × HField) : Curve :=
  if Cnd K y p.1 ∧ (Xs0 K y s p).trace ⊆ closure half then Xs0 K y s p else Curve.const pole

/-- The chart. -/
def Psw (y : ℂ) (a : Stage) : SphereMap := if tsw y a = 0 then id else exchange ∘ a.zipChart (tsw y a) ∘ exchange

theorem Xsw_sub (p : Stage × HField) : (Xsw K y s p).trace ⊆ closure half := by
  unfold Xsw
  split_ifs with h
  · exact h.2
  · rintro _ ⟨t, ht, rfl⟩
    rw [show (Curve.const pole).run t = pole from N5_2Fin.run_const (q := pole) (F := fun _ => pole) (fun _ => rfl) t ht]
    exact N1_1.pole_mem_closure_half

theorem Psw_cont {a : Stage} (ha : a ∈ GoodSt) : ContinuousOn (Psw y a) (closure half) := by
  unfold Psw
  split_ifs with h
  · exact continuousOn_id
  · exact N17_2Rev.continuous_exchange.comp_continuousOn
      ((LiftedFuture.zipChart_spec ha (pos_iff_ne_zero.2 h)).1.comp N17_2Rev.continuous_exchange.continuousOn fun x hx => exch_cl hx)

theorem meas_etac : MeasurableSet {a : Stage | Continuous a.η} := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) := comap_measurable _
  have h := (measurable_snd.comp measurable_snd).comp hS
  have h1 := h (measurableSet_singleton true)
  convert h1 using 1
  ext a
  exact (decide_eq_true_iff (p := Continuous a.η)).symm

/-- A stage with continuous coordinates. -/
def fx (a : Stage) : Stage := if a ∈ ContStage ∧ a.W 0 = 0 ∧ Continuous a.η then a else N42_1Fin.zeroStage

theorem fx_good {a : Stage} (h : a ∈ GoodSt) : fx a = a := ite_eq_left ⟨h.2.2.1, h.2.2.2, N4_3Start.eta_continuous h.1⟩

theorem meas_fx : Measurable fx :=
  Measurable.ite (StrongMarkov.measurableSet_contStage.inter (((N37_3Stage.measurable_W_at 0) (measurableSet_singleton 0)).inter meas_etac))
    measurable_id measurable_const

theorem fx_cont (a : Stage) : N42_1Fin.Cont (fx a) ∧ (fx a).W 0 = 0 := by
  unfold fx; split_ifs with h
  · exact ⟨⟨h.1, h.2.2⟩, h.2.1⟩
  · exact ⟨⟨⟨continuous_const, fun _ _ => continuous_const⟩, continuous_const⟩, rfl⟩

/-- **The swallowing time is measurable.** -/
theorem meas_swE (y : ℂ) : Measurable fun a : Stage => swE y (fx a) := by
  have h1 : ∀ t : ℝ≥0, MeasurableSet {a : Stage | t ∈ swS y (fx a)} := fun t => by
    have h2 : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life ∧ y ∈ QuantumZipper.fwdHull (fun s => StageLaw.reg (fun u => a.W (min u t)) s.toNNReal) t} :=
      N6_3.past_le (criticalPair 5) t _ (N50_2Fin.past_mem_hull (criticalPair 5) y t)
    convert meas_fx h2 using 1
    ext a
    exact and_congr_right fun _ => (N50_2Fin.past_hull_iff (fx_cont a).1.1.1 y t).symm
  have e : (fun a : Stage => swE y (fx a)) = fun a => ⨅ q : ℚ, if (q : ℝ).toNNReal ∈ swS y (fx a) then (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤ := by
    funext a
    refine le_antisymm (le_iInf fun q => ?_) ?_
    · split_ifs with h
      · exact sInf_le ⟨_, h, rfl⟩
      · exact le_top
    · by_contra hn
      obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (not_le.1 hn)
      obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := sInf_lt_iff.1 hc1
      obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min hlt hv.1)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (v : ℝ) < r by exact_mod_cast hr1)
      have hq0 : 0 ≤ (q : ℝ) := v.coe_nonneg.trans hq1.le
      have h3 : v ≤ (q : ℝ).toNNReal := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq1.le
      have h4 : (q : ℝ).toNNReal ≤ r := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq2.le
      have h5 := lt_min_iff.1 hr2
      have h6 : (q : ℝ).toNNReal ∈ swS y (fx a) := ⟨lt_of_le_of_lt (by exact_mod_cast h4) h5.2, N50_2Fin.hull_mono' _ h3 hv.2⟩
      have h7 := iInf_le (fun q : ℚ => if (q : ℝ).toNNReal ∈ swS y (fx a) then (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤) q
      rw [ite_eq_left h6] at h7
      exact absurd (hc2.trans_le h7) (not_lt.2 ((by exact_mod_cast h4 : (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ r).trans h5.1.le))
  rw [e]
  exact Measurable.iInf fun q => Measurable.ite (h1 _) measurable_const measurable_const

section
variable {Q : Measure (Stage × HField)}

theorem meas_tsw (y : ℂ) : Measurable fun a : Stage => tsw y (fx a) := ENNReal.measurable_toNNReal.comp (meas_swE y)

theorem meas_wsw (K : ℝ) (y : ℂ) : Measurable fun a : Stage => wsw K y (fx a) :=
  N42_1Fin.measurable_reword meas_fx (fun a => (fx_cont a).1) (meas_tsw y) measurable_const

theorem meas_cnd (K : ℝ) (y : ℂ) : MeasurableSet {a : Stage | Cnd K y (fx a)} :=
  ((meas_swE y) (measurableSet_singleton ⊤)).compl.inter ((meas_wsw K y) (meas_shp K))

theorem meas_Xsw' (hK : narrow K) : Measurable fun p : Stage × HField => Xsw K y s (fx p.1, p.2) := by
  have h1 : Measurable fun p : Stage × HField => Xs0 K y s (fx p.1, p.2) :=
    (meas_arc hK s).comp ((meas_dps.comp ((meas_wsw K y).comp measurable_fst)).prodMk
      (N37_3Hc.measurable_active' (meas_fx.comp measurable_fst) (fun p => (fx_cont p.1).1.1.1) (fun p => (fx_cont p.1).2)
        ((meas_tsw y).comp measurable_fst) measurable_snd K))
  exact Measurable.ite ((measurable_fst (meas_cnd K y)).inter (h1 N7_4Fin.meas_sub)) h1 measurable_const

variable (hQ : ∀ᵐ p ∂Q, p.1 ∈ GoodSt)
include hQ

theorem meas_Xsw (hK : narrow K) : AEMeasurable (Xsw K y s) Q :=
  ⟨_, meas_Xsw' hK, hQ.mono fun p hp => by beta_reduce; rw [fx_good hp]⟩

theorem meas_Psw {x : Sph} (hx : x ∈ closure half) : AEMeasurable (fun p : Stage × HField => Psw y p.1 x) Q := by
  refine N42_1Fin.aemeasurable_closure (D := half) (F := fun p : Stage × HField => Psw y p.1) (hQ.mono fun p hp => Psw_cont hp) ?_ hx
  rintro _ ⟨z, hz, rfl⟩
  have hz' : -z⁻¹ ∈ H := N7_1F.mapsTo_J hz
  have h1 : Measurable fun p : Stage × HField => (fx p.1).unzip (tsw y (fx p.1)) (-z⁻¹) :=
    (N37_3Gm.measurable_unzip meas_fx (fun a => (fx_cont a).1.1.1) (fun a => (fx_cont a).2) (meas_tsw y) hz').comp measurable_fst
  refine ⟨fun p => if tsw y (fx p.1) = 0 then pt z else exchange (pt ((fx p.1).unzip (tsw y (fx p.1)) (-z⁻¹))),
    Measurable.ite (((meas_tsw y).comp measurable_fst) (measurableSet_singleton 0)) measurable_const
      (N17_2Rev.continuous_exchange.measurable.comp (OnePoint.continuous_coe.measurable.comp h1)), hQ.mono fun p hp => ?_⟩
  beta_reduce
  rw [fx_good hp]
  unfold Psw
  split_ifs with h
  · rfl
  · show exchange (p.1.zipChart _ (exchange (pt z))) = _
    rw [show exchange (pt z) = pt (-z⁻¹) from N6_3.exchange_pt (N43_5Fin.ne_zero_of_H hz), (LiftedFuture.zipChart_spec hp (pos_iff_ne_zero.2 h)).2 _ hz']

/-- **The stretches of the arcs are measurable.** -/
theorem meas_str (hK : narrow K) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    AEMeasurable (fun p : Stage × HField => ((Xsw K y s p).part u v).map (Psw y p.1)) Q :=
  N42_1Fin.aemeasurable_mapCurve (hQ.mono fun _ hp => Psw_cont hp) (fun _ hx => meas_Psw hQ hx)
    ((N43_4Fin.measurable_partAt u v).comp_aemeasurable (meas_Xsw hQ hK))
    (ae_of_all _ fun _ => (N17_3Fin.part_sub _ ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩ huv).trans (Xsw_sub _))
end

end IGBlueprint.Lib.N63_1Fin
