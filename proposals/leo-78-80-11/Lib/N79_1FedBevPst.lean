import IGBlueprint.Lib.N79_1FedBevSep
import IGBlueprint.Lib.N79_1FedBevVal
import IGBlueprint.Lib.N79_1FedPsdCpl

/-!
# `BadEvent` of node 79.1: the past of the reference path is measurable

`past_family`: for almost every code, `Past I x r s` is the union of the images of countably many continuous paths, which are measurable functions of the code, over the
indices of countably many events.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1FedBev

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N24_2Fin (pc pd)
open IGBlueprint.Lib.N22_1Fin (StdAe)

/-- The driver of a code. -/
def drv (z : Cod) : Angle := (pd z).1.W

theorem drv_meas (u : ℝ≥0) : Measurable fun z => drv z u :=
  N21_1Pair.measurable_decodeRadial_W.comp (measurable_fst.prodMk measurable_const)

open Classical in
/-- The tip, on the good codes. -/
def tpv (G : Set Cod) (z : Cod) (u : ℝ≥0) : ℂ := if z ∈ G then N20_1T.tipM u (drv z) else 0

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {α : ℝ → ℝ} {G : Set Cod} {s : ℝ≥0}

theorem tip_cont {r : Radial} (hr : Rn p I r) : Continuous (radialTip r.W) := by
  have : radialTip r.W = fun u => Complex.exp (Complex.I * radialCoverTip r.W u) := funext fun u => (hr.exp u).symm
  rw [this]
  exact Complex.continuous_exp.comp (continuous_const.mul hr.cont)

theorem tpv_eq (hG : ∀ z ∈ G, Rn p I (pd z).1) {z : Cod} (hz : z ∈ G) : tpv G z = radialTip (drv z) := by
  have hA := (hG z hz).run.gen
  funext u
  unfold tpv
  rw [ite_eq_left hz]
  exact N20_1T.tipM_eq hA.cont (hA.gen0 u)

theorem tpv_cont (hG : ∀ z ∈ G, Rn p I (pd z).1) (z : Cod) : Continuous (tpv G z) := by
  by_cases hz : z ∈ G
  · rw [tpv_eq hG hz]; exact tip_cont (hG z hz)
  · have : tpv G z = fun _ => 0 := funext fun u => ite_eq_right hz
    rw [this]; exact continuous_const

theorem tpv_meas (hG : ∀ z ∈ G, Rn p I (pd z).1) (hm : MeasurableSet G) : Measurable fun q : ℝ≥0 × Cod => tpv G q.2 q.1 := by
  refine measurable_uncurry_of_continuous_of_measurable (u := fun u z => tpv G z u) (tpv_cont hG) fun u => ?_
  exact Measurable.ite hm ((N20_1T.measurable_tipM u).comp (Measurable.of_eval fun v => drv_meas v)) measurable_const

/-- The good codes with their paths. -/
def Vs (I : AnnularCut) (α : ℝ → ℝ) (x : ℝ) (G : Set Cod) : Set (Cod × (ℝ≥0 × C(unitInterval, ℂ))) :=
  {q | q.1 ∈ G ∧ Val I α x (drv q.1 0) (radialTip (drv q.1)) q.2.1 q.2.2}

theorem ev_meas {Ω : Type} [MeasurableSpace Ω] {Y : Ω → C(unitInterval, ℂ)} (hY : Measurable Y) {v : Ω → unitInterval} (hv : Measurable v) :
    Measurable fun ω => Y ω (v ω) :=
  (continuous_eval (F := C(unitInterval, ℂ))).measurable.comp (hY.prodMk hv)

instance ne_sigma : SigmaCompactSpace {q : unitInterval × unitInterval // q.1 ≠ q.2} := by
  have : LocallyCompactSpace {q : unitInterval × unitInterval // q.1 ≠ q.2} := (isOpen_ne_fun continuous_fst continuous_snd).locallyCompactSpace
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

theorem Vs_meas (hI : I.marked) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus) (hαc : Continuous α)
    (hc : ∀ y : ℝ, Tendsto (stubMap I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (cis (α y))))
    (hG : ∀ z ∈ G, Rn p I (pd z).1) (hm : MeasurableSet G) : MeasurableSet (Vs I α x G) := by
  have hM : Continuous (ext x (stubMap I) fun y => cis (α y)) :=
    ext_cont hx (ref_read I hI ht).1.continuousOn (by unfold cis; fun_prop) hc
  have hY : Measurable fun q : Cod × (ℝ≥0 × C(unitInterval, ℂ)) => q.2.2 := measurable_snd.comp measurable_snd
  have hτ : Measurable fun q : Cod × (ℝ≥0 × C(unitInterval, ℂ)) => q.2.1 := measurable_fst.comp measurable_snd
  have hev : ∀ v : unitInterval, Measurable fun q : Cod × (ℝ≥0 × C(unitInterval, ℂ)) => q.2.2 v := fun v => ev_meas hY measurable_const
  have e : Vs I α x G = {q | q.1 ∈ G} ∩ ({q | 0 < q.2.1} ∩ ({q | ∀ v : {v : unitInterval × unitInterval // v.1 ≠ v.2}, 0 < dist (q.2.2 v.1.1) (q.2.2 v.1.2)} ∩
      (({q | ∀ v : unitInterval, -(q.2.2 v).re ≤ 0} ∩ {q | ∀ v : unitInterval, (q.2.2 v).re - x ≤ 0}) ∩
      ({q | ∀ v : unitInterval, dist (ext x (stubMap I) (fun y => cis (α y)) (q.2.2 v)) (tpv G q.1 (tm q.2.1 v)) ≤ 0} ∩
      ({q | (q.2.2 0).re = 0} ∩ {q | α (q.2.2 0).im = drv q.1 0}))))) := by
    ext q
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨h0, h.pos, fun v => dist_pos.2 (h.inj.ne v.2), ⟨fun v => neg_nonpos.2 (h.re v).1, fun v => sub_nonpos.2 (h.re v).2⟩, fun v => ?_, h.base, h.start⟩
      rw [h.map v, tpv_eq hG h0, dist_self]
    · rintro ⟨h0, h1, h2, ⟨h3, h4⟩, h5, h6, h7⟩
      refine ⟨h0, h1, fun v w e => by_contra fun hne => ?_, fun v => ⟨neg_nonpos.1 (h3 v), sub_nonpos.1 (h4 v)⟩, fun v => ?_, h6, h7⟩
      · exact (h2 ⟨(v, w), hne⟩).ne' (dist_eq_zero.2 e)
      · have := dist_le_zero.1 (h5 v)
        rwa [tpv_eq hG h0] at this
  rw [e]
  refine (measurable_fst hm).inter ((measurableSet_lt measurable_const hτ).inter (.inter ?_ (.inter (.inter ?_ ?_) (.inter ?_ (.inter ?_ ?_)))))
  · exact all_pos (fun q => (q.2.2.continuous.comp (continuous_fst.comp continuous_subtype_val)).dist (q.2.2.continuous.comp (continuous_snd.comp continuous_subtype_val)))
      fun v => (hev _).dist (hev _)
  · exact all_le (fun q => (Complex.continuous_re.comp q.2.2.continuous).neg) fun v => (Complex.measurable_re.comp (hev v)).neg
  · exact all_le (fun q => (Complex.continuous_re.comp q.2.2.continuous).sub continuous_const) fun v => (Complex.measurable_re.comp (hev v)).sub measurable_const
  · refine all_le (fun q => (hM.comp q.2.2.continuous).dist ((tpv_cont hG _).comp (tm_cont.comp (continuous_const.prodMk continuous_id)))) fun v => ?_
    refine (hM.measurable.comp (hev v)).dist ((tpv_meas hG hm).comp (Measurable.prodMk ?_ measurable_fst))
    exact measurable_const.mul hτ
  · exact measurableSet_eq_fun (Complex.measurable_re.comp (hev 0)) measurable_const
  · exact measurableSet_eq_fun (hαc.measurable.comp (Complex.measurable_im.comp (hev 0))) ((drv_meas 0).comp measurable_fst)

/-- The path up to the time `σ z`, on `[0, 1]`. -/
def cutp (σ : Cod → ℝ≥0) (q : Cod × (ℝ≥0 × C(unitInterval, ℂ))) : C(unitInterval, ℂ) :=
  ⟨fun v => q.2.2 (pls q.2.1 (tm (σ q.1) v)), q.2.2.continuous.comp ((pls_cont _).comp (tm_cont.comp (continuous_const.prodMk continuous_id)))⟩

theorem cutp_meas {σ : Cod → ℝ≥0} (hσ : Measurable σ) : Measurable (cutp σ) := by
  refine ContinuousMap.measurable_iff_eval.2 fun v => ?_
  refine ev_meas (measurable_snd.comp measurable_snd) ?_
  refine continuous_projIcc.measurable.comp (Measurable.div (measurable_coe_nnreal_real.comp ?_) (measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd)))
  exact measurable_const.mul (hσ.comp measurable_fst)

end IGBlueprint.Lib.N79_1FedBev
