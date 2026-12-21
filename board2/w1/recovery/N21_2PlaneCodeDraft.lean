import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N20_0RecordMeas
import IGBlueprint.Lib.N21_3Third

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair
open InteractingSLE.Sec2.Assembly (PCode enc)

abbrev RealPathCode := PCode × PCode
abbrev PlaneCode := RealPathCode × (RealPathCode × (RealPathCode × RealPathCode))

/-- Use the existing dyadic continuous path decoder on the two half
lines, joining their values at zero. -/
def decodeRealPath (c : RealPathCode) (t : ℝ) : ℝ :=
  if 0≤t then decodeAngle c.1 t.toNNReal
  else decodeAngle c.2 (-t).toNNReal-decodeAngle c.2 0+decodeAngle c.1 0

def encodeRealPath (f : ℝ→ℝ) : RealPathCode :=
  (enc fun t=>f t,enc fun t=>f (-t:ℝ))

theorem continuous_decodeRealPath (c : RealPathCode) : Continuous (decodeRealPath c) := by
  unfold decodeRealPath
  apply Continuous.if_le ((continuous_decodeAngle c.1).comp continuous_real_toNNReal)
    ((((continuous_decodeAngle c.2).comp (continuous_real_toNNReal.comp continuous_neg)).sub continuous_const).add continuous_const) continuous_const continuous_id
  intro t ht
  have ht' : t=0 := ht.symm
  subst t
  simp

theorem decodeRealPath_encode {f : ℝ→ℝ} (hf : Continuous f) :
    decodeRealPath (encodeRealPath f)=f := by
  funext t
  unfold decodeRealPath encodeRealPath
  have hp : Continuous (fun t : ℝ≥0=>f t) := hf.comp NNReal.continuous_coe
  have hn : Continuous (fun t : ℝ≥0=>f (-t:ℝ)) := hf.comp NNReal.continuous_coe.neg
  simp only [Prod.fst,Prod.snd,decodeAngle_enc hp,decodeAngle_enc hn]
  split_ifs with ht
  · simp only [Real.coe_toNNReal _ ht]
  · simp only [Real.coe_toNNReal _ (neg_nonneg.mpr (le_of_not_ge ht)),neg_neg,NNReal.coe_zero,neg_zero,sub_add_cancel]

theorem measurable_encodeRealPath : Measurable encodeRealPath :=
  (IGBlueprint.Lib.OneStrong.measurable_enc.comp (Measurable.of_eval fun t=>measurable_pi_apply (t:ℝ))).prodMk
    (IGBlueprint.Lib.OneStrong.measurable_enc.comp (Measurable.of_eval fun t=>measurable_pi_apply (-(t:ℝ))))

theorem measurable_decodeRealPath : Measurable decodeRealPath := by
  apply Measurable.of_eval
  intro t
  unfold decodeRealPath
  split_ifs
  · exact (measurable_pi_apply t.toNNReal).comp (measurable_decodeAngle.comp measurable_fst)
  · exact (((measurable_pi_apply (-t).toNNReal).comp (measurable_decodeAngle.comp measurable_snd)).sub
      ((measurable_pi_apply 0).comp (measurable_decodeAngle.comp measurable_snd))).add
      ((measurable_pi_apply 0).comp (measurable_decodeAngle.comp measurable_fst))

def encodePlane (e : PlaneRay) : PlaneCode :=
  (encodeRealPath e.U,encodeRealPath e.X,encodeRealPath (fun t=>(e.η t).re),encodeRealPath (fun t=>(e.η t).im))

def decodePlane (c : PlaneCode) : PlaneRay :=
  ⟨decodeRealPath c.1,decodeRealPath c.2.1,
    fun t=>(decodeRealPath c.2.2.1 t:ℂ)+(decodeRealPath c.2.2.2 t:ℂ)*Complex.I⟩

theorem decodePlane_cont (c : PlaneCode) : decodePlane c∈IGBlueprint.Lib.N20_0.planeCont :=
  ⟨⟨continuous_decodeRealPath _,(Complex.continuous_ofReal.comp (continuous_decodeRealPath _)).add ((Complex.continuous_ofReal.comp (continuous_decodeRealPath _)).mul continuous_const)⟩,continuous_decodeRealPath _⟩

theorem measurable_encodePlane : Measurable encodePlane := by
  exact (measurable_encodeRealPath.comp N20_0.measurable_planeU).prodMk
    ((measurable_encodeRealPath.comp N20_0.measurable_planeX).prodMk
      ((measurable_encodeRealPath.comp (Measurable.of_eval fun t=>Complex.measurable_re.comp ((measurable_pi_apply t).comp N20_0.measurable_planeη))).prodMk
        (measurable_encodeRealPath.comp (Measurable.of_eval fun t=>Complex.measurable_im.comp ((measurable_pi_apply t).comp N20_0.measurable_planeη)))))

theorem measurable_decodePlane : Measurable decodePlane := by
  apply measurable_comap_iff.2
  have he (c : PlaneCode) : ((decodePlane c).U,(decodePlane c).X,(decodePlane c).η,
      decide (Continuous (decodePlane c).U∧Continuous (decodePlane c).η),decide (Continuous (decodePlane c).X)) =
      ((decodePlane c).U,(decodePlane c).X,(decodePlane c).η,true,true) := by
    simp [(decodePlane_cont c).1,(decodePlane_cont c).2]
  change Measurable (fun c : PlaneCode=>((decodePlane c).U,(decodePlane c).X,(decodePlane c).η,
      decide (Continuous (decodePlane c).U∧Continuous (decodePlane c).η),decide (Continuous (decodePlane c).X)))
  simp only [he]
  have hη : Measurable (fun c : PlaneCode=>(decodePlane c).η) := by
    apply Measurable.of_eval
    intro t
    exact (Complex.measurable_ofReal.comp ((measurable_pi_apply t).comp (measurable_decodeRealPath.comp measurable_snd.snd.fst))).add
      ((Complex.measurable_ofReal.comp ((measurable_pi_apply t).comp (measurable_decodeRealPath.comp measurable_snd.snd.snd))).mul_const Complex.I)
  exact (measurable_decodeRealPath.comp measurable_fst).prodMk
    ((measurable_decodeRealPath.comp measurable_snd.fst).prodMk (hη.prodMk measurable_const))

theorem decodePlane_encode {e : PlaneRay} (he : e∈N20_0.planeCont) :
    decodePlane (encodePlane e)=e := by
  cases e with
  | mk U X η=>
    have hU : Continuous U := he.1.1
    have hX : Continuous X := he.2
    have hη : Continuous η := he.1.2
    have hre : Continuous (fun t=>(η t).re) := Complex.continuous_re.comp hη
    have him : Continuous (fun t=>(η t).im) := Complex.continuous_im.comp hη
    simp only [decodePlane,encodePlane,decodeRealPath_encode hU,decodeRealPath_encode hX,
      decodeRealPath_encode hre,decodeRealPath_encode him,Complex.re_add_im]

theorem rayLaw_decode_encode (p : Seed) (hp : p.good) :
    (p.rayLaw.map encodePlane).map decodePlane=p.rayLaw := by
  rw [Measure.map_map measurable_decodePlane measurable_encodePlane]
  have he : decodePlane ∘ encodePlane=ᵐ[p.rayLaw] id := by
    filter_upwards [(N21_3.rayLaw_planeLaw p hp).2.1] with e he
    exact decodePlane_encode ⟨N20_0.continuous_of_generated he.1,he.2.1⟩
  rw [Measure.map_congr he,Measure.map_id]

end IGBlueprint.Lib.N21_2
