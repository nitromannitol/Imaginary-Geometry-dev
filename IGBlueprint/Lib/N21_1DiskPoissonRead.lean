import IGBlueprint.Lib.N21_1DiskFlowRead
import IGBlueprint.Lib.N21_1DiskWindowSew

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc)

/-- The Poisson factor read on the Borel continuous-driver code. -/
def diskPoissonRead (p : DiskFlowInput) : ℝ :=
  if p.2.2∈radialDomain (decodeAngle p.1) p.2.1 then
    (radQ (diskMapRead p*cis (-decodeAngle p.1 p.2.1))).re else 0

theorem measurable_diskPoissonRead : Measurable diskPoissonRead := by
  have hW : Measurable fun p : DiskFlowInput => decodeAngle p.1 p.2.1 :=
    measurable_decodeAngle_eval.comp (measurable_fst.prodMk measurable_snd.fst)
  have hcis : Continuous cis := by unfold cis;fun_prop
  have hx := measurable_diskMapRead.mul (hcis.measurable.comp hW.neg)
  exact Measurable.ite measurableSet_diskSurvives (Complex.measurable_re.comp ((measurable_const.add hx).div (measurable_const.sub hx))) measurable_const

/-- For every genuine continuous driver, the coded reading equals the
frozen Poisson kernel at every point and every finite time. -/
theorem diskPoissonRead_eq {r : Radial} (hc : Continuous r.W) (t : ℝ≥0) (z : ℂ) :
    diskPoissonRead (enc r.W,t,z)=r.poisson t z := by
  unfold diskPoissonRead diskMapRead
  simp only [Prod.fst,Prod.snd,decodeAngle_enc hc]
  by_cases hz : z∈radialDomain r.W t
  · rw [if_pos hz,if_pos hz,Radial.poisson]
    exact (if_pos (show z∈r.dom t from hz)).symm
  · rw [if_neg hz]
    exact (show r.poisson t z=0 from if_neg hz).symm

/-- The tested Poisson factor is jointly Borel in the continuous
driver code and finite time. -/
def diskTestPoissonRead (φ : DiskTest) (p : PCode × ℝ≥0) : ℝ :=
  ∫ z,diskPoissonRead (p.1,p.2,z)*φ z

theorem measurable_diskTestPoissonRead (φ : DiskTest) : Measurable (diskTestPoissonRead φ) := by
  have h : Measurable fun q : (PCode × ℝ≥0) × ℂ => diskPoissonRead (q.1.1,q.1.2,q.2)*φ q.2 :=
    (measurable_diskPoissonRead.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
      (φ.continuous.measurable.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem diskTestPoissonRead_eq {r : Radial} (hc : Continuous r.W) (t : ℝ≥0) (φ : DiskTest) :
    diskTestPoissonRead φ (enc r.W,t)=against (r.poisson t) φ := by
  unfold diskTestPoissonRead against
  simp_rw [diskPoissonRead_eq hc t]

/-- A finite-time radial disk solution depends only on the driver
values through that time. -/
theorem diskSol_congr_driver {W W' : Angle} {t : ℝ≥0} {z : ℂ} {y : ℝ → ℂ}
    (h : EqOn W W' (Iic t)) : DiskSol W t z y ↔ DiskSol W' t z y := by
  constructor <;> intro hs
  · refine ⟨hs.1,hs.2.1,fun u hu => ?_⟩
    have he : W u.toNNReal=W' u.toNNReal := h (Real.toNNReal_le_iff_le_coe.2 hu.2)
    rw [← he]
    exact hs.2.2 u hu
  · refine ⟨hs.1,hs.2.1,fun u hu => ?_⟩
    have he : W u.toNNReal=W' u.toNNReal := h (Real.toNNReal_le_iff_le_coe.2 hu.2)
    rw [he]
    exact hs.2.2 u hu

/-- Poisson readings are causal, including the swallowed-point test. -/
theorem radial_poisson_congr_driver {r r' : Radial} {t : ℝ≥0} (h : EqOn r.W r'.W (Iic t)) :
    r.poisson t=r'.poisson t := by
  funext z
  have he : z∈r.dom t ↔ z∈r'.dom t := by
    constructor <;> rintro ⟨y,hy⟩
    · exact ⟨y,(diskSol_congr_driver h).1 hy⟩
    · exact ⟨y,(diskSol_congr_driver h).2 hy⟩
  by_cases hz : z∈r.dom t
  · obtain ⟨y,hy⟩ := hz
    have hg : r.g t z=r'.g t z := (radialMap_eq hy).trans (radialMap_eq ((diskSol_congr_driver h).1 hy)).symm
    rw [Radial.poisson,Radial.poisson,if_pos (show z∈r.dom t from ⟨y,hy⟩),if_pos (he.1 ⟨y,hy⟩),hg,h (mem_Iic.2 le_rfl)]
  · rw [Radial.poisson,Radial.poisson,if_neg hz,if_neg (fun h' => hz (he.2 h'))]

/-- Every earlier tested Poisson value can be read from the actual
stopped radial driver record, without future information. -/
theorem diskTestPoissonRead_past {r : Radial} (hc : Continuous r.W) {s t : ℝ≥0} (hst : s≤t) (φ : DiskTest) :
    diskTestPoissonRead φ (enc (r.past t).1,s)=against (r.poisson s) φ := by
  let r' : Radial := ⟨(r.past t).1,(r.past t).2.1,(r.past t).2.2⟩
  have hc' : Continuous r'.W := hc.comp (continuous_const.min continuous_id)
  have he : r'.poisson s=r.poisson s := radial_poisson_congr_driver fun u hu => by
    change r.W (min t u)=r.W u
    rw [min_eq_right (hu.trans hst)]
  rw [show (r.past t).1=r'.W from rfl,diskTestPoissonRead_eq hc' s φ,he]

end IGBlueprint.Lib.N21_1Pair
