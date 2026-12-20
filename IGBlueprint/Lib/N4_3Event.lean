import IGBlueprint.Lib.N4_3
import IGBlueprint.Lib.N6_2Parts
import IGBlueprint.Lib.N1_1LiftMeas

/-! A Borel event containing every fresh landing. After some rational
time the next visit to the complement of the half plane is the given
point. The endpoint may occur at time one. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology
local notation "I" => unitInterval

namespace IGBlueprint.Lib.N4_3

def meets (r b : ℝ) (K : Set Sph) : Set Curve :=
  {c | ∃ u : I, (u : ℝ) ∈ Icc r b ∧ c.rep u ∈ K}

theorem measurable_meets (r b : ℝ) {K : Set Sph} (hK : IsClosed K) :
    MeasurableSet (meets r b K) :=
  CurveRepMeasurable.measurable_rep
    (N6_2Parts.isClosed_hit (C := (Subtype.val : I → ℝ) ⁻¹' Icc r b)
      (isClosed_Icc.preimage continuous_subtype_val) hK).measurableSet

def afterCut (r : ℝ) (x : ℝ) : Set Curve :=
  meets r 1 {realPt x} ∩ ⋂ q : ℚ, ((meets r q halfᶜ)ᶜ ∪ meets r q {realPt x})

def landing (x : ℝ) : Set Curve :=
  ⋃ r : ℚ, ⋃ (_ : 0 < (r : ℝ)), {c : Curve | c.run r ∈ half} ∩ afterCut r x

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem measurable_landing (x : ℝ) : MeasurableSet (landing x) := by
  have ho : IsOpen half := OnePoint.isOpenMap_coe _
    (show IsOpen H from isOpen_lt continuous_const Complex.continuous_im)
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
    ((N1_1.measurable_run _) ho.measurableSet).inter ((measurable_meets _ _ isClosed_singleton).inter (MeasurableSet.iInter fun q =>
      (measurable_meets _ _ ho.isClosed_compl).compl.union
        (measurable_meets _ _ isClosed_singleton)))

theorem fresh_mem_landing {x : ℝ} {c : Curve} (hc : Fresh c x) : c ∈ landing x := by
  obtain ⟨a,b,ha,hab,hb,hend,-,-,hH,-⟩ := hc
  obtain ⟨r,har,hrb⟩ := exists_rat_btwn hab
  have hr := ha.trans_lt har
  let v : I := ⟨b, (hr.trans hrb).le, hb⟩
  have hv : c.rep v = realPt x := (N1_2.run_eq_rep c v).symm.trans hend
  refine mem_iUnion.2 ⟨r, mem_iUnion.2 ⟨hr, hH ⟨r,⟨har,hrb⟩,rfl⟩, ⟨⟨v,⟨hrb.le,hb⟩,hv⟩,mem_iInter.2 fun q => ?_⟩⟩⟩
  by_cases h : b ≤ (q : ℝ)
  · exact Or.inr ⟨v,⟨hrb.le,h⟩,hv⟩
  · left
    rintro ⟨u,hu,he⟩
    exact he (hH ⟨u,⟨har.trans_le hu.1,hu.2.trans_lt (not_le.1 h)⟩,N1_2.run_eq_rep c u⟩)

theorem landing_interval {x : ℝ} {c : Curve} (hc : c ∈ landing x) :
    ∃ u v : I, 0 < u ∧ u < v ∧ c.rep v = realPt x ∧ ∀ s ∈ Ico u v, c.rep s ∈ half := by
  obtain ⟨r,hr⟩ := mem_iUnion.1 hc
  obtain ⟨hr,hu,⟨⟨b,hb,he⟩,hcut⟩⟩ := mem_iUnion.1 hr
  let u : I := ⟨r,hr.le,hb.1.trans b.2.2⟩
  have hcu : IsClosed (Ici u ∩ c.rep ⁻¹' {realPt x}) :=
    isClosed_Ici.inter (isClosed_singleton.preimage c.rep.continuous)
  obtain ⟨v,hv,hmin⟩ := hcu.isCompact.exists_isMinOn ⟨b,hb.1,he⟩ (continuousOn_id)
  have huv : u < v := by
    refine lt_of_le_of_ne hv.1 fun huv => ?_
    have hrun : c.run r = realPt x :=
      (N1_2.run_eq_rep c u).trans ((congrArg (fun t => c.rep t) huv).trans hv.2)
    change c.run r ∈ half at hu
    rw [hrun] at hu
    obtain ⟨z,hz,heq⟩ := hu
    have ez : z = (x : ℂ) := OnePoint.coe_injective heq
    change 0 < z.im at hz
    simp [ez] at hz
  refine ⟨u,v,hr,huv,hv.2,?_⟩
  intro s hs
  by_contra hn
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (s : ℝ) < v from hs.2)
  have hm : c ∈ meets r q halfᶜ := ⟨s, ⟨hs.1,hq.le⟩,hn⟩
  obtain ⟨w,hw,hwx⟩ := (mem_iInter.1 hcut q).resolve_left (fun h => h hm)
  have hvw : (v : ℝ) ≤ w := hmin (show w ∈ Ici u ∩ c.rep ⁻¹' {realPt x} from ⟨hw.1,hwx⟩)
  exact (not_lt.2 (hvw.trans hw.2)) hq'

end IGBlueprint.Lib.N4_3
