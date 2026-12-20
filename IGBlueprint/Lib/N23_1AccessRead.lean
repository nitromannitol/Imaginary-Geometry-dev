import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N20_2ColD
import IGBlueprint.Lib.SectorSeparation

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N23_1
open IGBlueprint

/-- Borel readout of the inverse radial map at a fixed boundary point. -/
def boundaryM (s : ℝ≥0) (z : ℂ) (g : Angle) :=
  limUnder atTop fun n : ℕ => radialInv (N20_1T.toC g) s (N20_2.rseq z n)

theorem measurable_boundaryM (s : ℝ≥0) {z : ℂ} (hz : ‖z‖ = 1) :
    Measurable (boundaryM s z) :=
  (StronglyMeasurable.limUnder (l := atTop) (f := fun (n : ℕ) g =>
    radialInv (N20_1T.toC g) s (N20_2.rseq z n)) fun n =>
      ((N20_1T.continuous_radialInv_point s (mem_ball_zero_iff.1 (N20_2.rseq_mem hz n))).measurable.comp
        N20_1T.measurable_toC).stronglyMeasurable).measurable

theorem boundaryM_eq {s : ℝ≥0} {g : Angle} (hc : Continuous g) (hg : diskGenerated g s)
    {z : ℂ} (hz : ‖z‖ = 1) : boundaryM s z g = radialInv g s z := by
  unfold boundaryM
  rw [N20_1T.toC_of_continuous hc]
  exact (N20_2.tendsto_radialInv hg hz).limUnder_eq

/-- Countable rational angles used to recover a single access. -/
def accessSample (k : ℕ) : ℂ := cis ((Denumerable.ofNat ℚ k : ℚ) : ℝ)

theorem sample_mem_circle (k : ℕ) : accessSample k ∈ circle :=
  SectorSeparation.cis_mem_circle _

def NearAccess (s : ℝ≥0) (y : ℂ) (n k : ℕ) (g : Angle) : Prop :=
  dist (boundaryM s (accessSample k) g) y < 1 / ((n : ℝ) + 1)

theorem measurableSet_nearAccess (s : ℝ≥0) (y : ℂ) (n k : ℕ) :
    MeasurableSet {g : Angle | NearAccess s y n k g} :=
  measurableSet_lt ((measurable_boundaryM s (mem_sphere_zero_iff_norm.1 (sample_mem_circle k))).dist
    measurable_const) measurable_const

theorem exists_nearAccess_or_none (s : ℝ≥0) (y : ℂ) (n : ℕ) (g : Angle) :
    ∃ k, NearAccess s y n k g ∨ ¬ ∃ j, NearAccess s y n j g := by
  by_cases h : ∃ j, NearAccess s y n j g
  · obtain ⟨k,hk⟩ := h
    exact ⟨k,Or.inl hk⟩
  · exact ⟨0,Or.inr h⟩

def selectAccess (s : ℝ≥0) (y : ℂ) (n : ℕ) (g : Angle) : ℂ :=
  accessSample (Nat.find (exists_nearAccess_or_none s y n g))

theorem measurable_selectAccess (s : ℝ≥0) (y : ℂ) (n : ℕ) : Measurable (selectAccess s y n) := by
  apply measurable_from_nat.comp
  refine measurable_find _ fun k => ?_
  have h2 : MeasurableSet {g : Angle | ∃ j, NearAccess s y n j g} := by
    simp only [setOf_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_nearAccess s y n j
  exact (measurableSet_nearAccess s y n k).union h2.compl

/-- When a boundary point has exactly one preimage, its access is the
limit of the rational approximate preimages. This is Borel in the
original driving observations. -/
def accessRead (s : ℝ≥0) (y : ℂ) (g : Angle) : ℂ :=
  limUnder atTop fun n : ℕ => selectAccess s y n g

theorem measurable_accessRead (s : ℝ≥0) (y : ℂ) : Measurable (accessRead s y) :=
  (StronglyMeasurable.limUnder (l := atTop) (f := fun (n : ℕ) g => selectAccess s y n g)
    fun n => (measurable_selectAccess s y n).stronglyMeasurable).measurable

theorem exists_nearAccess {s : ℝ≥0} {g : Angle} (hc : Continuous g) (hg : diskGenerated g s)
    {y z : ℂ} (hz : z ∈ circle) (he : radialInv g s z = y) (n : ℕ) :
    ∃ k, NearAccess s y n k g := by
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hmap : Continuous fun θ : ℝ => radialInv g s (cis θ) :=
    continuousOn_univ.1 (hg.1.comp hcis.continuousOn fun θ _ => N20_2.mem_closure_D
      (mem_sphere_zero_iff_norm.1 (SectorSeparation.cis_mem_circle θ)))
  have hArg : cis (Complex.arg z) = z := by
    have h := SectorSeparation.eq_cpt_arg (show pt z ∈ unitCircle from ⟨z,hz,rfl⟩)
    exact OnePoint.coe_injective h
  have ht : Complex.arg z ∈ {θ | dist (radialInv g s (cis θ)) y < 1 / ((n : ℝ) + 1)} := by
    change dist (radialInv g s (cis (Complex.arg z))) y < _
    rw [hArg,he,dist_self]
    positivity
  obtain ⟨r,hr⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_Iio.preimage (hmap.dist continuous_const)) ⟨_,ht⟩
  let j := (Denumerable.eqv ℚ) r
  have hj : Denumerable.ofNat ℚ j = r := (Denumerable.eqv ℚ).symm_apply_apply r
  refine ⟨j,?_⟩
  unfold NearAccess accessSample
  rw [hj,boundaryM_eq hc hg (mem_sphere_zero_iff_norm.1 (SectorSeparation.cis_mem_circle _))]
  exact hr

theorem accessRead_eq {s : ℝ≥0} {g : Angle} (hc : Continuous g) (hg : diskGenerated g s)
    {y z : ℂ} (hz : z ∈ circle) (he : radialInv g s z = y)
    (hu : {w ∈ circle | radialInv g s w = y}.Subsingleton) : accessRead s y g = z := by
  have hNear (n : ℕ) := exists_nearAccess hc hg hz he n
  have hdist (n : ℕ) : dist (radialInv g s (selectAccess s y n g)) y < 1 / ((n : ℝ) + 1) := by
    have h := (Nat.find_spec (exists_nearAccess_or_none s y n g)).resolve_right (not_not_intro (hNear n))
    change dist (boundaryM s (selectAccess s y n g) g) y < _ at h
    have hsel : ‖selectAccess s y n g‖ = 1 := mem_sphere_zero_iff_norm.1
      (sample_mem_circle (Nat.find (exists_nearAccess_or_none s y n g)))
    rwa [boundaryM_eq hc hg hsel] at h
  have hlim : Tendsto (fun n => selectAccess s y n g) atTop (𝓝 z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let S := circle ∩ {w : ℂ | ε ≤ dist w z}
    have hS : IsCompact S := (isCompact_sphere (0 : ℂ) 1).inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
    have hSin : S ⊆ closure D := fun w hw => N20_2.mem_closure_D (mem_sphere_zero_iff_norm.1 hw.1)
    have hSpos : ∀ w ∈ S, 0 < dist (radialInv g s w) y := by
      intro w hw
      apply dist_pos.2
      intro hwEq
      have hwz := hu ⟨hw.1,hwEq⟩ ⟨hz,he⟩
      have h : ε ≤ dist w z := hw.2
      rw [hwz,dist_self] at h
      linarith
    obtain ⟨a,ha,hmin⟩ := hS.exists_forall_le' (continuous_dist.comp_continuousOn ((hg.1.mono hSin).prodMk continuousOn_const)) hSpos
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt ha
    refine ⟨N,fun n hn => ?_⟩
    by_contra! h
    have hmem : selectAccess s y n g ∈ S := ⟨sample_mem_circle _,h⟩
    have hsmall : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.succ_le_succ hn
    exact (not_lt_of_ge (hmin _ hmem)) ((hdist n).trans_le (hsmall.trans hN.le))
  exact hlim.limUnder_eq

end IGBlueprint.Lib.N23_1
