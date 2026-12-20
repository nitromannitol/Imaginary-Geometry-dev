import IGBlueprint.Lib.N4_6FutureMap
import InteractingSLE.Spec.Sec7.SideHeightRange

/-! Interior times are dense before the life of every generating Loewner trace:
otherwise the hull would have constant capacity on a positive interval. The
same density holds on the canonical clock of its zipped image. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6LiftDense

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6Zip
open IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.PathMeasurable
open IGBlueprint.Lib.N4_5ZF (par par_lt tm tm_par tm_injOn Alive alive_mono alive_of_top raw_par raw_dead)
local notation "I" => unitInterval

/-- A generating trace has an interior point in every strictly pre-lifetime
nonempty time interval. -/
theorem exists_interior_between {b : Stage} (hb : b.generated) (hW : Continuous b.W)
    (hW0 : b.W 0 = 0) {s r : ℝ≥0} (hsr : s < r) (hr : (r : ℝ≥0∞) < b.life) :
    ∃ u ∈ Ioo s r, b.η u ∈ H := by
  by_contra hn
  push Not at hn
  obtain ⟨u,hsu,hur⟩ := exists_between hsr
  have hu : (u : ℝ≥0∞) < b.life := (ENNReal.coe_le_coe.2 hur.le).trans_lt hr
  have hs : (s : ℝ≥0∞) < b.life := (ENNReal.coe_le_coe.2 hsu.le).trans_lt hu
  have he : b.track s ∩ QuantumZipper.H = b.track u ∩ QuantumZipper.H := by
    apply Subset.antisymm
    · exact inter_subset_inter (image_mono (Icc_subset_Icc_right hsu.le)) subset_rfl
    · rintro z ⟨⟨v,hv,rfl⟩,hz⟩
      have hvs : v ≤ s := by
        by_contra h
        exact hn v ⟨lt_of_not_ge h,hv.2.trans_lt hur⟩ hz
      exact ⟨⟨v,⟨hv.1,hvs⟩,rfl⟩,hz⟩
  have hfill : fillH (b.track s) = fillH (b.track u) := by
    rw [← Sec7.SideHeight.fillH_inter_H (b.track s),he,Sec7.SideHeight.fillH_inter_H]
  let W := fun x : ℝ => b.W x.toNNReal
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hW0' : W 0 = 0 := by simpa only [W,Real.toNNReal_zero] using hW0
  have hA := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hb.1 hs
  have hB := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hb.1 hu
  have he' : (⟨QuantumZipper.fwdHull W s,isHPHull_fwdHull hWc s.coe_nonneg⟩ : HPHull) =
      ⟨QuantumZipper.fwdHull W u,isHPHull_fwdHull hWc u.coe_nonneg⟩ := by
    apply Subtype.ext
    change QuantumZipper.fwdHull W s = QuantumZipper.fwdHull W u
    rw [hA,hB]
    exact hfill
  have hc := congrArg HPHull.hcap he'
  rw [hcap_fwdHull hWc hW0' s.coe_nonneg,hcap_fwdHull hWc hW0' u.coe_nonneg] at hc
  exact hsu.ne (Subtype.ext (show (s : ℝ) = u by linarith only [hc]))

/-- Each alive time is in the closure of the interior alive times. -/
theorem mem_closure_interior_times {b : Stage} (hb : b.generated) (hW : Continuous b.W)
    (hW0 : b.W 0 = 0) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < b.life) :
    s ∈ closure {u : ℝ≥0 | b.η u ∈ H ∧ (u : ℝ≥0∞) < b.life} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r,hsr,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
  have hsr' := ENNReal.coe_lt_coe.1 hsr
  let R := min r (s+(ε/2).toNNReal)
  have hsR : s < R := lt_min hsr' (lt_add_of_pos_right s (Real.toNNReal_pos.2 (by positivity)))
  have hRL : (R : ℝ≥0∞) < b.life := (ENNReal.coe_le_coe.2 (min_le_left _ _)).trans_lt hr
  obtain ⟨u,hu,hH⟩ := exists_interior_between hb hW hW0 hsR hRL
  refine ⟨u,⟨hH,(ENNReal.coe_le_coe.2 hu.2.le).trans_lt hRL⟩,?_⟩
  have hub : (u : ℝ) ≤ (s : ℝ) + ε/2 := by
    have := NNReal.coe_le_coe.2 (hu.2.le.trans (min_le_right r (s+(ε/2).toNNReal)))
    simpa only [NNReal.coe_add,Real.coe_toNNReal _ (show 0 ≤ ε/2 by positivity)] using this
  rw [dist_comm,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hu.1.le))]
  linarith

/-- The raw-time chart is continuous. -/
theorem continuous_par : Continuous par := by
  unfold par
  exact Continuous.subtype_mk (NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe) (fun x : ℝ≥0 => ne_of_gt (show 0 < 1+(x : ℝ) by linarith [x.coe_nonneg]))) _

/-- The raw parameter of an alive time is recovered by the inverse time chart. -/
theorem par_tm_of_lt {u : I} (hu : (u : ℝ) < 1) : par (tm u) = u :=
  Subtype.ext (tm_injOn ⟨(par (tm u)).2.1,par_lt _⟩ ⟨u.2.1,hu⟩ (tm_par _))

/-- The clock of any mapped raw path is complete on the part after a finite
killing time, since the original trace is frozen there. -/
theorem phi_mapped_dead {b : Stage} (hb : b.generated) {f : SphereMap} {P : RawCurve}
    (hP : ∀ u, P u = f (raw b u)) (hL : 0 < Curve.clock P 1) {u : I} (hu : ¬ Alive b u) :
    Phi P u = 1 := by
  by_cases hl : b.life = ⊤
  · have h1 : u = 1 := by
      by_contra hne
      exact hu (alive_of_top hl (lt_of_le_of_ne u.2.2 fun h => hne (Subtype.ext h)))
    rw [h1,Phi_one P hL]
  · have hc : Curve.clock P u = Curve.clock P 1 :=
      N4_5ZF.clock_eq_of_const (unitInterval.le_one u) fun y hy _ => by
        rw [hP y,hP u,raw_dead hb hl hu,raw_dead hb hl (fun h => hu (alive_mono h hy))]
    exact Subtype.ext (by rw [Phi_coe P hL,hc,div_self hL.ne']; rfl)

/-- The parameters of the image clock coming from interior alive times are dense.
The raw terminal plateau maps to clock one and cannot remove an open interval
from this density assertion. -/
theorem dense_phi_interior {b : Stage} (hb : b.generated) (hW : Continuous b.W)
    (hW0 : b.W 0 = 0) {f : SphereMap} {P : RawCurve} (hP : ∀ u, P u = f (raw b u))
    (hL : 0 < Curve.clock P 1) : Dense (Phi P '' {u : I | raw b u ∈ half}) := by
  let D := Phi P '' {u : I | raw b u ∈ half}
  have hpre : Iio (1 : I) ⊆ closure D := by
    intro v hv
    obtain ⟨u,huv⟩ := Phi_surj P hL v
    have hu : Alive b u := by
      by_contra hn
      rw [phi_mapped_dead hb hP hL hn] at huv
      exact (not_lt_of_ge huv.le) hv
    have hs := mem_closure_interior_times hb hW hW0 hu.2
    have hp : par (tm u) ∈ closure {v : I | raw b v ∈ half} :=
      map_mem_closure continuous_par hs (fun s hs => by
        rw [mem_setOf_eq,raw_par hb]
        exact ⟨b.η s,hs.1,rfl⟩)
    rw [par_tm_of_lt hu.1] at hp
    rw [← huv]
    exact map_mem_closure (Phi_continuous P) hp (mapsTo_image _ _)
  have hc := closure_minimal hpre isClosed_closure
  rw [closure_Iio' (show (Iio (1 : I)).Nonempty from ⟨0,show (0 : I) < 1 from by change (0 : ℝ) < 1; norm_num⟩)] at hc
  exact fun v => hc (unitInterval.le_one v)

end IGBlueprint.Lib.N4_6LiftDense
