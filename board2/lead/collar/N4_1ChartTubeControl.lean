import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! A compact neighborhood of the moving driver graph controls all
short time-space cells. A single fixed real interval for the whole
stopped path is unnecessary. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {T : ℝ≥0} {X : ℝ≥0 → ℝ}

theorem exists_compact_chart_tube {O : Set (ℝ≥0 × ℝ)} (hO : IsOpen O)
    (hX : ContinuousOn X (Icc 0 T)) (hgraph : ∀ t ∈ Icc 0 T, (t,X t)∈O) :
    ∃ P : Set (ℝ≥0 × ℝ), IsCompact P ∧ P ⊆ O ∧
      (∀ t ∈ Icc 0 T, (t,X t)∈P) ∧
      ∃ δ > 0, ∀ u v : ℝ≥0, u≤v → v≤T → (v : ℝ)-u≤δ →
        ∀ t ∈ Icc u v, ∀ x ∈ uIcc (X u) (X v), (t,x)∈P := by
  let G := (fun t : ℝ≥0 => (t,X t)) '' Icc 0 T
  have hGc : IsCompact G := isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hX)
  have hGO : G ⊆ O := by rintro _ ⟨t,ht,rfl⟩; exact hgraph t ht
  obtain ⟨a,ha,hac⟩ := hGc.exists_isCompact_cthickening
  obtain ⟨b,hb,hbo⟩ := hGc.exists_cthickening_subset_open hO hGO
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  let P := cthickening r G
  have hPc : IsCompact P := hac.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_left _ _) G)
  have hPO : P ⊆ O := (cthickening_mono (min_le_right _ _) G).trans hbo
  have hGP : G ⊆ P := self_subset_cthickening _
  have huX := IsCompact.uniformContinuousOn_of_continuous isCompact_Icc hX
  obtain ⟨d,hd,hdu⟩ := Metric.uniformContinuousOn_iff.1 huX r hr
  refine ⟨P,hPc,hPO,fun t ht => hGP ⟨t,ht,rfl⟩,d/2,half_pos hd,?_⟩
  intro u v huv hvT hsmall t ht x hx
  have hu : u∈Icc 0 T := ⟨bot_le,huv.trans hvT⟩
  have hv : v∈Icc 0 T := ⟨bot_le,hvT⟩
  have htT : t∈Icc 0 T := ⟨bot_le,ht.2.trans hvT⟩
  have h1 : dist u t < d := by
    rw [dist_comm,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.1))]
    exact ((sub_le_sub_right (NNReal.coe_le_coe.2 ht.2) _).trans hsmall).trans_lt (half_lt_self hd)
  have h2 : dist v t < d := by
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.2))]
    exact ((sub_le_sub_left (NNReal.coe_le_coe.2 ht.1) _).trans hsmall).trans_lt (half_lt_self hd)
  have hXu : X u∈Icc (X t-r) (X t+r) := by
    have h := hdu u hu t htT h1
    rw [Real.dist_eq,abs_lt] at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hXv : X v∈Icc (X t-r) (X t+r) := by
    have h := hdu v hv t htT h2
    rw [Real.dist_eq,abs_lt] at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hx' := uIcc_subset_Icc hXu hXv hx
  apply mem_cthickening_of_dist_le (t,x) (t,X t) r G ⟨t,htT,rfl⟩
  rw [Prod.dist_eq,dist_self,Real.dist_eq,max_le_iff]
  exact ⟨hr.le,abs_le.2 ⟨by linarith [hx'.1],by linarith [hx'.2]⟩⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_compact_chart_tube
