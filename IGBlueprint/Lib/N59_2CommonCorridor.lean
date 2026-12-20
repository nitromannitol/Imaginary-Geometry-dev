import IGBlueprint.Lib.N59_2ContinuationAccess
import Mathlib.Topology.MetricSpace.Thickening

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
namespace IGBlueprint.Lib.N59_2
open QuantumZipper InteractingSLE

/-- A compact connected segment of a continuation in the closed upper
half-plane can be moved into any prescribed open neighborhood inside
the upper half-plane, while retaining its two interior ends. -/
theorem interior_connected_corridor {C O : Set ℂ} (hC : IsCompact C)
    (hc : IsPreconnected C) (hCH : C⊆Hbar) (hO : IsOpen O) (hCO : C⊆O)
    {p q : ℂ} (hp : p∈C) (hq : q∈C) (hpH : p∈H) (hqH : q∈H) :
    ∃ D : Set ℂ,IsCompact D ∧ IsPreconnected D ∧ D⊆O∩H ∧ p∈D ∧ q∈D := by
  obtain ⟨d,hd,hdo⟩ := hC.exists_cthickening_subset_open hO hCO
  let T := (fun z : ℂ => z+(d:ℂ)*I) '' C
  let J (z : ℂ) := (fun t : ℝ => z+(t:ℂ)*I) '' Icc 0 d
  have hT : IsPreconnected T := hc.image _ (continuous_id.add continuous_const).continuousOn
  have hTc : IsCompact T := hC.image (continuous_id.add continuous_const)
  have hJ (z : ℂ) : IsPreconnected (J z) := isPreconnected_Icc.image _ (by fun_prop)
  have hJc (z : ℂ) : IsCompact (J z) := isCompact_Icc.image (by fun_prop)
  have hzero (z : ℂ) : z∈J z := ⟨0,⟨le_rfl,hd.le⟩,by simp⟩
  have hjoin (z : ℂ) (hz : z∈C) : (T∩J z).Nonempty :=
    ⟨z+(d:ℂ)*I,⟨z,hz,rfl⟩,⟨d,⟨hd.le,le_rfl⟩,rfl⟩⟩
  have hInside (z : ℂ) (hz : z∈C) (t : ℝ) (ht : t∈Icc 0 d)
      (hy : 0<z.im+t) : z+(t:ℂ)*I∈O∩H := by
    refine ⟨hdo (Metric.mem_cthickening_of_dist_le _ z d C hz ?_),?_⟩
    · rw [dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact ht.2
    · change 0<(z+(t:ℂ)*I).im
      simpa using hy
  have hTo : T⊆O∩H := by
    rintro _ ⟨z,hz,rfl⟩
    exact hInside z hz d ⟨hd.le,le_rfl⟩ (add_pos_of_nonneg_of_pos (hCH hz) hd)
  have hJo (z : ℂ) (hz : z∈C) (hzH : z∈H) : J z⊆O∩H := by
    rintro _ ⟨t,ht,rfl⟩
    exact hInside z hz t ht (add_pos_of_pos_of_nonneg hzH ht.1)
  let D := (T∪J p)∪J q
  have hDpre : IsPreconnected D :=
    (IsPreconnected.union' (hjoin p hp) hT (hJ p)).union'
      ((hjoin q hq).mono (inter_subset_inter_left _ subset_union_left)) (hJ q)
  exact ⟨D, (hTc.union (hJc p)).union (hJc q),hDpre,
    union_subset (union_subset hTo (hJo p hp hpH)) (hJo q hq hqH),
    Or.inl (Or.inr (hzero p)),Or.inr (hzero q)⟩

/-- Any connected interior portion avoiding the old compact history
belongs to its exterior once one point does. -/
theorem connected_subset_exterior {A D : Set ℂ} (hA : IsClosed A)
    (hD : IsPreconnected D) (hsub : D⊆H\A) {q : ℂ}
    (hq : q∈D) (hqe : q∈H\fillH A) : D⊆H\fillH A := by
  intro p hp
  have hpc := hD.subset_connectedComponentIn hq hsub hp
  refine ⟨(hsub hp).1,?_⟩
  intro h
  rw [fillH,hA.closure_eq] at h
  have hqUnb : ¬ Bornology.IsBounded (connectedComponentIn (H\A) q) := by
    intro hh
    apply hqe.2
    rw [fillH,hA.closure_eq]
    exact ⟨hqe.1,Or.inr hh⟩
  exact h.2.elim (hsub hp).2 (fun hb => hqUnb (by rw [connectedComponentIn_eq hpc]; exact hb))

end IGBlueprint.Lib.N59_2
