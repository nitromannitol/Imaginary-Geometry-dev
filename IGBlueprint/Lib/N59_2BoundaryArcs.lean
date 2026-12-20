import IGBlueprint.Geometry
import InteractingSLE.Foundations.Topology.ThetaCurve

set_option autoImplicit false
noncomputable section
open Set Topology Metric
open InteractingSLE.Foundations.ThetaCurve
namespace IGBlueprint.Lib.N59_2

/-- Two connected pieces of the punctured boundary circle occupy the two
different boundary arcs of a disk crosscut. -/
theorem boundary_arc_partition {a b : ℂ} {u v : ℝ→ℂ}
    (hu : IsArcFrom u a b) (hv : IsArcFrom v a b)
    (hI : arc u∩arc v⊆{a,b}) (hC : arc u∪arc v=sphere 0 1)
    {M N : Set ℂ} (hM : IsPreconnected M) (hN : IsPreconnected N)
    (hMN : M∪N=sphere 0 1\{a,b}) :
    (M⊆arc u ∧ N⊆arc v) ∨ (M⊆arc v ∧ N⊆arc u) := by
  have hMc : M⊆sphere 0 1\{a,b} := hMN ▸ subset_union_left
  have hNc : N⊆sphere 0 1\{a,b} := hMN ▸ subset_union_right
  have huc : IsClosed (arc u) := (isCompact_Icc.image_of_continuousOn hu.1).isClosed
  have hvc : IsClosed (arc v) := (isCompact_Icc.image_of_continuousOn hv.1).isClosed
  have hsides (S : Set ℂ) (hS : IsPreconnected S) (hsub : S⊆sphere 0 1\{a,b}) :
      S⊆arc u ∨ S⊆arc v := by
    by_cases hs : S⊆arc u
    · exact Or.inl hs
    right
    by_contra hn
    obtain ⟨p,hp,hu'⟩ := not_subset.1 hs
    obtain ⟨q,hq,hv'⟩ := not_subset.1 hn
    have hSu : S⊆arc u∪arc v := by rw [hC]; exact hsub.trans diff_subset
    obtain ⟨z,hz,hzu,hzv⟩ := isPreconnected_closed_iff.1 hS _ _ huc hvc hSu
      ⟨q,hq,(hSu hq).resolve_right hv'⟩ ⟨p,hp,(hSu hp).resolve_left hu'⟩
    exact (hsub hz).2 (hI ⟨hzu,hzv⟩)
  have hmid {w : ℝ→ℂ} (hw : IsArcFrom w a b) : w (1/2)∉({a,b}:Set ℂ) := by
    intro h
    rcases h with h|h
    · exact (by norm_num : (1/2:ℝ)≠0) (hw.2.1 (by norm_num) (by norm_num) (h.trans hw.2.2.1.symm))
    · exact (by norm_num : (1/2:ℝ)≠1) (hw.2.1 (by norm_num) (by norm_num) (h.trans hw.2.2.2.symm))
  have hnotU : ¬ (M⊆arc u ∧ N⊆arc u) := by
    intro ⟨hMu,hNu⟩
    have hv' : v (1/2)∈arc v := ⟨1/2,by norm_num,rfl⟩
    have h : v (1/2)∈M∪N := by rw [hMN,←hC]; exact ⟨Or.inr hv',hmid hv⟩
    exact hmid hv (hI ⟨h.elim (fun hz => hMu hz) (fun hz => hNu hz),hv'⟩)
  have hnotV : ¬ (M⊆arc v ∧ N⊆arc v) := by
    intro ⟨hMv,hNv⟩
    have hu' : u (1/2)∈arc u := ⟨1/2,by norm_num,rfl⟩
    have h : u (1/2)∈M∪N := by rw [hMN,←hC]; exact ⟨Or.inl hu',hmid hu⟩
    exact hmid hu (hI ⟨hu',h.elim (fun hz => hMv hz) (fun hz => hNv hz)⟩)
  rcases hsides M hM hMc with h|h
  · exact Or.inl ⟨h,(hsides N hN hNc).resolve_left (fun hk => hnotU ⟨h,hk⟩)⟩
  · exact Or.inr ⟨h,(hsides N hN hNc).resolve_right (fun hk => hnotV ⟨h,hk⟩)⟩

end IGBlueprint.Lib.N59_2
