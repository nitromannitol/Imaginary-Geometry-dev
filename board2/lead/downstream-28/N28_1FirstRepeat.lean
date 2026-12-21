import IGBlueprint.Lib.N28_1CollisionGap
import Mathlib.Topology.Order.Compact

/-! First repeat on a compact time interval, attained because the
uniform positive separation excludes the diagonal. -/

set_option autoImplicit false
noncomputable section
open Set

namespace IGBlueprint.Lib.N28_1FirstRepeat

theorem exists_first_repeat {η : ℝ→ℂ} {s T δ : ℝ} (hδ : 0<δ)
    (hc : ContinuousOn η (Icc s T))
    (hgap : ∀ u∈Icc s T,∀ t∈Icc s T,u<t→η u=η t→u+δ≤t)
    (hbad : ¬InjOn η (Icc s T)) :
    ∃ t∈Icc s T,s+δ≤t ∧ InjOn η (Ico s t) ∧ ∃ u∈Ico s t,η u=η t := by
  let K : Set (ℝ×ℝ) := Icc s T ×ˢ Icc s T
  let E : Set (ℝ×ℝ) := {p∈K | p.1+δ≤p.2 ∧ η p.1=η p.2}
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have h₁ : ContinuousOn (fun p : ℝ×ℝ=>η p.1) K :=
    hc.comp continuous_fst.continuousOn fun p hp=>hp.1
  have h₂ : ContinuousOn (fun p : ℝ×ℝ=>η p.2) K :=
    hc.comp continuous_snd.continuousOn fun p hp=>hp.2
  have hE : IsCompact E := by
    have hEq : IsClosed {p∈K | η p.1=η p.2} :=
      (isClosed_Icc.prod isClosed_Icc).isClosed_eq h₁ h₂
    have hle : IsClosed {p : ℝ×ℝ | p.1+δ≤p.2} :=
      isClosed_le (continuous_fst.add continuous_const) continuous_snd
    apply hK.of_isClosed_subset
    · have he : E={p∈K | η p.1=η p.2} ∩ {p : ℝ×ℝ | p.1+δ≤p.2} := by
        ext p
        simp only [E,mem_setOf_eq,mem_inter_iff]
        tauto
      rw [he]
      exact hEq.inter hle
    · exact fun p hp=>hp.1
  have hn : E.Nonempty := by
    unfold Set.InjOn at hbad
    push_neg at hbad
    obtain ⟨u,hu,t,ht,hη,hne⟩ := hbad
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact ⟨(u,t),⟨hu,ht⟩,hgap u hu t ht hlt hη,hη⟩
    · exact ⟨(t,u),⟨ht,hu⟩,hgap t ht u hu hlt hη.symm,hη.symm⟩
  obtain ⟨p,hp,hmin⟩ := hE.exists_isMinOn hn continuous_snd.continuousOn
  have ht : p.2∈Icc s T := hp.1.2
  have hu : p.1∈Icc s T := hp.1.1
  have hlt : p.1<p.2 := by linarith [hp.2.1]
  refine ⟨p.2,ht,by linarith [hu.1,hp.2.1],?_,⟨p.1,⟨hu.1,hlt⟩,hp.2.2⟩⟩
  intro x hx y hy he
  by_contra hne
  have hx' : x∈Icc s T := ⟨hx.1,hx.2.le.trans ht.2⟩
  have hy' : y∈Icc s T := ⟨hy.1,hy.2.le.trans ht.2⟩
  rcases lt_or_gt_of_ne hne with hxy|hxy
  · have hmem : (x,y)∈E := ⟨⟨hx',hy'⟩,hgap x hx' y hy' hxy he,he⟩
    exact hy.2.not_ge (hmin hmem)
  · have hmem : (y,x)∈E := ⟨⟨hy',hx'⟩,hgap y hy' x hx' hxy he.symm,he.symm⟩
    exact hx.2.not_ge (hmin hmem)

end IGBlueprint.Lib.N28_1FirstRepeat

#print axioms IGBlueprint.Lib.N28_1FirstRepeat.exists_first_repeat
