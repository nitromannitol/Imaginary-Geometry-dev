import IGBlueprint.Lib.N3_2FreeShore
import IGBlueprint.Lib.N5_2L

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_2L

/-- The first hit of the closed opposite bank is attained. For a finite
local path avoiding the entry vertex, that first hit is on the open
path-facing bank and all earlier values remain in the genuine region. -/
theorem first_bank_hit {l : Curve} {s : Side} {x : ℝ} (hx : x∈s.ray)
    (h0 : l.start=pt 0) (hH : l.trace⊆closure half) (hp : pole∉l.trace)
    (hentry : realPt (-x)∉l.trace)
    (hfinish : translate (x:ℂ) l.finish∈s.opp.physicalRay) :
    ∃ t∈Ioc (0:ℝ) 1,translate (x:ℂ) (l.run t)∈s.opp.physicalRay ∧
      ∀ r∈Ico 0 t,translate (x:ℂ) (l.run r)∈half∪s.physicalRay := by
  let E := (translate (x:ℂ)) ⁻¹' closure s.opp.physicalRay
  let T := unitInterval ∩ l.run ⁻¹' E
  have hEc : IsClosed E := isClosed_closure.preimage (N5_2.continuous_translate _)
  have hT : IsCompact T := isCompact_Icc.inter_right (hEc.preimage (N17_2Window.continuous_run l))
  have hTne : T.Nonempty := ⟨1,⟨unitInterval.one_mem,subset_closure hfinish⟩⟩
  obtain ⟨t,ht,hmin⟩ := hT.exists_isMinOn hTne continuous_id.continuousOn
  have htpos : 0<t := by
    refine lt_of_le_of_ne ht.1.1 ?_
    intro he
    have hhit := ht.2
    change translate (x:ℂ) (l.run t)∈closure s.opp.physicalRay at hhit
    rw [←he,show l.run 0=l.start from rfl,h0] at hhit
    have he' : translate (x:ℂ) (pt 0)=realPt x := by
      change pt (0+(x:ℂ))=pt (x:ℂ)
      rw [zero_add]
    rw [he'] at hhit
    have hh := N14_1.closure_physicalRay s.opp hhit
    rcases hh with hp|⟨r,hr,he⟩
    · exact OnePoint.coe_ne_infty _ hp
    · have he := Complex.ofReal_injective (OnePoint.coe_injective he)
      subst r
      cases s <;> simp_all [Side.opp,Side.ray,Side.sign] <;> linarith
  have hnotPole (r : ℝ) (hr : r∈unitInterval) : translate (x:ℂ) (l.run r)≠pole :=
    fun he=>hp ⟨r,hr,translate_eq_pole he⟩
  have hnotEntry (r : ℝ) (hr : r∈unitInterval) : translate (x:ℂ) (l.run r)≠realPt 0 := by
    intro he
    apply hentry
    refine ⟨r,hr,translate_injective (x:ℂ) ?_⟩
    rw [he]
    change pt ((0:ℝ):ℂ)=pt (((-x:ℝ):ℂ)+x)
    rw [Complex.ofReal_zero,Complex.ofReal_neg]
    rw [neg_add_cancel]
  refine ⟨t,⟨htpos,ht.1.2⟩,?_,?_⟩
  · have hhit := N14_1.closure_physicalRay s.opp ht.2
    rcases hhit with he|⟨r,hr,he⟩
    · exact (hnotPole t ht.1 he).elim
    · refine ⟨r,?_,he⟩
      change 0<s.opp.sign*r
      refine lt_of_le_of_ne hr ?_
      intro hzero
      have hr0 : r=0 := by cases s <;> simp_all [Side.opp,Side.sign]
      exact hnotEntry t ht.1 (by rw [←he,hr0])
  · intro r hr
    have hrI : r∈unitInterval := ⟨hr.1,hr.2.le.trans ht.1.2⟩
    have hne : translate (x:ℂ) (l.run r)∉closure s.opp.physicalRay := by
      intro h
      exact hr.2.not_ge (isMinOn_iff.1 hmin r ⟨hrI,h⟩)
    have hcl := translate_closure (by simp : (x:ℂ).im=0) (hH ⟨r,hrI,rfl⟩)
    by_cases hH' : translate (x:ℂ) (l.run r)∈half
    · exact Or.inl hH'
    · obtain ⟨a,ha⟩ := N4_5B.frontier_real ⟨hcl,hH'⟩ (hnotPole r hrI)
      have ha0 : a≠0 := fun h=>hnotEntry r hrI (h ▸ ha)
      rcases N4_5H.ray_cases s ha0 with hs|hs
      · exact Or.inr ⟨a,hs,ha.symm⟩
      · exact (hne (ha.symm ▸ subset_closure ⟨a,hs,rfl⟩)).elim

end IGBlueprint.Lib.N5_2
