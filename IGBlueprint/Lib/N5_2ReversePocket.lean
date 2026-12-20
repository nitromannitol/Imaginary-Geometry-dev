import IGBlueprint.Lib.N5_2CompletionData
import IGBlueprint.Lib.N5_2PocketGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_3

/-- A first outward contact beyond a missed root occurs at the closing
of its incident pocket, even for a curve killed later at finite capacity. -/
theorem reverse_pocket {c : Curve} (hc : CompletionData c) {s : Side} {x z t : ℝ}
    (hx : x∈s.ray) (hz : z∈s.ray) (hxz : |x| < |z|) (hxoff : realPt x∉c.trace)
    (ht : t∈Ioo (0:ℝ) 1) (htz : c.run t=realPt z)
    (hprev : ∀ r∈Ico 0 t,∀ a∈s.ray,c.run r=realPt a → |a| < |x|) :
    ∃ p : Pocket,p.ofChord c ∧ p.side=s ∧ realPt x∈p.base ∧ p.last=t ∧ p.exit=realPt z := by
  obtain ⟨d,hd,hch,τ,hτ,hpre,hsub,hadd⟩ := hc
  have hτI : τ∈unitInterval := ⟨hτ.1.le,hτ.2⟩
  have hOff : realPt x∉d.trace := by
    intro h
    rcases hadd (realPt x) (show realPt x∈d.trace\c.trace from ⟨h,hxoff⟩) with h|⟨a,he,hh⟩
    · exact OnePoint.coe_ne_infty _ h
    · have he' : a=x := Complex.ofReal_injective (OnePoint.coe_injective he).symm
      subst a
      have hsame : 0≤z*x := by cases s <;> simp_all [Side.ray,Side.sign] <;> nlinarith
      exact hxz.not_ge (hh z ⟨t,Ioo_subset_Icc_self ht,htz⟩ hsame).le
  obtain ⟨q,hq⟩ := N6_6Pocket.exists_ispec hd hch.1 hch.2.1 hch.2.2 hOff
  have hside : q.side=s := N6_6.side_eq_of_sign (N6_6.ispec_sign hq) hx
  have hrun (r : ℝ) (hr : r∈unitInterval) : c.run r=d.run (τ*r) := by rw [←hpre,normalized_prefix_run hτI hr]
  have htz' : d.run (τ*t)=realPt z := (hrun t (Ioo_subset_Icc_self ht)).symm.trans htz
  have hpPrev (r : ℝ) (hr : r∈Ico 0 (τ*t)) (a : ℝ) (ha : a∈q.side.ray) (he : d.run r=realPt a) : |a| < |x| := by
    have hr' : r/τ∈Ico 0 t := ⟨div_nonneg hr.1 hτ.1.le,(div_lt_iff₀ hτ.1).2 (by nlinarith [hr.2])⟩
    have hrI : r/τ∈unitInterval := ⟨hr'.1,hr'.2.le.trans ht.2.le⟩
    have he' : c.run (r/τ)=realPt a := by
      rw [hrun _ hrI,show τ*(r/τ)=r by field_simp [hτ.1.ne']]
      exact he
    exact hprev _ hr' _ (hside ▸ ha) he'
  have hLast := incident_exit_of_first_far ⟨hd,hch⟩ hq.1 hq.2.1
    (unitInterval.mul_mem hτI (Ioo_subset_Icc_self ht)) htz' (hside.symm ▸ hz) hxz hpPrev
  have hExit : q.exit=realPt z := by rw [Pocket.exit,hq.1.2.2.2.2.1.1.2.2,hLast,htz']
  rcases hτ.2.eq_or_lt with he|he
  · subst τ
    rw [N1_1.part_zero_one] at hpre
    subst d
    exact ⟨q,hq.1,hside,hq.2.1,by simpa using hLast,hExit⟩
  · have htail : d.trace\c.trace⊆{pole}∪realPt '' (univ : Set ℝ) := by
      intro a ha
      rcases hadd a ha with h|⟨b,he,_⟩
      · exact Or.inl h
      · exact Or.inr ⟨b,mem_univ _,he.symm⟩
    obtain ⟨p,hp,hbase,hchart,hs,hfirst,hlast⟩ := pocket_of_prefix ⟨hτ.1,he⟩ hpre hsub htail hq.1
      (by rw [hLast]; exact mul_le_of_le_one_right hτ.1.le ht.2.le)
    refine ⟨p,hp,hs.trans hside,hbase.symm ▸ hq.2.1,?_,?_⟩
    · rw [hlast,hLast]; field_simp [hτ.1.ne']
    · rw [Pocket.exit,hchart]; exact hExit

end IGBlueprint.Lib.N5_2
