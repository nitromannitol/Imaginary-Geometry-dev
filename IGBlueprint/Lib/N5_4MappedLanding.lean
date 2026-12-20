import IGBlueprint.Lib.N5_4DirectPath
import IGBlueprint.Lib.N5_4InverseChart

/-! Direct first landings transport through an injective continuous
corridor chart, including the canonical curve clock. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric

namespace IGBlueprint.Lib.N5_4

open N4_3Rep
local notation "I" => unitInterval

theorem map_direct_landing {c : Curve} {F : SphereMap} {L J : Set ℝ} {T : Region}
    (hc : c.trace ⊆ closure half) (h0 : c.start = pt 0)
    (hFc : ContinuousOn F (closure half)) (hFi : InjOn F (closure half))
    (hFH : MapsTo F half half) (hFT : F '' closure half ⊆ T)
    (hL : 0 ∉ L) (hFJ : MapsTo F (realPt '' L) (realPt '' J))
    (h : ConfinedLanding c L univ ∅ True) :
    ConfinedLanding (c.map F) J T ∅ True := by
  obtain ⟨t,ht,hland,-,-,hdir⟩ := h
  let tI : I := ⟨t,ht.1.le,ht.2⟩
  let p := N17_2Chart.comp F c.rep hFc (fun u => hc (N17_2Chart.rep_mem_trace c u))
  have hp (u : I) : p u = F (c.run u) := by
    change F (c.rep u) = F (c.run u)
    rw [N1_2.run_eq_rep]
  have hmap : c.map F = Curve.ofRaw p := N17_2Chart.map_eq isClosed_closure.isCompact hc hFc
  have htne : c.run t ≠ c.run 0 := by
    intro he
    obtain ⟨x,hx,hxe⟩ := hland
    have hz : realPt x = pt 0 := hxe.trans (he.trans h0)
    have he0 : x = 0 := Complex.ofReal_injective (OnePoint.coe_injective hz)
    exact hL (he0 ▸ hx)
  have hpne : p tI ≠ p 0 := by
    rw [hp,hp]
    exact fun he => htne (hFi (hc ⟨t,tI.2,rfl⟩) (hc ⟨0,by simp,rfl⟩) he)
  have hclock : 0 < Curve.clock p 1 := by
    by_contra hn
    have hz := le_antisymm (le_of_not_gt hn) (clock_nonneg p 1)
    have htz := le_antisymm ((clock_mono p (show tI ≤ 1 from tI.2.2)).trans (le_of_eq hz)) (clock_nonneg p tI)
    exact hpne ((eq_of_clock_eq p (show 0 ≤ tI from tI.2.1) (by rw [clock_zero,htz])).symm)
  let s := Phi p tI
  have hs0 : 0 < (s:ℝ) := by
    by_contra hn
    have hs : s = 0 := Subtype.ext (le_antisymm (le_of_not_gt hn) s.2.1)
    exact hpne (eq_of_Phi_eq p hclock (hs.trans (Phi_zero p hclock).symm))
  have hrep (u : I) : (c.map F).rep (Phi p u) = p u := by rw [hmap,N1_1.rep_ofRaw_Phi hclock]
  have hearlier (v : ℝ) (hv : v ∈ Ioo 0 (s:ℝ)) : (c.map F).run v ∈ half := by
    let vI : I := ⟨v,hv.1.le,hv.2.le.trans s.2.2⟩
    obtain ⟨u,hu⟩ := Phi_surj p hclock vI
    have hu0 : 0 < (u:ℝ) := by
      by_contra hn
      have he : u = 0 := Subtype.ext (le_antisymm (le_of_not_gt hn) u.2.1)
      rw [he,Phi_zero p hclock] at hu
      exact hv.1.ne' (congrArg Subtype.val hu).symm
    have hut : (u:ℝ) < t := by
      by_contra hn
      have hm := Phi_mono p (show tI ≤ u from le_of_not_gt hn)
      rw [hu] at hm
      exact hv.2.not_ge hm
    rw [N1_2.run_eq_rep (c.map F) vI,← hu,hrep,hp]
    exact hFH (hdir trivial ⟨u,⟨hu0,hut⟩,rfl⟩)
  refine ⟨(s:ℝ),⟨hs0,s.2.2⟩,?_,?_,?_,?_⟩
  · rw [N1_2.run_eq_rep (c.map F) s,hrep,hp]
    exact hFJ hland
  · rintro _ ⟨v,hv,rfl⟩
    let vI : I := ⟨v,hv.1,hv.2.trans s.2.2⟩
    obtain ⟨u,hu⟩ := Phi_surj p hclock vI
    rw [N1_2.run_eq_rep (c.map F) vI,← hu,hrep,hp]
    exact hFT (mem_image_of_mem F (hc ⟨u,u.2,rfl⟩))
  · intro v hv hn
    exact (hn (hearlier v hv)).elim
  · rintro - _ ⟨v,hv,rfl⟩
    exact hearlier v hv

end IGBlueprint.Lib.N5_4
