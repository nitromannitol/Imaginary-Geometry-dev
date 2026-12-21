import IGBlueprint.Lib.N28_2SameOutTransport
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N24_5J

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Reversal of the physical time coordinate, with the corresponding
reverse directed secant. The additive offset may be left unchanged
because both sides receive the same π shift. -/
def reverseTime (a : Passage) : Passage :=
  ⟨(fun x : ℝ => -x) ⁻¹' a.I,fun x => a.pos (-x),
    fun x y => a.arg (-y) (-x)+π,a.offset⟩

theorem reverseTime_continuous {a : Passage} (ha : ContinuousOn a.pos a.I) :
    ContinuousOn (reverseTime a).pos (reverseTime a).I :=
  ha.comp continuous_neg.continuousOn (fun _ h => h)

theorem reverseTime_ordConnected {a : Passage} (ha : OrdConnected a.I) :
    OrdConnected (reverseTime a).I := ha.preimage_anti (fun _ _ h => neg_le_neg h)

/-- The reversed directed interval is the same curve with its reverse
orientation. Continuity is only needed on the traversed interval. -/
theorem piece_reverse {a : Passage} {r t : ℝ} (hrt : r ≤ t)
    (ha : ContinuousOn a.pos (Icc r t)) : (a.piece r t).rev = a.piece t r := by
  rw [intervalRaw_piece a hrt ha,N17_2Rev.rev_ofRaw]
  symm
  apply N17_2Chart.ofFun_eq
  intro x
  rw [N17_2Rev.revRaw_apply]
  change pt (a.pos (r+(t-r)*(1-(x : ℝ)))) = pt (a.pos (t+(r-t)*(x : ℝ)))
  congr 2
  ring

theorem reverseTime_piece (a : Passage) (r t : ℝ) :
    (reverseTime a).piece r t = a.piece (-r) (-t) := by
  apply N1_2.ofFun_congr
  intro x hx
  change pt (a.pos (-(r+(t-r)*x))) = pt (a.pos (-r+(-t- -r)*x))
  congr 2
  ring

/-- Local arc regularity is preserved by the reversed physical clock. -/
theorem reverseTime_localArc {a : Passage} {s : ℝ} (h : a.localArc s) :
    (reverseTime a).localArc (-s) := by
  obtain ⟨d,hd,hI,hc,hi,hsec⟩ := h
  have hflip : MapsTo (fun x : ℝ => -x) (Icc (-s-d) (-s+d)) (Icc (s-d) (s+d)) := by
    intro x hx
    exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  refine ⟨d,hd,fun x hx => hI (hflip hx),hc.comp continuous_neg.continuousOn hflip,?_,?_⟩
  · intro x hx y hy he
    exact neg_injective (hi (hflip hx) (hflip hy) he)
  · let F : ℝ × ℝ → ℝ × ℝ := fun z => (-z.2,-z.1)
    have hF : Continuous F := continuous_snd.neg.prodMk continuous_fst.neg
    have hmap : MapsTo F (secantDomain (Icc (-s-d) (-s+d))) (secantDomain (Icc (s-d) (s+d))) := by
      intro z hz
      exact ⟨hflip hz.2.1,hflip hz.1,by linarith [hz.2.2]⟩
    refine ⟨(hsec.1.comp hF.continuousOn hmap).add continuousOn_const,?_⟩
    intro z hz
    have harg := hsec.2 (F z) (hmap hz)
    have hπ : ArgOf π (-1 : ℂ) := by
      refine ⟨by norm_num,?_⟩
      rw [N24_5.cis_pi]
      norm_num
    have hh := N29_1.argOf_product harg hπ
    change ArgOf (a.arg (-z.2) (-z.1)+π) (a.pos (-z.2)-a.pos (-z.1))
    convert hh using 1 <;> ring

end IGBlueprint.Lib.N28_2
