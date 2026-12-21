import IGBlueprint.Lib.N28_2MatchedOutTransport

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Weighted directed interval agreement survives simultaneous
reversal of both time coordinates and both secant vectors. -/
theorem agreesOn_reverseTime {a b : Passage} {k r s t u : ℝ}
    (hrs : r ≤ s) (htu : t ≤ u) (ha : ContinuousOn a.pos (Icc r s))
    (hb : ContinuousOn b.pos (Icc t u)) (h : a.agreesOn b k r s t u) :
    (reverseTime a).agreesOn (reverseTime b) k (-s) (-r) (-u) (-t) := by
  refine ⟨?_,?_⟩
  · rw [reverseTime_piece,reverseTime_piece,neg_neg,neg_neg,neg_neg,neg_neg,
      ← piece_reverse hrs ha,← piece_reverse htu hb,h.1]
  · intro x hx y hy hxy
    have hx' : -x ∈ Icc r s := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hy' : -y ∈ Icc t u := ⟨by linarith [hy.2],by linarith [hy.1]⟩
    have hev := h.2 (-x) hx' (-y) hy' hxy
    let F : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun z => ((-z.2.1,-z.2.2),(-z.1.1,-z.1.2))
    have hF : Continuous F := by fun_prop
    have hT : Tendsto F (𝓝 ((x,y),(x,y))) (𝓝 ((-x,-y),(-x,-y))) := hF.tendsto _
    filter_upwards [hT.eventually hev] with z hz
    intro h1 h2 h3 h4 hlt1 hlt2 hp hq
    have h3' : -z.2.1 ∈ Icc r s := ⟨by linarith [h3.2],by linarith [h3.1]⟩
    have h4' : -z.2.2 ∈ Icc t u := ⟨by linarith [h4.2],by linarith [h4.1]⟩
    have h1' : -z.1.1 ∈ Icc r s := ⟨by linarith [h1.2],by linarith [h1.1]⟩
    have h2' : -z.1.2 ∈ Icc t u := ⟨by linarith [h2.2],by linarith [h2.1]⟩
    have he := hz h3' h4' h1' h2' (neg_lt_neg hlt1) (neg_lt_neg hlt2) hq hp
    change a.offset+chi k*(a.arg (-z.2.1) (-z.1.1)+π) =
      b.offset+chi k*(b.arg (-z.2.2) (-z.1.2)+π)
    nlinarith only [he]

/-- Two reversals restore the original directed agreement since the
same full-turn shift on both secant arguments cancels. -/
theorem agreesOn_of_reverseTime_twice {a b : Passage} {k r s t u : ℝ}
    (h : (reverseTime (reverseTime a)).agreesOn (reverseTime (reverseTime b)) k r s t u) :
    a.agreesOn b k r s t u := by
  refine ⟨?_,?_⟩
  · have hh := h.1
    rwa [reverseTime_piece,reverseTime_piece,reverseTime_piece,reverseTime_piece,
      neg_neg,neg_neg,neg_neg,neg_neg] at hh
  · intro x hx y hy hxy
    have hev := h.2 x hx y hy (by simpa [reverseTime] using hxy)
    filter_upwards [hev] with z hz
    intro h1 h2 h3 h4 hlt1 hlt2 hp hq
    have hh := hz h1 h2 h3 h4 hlt1 hlt2 (by simpa [reverseTime] using hp)
      (by simpa [reverseTime] using hq)
    simp only [reverseTime,neg_neg] at hh
    nlinarith only [hh]

namespace LocalClockMatch

/-- Weighted incoming agreement is preserved by the two physical
local clock correspondences, using reversal of both time directions. -/
theorem matchedIn {k : ℝ} {a b A B : Passage} {s t u v : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k b B t v)
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hA : ContinuousOn A.pos A.I) (hB : ContinuousOn B.pos B.I)
    (hia : OrdConnected a.I) (hib : OrdConnected b.I)
    (hiA : OrdConnected A.I) (hiB : OrdConnected B.I)
    (hsa : a.localArc s) (htb : b.localArc t) (h : a.matchedIn b k s t) : A.matchedIn B k u v := by
  obtain ⟨x,hx,y,hy,hxs,hyt,hag⟩ := h
  have hs := M.source (mem_of_mem_nhds M.nhds)
  have ht := N.source (mem_of_mem_nhds N.nhds)
  have hu := M.target (mem_of_mem_nhds M.nhds)
  have hv := N.target (mem_of_mem_nhds N.nhds)
  rw [M.center] at hu
  rw [N.center] at hv
  have hrev : (reverseTime a).matchedOut (reverseTime b) k (-s) (-t) :=
    ⟨-x,by simpa [reverseTime] using hx,-y,by simpa [reverseTime] using hy,
      neg_lt_neg hxs,neg_lt_neg hyt,
      agreesOn_reverseTime hxs.le hyt.le (ha.mono (hia.out hx hs)) (hb.mono (hib.out hy ht)) hag⟩
  obtain ⟨r,hr,w,hw,hur,hvw,hR⟩ := M.reverse.matchedOut N.reverse
    (reverseTime_continuous ha) (reverseTime_continuous hb)
    (reverseTime_continuous hA) (reverseTime_continuous hB)
    (reverseTime_ordConnected hia) (reverseTime_ordConnected hib)
    (reverseTime_ordConnected hiA) (reverseTime_ordConnected hiB)
    (reverseTime_localArc hsa) (reverseTime_localArc htb) hrev
  change -r ∈ A.I at hr
  change -w ∈ B.I at hw
  have hAr : Icc (-u) r ⊆ (reverseTime A).I :=
    (reverseTime_ordConnected hiA).out (by simpa [reverseTime] using hu) hr
  have hBw : Icc (-v) w ⊆ (reverseTime B).I :=
    (reverseTime_ordConnected hiB).out (by simpa [reverseTime] using hv) hw
  have hR' := agreesOn_reverseTime hur.le hvw.le ((reverseTime_continuous hA).mono hAr)
    ((reverseTime_continuous hB).mono hBw) hR
  rw [neg_neg,neg_neg] at hR'
  exact ⟨-r,hr,-w,hw,by linarith,by linarith,agreesOn_of_reverseTime_twice hR'⟩

end LocalClockMatch

end IGBlueprint.Lib.N28_2
