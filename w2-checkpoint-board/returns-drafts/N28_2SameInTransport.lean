import IGBlueprint.Lib.N28_2ReverseTime

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

namespace LocalClockMatch

/-- The local clock identity is valid for the reversed times of both
passages, with the same added π on their reversed secants. -/
def reverse {k : ℝ} {a A : Passage} {s u : ℝ}
    (M : LocalClockMatch k a A s u) :
    LocalClockMatch k (reverseTime a) (reverseTime A) (-s) (-u) where
  J := (fun x : ℝ => -x) ⁻¹' M.J
  R := fun x => -M.R (-x)
  nhds := (continuous_neg.tendsto (-s)) (by simpa only [neg_neg] using M.nhds)
  source := fun _ hx => M.source hx
  center := by simp [M.center]
  target := by intro x hx; change -(-M.R (-x)) ∈ A.I; rw [neg_neg]; exact M.target hx
  mono := by intro x hx y hy hxy; exact neg_lt_neg (M.mono hy hx (neg_lt_neg hxy))
  cont := (M.cont.comp continuous_neg.continuousOn (fun _ hx => hx)).neg
  pos := by intro x hx; change A.pos (-(-M.R (-x))) = a.pos (-x); rw [neg_neg]; exact M.pos (-x) hx
  secant := by
    intro x hx y hy hxy
    change a.offset + chi k*(a.arg (-y) (-x)+π) =
      A.offset + chi k*(A.arg (-(-M.R (-y))) (-(-M.R (-x)))+π)
    rw [neg_neg,neg_neg]
    have h := M.secant (-y) hy (-x) hx (neg_lt_neg hxy)
    nlinarith only [h]

/-- Directed incoming equality is the outgoing equality of the two
reversed time coordinates. -/
theorem sameIn_reverse_iff {a b : Passage} {s t : ℝ}
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hia : OrdConnected a.I) (hib : OrdConnected b.I)
    (hs : s ∈ a.I) (ht : t ∈ b.I) :
    a.sameIn b s t ↔ (reverseTime a).sameOut (reverseTime b) (-s) (-t) := by
  constructor
  · rintro ⟨x,hx,y,hy,hxs,hyt,he⟩
    refine ⟨-x,by simpa [reverseTime] using hx,-y,by simpa [reverseTime] using hy,
      neg_lt_neg hxs,neg_lt_neg hyt,?_⟩
    rw [reverseTime_piece,reverseTime_piece,neg_neg,neg_neg,neg_neg,neg_neg]
    rw [← piece_reverse hxs.le (ha.mono (hia.out hx hs)),
      ← piece_reverse hyt.le (hb.mono (hib.out hy ht)),he]
  · rintro ⟨x,hx,y,hy,hxs,hyt,he⟩
    change -x ∈ a.I at hx
    change -y ∈ b.I at hy
    have hxs' : -x < s := by linarith
    have hyt' : -y < t := by linarith
    refine ⟨-x,hx,-y,hy,hxs',hyt',?_⟩
    rw [reverseTime_piece,reverseTime_piece,neg_neg,neg_neg] at he
    rw [← piece_reverse (a := a) (r := -x) (t := s) hxs'.le (ha.mono (hia.out hx hs)),
      ← piece_reverse (a := b) (r := -y) (t := t) hyt'.le (hb.mono (hib.out hy ht))] at he
    have hrev := congrArg Curve.rev he
    have hRevRev (c : Curve) : c.rev.rev = c := by
      rw [N17_2Rev.rev_eq c,N17_2Rev.rev_ofRaw]
      have he : N17_2Rev.revRaw (N17_2Rev.revRaw c.rep) = c.rep := by
        ext t
        rw [N17_2Rev.revRaw_apply,N17_2Rev.revRaw_apply,unitInterval.symm_symm]
      rw [he,N17_2Chart.ofRaw_rep]
    simpa only [hRevRev] using hrev

/-- A common incoming piece transfers along both actual local clocks. -/
theorem sameIn {k : ℝ} {a b A B : Passage} {s t u v : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k b B t v)
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hA : ContinuousOn A.pos A.I) (hB : ContinuousOn B.pos B.I)
    (hia : OrdConnected a.I) (hib : OrdConnected b.I)
    (hiA : OrdConnected A.I) (hiB : OrdConnected B.I)
    (hsa : a.localArc s) (htb : b.localArc t) (h : a.sameIn b s t) : A.sameIn B u v := by
  have hs := M.source (mem_of_mem_nhds M.nhds)
  have ht := N.source (mem_of_mem_nhds N.nhds)
  have hu := M.target (mem_of_mem_nhds M.nhds)
  have hv := N.target (mem_of_mem_nhds N.nhds)
  rw [M.center] at hu
  rw [N.center] at hv
  apply (sameIn_reverse_iff hA hB hiA hiB hu hv).2
  exact M.reverse.sameOut N.reverse (reverseTime_continuous ha) (reverseTime_continuous hb)
    (reverseTime_continuous hA) (reverseTime_continuous hB)
    (reverseTime_ordConnected hia) (reverseTime_ordConnected hib)
    (reverseTime_ordConnected hiA) (reverseTime_ordConnected hiB)
    (reverseTime_localArc hsa) (reverseTime_localArc htb)
    ((sameIn_reverse_iff ha hb hia hib hs ht).1 h)

end LocalClockMatch

end IGBlueprint.Lib.N28_2
