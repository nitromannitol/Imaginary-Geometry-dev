import IGBlueprint.Lib.N28_2FlattenTransport

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

namespace LocalClockMatch

/-- On the exact helper offset, the flattened forward secant branch
agrees on the entire one-sided local time filter. -/
theorem eventually_forward_angle {k : ℝ} {a A : Passage} {s u : ℝ}
    (M : LocalClockMatch k a A s u) (hχ : chi k ≠ 0) (hoff : a.offset = A.offset)
    (f : Flattening) :
    (fun x => f.angle a s x) =ᶠ[𝓝[>] s] fun x => f.angle A u (M.R x) := by
  have hs := mem_of_mem_nhds M.nhds
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds M.nhds,self_mem_nhdsWithin] with x hx hxs
  unfold Flattening.angle
  rw [M.arg_eq hχ hoff hs hx hxs,M.center,← M.pos_center,← M.pos x hx]

/-- The incoming secant branch has the corresponding exact identity. -/
theorem eventually_incoming_angle {k : ℝ} {a A : Passage} {s u : ℝ}
    (M : LocalClockMatch k a A s u) (hχ : chi k ≠ 0) (hoff : a.offset = A.offset)
    (f : Flattening) :
    (fun x => f.angle a x s) =ᶠ[𝓝[<] s] fun x => f.angle A (M.R x) u := by
  have hs := mem_of_mem_nhds M.nhds
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds M.nhds,self_mem_nhdsWithin] with x hx hxs
  unfold Flattening.angle
  rw [M.arg_eq hχ hoff hx hs hxs,M.center,← M.pos_center,← M.pos x hx]

/-- Both flattened one-sided branches transfer from matched helpers
to the original local arc when the selected helper angles agree. -/
theorem branches {k : ℝ} {a b A B : Passage} {s t u v : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k b B t v)
    (hχ : chi k ≠ 0) (ha : a.offset = A.offset) (hb : b.offset = B.offset)
    {f : Flattening} {e : Side} {m n : ℤ} (h : f.branches e A B u v m n) :
    f.branches e a b s t m n := by
  have hA := (eventually_right_clock_iff M.nhds M.mono M.cont
    (fun x => f.angle A u x = fullTurn*m)).2 (by simpa only [M.center] using h.1)
  have hB := (eventually_left_clock_iff N.nhds N.mono N.cont
    (fun x => f.angle B x v = Flattening.halfArg e (-f.F (B.pos x)) + fullTurn*n)).2
    (by simpa only [N.center] using h.2)
  refine ⟨?_,?_⟩
  · filter_upwards [hA,M.eventually_forward_angle hχ ha f] with x hx he
    exact he.trans hx
  · filter_upwards [hB,N.eventually_incoming_angle hχ hb f,
      eventually_nhdsWithin_of_eventually_nhds N.nhds] with x hx he hJ
    rw [he,hx,N.pos x hJ]

/-- With the physical pair fixed, the signed contact height transfers
from both helper traversals to the two original visits. -/
theorem signed {k d : ℝ} {a b A B : Passage} {s t u v : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k b B t v)
    (hχ : chi k ≠ 0) (ha : a.offset = A.offset) (hb : b.offset = B.offset)
    (hpair : a.pairedAt b s t) {e : Side} (h : A.signed B k u v e d) :
    a.signed b k s t e d := by
  obtain ⟨_,f,hstraight,hfrom,m,n,hbranches,hgap⟩ := h
  refine ⟨hpair,f,M.straight hstraight,(N.fromSide_iff f e).2 hfrom,m,n,
    M.branches N hχ ha hb hbranches,?_⟩
  rwa [ha,hb]

/-- Exact offset and position correspondences therefore preserve the
signed height predicate in both directions, even on multiple visits. -/
theorem signed_iff {k d : ℝ} {a b A B : Passage} {s t u v : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k b B t v)
    (hχ : chi k ≠ 0) (ha : a.offset = A.offset) (hb : b.offset = B.offset)
    (hpair : a.pairedAt b s t) (hPair : A.pairedAt B u v) (e : Side) :
    a.signed b k s t e d ↔ A.signed B k u v e d := by
  obtain ⟨M'⟩ := M.symm
  obtain ⟨N'⟩ := N.symm
  exact ⟨M'.signed N' hχ ha.symm hb.symm hPair,M.signed N hχ ha hb hpair⟩

end LocalClockMatch

end IGBlueprint.Lib.N28_2
