import IGBlueprint.Lib.N28_2LocalClock
import IGBlueprint.Lib.N28_2InverseClock

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Pointed directed local correspondence of the actual physical times,
including the weighted secant identity on a whole neighborhood. -/
structure LocalClockMatch (k : ℝ) (a b : Passage) (s t : ℝ) where
  J : Set ℝ
  R : ℝ → ℝ
  nhds : J ∈ 𝓝 s
  source : J ⊆ a.I
  center : R s = t
  target : MapsTo R J b.I
  mono : StrictMonoOn R J
  cont : ContinuousOn R J
  pos : ∀ x ∈ J, b.pos (R x) = a.pos x
  secant : ∀ x ∈ J, ∀ y ∈ J, x < y →
    a.offset + chi k * a.arg x y = b.offset + chi k * b.arg (R x) (R y)

namespace LocalClockMatch

/-- The actual local correspondence is reversible on a smaller time
interval, preserving the full weighted secant identity. -/
theorem symm_exact {k : ℝ} {a b : Passage} {s t : ℝ} (M : LocalClockMatch k a b s t) :
    ∃ N : LocalClockMatch k b a t s, MapsTo N.R N.J M.J ∧ ∀ y ∈ N.J, M.R (N.R y) = y := by
  obtain ⟨K,hK,S,hS,hmap,hmono,hcont,hR⟩ := local_inverse_clock M.nhds M.mono M.cont
  rw [M.center] at hK hS
  refine ⟨⟨K,S,hK,?_,hS,fun x hx => M.source (hmap hx),hmono,hcont,?_,?_⟩,hmap,hR⟩
  · intro x hx
    rw [← hR x hx]
    exact M.target (hmap hx)
  · intro x hx
    exact ((M.pos (S x) (hmap hx)).symm.trans (congrArg b.pos (hR x hx)))
  · intro x hx y hy hxy
    have h := M.secant (S x) (hmap hx) (S y) (hmap hy) (hmono hx hy hxy)
    rw [hR x hx,hR y hy] at h
    exact h.symm

theorem symm {k : ℝ} {a b : Passage} {s t : ℝ} (M : LocalClockMatch k a b s t) :
    Nonempty (LocalClockMatch k b a t s) := by
  obtain ⟨N,_,_⟩ := M.symm_exact
  exact ⟨N⟩

theorem pos_center {k : ℝ} {a b : Passage} {s t : ℝ} (M : LocalClockMatch k a b s t) :
    b.pos t = a.pos s := by
  have h := M.pos s (mem_of_mem_nhds M.nhds)
  rwa [M.center] at h

/-- On the exact helper offset, the secant argument itself agrees
in the local correspondence. -/
theorem arg_eq {k : ℝ} {a b : Passage} {s t : ℝ} (M : LocalClockMatch k a b s t)
    (hχ : chi k ≠ 0) (hoff : a.offset = b.offset) {x y : ℝ}
    (hx : x ∈ M.J) (hy : y ∈ M.J) (hxy : x < y) :
    a.arg x y = b.arg (M.R x) (M.R y) := by
  have hh := M.secant x hx y hy hxy
  rw [hoff] at hh
  exact mul_left_cancel₀ hχ (add_left_cancel hh)

/-- The chart carries the original traversal after moving from its
actual helper clock. -/
theorem carries {k : ℝ} {a b v : Passage} {s t u : ℝ} {C : GateChart}
    (M : LocalClockMatch k a b s t) (h : C.carries k b t v u) : C.carries k a s v u :=
  carries_of_local_reparam M.nhds M.source M.center M.mono M.cont M.pos M.secant h

end LocalClockMatch

/-- A representative from the frozen helper predicate yields the
actual pointed local correspondence at the chosen interior visit. -/
theorem localClock_of_fresh_agreement {a b : Passage} {k r s t u v : ℝ}
    (hrs : r < s) (hst : s < t) (hI : Icc r t ⊆ a.I)
    (ha : ContinuousOn a.pos (Icc r t)) (hs : a.localArc s)
    (hb : b.freshInterval u v) (he : a.agreesOn b k r t u v) :
    ∃ w ∈ Ioo u v, Nonempty (LocalClockMatch k a b s w) := by
  obtain ⟨w,hw,J,hJ,hJa,R,hRw,hRI,hRm,hRc,hpos,harg⟩ :=
    local_clock_of_agreement hrs hst hI ha hs hb he
  exact ⟨w,hw,⟨⟨J,R,hJ,hJa,hRw,fun x hx => hb.2.1 (hRI hx),hRm,hRc,hpos,harg⟩⟩⟩

end IGBlueprint.Lib.N28_2
