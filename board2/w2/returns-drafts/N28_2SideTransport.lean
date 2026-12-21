import IGBlueprint.Lib.N28_2SignedTransport

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

namespace LocalClockMatch

/-- An eventual two-sided predicate of the physical points of a
helper pulls back along the actual local clock. -/
theorem eventually_pos {k : ℝ} {a A : Passage} {s u : ℝ}
    (M : LocalClockMatch k a A s u) {P : ℂ → Prop}
    (h : ∀ᶠ x in 𝓝 u, P (A.pos x)) : ∀ᶠ x in 𝓝 s, P (a.pos x) := by
  have hR : Tendsto M.R (𝓝 s) (𝓝 u) := by
    rw [← M.center]
    exact (M.cont s (mem_of_mem_nhds M.nhds)).continuousAt M.nhds
  filter_upwards [M.nhds,hR.eventually h] with x hx hP
  rwa [M.pos x hx] at hP

theorem crossesAt {k : ℝ} {a b A B : Passage} {s t u v : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k b B t v)
    (hpair : a.pairedAt b s t) {e : Side} (h : A.crossesAt B u v e) :
    a.crossesAt b s t e := by
  obtain ⟨_,f,hstraight,hswitch⟩ := h
  exact ⟨hpair,f,M.straight hstraight,(N.switched_iff f e).2 hswitch⟩

theorem crossesAt_iff {k : ℝ} {a b A B : Passage} {s t u v : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k b B t v)
    (hpair : a.pairedAt b s t) (hPair : A.pairedAt B u v) (e : Side) :
    a.crossesAt b s t e ↔ A.crossesAt B u v e := by
  obtain ⟨M'⟩ := M.symm
  obtain ⟨N'⟩ := N.symm
  exact ⟨M'.crossesAt N' hPair,M.crossesAt N hpair⟩

theorem onSide {k : ℝ} {a b A B : Passage} {s t u v : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k b B t v)
    (hpair : a.pairedAt b s t) {e : Side} (h : A.onSide B u v e) :
    a.onSide b s t e := by
  obtain ⟨_,f,hstraight,hside⟩ := h
  exact ⟨hpair,f,M.straight hstraight,N.eventually_pos (P := fun z => 0 ≤ -e.sign*(f.F z).im) hside⟩

theorem onSide_iff {k : ℝ} {a b A B : Passage} {s t u v : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k b B t v)
    (hpair : a.pairedAt b s t) (hPair : A.pairedAt B u v) (e : Side) :
    a.onSide b s t e ↔ A.onSide B u v e := by
  obtain ⟨M'⟩ := M.symm
  obtain ⟨N'⟩ := N.symm
  exact ⟨M'.onSide N' hPair,M.onSide N hpair⟩

end LocalClockMatch

end IGBlueprint.Lib.N28_2
