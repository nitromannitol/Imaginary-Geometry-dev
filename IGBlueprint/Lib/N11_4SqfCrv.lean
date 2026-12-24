import IGBlueprint.Lib.N11_4SqfOne
import IGBlueprint.Lib.N11_4SdjWal
import IGBlueprint.Lib.N8_2ArcTwist
import IGBlueprint.Lib.N64_2FinTai
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N77_4First

/-! # Node 11.4, the middle of a walk, `RecStep`: the pieces of a path which goes on

`path_eq`, `front_eq`, `arc_eq`: the crossing, the part before it and the arc of the path `way u (m.join σ)` of a state after a stroke. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda

/-- The rest of a join which is not constant. (As `N11_4Shb.after_nc`.) -/
theorem after_nc {P Y : Curve} (h : P.finish = Y.start) (hn : (P.join Y).trace.Nontrivial) : (P.join Y).after P = Y := by
  obtain ⟨a, ha, e1, e2⟩ := N60_4Fin.join_split h
  have h3 : 0 < N1_1.Lc (P.join Y) := by
    rcases (N1_1.Lc_nonneg (P.join Y)).lt_or_eq with h4 | h4
    · exact h4
    · obtain ⟨_, ⟨s, -, rfl⟩, _, ⟨r, -, rfl⟩, hxy⟩ := hn
      exact absurd (N10_9Fin.run_const h4.symm s r) hxy
  have h4 := N1_1.after_part (P.join Y) ha h3
  rwa [e1, e2] at h4

theorem start_ne {σ : Curve} (h : σ.Simple) : σ.finish ≠ σ.start := fun e =>
  one_ne_zero (h ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ e)

theorem sta_mem (c : Curve) : c.start ∈ c.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
theorem fin_mem (c : Curve) : c.finish ∈ c.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

theorem simple_nt {σ : Curve} (h : σ.Simple) : σ.trace.Nontrivial := ⟨_, sta_mem σ, _, fin_mem σ, (start_ne h).symm⟩

theorem join_nt {a b : Curve} (h : a.finish = b.start) (hb : b.Simple) : (a.join b).trace.Nontrivial := by
  refine (simple_nt hb).mono ?_
  rw [N7_3Fin.trace_join h]; exact subset_union_right

/-- A simple path up to its first point in `W`. -/
theorem thr_first {c : Curve} {W : Set Sph} : ∀ q ∈ (c.through W).trace, q ∈ W → q = (c.through W).finish := by
  intro q hq hW
  have hθ := cut_mem c W
  rw [show c.through W = c.part 0 (c.firstTime W) from rfl, N11_4Ssn.part_run, N11_3Fin.seg_trace (N11_3Fin.run_cont c) N11_3Fin.I0 hθ, uIcc_of_le hθ.1] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  have hle : c.firstTime W ≤ t := csInf_le ⟨0, by rintro x (rfl | h); exacts [zero_le_one, h.1.1]⟩ (.inr ⟨⟨ht.1, ht.2.trans hθ.2⟩, hW⟩)
  have e : t = c.firstTime W := le_antisymm ht.2 hle
  rw [e]
  show _ = (c.part 0 (c.firstTime W)).finish
  rw [N11_4Ssn.part_run, (N11_3Fin.seg_ends (N11_3Fin.run_cont c) N11_3Fin.I0 hθ).2]

theorem thr_eq {c p : Curve} (hc : c.Simple) (hp : p.Prefix c) {W : Set Sph} (hW : p.finish ∈ W) (h : ∀ q ∈ p.trace, q ∈ W → q = p.finish) : c.through W = p := by
  obtain ⟨θ, hθ, rfl⟩ := hp
  have tr : (c.part 0 θ).trace = c.run '' Icc 0 θ := by
    rw [N11_4Ssn.part_run, N11_3Fin.seg_trace (N11_3Fin.run_cont c) N11_3Fin.I0 hθ, uIcc_of_le hθ.1]
  have fi : (c.part 0 θ).finish = c.run θ := by
    rw [N11_4Ssn.part_run, (N11_3Fin.seg_ends (N11_3Fin.run_cont c) N11_3Fin.I0 hθ).2]
  rw [fi] at hW h
  rw [tr] at h
  have e : c.firstTime W = θ := by
    refine IsLeast.csInf_eq ⟨.inr ⟨hθ, hW⟩, ?_⟩
    rintro t (rfl | ⟨ht, hm⟩)
    · exact hθ.2
    · by_contra k
      push Not at k
      exact k.ne (hc ht hθ (h _ ⟨t, ⟨ht.1, k.le⟩, rfl⟩ hm))
  show c.part 0 (c.firstTime W) = _
  rw [e]

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {σ : Curve}

/-- The two pieces up to the first point of the second gate are the path up to there. -/
theorem front_path (c : Curve) : (Φ.front c).2.join (Φ.front c).1 = Φ.path c := by
  obtain ⟨e1, e2⟩ := N64_2Fin.join_after (cut_prefix (Φ.path c).rev (Φ.V Φ.a))
  have h := N77_4First.StubStrip.join_reverse e2
  rw [e1, N14_1.rev_rev_curve] at h
  exact h.symm

theorem front_of {c c' : Curve} (h : Φ.path c = Φ.path c') : Φ.front c = Φ.front c' := by
  unfold Strand.front Strand.cross Strand.out
  rw [h]

/-- The path of the state goes on with `σ`. -/
structure Goes (z : Pt) (σ : Curve) : Prop where
  simple : σ.Simple
  link : z.m.finish = σ.start
  meet : σ.trace ∩ z.P.trace ⊆ {σ.start}

section
variable (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hs : Goes z σ)
include h hi hs

omit hi hs in
theorem links : (z.u.2.join z.u.1).finish = z.m.start := (N1_1.join_finish _ _ (linked_u h)).trans h.link.symm

omit hi in
theorem way_assoc : way z.u (z.m.join σ) = (way z.u z.m).join σ := (N8_2Arc.join_assoc (links h) hs.link).symm

theorem way_simple : (way z.u (z.m.join σ)).Simple := by
  have e : (way z.u z.m).finish = σ.start := (N1_1.join_finish _ _ (links h)).trans hs.link
  rw [way_assoc h hs]
  exact N7_3Fin.simple_join e h.way.simple hs.simple fun p hp hp' => hs.meet ⟨hp', (P_eq h hi).1 ▸ hp⟩

omit h hi in
theorem mjoin_start : (z.m.join σ).start = z.m.start := by
  obtain ⟨t, ht, e⟩ := N10_9Fin.prefix_join hs.link
  have h1 : ((z.m.join σ).part 0 t).start = (z.m.join σ).start := N31_6.start_part _ 0 t
  rw [e] at h1; exact h1.symm

omit hi hs in
theorem path_old : Φ.path (way z.u z.m) = z.u.2.join z.u.1 := by
  have e := front_path (Φ := Φ) (way z.u z.m)
  rw [h.way.front] at e; exact e.symm

theorem path_eq : Φ.path (way z.u (z.m.join σ)) = z.u.2.join z.u.1 := by
  have e := path_old h
  have hw : (Φ.path (way z.u z.m)).finish ∈ Φ.W Φ.a := h.way.dep.hit
  have hf := thr_first (c := way z.u z.m) (W := Φ.W Φ.a)
  have e' : (way z.u z.m).through (Φ.W Φ.a) = z.u.2.join z.u.1 := e
  rw [e'] at hf
  rw [e] at hw
  exact thr_eq (way_simple h hi hs) (N10_9Fin.prefix_join ((links h).trans (mjoin_start hs).symm)) hw hf

theorem front_eq : Φ.front (way z.u (z.m.join σ)) = z.u := by
  rw [front_of ((path_eq h hi hs).trans (path_old h).symm)]; exact h.way.front

theorem dep_eq' : Φ.Dep z.y (way z.u (z.m.join σ)) := by
  have e := (path_eq h hi hs).trans (path_old h).symm
  have D := h.way.dep
  exact ⟨e ▸ D.hit, fun k => e ▸ D.boxed k, fun k => e ▸ D.flat k, fun k => e.trans (D.twin k)⟩

theorem arc_eq : Φ.arc (way z.u (z.m.join σ)) = (z.m.join σ).through (Φ.V Φ.b) := by
  have hl : (z.u.2.join z.u.1).finish = (z.m.join σ).start := (links h).trans (mjoin_start hs).symm
  have : (way z.u (z.m.join σ)).after (z.u.2.join z.u.1) = z.m.join σ := after_nc hl (simple_nt (way_simple h hi hs))
  unfold Strand.arc
  rw [path_eq h hi hs, this]

omit h hi in
/-- The part of the path from `z.m` on after an initial part of `z.m`. -/
theorem after_pre {a : Curve} (ha : a.Prefix z.m) : a.Prefix (z.m.join σ) ∧ ((z.m.join σ).after a).trace = (z.m.after a).trace ∪ σ.trace := by
  obtain ⟨e1, e2⟩ := N64_2Fin.join_after ha
  have e3 : (z.m.after a).finish = σ.start := by
    rw [← hs.link, ← N1_1.join_finish _ _ e2, e1]
  have e4 : a.finish = ((z.m.after a).join σ).start := by
    obtain ⟨t, ht, e⟩ := N10_9Fin.prefix_join e3
    have h1 : (((z.m.after a).join σ).part 0 t).start = ((z.m.after a).join σ).start := N31_6.start_part _ 0 t
    rw [e] at h1; exact e2.trans h1
  have e5 : z.m.join σ = a.join ((z.m.after a).join σ) := by rw [← N8_2Arc.join_assoc e2 e3, e1]
  have hn : (a.join ((z.m.after a).join σ)).trace.Nontrivial := e5 ▸ join_nt hs.link hs.simple
  refine ⟨e5 ▸ N10_9Fin.prefix_join e4, ?_⟩
  rw [e5, after_nc e4 hn, N7_3Fin.trace_join e3]

end

end IGBlueprint.Lib.N11_4Sqf
