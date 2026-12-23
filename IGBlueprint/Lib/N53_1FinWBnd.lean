import IGBlueprint.Lib.N53_1FinWCor
import IGBlueprint.Lib.N53_1FinWArc
import IGBlueprint.Lib.N53_1FinWJnt

/-!
# Node 53.1, landing of the arms: a path between the two walls stays there

`Wlk`: a path which obeys the exact rule with both walls. The offset of the path is the one of the wall `a`; at a contact with the other wall `b` the
height difference is half a period or more, so that the path stays locally on one side. `Wlk.own`, `Wlk.oth`: the path is in the closed band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N40_4Fin (LineP)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair LocallyOneSided)

/-- A path with the rules of both walls. The wall `a` has the offset of the path, `b` is the other wall, on the side `e` of `a`. -/
structure Wlk (k : ℝ) (a b : Passage) (e : Side) (z : ℝ → ℂ) : Prop where
  flow : flowing k
  la : LineP a
  lb : LineP b
  bd : Bdp a.pos b.pos e
  cont : Continuous z
  arc : ∀ t, LocArc (ex z) t
  jt : ∀ t, ∃ (c : Passage) (v : ℝ), IsPath c ∧ c.offset = a.offset ∧ c.offset - b.offset = -e.sign * (period k / 2) ∧ v ∈ c.I ∧
    Germ (ex z) c.pos t v ∧ (∀ s, a.pos s = z t → Lr k (a.project 0) c s v) ∧ (∀ s, b.pos s = z t → Lr k (b.project 0) c s v)

variable {k : ℝ} {a b : Passage} {e : Side} {z f : ℝ → ℂ} {s t : ℝ}

theorem period_pos (hk : flowing k) : 0 < period k := by
  have := chi_pos' hk
  show 0 < fullTurn * chi k
  unfold fullTurn; positivity

/-- An odd number of half periods is not a multiple of the period. -/
theorem half_ne (hk : flowing k) (e : Side) (j : ℤ) : -e.sign * (period k / 2) + j * period k ≠ 0 := fun hj => by
  have h1 : period k * (2 * (j : ℝ) - e.sign) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact (period_pos hk).ne' h2
  · rcases sign_cases e with h3 | h3 <;> rw [h3] at h2
    · have : 2 * j = 1 := by have : (2 * (j : ℝ)) = 1 := by linarith
                             exact_mod_cast this
      omega
    · have : 2 * j = -1 := by have : (2 * (j : ℝ)) = -1 := by linarith
                              exact_mod_cast this
      omega

/-- A chart in which the path is on one side of the line. -/
theorem side_of_chart (h : ∃ (e : Side) (F : Flattening), F.straight (pass (ex f)) s ∧ ∀ᶠ u in 𝓝 t, 0 ≤ F.height e (pass (ex z)) u) :
    LocallyOneSided f z s t := by
  obtain ⟨e, F, hF, h⟩ := h
  rw [← prj_zero] at hF
  refine ⟨fun q => F.F (Complex.exp q + 0),
    N29_1.projectStraightChart (a := (⟨univ, f, fun _ _ => 0, 0⟩ : Passage)) hF, ?_⟩
  cases e
  · left
    filter_upwards [h] with u hu
    change 0 ≤ -(-1 : ℝ) * (F.F (Complex.exp (z u))).im at hu
    simpa using hu
  · right
    filter_upwards [h] with u hu
    change 0 ≤ -(1 : ℝ) * (F.F (Complex.exp (z u))).im at hu
    rw [add_zero]; linarith

/-- Of the two closed sides it is the one of the starting point. -/
theorem one_of_two (hf : ProperLine f) (h : range z ⊆ closure (upSet f) ∨ range z ⊆ closure (downSet f)) {u₀ : ℂ} (hu : u₀ ∈ sd1 f e)
    (h0 : Tendsto z atBot (𝓝 u₀)) (t : ℝ) : z t ∈ closure (sd1 f e) := by
  obtain ⟨h1, h2, h3, -⟩ := (pair_sd f e).props hf
  have h4 : range z ⊆ closure (sd1 f e) ∨ range z ⊆ closure (sd1 f e.opp) := by
    cases e
    · exact h
    · exact h.symm
  rcases h4 with h4 | h4
  · exact h4 ⟨t, rfl⟩
  · obtain ⟨r, hr⟩ := (h0.eventually (h1.mem_nhds hu)).exists
    exact absurd (h4 ⟨r, rfl⟩) (Set.disjoint_left.1 (h3.closure_right h1) hr)

namespace Wlk

variable (W : Wlk k a b e z)

include W

/-- The rule of equal offsets with the own wall. -/
theorem cr (h : a.pos s = z t) : CR (ex a.pos) (ex z) s t := by
  obtain ⟨c, v, pc, ho, -, hv, hg, h1, -⟩ := W.jt t
  obtain ⟨O, T, hr⟩ := h1 s h
  have hs : s ∈ (a.project 0).I := by show s ∈ a.I; rw [W.la.I]; trivial
  have h2 := cr_of_rule (LineP.isPath W.la) pc hs hv ⟨0, by show 0 = c.offset - a.offset + _; rw [ho]; simp⟩ hr
  rw [proj_pos] at h2
  exact CR.germ (germ_of_eq (Eventually.of_forall fun _ => rfl)) hg h2

/-- The rule with the other wall. -/
theorem nr (h : b.pos s = z t) : LocallyOneSided b.pos z s t ∧ ¬ Co (ex b.pos) (ex z) s t ∧ ¬ Co (ex b.pos) (neg (ex z)) s (-t) := by
  obtain ⟨c, v, pc, -, ho, hv, hg, -, h1⟩ := W.jt t
  obtain ⟨O, T, hr⟩ := h1 s h
  have hP := period_pos W.flow
  have hs : s ∈ (b.project 0).I := by show s ∈ b.I; rw [W.lb.I]; trivial
  have hD : ¬ (b.project 0).raises c k 0 := fun ⟨j, hj⟩ => by
    have hj : 0 = c.offset - b.offset + j * period k := hj
    rw [ho] at hj
    exact half_ne W.flow e j hj.symm
  have pb := LineP.isPath W.lb
  have h0 : (b.project 0).pos s = c.pos v := by
    rw [proj_pos, hg.pos]; exact congrArg Complex.exp h
  have h2 := nr_of_rule pb pc hs hv hD h0 hr
  rw [proj_pos] at h2
  have h3 := NR.germ (germ_of_eq (Eventually.of_forall fun _ => rfl)) hg h2
  refine ⟨side_of_chart ?_, h3.out, h3.rev⟩
  have hin : ¬ (b.project 0).sameIn c s v := fun h1 =>
    hD (raises_of_out (pb.arc s hs) (pc.arc v hv) ((matchedOut_iff pb pc hs hv).1 (hr.1 h1).2))
  obtain ⟨-, ⟨e', d, hd⟩, h4, -⟩ := hr.2.1 hin
  obtain ⟨⟨w1, -⟩, ⟨j, hj⟩, -, -, h5⟩ := h4 e' d hd
  have hj : d = c.offset - b.offset + j * period k := hj
  rw [ho] at hj
  have hχ : -π * chi k = -(period k / 2) := by show _ = -(fullTurn * chi k / 2); unfold fullTurn; ring
  have h6 : 0 < e'.sign * d := by
    rw [hχ, hj] at w1
    rw [hj]
    have : ∃ i : ℤ, e'.sign * (-e.sign * (period k / 2) + j * period k) = (2 * i + 1) * (period k / 2) := by
      rcases sign_cases e with h | h <;> rcases sign_cases e' with h' | h' <;> rw [h, h']
      · exact ⟨j - 1, by push_cast; ring⟩
      · exact ⟨-j, by push_cast; ring⟩
      · exact ⟨j, by push_cast; ring⟩
      · exact ⟨-j - 1, by push_cast; ring⟩
    obtain ⟨i, hi⟩ := this
    rw [hi] at w1 ⊢
    have h7 : (-1 : ℝ) < 2 * i + 1 := by by_contra h8; nlinarith [not_lt.1 h8]
    have h8 : -1 < i := by have : (-1 : ℝ) < i := by linarith
                           exact_mod_cast this
    have h9 : (0 : ℝ) ≤ i := by exact_mod_cast (by omega : 0 ≤ i)
    positivity
  obtain ⟨⟨-, F, hF, h7⟩, -⟩ := h5.1 h6
  have hF : F.straight (pass (b.project 0).pos) s := hF
  rw [proj_pos] at hF
  exact ⟨e', F, hF, hg.nhds (p := fun w => 0 ≤ -e'.sign * (F.F w).im) h7⟩

/-- **The path is on one side of its own wall.** -/
theorem own {u₀ : ℂ} (hu : u₀ ∈ sd1 a.pos e) (h0 : Tendsto z atBot (𝓝 u₀)) (t : ℝ) : z t ∈ closure (sd1 a.pos e) :=
  one_of_two W.la.line (one_sided W.la.line W.cont W.arc fun _ _ h => W.cr h) hu h0 t

/-- **The path is on one side of the other wall.** -/
theorem oth {u₀ : ℂ} (hu : u₀ ∈ sd1 b.pos e.opp) (h0 : Tendsto z atBot (𝓝 u₀)) (t : ℝ) : z t ∈ closure (sd1 b.pos e.opp) := by
  refine one_of_two W.lb.line (one_side W.lb.line W.cont (fun s t h => Or.inl (W.nr h).1) fun u v huv h => ?_) hu h0 t
  exfalso
  obtain ⟨t, -, s, hs, h1⟩ := exists_run W.lb.line W.cont (z := 0) (by rw [prj_zero]; exact W.arc) huv h
  rw [prj_zero, prj_zero] at h1
  exact h1.elim (W.nr hs).2.1 (W.nr hs).2.2

end Wlk

end IGBlueprint.Lib.N53_1Fin
