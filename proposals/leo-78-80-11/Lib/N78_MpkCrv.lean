import IGBlueprint.Lib.N57_2FinLcr
import IGBlueprint.Lib.N14_1FinTrcFwdRed
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N17_2Far

/-!
# Node 78.1, the Markov step: the ray of a pocket, on the curves

`through_pocket`: let `p` be a pocket of the curve `c`, and let `m` be a curve from an interior point of the half-plane which stays inside before
its end on the boundary. When the image of `m` under the chart of the pocket is a start of `s`, and `s` stays in the half-plane before its end,
then `s`, stopped at `c`, is the image of `m`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Mpk

open IGBlueprint IGBlueprint.Lib

/-- The open part of an image comes from the open part. -/
theorem open_image {m : Curve} {f : SphereMap} (hm : m.trace ⊆ closure half) (hf : ContinuousOn f (closure half)) :
    ∀ t ∈ unitInterval, t ≠ 1 → ∃ s ∈ unitInterval, s ≠ 1 ∧ (m.map f).run t = f (m.run s) := by
  intro t ht h1
  have hF : ContinuousOn (f ∘ m.run) (Icc 0 1) :=
    hf.comp (N17_2Window.continuous_run m).continuousOn fun s hs => hm ⟨s, hs, rfl⟩
  obtain ⟨φ, -, -, -, -, h5, h6, h7⟩ := N11_1FinFin.clock_exists hF
  obtain ⟨s, hs, rfl⟩ := h6 t ht
  exact ⟨s, hs, fun e => h1 (by rw [e, h5]), h7 s hs⟩

theorem finish_head (s : Curve) (r : ℝ) : (s.part 0 r).finish = s.run r := by
  have hF : ContinuousOn (fun u : ℝ => s.run (0 + (r - 0) * u)) (Icc 0 1) :=
    ((N17_2Window.continuous_run s).comp (by fun_prop)).continuousOn
  obtain ⟨φ, -, -, -, -, h5, -, h7⟩ := N11_1FinFin.clock_exists hF
  have h := h7 1 ⟨zero_le_one, le_rfl⟩
  rw [h5] at h
  exact h.trans (by simp)

theorem start_head (s : Curve) (r : ℝ) : (s.part 0 r).start = s.start := by
  have hF : ContinuousOn (fun u : ℝ => s.run (0 + (r - 0) * u)) (Icc 0 1) :=
    ((N17_2Window.continuous_run s).comp (by fun_prop)).continuousOn
  obtain ⟨φ, -, -, -, h5, -, -, h7⟩ := N11_1FinFin.clock_exists hF
  have h := h7 0 ⟨le_rfl, zero_le_one⟩
  rw [h5] at h
  exact h.trans (by simp [Curve.start])

/-- A boundary point of the half-plane goes to the curve, or to a boundary point of the half-plane. -/
theorem chart_frontier {p : Pocket} {c : Curve} (hp : p.ofChord c) {q : Sph} (hq : q ∈ frontier half) :
    p.chart q ∈ c.trace ∨ p.chart q ∈ frontier half := by
  obtain ⟨h0, h1, h2, -, ⟨⟨-, h4, h5⟩, -⟩, h6, -, h7, -, -⟩ := hp
  have hray : ∀ (s : Side) (x : ℝ), x ∈ s.ray → p.chart (realPt x) ∈ c.trace ∨ p.chart (realPt x) ∈ frontier half := by
    intro s x hx
    have hb : p.chart (realPt x) ∈ bank p.chart s := ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    by_cases hs : s = p.side
    · subst hs
      obtain ⟨y, -, hy⟩ := h6 hb
      exact Or.inr (hy ▸ (by rw [N17_2Far.isOpen_half.frontier_eq]; exact N4_5B.realPt_mem_frontier y))
    · have hs' : s = p.side.opp := by cases s <;> cases h : p.side <;> simp_all [Side.opp]
      rw [hs', h7] at hb
      obtain ⟨t, ht, e⟩ := hb
      left
      rw [← e]
      have h8 : (c.part p.first p.last).run t ∈ (c.part p.first p.last).trace := ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      rw [N15_1.trace_part c h0 h1.le h2] at h8
      obtain ⟨r, hr, e'⟩ := h8
      exact ⟨r, ⟨h0.trans hr.1, hr.2.trans h2⟩, e'⟩
  rcases N17_2Far.frontier_half_cases hq with rfl | ⟨x, rfl⟩
  · exact Or.inl (h5 ▸ ⟨_, ⟨h0.trans h1.le, h2⟩, rfl⟩)
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact hray .left x (by simpa [Side.ray, Side.sign] using hx)
    · exact Or.inl ((show p.chart (realPt 0) = c.run p.first from h4) ▸ ⟨_, ⟨h0, h1.le.trans h2⟩, rfl⟩)
    · exact hray .right x (by simpa [Side.ray, Side.sign] using hx)

theorem through_pocket {p : Pocket} {c m s : Curve} (hp : p.ofChord c) (hm : m.trace ⊆ closure half) (hmo : m.openTrace ⊆ half) (hm0 : m.start ∈ half)
    (hm1 : m.finish ∈ frontier half) (hso : s.openTrace ⊆ half) (hs0 : s.start ∈ half) (h : (m.map p.chart).Prefix s) :
    s.through c.trace = m.map p.chart := by
  have hf : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have hfr : ∀ x ∈ frontier half, x ∉ half := fun x hx => by
    rw [N17_2Far.isOpen_half.frontier_eq] at hx; exact hx.2
  -- inside, the image does not meet the curve
  have hin : ∀ x ∈ half, p.chart x ∉ c.trace := by
    intro x hx hc
    have h1 : p.chart x ∈ onSphere p.dom := hp.2.2.2.2.1.1.1.1.2.2.1.mapsTo hx
    obtain ⟨z, hz, e⟩ := h1
    obtain ⟨z₀, -, h2⟩ := hp.2.2.2.1
    have h3 := connectedComponentIn_subset _ _ (h2 ▸ hz)
    exact h3.2 (show pt z ∈ c.trace from (show pt z = p.chart x from e) ▸ hc)
  set M := m.map p.chart
  have hself : M.through c.trace = M := by
    have h1 : M.firstTime c.trace = 1 := by
      refine le_antisymm (N4_1.firstTime_mem _ _).2 (le_csInf (insert_nonempty _ _) ?_)
      rintro t (rfl | ⟨ht, hc⟩)
      · exact le_rfl
      · by_contra hlt
        obtain ⟨r, hr, hr1, e⟩ := open_image hm hf t ht (not_le.1 hlt).ne
        rw [e] at hc
        refine hin _ ?_ hc
        rcases hr.1.eq_or_lt with h0 | h0
        · rw [← h0]; exact hm0
        · exact hmo ⟨r, ⟨h0, lt_of_le_of_ne hr.2 hr1⟩, rfl⟩
    unfold Curve.through
    rw [h1]
    exact N1_1.part_zero_one M
  have hfin : M.finish = p.chart m.finish := N6_4Fin.finish_map_on hm hf
  by_cases hc : M.finish ∈ c.trace
  · have h1 := N14_1FinTrcFwd.through_pre (N4_1.isCompact_trace c).isClosed (c := M) (b := s) (by rw [hself]; exact hc) (by rw [hself]; exact h)
    rw [h1, hself]
  · have h1 : M.finish ∈ frontier half := by
      rw [hfin] at hc ⊢
      exact (chart_frontier hp hm1).resolve_left hc
    obtain ⟨r, hr, e⟩ := h
    have h2 : M.finish = s.run r := by rw [← e]; exact finish_head s r
    have hr1 : r = 1 := by
      by_contra hne
      refine hfr _ h1 ?_
      rw [h2]
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0]; exact hs0
      · exact hso ⟨r, ⟨h0, lt_of_le_of_ne hr.2 hne⟩, rfl⟩
    rw [hr1, N1_1.part_zero_one] at e
    rw [e, hself]

end IGBlueprint.Lib.N78_Mpk
