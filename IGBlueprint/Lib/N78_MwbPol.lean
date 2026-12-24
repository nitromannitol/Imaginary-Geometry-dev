import IGBlueprint.Lib.N11_4ShfNul
import IGBlueprint.Lib.N78_MhdMis
import InteractingSLE.Spec.Supplement.G12Low

/-!
# Node 78.1, `ChordStep`: a corner which is dead but not critical

`polar_alive`: a point `R` of the line in front of which the word is alive, with a cumulated weight above `crit` at `R`, is almost surely not on the
chord. Behind `R` the word may be dead. `N11_4Shf.polar` is the case of a living point.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Mwb
open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Supp7

theorem polar_alive_right {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ordered) {R : ℝ} (hR : 0 < R)
    (hb : ∀ r, 0 ≤ r → r < R → -2 < w.cum .right r) (hc : crit k < w.cum .right R) :
    ∀ᵐ c ∂chordal k w, realPt R ∉ c.trace := by
  rw [← N6_3.chordal_more hk.1 hw]
  set u := N6_3.seeded w with hu'
  have hu : u.ordered := N6_3.ordered_more hw
  have hwt : crit k < u.cum .right R := by rw [N6_3.cum_more]; exact hc
  have hcover : ∃ j : Fin u.right.length, u.xR j < R := ⟨⟨0, Nat.zero_lt_succ _⟩, hR⟩
  obtain ⟨e, X, hRun, hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hu
  have hXm := hRun.1
  have hX : AEMeasurable (Stage.path ∘ X) e.law := by
    have hm := PathMeasurable.aemeasurable_path hk.1 hu
    rw [← hLaw.2] at hm
    exact hm.comp_measurable hXm
  have he : chordal k u = e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [← hLaw.2]
    exact AEMeasurable.map_map_of_aemeasurable (by rw [hLaw.2]; exact PathMeasurable.aemeasurable_path hk.1 hu) hXm.aemeasurable
  rw [he]
  apply (ae_map_iff hX (N15_3.measurableSet_mem_trace' (realPt R)).compl).2
  obtain ⟨-, ⟨F, B, hP, hE⟩, hgen⟩ := hRun
  have : IsProbabilityMeasure e.law := hP
  have cumS : ∀ r : ℝ, u.cum .right r = ∑ i ∈ univ.filter (fun i => u.xR i ≤ r), u.ρR i := fun r => by
    change (∑ i : Fin u.right.length, if |u.xR i| ≤ r then u.ρR i else 0) = _
    simp_rw [abs_of_nonneg (hu.2.2.2 _)]
    rw [Finset.sum_filter]
  have hS2 : k / 2 - 4 < ∑ i ∈ univ.filter (fun i => u.xR i ≤ R), u.ρR i := by rw [← cumS]; exact hwt
  have hη : ∀ᵐ ω ∂e.law, IsGeneratingTrace (fun t => (X ω).W t) (X ω).life (X ω).η := hgen.mono fun _ h => h.2.1
  have hS' : -2 < ∑ i ∈ univ.filter (fun i => u.xR i < R), u.ρR i := by
    obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (univ.filter fun i => u.xR i < R) u.xR
      ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcover.choose_spec⟩⟩
    have h1 := hb (u.xR k₀) (hu.2.2.2 _) (Finset.mem_filter.1 hk₀).2
    rw [← N6_3.cum_more w .right (u.xR k₀)] at h1
    change -2 < u.cum .right (u.xR k₀) at h1
    rw [cumS] at h1
    refine lt_of_lt_of_eq h1 (Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl)
    exact ⟨fun h => lt_of_le_of_lt h (Finset.mem_filter.1 hk₀).2, fun h => hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
  have hae : ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (R : ℂ) :=
    G12.ae_trace_ne_of_rightCovered2 hk.1 hu hE hη hR hS2 ⟨hcover, hS'⟩
  filter_upwards [hae, hgen] with ω hh hg h
  obtain ⟨t, ht, he⟩ := N5_2.finite_point_of_stage_trace hg.2 h
  exact hh t ht he

/-- **A corner in front of which the word is alive, and which is not critical, is not hit.** -/
theorem polar_alive {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ordered) (s : Side) {R : ℝ} (hR : 0 < R)
    (hb : ∀ r, 0 ≤ r → r < R → -2 < w.cum s r) (hc : crit k < w.cum s R) : ∀ᵐ c ∂chordal k w, realPt (s.sign * R) ∉ c.trace := by
  cases s
  · have h := polar_alive_right hk (N15_3.ordered_swap hw) hR (fun r h0 h1 => by rw [N15_3.cum_swap_right]; exact hb r h0 h1)
      (by rw [N15_3.cum_swap_right]; exact hc)
    rw [N15_3.chordal_swap hk.1 hw] at h
    filter_upwards [ae_of_ae_map (N1_1.measurable_cmap N1_1.iso_mirror).aemeasurable h] with c hc he
    apply hc
    obtain ⟨t, ht, he⟩ := he
    refine ⟨t, ht, ?_⟩
    rw [N1_3.run_cmap, he, N5_4.mirror_realPt]
    simp [Side.sign]
  · simpa [Side.sign] using polar_alive_right hk hw hR hb hc

end IGBlueprint.Lib.N78_Mwb
