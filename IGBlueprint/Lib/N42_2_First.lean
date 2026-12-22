import IGBlueprint.Lib.N42_2_Avoid
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N15_1Back
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.StrongMarkovPrefix
/-!
# Node 42.2: the first arrival of the ordinary path at the past tip (IG.tex 18905-18912)

The mapped tip chord stops short of the past on every initial part and ends at the past finish.
Hence, once it is an initial part of the ordinary path, its end is the first visit of that path to
the past finish, and no earlier point of the path lies on the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib

/-- A chart preserves initial parts, when it is not constant on the longer curve's part. -/
theorem map_prefix422 {c d : Curve} {F : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hc : c.trace ⊆ K) (hF : ContinuousOn F K) (hne : ∃ x ∈ c.trace, ∃ y ∈ c.trace, F x ≠ F y)
    (h : d.Prefix c) : (d.map F).Prefix (c.map F) := by
  obtain ⟨σ, hσ, hd⟩ := h
  have hm : ∀ u, c.rep u ∈ K := fun u => hc (N17_2Chart.rep_mem_trace c u)
  have hL : 0 < Curve.clock (N17_2Chart.comp F c.rep hF hm) 1 := by
    rcases (N4_3Rep.clock_nonneg (N17_2Chart.comp F c.rep hF hm) 1).lt_or_eq with h' | h'
    · exact h'
    exfalso
    have hcon : ∀ u : unitInterval, F (c.rep u) = F (c.rep 0) := fun u => by
      refine (N4_3Rep.eq_of_clock_eq (N17_2Chart.comp F c.rep hF hm) (a := 0) (b := u)
        unitInterval.nonneg' (le_antisymm (N4_3Rep.clock_mono _ unitInterval.nonneg') ?_)).symm
      rw [N4_3Rep.clock_zero]
      exact h' ▸ N4_3Rep.clock_mono _ unitInterval.le_one'
    obtain ⟨x, ⟨s, hs, rfl⟩, y, ⟨t, ht, rfl⟩, hxy⟩ := hne
    refine hxy ?_
    rw [show c.run s = c.rep ⟨s, hs⟩ from N17_2Chart.run_coe c ⟨s, hs⟩,
      show c.run t = c.rep ⟨t, ht⟩ from N17_2Chart.run_coe c ⟨t, ht⟩, hcon, hcon ⟨t, ht⟩]
  refine ⟨StrongMarkov.phr (N17_2Chart.comp F c.rep hF hm) σ, StrongMarkov.phr_mem _ _, ?_⟩
  have h1 := StrongMarkov.part_ofRaw (p := N17_2Chart.comp F c.rep hF hm) hL
    (α := 0) (β := σ) unitInterval.zero_mem hσ hσ.1
  rw [StrongMarkov.phr_zero hL, ← N17_2Chart.map_eq hK hc hF] at h1
  rw [h1, ← hd, N17_2Raw.part_map hK hc hF 0 σ]
  exact N1_2.ofFun_eq_ofRaw fun _ => rfl

/-- **Node 42.2, the first arrival.** -/
theorem first422 (K : ℝ) (c : Outward) (p q : Curve) (F : SphereMap)
    (hf : ContinuousOn F (closure half)) (hi : InjOn F (closure half))
    (hc : c.state.past.trace ⊆ closure half) (hv : (c.tipWord K).legal)
    (hd : Clean422 K c) (ht : p.trace ⊆ closure half)
    (hp : ∀ t ∈ Ico (0 : ℝ) 1, ((D422 K c).part 0 t).Prefix p)
    (hq : (p.map F).Prefix q) : c.firstAt K F q := by
  have hH : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨hpole, hg, hfin, htr, hdis⟩ := hd
  set D := D422 K c with hD
  set a := c.state.past.map F with ha
  have hat : a.trace = F '' c.state.past.trace :=
    N4_1.trace_map_compact hH hc hf
  have haf : a.finish = F c.state.past.finish :=
    N7_4.finish_map_of_continuousOn hH hc hf
  -- the mapped tip chord is an initial part of the ordinary path
  have hDp : D.Prefix p := by
    have hu : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h := N5_4.prefix_limit (c := D) (d := p) hu fun n => hp _ ⟨by
      have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith, by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith⟩
    rwa [N1_1.part_zero_one] at h
  -- every point of the tip chord before its end is off the past
  have hDm : ∀ u, D.rep u ∈ closure half := fun u => htr (N17_2Chart.rep_mem_trace D u)
  have hoff : ∀ u : unitInterval, (u : ℝ) < 1 → D.rep u ∉ c.state.past.trace := by
    intro u hu hmem
    refine disjoint_left.1 (hdis u ⟨u.2.1, hu⟩) ?_ hmem
    rw [N15_1.trace_part D le_rfl u.2.1 u.2.2]
    exact ⟨u, ⟨u.2.1, le_rfl⟩, N17_2Chart.run_coe D u⟩
  have hD1 : D.rep 1 = c.state.past.finish := by
    rw [N7_1C.rep_one]; exact hfin
  have hpm : c.state.past.finish ∈ c.state.past.trace :=
    ⟨1, unitInterval.one_mem, rfl⟩
  have hD0 : D.rep 0 ≠ D.rep 1 := fun h =>
    hoff 0 (by simp) (by rw [h, hD1]; exact hpm)
  have hF01 : F (D.rep 0) ≠ F (D.rep 1) := fun h => hD0 (hi (hDm 0) (hDm 1) h)
  -- hence the mapped tip chord is an initial part of `q`
  have hne : ∃ x ∈ p.trace, ∃ y ∈ p.trace, F x ≠ F y := by
    obtain ⟨σ, hσ, hσD⟩ := hDp
    have hsub : D.trace ⊆ p.trace := by
      rw [← hσD, N15_1.trace_part p le_rfl hσ.1 hσ.2]
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, ⟨hs.1, hs.2.trans hσ.2⟩, rfl⟩
    exact ⟨_, hsub (N17_2Chart.rep_mem_trace D 0), _, hsub (N17_2Chart.rep_mem_trace D 1), hF01⟩
  have hDq : (D.map F).Prefix q :=
    StrongMarkov.prefix_trans (map_prefix422 hH ht hf hne hDp) hq
  obtain ⟨τ, hτ, hτq⟩ := hDq
  set r := N17_2Chart.comp F D.rep hf hDm with hr
  have hL : 0 < Curve.clock r 1 := N15_1.clock_pos_of (p := r) hF01
  have hmap : D.map F = Curve.ofRaw r := N17_2Chart.map_eq hH htr hf
  have hav : ∀ v ∈ Ico (0 : ℝ) 1, (D.map F).run v ∉ a.trace := by
    intro v hv hmem
    obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj r hL ⟨v, hv.1, hv.2.le⟩
    have hu1 : (u : ℝ) < 1 := by
      refine lt_of_le_of_ne u.2.2 fun h => ?_
      have : u = 1 := Subtype.ext h
      rw [this, N4_3Rep.Phi_one r hL] at hu
      exact hv.2.ne (congrArg Subtype.val hu).symm
    have e : (D.map F).run v = F (D.rep u) := by
      have h := N15_1.run_ofRaw_Phi hL u
      rw [hu] at h
      rw [hmap]; exact h
    rw [e, hat] at hmem
    obtain ⟨y, hy, hyu⟩ := hmem
    exact hoff u hu1 (hi (hc hy) (hDm u) hyu ▸ hy)
  have hqτ : q.run τ = a.finish := by
    rw [← N1_1J.part_finish q 0 τ, hτq, haf]
    rw [N7_4.finish_map_of_continuousOn hH htr hf, hfin]
  have hbefore : ∀ s ∈ Ico 0 τ, Disjoint (q.part 0 s).trace a.trace := by
    intro s hs
    have hτ0 : 0 < τ := lt_of_le_of_lt hs.1 hs.2
    have hv : s / τ ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hs.1 hτ0.le, (div_lt_one hτ0).2 hs.2⟩
    have e : q.part 0 s = (D.map F).part 0 (s / τ) := by
      rw [← hτq, N1_1.part_part q hτ ⟨hv.1, hv.2.le⟩, mul_div_cancel₀ s hτ0.ne']
    rw [e, N15_1.trace_part (D.map F) le_rfl hv.1 hv.2.le]
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ hmem
    exact hav w ⟨hw.1, hw.2.trans_lt hv.2⟩ hmem
  have hfm : a.finish ∈ a.trace := ⟨1, unitInterval.one_mem, rfl⟩
  have htime : q.firstTime {a.finish} = τ := by
    refine le_antisymm (N15_3G1Cut.firstTime_le hτ hqτ) ?_
    refine le_csInf ⟨1, mem_insert _ _⟩ ?_
    rintro s (rfl | ⟨hs, hsa⟩)
    · exact hτ.2
    by_contra hlt
    rw [not_le] at hlt
    refine disjoint_left.1 (hbefore s ⟨hs.1, hlt⟩) ?_ hfm
    rw [mem_singleton_iff] at hsa
    rw [← hsa, ← N1_1J.part_finish q 0 s]
    exact ⟨1, unitInterval.one_mem, rfl⟩
  refine ⟨hv, hpole, ?_, ?_, ?_⟩
  · show a.finish ∈ q.trace
    exact ⟨τ, hτ, hqτ⟩
  · show q.part 0 (q.firstTime {a.finish}) =
      (c.tipChord K).map (F ∘ c.state.chart ∘ exchange)
    rw [htime, hτq]
    have hmt : MapsTo (c.state.chart ∘ exchange) (c.tipChord K).trace (closure half) := by
      intro x hx
      apply htr
      change (c.state.chart ∘ exchange) x ∈ ((c.tipChord K).map (c.state.chart ∘ exchange)).trace
      rw [N4_1.trace_map_compact (N19_2.isCompact_trace _) subset_rfl hg]
      exact ⟨x, hx, rfl⟩
    exact N7_3Base.curve_map_map (N19_2.isCompact_trace _) hH hf hg
      hmt subset_rfl
  · show ∀ s ∈ Ico 0 (q.firstTime {a.finish}), Disjoint (q.part 0 s).trace a.trace
    rw [htime]; exact hbefore

end IGBlueprint.Lib.N42_2
