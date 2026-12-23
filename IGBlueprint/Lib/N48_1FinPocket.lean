import IGBlueprint.Lib.N48_1FinMiss
import IGBlueprint.Lib.N29_8PlaneHas
import IGBlueprint.Lib.N5_3FinGap

/-!
# Node 48.1: the pocket of the third ray at a time of the first ray

`pocket_time`: a time of the first ray off the third ray lies on the base of one pocket of the crossing of the third ray, and
the base is read by a continuous injective function of the time. `touch_branch`: the real points of the branch of a middle ray
in this pocket are contacts of the middle ray with the first ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin

variable {p : Seed} {θ φ ψ : ℝ} {a b c : PlaneRay} {l : Lens}

/-- The lens at a time of the first line off its next sheet; its right bank is on the first line. -/
theorem lens_base (hP : Pair p θ φ a b) {s : ℝ} (hs : a.tipLog s ∉ range (deck 1 ∘ a.tipLog)) :
    ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled ∧ LiftOK l ∧ (∃ x : ℝ, 0 < x ∧ l.liftMap x = a.tipLog s) ∧
      ∀ x : ℝ, 0 < x → ∃ t, l.liftMap x = a.tipLog t := by
  have hf := hP.old.line
  have hg : ProperLine (deck 1 ∘ a.tipLog) := N29_7Fin.properLine_deck hP.old
  have hfg : Below a.tipLog (deck 1 ∘ a.tipLog) := hP.below.1.trans hP.below.2
  obtain ⟨s₀, s₁, t₀, t₁, C, -, h1, h2, -⟩ := cell_at hf hg hfg con_zero con_one (il_mem s).1 (il_mem s).2 fun h => by
    obtain ⟨y, -, -, h3⟩ := con_lt (il_mem s) h
    rw [lt_il] at h3; exact hs ⟨_, h3⟩
  obtain ⟨l, h3, h4, h7, h5, -⟩ := lens_over hP C
  have h6 : pt (pk (a.tipLog s)) ∈ bank l.chart .right := by
    rw [h5]; exact ⟨_, ⟨il s, ⟨h1, h2⟩, rfl⟩, by rw [lineArc_mid (il_mem s), lt_il]⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := h6
  refine ⟨l, h3, h4, h7, ⟨x, mem_ray.1.1 hx, lift_of_chart he⟩, fun y hy => ?_⟩
  have h8 : l.chart (realPt y) ∈ bank l.chart .right := ⟨_, ⟨y, mem_ray.1.2 hy, rfl⟩, rfl⟩
  rw [h5] at h8
  obtain ⟨_, ⟨u, hu, rfl⟩, h9⟩ := h8
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨C.s0.trans_lt hu.1, hu.2.trans_le C.s1⟩
  rw [lineArc_mid hu'] at h9
  exact ⟨lt u, lift_of_chart h9.symm⟩

/-- The crossing of a lens is a simple half chord. -/
theorem crossing_good (hP : Pair p θ φ a b) (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) :
    N5_3Fin.Good (l.transit p φ b.sequence) := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  obtain ⟨h0, h1, hin⟩ := N29_8Plane.trip_ends T
  change Trip b l _ t₀ t₁ χ (value ∘ (l.transit p φ b.sequence).run) at T
  change (l.transit p φ b.sequence).run 0 = pt 0 at h0
  change (l.transit p φ b.sequence).run 1 = pole at h1
  change ∀ u ∈ Ioo (0 : ℝ) 1, pt (value ((l.transit p φ b.sequence).run u)) = (l.transit p φ b.sequence).run u at hin
  have hC : ∀ u ∈ unitInterval, u = 0 ∨ u = 1 ∨ u ∈ Ioo (0 : ℝ) 1 := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · exact .inl h.symm
    · rcases hu.2.eq_or_lt with h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr ⟨h, h'⟩)
  set c := l.transit p φ b.sequence
  have n0 : ∀ u ∈ Ioo (0 : ℝ) 1, c.run u ≠ pt 0 := fun u hu h => (T.trav.mem u hu).2 (by
    show value (c.run u) = 0
    rw [h]; rfl)
  have n1 : ∀ u ∈ Ioo (0 : ℝ) 1, c.run u ≠ pole := fun u hu h => (T.trav.mem u hu).2 (by
    show value (c.run u) = 0
    rw [h]; rfl)
  have n2 : pt 0 ≠ pole := OnePoint.coe_ne_infty _
  refine ⟨?_, h0, h1, ?_⟩
  · intro u hu v hv he
    rcases hC u hu with rfl | rfl | h2 <;> rcases hC v hv with rfl | rfl | h3
    · rfl
    · exact absurd (h0.symm.trans (he.trans h1)) n2
    · exact absurd (he.symm.trans h0) (n0 v h3)
    · exact absurd (h0.symm.trans (he.symm.trans h1)) n2
    · rfl
    · exact absurd (he.symm.trans h1) (n1 v h3)
    · exact absurd (he.trans h0) (n0 u h2)
    · exact absurd (he.trans h1) (n1 u h2)
    · have h4 : value (c.run u) = value (c.run v) := congrArg value he
      have h5 := (T.trav.lift u h2).symm.trans ((congrArg l.liftMap h4).trans (T.trav.lift v h3))
      have h6 := T.line.inj h5
      have h7 := (T.time_le h2 h3).1 h6.le
      have h8 := (T.time_le h3 h2).1 h6.ge
      exact le_antisymm h7 h8
  · rintro _ ⟨u, hu, rfl⟩
    rcases hC u hu with rfl | rfl | h2
    · rw [h0]; exact N5_3Fin.zero_half
    · rw [h1]; exact N4_5.pole_mem_closure_half
    · rw [← hin u h2]; exact N4_5.pt_mem_closure_half (mem_clH.1 (T.trav.mem u h2).1)

/-- **The pocket at a time.** -/
theorem pocket_time (hP : Pair p θ ψ a c) {s : ℝ} (hs : a.tipLog s ∉ range c.tipLog) :
    ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled ∧ ∃ v : Pocket, v.ofChord (l.transit p ψ c.sequence) ∧ v.side = .right ∧
      ∃ T : ℝ → ℝ, Continuous T ∧ Function.Injective T ∧ (∃ r, T r = s) ∧ (∀ r, a.tipLog (T r) ∉ range c.tipLog) ∧
        ∀ r, 0 < v.atReal (Real.exp r) ∧ l.liftMap (v.atReal (Real.exp r)) = a.tipLog (T r) := by
  have hs' : a.tipLog s ∉ range (deck 1 ∘ a.tipLog) := by
    rintro ⟨u, hu⟩
    refine hs (N29_5Fin.mem_range_of_notMem hP.new.line (hP.below.1.down hP.old.line s) ?_)
    rw [← hu]
    exact hP.below.2.up (N29_7Fin.properLine_deck hP.old) u
  obtain ⟨l, h1, h2, hL, ⟨x, hx, ex⟩, h3⟩ := lens_base hP hs'
  have hG := crossing_good hP h1.1
  have hxt : realPt x ∉ (l.transit p ψ c.sequence).trace := fun h => by
    obtain ⟨u, hu⟩ := touch_of hP h1.1 hx.ne' h
    exact hs ⟨u, hu.trans ex⟩
  obtain ⟨v, hv, hxb, -⟩ := N6_6Pocket.exists_ispec hG.1 hG.2.1 hG.2.2.1 hG.2.2.2 hxt
  have hside : v.side = .right := by
    obtain ⟨y, hy, he⟩ := hv.2.2.2.2.2.1 hxb
    have h4 : y = x := OnePoint.coe_injective.comp Complex.ofReal_injective he
    subst h4
    rcases hvs : v.side with _ | _
    · rw [hvs] at hy; exact absurd (mem_ray.2.1 hy) (not_lt.2 hx.le)
    · rfl
  have hray : ∀ r : ℝ, Real.exp r ∈ v.side.ray := fun r => hside ▸ mem_ray.1.2 (Real.exp_pos r)
  have hpos : ∀ r : ℝ, 0 < v.atReal (Real.exp r) := fun r =>
    mem_ray.1.1 (hside ▸ (N5_3Fin.coord_base hv (hray r)).2.2)
  choose T hT using fun r : ℝ => h3 _ (hpos r)
  have hline := hP.old.line
  have hemb := N29_9Fin.line_embedding hline
  have hcl : ContinuousOn l.liftMap (closure H \ {0}) := hL.cont
  have hcont : Continuous fun r : ℝ => l.liftMap (v.atReal (Real.exp r)) := by
    refine hcl.comp_continuous ?_ fun r => real_mem (hpos r).ne'
    exact Complex.continuous_ofReal.comp ((N5_3Fin.atReal_cont hv).comp_continuous Real.continuous_exp hray)
  refine ⟨l, h1, h2, v, hv, hside, T, ?_, ?_, ?_, fun r => ?_, fun r => ⟨hpos r, hT r⟩⟩
  · rw [hemb.isInducing.continuous_iff]
    exact hcont.congr hT
  · intro r r' he
    have h4 : l.liftMap (v.atReal (Real.exp r)) = l.liftMap (v.atReal (Real.exp r')) := by rw [hT, hT, he]
    have h5 := hL.inj (real_mem (hpos r).ne') (real_mem (hpos r').ne') h4
    exact Real.exp_injective ((N5_2Fin.atReal_mono hv).injOn (hray r) (hray r') (Complex.ofReal_injective h5))
  · obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := hxb
    have hy0 : 0 < y := mem_ray.1.1 (hside ▸ hy)
    refine ⟨Real.log y, hline.inj ?_⟩
    rw [← hT, Real.exp_log hy0, ← ex]
    congr 2
    have h6 := (N5_3Fin.coord_base hv hy).1
    exact OnePoint.coe_injective.comp Complex.ofReal_injective (h6.symm.trans he)
  · rintro ⟨u, hu⟩
    have h6 := of_touch hP h1.1 (hpos r).ne' (hu.trans (hT r).symm)
    exact disjoint_left.1 hv.2.2.2.2.2.2.1 (N5_3Fin.base_coord hv (hray r)) h6

/-- **The real points of the branch are contacts.** -/
theorem touch_branch (hP : Pair p θ φ a b) (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) {C : Curve}
    (hp : Pasted C (l.transit p φ b.sequence) .right) {v : Pocket} (hv : v.ofChord C) (hs : v.side = .right) {r : ℝ}
    (hr : 0 < r) (h : realPt r ∈ (v.branch (l.transit p φ b.sequence)).trace) :
    ∃ u, b.tipLog u = l.liftMap (v.atReal r) := by
  have hray : r ∈ v.side.ray := hs ▸ mem_ray.1.2 hr
  obtain ⟨h1, -, h2⟩ := N5_3Fin.coord_base hv hray
  have h3 : 0 < v.atReal r := mem_ray.1.1 (hs ▸ h2)
  refine touch_of hP hl h3.ne' ?_
  rw [← h1]
  have h4 := (N5_3Fin.branch_run hp hv hs).subset ⟨_, h, rfl⟩
  obtain ⟨t, -, ht⟩ := h4
  rw [← ht]; exact N9_8.run_mem_trace _ t

end IGBlueprint.Lib.N48_1Fin
