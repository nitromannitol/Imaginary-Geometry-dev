import IGBlueprint.Lib.N47_4FinVRun

/-!
# Node 69.3: a run does not visit a bank with large readings

**`off_bank`**: if the reading of the data is at least `avoid k` on the interval from `0` to `Y`, for every angle of the plan, then the run does not visit the
points of this interval, the end `Y` included.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {k : ℝ} {b : Steps} {v : BoundaryPlan} {h : HField} {F : SphereMap} {q : Curve} {w : Word} {l : ℝ} {i : BoundaryTurn} {s : Side} {E : Set ℝ} {Y : ℝ}

/-- **The step**: the reading in the chart is the reading of the data. -/
theorem bank_step (hk : 0 < k) (hf : Fit k b v F q w l) (hi : i ∈ v) (hE : E.Finite)
    (hR : ∀ y ∈ s.ray, y ∉ E → s.sign * y < s.sign * Y → ∀ i ∈ v, avoid k ≤ b.reading k i.θ s y) {x y : ℝ} (hx0 : x ≠ 0)
    (he : F (realPt x) = realPt y) (hy : y ∈ s.ray) (hyY : s.sign * y ≤ s.sign * Y) (hq : realPt y ∉ q.trace)
    (hc : ∀ s' : Side, x ∈ s'.ray → ∀ᶠ z in 𝓝 x, z ∈ s'.ray → z ∉ w.marks → s'.sign * z < s'.sign * x → (turnW k w (i.θ - l)).cum s' |z| < avoid k) : False := by
  obtain ⟨s', hx⟩ := exists_side hx0
  have hss : s' = s := by
    rcases hf.geo.bd s' x hx with h1 | ⟨y', h1, h2⟩
    · exact absurd (he ▸ h1) hq
    · obtain rfl := N7_3Fin.realPt_inj (h2.symm.trans he)
      exact N59_1Fin.side_unique h1 hy
  subst hss
  obtain ⟨T, hT, hv⟩ := hf.vis
  set S₂ : Set ℝ := {z | z ∈ s'.ray ∧ F (realPt z) ∉ q.trace ∧ ∃ e ∈ E, F (realPt z) = realPt e} with hS₂
  have hS₂f : S₂.Finite := by
    refine Set.Finite.of_injOn (f := fun z => (value (F (realPt z))).re) (t := E) (fun z hz => ?_) (fun z hz z' hz' e => ?_) hE
    · obtain ⟨-, -, e, h1, h2⟩ := hz
      show (value (F (realPt z))).re ∈ E
      rw [h2]; exact h1
    · obtain ⟨a1, a2, e1, -, a3⟩ := hz
      obtain ⟨a1', a2', e1', -, a3'⟩ := hz'
      have h1 : (value (F (realPt z))).re = (value (F (realPt z'))).re := e
      rw [a3, a3'] at h1
      have h2 : e1 = e1' := h1
      exact N7_3Fin.realPt_inj (hf.geo.inj_seen (Or.inr (Or.inr (Or.inr ⟨s', z, a1, rfl, a2⟩))) (Or.inr (Or.inr (Or.inr ⟨s', z', a1', rfl, a2'⟩))) (by
        rw [a3, a3', h2]))
  have hcont : ContinuousAt (fun z : ℝ => F (realPt z)) x := by
    have h1 : Continuous fun z : ℝ => F (realPt z) :=
      hf.geo.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun z => N6_4Fin.realPt_mem z
    exact h1.continuousAt
  have h1 : ∀ᶠ z in 𝓝 x, F (realPt z) ∉ q.trace := hcont.eventually ((N9_8.isClosed_trace q).isOpen_compl.mem_nhds (by
    show F (realPt x) ∉ q.trace; rw [he]; exact hq))
  obtain ⟨⟨z, hz, hlt, hn, h2, h3⟩, -⟩ := exists_near hx ((hT.union hS₂f).union (N7_1H.finite_marks w)) ((hc s' hx).and h1)
  rw [mem_union, mem_union, not_or, not_or] at hn
  obtain ⟨y', h4, h5⟩ := (hf.geo.bd s' z hz).resolve_left h3
  have hq' : realPt y' ∉ q.trace := h5 ▸ h3
  obtain ⟨y'', h6, -, h7⟩ := hf.geo.mono s' z hz x hlt y' h5 hq'
  obtain rfl := N7_3Fin.realPt_inj (h6.symm.trans he)
  have h8 := hv s' z hz hn.1.1 y' h5 hq'
  have hvo : (turnW k w (i.θ - l)).ordered := turnW_ordered hf.ord _
  have h9 : b.reading k i.θ s' y' = (turnW k w (i.θ - l)).cum s' |z| := by
    rw [cum_heights hk hvo hz (by rw [turnW_marks]; exact hn.2), turnW_heights hk _ _ (ray_ne hz)]
    unfold Steps.reading
    rw [← h8]
    ring_nf
  have h10 := hR y' h4 (fun h => hn.1.2 ⟨hz, h3, y', h, h5⟩) (h7.trans_le hyY) i hi
  rw [h9] at h10
  exact absurd (h2 hz hn.2 hlt) (not_lt.2 h10)

/-- **A run does not visit a bank with large readings.** -/
theorem off_bank (hk : flowing k) (hu : ∀ i ∈ v, ∀ j ∈ v, |i.θ - j.θ| ≤ π) (hP : N42_1Fin.Path k b v h) (hE : E.Finite)
    (hR : ∀ y ∈ s.ray, y ∉ E → s.sign * y < s.sign * Y → ∀ i ∈ v, avoid k ≤ b.reading k i.θ s y) (n : ℕ) :
    ∀ y ∈ s.ray, s.sign * y ≤ s.sign * Y → realPt y ∉ (Outward.atStage k b v h n).state.past.trace := by
  induction n with
  | zero =>
    intro y hy _ hm
    have h1 : realPt y = realPt 0 := N47_2Fin.Pie.const_eq hm
    exact ray_ne hy (N7_3Fin.realPt_inj h1)
  | succ n ih =>
    intro y hy hyY
    rw [atStage_succ]
    set c := Outward.atStage k b v h n with hc
    have ihy := ih y hy hyY
    by_cases he : c.ended v
    · rw [step_ended he]; exact ihy
    obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
    obtain ⟨hfit, -⟩ := (hP.st n).live hd
    -- a point of the new piece
    have key : ∀ p ∈ closure half, c.state.chart p = realPt y → (∀ x : ℝ, x ≠ 0 → p = realPt x → ∀ s' : Side, x ∈ s'.ray → ∀ᶠ z in 𝓝 x, z ∈ s'.ray →
        z ∉ c.state.w.marks → s'.sign * z < s'.sign * x → (turnW k c.state.w (i.θ - c.state.last)).cum s' |z| < avoid k) → False := fun p hp h1 h2 => by
      rcases N7_3Fin.closed_cases hp with h3 | rfl | ⟨x, rfl⟩
      · exact N59_1Fin.real_not_half y (h1 ▸ (hfit.geo.up h3).1)
      · rw [hfit.geo.inf] at h1; exact realPt_ne_pole y h1.symm
      · by_cases h0 : x = 0
        · rw [h0] at h1
          exact ihy (h1 ▸ by rw [show realPt 0 = pt 0 from rfl, hfit.geo.tip]; exact N7_3Fin.finish_mem _)
        · exact bank_step hk.1 hfit hi hE hR h0 h1 hy hyY ihy (h2 x h0 rfl)
    by_cases hr : c.state.runs k i.θ
    · have hg := (hP.launch n i hidx hr).ok
      have hkey : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (c.state.strand k i.θ).life → c.state.chart (pt ((c.state.strand k i.θ).η t)) ≠ realPt y := fun t ht h1 => by
        refine key _ (N47_3Fin.mem_cl (N47_3Fin.eta_im hg.reg t)) h1 fun x h0 h2 s' hx => ?_
        have h3 : (c.state.strand k i.θ).η t = (x : ℂ) := OnePoint.coe_injective h2
        have ht0 : 0 < t := by
          refine lt_of_le_of_ne bot_le fun e => h0 ?_
          have h4 : (c.state.strand k i.θ).η t = 0 := by rw [← hg.reg.gen.1.1]; exact congrArg _ e.symm
          rw [h3] at h4; exact_mod_cast h4
        obtain ⟨h4, h5⟩ := hg.visit t ht0 ht s' x hx h3
        have hvo : (turnW k c.state.w (i.θ - c.state.last)).ordered := turnW_ordered hfit.ord _
        have hm : x ∉ (turnW k c.state.w (i.θ - c.state.last)).marks := fun hm => h4 (site_of_mark hvo hx hm)
        filter_upwards [heights_near k _ hm] with z h6 h7 h8 _
        rw [cum_heights hk.1 hvo h7 (by rw [turnW_marks]; exact h8), h6, ← cum_heights hk.1 hvo hx hm]
        exact h5
      rw [step_flow he hidx hr]
      rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with ht | ht
      · rw [flow_fin ht]
        have ht' : ((ftime c k i).toNNReal : ℝ≥0∞) ≤ (c.state.strand k i.θ).life := by
          rw [ENNReal.coe_toNNReal ht.ne]; exact min_le_right _ _
        intro hm
        rcases ((flow_fit hk hu hfit hi hg ht').2).subset hm with h1 | ⟨p, hp, h1⟩
        · exact ihy h1
        · obtain ⟨t, h2, rfl⟩ := segment_pt hg.reg _ hp
          exact hkey t ((ENNReal.coe_le_coe.2 h2).trans ht') h1
      · rw [flow_top ht]
        have hl : (c.state.strand k i.θ).life = ⊤ := top_le_iff.1 (ht ▸ min_le_right _ _)
        intro hm
        rcases ((flow_path hk hfit hi hg hl).2.2).subset hm with h1 | ⟨p, hp, h1⟩
        · exact ihy h1
        · rcases N47_3Fin.top_pt hg.reg hl hp with rfl | ⟨t, rfl⟩
          · rw [hfit.geo.inf] at h1; exact realPt_ne_pole y h1.symm
          · exact hkey t (by rw [hl]; exact le_top) h1
    · have hn : ¬ (c.state.turn k i.θ).ready := fun h1 => hr ⟨hd, h1⟩
      have hvo : (turnW k c.state.w (i.θ - c.state.last)).ordered := turnW_ordered hfit.ord _
      have hcum := wside_dead hvo hn
      have hkey : ∀ x : ℝ, 0 ≤ (wside c k i).sign * x → (∀ z ∈ (c.state.turn k i.θ).sites (wside c k i), z ∈ (wside c k i).ray →
          (wside c k i).sign * x ≤ (wside c k i).sign * z) → c.state.chart (realPt x) ≠ realPt y := fun x h2 h3 h1 => by
        refine key _ (N6_4Fin.realPt_mem x) h1 fun x' h0 h4 s' hx => ?_
        obtain rfl := N7_3Fin.realPt_inj h4
        have h5 : x ∈ (wside c k i).ray := lt_of_le_of_ne h2 fun h => h0 ((mul_eq_zero.1 h.symm).resolve_left (N7_3Fin.sign_ne _))
        obtain rfl : s' = wside c k i := N59_1Fin.side_unique hx h5
        refine Eventually.of_forall fun z h6 _ h7 => ?_
        rw [cum_first hvo h6 fun z' hz hz' => h7.trans_le (h3 z' hz hz')]
        refine lt_of_le_of_lt hcum ?_
        unfold avoid; linarith [hk.1]
      rw [step_walk he hidx hr]
      rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
      · rw [walk_fin ht]
        intro hm
        rcases ((walk_fit hk hu hfit hi hcum wend_nonneg fun x hx hx' => wend_free hx hx').2).subset hm with h1 | ⟨p, hp, h1⟩
        · exact ihy h1
        · rw [linePiece_trace wend_nonneg] at hp
          obtain ⟨x, ⟨h2, h3⟩, rfl⟩ := hp
          exact hkey x h2 (fun z hz hz' => h3.trans (wend_free hz hz')) h1
      · have hfree : ∀ z ∈ (c.state.turn k i.θ).sites (wside c k i), z ∉ (wside c k i).ray := fun z hz hz' =>
          absurd (ht ▸ wtime_le hz hz') (not_le.2 ENNReal.ofReal_lt_top)
        rw [walk_top ht]
        intro hm
        rcases ((walk_ray hk hfit hi hcum hfree).2.2).subset hm with h1 | ⟨p, hp, h1⟩
        · exact ihy h1
        · rw [N7_3Fin.alongRay_trace] at hp
          rcases hp with rfl | ⟨x, h2, rfl⟩
          · rw [hfit.geo.inf] at h1; exact realPt_ne_pole y h1.symm
          · exact hkey x h2 (fun z hz hz' => absurd hz' (hfree z hz)) h1

end IGBlueprint.Lib.N69_3Fin
