import IGBlueprint.Lib.N47_2FinSliOff

/-!
# Node 72.7, `SideStep`: a walk from a tip does not touch an interval with a large reading

`run_miss`: a program of one turn, started at the tip of a slit, does not touch the open set `J` of the original line if the reading of the turn on `J` is
at least `avoid k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N7_3Fin

namespace Mis

variable {k l : ℝ} {b : Steps} {i : BoundaryTurn} {u : BoundaryPlan} {c : Outward} {f : SphereMap} {q : Curve} {w : Word} {s : Side} {x y : ℝ} {J : Set ℝ}

/-- The reading of the word at a visible point is the original reading. -/
theorem cum_read (hk : 0 < k) (hb : b.valid) (h : Fit k b u f q w l) (hx : x ∈ s.ray) (hm : x ∉ w.marks) (e : f (realPt x) = realPt y)
    (hq : realPt y ∉ q.trace) (hy : y ∉ b.changes) : (turnW k w (i.θ - l)).cum s |x| = b.reading k i.θ s y := by
  rw [cum_heights hk (turnW_ordered h.ord _) hx (by rw [turnW_marks]; exact hm), turnW_heights hk _ _ (ray_ne hx)]
  unfold Steps.reading
  rw [← h.shown hb hm hy e hq]
  ring_nf

theorem real_tendsto (h : Geo f q) (e : f (realPt x) = realPt y) : Tendsto (fun z : ℝ => (value (f (realPt z))).re) (𝓝 x) (𝓝 y) := by
  have h2 : Tendsto realPt (𝓝 x) (𝓝[closure half] (realPt x)) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto x, Eventually.of_forall fun z => N7_3Fin.realPt_mem z⟩
  have h3 := (h.cont _ (N7_3Fin.realPt_mem x)).tendsto.comp h2
  have h4 : f (realPt x) ≠ pole := by rw [e]; exact realPt_ne_pole y
  have h5 := (Complex.continuous_re.tendsto _).comp ((N4_5.continuousAt_value h4).tendsto.comp h3)
  rw [e] at h5
  exact h5

/-- The hypothesis: on `J` the turn `θ` has a reading at least `avoid k`. -/
def Big (k : ℝ) (b : Steps) (θ : ℝ) (J : Set ℝ) : Prop := ∀ s : Side, ∀ y ∈ s.ray, y ∈ J → y ∉ b.changes → avoid k ≤ b.reading k θ s y

/-- The points over the changes. -/
theorem fin_over (h : Geo f q) (b : Steps) :
    {x : ℝ | (∃ s : Side, x ∈ s.ray) ∧ ∃ y ∈ (b.changes : Set ℝ), f (realPt x) = realPt y ∧ realPt y ∉ q.trace}.Finite := h.finite_vis b.changes.finite_toSet

/-- A contact of a strand is off `J`. -/
theorem strand_miss (hk : 0 < k) (hb : b.valid) (hJ : IsOpen J) (hB : Big k b i.θ J) (h : Fit k b u f q w l) (hi : i ∈ u) {a : Stage}
    (hg : StrandOK k (turnW k w (i.θ - l)) a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) (hx : x ∈ s.ray) (he : a.η t = (x : ℂ))
    (e : f (realPt x) = realPt y) : y ∉ J := by
  intro hyJ
  have hq := h.exp_strand hk hi hg ht hx he
  rw [e] at hq
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne bot_le fun h0 => ray_ne hx ?_
    have h1 : a.η 0 = 0 := hg.reg.gen.1.1
    have h2 : a.η t = 0 := by rw [← h1]; exact congrArg a.η h0.symm
    rw [he] at h2
    exact_mod_cast h2
  obtain ⟨h1, h2⟩ := hg.visit t ht0 ht s x hx he
  have hv := turnW_ordered (k := k) h.ord (i.θ - l)
  have hm : x ∉ (turnW k w (i.θ - l)).marks := fun hm => h1 (site_of_mark hv hx hm)
  obtain ⟨-, x', hx', hlt, hn, h3, h4⟩ := exists_near hx (fin_over h.geo b) ((heights_near k _ hm).and
    (((real_tendsto h.geo e).eventually (hJ.mem_nhds hyJ)).and ((N7_1H.finite_marks w).isClosed.isOpen_compl.mem_nhds (by rwa [turnW_marks] at hm))))
  obtain ⟨y', h5, h6, h7⟩ := h.geo.mono s x hx x' hlt y e hq
  have h8 : y' ∈ J := by have := h4.1; rw [h5] at this; exact this
  have h9 : y' ∉ b.changes := fun hc => hn ⟨⟨s, hx'⟩, y', hc, h5, h6⟩
  have hy : y ∈ s.ray := by
    rcases h.geo.bd s x hx with h10 | ⟨z, hz, h10⟩
    · rw [e] at h10; exact absurd h10 hq
    · rw [e] at h10; rwa [realPt_inj h10]
  have h10 := hB s y' (lt_trans (show 0 < s.sign * y from hy) h7) h8 h9
  rw [← cum_read hk hb h hx' h4.2 h5 h6 h9, cum_heights hk hv hx' (by rw [turnW_marks]; exact h4.2), h3, ← cum_heights hk hv hx hm] at h10
  exact absurd h2 (not_lt.2 h10)

/-- A point of a dead side, up to the first site, is off `J`. -/
theorem dead_miss (hk : 0 < k) (hb : b.valid) (hJ : IsOpen J) (hB : Big k b i.θ J) (h : Fit k b u f q w l) (hi : i ∈ u)
    (hcum : (turnW k w (i.θ - l)).cum s 0 ≤ -2) (hx : x ∈ s.ray) (hfree : ∀ z ∈ (turnW k w (i.θ - l)).sites s, z ∈ s.ray → s.sign * x ≤ s.sign * z)
    (e : f (realPt x) = realPt y) : y ∉ J := by
  intro hyJ
  have hv := turnW_ordered (k := k) h.ord (i.θ - l)
  obtain ⟨⟨x', hx', hlt, hn, h4⟩, -⟩ := exists_near hx ((fin_over h.geo b).union (N7_1H.finite_marks w)) ((real_tendsto h.geo e).eventually (hJ.mem_nhds hyJ))
  rw [mem_union, not_or] at hn
  have hq' := h.exp_walk hk hi hcum hx' fun z hz hz' => hlt.le.trans (hfree z hz hz')
  rcases h.geo.bd s x' hx' with h5 | ⟨y', hy', h5⟩
  · exact hq' h5
  rw [h5] at hq' h4
  have h9 : y' ∉ b.changes := fun hc => hn.1 ⟨⟨s, hx'⟩, y', hc, h5, hq'⟩
  have h10 := hB s y' hy' h4 h9
  rw [← cum_read hk hb h hx' hn.2 h5 hq' h9, cum_first hv hx' fun z hz hz' => hlt.trans_le (hfree z hz hz')] at h10
  unfold avoid at h10
  linarith

/-- **The run at the tip does not touch `J`.** -/
theorem run_miss (hk : flowing k) (hb : b.valid) (hJ : IsOpen J) (hB : Big k b i.θ J)
    (h : Fit k b [i] c.state.chart c.state.past c.state.w c.state.last) (hP : Path k (c.stepMean k) [i] c.state.h) (n : ℕ) :
    ∀ x : ℝ, x ≠ 0 → realPt x ∈ (runOf k [i] c n).state.past.trace → c.state.chart (realPt x) ∉ realPt '' J := by
  have hii : i ∈ [i] := List.mem_singleton_self i
  induction n with
  | zero =>
    intro x hx hm
    have h1 : realPt x ∈ (Curve.const (realPt 0)).trace := hm
    rw [DefectA06.trace_const, mem_singleton_iff] at h1
    exact absurd (realPt_inj h1) hx
  | succ n ih =>
    have hst := hP.st n
    have hla := hP.launch n
    have ho := (run_off hk h hP n).2
    rw [show runOf k [i] c (n + 1) = (runOf k [i] c n).step k [i] from atStage_succ n]
    change St k (c.stepMean k) [i] (runOf k [i] c n) at hst
    change N42_1Fin.Launch k [i] (runOf k [i] c n) at hla
    have hu : ∀ i' ∈ [i], ∀ j ∈ [i], |i'.θ - j.θ| ≤ π := fun i' hi j hj => by
      rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj, sub_self, abs_zero]; exact Real.pi_pos.le
    set a := runOf k [i] c n with ha
    by_cases he : a.ended [i]
    · rw [step_ended he]; exact ih
    obtain ⟨hd, j, hj, hidx⟩ := exists_turn he
    obtain rfl := List.mem_singleton.1 hj
    obtain ⟨hfit, -⟩ := hst.live hd
    obtain ⟨q, hq, hF⟩ := ho hd
    by_cases hr : a.state.runs k j.θ
    · rw [step_flow he hidx hr]
      have hs := (hla j hidx hr).ok
      have hle : ftime a k j ≤ (a.state.strand k j.θ).life := min_le_right _ _
      rcases lt_or_eq_of_le (le_top : ftime a k j ≤ ⊤) with ht | ht
      · rw [flow_fin ht]
        have ht' : ((ftime a k j).toNNReal : ℝ≥0∞) ≤ (a.state.strand k j.θ).life := by
          rwa [ENNReal.coe_toNNReal ht.ne]
        have h1 := (flow_fit hk hu hfit hii hs ht').2
        intro x hx hm
        refine new_real hfit.geo (hs.reg.pieceAll hk (turnW_ordered hfit.ord _) hs.pos ht').geo.sub ih (fun s y hy hm' => ?_) hx (h1 ▸ hm)
        obtain ⟨r, hr', he'⟩ := segment_pt hs.reg _ hm'
        rintro ⟨z, hz, e⟩
        exact strand_miss hk.1 hb hJ hB hF hii hs ((ENNReal.coe_le_coe.2 hr').trans ht') hy (OnePoint.coe_injective he').symm e.symm hz
      · rw [flow_top ht]
        have hl : (a.state.strand k j.θ).life = ⊤ := top_le_iff.1 (ht ▸ hle)
        have h1 := (flow_path hk hfit hii hs hl).2.2
        intro x hx hm
        refine new_real hfit.geo (N4_1.trace_path_subset hs.reg.gen) ih (fun s y hy hm' => ?_) hx (h1 ▸ hm)
        rcases path_pt hs.reg.gen hl hm' with h6 | ⟨r, h6⟩
        · exact absurd h6 (realPt_ne_pole y)
        · rintro ⟨z, hz, e⟩
          exact strand_miss hk.1 hb hJ hB hF hii hs (t := r) (by rw [hl]; exact le_top) hy (OnePoint.coe_injective h6).symm e.symm hz
    · rw [step_walk he hidx hr]
      have hn : ¬ (a.state.turn k j.θ).ready := fun h => hr ⟨hd, h⟩
      have hcum := wside_dead (turnW_ordered hfit.ord _) hn
      rcases lt_or_eq_of_le (le_top : wtime a k j ≤ ⊤) with ht | ht
      · rw [walk_fin ht]
        have hfree := fun x hx hx' => wend_free (c := a) (k := k) (i := j) (x := x) hx hx'
        have h1 := (walk_fit hk hu hfit hii hcum wend_nonneg hfree).2
        intro x hx hm
        refine new_real hfit.geo (piece_walk hk (turnW_ordered hfit.ord _) wend_nonneg hcum hfree).geo.sub ih (fun s y hy hm' => ?_) hx (h1 ▸ hm)
        rw [mem_linePiece wend_nonneg] at hm'
        have hs : y ∈ (wside a k j).ray := lt_of_le_of_ne hm'.1 fun h0 =>
          ray_ne hy ((mul_eq_zero.1 h0.symm).resolve_left (N7_3Fin.sign_ne _))
        rintro ⟨z, hz, e⟩
        exact dead_miss hk.1 hb hJ hB hF hii hcum hs (fun z hz hz' => hm'.2.trans (hfree z hz hz')) e.symm hz
      · rw [walk_top ht]
        have hfree : ∀ x ∈ (a.state.turn k j.θ).sites (wside a k j), x ∉ (wside a k j).ray := fun x hx hx' =>
          absurd (ht ▸ wtime_le hx hx') (not_le.2 ENNReal.ofReal_lt_top)
        have h1 := (walk_ray hk hfit hii hcum hfree).2.2
        intro x hx hm
        refine new_real hfit.geo ?_ ih (fun s y hy hm' => ?_) hx (h1 ▸ hm)
        · rw [alongRay_trace]
          rintro _ (rfl | ⟨x, -, rfl⟩)
          · exact N1_1.pole_mem_closure_half
          · exact N7_3Fin.realPt_mem x
        · rw [alongRay_trace] at hm'
          rcases hm' with hm' | ⟨x', hm', he'⟩
          · exact absurd hm' (realPt_ne_pole y)
          · obtain rfl := realPt_inj he'
            have hs : x' ∈ (wside a k j).ray := lt_of_le_of_ne hm' fun h0 =>
              ray_ne hy ((mul_eq_zero.1 h0.symm).resolve_left (N7_3Fin.sign_ne _))
            rintro ⟨z, hz, e⟩
            exact dead_miss hk.1 hb hJ hB hF hii hcum hs (fun z hz hz' => absurd hz' (hfree z hz)) e.symm hz

end Mis

end IGBlueprint.Lib.N72_7Fin.Fot
