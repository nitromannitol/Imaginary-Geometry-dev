import IGBlueprint.Lib.N72_7FinKsiThn

/-!
# Node 72.7, `SideP`: the run from a tip contains no segment of a line on which it is alive

The induction over the stages, for `Ksi.Thin`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ksi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N7_3Fin

variable {k : ℝ} {b : Steps} {i : BoundaryTurn} {c : Outward} {J : Set ℝ}

/-- One point contains no segment. -/
theorem thin_one (z : Sph) : Thin J {z} := fun p r hpr _ hs =>
  hpr.ne (realPt_inj ((hs ⟨p, ⟨le_rfl, hpr.le⟩, rfl⟩ : realPt p = z).trans (hs ⟨r, ⟨hpr.le, le_rfl⟩, rfl⟩ : realPt r = z).symm))

/-- **The run at the tip contains no segment of `J`.** -/
theorem run_thin (hk : flowing k) (hb : b.valid) (hJ : IsOpen J) (hB : Low k b i.θ J)
    (h : Fit k b [i] c.state.chart c.state.past c.state.w c.state.last) (hP : Path k (c.stepMean k) [i] c.state.h) (n : ℕ) :
    Thin J (c.state.chart '' (runOf k [i] c n).state.past.trace) := by
  have hii : i ∈ [i] := List.mem_singleton_self i
  induction n with
  | zero =>
    have h1 : (runOf k [i] c 0).state.past.trace = {realPt 0} := DefectA06.trace_const _
    rw [h1, image_singleton]
    exact thin_one _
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
    have hcl : IsClosed (c.state.chart '' a.state.past.trace) :=
      ((N9_8.isClosed_trace _).isCompact.image_of_continuousOn (h.geo.cont.mono hfit.geo.sub)).isClosed
    -- the new piece, seen through both charts
    have key : ∀ P Y : Set Sph, Y = a.state.past.trace ∪ a.state.chart '' P →
        (∀ p r : ℝ, p < r → Icc p r ⊆ J → ¬ realPt '' Icc p r ⊆ (c.state.chart ∘ a.state.chart) '' P) → Thin J (c.state.chart '' Y) := fun P Y hY hP' => by
      rw [hY, image_union, ← image_comp]
      exact thin_union hcl ih fun p r hpr hJ' _ => hP' p r hpr hJ'
    by_cases hr : a.state.runs k j.θ
    · rw [step_flow he hidx hr]
      have hs := (hla j hidx hr).ok
      have hle : ftime a k j ≤ (a.state.strand k j.θ).life := min_le_right _ _
      rcases lt_or_eq_of_le (le_top : ftime a k j ≤ ⊤) with ht | ht
      · rw [flow_fin ht]
        have ht' : ((ftime a k j).toNNReal : ℝ≥0∞) ≤ (a.state.strand k j.θ).life := by
          rwa [ENNReal.coe_toNNReal ht.ne]
        refine key _ _ (flow_fit hk hu hfit hii hs ht').2 fun p r hpr _ hsub => strand_thin hk.1 hF hii hs ht' p r hpr (subset_univ _) (hsub.trans (image_mono ?_))
        intro z hz
        obtain ⟨t, ht1, e⟩ := segment_pt hs.reg _ hz
        exact ⟨t, ⟨zero_le, ht1⟩, e.symm⟩
      · rw [flow_top ht]
        have hl : (a.state.strand k j.θ).life = ⊤ := top_le_iff.1 (ht ▸ hle)
        exact key _ _ (flow_path hk hfit hii hs hl).2.2 fun p r hpr _ hsub => path_thin hk.1 hF hii hs hl p r hpr (subset_univ _) hsub
    · rw [step_walk he hidx hr]
      have hn : ¬ (a.state.turn k j.θ).ready := fun h => hr ⟨hd, h⟩
      have hcum := wside_dead (turnW_ordered hfit.ord _) hn
      -- a segment has two points which are not the image of the tip
      have two : ∀ P : Set Sph, (∀ x y : ℝ, realPt x ∈ P → x ≠ 0 → (c.state.chart ∘ a.state.chart) (realPt x) = realPt y → y ∉ J) → (∀ z ∈ P, z = pole ∨ ∃ x : ℝ, z = realPt x) →
          ∀ p r : ℝ, p < r → Icc p r ⊆ J → ¬ realPt '' Icc p r ⊆ (c.state.chart ∘ a.state.chart) '' P := fun P h1 h2 p r hpr hJ' hsub => by
        have h3 : ∀ y ∈ Icc p r, realPt y = (c.state.chart ∘ a.state.chart) (realPt 0) := fun y hy => by
          obtain ⟨z, hz, e⟩ := hsub ⟨y, hy, rfl⟩
          rcases h2 z hz with h4 | ⟨x, rfl⟩
          · rw [h4, hF.geo.inf] at e; exact absurd e.symm (realPt_ne_pole y)
          · by_cases hx : x = 0
            · rw [← e, hx]
            · exact absurd (hJ' hy) (h1 x y hz hx e)
        exact hpr.ne (realPt_inj ((h3 p ⟨le_rfl, hpr.le⟩).trans (h3 r ⟨hpr.le, le_rfl⟩).symm))
      rcases lt_or_eq_of_le (le_top : wtime a k j ≤ ⊤) with ht | ht
      · rw [walk_fin ht]
        have hfree := fun x hx hx' => wend_free (c := a) (k := k) (i := j) (x := x) hx hx'
        refine key _ _ (walk_fit hk hu hfit hii hcum wend_nonneg hfree).2 (two _ (fun x y hx hx0 e => ?_) fun z hz => ?_)
        · rw [mem_linePiece wend_nonneg] at hx
          have hs : x ∈ (wside a k j).ray := lt_of_le_of_ne hx.1 fun h0 => hx0 ((mul_eq_zero.1 h0.symm).resolve_left (N7_3Fin.sign_ne _))
          exact dead_off hk.1 hb hJ hB hF hii hcum hs (fun z hz hz' => hx.2.trans (hfree z hz hz')) e
        · rw [linePiece_trace wend_nonneg] at hz
          obtain ⟨x, -, rfl⟩ := hz
          exact Or.inr ⟨x, rfl⟩
      · rw [walk_top ht]
        have hfree : ∀ x ∈ (a.state.turn k j.θ).sites (wside a k j), x ∉ (wside a k j).ray := fun x hx hx' =>
          absurd (ht ▸ wtime_le hx hx') (not_le.2 ENNReal.ofReal_lt_top)
        refine key _ _ (walk_ray hk hfit hii hcum hfree).2.2 (two _ (fun x y hx hx0 e => ?_) fun z hz => ?_)
        · rw [alongRay_trace] at hx
          rcases hx with hx | ⟨x', hx, he'⟩
          · exact absurd hx (realPt_ne_pole x)
          · obtain rfl := realPt_inj he'
            have hs : x' ∈ (wside a k j).ray := lt_of_le_of_ne hx fun h0 => hx0 ((mul_eq_zero.1 h0.symm).resolve_left (N7_3Fin.sign_ne _))
            exact dead_off hk.1 hb hJ hB hF hii hcum hs (fun z hz hz' => absurd hz' (hfree z hz)) e
        · rw [alongRay_trace] at hz
          rcases hz with hz | ⟨x, -, rfl⟩
          · exact Or.inl hz
          · exact Or.inr ⟨x, rfl⟩

end IGBlueprint.Lib.N72_7Fin.Ksi
