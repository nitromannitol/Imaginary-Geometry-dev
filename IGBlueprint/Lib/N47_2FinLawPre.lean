import IGBlueprint.Lib.N47_2FinLawPin
import IGBlueprint.Lib.N47_2FinLawPair
import IGBlueprint.Lib.N15_1Same

/-!
# Node 47.2, step `LawStep`: the prefixes of the walks

`simple_closed`: the pieces of the walks are simple. `ae_seg`: each prefix of a walk is an initial piece of the walk. `far_of`: the inverse
of a normalized chart is `Far`. `ae_match`: **at a point of the walk which matches a prefix chart the secants of a component chart have the
argument along the walk.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2FinLaw

open InteractingSLE InteractingSLE.Wire InteractingSLE.Theorem14
open WalkLaw GW3Between LocalSets WalkMean WalkBdry GW3Joint
open WalkIntClosed WalkIntCanon

/-- The pieces of the walks are simple (the inputs of 15.1). -/
theorem simple_closed : GW1Z.GW1PieceSimpleStatement.{0} := by
  have h12 : Exist.Theorem12Statement.{0} := InteractingSLE.Wire.T14Asm7.h12
  have h13 : Exist.Theorem13Statement.{0} := InteractingSLE.Wire.T14Asm7.h13
  have hBR4a := BR4aIn.br4aStatement_of_thm12_thm13 h12 h13 h12 h13
  have hD := Supp8.GB6LMean.gb6HullDetStatement_of_thm12_thm13 h12 h13
  have h12p := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12 h13
  have hBW1 := BW1LMean.bw1Statement_of_thm12_thm13 h12p h12 h13 h13
    (Restart.canonicalDriverCodeStatement_of_param h12p h13)
  have hGB6 := gb6RestartStatement_of_hullDet_now h12 h13 hD
  have hClock := GW1Laws.walkLaunchClockStatement_of_paths hGB6 h12p h13 h13
    (BW1Det.terminalPathStatement_of_bw1_graph hBW1 h12p h13 h13)
    (GW1Det.retargetPathStatement hBR4a h12p h13 h13)
  exact GW1Z.gw1PieceSimpleStatement_of_walkClock hGB6 h13 h13 hClock

variable {κ : ℝ} {b : ℝ → ℝ} {jumps : Finset ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}
  {W' : ℝ≥0 → Ω → ℝ} {ζ' : Ω → ℝ≥0∞} {E : ExplSpec → ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞}

/-- The walk of a side of the first paper. -/
def rn (κ : ℝ) (b : ℝ → ℝ) (jumps : Finset ℝ) (E : ExplSpec → ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞) (right : Bool) (ω : Ω) : ExplState :=
  ExplState.run κ b jumps (GW1Z.walkSpec b jumps right) (fun j => E (GW1Z.walkSpec b jumps right) j ω) (GW1Z.walkSpec b jumps right).2.2.length

/-- The points of the walk of a side. -/
def ph (κ : ℝ) (b : ℝ → ℝ) (jumps : Finset ℝ) (E : ExplSpec → ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞) (right : Bool) (ω : Ω) : Set ℂ :=
  ExplState.physSet κ b jumps (GW1Z.walkSpec b jumps right) (fun j => E (GW1Z.walkSpec b jumps right) j ω)

omit mΩ [StandardBorelSpace Ω] in
/-- The points of the open half-plane belong to the pieces. -/
theorem mem_wset {right : Bool} {ω : Ω} {z : ℂ} (hz : z ∈ ph κ b jumps E right ω) (hi : 0 < z.im) : z ∈ wsetOf (rn κ b jumps E right ω) := by
  rw [ph, physSet_eq_physOf] at hz
  refine ⟨?_, hi⟩
  rcases hz with (h1 | h1) | h1
  · rw [mem_singleton_iff.1 h1] at hi; simp at hi
  · exact h1
  · obtain ⟨A, -, a, -, rfl⟩ := mem_iUnion₂.1 h1
    simp at hi

/-- **The prefixes of the walks are initial pieces.** -/
theorem ae_seg (S : Setting κ b jumps P h W' ζ' E) : ∀ᵐ ω ∂P, ∀ right : Bool, ∀ α : ℝ≥0 → ℂ, Supp9B.IsProperCurve α → α 0 = 0 →
    range α = ph κ b jumps E right ω → ∀ R : ClosedPrefix (rn κ b jumps E right ω), ∃ a : ℝ≥0, R.raw = (α '' Icc 0 a) ∩ H := by
  have hps := WalkNorm.ae_walkPiecesSimple simple_closed S.pos S.lt S.pc S.gff S.flow S.life S.hist S.reg S.drv
  have hpf : ∀ᵐ ω ∂P, WalkInf.WalkPairPathFacts κ b jumps E ω := by
    filter_upwards [walk_facts.1 κ S.pos S.lt b jumps S.pc P h S.gff W' ζ' S.flow S.life E S.hist S.reg,
      walk_facts.2.1 κ S.pos S.lt b jumps S.pc P h S.gff W' ζ' S.flow S.life E S.hist S.reg,
      N15_1.contactOrder_closed κ S.pos S.lt b jumps S.pc P h S.gff W' ζ' S.flow S.life E S.hist S.reg] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  exact ae_all_iff.2 fun right => WalkIntRunChron.ae_closed_raw_initial_segments thm13 thm13 κ S.pos S.lt b jumps S.pc P h S.gff W' ζ'
    S.flow S.life E S.hist S.reg S.drv hpf hps right

/-- **The inverse of a normalized chart.** -/
theorem far_of {c : InteractingSLE.Chart} (hc : IsNormalized c) : Far c.2.1 fun z => -c.2.2 (c.2.1 z) := by
  obtain ⟨hd, hm, he⟩ := hc.conformal
  obtain ⟨L, hL, hlift⟩ := hc.derivLift
  have hdom : ∀ w ∈ H, c.2.1 w ∈ (c.dom : Set ℂ) := fun w hw => hc.conformal.inv_mem_dom hw
  have hco : ContinuousOn (fun z => c.2.2 (c.2.1 z)) H := by
    have h1 : ContinuousOn (fun z => (L (c.2.1 z)).im) H :=
      Complex.continuous_im.comp_continuousOn (hL.1.continuousOn.comp hd.continuousOn hdom)
    exact h1.congr fun z hz => hlift _ (hdom z hz)
  refine ⟨hd, hc.conformal.injOn, hm, ⟨hco.neg, fun w hw => ?_⟩, ?_, ?_⟩
  · have hw' := hdom w hw
    have d1 : HasDerivAt c.2.1 (deriv c.2.1 w) w := (hd.differentiableAt (isOpen_H.mem_nhds hw)).hasDerivAt
    have d2 : HasDerivAt c.1 (deriv c.1 (c.2.1 w)) (c.2.1 w) :=
      (hc.conformal.differentiableOn_fwd.differentiableAt (c.dom.isOpen.mem_nhds hw')).hasDerivAt
    have d3 := d2.comp w d1
    have d4 : HasDerivAt (c.1 ∘ c.2.1) 1 w := (hasDerivAt_id w).congr_of_eventuallyEq (by
      filter_upwards [isOpen_H.mem_nhds hw] with v hv using he v hv)
    have e1 := d3.unique d4
    have e2 : ArgOf (c.2.2 (c.2.1 w)) (deriv c.1 (c.2.1 w)) := by
      rw [hlift _ hw']; exact N27_1Fin.argOf_im (hL.2 _ hw')
    have e3 := argInv e2
    rwa [show (deriv c.1 (c.2.1 w))⁻¹ = deriv c.2.1 w from inv_eq_of_mul_eq_one_right e1] at e3
  · exact hc.inverse_bound
  · have h1 : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) atTop highHalfPlane := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
      · refine tendsto_id.congr fun t => ?_
        simp
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using mem_mulI ht
    simpa using (hc.lift_limit.comp h1).neg

/-- The parameter of the walk on the half-line. -/
theorem proper_of {W : ℝ → ℂ} (hW : Path01 W) (hinf : Tendsto W (𝓝[<] (1 : ℝ)) (cobounded ℂ)) :
    Supp9B.IsProperCurve (fun t : ℝ≥0 => W (t / (1 + t))) ∧ range (fun t : ℝ≥0 => W (t / (1 + t))) = W '' Ico 0 1 ∧
      ∀ r ∈ Ico (0 : ℝ) 1, ∃ t : ℝ≥0, (t : ℝ) / (1 + t) = r := by
  have hm : ∀ t : ℝ≥0, (t : ℝ) / (1 + t) ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hc : Continuous fun t : ℝ≥0 => (t : ℝ) / (1 + t) :=
    NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe) fun t => by positivity
  have hs : ∀ r ∈ Ico (0 : ℝ) 1, ∃ t : ℝ≥0, (t : ℝ) / (1 + t) = r := fun r hr => by
    have h1 : 0 < 1 - r := by linarith [hr.2]
    refine ⟨⟨r / (1 - r), div_nonneg hr.1 h1.le⟩, ?_⟩
    show r / (1 - r) / (1 + r / (1 - r)) = r
    field_simp
    ring
  refine ⟨⟨hW.cont.comp_continuous hc hm, fun s t he => ?_, fun t => hW.up _ (hm t), ?_⟩, ?_, hs⟩
  · have h1 := hW.inj (hm s) (hm t) he
    have h2 : (s : ℝ) * (1 + t) = t * (1 + s) := (div_eq_div_iff (by positivity) (by positivity)).1 h1
    exact NNReal.coe_injective (by linarith)
  · refine tendsto_norm_cobounded_atTop.comp (hinf.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (hm t).2⟩))
    have h1 : Tendsto (fun t : ℝ≥0 => 1 - (1 + (t : ℝ))⁻¹) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 (NNReal.tendsto_coe_atTop.2 tendsto_id)))
    rw [sub_zero] at h1
    refine h1.congr fun t => ?_
    have : (1 : ℝ) + t ≠ 0 := by positivity
    field_simp
    ring
  · ext z
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, hm t, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨t, ht⟩ := hs r hr
      exact ⟨t, by show W _ = _; rw [ht]⟩

/-- **The secants of a component chart at a point which matches a prefix chart.** -/
theorem ae_match (S : Setting κ b jumps P h W' ζ' E) : ∀ᵐ ω ∂P, ∀ right : Bool, ∀ W : ℝ → ℂ, Path01 W → W 0 = 0 →
    Tendsto W (𝓝[<] (1 : ℝ)) (cobounded ℂ) → W '' Ico 0 1 = ph κ b jumps E right ω →
    ∀ (s' : ExplState) (c : InteractingSLE.Chart) (x : ℝ), IsPieceMatch (rn κ b jumps E right ω) s' right c x →
    c.IsConformal → (∀ z ∈ H, ∀ s ∈ Ico (0 : ℝ) 1, W s ≠ c.2.1 z) → ∀ T, Sec c.2.1 (fun z => -c.2.2 (c.2.1 z)) T →
    ∀ r ∈ Ico (0 : ℝ) 1, Tendsto c.2.1 (𝓝[H] (x : ℂ)) (𝓝 (W r)) → 0 < (W r).im → ∀ w ∈ H,
      Tendsto (fun z => T (z, w) + ar0 (w - x) - br W r (c.2.1 w)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hprg : ∀ right : Bool, IsBoundaryContinuedProgram (GW1Z.walkSpec b jumps right).2.2 := fun right => by
    cases right
    · exact GW1X.isBoundaryContinuedProgram_walkL b jumps
    · exact GW1X.isBoundaryContinuedProgram_walkR b jumps
  have hP : ∀ᵐ ω ∂P, ∀ right k c θ', (ExplState.run κ b jumps (GW1Z.walkSpec b jumps right) (fun j => E (GW1Z.walkSpec b jumps right) j ω)
      (k + 1)).2.2.2.1 k = some (c, θ') → GW1P.PieceRegular (E (GW1Z.walkSpec b jumps right) k ω).1
        (min (Exist.StagedLaw.instrTime (GW1Z.walkSpec b jumps right) k) (E (GW1Z.walkSpec b jumps right) k ω).2) :=
    ae_all_iff.2 fun right => (S.reg _ (hprg right)).ae_pieceRegular
  filter_upwards [ae_seg S, hP] with ω hseg hP right W hW hW0 hinf hWr s' c x hmatch hc hoff T hT r hr hfr hri w hw
  obtain ⟨pre, post, pc, τ, y, p, ρ, m1, m2, -, m4, -, hρ, m6, -, m8, m9, m10⟩ := hmatch
  obtain ⟨α1, α2, α3⟩ := proper_of hW hinf
  obtain ⟨R, rfl, rfl, rfl, hRt⟩ := exists_closedPrefix _ right (fun j => E (GW1Z.walkSpec b jumps right) j ω) (hP right)
    (fun k => S.drv _ k ω) m1 (τ := ((τ : ℝ≥0))) m2.le
  obtain ⟨a, ha'⟩ := hseg right _ α1 (by simpa using hW0) (α2.trans hWr) R
  have ha : R.raw = ((fun t : ℝ≥0 => W (t / (1 + t))) '' Icc 0 a) ∩ H := ha'
  have hd := WalkIntBridge.prefixChart_disjoint_prefixSet _ right (fun j => E (GW1Z.walkSpec b jumps right) j ω) (hP right)
    (fun k => S.drv _ k ω) m1 m2
  have hraw : R.raw = prefixSet R.pre R.piece (τ : ℝ≥0) := by rw [ClosedPrefix.raw, hRt]
  have hN := R.normalized
  rw [hRt] at hN
  have hF := far_of hN
  set G := prefixChart R.piece (τ : ℝ≥0) with hG
  have := nebot_real x
  -- the point
  have hpW : p = W r := by
    have h1 : Tendsto (fun w => G.2.1 (G.1 (c.2.1 w))) (𝓝[H] (x : ℂ)) (𝓝 p) :=
      m4.comp (tendsto_nhdsWithin_iff.2 ⟨m8, m9.mono fun w hw => hw.1⟩)
    exact tendsto_nhds_unique (h1.congr' (m9.mono fun w hw => hw.2)) hfr
  have hWr' : W r ∈ wsetOf (rn κ b jumps E right ω) := by
    have h1 : W r ∈ ph κ b jumps E right ω := hWr ▸ mem_image_of_mem _ hr
    exact mem_wset h1 hri
  obtain ⟨tr, htr⟩ := α3 r hr
  have hain : tr ≤ a := by
    have h1 : W r ∈ R.raw := by
      rw [hraw]; exact m6 ⟨hWr', by rw [hpW]; exact mem_ball_self hρ⟩
    rw [ha] at h1
    obtain ⟨⟨t, ht, he⟩, -⟩ := h1
    have h2 : t = tr := α1.2.1 (he.trans (by show W r = W _; rw [htr]))
    exact h2 ▸ ht.2
  have hGoff : ∀ z ∈ H, ∀ s ∈ Icc 0 r, W s ≠ G.2.1 z := fun z hz s hs he => by
    have hs1 : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_lt hr.2⟩
    obtain ⟨ts, hts⟩ := α3 s hs1
    have h1 : ts ≤ tr := by
      have h2 := hs.2
      rw [← hts, ← htr, div_le_div_iff₀ (by positivity) (by positivity)] at h2
      exact_mod_cast (show (ts : ℝ) ≤ tr by nlinarith)
    have h2 : W s ∈ R.raw := by
      rw [ha]
      exact ⟨⟨ts, ⟨zero_le, h1.trans hain⟩, by show W _ = _; rw [hts]⟩, he ▸ hF.up hz⟩
    exact disjoint_left.1 hd (hN.conformal.inv_mem_dom hz) (by rw [← he, ← hraw]; exact h2)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 m9)
  have hmem : ∀ z ∈ H ∩ ball (x : ℂ) δ, G.1 (c.2.1 z) ∈ H ∧ G.2.1 (G.1 (c.2.1 z)) = c.2.1 z := fun z hz => hball z hz.2 hz.1
  refine match_turn (m := fun z => G.1 (c.2.1 z)) (y := y) hF hr.1 (hW.seg hr.2) hW.zero hGoff (hpW ▸ m4) hc.1 hT
    (fun z hz => (show 0 < (c.2.1 z).im from hc.2.1 hz).le) (fun z hz s hs => hoff z hz s ⟨hs.1, hs.2.trans_lt hr.2⟩) hδ ?_ hmem m8 ?_ hw
  · refine hN.conformal.differentiableOn_fwd.comp (hc.1.mono inter_subset_left) fun z hz => ?_
    have h1 := hN.conformal.inv_mem_dom (hmem z hz).1
    rwa [(hmem z hz).2] at h1
  · refine m10.congr' ?_
    filter_upwards [m9] with z hz
    rw [hz.2]; ring

end IGBlueprint.Lib.N47_2FinLaw
