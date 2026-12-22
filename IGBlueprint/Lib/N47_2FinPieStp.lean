import IGBlueprint.Lib.N47_2FinPieTip
import IGBlueprint.Lib.N47_2FinSliRun
import IGBlueprint.Lib.N40_1FinTrace

/-!
# Node 47.2, `PieceStep`: one step of a walk

`fol_step`: if the past of a walk is followed by the curves `R j`, and the strand of the next step has its interior pieces among them,
then the past after the step is followed. The tips of the walk are real or the pole (`tip_step`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Pie

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N43_4Fin (mem0 mem1)

local notation "𝕀" => unitInterval

variable {ι : Type} {A : Set Sph} {γ : ℝ → Sph} {R : ι → Curve} {k : ℝ} {b : Steps} {u : BoundaryPlan} {c : Outward}
  {f : SphereMap} {q : Curve} {i : BoundaryTurn} {a : Stage}

/-- A curve off `A`. -/
theorem fol_off (h : ∀ t ∈ 𝕀, γ t ∉ A) : Fol A γ R := fun r _ _ h1 h2 h3 h4 h5 =>
  absurd (h5 ⟨r, ⟨le_rfl, (h2.trans h3).le⟩, rfl⟩) (h r ⟨h1.le, (h2.trans (h3.trans h4)).le⟩)

/-- A visible real point does not go to the half-plane. -/
theorem real_off (hg : Geo f q) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hn : f (realPt x) ∉ q.trace) : f (realPt x) ∉ half := by
  rcases hg.bd s x hx with h | ⟨y, -, h⟩
  · exact absurd h hn
  · rw [h]; exact realPt_not_half y

/-- The points of a good strand which go to the half-plane are interior. -/
theorem strand_in (hk : 0 < k) (h : Fit k b u f q c.state.w c.state.last) (hi : i ∈ u)
    (hg : StrandOK k (turnW k c.state.w (i.θ - c.state.last)) a) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life)
    (hin : f (pt (a.η t)) ∈ half) : a.η t ∈ H := by
  by_contra hH
  have h2 : 0 ≤ (a.η t).im := hg.reg.gen.2.1 t ht
  have h3 : (a.η t).im = 0 := le_antisymm (not_lt.1 hH) h2
  have h4 : a.η t = ((a.η t).re : ℂ) := Complex.ext rfl (by rw [h3, Complex.ofReal_im])
  have h5 : (a.η t).re ≠ 0 := fun e => by
    rw [e, Complex.ofReal_zero, ← hg.reg.gen.1.1] at h4
    exact ht0.ne' (hg.reg.inj ht (bot_le : (0 : ℝ≥0∞) ≤ a.life) h4)
  obtain ⟨s, hs⟩ := exists_side h5
  rw [h4] at hin
  exact real_off h.geo hs (h.exp_strand hk hi hg ht hs h4) hin

theorem test_forever (θ : ℝ) (s : Side) (l : WordLog) (a : Stage) : (foreverTurn θ s).test l a = ⊤ := rfl

variable {θ : ℝ} {s : Side}

theorem mem_forever (hidx : [foreverTurn θ s][c.index]? = some i) : i = foreverTurn θ s := by
  have h := List.mem_of_getElem? hidx
  exact List.mem_singleton.1 h

/-- The time of a strand which runs forever is its lifetime. -/
theorem ftime_eq (c : Outward) : ftime c k (foreverTurn θ s) = (c.state.strand k θ).life := min_eq_right le_top

/-- A walk step does not enter the half-plane. -/
theorem walk_off (hk : flowing k) (h : St k b u c) (hd : c.state.done = false) (hi : i ∈ u)
    (hn : ¬ (c.state.turn k i.θ).ready) (h0 : c.state.past.finish ∉ half) {p : Sph}
    (hp : p ∈ (linePiece 0 (wend c k i)).trace ∨ (wtime c k i = ⊤ ∧ p ∈ (alongRay (wside c k i)).trace)) :
    c.state.chart p ∉ half := by
  obtain ⟨hfit, -⟩ := h.live hd
  have hcum := wside_dead (turnW_ordered hfit.ord _) hn
  have key : ∀ x : ℝ, 0 ≤ (wside c k i).sign * x →
      (∀ z ∈ (turnW k c.state.w (i.θ - c.state.last)).sites (wside c k i), z ∈ (wside c k i).ray →
        (wside c k i).sign * x ≤ (wside c k i).sign * z) → c.state.chart (realPt x) ∉ half := fun x hx hf => by
    rcases hx.eq_or_lt with h1 | h1
    · have h2 : x = 0 := (mul_eq_zero.1 h1.symm).resolve_left (N7_3Fin.sign_ne _)
      rw [h2, N7_3Fin.realPt_zero, hfit.geo.tip]; exact h0
    · exact real_off hfit.geo h1 (hfit.exp_walk hk.1 hi hcum h1 hf)
  rcases hp with hp | ⟨ht, hp⟩
  · rw [linePiece_trace wend_nonneg] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact key x hx.1 fun z hz hz' => hx.2.trans (wend_free hz hz')
  · rw [alongRay_trace] at hp
    rcases hp with rfl | ⟨x, hx, rfl⟩
    · rw [hfit.geo.inf]; exact pole_not_half
    · exact key x hx fun z hz hz' => absurd (ht ▸ wtime_le hz hz') (not_le.2 ENNReal.ofReal_lt_top)

/-- The image of a strand up to its lifetime. -/
theorem fol_piece (hk : flowing k) (h : St k b u c) (hd : c.state.done = false) (hi : i ∈ u)
    (hg : StrandOK k (c.state.turn k i.θ) (c.state.strand k i.θ)) {codes : ℕ → OpenPath}
    (hpc : (c.state.strand k i.θ).interiorPieces c.state.chart codes) (hR : ∀ i n, ∃ j, codes i n = R j) {F : ℝ → Sph}
    (hF : ContinuousOn F 𝕀) (hFh : F '' 𝕀 ⊆ closure half) {τ : ℝ → ℝ≥0} (hτ : StrictMonoOn τ (Ioo 0 1)) (hτc : ContinuousOn τ (Ioo 0 1))
    (hτl : ∀ s ∈ Ioo (0 : ℝ) 1, (τ s : ℝ≥0∞) < (c.state.strand k i.θ).life)
    (hFτ : ∀ s ∈ Ioo (0 : ℝ) 1, F s = pt ((c.state.strand k i.θ).η (τ s))) :
    Fol half ((Curve.ofFun F).map c.state.chart).run R := by
  obtain ⟨hfit, -⟩ := h.live hd
  rw [map_ofFun hF (hfit.geo.cont.mono hFh)]
  refine fol_ofFun (hfit.geo.cont.comp hF fun x hx => hFh ⟨x, hx, rfl⟩) ?_
  exact fol_strand hg.reg.cont (hg.reg.inj.mono fun t (ht : (t : ℝ≥0∞) < _) => ht.le) hfit.geo.cont hfit.geo.inj hpc hR hτ hτc hτl
    (fun s hs => congrArg c.state.chart (hFτ s hs)) fun t ht0 ht hin => strand_in hk.1 hfit hi hg ht0 ht.le hin

/-- **One step of a walk.** -/
theorem fol_step (hk : flowing k) (h : St k b [foreverTurn θ s] c) (hg : N42_1Fin.Launch k [foreverTurn θ s] c)
    (h0 : c.state.done = false → c.state.past.finish ∉ half)
    (hs : c.state.done = false → (c.state.turn k θ).ready → ∃ codes : ℕ → OpenPath,
      (c.state.strand k θ).interiorPieces c.state.chart codes ∧ ∀ i n, ∃ j, codes i n = R j) (hF : Fol half c.state.past.run R) :
    Fol half (c.step k [foreverTurn θ s]).state.past.run R := by
  by_cases he : c.ended [foreverTurn θ s]
  · rwa [step_ended he]
  obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
  obtain rfl := mem_forever hidx
  obtain ⟨hfit, -⟩ := h.live hd
  by_cases hr : c.state.runs k (foreverTurn θ s).θ
  · rw [step_flow he hidx hr]
    have hs' := (hg _ hidx hr).ok
    obtain ⟨codes, hpc, hR⟩ := hs hd hr.2
    set a := c.state.strand k θ with ha
    have hη : Continuous a.η := hs'.reg.cont
    have hsub : a.path.trace ⊆ closure half := N4_1.trace_path_subset hs'.reg.gen
    rcases lt_or_eq_of_le (le_top : ftime c k (foreverTurn θ s) ≤ ⊤) with ht | ht
    · rw [flow_fin ht]
      rw [ftime_eq] at ht ⊢
      obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, a.life = T := ⟨_, (ENNReal.coe_toNNReal ht.ne).symm⟩
      have hT0 : 0 < T := by have := hs'.pos; rw [show (c.state.strand k (foreverTurn θ s).θ).life = T from hT] at this; exact ENNReal.coe_pos.1 this
      show Fol half (c.state.past.join ((a.segment a.life.toNNReal).map c.state.chart)).run R
      rw [hT, ENNReal.toNNReal_coe]
      have hseg : (a.segment T).trace ⊆ closure half := by
        rintro p hp
        obtain ⟨r, hr, rfl⟩ := segment_pt hs'.reg T hp
        exact N40_1Fin.pt_half hs'.reg ((ENNReal.coe_le_coe.2 hr).trans hT.ge)
      have hFc : ContinuousOn (fun x : ℝ => pt (a.η ((T : ℝ) * x).toNNReal)) 𝕀 :=
        (OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
      have hst : (a.segment T).start = pt 0 := (hs'.reg.pieceAll hk (turnW_ordered hfit.ord _) hs'.pos hT.ge).geo.start
      refine fol_join ?_ (h0 hd) hF ?_
      · rw [(map_facts hseg hfit.geo.cont).1, hst, hfit.geo.tip]
      · refine fol_piece hk h hd hi hs' hpc hR hFc ?_ (τ := fun x => ((T : ℝ) * x).toNNReal) ?_ ?_ ?_ fun _ _ => rfl
        · rw [← N5_2.trace_ofFun hFc]; exact hseg
        · intro x hx y hy hxy
          exact (Real.toNNReal_lt_toNNReal_iff (mul_pos hT0 hy.1)).2 (mul_lt_mul_of_pos_left hxy hT0)
        · exact (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)).continuousOn
        · intro x hx
          show _ < a.life
          rw [hT, ENNReal.coe_lt_coe, Real.toNNReal_lt_iff_lt_coe (mul_pos (NNReal.coe_pos.2 hT0) hx.1).le]
          exact mul_lt_of_lt_one_right hT0 hx.2
    · rw [flow_top ht]
      rw [ftime_eq] at ht
      show Fol half (c.state.past.join (a.path.map c.state.chart)).run R
      have hFc : ContinuousOn a.fromTime 𝕀 := N4_3Start.fromTime_continuousOn hs'.reg.gen
      refine fol_join ?_ (h0 hd) hF ?_
      · rw [(map_facts hsub hfit.geo.cont).1, show a.path.start = pt 0 from (hs'.reg.path_facts hs'.pos ht).1, hfit.geo.tip]
      · refine fol_piece hk h hd hi hs' hpc hR hFc ?_ (τ := fun x => (x / (1 - x)).toNNReal) ?_ ?_ ?_ fun x hx => ?_
        · rw [← N5_2.trace_ofFun hFc]; exact hsub
        · intro x hx y hy hxy
          have h1 : 0 < 1 - x := by linarith [hx.2]
          have h2 : 0 < 1 - y := by linarith [hy.2]
          refine (Real.toNNReal_lt_toNNReal_iff (div_pos hy.1 h2)).2 ((div_lt_div_iff₀ h1 h2).2 ?_)
          nlinarith
        · refine continuous_real_toNNReal.comp_continuousOn (continuousOn_id.div (by fun_prop) fun x hx => ?_)
          have := hx.2
          show 1 - x ≠ 0
          linarith
        · intro x _
          show _ < (c.state.strand k θ).life
          rw [ht]; exact ENNReal.coe_lt_top
        · exact ite_eq_left hx.2
  · rw [step_walk he hidx hr]
    have hn : ¬ (c.state.turn k (foreverTurn θ s).θ).ready := fun h => hr ⟨hd, h⟩
    have key : ∀ X : Curve, X.trace ⊆ closure half → X.start = pt 0 → (∀ p ∈ X.trace, c.state.chart p ∉ half) →
        Fol half (c.state.past.join (X.map c.state.chart)).run R := fun X hX hst hoff => by
      have h3 := map_facts hX hfit.geo.cont
      refine fol_join (by rw [h3.1, hst, hfit.geo.tip]) (h0 hd) hF (fol_off fun t ht hin => ?_)
      have h4 : (X.map c.state.chart).run t ∈ (X.map c.state.chart).trace := ⟨t, ht, rfl⟩
      rw [h3.2.2] at h4
      obtain ⟨p, hp, hp'⟩ := h4
      exact hoff p hp (hp' ▸ hin)
    rcases lt_or_eq_of_le (le_top : wtime c k (foreverTurn θ s) ≤ ⊤) with ht | ht
    · rw [walk_fin ht]
      have hy := wend_nonneg (c := c) (k := k) (i := foreverTurn θ s)
      refine key _ ?_ ?_ fun p hp => walk_off hk h hd hi hn (h0 hd) (Or.inl hp)
      · rw [linePiece_trace hy]; rintro _ ⟨x, -, rfl⟩; exact N6_4Fin.realPt_mem x
      · have hcum := wside_dead (turnW_ordered hfit.ord _) hn
        exact (piece_walk hk (turnW_ordered (k := k) hfit.ord _) hy hcum fun x hx hx' => wend_free hx hx').geo.start
    · rw [walk_top ht]
      refine key _ ?_ (N14_1.alongRay_start _) fun p hp => walk_off hk h hd hi hn (h0 hd) (Or.inr ⟨ht, hp⟩)
      rw [alongRay_trace]
      rintro _ (rfl | ⟨x, -, rfl⟩)
      · exact N1_1.pole_mem_closure_half
      · exact N6_4Fin.realPt_mem x

/-- **The tips of a walk are not in the half-plane.** -/
theorem tip_step (hk : flowing k) (hu : BoundaryPlan.valid [foreverTurn θ s]) (h : St k b [foreverTurn θ s] c) (hg : N42_1Fin.Launch k [foreverTurn θ s] c)
    (h0 : c.state.past.finish ∉ half) : (c.step k [foreverTurn θ s]).state.past.finish ∉ half := by
  have h' := h.step hk hu.2.2 fun i hi hr => (hg i hi hr).ok
  by_cases he : c.ended [foreverTurn θ s]
  · rwa [step_ended he]
  cases hd' : (c.step k [foreverTurn θ s]).state.done with
  | true => rw [h'.dead hd']; exact pole_not_half
  | false =>
    obtain ⟨hfit', -⟩ := h'.live hd'
    rw [← hfit'.geo.tip]
    obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
    obtain rfl := mem_forever hidx
    obtain ⟨hfit, -⟩ := h.live hd
    by_cases hr : c.state.runs k (foreverTurn θ s).θ
    · rw [step_flow he hidx hr] at hd' hfit' ⊢
      have hs' := hg _ hidx hr
      rcases lt_or_eq_of_le (le_top : ftime c k (foreverTurn θ s) ≤ ⊤) with ht | ht
      · rw [flow_fin ht] at hfit' ⊢
        rw [ftime_eq] at ht hfit' ⊢
        obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, (c.state.strand k θ).life = T := ⟨_, (ENNReal.coe_toNNReal ht.ne).symm⟩
        obtain ⟨e, x, hx, hx'⟩ := tip_real hs' (turnW_ordered hfit.ord _) hT
        show (c.state.chart ∘ (c.state.strand k θ).zipChart (c.state.strand k θ).life.toNNReal) (pt 0) ∉ half
        have hT0 : 0 < T := by have := hs'.ok.pos; rw [show (c.state.strand k (foreverTurn θ s).θ).life = T from hT] at this; exact ENNReal.coe_pos.1 this
        have h3 : (c.state.strand k θ).zipChart T (pt 0) = ((c.state.strand k θ).segment T).finish :=
          (hs'.ok.reg.pieceAll hk (turnW_ordered hfit.ord _) hs'.ok.pos hT.ge).geo.tip
        have h4 : ((c.state.strand k θ).segment T).finish = pt ((c.state.strand k θ).η T) := by
          obtain ⟨R', hR', hRu⟩ := hs'.ok.reg.segment_eq T
          rw [show (c.state.strand k θ).segment T = _ from hR', N4_3Rep.finish_ofRaw, hRu]
          rw [Set.Icc.coe_one, mul_one, Real.toNNReal_coe]
          rfl
        rw [hT, ENNReal.toNNReal_coe]
        show c.state.chart ((c.state.strand k θ).zipChart T (pt 0)) ∉ half
        rw [h3, h4, show (c.state.strand k θ).η T = (x : ℂ) from hx']
        exact real_off hfit.geo hx (hfit.exp_strand hk.1 hi hs'.ok hT.ge hx hx')
      · rw [flow_top ht] at hd'; exact absurd hd' (by simp)
    · rw [step_walk he hidx hr] at hd' hfit' ⊢
      have hn : ¬ (c.state.turn k (foreverTurn θ s).θ).ready := fun h => hr ⟨hd, h⟩
      rcases lt_or_eq_of_le (le_top : wtime c k (foreverTurn θ s) ≤ ⊤) with ht | ht
      · rw [walk_fin ht]
        show c.state.chart (translate (wend c k (foreverTurn θ s) : ℂ) (pt 0)) ∉ half
        have h3 : translate (wend c k (foreverTurn θ s) : ℂ) (pt 0) = realPt (wend c k (foreverTurn θ s)) := by
          show pt (0 + _) = pt _; rw [zero_add]
        rw [h3]
        refine walk_off hk h hd hi hn h0 (Or.inl ?_)
        rw [linePiece_trace wend_nonneg]
        exact ⟨_, ⟨wend_nonneg, le_rfl⟩, rfl⟩
      · rw [walk_top ht] at hd'; exact absurd hd' (by simp)

end IGBlueprint.Lib.N47_2Fin.Pie
