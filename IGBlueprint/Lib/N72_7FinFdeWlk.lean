import IGBlueprint.Lib.CurveMapCongr
import IGBlueprint.Lib.N72_7FinFdeLen

/-!
# Node 72.7: `WalkStep`

**`walkStep : WalkStep`**: a stage on the line keeps the link of the two states. The new root is at `y` in the old chart, at `rt e κ y` in the new one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_4Fin (Aeq)

variable {k θ m e κ : ℝ} {b b' : Steps} {U V : BoundaryPlan} {c c' : Outward} {i i' : BoundaryTurn}

/-- The data have no jump from `e` on, if the word has no site there. -/
theorem clean_from {w : Word} (hw : w.ordered) (hn : ∀ y ∈ w.sites .right, y < e) (he : 0 < e) (δ : ℝ) {z : ℝ} (hz : e ≤ z) :
    Cl ((turnW k w δ).heights k) z := by
  have h1 : z ∉ (turnW k w δ).breaks := fun h => by
    rw [N8_2Fin.breaks_eq, ← Finset.mem_coe, N7_1H.coe_marksF, turnW_marks, N7_1H.mem_marks] at h
    rcases h with h | ⟨⟨x, r⟩, h, rfl⟩ | ⟨⟨x, r⟩, h, rfl⟩
    · linarith
    · have h2 : x ≤ 0 := N14_1.left_nonpos hw h
      have h3 : e ≤ x := hz
      linarith
    · exact absurd (hn x ⟨r, h⟩) (not_lt.2 hz)
  exact ⟨_, (N7_3Fin.breaks_valid (turnW k w δ) k z h1).filter_mono nhdsWithin_le_nhds⟩

/-- The heights after a turn, seen from the two targets. -/
theorem turn_link (hk : 0 < k) (he : 0 < e) (hκ : 0 < κ) {w w' : Word} (δ : ℝ) {P : ℝ}
    (h : ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, w'.heights k x = w.heights k (mr e κ x) + if e + κ * x < 0 then P else 0) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, (turnW k w' δ).heights k x = (turnW k w δ).heights k (mr e κ x) + if e + κ * x < 0 then P else 0 := by
  obtain ⟨E, hE, h⟩ := h
  refine ⟨insert 0 (insert (-e / κ) E), (hE.insert _).insert _, fun x hx => ?_⟩
  simp only [mem_insert_iff, not_or] at hx
  have h1 := ne_pt hκ hx.2.1
  have h2 : mr e κ x ≠ 0 := by
    unfold mr
    exact div_ne_zero (mul_ne_zero he.ne' (mul_ne_zero hκ.ne' hx.1)) h1
  rw [turnW_heights hk _ _ hx.1, turnW_heights hk _ _ h2, h x hx.2.2]; ring

/-- The past after one more segment. -/
theorem past_link (hm : 0 < m) (he : 0 < e) (hκ : 0 < κ) {f f' : SphereMap} {q q' : Curve} (hf : Geo f q) (hf' : Geo f' q')
    (hc : ∀ z ∈ closure half, targetMap m (f' z) = f (mv e κ z)) (hp : q'.map (targetMap m) = q) {y : ℝ} (hy : y < e) :
    (q'.join ((linePiece 0 (rt e κ y)).map f')).map (targetMap m) = q.join ((linePiece 0 y).map f) := by
  have hT := N33_1Fin.continuous_targetMap hm.ne'
  have hl : ∀ a b : ℝ, (linePiece a b).trace ⊆ closure half := fun a b => by
    rw [N62_7Fin.Slit.line_trace]
    rintro _ ⟨x, -, rfl⟩
    exact N7_3Fin.realPt_mem x
  have hcp : IsCompact (closure half) := isClosed_closure.isCompact
  have hs : (linePiece 0 (rt e κ y)).start = pt 0 := by
    rcases eq_or_ne (0 : ℝ) (rt e κ y) with h | h
    · rw [← h]
      have e1 : linePiece 0 0 = Curve.const (pt 0) := by
        unfold linePiece Curve.const; congr 1; funext t; rw [sub_self, mul_zero, add_zero]; exact congrArg pt Complex.ofReal_zero
      rw [e1]
      have h1 : (Curve.const (pt 0)).start ∈ (Curve.const (pt 0)).trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      rw [DefectA06.trace_const] at h1
      exact h1
    · exact (N59_1Fin.line_simple h).2.trans (congrArg pt Complex.ofReal_zero)
  have hj : q'.finish = ((linePiece 0 (rt e κ y)).map f').start := by
    rw [(N7_3Fin.map_facts (hl _ _) hf'.cont).1, hs, hf'.tip]
  have hE : EqOn (targetMap m ∘ f') (f ∘ mv e κ) (linePiece 0 (rt e κ y)).trace := fun z hz => hc z (hl _ _ hz)
  rw [N63_6Fin.map_joinK isCompact_univ hj (subset_univ _) (subset_univ _) hT.continuousOn, hp,
    N17_2Chart.map_map hcp isCompact_univ (hl _ _) hf'.cont (mapsTo_univ _ _) hT.continuousOn,
    CurveMapCongr.map_congr hE,
    ← N17_2Chart.map_map hcp hcp (hl _ _) (mv_cont he hκ).continuousOn (mv_half he hκ) hf.cont,
    line_mv he hκ (by simpa using he) (mr_rt he hκ hy).1, mr_zero, (mr_rt he hκ hy).2]

theorem walkStep : WalkStep := by
  intro k θ m b b' U V c c' e κ i i' hk hm hS hS' hl hi hi' hθ hat hrd hω hfin hwe
  have hk0 := hk.1
  have he := hl.pe
  have hκ := hl.pk
  obtain ⟨hfit, -⟩ := hS.live hl.live
  obtain ⟨hfit', -⟩ := hS'.live hl.live'
  set δ := i.θ - c.state.last with hδ
  have hv : c.state.turn k i.θ = turnW k c.state.w δ := rfl
  have hv' : c'.state.turn k i'.θ = turnW k c'.state.w δ := by rw [turn_eq, hl.last, hθ]
  -- the side
  have hside : wside c' k i' = wside c k i := by
    unfold wside Outward.forward
    rw [hv, hv', hat, N65_4Fin.turnW_cum _ _ _ _ le_rfl, N65_4Fin.turnW_cum _ _ _ _ le_rfl, hl.zero]
  set s := wside c k i with hs
  -- the time
  have hsit : ∀ s : Side, ∀ x ∈ s.ray, 0 < e + κ * x → (x ∈ (turnW k c'.state.w δ).sites s ↔ mr e κ x ∈ (turnW k c.state.w δ).sites s) := fun s x hx h => by
    rw [turn_sites _ _ (ray_ne hx), turn_sites _ _ (ray_ne ((mr_ray he hκ h).2 hx))]; exact hl.sites s x hx h
  have hnone : ∀ y ∈ (turnW k c.state.w δ).sites .right, y < e := fun y hy => by
    rcases eq_or_ne y 0 with h | h
    · rw [h]; exact he
    · exact hl.none y ((turn_sites _ _ h).1 hy)
  have hwt : wtime c k i = min (i.walk c.log s) (Outward.lengthToVertex (turnW k c.state.w δ) s) := rfl
  have hwt' : wtime c' k i' = min (i'.walk c'.log s) (Outward.lengthToVertex (turnW k c'.state.w δ) s) := by unfold wtime; rw [hside, hv']
  have hwe' : s.sign * (min (i.walk c.log s) (Outward.lengthToVertex (turnW k c.state.w δ) s)).toReal < e := hwe
  obtain ⟨g1, g2, g3⟩ := walk_len he hκ hsit hnone (hwt ▸ hfin) hwe'
  have htime : wtime c' k i' = cv e κ s (wtime c k i) := by rw [hwt', hω, g1, hwt]
  have hcv : cv e κ s (wtime c k i) = ENNReal.ofReal (gl e κ s (wtime c k i).toReal) := cv_fin hfin hwe
  have hfin' : wtime c' k i' < ⊤ := by rw [htime, hcv]; exact ENNReal.ofReal_lt_top
  set y := wend c k i with hy
  have hy0 : 0 < e - y := by linarith
  have hend : wend c' k i' = rt e κ y := by
    unfold wend
    have h1 : 0 < e - s.sign * (wtime c k i).toReal := hy0
    have h2 : 0 ≤ gl e κ s (wtime c k i).toReal := by
      have : 0 ≤ (wtime c k i).toReal := ENNReal.toReal_nonneg
      unfold gl; positivity
    rw [hside, htime, hcv, ENNReal.toReal_ofReal h2, gl_end]; rfl
  refine ⟨hside, htime, by rw [hside, hω, hv']; exact g2, by rw [hside, hω, hv']; exact g3, ?_⟩
  -- the link
  rw [walk_fin hfin, walk_fin hfin', hend, hv, hv', ← hy]
  have hκ' := kn he hκ hwe
  have hword := turn_link hk0 he hκ δ hl.word
  have hbv := N7_3Fin.breaks_valid (turnW k c.state.w δ) k
  have hbv' := N7_3Fin.breaks_valid (turnW k c'.state.w δ) k
  have hsg : ∀ x, (e + κ * (x + rt e κ y) < 0 ↔ (e - y) + κ * (e - y) ^ 2 / e ^ 2 * x < 0) := fun x => by
    rw [den_shift he hκ hwe]
    have h1 : 0 < e ^ 2 / (e - y) ^ 2 := by positivity
    constructor
    · intro h; by_contra hn; exact absurd h (not_lt.2 (mul_nonneg h1.le (not_lt.1 hn)))
    · intro h; exact mul_neg_of_pos_of_neg h1 h
  obtain ⟨a1, a2, a3, a4, a5⟩ := words_link (P := 2 * π * chi k) hk0 hbv hbv' hy0 hκ' (y := y) (y' := rt e κ y) (by
      obtain ⟨E, hE, h⟩ := hword
      refine ⟨insert (-(e - y) / (κ * (e - y) ^ 2 / e ^ 2)) ((fun x : ℝ => x + rt e κ y) ⁻¹' E), (hE.preimage (add_left_injective _).injOn).insert _, fun x hx => ?_⟩
      rw [mem_insert_iff, not_or] at hx
      have h1 := h (x + rt e κ y) hx.2
      rw [mr_shift he hκ hwe (ne_pt hκ' hx.1), if_congr (hsg x) rfl rfl] at h1
      exact h1)
    fun z hz => clean_from hfit.ord hl.none he δ (by linarith)
  exact
    { pe := hy0
      pk := hκ'
      live := rfl
      live' := rfl
      last := hθ
      chart := fun z hz => by
        have h1 : translate ((rt e κ y : ℝ) : ℂ) z ∈ closure half := by
          refine MapsTo.closure_of_continuousOn (s := half) (t := half) ?_ (N5_2.continuous_translate _).continuousOn hz
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨_, (conf_shift _).maps hu, rfl⟩
        exact (hl.chart _ h1).trans (congrArg c.state.chart (congrFun (mv_shift he hκ hwe) z))
      past := past_link hm he hκ hfit.geo hfit'.geo hl.chart hl.past hwe
      sites := a1
      none := a2
      none' := a3
      zero := a4
      word := a5
      far := by
        obtain ⟨E, hE, h⟩ := hl.far
        obtain ⟨S, hS, h'⟩ := N8_4Fin.heights_root hk0 (turnW k c.state.w δ) y
        refine ⟨S ∪ (fun x : ℝ => x + y) ⁻¹' E, hS.union (hE.preimage (add_left_injective _).injOn), fun x hx hx' => ?_⟩
        rw [mem_union, not_or] at hx
        show ((turnW k c.state.w δ).atNewRoot k y).heights k x = _
        rw [h' x hx.1, turnW_heights hk0 _ _ (by linarith), h (x + y) hx.2 (by linarith)]
        show _ = lam k * (k - 3) - (θ - i.θ) * chi k
        rw [hδ]; ring
      field := by
        show pullAdd hWin _ _ c'.state.h = _
        rw [hl.field]; exact tf_shift he hκ hwe _ }

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde
