import IGBlueprint.Lib.N7_4FinZSA
import IGBlueprint.Lib.N7_4FinAB
import IGBlueprint.Lib.N8_2FinNid
import IGBlueprint.Lib.N9_4FinCnjA

/-!
# Node 7.4: a connector that stops at a zero step

`root_cum`, `root_sit`: the partial sums and the marks of a word read from a point of the ray.
`skip`: a pass below the threshold that stops at a zero step goes on to the next genuine mark.
`line_join`: the two pieces of the ray form one piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem realPt_inj sign_ne sign_sq translate_realPt)
open IGBlueprint.Lib.N8_1Fin (sit nxt)

variable {k : ℝ} {s : Side} {w w' : Word} {y z : ℝ}

/-! ### Words read from a point of the ray -/

theorem root_eq (k : ℝ) (w : Word) (y : ℝ) : w.atNewRoot k y = wdOf k (w.heights k) y :=
  wdOf_eq (N7_3Fin.breaks_valid w k) k y

/-- The partial sums of a word read from a point of the ray. -/
theorem root_cum (hk : 0 < k) (ho : w.ordered) (hy : 0 ≤ s.sign * y) {r : ℝ} (hr : 0 ≤ r) :
    (w.atNewRoot k y).cum s r = w.cum s (r + s.sign * y) := by
  rw [root_eq]
  have h1 := near_word hk (stp_heights k w) y s hr
  have t0 : Tendsto (fun z : ℝ => z + s.sign * y) (𝓝[>] r) (𝓝[>] (r + s.sign * y)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto r).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact add_lt_add_left (show r < z from hz) _⟩
  have h2 := t0.eventually (N7_3Fin.cum_right_cont ho s (r + s.sign * y))
  obtain ⟨z, h3, h4, h5, h6⟩ := (h1.and (h2.and ((sgn_fin s y r (N7_3Fin.spots w s).finite_toSet).and
    self_mem_nhdsWithin))).exists
  have hz : 0 < z := lt_of_le_of_lt hr h6
  have e : s.sign * (s.sign * z + y) = z + s.sign * y := by linear_combination z * sign_sq s
  rw [N7_3Fin.heights_cum ho s (by rw [e]; linarith) (N7_3Fin.not_spot h5), e, h4] at h3
  have := mul_left_cancel₀ (mul_ne_zero (sign_ne s) (lam_pos hk).ne') h3
  linarith

/-- The marks of a word read from a point of the ray are the genuine marks beyond this point. -/
theorem root_sit (hk : 0 < k) (h : Zrel k s w w') (hy : 0 < s.sign * y) (hz : 0 < s.sign * z) :
    z ∈ sit s (w.atNewRoot k y) ↔ z + y ∈ sit s w' := by
  have ov : (w.atNewRoot k y).ordered := by rw [root_eq]; exact wdOf_ordered _ _ _
  have gv : Gen s (w.atNewRoot k y) := by rw [root_eq]; exact gen_wdOf hk _ _
  have e : s.sign * (z + y) = s.sign * z + s.sign * y := mul_add _ _ _
  have hzy : 0 < s.sign * (z + y) := by rw [e]; exact add_pos hz hy
  have h1 : z ∈ sit s (w.atNewRoot k y) ↔ z ∈ (w.atNewRoot k y).sites s := ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩
  have h2 : z + y ∈ sit s w' ↔ z + y ∈ w'.sites s := ⟨fun h => h.1, fun h => ⟨h, hzy⟩⟩
  rw [h1, h2, site_iff ov gv hz, site_iff h.ord' h.gen hzy, e]
  have h3 := N8_1Fin.map_nhdsLT (T := OrderIso.addRight (s.sign * y)) (s.sign * z)
  rw [OrderIso.addRight_apply] at h3
  rw [← h3, eventually_map, not_iff_not]
  refine eventually_congr ?_
  filter_upwards [Ioo_mem_nhdsLT hz] with r hr
  rw [OrderIso.addRight_apply, root_cum hk h.ord hy.le hr.1.le, root_cum hk h.ord hy.le hz.le,
    h.cum s _ (by linarith [hr.1]), h.cum s _ (by linarith)]

/-- The next mark. -/
theorem nxt_mem (h : sit s w ≠ ∅) : nxt s w ∈ sit s w ∧ ∀ x ∈ sit s w, s.sign * nxt s w ≤ s.sign * x := by
  obtain ⟨h1, h2⟩ := N7_3Fin.nextMark_spec h
  exact ⟨N7_3Fin.mem_ahead.1 h1, fun x hx => h2 x (N7_3Fin.mem_ahead.2 hx)⟩

theorem nxt_uniq (hy : y ∈ sit s w) (h : ∀ x ∈ sit s w, s.sign * y ≤ s.sign * x) : nxt s w = y := by
  obtain ⟨h1, h2⟩ := nxt_mem (Set.Nonempty.ne_empty ⟨y, hy⟩)
  exact mul_left_cancel₀ (sign_ne s) (le_antisymm (h2 y hy) (h _ h1))

/-- **A stop at a zero step**: the word read from this point is still below the threshold, and its next mark
is the next genuine mark. -/
theorem skip (hk : 0 < k) (h : Zrel k s w w') (hc : w.cum s 0 ≤ -2) (hE : sit s w ≠ ∅)
    (hn : nxt s w ∉ sit s w') : ¬ (w.atNewRoot k (nxt s w)).ready ∧
      (sit s (w.atNewRoot k (nxt s w)) = ∅ ↔ sit s w' = ∅) ∧
      (sit s w' ≠ ∅ → nxt s w + nxt s (w.atNewRoot k (nxt s w)) = nxt s w') := by
  obtain ⟨h1, h2⟩ := nxt_mem hE
  set y := nxt s w with hy
  have hy0 : 0 < s.sign * y := h1.2
  have hlt : ∀ x ∈ sit s w', s.sign * y < s.sign * x := fun x hx =>
    lt_of_le_of_ne (h2 x (h.sub hx)) fun e => hn (mul_left_cancel₀ (sign_ne s) e ▸ hx)
  have hto : ∀ x ∈ sit s w', x - y ∈ sit s (w.atNewRoot k y) := fun x hx => by
    refine (root_sit hk h hy0 (by rw [mul_sub]; linarith [hlt x hx])).2 ?_
    rwa [sub_add_cancel]
  have hof : ∀ z ∈ sit s (w.atNewRoot k y), z + y ∈ sit s w' := fun z hz => (root_sit hk h hy0 hz.2).1 hz
  refine ⟨fun hr => ?_, ?_, fun hE' => ?_⟩
  · have h3 := N8_1Fin.cum_of_ready hr s
    rw [root_cum hk h.ord hy0.le le_rfl, zero_add, h.cum s _ hy0.le, cum_flat h.ord' hy0.le hlt,
      ← h.cum s 0 le_rfl] at h3
    linarith
  · constructor
    · intro h3
      exact eq_empty_of_forall_notMem fun x hx => (h3 ▸ hto x hx : x - y ∈ (∅ : Set ℝ))
    · intro h3
      exact eq_empty_of_forall_notMem fun z hz => (h3 ▸ hof z hz : z + y ∈ (∅ : Set ℝ))
  · obtain ⟨h3, h4⟩ := nxt_mem hE'
    rw [nxt_uniq (hto _ h3) fun z hz => ?_, add_sub_cancel]
    have := h4 _ (hof z hz)
    rw [mul_add] at this
    rw [mul_sub]
    linarith

/-! ### Pieces of the ray -/

/-- A piece of the ray followed by a simple curve on the ray. -/
theorem ray_join (hy : 0 < s.sign * y) {c : Curve} (hc : c.Simple) (h0 : c.start = pt 0)
    (hs : c.trace ⊆ insert pole (realPt '' {x | 0 ≤ s.sign * x})) :
    ((linePiece 0 y).join (c.map (translate (y : ℂ)))).Simple ∧
      ((linePiece 0 y).join (c.map (translate (y : ℂ)))).start = pt 0 ∧
      ((linePiece 0 y).join (c.map (translate (y : ℂ)))).finish = translate (y : ℂ) c.finish ∧
      ((linePiece 0 y).join (c.map (translate (y : ℂ)))).trace =
        realPt '' {x | 0 ≤ s.sign * x ∧ s.sign * x ≤ s.sign * y} ∪ translate (y : ℂ) '' c.trace := by
  obtain ⟨ty, sy, ry⟩ := N7_3Fin.trav_translate hy
  have hsub : c.trace ⊆ closure half := fun p hp => by
    rcases hs hp with rfl | ⟨x, -, rfl⟩
    · exact N17_2Chart.pole_mem
    · exact realPt_mem x
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts hsub ty.emb.cont
  have hj : (linePiece 0 y).finish = (c.map (translate (y : ℂ))).start := by rw [m1, h0, ty.tip]
  refine ⟨N7_3Fin.simple_join hj sy (N7_3Fin.simple_map hc hsub ty.emb.cont ty.emb.inj) fun p hp hq => ?_,
    by rw [N42_1Fin.start_join hj, ty.walk.start], by rw [N42_1Fin.finish_join hj, m2],
    by rw [N7_3Fin.trace_join hj, ry, m3]⟩
  rw [m1, h0, ← N7_3Fin.realPt_zero, translate_realPt, zero_add]
  rw [ry] at hp
  rw [m3] at hq
  obtain ⟨x, ⟨-, hx⟩, rfl⟩ := hp
  obtain ⟨q, hq, e⟩ := hq
  rcases hs hq with rfl | ⟨v, hv, rfl⟩
  · exact absurd (show pole = realPt x from e).symm (OnePoint.coe_ne_infty _)
  · rw [translate_realPt] at e
    have h3 := realPt_inj e
    have hv0 : 0 ≤ s.sign * v := hv
    have h4 : s.sign * v + s.sign * y = s.sign * x := by rw [← mul_add, h3]
    exact congrArg realPt (mul_left_cancel₀ (sign_ne s) (by linarith))

/-- **Two pieces of the ray are one piece.** -/
theorem line_join (hy : 0 < s.sign * y) (hz : 0 < s.sign * z) :
    (linePiece 0 y).join ((linePiece 0 z).map (translate (y : ℂ))) = linePiece 0 (y + z) := by
  obtain ⟨tz, sz, rz⟩ := N7_3Fin.trav_translate hz
  have e : s.sign * (y + z) = s.sign * y + s.sign * z := mul_add _ _ _
  obtain ⟨tx, sx, rx⟩ := N7_3Fin.trav_translate (s := s) (x := y + z) (by rw [e]; exact add_pos hy hz)
  obtain ⟨h1, h2, h3, h4⟩ := ray_join hy sz tz.walk.start (by
    rw [rz]; rintro _ ⟨x, hx, rfl⟩; exact Or.inr ⟨x, hx.1, rfl⟩)
  refine N9_4Fin.simple_eq h1 sx ?_ (h2.trans tx.walk.start.symm) ?_
  · rw [h4, rz, rx]
    ext p
    constructor
    · rintro (⟨x, ⟨a, b⟩, rfl⟩ | ⟨_, ⟨x, ⟨a, b⟩, rfl⟩, rfl⟩)
      · exact ⟨x, ⟨a, by rw [e]; linarith⟩, rfl⟩
      · exact ⟨x + y, ⟨by rw [mul_add]; linarith, by rw [mul_add, e]; linarith⟩, (translate_realPt y x).symm⟩
    · rintro ⟨x, ⟨a, b⟩, rfl⟩
      rcases le_total (s.sign * x) (s.sign * y) with hxy | hxy
      · exact Or.inl ⟨x, ⟨a, hxy⟩, rfl⟩
      · refine Or.inr ⟨realPt (x - y), ⟨x - y, ⟨by rw [mul_sub]; linarith, by rw [mul_sub]; linarith⟩, rfl⟩, ?_⟩
        rw [translate_realPt, sub_add_cancel]
  · rw [h3, tz.tip, tx.tip, ← N7_3Fin.realPt_zero, translate_realPt, translate_realPt, translate_realPt]
    congr 1
    ring

/-- **A piece of the ray followed by the rest of the ray is the ray.** -/
theorem ray_rest (hy : 0 < s.sign * y) :
    (linePiece 0 y).join ((alongRay s).map (translate (y : ℂ))) = alongRay s := by
  have hL := N7_3Fin.last_alongRay s
  obtain ⟨h1, h2, h3, h4⟩ := ray_join hy hL.simple hL.walk.start (N7_3Fin.alongRay_trace s).subset
  refine N9_4Fin.simple_eq h1 hL.simple ?_ (h2.trans hL.walk.start.symm) (by rw [h3, hL.fin]; rfl)
  rw [h4, N7_3Fin.alongRay_trace]
  ext p
  constructor
  · rintro (⟨x, ⟨a, -⟩, rfl⟩ | ⟨_, rfl | ⟨x, a, rfl⟩, rfl⟩)
    · exact Or.inr ⟨x, a, rfl⟩
    · exact Or.inl rfl
    · have a' : 0 ≤ s.sign * x := a
      exact Or.inr ⟨x + y, show 0 ≤ s.sign * (x + y) by rw [mul_add]; linarith, (translate_realPt y x).symm⟩
  · rintro (rfl | ⟨x, a, rfl⟩)
    · exact Or.inr ⟨pole, Or.inl rfl, rfl⟩
    · rcases le_total (s.sign * x) (s.sign * y) with hxy | hxy
      · exact Or.inl ⟨x, ⟨a, hxy⟩, rfl⟩
      · refine Or.inr ⟨realPt (x - y), Or.inr ⟨x - y, show 0 ≤ s.sign * (x - y) by rw [mul_sub]; linarith, rfl⟩, ?_⟩
        rw [translate_realPt, sub_add_cancel]

end IGBlueprint.Lib.N7_4Fin
