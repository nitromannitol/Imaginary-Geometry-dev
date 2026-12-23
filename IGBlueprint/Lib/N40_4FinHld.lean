import IGBlueprint.Lib.N40_4FinHc

/-!
# Node 40.4: the held path is the crossing of the held ray

`held_of_curve`: if the path of the own strand is the curve of the tail, then the held path is the crossing of the held ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_7Fin (Fine)
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N29_8Fin (Run runPath hcurve run_valid)
open IGBlueprint.Lib.N29_8Geo (timesIn posIn)
open IGBlueprint.Lib.N42_1Fin (Fit StrandOK turnW)
open IGBlueprint.Lib.N42_4Fin (Crs crs_of Gam gam_start)

variable {p : Seed} {v : StrictPlan} {l : Lens} {d : Walls} {i m : ℕ} {h : PlaneField} {σ : ℕ → ℝ} {e : PlaneRay} {c s : SwitchState}
  {G : ℂ → ℂ} {B : ℂ → ℝ} {W : ℝ≥0 → ℝ} {Z' : ℝ → ℂ}

theorem Pk.tip (P : Pk e p l i σ c G B W Z') : c.chart (pt 0) ∈ insert (pt 0) ((fun t => pt (posIn l e t)) '' timesIn l e) := by
  cases i with
  | zero =>
    have h1 := N7_3Fin.finish_mem c.past
    rw [← P.geo.tip, P.past0 rfl] at h1
    exact Or.inl h1
  | succ m => rw [P.start]; exact Or.inr ⟨_, P.mem m (Nat.lt_succ_self m), rfl⟩

/-- **The past and the tail together are the crossing.** -/
theorem Pk.union (P : Pk e p l i σ c G B W Z') :
    c.past.trace ∪ c.chart '' (hcurve (runPath (aft (timesIn l e) σ i) Z')).trace = (hcurve (runPath (timesIn l e) (posIn l e))).trace := by
  obtain ⟨φ, R⟩ := P.runs
  rw [hc_trace P.run, hc_trace R.run]
  have hpast : pt 0 ∈ c.past.trace ∧ c.past.trace ⊆ insert (pt 0) ((fun t => pt (posIn l e t)) '' timesIn l e) := by
    cases i with
    | zero => rw [P.past0 rfl]; exact ⟨rfl, fun x hx => Or.inl hx⟩
    | succ m => rw [P.past m rfl]; exact ⟨Or.inl rfl, insert_subset_insert (image_mono inter_subset_left)⟩
  apply Subset.antisymm
  · rintro x (hx | ⟨y, rfl | rfl | ⟨t, ht, rfl⟩, rfl⟩)
    · exact Or.inr (hpast.2 hx)
    · rw [P.geo.inf]; exact Or.inl rfl
    · exact Or.inr P.tip
    · refine Or.inr (Or.inr ⟨t, ht.1, ?_⟩)
      exact (P.zip t ht).symm
  · rintro x (rfl | rfl | ⟨t, ht, rfl⟩)
    · exact Or.inr ⟨pole, Or.inl rfl, P.geo.inf⟩
    · exact Or.inl hpast.1
    · by_cases h1 : t ∈ aft (timesIn l e) σ i
      · exact Or.inr ⟨pt (Z' t), Or.inr (Or.inr ⟨t, h1, rfl⟩), P.zip t h1⟩
      · left
        have h2 : ∃ j < i, t ≤ σ j := by
          by_contra hn
          exact h1 ⟨ht, fun j hj => not_le.1 fun h => hn ⟨j, hj, h⟩⟩
        obtain ⟨j, hj, h3⟩ := h2
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        rw [P.past m rfl]
        refine Or.inr ⟨t, ⟨ht, h3.trans ?_⟩, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h4 | rfl
        · exact (P.mono m (Nat.lt_succ_self m) j h4).le
        · exact le_rfl

/-- The traversal is a simple curve from the start to the pole. -/
theorem trav_pie (Bt : Btw v p d h) (hl : l.occupied p d) (hc : l.crosses (line v p h).packedLine) :
    (l.traversal (line v p h).packedLine).Simple ∧ (l.traversal (line v p h).packedLine).start = pt 0 ∧
      (l.traversal (line v p h).packedLine).finish = pole := by
  have hv := hl.1.1
  obtain ⟨S, S', C⟩ := crs_of hv Bt.hb hc
  have h1 := piece hv Bt.hb C ⟨C.lt, le_rfl⟩
  have h2 : l.traversal (line v p h).packedLine =
      ((line v p h).packedLine.between l.entry (pt (lineArc (line v p h).pos S'))).map (InverseOn l.chart (closure half)) := by
    rw [← C.exit]; rfl
  rw [h2]
  exact ⟨h1.simple, by rw [h1.start, gam_start hv C], by rw [h1.finish, gam_end hv C]⟩

/-- **The held path is the crossing.** -/
theorem held_of_curve {k θ : ℝ} (hk : flowing k) (Bt : Btw v p d h) (hf : Fine (run v p h).e) (hw : LineP (wallLines p d).1)
    (hl : l.occupied p d) (hc : l.crosses (line v p h).packedLine) (E : Eqs s c) (hr : s.runs k θ)
    (hg : StrandOK k (s.turn k θ) (s.strand k θ)) (hF : ∃ U : BoundaryPlan, (∃ j ∈ U, j.θ = θ) ∧ Fit k (gapHeights k) U c.chart c.past c.w c.last)
    (P : Pk (run v p h).e p l i σ c G B W Z') (hp : (s.strand k θ).path = hcurve (runPath (aft (timesIn l (run v p h).e) σ i) Z')) :
    (s.step k (hold θ)).past = l.traversal (line v p h).packedLine := by
  have hfin := hc_finish (run_valid P.run)
  have hlt := life_top hg.reg.gen (by rw [hp]; exact hfin)
  rw [hold_past hr hlt]
  obtain ⟨U, ⟨j, hj, rfl⟩, F⟩ := hF
  rw [← E.chart, ← E.past, ← E.w, ← E.last] at F
  obtain ⟨T, h1, h2⟩ := N42_1Fin.flow_path hk F hj hg hlt
  obtain ⟨t1, t2, t3⟩ := trav_pie Bt hl hc
  have hs : (s.past.join ((s.strand k j.θ).path.map s.chart)).Simple := by
    refine T.simple ⟨_, N7_3Fin.finish_mem _, pt 0, ?_, ?_⟩
    · rw [← T.start]; exact N7_3Fin.start_mem _
    · rw [h1]; exact (OnePoint.coe_ne_infty _).symm
  refine N9_4Fin.simple_eq hs t1 ?_ (T.start.trans t2.symm) (h1.trans t3.symm)
  rw [h2, hp, E.past, E.chart, P.union, Bt.curve hf hw hl]

end IGBlueprint.Lib.N40_4Fin
