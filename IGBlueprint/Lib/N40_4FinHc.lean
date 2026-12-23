import IGBlueprint.Lib.N40_4FinFbs

/-!
# Node 40.4: the held path is the crossing

`hc_trace`, `hc_finish`: the curve of a traversal. `life_top`: a stage whose path ends at the pole runs for all times.
`held_curve`: if the path of the own strand is the curve of the tail, then the held path is the crossing of the held ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_8Fin (Run runPath hcurve kp kp_mem run_eq run_ck run_valid run_zero ck ck_pos time_tendsto time_cont)
open IGBlueprint.Lib.N29_8Geo (timesIn posIn)
open IGBlueprint.Lib.N42_1Fin (Fit StrandOK turnW)

variable {I : Set ℝ} {Z : ℝ → ℂ} {X : HalfPath}

/-- The time form of the curve of a half path. -/
def hcf (X : HalfPath) (u : ℝ) : Sph := if u < 1 then pt (X.η (u / (1 - u)).toNNReal) else pole

theorem hcf_cont (ha : X.valid) : ContinuousOn (hcf X) (Icc 0 1) := by
  intro u hu
  rcases hu.2.lt_or_eq with h | h
  · have h2 : ContinuousAt (fun u : ℝ => pt (X.η (u / (1 - u)).toNNReal)) u :=
      OnePoint.continuous_coe.continuousAt.comp (ha.1.continuousAt.comp (time_cont h))
    refine (h2.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds h] with v hv using (ite_eq_left (show v < 1 from hv)).symm
  · rw [h]
    have h1 : hcf X 1 = pole := ite_eq_right (lt_irrefl _)
    have h2 : ContinuousWithinAt (hcf X) (Iio 1) 1 := by
      unfold ContinuousWithinAt; rw [h1]
      refine (ha.2.2.2.1.comp time_tendsto).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv using (ite_eq_left (show v < 1 from hv)).symm
    refine (continuousWithinAt_insert_self.2 h2).mono fun v hv => ?_
    rcases hv.2.lt_or_eq with h | h
    · exact mem_insert_of_mem _ h
    · exact h ▸ mem_insert _ _

theorem hc_raw (ha : X.valid) : ∃ r : RawCurve, hcurve X = Curve.ofRaw r ∧ ∀ u, r u = hcf X u :=
  ⟨⟨fun u => hcf X u, continuousOn_iff_continuous_domRestrict.1 (hcf_cont ha)⟩, N17_2Chart.ofFun_eq fun _ => rfl, fun _ => rfl⟩

theorem hc_finish (ha : X.valid) : (hcurve X).finish = pole := by
  obtain ⟨r, h1, h2⟩ := hc_raw ha
  rw [h1, N4_3Rep.finish_ofRaw, h2]
  exact ite_eq_right (lt_irrefl _)

theorem hc_trace (R : Run I Z) : (hcurve (runPath I Z)).trace = insert pole (insert (pt 0) ((fun t => pt (Z t)) '' I)) := by
  obtain ⟨r, h1, h2⟩ := hc_raw (run_valid R)
  rw [h1, N19_2.trace_ofRaw]
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    rw [h2]
    unfold hcf
    split_ifs with h
    · rcases eq_or_lt_of_le (zero_le (a := ((u : ℝ) / (1 - u)).toNNReal)) with h3 | h3
      · rw [← h3, run_zero]; exact Or.inr (Or.inl rfl)
      · rw [run_eq h3]; exact Or.inr (Or.inr ⟨_, kp_mem R h3, rfl⟩)
    · exact Or.inl rfl
  · have key : ∀ s : ℝ≥0, pt ((runPath I Z).η s) ∈ range r := fun s => by
      have h3 : (0 : ℝ) < 1 + s := by positivity
      have h4 : (s : ℝ) / (1 + s) < 1 := by rw [div_lt_one h3]; linarith
      refine ⟨⟨(s : ℝ) / (1 + s), by positivity, h4.le⟩, ?_⟩
      rw [h2]
      unfold hcf
      rw [ite_eq_left h4]
      have h5 : (s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s)) = s := by field_simp; ring
      rw [h5, Real.toNNReal_coe]
    rintro (rfl | rfl | ⟨t, ht, rfl⟩)
    · exact ⟨1, by rw [h2]; exact ite_eq_right (lt_irrefl _)⟩
    · have := key 0; rwa [run_zero] at this
    · have := key (ck I Z t).toNNReal; rwa [run_ck R ht] at this

/-- A stage whose path ends at the pole runs for all times. -/
theorem life_top {a : Stage} (hg : a.generated) (h : a.path.finish = pole) : a.life = ⊤ := by
  by_contra hl
  have hpath : a.path = Curve.ofRaw (N1_1.rawOf (N4_3Start.fromTime_continuousOn hg)) := N1_1.ofFun_eq_rawOf _
  rw [hpath, N4_3Rep.finish_ofRaw] at h
  have h : a.fromTime 1 = pole := h
  unfold Stage.fromTime Stage.endPoint at h
  rw [ite_eq_right (lt_irrefl _), ite_eq_right hl] at h
  exact absurd h (OnePoint.coe_ne_infty _)

/-- The past of a held step. -/
theorem hold_past {k : ℝ} {s : SwitchState} {θ : ℝ} (hr : s.runs k θ) (hl : (s.strand k θ).life = ⊤) :
    (s.step k (hold θ)).past = s.past.join ((s.strand k θ).path.map s.chart) := by
  have h1 : s.step k (hold θ) = s.advance k (hold θ) (s.strand k θ) := ite_eq_left hr
  rw [h1]
  unfold SwitchState.advance
  have h2 : min ((hold θ).2 s.record (s.strand k θ)) (s.strand k θ).life = ⊤ := by rw [hl]; exact min_self _
  dsimp only
  rw [ite_eq_left h2]
  rfl

end IGBlueprint.Lib.N40_4Fin
