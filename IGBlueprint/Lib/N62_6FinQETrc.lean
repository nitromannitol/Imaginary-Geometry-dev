import IGBlueprint.Lib.N62_6FinGen
import IGBlueprint.Lib.N62_6FinInn
import IGBlueprint.Lib.N62_6FinFrm
import IGBlueprint.Lib.N39_2FinMeas
import IGBlueprint.Lib.N5_3FinReads
import IGBlueprint.Lib.N10_9MsFin

/-!
# Node 62.6, east: agreement of curves from measurable events

`time_of_sub`: a simple path in the trace of a simple curve runs along it. `Late Y X`: after `X` has met `Y` it stays on `Y`, asked at rational times; it gives `Agrees Y X`.
`Under ψ ρ X L`: at rational times, as long as `X` was in the half-disk of radius `ρ`, its image is on `L`; it gives `Keeps`. Both are Borel events. `meets_of_good`: 5.2 is
not needed for `Meets`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)

variable {γ : ℝ → Sph} {X Y L : Curve} {a S u : ℝ}

/-- **A simple path in the trace of a simple curve runs along it**, when it starts at the start or ends at the end. -/
theorem time_of_sub (cγ : ContinuousOn γ (Icc a S)) (iγ : InjOn γ (Icc a S)) (haS : a < S) (hL : L.Simple) (hsub : ∀ r ∈ Icc a S, γ r ∈ L.trace)
    (hu : u ∈ Icc (0:ℝ) 1) (h0 : γ a = L.run u) (h : u = 0 ∨ γ S = L.run 1) : ∃ w ∈ Icc (0:ℝ) 1, Lk γ L.run a u S w := by
  have iL : InjOn L.run (Icc 0 1) := hL
  set ρ := Function.invFunOn L.run (Icc 0 1) with hρ
  have hρc := cont_invFunOn isCompact_Icc (run_c L).continuousOn iL
  have q1 : ∀ r ∈ Icc a S, ρ (γ r) ∈ Icc (0:ℝ) 1 ∧ L.run (ρ (γ r)) = γ r := fun r hr =>
    ⟨Function.invFunOn_mem (hsub r hr), Function.invFunOn_eq (hsub r hr)⟩
  have q2 : ContinuousOn (fun r => ρ (γ r)) (Icc a S) := hρc.comp cγ hsub
  have q3 : InjOn (fun r => ρ (γ r)) (Icc a S) := fun x hx y hy e => iγ hx hy (by rw [← (q1 x hx).2, ← (q1 y hy).2]; exact congrArg L.run e)
  have ha : a ∈ Icc a S := ⟨le_rfl, haS.le⟩
  have hS : S ∈ Icc a S := ⟨haS.le, le_rfl⟩
  have q0 : ρ (γ a) = u := iL (q1 a ha).1 hu ((q1 a ha).2.trans h0)
  have q4 : StrictMonoOn (fun r => ρ (γ r)) (Icc a S) := by
    rcases q2.strictMonoOn_of_injOn_Icc' haS.le q3 with h1 | h1
    · exact h1
    · exfalso
      have h2 := h1 ha hS haS
      simp only [q0] at h2
      rcases h with h | h
      · rw [h] at h2; exact absurd (q1 S hS).1.1 (not_le.2 h2)
      · have : ρ (γ S) = 1 := iL (q1 S hS).1 ⟨zero_le_one, le_rfl⟩ ((q1 S hS).2.trans h)
        rw [this] at h2; exact absurd hu.2 (not_le.2 h2)
  have h6 := lk_of_time (γ := γ) (δ := L.run) haS.le q2 q4.monotoneOn fun r hr => (q1 r hr).2
  rw [q0] at h6
  exact ⟨_, (q1 S hS).1, h6⟩

/-! ### After the first meeting -/

/-- After `X` has met `Y`, it stays on `Y`; at rational times. -/
def Late (Y X : Curve) : Prop :=
  ∀ q q' : ℚ, (0:ℝ) ≤ q → (q:ℝ) < q' → (q':ℝ) ≤ 1 → (∃ r ∈ Icc (0:ℝ) q, X.run r ∈ Y.trace) → X.run q' ∈ Y.trace

theorem trace_closed (Y : Curve) : IsClosed Y.trace := (trace_compact Y).isClosed

theorem Late.stay (h : Late Y X) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) (hm : X.run r ∈ Y.trace) {r' : ℝ} (hr' : r' ∈ Icc r 1) : X.run r' ∈ Y.trace := by
  rcases hr'.1.eq_or_lt with e | h1
  · rwa [← e]
  have hcl : IsClosed (X.run ⁻¹' Y.trace) := (trace_closed Y).preimage (run_c X)
  by_contra hn
  obtain ⟨l, u, hlu, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hcl.isOpen_compl.mem_nhds hn)
  obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn (max_lt hlu.1 h1)
  obtain ⟨q, hq3, hq4⟩ := exists_rat_btwn ((le_max_right l r).trans_lt hq1)
  exact h2 ⟨(le_max_left _ _).trans_lt hq1, hq2.trans hlu.2⟩
    (h q q' (hr.1.trans hq3.le) hq4 (hq2.le.trans hr'.2) ⟨r, ⟨hr.1, hq3.le⟩, hm⟩)

/-- **Curves which meet stay together.** -/
theorem Late.agrees (h : Late Y X) (hY : Good Y) (hX : X.Simple) (h1 : X.run 1 = pole) : Agrees Y X := by
  intro s hs r hr e
  have hYp : Y.run 1 = pole := hY.2.2.1
  obtain ⟨w, hw, hl⟩ := time_of_sub (γ := X.run) (L := Y) (a := r) (S := 1) (u := s) (run_c X).continuousOn
    (InjOn.mono (Icc_subset_Icc hr.1 le_rfl) hX) hr.2 hY.1 (fun r' hr' => h.stay hr (e ▸ ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩) hr') ⟨hs.1, hs.2.le⟩ e.symm (.inr (h1.trans hYp.symm))
  have hw1 : w = 1 := hY.1 hw ⟨zero_le_one, le_rfl⟩ (hl.top.symm.trans (h1.trans hYp.symm))
  exact Or.inl ⟨1, ⟨hr.2.le, le_rfl⟩, hw1 ▸ hl.symm⟩

/-- Lines which stay together satisfy the event. -/
theorem late_of_agrees (h : Agrees Y X) (hY : Good Y) (hX : X.Simple) (h1 : X.run 1 = pole) : Late Y X := by
  rintro q q' hq hqq hq' ⟨r, hr, s, hs, e⟩
  have hYp : Y.run 1 = pole := hY.2.2.1
  have hr1 : r < 1 := hr.2.trans_lt (hqq.trans_le hq')
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h2 => hr1.ne (hX ⟨hr.1, hr1.le⟩ ⟨zero_le_one, le_rfl⟩ (by rw [← e, h2, hYp, h1]))
  have hT := (h s ⟨hs.1, hs1⟩ r ⟨hr.1, hr1⟩ e).symm
  obtain ⟨w, hw, hl⟩ := hT.upto hX hY.1 hr.1 hs.1 (e := q') ⟨hr.2.trans hqq.le, hq'⟩ fun x hx h2 => by
    have := hX ⟨zero_le_one, le_rfl⟩ ⟨hr.1.trans hx.1, hx.2.le.trans hq'⟩ (h1.trans (hYp.symm.trans h2))
    rw [← this] at hx; exact absurd hx.2 (not_lt.2 hq')
  exact ⟨w, ⟨hs.1.trans hw.1, hw.2⟩, hl.top.symm⟩

/-- A curve to the pole leaves a bounded pocket through its arc. -/
theorem meets_of_good (hY : Good Y) (hX : X.trace ⊆ closure half) {x : ℝ} (h0 : X.run 0 = realPt x) (h1 : X.run 1 = pole) : Meets Y X x := by
  intro p hp hl hx
  by_contra hn
  push Not at hn
  have h2 : X.run 1 ∈ closure (onSphere p.dom) :=
    N5_2Fin.stay hp (run_c X).continuousOn (h0 ▸ hx) (fun t ht => hX ⟨t, ht, rfl⟩) ⟨zero_le_one, le_rfl⟩ fun r hr => hn r hr
  rw [h1] at h2
  have hp1 : pole ∈ Y.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, hY.2.2.1⟩
  rcases N6_6Region.closed_cases hp h2 with h3 | h3 | ⟨r, hr, h3⟩
  · exact (N6_6Region.dom_in hp h3).2 hp1
  · exact disjoint_left.1 hp.2.2.2.2.2.2.1 h3 hp1
  · have := hY.1 ⟨hp.1.trans hr.1, (hr.2.trans_lt hl).le⟩ ⟨zero_le_one, le_rfl⟩ (h3.trans hY.2.2.1.symm)
    linarith [hr.2]

/-! ### The image of a line -/

/-- As long as `X` was in the half-disk of radius `ρ` its image is on `L`; at rational times. -/
def Under (f : Sph → Sph) (ρ : ℝ) (X L : Curve) : Prop :=
  ∀ q : ℚ, (q:ℝ) ∈ Icc (0:ℝ) 1 → (∀ q' : ℚ, (q':ℝ) ∈ Icc (0:ℝ) q → X.run q' ∈ pt '' hdat 0 ρ) → f (X.run q) ∈ L.trace

theorem hdat_compact (y ρ : ℝ) : IsCompact (pt '' hdat y ρ) := by
  have h : hdat y ρ = {z : ℂ | 0 ≤ z.im} ∩ Metric.closedBall (y:ℂ) ρ := by
    ext z; simp [hdat, Metric.mem_closedBall, dist_eq_norm]
  rw [h]
  exact ((isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)).image OnePoint.continuous_coe

/-- **The image runs along `L`.** -/
theorem Under.keeps {f : SphereMap} {ρ : ℝ} (h : Under f ρ X L) (cf : ContinuousOn f (pt '' hdat 0 ρ)) (jf : InjOn f (pt '' hdat 0 ρ)) (hX : X.Simple) (hL : L.Simple)
    (h0 : f (X.run 0) = L.run 0) (hp : L.run 1 ∉ f '' (pt '' hdat 0 ρ)) : Keeps f (pt '' hdat 0 ρ) X L := by
  intro r hr hin
  rcases hr.1.eq_or_lt with e | hr0
  · exact ⟨0, one_pos, by rw [← e]; exact Lk.refl h0⟩
  have cγ : ContinuousOn (f ∘ X.run) (Icc 0 r) := cf.comp (run_c X).continuousOn fun x hx => hin ⟨x, hx, rfl⟩
  have iγ : InjOn (f ∘ X.run) (Icc 0 r) := fun x hx y hy e => hX ⟨hx.1, hx.2.trans hr.2.le⟩ ⟨hy.1, hy.2.trans hr.2.le⟩ (jf (hin ⟨x, hx, rfl⟩) (hin ⟨y, hy, rfl⟩) e)
  have hsub : ∀ x ∈ Icc 0 r, (f ∘ X.run) x ∈ L.trace := by
    have h1 : closure (Ioo 0 r ∩ range ((↑) : ℚ → ℝ)) = Icc 0 r := by
      rw [← closure_Ioo hr0.ne]
      exact (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo |> fun h2 => (closure_mono inter_subset_left).antisymm (closure_minimal h2 isClosed_closure)
    have h2 : MapsTo (f ∘ X.run) (Ioo 0 r ∩ range ((↑) : ℚ → ℝ)) L.trace := by
      rintro _ ⟨hx, q, rfl⟩
      exact h q ⟨hx.1.le, hx.2.le.trans hr.2.le⟩ fun q' hq' => hin ⟨q', ⟨hq'.1, hq'.2.trans hx.2.le⟩, rfl⟩
    have h3 := h2.closure_of_continuousOn (by rw [h1]; exact cγ)
    rw [h1, (trace_closed L).closure_eq] at h3
    exact h3
  obtain ⟨w, hw, hl⟩ := time_of_sub cγ iγ hr0 hL hsub ⟨le_rfl, zero_le_one⟩ h0 (.inl rfl)
  refine ⟨w, lt_of_le_of_ne hw.2 fun e => hp ?_, hl⟩
  rw [← e, ← hl.top]
  exact ⟨_, hin ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩, rfl⟩

/-! ### The events are Borel -/

section Meas

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem meas_meetBy (q : ℝ) : MeasurableSet {z : Curve × Curve | ∃ r ∈ Icc (0:ℝ) q, r ≤ 1 ∧ z.2.run r ∈ z.1.trace} := by
  let C : Set ((RawCurve × RawCurve) × (unitInterval × unitInterval)) := {z | (z.2.1 : ℝ) ≤ q ∧ z.1.2 z.2.1 = z.1.1 z.2.2}
  have hC : IsClosed C := by
    refine (isClosed_le (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const).inter (isClosed_eq ?_ ?_)
    · exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
    · exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have hS := (isClosedMap_fst_of_compactSpace C hC).measurableSet
  have hr : Measurable fun z : Curve × Curve => (z.1.rep, z.2.rep) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk (CurveRepMeasurable.measurable_rep.comp measurable_snd)
  convert hr hS using 1
  ext z
  constructor
  · rintro ⟨r, hr, h1, t, ht, e⟩
    refine ⟨((z.1.rep, z.2.rep), (⟨r, hr.1, h1⟩, ⟨t, ht⟩)), ⟨hr.2, ?_⟩, rfl⟩
    show z.2.rep _ = z.1.rep _
    rw [N17_2Window.run_eq, N17_2Window.run_eq, projIcc_of_mem _ ht, projIcc_of_mem _ (show r ∈ Icc (0:ℝ) 1 from ⟨hr.1, h1⟩)] at e
    exact e.symm
  · rintro ⟨⟨p, r, t⟩, ⟨h1, h2⟩, e⟩
    simp only at e h1 h2
    refine ⟨r, ⟨r.2.1, h1⟩, r.2.2, t, t.2, ?_⟩
    rw [N17_2Window.run_eq, N17_2Window.run_eq, projIcc_val, projIcc_val]
    rw [e] at h2; exact h2.symm

theorem meas_late : MeasurableSet {z : Curve × Curve | Late z.1 z.2} := by
  have e : {z : Curve × Curve | Late z.1 z.2} = ⋂ (q : ℚ) (q' : ℚ), {z | (0:ℝ) ≤ q → (q:ℝ) < q' → (q':ℝ) ≤ 1 → (∃ r ∈ Icc (0:ℝ) q, r ≤ 1 ∧ z.2.run r ∈ z.1.trace) → z.2.run q' ∈ z.1.trace} := by
    ext z; simp only [mem_iInter, mem_ofPred_eq]
    refine forall_congr' fun q => forall_congr' fun q' => imp_congr_right fun h1 => imp_congr_right fun h2 => imp_congr_right fun h3 => ?_
    exact ⟨fun h ⟨r, hr, _, h4⟩ => h ⟨r, hr, h4⟩, fun h ⟨r, hr, h4⟩ => h ⟨r, hr, hr.2.trans (h2.le.trans h3), h4⟩⟩
  rw [e]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => ?_
  refine (MeasurableSet.const _).imp ((MeasurableSet.const _).imp ((MeasurableSet.const _).imp ((meas_meetBy q).imp ?_)))
  exact N27_4Fin.measurableSet_mem_trace.preimage (((N1_1.measurable_run (q':ℝ)).comp measurable_snd).prodMk measurable_fst)

end Meas

end IGBlueprint.Lib.N62_6Fin
