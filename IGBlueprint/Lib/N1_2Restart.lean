import IGBlueprint.Lib.N1_2Dil

/-!
# Clause 1 of node 1.2: the restart property, up to the slit chart

Prefixes `axisCurve.part 0 t` have the constant-clock representative `s ↦ axisCurve.rep (t·s)`
(the axis clock is linear in the parameter, so its restriction is too). This gives their finish,
their trace on the axis, `rayExtreme = x`, and `axisCurve.after (axisCurve.part 0 t) =
axisCurve.part t 1`. The restart property of `dirac axisCurve` then reduces to one chart per
prefix (`ChartAt`), and clause 1 of node 1.2 follows from it (`clause1_of_chart`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N1_2

open IGBlueprint

theorem curve_msc : MeasurableSingletonClass Curve := ⟨measurableSet_singleton_curve⟩

attribute [local instance] curve_msc

/-! ### Representatives of monotone curves on the axis -/

theorem cprof_inj {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : cprof a = cprof b) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (cprof_lt hlt (lt_of_le_of_lt ha hlt)).ne
  · exact heq
  · exact absurd h (cprof_lt hgt (lt_of_le_of_lt hb hgt)).ne'

/-- A curve with a monotone constant-clock raw curve `q` on the axis has `rep = q`. -/
theorem rep_eq_of {c : Curve} {q : RawCurve} (hc : Curve.ofRaw q = c) (hq : AxMono q)
    (hqc : ∀ t, Curve.clock q t = (t : ℝ) * Curve.clock q 1) (s : unitInterval) :
    c.rep s = q s := by
  have hH : HasRep c := ⟨q, hc, hqc⟩
  have hQ : Quot.mk (fun f g : RawCurve => matchCost f g = 0) c.rep = Quot.mk _ q :=
    (ofRaw_rep hH).trans hc.symm
  have hM : AxMono c.rep := (axMono_of_quot hQ).2 hq
  have h0 : c.rep 0 = q 0 := eq_at_of_quot hQ 0 orderIso_zero
  have h1 : c.rep 1 = q 1 := eq_at_of_quot hQ 1 orderIso_one
  have hcr := clock_eq (p := c.rep) (θ := fun u => dax (c.rep u) - dax (c.rep 0))
    (fun u v h => by
      show dax (c.rep u) - dax (c.rep 0) ≤ dax (c.rep v) - dax (c.rep 0)
      linarith [hM.2 u v h])
    (sub_self _)
    (fun u v h => by
      rw [sdist_onAxis (hM.1 u) (hM.1 v) (hM.2 u v h)]
      beta_reduce
      ring)
  have hcq := clock_eq (p := q) (θ := fun u => dax (q u) - dax (q 0))
    (fun u v h => by
      show dax (q u) - dax (q 0) ≤ dax (q v) - dax (q 0)
      linarith [hq.2 u v h])
    (sub_self _)
    (fun u v h => by
      rw [sdist_onAxis (hq.1 u) (hq.1 v) (hq.2 u v h)]
      beta_reduce
      ring)
  have hconst : Curve.clock c.rep s = (s : ℝ) * Curve.clock c.rep 1 :=
    (Classical.epsilon_spec hH).2 s
  have hqs := hqc s
  rw [hcr, hcr] at hconst
  rw [hcq, hcq] at hqs
  beta_reduce at hconst hqs
  rw [h0, h1, ← hqs] at hconst
  have hs0 := hM.2 0 s s.2.1
  rw [h0] at hs0
  have hq0 := hq.2 0 s s.2.1
  have heq := cprof_inj (by linarith) (by linarith) hconst
  exact eq_of_dax_eq (hM.1 s) (hq.1 s) (by linarith)

/-! ### Prefixes of the axis -/

theorem axisRep_zero : axisCurve.rep 0 = pt 0 := by
  rw [axis_rep_at 0 orderIso_zero, show ((0 : unitInterval) : ℝ) = 0 from rfl, axisFun_zero]

theorem axisRep_congr {u v : unitInterval} (h : (u : ℝ) = v) :
    axisCurve.rep u = axisCurve.rep v := by
  rw [Subtype.ext h]

theorem axisRep_mono : AxMono axisCurve.rep := by
  refine ⟨fun u => by rw [axisRep_eq]; exact onAxis_axisFun (axE.symm u).2, fun u v h => ?_⟩
  rw [axisRep_eq, axisRep_eq, dax_axisFun (axE.symm u).2, dax_axisFun (axE.symm v).2]
  exact apos_mono (axE.symm u).2.1 (axE.symm.monotone h) (axE.symm v).2.2

theorem axis_clock (u : unitInterval) :
    cprof (dax (axisCurve.rep u)) = (u : ℝ) * cprof (dax (axisCurve.rep 1)) := by
  have hc := clock_eq (p := axisCurve.rep) (θ := fun u => dax (axisCurve.rep u))
    (fun u v h => axisRep_mono.2 u v h)
    (by show dax (axisCurve.rep 0) = 0; rw [axisRep_zero, dax, sdist_self])
    (fun u v h => sdist_onAxis (axisRep_mono.1 u) (axisRep_mono.1 v) (axisRep_mono.2 u v h))
  have hconst : Curve.clock axisCurve.rep u = (u : ℝ) * Curve.clock axisCurve.rep 1 :=
    (Classical.epsilon_spec hasRep_axis).2 u
  rw [hc, hc] at hconst
  exact hconst

/-- The raw prefix `s ↦ axisCurve.rep (t·s)`. -/
def preRaw (t : unitInterval) : RawCurve :=
  axisCurve.rep.comp ⟨fun s => ⟨(t : ℝ) * s, unitInterval.mul_mem t.2 s.2⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

theorem preRaw_apply (t s : unitInterval) :
    preRaw t s = axisCurve.rep ⟨(t : ℝ) * s, unitInterval.mul_mem t.2 s.2⟩ := rfl

theorem preRaw_mono (t : unitInterval) : AxMono (preRaw t) :=
  ⟨fun _ => axisRep_mono.1 _, fun u v h => axisRep_mono.2 _ _
    (show (t : ℝ) * u ≤ t * v from mul_le_mul_of_nonneg_left h t.2.1)⟩

theorem preRaw_zero (t : unitInterval) : preRaw t 0 = pt 0 :=
  (axisRep_congr (mul_zero (t : ℝ))).trans axisRep_zero

theorem preRaw_one (t : unitInterval) : preRaw t 1 = axisCurve.rep t :=
  axisRep_congr (mul_one (t : ℝ))

theorem preRaw_clock (t s : unitInterval) :
    Curve.clock (preRaw t) s = (s : ℝ) * Curve.clock (preRaw t) 1 := by
  have hc := clock_eq (p := preRaw t) (θ := fun u => dax (preRaw t u))
    (fun u v h => (preRaw_mono t).2 u v h)
    (by show dax (preRaw t 0) = 0; rw [preRaw_zero, dax, sdist_self])
    (fun u v h => sdist_onAxis ((preRaw_mono t).1 u) ((preRaw_mono t).1 v)
      ((preRaw_mono t).2 u v h))
  rw [hc, hc]
  have e1 := axis_clock ⟨(t : ℝ) * s, unitInterval.mul_mem t.2 s.2⟩
  have e2 := axis_clock ⟨(t : ℝ) * ((1 : unitInterval) : ℝ),
    unitInterval.mul_mem t.2 (1 : unitInterval).2⟩
  show cprof (dax (axisCurve.rep ⟨(t : ℝ) * s, _⟩)) =
    (s : ℝ) * cprof (dax (axisCurve.rep ⟨(t : ℝ) * ((1 : unitInterval) : ℝ), _⟩))
  rw [e1, e2]
  show ((t : ℝ) * s) * _ = (s : ℝ) * (((t : ℝ) * 1) * _)
  ring

theorem ofFun_eq_ofRaw {f : ℝ → Sph} {q : RawCurve} (h : ∀ u : unitInterval, q u = f u) :
    Curve.ofFun f = Curve.ofRaw q := by
  have hex : ∃ p : RawCurve, ∀ u : unitInterval, p u = f u := ⟨q, h⟩
  show Curve.ofRaw (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = f u) =
    Curve.ofRaw q
  rw [ContinuousMap.ext fun u => (Classical.epsilon_spec hex u).trans (h u).symm]

theorem part_pre (t : unitInterval) : axisCurve.part 0 t = Curve.ofRaw (preRaw t) := by
  refine ofFun_eq_ofRaw fun u => ?_
  show axisCurve.rep _ = axisCurve.run (0 + ((t : ℝ) - 0) * u)
  rw [zero_add, sub_zero]
  exact (run_eq_rep axisCurve ⟨(t : ℝ) * u, unitInterval.mul_mem t.2 u.2⟩).symm

theorem part_rep (t s : unitInterval) : (axisCurve.part 0 t).rep s = preRaw t s :=
  rep_eq_of (part_pre t).symm (preRaw_mono t) (preRaw_clock t) s

theorem part_finish (t : unitInterval) : (axisCurve.part 0 t).finish = axisCurve.run t := by
  show (axisCurve.part 0 t).run ((1 : unitInterval) : ℝ) = _
  rw [run_eq_rep, part_rep, preRaw_one]
  exact (run_eq_rep _ _).symm

theorem part_trace_onAxis (t : unitInterval) {y : Sph} (hy : y ∈ (axisCurve.part 0 t).trace) :
    OnAxis y := by
  obtain ⟨u, hu, rfl⟩ := hy
  rw [show (axisCurve.part 0 t).run u = (axisCurve.part 0 t).rep ⟨u, hu⟩ from
    run_eq_rep _ ⟨u, hu⟩, part_rep]
  exact (preRaw_mono t).1 _

theorem part_rayExtreme (t : unitInterval) {x : ℝ} (hx : 0 ≤ x) :
    sSup (insert x ((axisCurve.part 0 t).realTrace ∩ Ici 0)) = x := by
  refine IsGreatest.csSup_eq ⟨mem_insert _ _, ?_⟩
  rintro y (rfl | ⟨hy, -⟩)
  · exact le_rfl
  · have h1 : OnAxis (pt (y : ℂ)) := part_trace_onAxis t hy
    have h2 := (onAxis_pt.1 h1).1
    rw [Complex.ofReal_re] at h2
    rw [h2]
    exact hx

theorem run_inj {u v : ℝ} (hu : u ∈ unitInterval) (hv : v ∈ unitInterval)
    (h : axisCurve.run u = axisCurve.run v) : u = v := by
  rw [run_axis hu, run_axis hv] at h
  have h2 := congrArg dax h
  rw [dax_axisFun (axE.symm _).2, dax_axisFun (axE.symm _).2] at h2
  have h3 : axE.symm ⟨u, hu⟩ = axE.symm ⟨v, hv⟩ := by
    rcases lt_trichotomy ((axE.symm ⟨u, hu⟩ : unitInterval) : ℝ) (axE.symm ⟨v, hv⟩)
      with hlt | heq | hgt
    · exact absurd h2 (apos_lt (axE.symm _).2.1 hlt (axE.symm _).2.2).ne
    · exact Subtype.ext heq
    · exact absurd h2 (apos_lt (axE.symm _).2.1 hgt (axE.symm _).2.2).ne'
  exact congrArg Subtype.val (axE.symm.injective h3)

theorem after_part (t : unitInterval) :
    axisCurve.after (axisCurve.part 0 t) = axisCurve.part t 1 := by
  have hex : ∃ c, ∃ t' ∈ unitInterval, axisCurve.part 0 t' = axisCurve.part 0 t ∧
      axisCurve.part t' 1 = c := ⟨_, t, t.2, rfl, rfl⟩
  obtain ⟨t', ht', h1, h2⟩ := Classical.epsilon_spec hex
  unfold Curve.after
  rw [← h2]
  have hf := congrArg Curve.finish h1
  rw [part_finish ⟨t', ht'⟩, part_finish t] at hf
  rw [run_inj ht' t.2 hf]

theorem part_one : axisCurve.part 0 1 = axisCurve := by
  have : axisCurve.part 0 1 = Curve.ofFun axisCurve.run := ofFun_congr fun u _ => by
    show axisCurve.run (0 + (1 - 0) * u) = axisCurve.run u
    rw [zero_add, sub_zero, one_mul]
  rw [this, ofFun_run hasRep_axis]

/-! ### The restart property, given one chart per prefix -/

/-- A chord chart for the slit domain left by the prefix `axisCurve.part 0 t`, carrying the
mark `x`, and mapping the axis onto the remaining tail. -/
def ChartAt (t : unitInterval) (x : ℝ) : Prop :=
  ∃ (U : Set Sph) (f : SphereMap), IsComp (half \ (axisCurve.part 0 t).trace) U ∧
    ChordChart f U (axisCurve.part 0 t).finish pole ∧
    (∃ v, 0 ≤ v ∧ f (realPt v) = realPt x ∧ BijOn (f ∘ realPt) (Ioi v) (realPt '' Ioi x)) ∧
    axisCurve.map f = axisCurve.part t 1

/-- The body of `RestartsAs c ν (fun f ν' => ∃ v, CarriesMark f c x v ∧ ν' = G)` (S01). -/
def RestartBody (x : ℝ) (G : Measure Curve) (c : Curve) (ν : Measure Curve) : Prop :=
  ∃ (U : Set Sph) (f : SphereMap) (ν' : Measure Curve), IsComp (half \ c.trace) U ∧
    ChordChart f U c.finish pole ∧
    (∃ v, (0 ≤ v ∧ f (realPt v) = realPt (sSup (insert x (c.realTrace ∩ Ici 0))) ∧
      BijOn (f ∘ realPt) (Ioi v) (realPt '' Ioi (sSup (insert x (c.realTrace ∩ Ici 0))))) ∧
      ν' = G) ∧
    HasLawOn ν' (fun d => d.map f) ν

theorem restart_axis_of_chart {x : ℝ} (hx : 0 ≤ x)
    (hch : ∀ t : unitInterval, (t : ℝ) < 1 → ChartAt t x) (S : PrefixStop) (hS : S.Valid) :
    Conditional ((Measure.dirac axisCurve).restrict S.live) S.cut S.tail
      (RestartBody x (Measure.dirac axisCurve)) := by
  classical
  rw [restrict_dirac]
  split_ifs with hA
  · obtain ⟨-, hcut, hval⟩ := hS
    obtain ⟨⟨t, ht, hpt⟩, -⟩ := hval axisCurve hA.1
    set T : unitInterval := ⟨t, ht⟩ with hT
    have hpt' : axisCurve.part 0 (T : ℝ) = S.cut axisCurve := hpt
    have hT1 : (T : ℝ) < 1 := by
      rcases ht.2.lt_or_eq with h | h
      · exact h
      · exact absurd (show S.cut axisCurve = axisCurve by rw [← hpt, h, part_one]) hA.2
    refine ⟨fun _ => Measure.dirac (S.tail axisCurve),
      ⟨hcut.aemeasurable, aemeasurable_dirac, measurable_const.aemeasurable, ?_, ?_⟩, ?_⟩
    · exact Filter.Eventually.of_forall fun _ => inferInstance
    · intro A B _ _
      beta_reduce
      rw [setLIntegral_const]
      simp only [Measure.dirac_apply]
      by_cases h1 : S.cut axisCurve ∈ A <;> by_cases h2 : S.tail axisCurve ∈ B <;>
        simp [Set.indicator_apply, h1, h2]
    · rw [Measure.map_dirac, ae_dirac_eq, Filter.eventually_pure]
      show RestartBody x (Measure.dirac axisCurve) (S.cut axisCurve)
        (Measure.dirac (S.tail axisCurve))
      have hc := hch T hT1
      unfold ChartAt at hc
      obtain ⟨U, f, hU, hcc, ⟨v, hv0, hv1, hv2⟩, hmap⟩ := hc
      have htail : S.tail axisCurve = axisCurve.part T 1 := by
        show axisCurve.after (S.cut axisCurve) = _
        rw [← hpt']
        exact after_part T
      rw [htail, ← hpt']
      unfold RestartBody
      refine ⟨U, f, Measure.dirac axisCurve, hU, hcc, ⟨v, ?_, rfl⟩, ?_⟩
      · rw [part_rayExtreme T hx]
        exact ⟨hv0, hv1, hv2⟩
      · refine ⟨aemeasurable_dirac, ?_⟩
        show inChart f (Measure.dirac axisCurve) = _
        rw [inChart_dirac, hmap]
  · refine ⟨fun _ => Measure.dirac axisCurve,
      ⟨aemeasurable_zero_measure, aemeasurable_zero_measure, measurable_const.aemeasurable,
        ?_, ?_⟩, ?_⟩
    · rw [Measure.map_zero, ae_zero]
      exact Filter.eventually_bot
    · intro A B _ _
      simp
    · rw [Measure.map_zero, ae_zero]
      exact Filter.eventually_bot

/-- **Clause 1 of node 1.2, given the slit charts.** The body of
`MarkedFamily s (fun _ => geodesic)` (S01), with `CarriesMark` and `RestartsAs` unfolded. -/
theorem clause1_of_chart (s : Side)
    (hch : ∀ x : ℝ, 0 ≤ x → ∀ t : unitInterval, (t : ℝ) < 1 → ChartAt t x) :
    ∀ x : ℝ, 0 ≤ x →
      (∀ a : ℝ, 0 < a → inChart (dilation a) (inChart s.toRight (Measure.dirac axisCurve)) =
        inChart s.toRight (Measure.dirac axisCurve)) ∧
      (IsProbabilityMeasure (inChart s.toRight (Measure.dirac axisCurve)) ∧
        (∀ᵐ c ∂(inChart s.toRight (Measure.dirac axisCurve)),
          IsChord half (pt 0) pole c ∧ volume c.realTrace = 0) ∧
        ∀ S : PrefixStop, S.Valid →
          Conditional ((inChart s.toRight (Measure.dirac axisCurve)).restrict S.live) S.cut
            S.tail (RestartBody x (inChart s.toRight (Measure.dirac axisCurve)))) := by
  intro x hx
  rw [marked_geodesic_eq s hasRep_axis]
  refine ⟨fun a ha => dilation_axis_law ha, inferInstance, ?_,
    fun S hS => restart_axis_of_chart hx (hch x hx) S hS⟩
  rw [ae_dirac_eq, Filter.eventually_pure]
  exact axis_chord

end IGBlueprint.Lib.N1_2
