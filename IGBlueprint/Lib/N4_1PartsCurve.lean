import IGBlueprint.Lib.N4_1PartsDefs
import IGBlueprint.Lib.N17_2Chart

/-! # Node 4.1, the last stretch: the segments of the two launches agree

* `ofRaw_raw_of_end`: a stage whose trace is frozen at its finite lifetime `S` has the path
  `a.segment S` (reparametrization of the clock).
* `through_eq_segment`: stopped at the exit or at death, the path is `a.segment S`.
* `readSeg`: a Borel map on stages that reads the segment of a launch off the cut stage.
* **`segment_eq_of_chart`**: two stages with the same history in the common coordinate have the
  same segment. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Parts

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Cut IGBlueprint.Lib.PathMeasurable
  IGBlueprint.Lib.N6_1

local notation "I" => unitInterval

/-- The raw curve of the segment of a stage with continuous trace. -/
def segRaw (a : Stage) (hc : Continuous a.η) (S : ℝ≥0) : RawCurve :=
  ⟨fun u => pt (a.η ((S : ℝ) * u).toNNReal), (OnePoint.continuous_coe (X := ℂ)).comp (hc.comp
    (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)))⟩

theorem segment_eq_raw (a : Stage) (hc : Continuous a.η) (S : ℝ≥0) :
    a.segment S = Curve.ofRaw (segRaw a hc S) :=
  N1_2.ofFun_eq_ofRaw fun _ => rfl

/-! ### A frozen stage -/

/-- The clock change of a stage that is frozen at `S`. -/
def endψ (S : ℝ≥0) (hS : 0 < S) (v : I) : I :=
  ⟨min (v : ℝ) (S / (1 + S)) / (S * (1 - min (v : ℝ) (S / (1 + S)))), by
    have hS' : (0 : ℝ) < S := hS
    have h1 : (0 : ℝ) < 1 + S := by linarith
    have hτ : (S : ℝ) / (1 + S) < 1 := by rw [div_lt_one h1]; linarith
    have hm : min (v : ℝ) (S / (1 + S)) ≤ S / (1 + S) := min_le_right _ _
    have hm0 : 0 ≤ min (v : ℝ) (S / (1 + S)) := le_min v.2.1 (by positivity)
    have hd : 0 < (S : ℝ) * (1 - min (v : ℝ) (S / (1 + S))) := mul_pos hS' (by linarith)
    refine ⟨div_nonneg hm0 hd.le, (div_le_one hd).2 ?_⟩
    have := (le_div_iff₀ h1).1 hm
    nlinarith⟩

theorem endψ_den {S : ℝ≥0} (hS : 0 < S) (v : I) :
    0 < (S : ℝ) * (1 - min (v : ℝ) (S / (1 + S))) := by
  have hS' : (0 : ℝ) < S := hS
  have h1 : (0 : ℝ) < 1 + S := by linarith
  have hτ : (S : ℝ) / (1 + S) < 1 := by rw [div_lt_one h1]; linarith
  exact mul_pos hS' (by linarith [min_le_right (v : ℝ) (S / (1 + S))])

theorem continuous_endψ {S : ℝ≥0} (hS : 0 < S) : Continuous (endψ S hS) := by
  refine Continuous.subtype_mk ?_ _
  have hm : Continuous fun v : I => min (v : ℝ) ((S : ℝ) / (1 + S)) :=
    continuous_subtype_val.min continuous_const
  exact hm.div (continuous_const.mul (continuous_const.sub hm)) fun v => (endψ_den hS v).ne'

theorem monotone_endψ {S : ℝ≥0} (hS : 0 < S) : Monotone (endψ S hS) := by
  intro v w hvw
  show min (v : ℝ) (S / (1 + S)) / (S * (1 - min (v : ℝ) (S / (1 + S)))) ≤
    min (w : ℝ) (S / (1 + S)) / (S * (1 - min (w : ℝ) (S / (1 + S))))
  have hm : min (v : ℝ) ((S : ℝ) / (1 + S)) ≤ min (w : ℝ) (S / (1 + S)) :=
    min_le_min_right _ hvw
  have hS' : (0 : ℝ) < S := hS
  rw [div_le_div_iff₀ (endψ_den hS v) (endψ_den hS w)]
  nlinarith

theorem endψ_zero {S : ℝ≥0} (hS : 0 < S) : endψ S hS 0 = 0 := by
  have h : min (0 : ℝ) ((S : ℝ) / (1 + S)) = 0 := min_eq_left (by positivity)
  exact Subtype.ext (by simp [endψ, h])

theorem endψ_of_ge {S : ℝ≥0} (hS : 0 < S) {v : I} (hv : (S : ℝ) / (1 + S) ≤ v) :
    endψ S hS v = 1 := by
  have hS' : (0 : ℝ) < S := hS
  have h1 : (0 : ℝ) < 1 + S := by linarith
  refine Subtype.ext ?_
  show min (v : ℝ) (S / (1 + S)) / (S * (1 - min (v : ℝ) (S / (1 + S)))) = 1
  rw [min_eq_right hv]
  field_simp
  ring

theorem endψ_one {S : ℝ≥0} (hS : 0 < S) : endψ S hS 1 = 1 := by
  have hS' : (0 : ℝ) < S := hS
  have h1 : (0 : ℝ) < 1 + S := by linarith
  refine endψ_of_ge hS ?_
  show (S : ℝ) / (1 + S) ≤ 1
  rw [div_le_one h1]; linarith

/-- **A stage frozen at its finite lifetime `S` has the path `a.segment S`.** -/
theorem ofRaw_raw_of_end {a : Stage} (ha : a ∈ good) {S : ℝ≥0} (hl : a.life = (S : ℝ≥0∞))
    (hfr : ∀ t, S ≤ t → a.η t = a.η S) : Curve.ofRaw (raw a) = a.segment S := by
  have hend : a.endPoint = pt (a.η S) := by
    unfold Stage.endPoint
    rw [hl, ite_eq_right ENNReal.coe_ne_top, ENNReal.toNNReal_coe]
  have hraw : ∀ u : I, raw a u = a.fromTime u := fun u => by rw [raw_apply, ite_eq_left ha]
  rw [segment_eq_raw a ha.1]
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ S from bot_le) with h0 | hS
  · congr 1
    ext u
    show raw a u = pt (a.η ((S : ℝ) * u).toNNReal)
    have hz : ((S : ℝ) * u).toNNReal = S := by rw [← h0]; simp
    rw [hz, hraw]
    by_cases hu : (u : ℝ) < 1
    · rw [fromTime_lt a hu, hfr _ (by rw [← h0]; exact bot_le)]
    · unfold Stage.fromTime
      rw [ite_eq_right hu, hend]
  · rw [← ofRaw_compRaw (f := segRaw a ha.1 S) (continuous_endψ hS) (monotone_endψ hS)
      (endψ_zero hS) (endψ_one hS)]
    congr 1
    ext u
    show raw a u = pt (a.η ((S : ℝ) * (endψ S hS u : ℝ)).toNNReal)
    have hS' : (0 : ℝ) < S := hS
    have h1 : (0 : ℝ) < 1 + S := by linarith
    rw [hraw]
    by_cases hu : (u : ℝ) ≤ S / (1 + S)
    · have hτ : (S : ℝ) / (1 + S) < 1 := by rw [div_lt_one h1]; linarith
      have hu1 : (u : ℝ) < 1 := lt_of_le_of_lt hu hτ
      rw [fromTime_lt a hu1]
      congr 3
      show (u : ℝ) / (1 - u) =
        S * (min (u : ℝ) (S / (1 + S)) / (S * (1 - min (u : ℝ) (S / (1 + S)))))
      rw [min_eq_left hu]
      have h3 : (1 : ℝ) - u ≠ 0 := by linarith
      field_simp
    · rw [endψ_of_ge hS (not_le.1 hu).le]
      have hz : ((S : ℝ) * ((1 : I) : ℝ)).toNNReal = S := by simp
      rw [hz]
      by_cases hu1 : (u : ℝ) < 1
      · rw [fromTime_lt a hu1, hfr]
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg u.2.1 (by linarith)),
          le_div_iff₀ (by linarith)]
        have := (div_lt_iff₀ h1).1 (not_le.1 hu)
        linarith
      · unfold Stage.fromTime
        rw [ite_eq_right hu1, hend]

/-- The path of the cut stage is the segment of the stage. -/
theorem ofRaw_raw_cutSt {a : Stage} (hc : Continuous a.η) (S : ℝ≥0) :
    Curve.ofRaw (raw (cutSt a S)) = a.segment S := by
  rw [ofRaw_raw_of_end (a := cutSt a S) (good_stopSt hc S) (S := S) rfl fun t ht => ?_]
  · unfold Stage.segment
    refine N17_2Chart.ofFun_congr fun u => ?_
    show pt (a.η (min S ((S : ℝ) * u).toNNReal)) = _
    rw [min_eq_right]
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right S.2 u.2.2
  · show a.η (min S t) = a.η (min S S)
    rw [min_eq_left ht, min_self]

/-! ### The stopped path -/

/-- The reparametrization `v ↦ v / (1 + S (1 − v))` of `[0, 1]`. -/
def exitψ (S : ℝ≥0) (v : I) : I :=
  ⟨(v : ℝ) / (1 + S * (1 - v)), by
    have hv0 := v.2.1
    have hv1 := v.2.2
    have hs := S.2
    have hd : 0 < 1 + (S : ℝ) * (1 - v) := by nlinarith
    refine ⟨div_nonneg hv0 hd.le, (div_le_one hd).2 ?_⟩
    nlinarith⟩

theorem exitψ_den (S : ℝ≥0) (v : I) : 0 < 1 + (S : ℝ) * (1 - v) := by
  have hv1 := v.2.2
  have hs := S.2
  nlinarith

theorem continuous_exitψ (S : ℝ≥0) : Continuous (exitψ S) := by
  refine Continuous.subtype_mk ?_ _
  exact Continuous.div continuous_subtype_val
    (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_subtype_val)))
    fun v => (exitψ_den S v).ne'

theorem monotone_exitψ (S : ℝ≥0) : Monotone (exitψ S) := by
  intro v w hvw
  show (v : ℝ) / (1 + S * (1 - v)) ≤ (w : ℝ) / (1 + S * (1 - w))
  rw [div_le_div_iff₀ (exitψ_den S v) (exitψ_den S w)]
  have hvw' : (v : ℝ) ≤ w := hvw
  have hs := S.2
  nlinarith

/-- The path stopped on its first visit of `U` is the segment up to that time. -/
theorem through_eq_segment_of_mem {a : Stage} (ha : a ∈ good) {U : Set Sph} {S : ℝ≥0}
    (hsU : pt (a.η S) ∈ U) (hbefore : ∀ r < S, pt (a.η r) ∉ U) :
    a.path.through U = a.segment S := by
  have hs0 : (0 : ℝ) ≤ S := S.2
  have h1s : (0 : ℝ) < 1 + S := by linarith
  set τ : I := ⟨(S : ℝ) / (1 + S), div_nonneg hs0 h1s.le,
    (div_le_one h1s).2 (by linarith)⟩ with hτdef
  have hτ1 : (τ : ℝ) < 1 := by
    show (S : ℝ) / (1 + S) < 1
    rw [div_lt_one h1s]; linarith
  have hτs : ((τ : ℝ) / (1 - τ)).toNNReal = S := by
    have e : (τ : ℝ) / (1 - τ) = S := by
      show (S : ℝ) / (1 + S) / (1 - S / (1 + S)) = S
      field_simp
      ring
    rw [e, Real.toNNReal_coe]
  have hA : ∀ u : I, u < τ → raw a u ∉ U := by
    intro u hu
    have hu' : (u : ℝ) < S / (1 + S) := hu
    have hu1 : (u : ℝ) < 1 := hu'.trans hτ1
    rw [raw_apply, ite_eq_left ha, fromTime_lt a hu1]
    refine hbefore _ ?_
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (div_nonneg u.2.1 (by linarith)),
      div_lt_iff₀ (by linarith)]
    have := (lt_div_iff₀ h1s).1 hu'
    linarith
  have hB : raw a τ ∈ U := by
    rw [raw_apply, ite_eq_left ha, fromTime_lt a hτ1, hτs]
    exact hsU
  rw [path_eq_raw ha, through_ofRaw _ hA (Or.inl hB), segment_eq_raw a ha.1]
  have hcut : N6_1C.cut.curry (raw a, τ) = compRaw (segRaw a ha.1 S) (continuous_exitψ S) := by
    ext v
    show raw a (N6_1C.tmul τ v) = pt (a.η ((S : ℝ) * (exitψ S v : ℝ)).toNNReal)
    have htv : ((N6_1C.tmul τ v : I) : ℝ) = S / (1 + S) * v := rfl
    have htv1 : ((N6_1C.tmul τ v : I) : ℝ) < 1 := lt_of_le_of_lt (tmul_le τ v) hτ1
    rw [raw_apply, ite_eq_left ha, fromTime_lt a htv1, htv]
    congr 3
    show S / (1 + S) * (v : ℝ) / (1 - S / (1 + S) * v) = S * ((v : ℝ) / (1 + S * (1 - v)))
    have hv := v.2.2
    have hd2 : (1 : ℝ) + S - S * v ≠ 0 := by nlinarith
    have hd3 : (1 : ℝ) + S * (1 - v) ≠ 0 := (exitψ_den S v).ne'
    have hd' : (1 : ℝ) - S / (1 + S) * v = (1 + S - S * v) / (1 + S) := by
      field_simp
    rw [hd', div_mul_eq_mul_div, div_div_div_cancel_right₀ h1s.ne', mul_div_assoc']
    congr 1
    ring
  rw [hcut, ofRaw_compRaw (continuous_exitψ S) (monotone_exitψ S)
    (Subtype.ext (by simp [exitψ])) (Subtype.ext (by simp [exitψ]))]

/-- **Stopped at the exit or at death, the path is the segment up to that time.** -/
theorem through_eq_segment {N : Nest} {A : Launch} {a : Stage} (ha : a.generated) {S : ℝ≥0}
    (hS : StopAt N A a S) : a.path.through (A.embed '' N.inner.edge.trace) = a.segment S := by
  have hg : a ∈ good := good_of_generated ha
  by_cases hE : pt (a.η S) ∈ A.embed '' N.inner.edge.trace
  · exact through_eq_segment_of_mem hg hE hS.before
  · have hl : a.life = (S : ℝ≥0∞) := (hS.last.resolve_left hE).symm
    have hfr : ∀ t, S ≤ t → a.η t = a.η S := fun t ht => by
      have h := ha.2.2.1 t (by rw [hl]; exact_mod_cast ht)
      rw [h, hl, ENNReal.toNNReal_coe]
    rw [path_eq_raw hg, through_ofRaw (raw a) (τ := 1) (fun u hu => ?_) (Or.inr rfl)]
    · rw [← ofRaw_raw_of_end hg hl hfr]
      congr 1
      ext v
      show raw a (N6_1C.tmul 1 v) = raw a v
      congr 1
      exact Subtype.ext (one_mul (v : ℝ))
    · have hu1 : (u : ℝ) < 1 := hu
      rw [raw_apply, ite_eq_left hg, fromTime_lt a hu1]
      rcases lt_or_ge ((u : ℝ) / (1 - u)).toNNReal S with h | h
      · exact hS.before _ h
      · rw [hfr _ h]; exact hE

/-! ### Reading the segment in the common coordinate -/

/-- The inverse of the embedding of a launch. -/
abbrev inv (N : Nest) (A : Launch) : SphereMap :=
  InverseOn A.embed (closure (onSphere N.outer.inside))

/-- The segment of a launch, read off a stage that is already cut. -/
def readSeg (N : Nest) (A : Launch) (a : Stage) : Curve :=
  open scoped Classical in
  if (Curve.ofRaw (raw a)).trace ⊆ A.embed '' closure (onSphere N.inner.inside) then
    (Curve.ofRaw (raw a)).map (inv N A)
  else Curve.ofRaw (ContinuousMap.const _ pole)

variable {N : Nest} {A B : Launch}

theorem measurable_readSeg (hN : N.valid) (hA : A.valid N) : Measurable (readSeg N A) := by
  classical
  have hK := isCompact_F hN hA
  have hS := (N17_2Chart.isClosed_traceIn hK.isClosed).measurableSet
  have hm : Measurable (Set.piecewise
      {c : Curve | c.trace ⊆ A.embed '' closure (onSphere N.inner.inside)}
      (fun c => c.map (inv N A)) fun _ => Curve.ofRaw (ContinuousMap.const _ pole)) :=
    (N17_2Chart.continuousOn_map hK (continuousOn_inverseOn hN hA)).measurable_piecewise
      continuousOn_const hS
  convert hm.comp measurable_path' using 1
  funext a
  unfold readSeg
  simp only [Function.comp, Set.piecewise, mem_ofPred_eq]

/-- The trace of a segment in terms of its raw curve. -/
theorem segment_subset {a : Stage} (hc : Continuous a.η) {S : ℝ≥0} {K : Set Sph}
    (hK : IsClosed K) (h : ∀ t ≤ S, pt (a.η t) ∈ K) :
    (∀ u, segRaw a hc S u ∈ K) ∧ (a.segment S).trace ⊆ K := by
  have h1 : ∀ u, segRaw a hc S u ∈ K := fun u => by
    refine h _ ?_
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right S.2 u.2.2
  refine ⟨h1, ?_⟩
  rw [segment_eq_raw a hc]
  rintro _ ⟨t, ht, rfl⟩
  rw [show (Curve.ofRaw (segRaw a hc S)).run t = (Curve.ofRaw (segRaw a hc S)).rep ⟨t, ht⟩ from
    N17_2Chart.run_coe _ ⟨t, ht⟩]
  refine N17_2Chart.mem_of_approx hK (fun ε hε => ⟨segRaw a hc S, h1, ?_⟩) _
  rw [← CurveBorel.fd_ofRaw, N17_2Chart.ofRaw_rep]
  exact (dist_self (Curve.ofRaw (segRaw a hc S))).trans_lt hε

/-- **On a cut stage the reading map gives the segment of the launch.** -/
theorem readSeg_cutSt (hN : N.valid) (hA : A.valid N) {a : Stage} (ha : a.generated) {S : ℝ≥0}
    (hS : StopAt N A a S)
    (ht : ∀ t ≤ S, pt (a.η t) ∈ A.embed '' closure (onSphere N.inner.inside)) :
    readSeg N A (cutSt a S) = A.segment N a.path := by
  have hc : Continuous a.η := N4_3Start.eta_continuous ha
  unfold readSeg
  rw [ofRaw_raw_cutSt hc S, ite_eq_left (segment_subset hc (isCompact_F hN hA).isClosed ht).2,
    ← through_eq_segment ha hS]
  rfl

/-- The inverse of the embedding on the inner cap. -/
theorem inv_embed (hN : N.valid) (hA : A.valid N) {p : Sph}
    (hp : p ∈ closure (onSphere N.inner.inside)) : inv N A (A.embed p) = p := by
  have hp' := closure_inner_subset hN hp
  have hex : ∃ y, y ∈ closure (onSphere N.outer.inside) ∧ A.embed y = A.embed p := ⟨p, hp', rfl⟩
  have hs := Classical.epsilon_spec hex
  exact hA.2.2.2.1 hs.1 hp' hs.2

/-- The path of `B` up to `s S` stays in the image of the closed inner cap. -/
theorem ImageChart.trace_image {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
    {f : ℝ≥0 → ℂ → ℂ} (h : ImageChart N A B l r K a b S s f) :
    ∀ u ≤ s S, pt (b.η u) ∈ B.embed '' closure (onSphere N.inner.inside) := fun u hu => by
  have hiv := intermediate_value_Icc (show (0 : ℝ≥0) ≤ S from bot_le)
    (h.cont.mono fun t ht => ht.2)
  rw [h.zero] at hiv
  obtain ⟨t, ht, rfl⟩ := hiv ⟨bot_le, hu⟩
  obtain ⟨p, hp, -, h1⟩ := h.trace t ht.2
  exact ⟨p, hp, h1.symm⟩

/-- **The same history gives the same segment.** -/
theorem segment_eq_of_chart (hN : N.valid) (hA : A.valid N) (hB : B.valid N) {l r K : ℝ}
    {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0} {f : ℝ≥0 → ℂ → ℂ} (ha : a.generated)
    (hb : b.generated) (h : ImageChart N A B l r K a b S s f) (hSA : StopAt N A a S)
    (hSB : StopAt N B b (s S)) : A.segment N a.path = B.segment N b.path := by
  have hca : Continuous a.η := N4_3Start.eta_continuous ha
  have hcb : Continuous b.η := N4_3Start.eta_continuous hb
  have hKA := isCompact_F hN hA
  have hKB := isCompact_F hN hB
  have hmono : MonotoneOn s (Iic S) := h.mono.monotoneOn
  have htA : ∀ t ≤ S, pt (a.η t) ∈ A.embed '' closure (onSphere N.inner.inside) := fun t ht => by
    obtain ⟨p, hp, h1, -⟩ := h.trace t ht
    exact ⟨p, hp, h1.symm⟩
  have htB := h.trace_image
  obtain ⟨hrA, -⟩ := segment_subset hca hKA.isClosed htA
  obtain ⟨hrB, -⟩ := segment_subset hcb hKB.isClosed htB
  show (a.path.through (A.embed '' N.inner.edge.trace)).map (inv N A) =
    (b.path.through (B.embed '' N.inner.edge.trace)).map (inv N B)
  rw [through_eq_segment ha hSA, through_eq_segment hb hSB, segment_eq_raw a hca,
    segment_eq_raw b hcb, N17_2Chart.map_ofRaw hKA hrA (continuousOn_inverseOn hN hA),
    N17_2Chart.map_ofRaw hKB hrB (continuousOn_inverseOn hN hB)]
  have key : ∀ t ≤ S, inv N A (pt (a.η t)) = inv N B (pt (b.η (s t))) := fun t ht => by
    obtain ⟨p, hp, h1, h2⟩ := h.trace t ht
    rw [h1, h2, inv_embed hN hA hp, inv_embed hN hB hp]
  have hle : ∀ u : I, ((S : ℝ) * u).toNNReal ≤ S := fun u => by
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right S.2 u.2.2
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ S from bot_le) with h0 | hS
  · congr 1
    ext u
    show inv N A (pt (a.η ((S : ℝ) * u).toNNReal)) =
      inv N B (pt (b.η ((s S : ℝ) * u).toNNReal))
    have e1 : ((S : ℝ) * u).toNNReal = 0 := by rw [← h0]; simp
    have e2 : ((s S : ℝ) * u).toNNReal = 0 := by rw [← h0, h.zero]; simp
    rw [e1, e2, key 0 bot_le, h.zero]
  · have hsS : 0 < s S := by
      have := h.mono (show (0 : ℝ≥0) ∈ Iic S from hS.le) (mem_Iic.2 (le_refl S)) hS
      rwa [h.zero] at this
    have hsS' : (0 : ℝ) < s S := hsS
    let ψ : I → I := fun u => ⟨(s ((S : ℝ) * u).toNNReal : ℝ) / s S,
      div_nonneg (s _).2 hsS'.le, (div_le_one hsS').2 (by
        exact_mod_cast hmono (hle u) (mem_Iic.2 (le_refl S)) (hle u))⟩
    have hψc : Continuous ψ := by
      refine Continuous.subtype_mk (Continuous.div_const ?_ _) _
      refine NNReal.continuous_coe.comp (h.cont.comp_continuous ?_ hle)
      exact continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)
    have hψm : Monotone ψ := fun u v huv => by
      show (s ((S : ℝ) * u).toNNReal : ℝ) / s S ≤ (s ((S : ℝ) * v).toNNReal : ℝ) / s S
      refine div_le_div_of_nonneg_right ?_ hsS'.le
      exact_mod_cast hmono (hle u) (hle v) (Real.toNNReal_le_toNNReal
        (mul_le_mul_of_nonneg_left huv S.2))
    have hψ0 : ψ 0 = 0 := Subtype.ext (by simp [ψ, h.zero])
    have hψ1 : ψ 1 = 1 := Subtype.ext (by simp [ψ, div_self hsS'.ne'])
    rw [← ofRaw_compRaw (f := N17_2Chart.comp (inv N B) (segRaw b hcb (s S))
      (continuousOn_inverseOn hN hB) hrB) hψc hψm hψ0 hψ1]
    congr 1
    ext u
    show inv N A (pt (a.η ((S : ℝ) * u).toNNReal)) =
      inv N B (pt (b.η ((s S : ℝ) * ((s ((S : ℝ) * u).toNNReal : ℝ) / s S)).toNNReal))
    rw [mul_div_cancel₀ _ hsS'.ne', Real.toNNReal_coe]
    exact key _ (hle u)

end IGBlueprint.Lib.N4_1Parts
