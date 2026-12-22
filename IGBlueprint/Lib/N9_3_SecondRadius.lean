import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N9_3_CursorFacts
import IGBlueprint.Lib.N9_3_PassBound
import IGBlueprint.Lib.N9_3_DownBound
import IGBlueprint.Lib.N9_3_ReadTurn
import IGBlueprint.Lib.N9_3_TurnDomain
import IGBlueprint.Lib.N9_3_FirstRadius

set_option autoImplicit false

/-! 9.3/48. The second radius estimate. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra
theorem SecondRadius {k : ℝ} (hk : ordinary k) {n : ℕ} {B C a : ℝ}
    (hC : 0 < C) (ha : 0 < a)
    (hstrip : ∀ (w : Word) (s : Side), w.ready →
    (∀ t, 0 ≤ t → avoid k ≤ w.cum s t) →
    (∀ t, 0 ≤ t → w.cum s.opp t ≤ B) →
    ∀ (f : SphereMap) (U : Region), Extended f half U → U ⊆ half →
    ∀ (x : ℂ) (v r : ℝ), 0 < v → v < r/4 → pt x ∉ U →
    Disjoint (pt '' Metric.ball x r) (f '' closure s.opp.physicalRay) →
    (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤ C * (v/r)^a)
    {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/4)) {s : Side} {x : ℝ} (hx : x ∈ s.opp.ray) {u : Wall}
    (hu : u.valid) (hb : u.bounded n B)
    {f : SphereMap} {U : Region}
    (hf : StripChart f U (pt 0) pole) (hU : U ⊆ half) (hs : bank f s = s.physicalRay) :
    let P := (passWord k s u).field k
    P {h | (((upPass k s u h).downArc.map f).finiteTrace ∩ Metric.ball (x:ℂ) (q^2*|x|)).Nonempty} ≤
      ENNReal.ofReal ((2*(n:ℝ)+3) * C * q^a) := by
  intro P
  have h73 := N7_3.n7_3_strict k s u hk hu
  dsimp only at h73
  obtain ⟨_, hP, hgood, hfresh, hfreshd, _⟩ := h73
  haveI : IsProbabilityMeasure P := hP
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h : 0 < s.opp.sign * (0:ℝ) := hx
    simp at h
  have hr : 0 < |x| := abs_pos.2 hx0
  have hfacts := CursorFacts (P := P) (X := Unit) hk s (prior := fun _ => ()) (F := upPass k s u)
    (fun _ => rfl) (fun _ => rfl) (Eventually.of_forall fun _ => hu) hfresh
  have hbd : ∀ᵐ h ∂P, (upPass k s u h).down.data.bounded (n+1) B := by
    filter_upwards [hgood, hfacts] with h hg hf'
    exact DownBound (p := upPass k s u h) hk hg.1 hf' hb
  have hvd : ∀ᵐ h ∂P, (upPass k s u h).down.data.valid := by
    filter_upwards [hgood] with h hg
    exact N7_2Algebra.Wall.valid_flip hg.1.2.2.2.2.2.2.1.1
  obtain ⟨D, hD, G, hG, hread⟩ := ReadTurn s hf.1.1.2 x (q*|x|)
  have hv : 0 < q^2 * |x| := mul_pos (pow_pos hq.1 2) hr
  have hvr : q^2 * |x| < q * |x| / 4 := by
    have h2 : q^2 < q/4 := by
      have := mul_lt_mul_of_pos_left hq.2 hq.1
      rw [pow_two]; linarith
    have := mul_lt_mul_of_pos_right h2 hr
    linarith
  have hchart : ∀ᵐ h ∂P, (upPass k s u h).endHistory ∈ D → ∃ V : Region,
      Extended (G ((upPass k s u h).endHistory)) half V ∧ V ⊆ half ∧ pt (x:ℂ) ∉ V ∧
      Disjoint (pt '' Metric.ball (x:ℂ) (q*|x|))
        (G ((upPass k s u h).endHistory) '' closure s.opp.physicalRay) := by
    filter_upwards [hgood] with h hg hmem
    obtain ⟨hr1, hr2⟩ := hread (upPass k s u h) rfl hg.1
    obtain ⟨⟨V, hV, hVh⟩, hbank⟩ := TurnDomain hf hU hg.1 hr2
    change G (upPass k s u h).endHistory '' closure s.opp.physicalRay ⊆
      ((upPass k s u h).arc.map f).trace at hbank
    refine ⟨V, hV, hVh, ?_, ?_⟩
    · intro h'
      have h1 := N6_6.mem_of_pt_mem_half (hVh h')
      simp [QuantumZipper.H] at h1
    · rw [Set.disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ hcl
      exact (hr1.1 hmem) ⟨w, hbank hcl, hw⟩
  have h2 := PassBound (P := P) (X := ℕ → Curve × Word × Bool × (Sph → Sph)) hk s.opp
    (prior := fun h => (upPass k s u h).endHistory) (F := fun h => (upPass k s u h).down)
    (fun _ => rfl) (fun _ => rfl) hvd hfreshd
    (n := n+1) (B := B) (C := C) (a := a) hbd hC ha hstrip
    (v := q^2 * |x|) (r := q * |x|) (x := (x:ℂ)) hv hvr (D := D) hD (f := G) hG hchart
  have h1 := FirstRadius hk hC ha hstrip hq hx hu hb hf hU hs
  dsimp only at h1
  have eq1 : q^2 * |x| / (q * |x|) = q := by
    have hq0 : q ≠ 0 := hq.1.ne'
    have hr0 : |x| ≠ 0 := hr.ne'
    field_simp
  rw [eq1] at h2
  have hincl : {h | (((upPass k s u h).downArc.map f).finiteTrace ∩
        Metric.ball (x:ℂ) (q^2*|x|)).Nonempty} ≤ᵐ[P]
      ({h | (((upPass k s u h).arc.map f).finiteTrace ∩ Metric.ball (x:ℂ) (q*|x|)).Nonempty} ∪
        {h | (upPass k s u h).endHistory ∈ D ∧
          ((((upPass k s u h).down.arc.map (G ((upPass k s u h).endHistory))).finiteTrace ∩
            Metric.ball (x:ℂ) (q^2*|x|)).Nonempty)} : Set HField) := by
    filter_upwards [hgood] with h hg hit
    obtain ⟨hg1, hg2, _⟩ := hg
    obtain ⟨hr1, hr2⟩ := hread (upPass k s u h) rfl hg1
    by_cases hmem : (upPass k s u h).endHistory ∈ D
    · right
      refine ⟨hmem, ?_⟩
      have htr : (upPass k s u h).down.arc.trace ⊆ closure half := hg2.2.1.2.2
      have hGc : ContinuousOn (G ((upPass k s u h).endHistory)) (closure half) :=
        (hf.1.1.2.comp (N7_3OnePass.retained_chart_continuousOn hg1)
          (fun _ hz => N7_3OnePass.pocket_maps hg1.2.2.2.2.1
            (N7_3Pocket.exchange_mem_closure_half hz))).congr hr2
      have htrace : ((upPass k s u h).downArc.map f).trace =
          ((upPass k s u h).down.arc.map (G ((upPass k s u h).endHistory))).trace := by
        rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hf.1.1.2
            (N7_3OnePass.downArc_in hg1 hg2),
          N7_3Base.curve_trace_map isClosed_closure.isCompact hGc htr,
          N7_3OnePass.downArc_trace hg1 hg2, ← image_comp]
        exact image_congr fun z hz => (hr2 (htr hz)).symm
      have hit' : (pt ⁻¹' ((upPass k s u h).downArc.map f).trace ∩
          Metric.ball (x:ℂ) (q^2*|x|)).Nonempty := hit
      rw [htrace] at hit'
      exact hit'
    · left
      by_contra hno
      exact hmem (hr1.2 hno)
  calc _ ≤ _ := measure_mono_ae hincl
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (((n:ℝ)+1) * C * q^a) +
        ENNReal.ofReal ((((n+1 : ℕ) : ℝ)+1) * C * q^a) := add_le_add h1 h2
    _ = ENNReal.ofReal ((2*(n:ℝ)+3) * C * q^a) := by
      have hqa : 0 < q^a := Real.rpow_pos_of_pos hq.1 a
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      push_cast
      ring

end IGBlueprint.Lib.N9_3
