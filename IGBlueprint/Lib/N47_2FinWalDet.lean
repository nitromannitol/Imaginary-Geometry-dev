import IGBlueprint.Lib.N15_1Repeat
import IGBlueprint.Lib.N15_1Ret
import IGBlueprint.Lib.N17_1FinFrame
import IGBlueprint.Lib.N6_3FinFront
import IGBlueprint.Lib.N4_5ZF
import IGBlueprint.Lib.StrongMarkovConcat

/-!
# Node 47.2, the frontier order from conditions on the three curves

`Tri L R T`: conditions on the two walks `L`, `R` and the inner chord `T` which are analytic or coanalytic. They give the
frontier order `frontierOrder L R (T.map exchange)` (`Tri.order`). The proof is the deterministic part of node 15.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_1 IGBlueprint.Lib.N16_1Fin
open InteractingSLE InteractingSLE.Theorem14

/-- The conditions on the two walks and the inner chord. -/
structure Tri (L R T : Curve) : Prop where
  nice : ∃ a : Stage, Nice a ∧ a.path = T
  sL : L.Simple
  sR : R.Simple
  hL : halfChord L
  hR : halfChord R
  same : ∀ x ∈ L.trace ∩ R.trace, ∀ y ∈ L.trace ∩ R.trace, L.precedes x y ↔ R.precedes x y
  noArc : ∀ d : Curve, d.Simple → ¬ d.trace ⊆ L.trace ∩ R.trace
  thin : ∀ x y : ℝ, x < y → y < 0 → ∃ z ∈ Icc x y, realPt z ∉ R.trace
  backL : BackwardsOn (T.map exchange) L
  backR : BackwardsOn (T.map exchange) R
  rough : NoSimplePiece T
  once : ∀ x ∈ L.trace ∩ R.trace, (T.map exchange).visits x = 1
  offR : (T.map exchange).finiteTrace ∩ rightSideOf R.finiteTrace = ∅
  offL : (T.map exchange).finiteTrace ∩ leftSideOf L.finiteTrace = ∅

theorem pt_value' {q : Sph} (h : q ≠ pole) : pt (value q) = q := by
  induction q using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

/-- A simple chord of the half-plane is the chord of a proper curve from `0`. -/
theorem exists_proper {c : Curve} (hs : c.Simple) (hh : halfChord c) :
    ∃ (γ : ℝ≥0 → ℂ) (hγ : Supp9B.IsProperCurve γ), γ 0 = 0 ∧ chordOf hγ = c := by
  obtain ⟨h0, h1, h2⟩ := hh
  have hne : ∀ t : ℝ≥0, c.run (tauI t) ≠ pole := fun t h => by
    have h3 := hs (tauI t).2 (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩) (h.trans h1.symm)
    exact (tau_lt_one t).ne h3
  have hpt : ∀ t : ℝ≥0, pt (value (c.run (tauI t))) = c.run (tauI t) := fun t => pt_value' (hne t)
  have hcr := N17_2Window.continuous_run c
  have hτ : Continuous fun t : ℝ≥0 => (tauI t : ℝ) := by
    show Continuous fun t : ℝ≥0 => (t : ℝ) / (1 + t)
    exact NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe) fun t => by positivity
  have hγc : Continuous fun t : ℝ≥0 => value (c.run (tauI t)) := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    refine (hcr.comp hτ).congr fun t => (hpt t).symm
  have hτ1 : Tendsto (fun t : ℝ≥0 => (tauI t : ℝ)) atTop (𝓝 1) := by
    have h3 : Tendsto (fun t : ℝ≥0 => 1 - (1 + (t : ℝ))⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ((tendsto_atTop_add_const_left _ _ (NNReal.tendsto_coe_atTop.2 tendsto_id)).inv_tendsto_atTop)
    rw [sub_zero] at h3
    refine h3.congr fun t => ?_
    show 1 - (1 + (t : ℝ))⁻¹ = (t : ℝ) / (1 + t)
    have : (1 + (t : ℝ)) ≠ 0 := by positivity
    field_simp
    ring
  have hγ : Supp9B.IsProperCurve fun t : ℝ≥0 => value (c.run (tauI t)) := by
    refine ⟨hγc, fun s t hst => ?_, fun t => ?_, ?_⟩
    · have h3 : c.run (tauI s) = c.run (tauI t) := by rw [← hpt s, ← hpt t]; exact congrArg pt hst
      exact tau_strictMono.injective (Subtype.ext (hs (tauI s).2 (tauI t).2 h3))
    · refine N6_3Fin.closure_half_coe ?_
      rw [hpt]
      exact h2 ⟨_, (tauI t).2, rfl⟩
    · rw [tendsto_norm_atTop_iff_cobounded, Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact,
        ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
      have h3 : Tendsto (fun t : ℝ≥0 => c.run (tauI t)) atTop (𝓝 pole) := by
        rw [← h1]
        exact (hcr.tendsto 1).comp hτ1
      exact h3.congr fun t => (hpt t).symm
  have hγ0 : value (c.run (tauI 0)) = 0 := by
    have h3 : (tauI 0 : ℝ) = 0 := by show ((0 : ℝ≥0) : ℝ) / (1 + (0 : ℝ≥0)) = 0; simp
    rw [h3, show c.run 0 = pt 0 from h0]
    rfl
  refine ⟨_, hγ, hγ0, N17_1Fin.chord_ext (chordOf_simple hγ) hs (chordOf_halfChord hγ hγ0) ⟨h0, h1, h2⟩ ?_⟩
  rw [chordOf_finiteTrace]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (tauI t).2, (hpt t).symm⟩
  · rintro ⟨u, hu, hz⟩
    have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun h3 => by
      rw [h3, show c.run 1 = pole from h1] at hz
      exact OnePoint.infty_ne_coe z hz
    obtain ⟨t, ht⟩ := tau_surj hu.1 hu1
    refine ⟨t, OnePoint.coe_injective ((hpt t).trans ?_)⟩
    rw [ht]
    exact hz

variable {a : Stage}

/-- A path which runs along no simple curve has a trace which runs along no simple arc. -/
theorem not_simple_interval (h : Nice a) (hT : NoSimplePiece a.path) : GB10.NoSimpleArcInterval a.η ⊤ := by
  intro s t hst _ A ⟨α, hα, hαi, hαA⟩ hsub
  have hgd := PathMeasurable.good_of_generated h.1
  have hL := StrongMarkov.clock_raw_pos hgd h.2.1 h.1.1.1
  have hr : ∀ w : unitInterval, a.path.run (N4_3Rep.Phi (PathMeasurable.raw a) w) = PathMeasurable.raw a w := fun w => by
    rw [PathMeasurable.path_eq_raw hgd]
    exact run_ofRaw_Phi hL w
  have hτ : ∀ r : ℝ≥0, PathMeasurable.raw a (tauI r) = pt (a.η r) := fun r => N4_5ZF.raw_par h.1 r
  have hm := N4_3Rep.Phi_mono (PathMeasurable.raw a)
  have hle : N4_3Rep.Phi (PathMeasurable.raw a) (tauI s) ≤ N4_3Rep.Phi (PathMeasurable.raw a) (tauI t) :=
    hm (tau_strictMono hst).le
  have hlt : N4_3Rep.Phi (PathMeasurable.raw a) (tauI s) < N4_3Rep.Phi (PathMeasurable.raw a) (tauI t) := by
    refine lt_of_le_of_ne hle fun he => eta_grows h.trace h.2.2.1 h.2.2.2 hst ENNReal.coe_lt_top ?_
    rintro _ ⟨r, hr1, rfl⟩
    refine Or.inl ⟨s, ⟨zero_le, le_rfl⟩, OnePoint.coe_injective ?_⟩
    have h1 := hm (tau_strictMono.monotone hr1.1)
    have h2 := hm (tau_strictMono.monotone hr1.2)
    show pt (a.η s) = pt (a.η r)
    rw [← hτ, ← hτ, ← hr, ← hr, le_antisymm h1 (h2.trans he.ge)]
  have hv : (N4_3Rep.Phi (PathMeasurable.raw a) (tauI t) : ℝ) < 1 := by
    refine lt_of_le_of_ne (N4_3Rep.Phi (PathMeasurable.raw a) (tauI t)).2.2 fun he => ?_
    have h1 : N4_3Rep.Phi (PathMeasurable.raw a) (tauI t) = N4_3Rep.Phi (PathMeasurable.raw a) 1 :=
      Subtype.ext (he.trans (congrArg Subtype.val (N4_3Rep.Phi_one _ hL)).symm)
    have h2 := N4_3Rep.eq_of_Phi_eq _ hL h1
    have h3 : PathMeasurable.raw a 1 = pole := by
      have := StrongMarkov.raw_one hgd h.2.1
      rwa [projIcc_right] at this
    rw [hτ, h3] at h2
    exact OnePoint.coe_ne_infty _ h2
  let p : RawCurve := ⟨fun u : unitInterval => pt (α u), OnePoint.continuous_coe.comp
    (hα.comp_continuous continuous_subtype_val Subtype.prop)⟩
  have hp : Function.Injective p := fun u v he => Subtype.ext (hαi u.2 v.2 (OnePoint.coe_injective he))
  refine hT _ _ (N4_3Rep.Phi (PathMeasurable.raw a) (tauI s)).2.1 hlt hv (Curve.ofRaw p) (N4_5B.simple_ofRaw hp) ?_
  rw [trace_part _ (N4_3Rep.Phi (PathMeasurable.raw a) (tauI s)).2.1 hlt.le hv.le]
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : x ∈ unitInterval := ⟨(N4_3Rep.Phi _ (tauI s)).2.1.trans hx.1, hx.2.trans hv.le⟩
  obtain ⟨w, hw⟩ := N4_3Rep.Phi_surj _ hL ⟨x, hx0⟩
  have key : ∃ r ∈ Icc s t, a.path.run x = pt (a.η r) := by
    have hxw : x = N4_3Rep.Phi (PathMeasurable.raw a) w := (congrArg Subtype.val hw).symm
    have hw1 : (w : ℝ) < 1 := by
      refine lt_of_le_of_ne w.2.2 fun he => ?_
      have h1 : w = 1 := Subtype.ext he
      rw [hxw, h1, N4_3Rep.Phi_one _ hL] at hx
      exact absurd hx.2 (not_le.2 hv)
    obtain ⟨r, hr0⟩ := tau_surj w.2.1 hw1
    have hr0' : tauI r = w := Subtype.ext hr0
    have hxr : a.path.run x = pt (a.η r) := by rw [hxw, hr, ← hr0', hτ]
    rcases le_total s r with h1 | h1
    · rcases le_total r t with h2 | h2
      · exact ⟨r, ⟨h1, h2⟩, hxr⟩
      · refine ⟨t, ⟨hst.le, le_rfl⟩, ?_⟩
        have h3 := hm (tau_strictMono.monotone h2)
        have h4 : x = N4_3Rep.Phi (PathMeasurable.raw a) (tauI t) :=
          le_antisymm hx.2 (by rw [hxw, ← hr0']; exact h3)
        rw [h4, hr, hτ]
    · refine ⟨s, ⟨le_rfl, hst.le⟩, ?_⟩
      have h3 := hm (tau_strictMono.monotone h1)
      have h4 : x = N4_3Rep.Phi (PathMeasurable.raw a) (tauI s) :=
        le_antisymm (by rw [hxw, ← hr0']; exact h3) hx.1
      rw [h4, hr, hτ]
  obtain ⟨r, hr1, hr2⟩ := key
  rw [hr2]
  obtain ⟨u, hu, hue⟩ : a.η r ∈ α '' Icc 0 1 := hαA ▸ hsub ⟨r, hr1, rfl⟩
  exact N17_2Ends.range_subset_trace_ofRaw p ⟨⟨u, hu⟩, congrArg pt hue⟩

end IGBlueprint.Lib.N47_2Fin.Wal
