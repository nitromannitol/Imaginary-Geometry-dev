import IGBlueprint.Lib.N79_1CovKer

/-!
# The corner at the exit of a pocket: the event

`Evt y F K c d`: the curve `d`, seen from `y`, meets `c` at a point which `c` visits before it meets `K`, and `d` stays in `F` until then. For closed sets
`F`, `K` this is a Borel event (`measurableSet_evt`). `evt_of_rch`: it holds for a curve `d` as in `exit_kernel` when `F` is a neighbourhood of the exit.
`exists_bases`: base points near the exit whose real points are rational seen from `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin

local notation "I" => unitInterval

variable {p : Pocket} {c d : Curve} {y R : ℝ} {F K : Set Sph}

/-- The curve `d` meets `c` before `c` meets `K`, and stays in `F` until then. -/
def Evt (y : ℝ) (F K : Set Sph) (c d : Curve) : Prop :=
  ∃ q : ℚ, (∀ r : I, (r:ℝ) ≤ q → c.rep r ∉ K) ∧
    ∃ t r : I, (r:ℝ) ≤ q ∧ translate y (d.rep t) = c.rep r ∧ ∀ u : I, u ≤ t → translate y (d.rep u) ∈ F

theorem measurableSet_evt (y : ℝ) (hF : IsClosed F) (hK : IsClosed K) : MeasurableSet {z : Curve × Curve | Evt y F K z.1 z.2} := by
  have hct := N5_2.continuous_translate (y : ℂ)
  have hrep : Measurable fun z : Curve × Curve => (z.1.rep, z.2.rep) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk (CurveRepMeasurable.measurable_rep.comp measurable_snd)
  have hc1 : Continuous fun z : (RawCurve × RawCurve) × I => z.1.1 z.2 := (continuous_fst.comp continuous_fst).eval continuous_snd
  have hc2 : Continuous fun z : (RawCurve × RawCurve) × I => translate y (z.1.2 z.2) := hct.comp ((continuous_snd.comp continuous_fst).eval continuous_snd)
  have e : {z : Curve × Curve | Evt y F K z.1 z.2} = ⋃ q : ℚ, (fun z : Curve × Curve => (z.1.rep, z.2.rep)) ⁻¹'
      ((Prod.fst '' {z : (RawCurve × RawCurve) × I | (z.2:ℝ) ≤ q ∧ z.1.1 z.2 ∈ K})ᶜ ∩
        {z : RawCurve × RawCurve | ∃ t : I, (z, t) ∈ {z : (RawCurve × RawCurve) × I | ∃ r : I, (r:ℝ) ≤ q ∧ translate y (z.1.2 z.2) = z.1.1 r} ∧
          ∀ u : I, u ≤ t → (z, u) ∈ {z : (RawCurve × RawCurve) × I | translate y (z.1.2 z.2) ∈ F}}) := by
    ext z
    constructor
    · rintro ⟨q, h1, t, r, h2, h3, h4⟩
      refine mem_iUnion.2 ⟨q, ?_, t, ⟨r, h2, h3⟩, h4⟩
      rintro ⟨⟨a, r⟩, ⟨h5, h6⟩, he⟩
      have he' : a = (z.1.rep, z.2.rep) := he
      subst he'
      exact h1 r h5 h6
    · intro h
      obtain ⟨q, h1, t, ⟨r, h2, h3⟩, h4⟩ := mem_iUnion.1 h
      exact ⟨q, fun r h5 h6 => h1 ⟨((z.1.rep, z.2.rep), r), ⟨h5, h6⟩, rfl⟩, t, r, h2, h3, h4⟩
  rw [e]
  refine MeasurableSet.iUnion fun q => hrep (MeasurableSet.inter ?_ ?_)
  · refine (isClosedMap_fst_of_compactSpace _ (IsClosed.inter ?_ (hK.preimage hc1))).measurableSet.compl
    exact isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  · refine (N62_6Fin.Qk.isClosed_til ?_ (hF.preimage hc2)).measurableSet
    have e : {z : (RawCurve × RawCurve) × I | ∃ r : I, (r:ℝ) ≤ q ∧ translate y (z.1.2 z.2) = z.1.1 r} =
        Prod.fst '' {z : ((RawCurve × RawCurve) × I) × I | (z.2:ℝ) ≤ q ∧ translate y (z.1.1.2 z.1.2) = z.1.1.1 z.2} := by
      ext z; constructor
      · rintro ⟨r, hr⟩; exact ⟨(z, r), hr, rfl⟩
      · rintro ⟨⟨z', r⟩, hr, rfl⟩; exact ⟨r, hr⟩
    rw [e]
    refine isClosedMap_fst_of_compactSpace _ ((isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter (isClosed_eq (hc2.comp continuous_fst) ?_))
    exact (continuous_fst.comp (continuous_fst.comp continuous_fst)).eval continuous_snd

/-- **Near the exit the chart is in a neighbourhood of the exit.** -/
theorem exit_radius (hp : p.ofChord c) (hF : F ∈ 𝓝 (c.run p.last)) : ∃ R : ℝ, ∀ ζ : ℂ, pt ζ ∈ closure half → R < ‖ζ‖ → p.chart (pt ζ) ∈ F := by
  obtain ⟨hcont, -, -, -, -⟩ := N5_2L.pocket_chart hp
  have h0 : p.chart pole = c.run p.last := hp.2.2.2.2.1.1.2.2
  have h1 : p.chart ⁻¹' F ∈ 𝓝[closure half] pole := hcont pole (N5_2Fin.ray_closure_half .right (pole_closure .right)) (by rw [h0]; exact hF)
  obtain ⟨O, hO, hOF⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  obtain ⟨V, hVO, hV, hpV⟩ := mem_nhds_iff.1 hO
  have hc : IsCompact (((↑) : ℂ → Sph) ⁻¹' Vᶜ) := ((OnePoint.isOpen_iff_of_mem hpV).1 hV).2
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  refine ⟨R, fun ζ h2 h3 => hOF ⟨hVO ?_, h2⟩⟩
  by_contra h4
  exact absurd (hR ζ h4) (not_le.2 h3)

/-- **The event at one pocket.** -/
theorem evt_of_rch (hp : p.ofChord c) (hKc : ∀ r ∈ Ico 0 p.last, c.run r ∉ K) (hR : ∀ ζ : ℂ, pt ζ ∈ closure half → R < ‖ζ‖ → p.chart (pt ζ) ∈ F)
    (h : Rch p y R d) : Evt y F K c d := by
  obtain ⟨s, hs, h1, h2⟩ := h
  have hr : ∀ (e : Curve) (t : I), e.run t = e.rep t := fun e => N17_2Chart.run_coe e
  rw [hp.2.2.2.2.2.2.2.1] at h1
  obtain ⟨τ, hτ, hτe⟩ := N5_2.exists_of_mem_openTrace_part c hp.1 hp.2.1 hp.2.2.1 (ends_closure hp).2.2 h1
  have hτI : τ ∈ I := ⟨hp.1.trans hτ.1.le, hτ.2.le.trans hp.2.2.1⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hτ.2
  refine ⟨q, fun r hrq => ?_, ⟨s, hs⟩, ⟨τ, hτI⟩, hq1.le, ?_, fun u hu => ?_⟩
  · rw [← hr]; exact hKc r ⟨r.2.1, hrq.trans_lt hq2⟩
  · rw [← hr, ← hr]; exact hτe.symm
  · obtain ⟨ζ, a1, a2, a3⟩ := h2 u ⟨u.2.1, hu⟩
    rw [← hr, a3]; exact hR ζ a1 a2

/-- **Base points near the exit.** -/
theorem exists_base (hp : p.ofChord c) (v N : ℝ) : ∃ a, 0 < a ∧ N < a ∧ ∃ v' : ℚ, p.atReal (p.side.sign * a) = v' - v := by
  set L := max N 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  have hc : ContinuousOn (fun a : ℝ => p.atReal (p.side.sign * a) + v) (Ioi L) := by
    intro a ha
    obtain ⟨d, -, hd⟩ := atReal_deriv hp (N62_6Fin.Qk.sign_mem p.side (hL0.trans_lt ha))
    have h1 : ContinuousAt (fun a : ℝ => p.side.sign * a) a := by fun_prop
    exact ((ContinuousAt.comp (g := p.atReal) hd.continuousAt h1).add continuousAt_const).continuousWithinAt
  have ho := (isPreconnected_Ioi.image _ hc).ordConnected
  have m1 : L + 1 ∈ Ioi L := by show L < L + 1; linarith
  have m2 : L + 2 ∈ Ioi L := by show L < L + 2; linarith
  have hne : p.atReal (p.side.sign * (L+1)) + v ≠ p.atReal (p.side.sign * (L+2)) + v := by
    intro h
    have h1 := (atReal_mono hp).injOn (N62_6Fin.Qk.sign_mem p.side (hL0.trans_lt m1)) (N62_6Fin.Qk.sign_mem p.side (hL0.trans_lt m2)) (add_right_cancel h)
    have h2 : p.side.sign * (p.side.sign * (L+1)) = p.side.sign * (p.side.sign * (L+2)) := by rw [h1]
    rw [← mul_assoc, ← mul_assoc, N5_2Fin.sign_sq', one_mul, one_mul] at h2
    linarith
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (min_lt_max.2 hne)
  obtain ⟨a, ha, he⟩ := ho.uIcc_subset (mem_image_of_mem _ m1) (mem_image_of_mem _ m2) ⟨hr1.le, hr2.le⟩
  exact ⟨a, hL0.trans_lt ha, (le_max_left _ _).trans_lt ha, r, by linarith [show p.atReal (p.side.sign * a) + v = r from he]⟩

end IGBlueprint.Lib.N79_1Cov
