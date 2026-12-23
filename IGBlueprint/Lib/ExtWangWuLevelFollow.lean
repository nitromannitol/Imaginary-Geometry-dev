import IGBlueprint.Lib.ExtWangWuLevelCore

/-! # The partner curve follows a pocket -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H Hbar)
open InteractingSLE

theorem continuous_dilation' {a : ℝ} (ha : 0 < a) : Continuous (dilation a) := by
  rw [N17_2Chart.dilation_eq]; exact N17_2Chart.continuous_aff ha 0

theorem dilation_injective' {a : ℝ} (ha : 0 < a) : Function.Injective (dilation a) := by
  intro x y h
  have h2 : ∀ x, dilation a⁻¹ (dilation a x) = x := by
    intro x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt ((a⁻¹ : ℝ) * ((a : ℂ) * z)) = pt z
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne']; simp
  rw [← h2 x, h, h2]

theorem chordRaw_lt {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ) {s : unitInterval}
    (hs : s < 1) : N15_1.chordRaw hγ s = pt (γ ((s : ℝ) / (1 - s)).toNNReal) := if_pos hs

theorem chordRaw_one' {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ) :
    N15_1.chordRaw hγ 1 = pole := if_neg (lt_irrefl _)

theorem chordRaw_zero' {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ) :
    N15_1.chordRaw hγ 0 = pt (γ 0) := by
  rw [chordRaw_lt hγ zero_lt_one]; simp

theorem chordOf_run_zero {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ) (h0 : γ 0 = 0) :
    (N15_1.chordOf hγ).run 0 = pt 0 := (N15_1.chordOf_halfChord hγ h0).1

/-- A curve mapped by an injective continuous map. -/
theorem map_simple {Y : Curve} (hY : Y.Simple) {f : SphereMap} (hf : Continuous f)
    (hi : Function.Injective f) :
    (Y.map f).Simple ∧ (Y.map f).run 0 = f (Y.run 0) ∧ (Y.map f).run 1 = f (Y.run 1) := by
  have h := N17_2Chart.map_eq (c := Y) isCompact_univ (subset_univ _) hf.continuousOn
  rw [h]
  refine ⟨N4_5B.simple_ofRaw fun s t he => N7_1C.injective_rep hY (hi he), ?_, ?_⟩
  · have := N4_3Rep.start_ofRaw (N17_2Chart.comp f Y.rep hf.continuousOn fun _ => mem_univ _)
    refine this.trans ?_
    rw [← N7_1C.rep_zero]; rfl
  · have := N4_3Rep.finish_ofRaw (N17_2Chart.comp f Y.rep hf.continuousOn fun _ => mem_univ _)
    refine this.trans ?_
    rw [← N7_1C.rep_one]; rfl

variable {p : Pocket}

/-- **The partner follows the pocket**, and its branch is its scaled reading in the second chart. -/
theorem follow_pocket {m m' : ℂ → ℂ} {A A' B B' B'' : ℝ≥0 → ℂ}
    (rA : Reads m A A') (hp : p.ofChord (N15_1.chordOf rA.proper))
    (hB : Function.Injective B) (rB : Reads m B B') (rB' : Reads m' B B'') {a : ℝ} (ha : 0 < a)
    (hcmp : ∀ z ∈ Hbar, m (localCoord p.chart z) = m' (a * z)) :
    p.follows (N15_1.chordOf rB.proper) ∧
      p.branch (N15_1.chordOf rB.proper) = (N15_1.chordOf rB'.proper).map (dilation a⁻¹) ∧
      ∀ z ∈ Hbar, m (localCoord p.chart z) ∈ range B →
        p.chart (pt z) ∈ ((N15_1.chordOf rB.proper).between p.entry p.exit).trace := by
  set X := N15_1.chordOf rA.proper with hX
  set Y := N15_1.chordOf rB.proper with hY
  have hXs : X.Simple := N15_1.chordOf_simple rA.proper
  have hYs : Y.Simple := N15_1.chordOf_simple rB.proper
  have hX1 : X.run 1 = pole := N15_1.run_one' rA.proper
  have hai : 0 < a⁻¹ := inv_pos.2 ha
  have hcan : ∀ z : ℂ, (a : ℂ) * ((a⁻¹ : ℝ) * z) = z := fun z => by
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne']; simp
  have hBH : ∀ u, B'' u ∈ Hbar := fun u => rB'.proper.2.2.1 u
  obtain ⟨kB, hkB, hBk⟩ := rB.time
  obtain ⟨kB', hkB', hBk'⟩ := rB'.time
  -- times of the second reading in the first
  have hex : ∀ u, ∃ v, B' v = localCoord p.chart ((a⁻¹ : ℝ) * B'' u) ∧ kB v = kB' u := by
    intro u
    have hz := smul_mem_Hbar hai (hBH u)
    have h1 := hcmp _ hz
    rw [hcan, hBk'] at h1
    obtain ⟨v, hv⟩ := rB.full _ (coord_mem_Hbar hp hXs hX1 hz) (h1 ▸ mem_range_self _)
    refine ⟨v, hv, hB ?_⟩
    rw [← hBk, hv, h1]
  choose v hv hkv using hex
  have hvm : StrictMono v := fun s t hst => by
    have := hkB' hst
    rw [← hkv, ← hkv] at this
    exact hkB.lt_iff_lt.1 this
  -- the raw path
  have hK : ∀ s, dilation a⁻¹ (N15_1.chordRaw rB'.proper s) ∈ closure half := by
    intro s
    rcases eq_or_lt_of_le (unitInterval.le_one' (t := s)) with h | h
    · rw [h, chordRaw_one']; exact N4_5.pole_mem_closure_half
    · rw [chordRaw_lt _ h]; exact N4_5.pt_mem_closure_half (smul_mem_Hbar hai (hBH _))
  set g : RawCurve := ⟨fun s => p.chart (dilation a⁻¹ (N15_1.chordRaw rB'.proper s)),
    hp.2.2.2.2.1.1.1.2.comp_continuous
      ((continuous_dilation' hai).comp (N15_1.chordRaw rB'.proper).continuous) hK⟩ with hg
  have hglt : ∀ s : unitInterval, s < 1 → g s = pt (B' (v ((s : ℝ) / (1 - s)).toNNReal)) := by
    intro s hs
    show p.chart (dilation a⁻¹ (N15_1.chordRaw rB'.proper s)) = _
    rw [chordRaw_lt _ hs, hv, chart_pt' hp hXs hX1 (smul_mem_Hbar hai (hBH _))]
    rfl
  have hg0 : g 0 = p.entry := by
    show p.chart (dilation a⁻¹ (N15_1.chordRaw rB'.proper 0)) = p.chart (pt 0)
    rw [chordRaw_zero', rB'.zero]
    show p.chart (pt ((a⁻¹ : ℝ) * 0)) = _
    rw [mul_zero]
  have hg1 : g 1 = p.exit := by
    show p.chart (dilation a⁻¹ (N15_1.chordRaw rB'.proper 1)) = p.chart pole
    rw [chordRaw_one']; rfl
  have hgt : ∀ s, g s ∈ Y.trace := by
    have h1 : ∀ s : unitInterval, s < 1 → g s ∈ Y.trace := fun s hs => by
      rw [hglt s hs]; exact (mem_trace_chordOf rB.proper).2 (mem_range_self _)
    intro s
    rcases eq_or_lt_of_le (unitInterval.le_one' (t := s)) with h | h
    · have hne : (𝓝[<] (1 : unitInterval)).NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.1 ?_
        rw [closure_Iio' ⟨0, zero_lt_one⟩]
        exact self_mem_Iic
      rw [h]
      exact (N9_8.isClosed_trace Y).mem_of_tendsto
        (g.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
        (eventually_nhdsWithin_of_forall fun t ht => h1 t ht)
    · exact h1 s h
  have hbtw := between_of_mono hYs g hgt (by
    intro s t hst ht
    have hs := hst.trans ht
    rw [hglt s hs, hglt t ht, hY, N15_1.ft_T, N15_1.ft_T]
    refine (N15_1.T_strictMono rB.proper).monotone (hvm.monotone ?_)
    have h1 : 0 < 1 - (s : ℝ) := sub_pos.2 hs
    have h2 : 0 < 1 - (t : ℝ) := sub_pos.2 ht
    refine Real.toNNReal_le_toNNReal ?_
    rw [div_le_div_iff₀ h1 h2]
    have : (s : ℝ) ≤ t := hst.le
    nlinarith)
  rw [hg0, hg1] at hbtw
  have hrange : range g = p.chart '' (dilation a⁻¹ '' (N15_1.chordOf rB'.proper).trace) := by
    rw [N15_1.chordOf_trace, ← range_comp, ← range_comp]; rfl
  have hfol : p.follows Y := by
    refine ⟨hbtw.1, ?_⟩
    rw [hbtw.2]
    rintro _ ⟨s, rfl⟩
    rw [← N6_6Branch.closed_image hp]
    exact mem_image_of_mem _ (hK s)
  refine ⟨hfol, ?_, ?_⟩
  · obtain ⟨hs, h0, h1, hc, hi⟩ := N6_6Branch.branch_geometry hp hYs hfol
    have hms := map_simple (N15_1.chordOf_simple rB'.proper) (continuous_dilation' hai)
      (dilation_injective' hai)
    have htr : ((N15_1.chordOf rB'.proper).map (dilation a⁻¹)).trace =
        dilation a⁻¹ '' (N15_1.chordOf rB'.proper).trace := N7_1C.trace_map _ (continuous_dilation' hai)
    refine curve_ext hs hms.1 ?_ ?_ ?_
    · rw [htr]
      have hc' : dilation a⁻¹ '' (N15_1.chordOf rB'.proper).trace ⊆ closure half := by
        rw [N15_1.chordOf_trace]
        rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
        exact hK s
      have h2 : p.chart '' (p.branch Y).trace =
          p.chart '' (dilation a⁻¹ '' (N15_1.chordOf rB'.proper).trace) := by
        rw [hi, hbtw.2, hrange]
      exact hp.2.2.2.2.1.2.image_eq_image_iff hc hc' |>.1 h2
    · rw [hms.2.1, chordOf_run_zero _ rB'.zero]
      refine Eq.trans h0 ?_
      show pt 0 = pt ((a⁻¹ : ℝ) * 0)
      rw [mul_zero]
    · rw [hms.2.2, N15_1.run_one' rB'.proper]
      exact h1
  · intro z hz hzB
    rw [hcmp z hz] at hzB
    obtain ⟨u, hu⟩ := rB'.full _ (smul_mem_Hbar ha hz) hzB
    rw [hbtw.2, hrange]
    refine ⟨pt z, ⟨pt (B'' u), (mem_trace_chordOf rB'.proper).2 (mem_range_self u), ?_⟩, rfl⟩
    show pt ((a⁻¹ : ℝ) * B'' u) = pt z
    rw [hu, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne']; simp

end IGBlueprint.Lib.ExtWangWuLevel
