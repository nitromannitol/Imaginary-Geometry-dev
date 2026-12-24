import IGBlueprint.Lib.PrintedP4NoiseVar
import IGBlueprint.Lib.PrintedP4Traces
import IGBlueprint.Lib.N30_2FinBank

/-!
# The noise vanishes on the cell charts of every stopped trace

The closed set of one stop is read from the record, and so are the normalized Riemann maps of the cells of its
complement. On every chart of the countable family built from these maps the field minus its mean given the record
has boundary value zero.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N30_2Fin IGBlueprint.Lib.N42_1Fin LQGMetric InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.PrintedIV

variable {p q N : ℕ}

/-- The set in which the small discs of the charts of stop `j` lie. -/
def chartSide (ξ : Fin N → Fin p ⊕ Fin q) (j : Fin N) : Set ℂ := if ∃ i, ξ j = .inl i then univ else H

/-- The charts of stop `j` which are used: on a boundary line the centre lies in the half plane. -/
def chartUsed (ξ : Fin N → Fin p ⊕ Fin q) (j : Fin N) (c : ChartIdx) : Prop :=
  (∃ i, ξ j = .inl i) → ratDiscCenter c.centre ∈ H

/-- A used and admissible chart maps the half disc into the half plane, off the set of its stop. -/
theorem chart_mapsTo (z : Fin q → ℂ) (ξ : Fin N → Fin p ⊕ Fin q) (j : Fin N) {r : StopVals N} (hr : r ∈ recGood z ξ)
    (hline : ∀ i, ξ j = .inl i → (r j).isLeft) {Gs : ℕ → ℕ → ℂ → ℂ} (hGs : CellMaps (recCut z ξ j r) Gs)
    {c : ChartIdx} (hc : c.ok (chartSide ξ j) (recCut z ξ j r) Gs) (hu : chartUsed ξ j c) :
    MapsTo (c.map Gs) (halfDisk c.radius) (H \ recCut z ξ j r) := by
  intro w hw
  obtain ⟨_, hU, _, hcen, hout, hm⟩ := hc
  have hG := hGs _ _ hcen hout
  have hcell := hG.2.mapsTo (mapsTo_discChart c.angle hw.1)
  refine ⟨?_, (cell_subset _ _ _ _ hcell).2⟩
  by_cases h : ∃ i, ξ j = .inl i
  · have hR : range ((↑) : ℝ → ℂ) ⊆ recCut z ξ j r := by
      have he : recCut z ξ j r = recSet z ξ j r := ite_eq_left hr
      rw [he]
      have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
      rintro _ ⟨y, rfl⟩
      have hy : y ∈ closure (range ((↑) : ℚ → ℝ)) := hd y
      refine map_mem_closure Complex.continuous_ofReal hy ?_
      rintro _ ⟨b, rfl⟩
      obtain ⟨i, hi⟩ := h
      obtain ⟨s, hs⟩ := Sum.isLeft_iff.1 (hline i hi)
      exact ⟨.inr b, by simp [recPts, hs]⟩
    have hcV : cell (ratDiscCenter c.big) (ratDiscRadius c.big) (ratDiscCenter c.centre) (recCut z ξ j r) ⊆ H := by
      set V := cell (ratDiscCenter c.big) (ratDiscRadius c.big) (ratDiscCenter c.centre) (recCut z ξ j r) with hV
      have hpre : IsPreconnected V := isPreconnected_connectedComponentIn
      have hne : ∀ v ∈ V, v.im ≠ 0 := fun v hv h0 => (cell_subset _ _ _ _ hv).2
        (hR ⟨v.re, Complex.ext (by simp) (by simp [h0])⟩)
      have hcV : ratDiscCenter c.centre ∈ V := mem_connectedComponentIn hcen
      intro v hv
      by_contra hn
      have hv0 : v.im < 0 := lt_of_le_of_ne (not_lt.1 hn) (hne v hv)
      have hc0 : 0 < (ratDiscCenter c.centre).im := hu h
      obtain ⟨u, huV, hu0⟩ := hpre.intermediate_value hv hcV Complex.continuous_im.continuousOn
        (show (0 : ℝ) ∈ Icc v.im (ratDiscCenter c.centre).im from ⟨hv0.le, hc0.le⟩)
      exact hne u huV hu0
    exact hcV hcell
  · have e : chartSide ξ j = H := ite_eq_right h
    exact e ▸ hU (hm hw)

/-- **The noise vanishes on the cell charts.** -/
theorem ae_noise_zero {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hGm : G ≤ mΩ) {h M : Ω → HField} {V : Ω → Set ℂ} (hh : Measurable h)
    (hMm : Measurable M) (hmean : GreenGiven P G h M V) (z : Fin q → ℂ) (ξ : Fin N → Fin p ⊕ Fin q)
    {R : Ω → StopVals N} (hR : Measurable R) (hRG : MeasurableSpace.comap R inferInstance ≤ G)
    (hV : ∀ᵐ ω ∂P, V ω = recRest z ξ (R ω)) (hgood : ∀ᵐ ω ∂P, R ω ∈ recGood z ξ)
    (hline : ∀ᵐ ω ∂P, ∀ j i, ξ j = .inl i → (R ω j).isLeft) :
    ∃ Gs : Fin N → StopVals N → ℕ → ℕ → ℂ → ℂ, (∀ j r, CellMaps (recCut z ξ j r) (Gs j r)) ∧
      ∀ᵐ ω ∂P, ∀ (j : Fin N) (c : ChartIdx), c.ok (chartSide ξ j) (recCut z ξ j (R ω)) (Gs j (R ω)) →
        chartUsed ξ j c →
        boundaryValue (pullAdd (hCap c.radius) (cutChart (Gs j (R ω)) c) (fun _ => 0) (h ω - M ω) : Fld (hCap c.radius))
          (Ioo (-((c.radius : ℝ) / 4)) ((c.radius : ℝ) / 4)) 0 := by
  have hex : ∀ (j : Fin N) (k c : ℕ), ∃ F : StopVals N → ℂ → ℂ,
      (∀ w ∈ ball (0 : ℂ) 1, Measurable fun r => F r w) ∧
      ∀ r ∈ cellOK (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c) (recCut z ξ j),
        IsConformalBijection (F r) (ball 0 1) (cell (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c) (recCut z ξ j r)) := by
    intro j k c
    obtain ⟨F, hF, hF'⟩ := exists_cell_map (recCut_closed z ξ j) (recCut_connected z ξ j)
      (measurableSet_disjoint_recCut z ξ j) (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c)
    exact ⟨F, hF, fun r hr => (hF' r hr).1⟩
  choose F hFm hFc using hex
  set Gs : Fin N → StopVals N → ℕ → ℕ → ℂ → ℂ := fun j r k c => F j k c r with hGsdef
  have hGs : ∀ j r, CellMaps (recCut z ξ j r) (Gs j r) := fun j r k c hc ho => hFc j k c r ⟨hc, ho⟩
  refine ⟨Gs, hGs, ?_⟩
  rw [ae_all_iff]
  intro j
  rw [ae_all_iff]
  intro c
  by_cases hu : chartUsed ξ j c
  swap
  · exact ae_of_all _ fun _ _ h => absurd h hu
  by_cases hρ : (0 : ℝ) < c.radius
  swap
  · refine ae_of_all _ fun _ h _ => absurd h.1 fun h0 => hρ ?_
    exact_mod_cast h0
  set S : Set (StopVals N) := (recGood z ξ ∩ {r | ∀ i, ξ j = .inl i → (r j).isLeft}) ∩
    {r | c.ok (chartSide ξ j) (recCut z ξ j r) (Gs j r)} with hS
  have hSm : MeasurableSet S := by
    refine ((measurableSet_recGood z ξ).inter ?_).inter (measurableSet_ok (recCut_closed z ξ j)
      (measurableSet_disjoint_recCut z ξ j) (fun k d w hw => hFm j k d w hw) (hGs j) c)
    have e : {r : StopVals N | ∀ i, ξ j = .inl i → (r j).isLeft} =
        ⋂ i, ⋂ _ : ξ j = .inl i, (fun r : StopVals N => r j) ⁻¹' range Sum.inl := by
      ext r
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_range, Sum.isLeft_iff]
      exact forall₂_congr fun _ _ => exists_congr fun _ => eq_comm
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurable_pi_apply j measurableSet_range_inl
  set f : StopVals N → ℂ → ℂ := fun r => if r ∈ S then cutChart (Gs j r) c else id with hf
  have hfpos : ∀ r ∈ S, EqOn (f r) (c.map (Gs j r)) (halfDisk c.radius) := fun r hr w hw => by
    simp only [hf, ite_eq_left hr]; exact cutChart_eqOn _ _ hw
  have hfneg : ∀ r, r ∉ S → f r = id := fun r hr => ite_eq_right hr
  have hB : ∀ r ∈ S, bankChart (H \ recCut z ξ j r) c.radius (f r) ∧ MapsTo (f r) (halfDisk c.radius) H := by
    rintro r hr
    have hm := chart_mapsTo z ξ j hr.1.1 hr.1.2 (hGs j r) hr.2 hu
    have hb := bankChart_of_ok (U := univ) (K := recCut z ξ j r) (A := univ \ recCut z ξ j r)
      (recCut_closed z ξ j r) rfl (hGs j r) (j := c)
      ⟨hr.2.1, subset_univ _, hr.2.2.2⟩
    have he := hfpos r hr
    refine ⟨⟨hb.1, hb.2.1.congr he, hb.2.2.1.congr he.symm, hm.congr he.symm, fun x hx L hL hLc => ?_⟩,
      fun w hw => (hm.congr he.symm hw).1⟩
    filter_upwards [hb.2.2.2.2 x hx L (hL.trans (sdiff_subset_sdiff_left (subset_univ _))) hLc,
      self_mem_nhdsWithin] with w hw hwd
    rwa [he hwd]
  have hfd : ∀ r, DifferentiableOn ℂ (f r) (halfDisk c.radius) := fun r => by
    by_cases hr : r ∈ S
    · exact (hB r hr).1.2.1
    · rw [hfneg r hr]; exact differentiableOn_id
  have hfi : ∀ r, InjOn (f r) (halfDisk c.radius) := fun r => by
    by_cases hr : r ∈ S
    · exact (hB r hr).1.2.2.1
    · rw [hfneg r hr]; exact injOn_id _
  have hfm : ∀ r, MapsTo (f r) (halfDisk c.radius) H := fun r => by
    by_cases hr : r ∈ S
    · exact (hB r hr).2
    · rw [hfneg r hr]; exact fun w hw => hw.1
  have hfR : ∀ w ∈ halfDisk c.radius, Measurable fun r => f r w := fun w _ => by
    have e : (fun r => f r w) = fun r => if r ∈ S then cutChart (Gs j r) c w else w := by
      funext r; simp only [hf]; split_ifs <;> rfl
    rw [e]
    exact Measurable.ite hSm (measurable_cutChart (Gs := Gs j) (fun k d v hv => hFm j k d v hv) c w) measurable_const
  have hdec := cubeDecay_chartNoise (G := G) (P := P) (h := h) (M := M) (A := V) (R := R) (W := recRest z ξ)
    (F := S) (f := f) (ρ := c.radius) hρ hGm hh hMm hmean hR hRG (recRest_open z ξ) hV
    (measurable_gc_recRest z ξ) hSm hfd hfi hfm hfR (fun r hr => by
      refine ⟨⟨H \ recCut z ξ j r, (isOpen_lt continuous_const Complex.continuous_im).sdiff
        (recCut_closed z ξ j r)⟩, ?_, (hB r hr).1⟩
      intro w hw
      have he : recCut z ξ j r = recSet z ξ j r := ite_eq_left hr.1.1
      refine ⟨hw.1, fun h => hw.2 (mem_iUnion.2 ⟨j, he ▸ h⟩)⟩)
  have hm : Measurable fun ω => chartNoise S f c.radius hρ (R ω, h ω - M ω) :=
    (measurable_chartNoise hρ hSm hfd hfi hfm hfR).comp (hR.prodMk (N25_2.measurable_fld_iff.2 fun φ =>
      ((N25_2.measurable_eval φ).comp hh).sub ((N25_2.measurable_eval φ).comp hMm)))
  filter_upwards [ae_good_of_cubeDecay hm hdec, hgood, hline] with ω hω hg hl hok _
  have hr : R ω ∈ S := ⟨⟨hg, hl j⟩, hok⟩
  have key := bank_noise (F := S) (f := f) hρ hr (g := h ω - M ω) rfl hω
  have e : f (R ω) = cutChart (Gs j (R ω)) c := ite_eq_left hr
  rw [e] at key
  exact key

end IGBlueprint.PrintedIV
