import IGBlueprint.Lib.N29_1InteriorChTrace
import IGBlueprint.Lib.N29_1InteriorWindow
import IGBlueprint.Lib.ChartFinC

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.WinDet

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.GapPath IGBlueprint.Lib.RadSew

/-- The canonical window trace retains the interiority of its chordal chart. -/
def CanonTracedInterior (W : Angle) (s : ℝ≥0) (T x : ℝ) : Prop :=
  ∀ k : ℤ, ∀ n : ℕ,
    (∀ r ∈ Icc 0 T, Yp (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) r
      ∈ Icc (1 / ((n : ℝ) + 1)) (2 * π - 1 / ((n : ℝ) + 1))) →
    ∃ A0 : ℝ, 0 < A0 ∧ ∃ η : ℝ → ℂ,
      InteractingSLE.IsLoewnerTraceLT
        (chD A0 (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) T)
        (up A0 (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) T) η ∧
      ContinuousOn η (Icc 0
        (up A0 (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) T)) ∧
      ∀ v ∈ Ioc 0 (up A0 (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) T), η v ∈ QuantumZipper.H

theorem winTracedInterior_of_canon {W : Angle} (hW : Continuous W) {s : ℝ≥0} {T x : ℝ} (hT : 0 ≤ T)
    (h : CanonTracedInterior W s T x) : N29_1.WinTracedInterior W s T x := by
  intro θ h0 hd hs
  have hw := continuous_wOf hW s
  obtain ⟨k, n, hkn⟩ := pole_canon (w := wOf W s) hw hT h0 hd hs
  set ε0 : ℝ := 1 / ((n : ℝ) + 1) with hε0def
  set ε : ℝ := ε0 / 4 with hεdef
  set y0 := x - wOf W s 0 - 2 * π * k with hy0
  have hε0 : 0 < ε0 := by positivity
  have hε01 : ε0 ≤ 1 := by
    rw [hε0def, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hε : 0 < ε := by positivity
  have hεπ : ε < π := by linarith [Real.pi_gt_three]
  have hin0 : ∀ r ∈ Icc 0 T, Yp ε y0 (wOf W s) r ∈ Icc ε0 (2 * π - ε0) := fun r hr =>
    (hkn r hr).2
  have hin : ∀ r ∈ Icc 0 T, Yp ε y0 (wOf W s) r ∈ Icc ε (2 * π - ε) := fun r hr =>
    ⟨by linarith [(hin0 r hr).1], by linarith [(hin0 r hr).2]⟩
  obtain ⟨A0, hA0, η, hη, hηc, hηH⟩ := h k n hin0
  have hk : x - wOf W s 0 - y0 = 2 * π * k := by rw [hy0]; ring
  have hwW : ∀ r, 0 ≤ r → wOf W s r = shiftW W s r.toNNReal := fun r _ => rfl
  have hz : ∀ r ∈ Icc 0 T, zc θ (shiftW W s) r = Zp ε y0 (wOf W s) r := fun r hr => by
    have := zc_eq_of_inside (x := x) hwW hk hr.1 (hin r hr)
    rw [zc] at this ⊢
    rw [(hkn r hr).1]
    exact this
  have hwin : IsWindow (shiftW W s) T θ (Ap A0 ε y0 (wOf W s)) (Cp A0 ε y0 (wOf W s))
      (up A0 ε y0 (wOf W s)) := by
    refine ⟨hT, hw.continuousOn, hd, hs, fun r _ => Ap_pos hA0 r, fun r hr => ?_, fun r hr => ?_,
      fun r hr => ?_, by simp [up]⟩
    · rw [hz r hr]; exact hasDerivWithinAt_Ap hw hε hεπ hT hr
    · rw [hz r hr]; exact hasDerivWithinAt_Cp hw hε hεπ hT hr
    · rw [udot, hz r hr]; exact hasDerivWithinAt_up hw hε hεπ hT hr
  have hcd : chordDriver (Ap A0 ε y0 (wOf W s)) (Cp A0 ε y0 (wOf W s)) θ (shiftW W s)
      (up A0 ε y0 (wOf W s)) T = chD A0 ε y0 (wOf W s) T := by
    funext v
    have hmem : max 0 (min T (invClock (up A0 ε y0 (wOf W s)) T v)) ∈ Icc 0 T :=
      ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    rw [chordDriver, wch, hz _ hmem, chD]
  refine ⟨Ap A0 ε y0 (wOf W s), Cp A0 ε y0 (wOf W s), up A0 ε y0 (wOf W s), hwin, ?_, η, ?_, ?_, hηH⟩
  · rw [hwin.chordDriver_zero, wch, hz 0 ⟨le_rfl, hT⟩, Ap_zero, Cp_zero]; ring
  · rw [hcd]; exact hη
  · exact hηc

end IGBlueprint.Lib.WinDet

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The canonical window trace with its open-half-plane assertion. -/
def CanonWInterior (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
    (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
    ∃ η' : ℝ → ℂ,
      IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
      ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ∀ v ∈ Ioc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0), η' v ∈ QuantumZipper.H

section Win

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {w g β : ℝ≥0 → Ω → ℝ} {Gd : Set Ω}

theorem ae_canonW_interior_event (hq : 0 < q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π) (hρ : -2 < ρ)
    (hq4 : q ≤ 4) (hav : avoid q ≤ ρ)
    (hcap : 0 < cap) (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hGd : MeasurableSet[𝓗 0] Gd)
    (hpath : ∀ ω ∈ Gd, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T)
    (m : ℕ) (side : Bool) (xv : ℝ) (hxv : if side then 0 ≤ xv else xv ≤ 0) :
    ∀ᵐ ω ∂P, ω ∈ EvW p w g Gd m side xv → CanonWInterior p cap (a0F p w g) w ω := by
  have hεπ : p.ε < π := by linarith
  set E := EvW p w g Gd m side xv with hEdef
  have hE0 : MeasurableSet[𝓗 0] E := measurableSet_EvW hε hεπ hwm hgm hGd m side xv
  have hEm : MeasurableSet E := 𝓗.le 0 _ hE0
  obtain ⟨Q, hQ, βt, hβt, hβtc, hgir⟩ := ChartGirs.exists_girsanov hβ hβc
    (Y := Yt p w) (measurable_Yt hwm hwc hε hεπ) (continuous_Yt hwc hε hεπ)
    (continuous_thG (q := q) (μ := μ) (ρ := ρ) hε hεπ) (abs_thG_le hq hε hεπ) cap
  haveI : IsProbabilityMeasure Q := hQ.isProb
  by_cases hQE : Q E = 0
  · have hPE : P E = 0 := hQ.ac' hQE
    have : ∀ᵐ ω ∂P, ω ∉ E := measure_eq_zero_iff_ae_notMem.1 hPE
    filter_upwards [this] with ω hω h using absurd h hω
  refine hQ.ac'.ae_le (ae_of_cond hEm ?_)
  haveI : IsProbabilityMeasure (Q[|E]) := cond_isProbabilityMeasure hQE
  have hBc := AuditFix.Markov.isFilteredBrownianReal_cond hβt hE0 hQE
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hW : WinHyp 𝓗 (Q[|E]) q μ ρ p cap (a0F p w g) w g β βt ((m : ℝ) + 1) E :=
    { hq := hq, hε := hε, hε4 := hε4, hm := hm, hwm := hwm, hwc := hwc, hgm := hgm, hgc := hgc,
      ha := measurable_a0F hwm hgm, hB := hBc, hBc := hβtc
      hB0 := fun ω => by
        have := hgir ω 0 zero_le
        rw [this, hβ0]; simp
      hG := hE0
      good := fun ω hω =>
        { path := hpath ω hω.1
          gir := fun t ht => hgir ω t ht
          y0mem := by
            have := hω.2.1
            exact ⟨by linarith [this.1, hε], by linarith [this.2, hε]⟩
          a0mem := hω.2.2.1 } }
  have hPG : ∀ᵐ ω ∂Q[|E], ω ∈ E := ae_cond_mem hEm
  have hy4 : ∀ ω ∈ E, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) := fun ω hω => hω.2.1
  have hgap' : ∀ ω ∈ E, GapOn (rp w ω) (rp g ω) (S2 p w E cap ω) := fun ω hω =>
    hgap ω hω.1 _ (NNReal.coe_nonneg _)
  have hx : ∀ ω ∈ E, Vh (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xv := fun ω hω => by
    rw [Vh_zero_eq hwc hε hεπ]; exact hω.2.2.2.2
  cases side
  · have hneg : ∀ ω ∈ E, Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) < 0 := fun ω hω => by
      rw [bb_zero hwc hε hεπ]; simpa using hω.2.2.2.1
    simp only [Bool.false_eq_true, if_false] at hxv
    exact hW.ae_canon_interior_left hρ hq4 hav hPG hcap hy4 hgap' hneg hxv hx
  · have hpos : ∀ ω ∈ E, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) := fun ω hω => by
      rw [bb_zero hwc hε hεπ]; simpa using hω.2.2.2.1
    simp only [if_true] at hxv
    exact hW.ae_canon_interior_right hρ hq4 hav hPG hcap hy4 hgap' hpos hxv hx

/-- **Canonical window traces**, almost surely, on the good event, for a pole with clearance
`4ε` at time 0 that is not the force point. -/
theorem ae_canonW_interior (hq : 0 < q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π) (hρ : -2 < ρ)
    (hq4 : q ≤ 4) (hav : avoid q ≤ ρ)
    (hcap : 0 < cap) (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hGd : MeasurableSet[𝓗 0] Gd)
    (hpath : ∀ ω ∈ Gd, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T) :
    ∀ᵐ ω ∂P, ω ∈ Gd → y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) →
      Real.sin ((y0 p w ω - g 0 ω) / 2) ≠ 0 → CanonWInterior p cap (a0F p w g) w ω := by
  have hεπ : p.ε < π := by linarith
  have hev := fun (side : Bool) (xv : ℝ) (hxv : if side then 0 ≤ xv else xv ≤ 0) =>
    ae_all_iff.2 fun m : ℕ => ae_canonW_interior_event (μ := μ) (cap := cap) hq hε hε4 hρ hq4 hav hcap hwm hwc
      hgm hgc hβ hβc hβ0 hGd hpath hgap m side xv hxv
  filter_upwards [hev true 1 (by simp), hev true 0 (by simp), hev (!true) (-1) (by simp),
    hev (!true) 0 (by simp)] with ω hR1 hR0 hL1 hL0 hω hy hb
  have hg : g 0 ω ∈ Icc 0 (2 * π) := by
    have := (hgap ω hω 0 le_rfl).range 0
    rwa [rp_zero] at this
  have hy' : y0 p w ω ∈ Icc p.ε (2 * π - p.ε) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hv := vOf_eq hε hy' hg hb
  have hyI : y0 p w ω ∈ Ioo 0 (2 * π) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨m, hm⟩ := exists_nat_mem_Icc (aOf_pos (g := g 0 ω) hyI)
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · by_cases hgi : g 0 ω ∈ Ioo 0 (2 * π)
    · rw [if_pos hgi, if_neg (not_lt.2 hneg.le)] at hv
      exact hL1 m ⟨hω, hy, hm, by simpa using hneg, hv⟩
    · rw [if_neg hgi] at hv
      exact hL0 m ⟨hω, hy, hm, by simpa using hneg, hv⟩
  · by_cases hgi : g 0 ω ∈ Ioo 0 (2 * π)
    · rw [if_pos hgi, if_pos hpos] at hv
      exact hR1 m ⟨hω, hy, hm, by simpa using hpos, hv⟩
    · rw [if_neg hgi] at hv
      exact hR0 m ⟨hω, hy, hm, by simpa using hpos, hv⟩

end Win

open IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.ChartRad IGBlueprint.Lib.RadSew

section Radial

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}

theorem ae_canonTraced_interior (hq : 0 < q) (hρ : -2 < ρ) (hq4 : q ≤ 4) (hav : avoid q ≤ ρ) (hx : x ∈ Icc 0 (2 * π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (s : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) (z : ℝ) :
    ∀ᵐ ω ∂P, AvoidsMod z ((radProc q ρ μ w x B ω).V 0 s) →
      WinDet.CanonTracedInterior (radProc q ρ μ w x B ω).W s T z := by
  set 𝓗s := ChartRad.𝓗 q ρ μ x hBm hBc hρ P s with h𝓗s
  have hgood := ae_goodE (q := q) (μ := μ) hB hBm hBc hρ hx
  set N := toMeasurable P {ω | ¬ GoodE q ρ μ x B ω} with hNdef
  have hN0 : P N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.1 hgood
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hGd : MeasurableSet[𝓗s 0] Nᶜ := (Ito.measurableSet_usualAugmentation_of_null hNm hN0 0).compl
  have hGood : ∀ ω ∈ Nᶜ, GoodE q ρ μ x B ω := fun ω hω => by
    by_contra h; exact hω (subset_toMeasurable _ _ h)
  have hwm : StronglyAdapted 𝓗s (wS q ρ μ w x B s) := fun r =>
    (measurable_wS hBm hBc hρ s r).stronglyMeasurable
  have hgm : StronglyAdapted 𝓗s (gS q ρ μ w x B s) := fun r =>
    (measurable_gS hBm hBc hρ s r).stronglyMeasurable
  set cap : ℝ≥0 := T.toNNReal + 1 with hcap
  have hcap0 : 0 < cap := by positivity
  have hTc : T < (cap : ℝ) := by
    rw [hcap, NNReal.coe_add, Real.coe_toNNReal _ hT, NNReal.coe_one]; linarith
  have hAll : ∀ k : ℤ, ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ Nᶜ →
      y0 (prmOf z k n) (wS q ρ μ w x B s) ω ∈
        Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) →
      Real.sin ((y0 (prmOf z k n) (wS q ρ μ w x B s) ω - gS q ρ μ w x B s 0 ω) / 2) ≠ 0 →
      CanonWInterior (prmOf z k n) cap (a0F (prmOf z k n) (wS q ρ μ w x B s) (gS q ρ μ w x B s))
        (wS q ρ μ w x B s) ω := fun k n => by
    have hε : 0 < (prmOf z k n).ε := by simp only [prmOf]; positivity
    have hε4 : 4 * (prmOf z k n).ε ≤ π := by
      simp only [prmOf]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      linarith [Real.pi_gt_three]
    exact ae_canonW_interior (𝓗 := 𝓗s) (μ := μ) hq hε hε4 hρ hq4 hav hcap0 hwm (continuous_wS hBc hρ s) hgm
      (continuous_gS hBc hρ s) (isFilteredBrownianReal_βS hB hBm hBc hρ hx s)
      (continuous_βS hBc s) (βS_zero s) hGd
      (fun ω hω => goodPath_of_goodE hq hρ hBc (hGood ω hω) s)
      (fun ω hω T hT => gapOn_of_goodE hq hρ hBc (hGood ω hω) s hT)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun n => hAll k n, hNc]
    with ω hall hω havoid k n hin
  have hy0 := y0_wS (q := q) (ρ := ρ) (μ := μ) (w := w) (x := x) (B := B) s z k n ω
  have h4 : 4 * (1 / ((n : ℝ) + 1) / 4) = 1 / ((n : ℝ) + 1) := by ring
  have hin' : ∀ r ∈ Icc 0 T, Yp (prmOf z k n).ε (y0 (prmOf z k n) (wS q ρ μ w x B s) ω)
      (rp (wS q ρ μ w x B s) ω) r ∈
        Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) := fun r hr => by
    rw [hy0, rp_wS]
    show Yp (1 / ((n : ℝ) + 1) / 4) _ _ r ∈
      Icc (4 * (1 / ((n : ℝ) + 1) / 4)) (2 * π - 4 * (1 / ((n : ℝ) + 1) / 4))
    rw [h4]
    exact hin r hr
  have hε : 0 < (prmOf z k n).ε := by simp only [prmOf]; positivity
  have hεπ : (prmOf z k n).ε < π := by
    simp only [prmOf]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [Real.pi_gt_three]
  have hy4 : y0 (prmOf z k n) (wS q ρ μ w x B s) ω ∈
      Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) := by
    have := hin' 0 ⟨le_rfl, hT⟩
    rwa [Yp_zero (continuous_wS hBc hρ s) hε hεπ] at this
  obtain ⟨η', h1, h2, h3⟩ := hall k n hω hy4 (sin_ne_of_avoids s z k n havoid) T hT hTc hin'
  have hyI : y0 (prmOf z k n) (wS q ρ μ w x B s) ω ∈ Ioo 0 (2 * π) :=
    ⟨by linarith [hy4.1], by linarith [hy4.2]⟩
  refine ⟨a0F (prmOf z k n) (wS q ρ μ w x B s) (gS q ρ μ w x B s) ω, aOf_pos hyI, η', ?_, ?_, ?_⟩
  · rw [hy0, rp_wS] at h1; exact h1
  · rw [hy0, rp_wS] at h2; exact h2
  · rw [hy0, rp_wS] at h3; exact h3

end Radial

end IGBlueprint.Lib.ChartInst
