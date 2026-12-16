import IGBlueprint.Lib.N2_6Core

/-!
# Node 2.7, step 1: the gap closes at a swallowing (IG.tex 957-961)

Pathwise. Let `V` be a right force-point path started at `x > 0`, with `W ≤ V` and
`V = x + ∫ 2/(V - W)` up to time `t`. If `x` is swallowed at `t` (exposed before `t`, not at `t`),
then `V t = W t` and `W < V` before `t`.

* `stopDrive`: the driver frozen after `t₀`; exposure up to `t₀` only reads the driver on `[0, t₀]`
  (`exposed_stop`).
* `not_exposed_of_contact_local`: the local form of `N2_6Core.not_exposed_of_contact`, by applying
  it to the frozen driver and the frozen force point (after a contact the frozen gap is `0`, and
  `2/0 = 0` adds nothing).
* `contact_of_swallows`: the gap closes exactly at the swallowing time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_7Contact

open IGBlueprint IGBlueprint.Lib.N2_6

/-- The driver frozen after time `t₀`. -/
def stopDrive (a : Drive) (t₀ : ℝ≥0) : Drive where
  W s := a.W (min s t₀)
  V := a.V
  life := a.life

theorem exposed_stop (a : Drive) {x : ℝ} {t₀ : ℝ≥0} (h : a.exposed x t₀) :
    (stopDrive a t₀).exposed x t₀ := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, hu.1, fun s hs => ⟨(hu.2 s hs).1, ?_⟩⟩
  have hd : (stopDrive a t₀).realDriver s = a.realDriver s := by
    show a.W (min s.toNNReal t₀) = a.W s.toNNReal
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  rw [hd]
  exact (hu.2 s hs).2

/-- **No exposure at a contact**, with the force-point equation only up to the contact time. -/
theorem not_exposed_of_contact_local (a : Drive) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {V : ℝ≥0 → ℝ} (hVc : Continuous V) {x : ℝ} (hx : 0 < x) (hV0 : V 0 = x) {t₀ : ℝ≥0}
    (hV : ∀ t : ℝ≥0, t ≤ t₀ → V t = x + ∫ s in (0 : ℝ)..t, 2 / gapF V a.W s)
    (hint : IntervalIntegrable (fun s => 2 / gapF V a.W s) volume 0 t₀)
    (ht₀ : V t₀ = a.W t₀) : ¬ a.exposed x t₀ := by
  set V' : ℝ≥0 → ℝ := fun s => V (min s t₀) with hV'def
  have hcm : Continuous fun s : ℝ≥0 => min s t₀ := continuous_id.min continuous_const
  have hW' : Continuous (stopDrive a t₀).W := hW.comp hcm
  have hW0' : (stopDrive a t₀).W 0 = 0 := by
    show a.W (min 0 t₀) = 0
    rw [show min (0 : ℝ≥0) t₀ = 0 from min_eq_left (by positivity), hW0]
  have hV'c : Continuous V' := hVc.comp hcm
  have hV0' : V' 0 = x := by
    show V (min 0 t₀) = x
    rw [show min (0 : ℝ≥0) t₀ = 0 from min_eq_left (by positivity), hV0]
  have hcon : V' t₀ = (stopDrive a t₀).W t₀ := by
    show V (min t₀ t₀) = a.W (min t₀ t₀)
    rw [min_self]
    exact ht₀
  have hg : ∀ s : ℝ, s ≤ t₀ → gapF V' (stopDrive a t₀).W s = gapF V a.W s := fun s hs => by
    show V (min s.toNNReal t₀) - a.W (min s.toNNReal t₀) = V s.toNNReal - a.W s.toNNReal
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs)]
  have hg0 : ∀ s : ℝ, (t₀ : ℝ) ≤ s → gapF V' (stopDrive a t₀).W s = 0 := fun s hs => by
    have h1 : t₀ ≤ s.toNNReal := by
      have := Real.toNNReal_le_toNNReal hs
      rwa [Real.toNNReal_coe] at this
    show V (min s.toNNReal t₀) - a.W (min s.toNNReal t₀) = 0
    rw [min_eq_right h1, ht₀, sub_self]
  have hV' : ∀ t : ℝ≥0, V' t = x + ∫ s in (0 : ℝ)..t, 2 / gapF V' (stopDrive a t₀).W s := by
    intro t
    rcases le_total t t₀ with h | h
    · show V (min t t₀) = _
      rw [min_eq_left h, hV t h]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      show 2 / gapF V a.W s = 2 / gapF V' (stopDrive a t₀).W s
      rw [hg s (hs.2.trans (NNReal.coe_le_coe.2 h))]
    · show V (min t t₀) = _
      rw [min_eq_right h, hV t₀ le_rfl]
      have hint' : IntervalIntegrable (fun s => 2 / gapF V' (stopDrive a t₀).W s) volume 0 t₀ := by
        refine (intervalIntegrable_congr fun s hs => ?_).1 hint
        rw [uIoc_of_le t₀.coe_nonneg] at hs
        show 2 / gapF V a.W s = 2 / gapF V' (stopDrive a t₀).W s
        rw [hg s hs.2]
      have hint2 : IntervalIntegrable (fun s => 2 / gapF V' (stopDrive a t₀).W s) volume t₀ t := by
        refine (intervalIntegrable_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).2
          intervalIntegrable_const
        rw [uIoc_of_le (NNReal.coe_le_coe.2 h)] at hs
        show 2 / gapF V' (stopDrive a t₀).W s = 0
        rw [hg0 s hs.1.le, div_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint' hint2]
      have hz : ∫ s in (t₀ : ℝ)..t, 2 / gapF V' (stopDrive a t₀).W s = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_]
        · exact intervalIntegral.integral_zero
        · rw [uIcc_of_le (NNReal.coe_le_coe.2 h)] at hs
          show 2 / gapF V' (stopDrive a t₀).W s = 0
          rw [hg0 s hs.1, div_zero]
      rw [hz, add_zero]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le t₀.coe_nonneg] at hs
      show 2 / gapF V a.W s = 2 / gapF V' (stopDrive a t₀).W s
      rw [hg s hs.2]
  exact fun hE => not_exposed_of_contact (stopDrive a t₀) hW' hW0' hV'c hx hV0' hV' hcon
    (exposed_stop a hE)

/-- **The gap closes at the swallowing** (IG.tex 957-961, for a swallowing time where the
force-point equation still holds): `V t = W t`, and `W < V` before `t`. -/
theorem contact_of_swallows (a : Drive) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {V : ℝ≥0 → ℝ} (hVc : Continuous V) {x : ℝ} (hx : 0 < x) (hV0 : V 0 = x) {t : ℝ≥0}
    (hle : ∀ v : ℝ≥0, v ≤ t → a.W v ≤ V v)
    (hV : ∀ v : ℝ≥0, v ≤ t → V v = x + ∫ s in (0 : ℝ)..v, 2 / gapF V a.W s)
    (hint : ∀ v : ℝ≥0, v ≤ t → IntervalIntegrable (fun s => 2 / gapF V a.W s) volume 0 v)
    (hs : a.swallows x t) : V t = a.W t ∧ ∀ v : ℝ≥0, v < t → a.W v < V v := by
  have hbefore : ∀ v : ℝ≥0, v < t → a.W v < V v := fun v hv =>
    lt_of_le_of_ne (hle v hv.le) fun he =>
      not_exposed_of_contact_local a hW hW0 hVc hx hV0 (fun u hu => hV u (hu.trans hv.le))
        (hint v hv.le) he.symm (hs.2.2.2 v hv)
  refine ⟨?_, hbefore⟩
  by_contra hne
  have hlt : a.W t < V t := lt_of_le_of_ne (hle t le_rfl) fun h => hne h.symm
  have hpos : ∀ v : ℝ≥0, v ≤ t → a.W v < V v := fun v hv =>
    hv.lt_or_eq.elim (hbefore v) fun h => h ▸ hlt
  apply hs.2.2.1
  refine ⟨fun s => ((gapF V a.W s : ℝ) : ℂ),
    Complex.continuous_ofReal.comp_continuousOn
      ((hVc.comp continuous_real_toNNReal).sub (hW.comp continuous_real_toNNReal)).continuousOn,
    fun s hs' => ⟨?_, ?_⟩⟩
  · have hsT : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs'.2
    show ((gapF V a.W s : ℝ) : ℂ) ≠ 0
    rw [Complex.ofReal_ne_zero]
    exact (sub_pos.2 (hpos _ hsT)).ne'
  · have hsT : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs'.2
    have hVs := hV s.toNNReal hsT
    rw [Real.coe_toNNReal _ hs'.1] at hVs
    have hcast : (∫ r in (0 : ℝ)..s, (2 : ℂ) / ((gapF V a.W r : ℝ) : ℂ)) =
        ((∫ r in (0 : ℝ)..s, 2 / gapF V a.W r : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun q _ => ?_
      simp
    have key : gapF V a.W s = x - a.realDriver s + ∫ r in (0 : ℝ)..s, 2 / gapF V a.W r := by
      show V s.toNNReal - a.W s.toNNReal =
        x - a.W s.toNNReal + ∫ r in (0 : ℝ)..s, 2 / gapF V a.W r
      rw [hVs]
      ring
    show ((gapF V a.W s : ℝ) : ℂ) = (x : ℂ) - (a.realDriver s : ℂ) +
      ∫ r in (0 : ℝ)..s, (2 : ℂ) / ((gapF V a.W r : ℝ) : ℂ)
    rw [hcast, key]
    simp only [Complex.ofReal_add, Complex.ofReal_sub]

end IGBlueprint.Lib.N2_7Contact
