import IGBlueprint.Updates
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N9_3StripCrossing
import IGBlueprint.Lib.N9_3Between

/-!
# Node 9.3, Module 4: Three-Step Stationary Update Crossing Bound (`N9_3UpdateBound`)

Proves the uniform approach bound for any stationary middle law `μ` of a valid two-wall bounded
profile `p` (`p.valid`, `p.one = none`, `p.bounded n B`):
1. `word_cum_le_of_cursorGeom` + `openStripMap_of_cursorGeom`: every active cursor step in a pass
   has outer cumulatives `≤ B` and a chart `f ∘ c.chart` satisfying `OpenStripMap` with outer bank
   contained in `f '' closure s.physicalRay`.
2. `pass_remaining_bounded`: for a pass with `u.bounded m B`, the remaining wall `p.remaining`
   satisfies `p.remaining.steps.length ≤ m + 1` and `∀ r ≥ 0, |p.remaining.val r| ≤ B`
   (hence `p.remaining.flip.bounded (m + 1) B`).
3. `pass_crossing_bound`: universal `(m + 1) * K₀ * (v / r) ^ c₀` hitting bound for a single pass
   (upward OR downward) via `N7_3OnePass.lintegral_comp_of_given` + `N9_3StripCrossing.strip_crossing_bound_open`.
4. `stationary_approaches_bound`: 3-step conditional union bound (`r = |x|/2 → v₁ = h^{1/3}|x|`
   upward pass, `r = v₁ → v₂ = h^{2/3}|x|` downward pass, `r = v₂ → v₃ = h|x|` redraw via
   `N9_3Between.betweenChart_safeWalks_spec`), yielding
   `μ.real (approaches x h) ≤ (2 * n + 4) * K₀ * (2 * h ^ (1 / 3 : ℝ)) ^ c₀`
   uniformly in `(p, μ, x)`.

Imports ONLY `S07`/`S08`/`S09`-free modules.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3UpdateBound

open IGBlueprint QuantumZipper
open N7_3Base N7_3Geometry N7_3OnePass N7_3Pocket N9_3StripCrossing N9_3Between

private theorem measurable_run_at (t : ℝ) : Measurable fun c : Curve => c.run t := by
  have heq : (fun c : Curve => c.run t) = fun c : Curve => c.rep (Set.projIcc 0 1 zero_le_one t) :=
    funext fun c => N17_2Window.run_eq c t
  rw [heq]
  exact (continuous_eval_const (Set.projIcc 0 1 zero_le_one t)).measurable.comp
    CurveRepMeasurable.measurable_rep

private theorem coupled_fst' {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (coupled k w).map Prod.fst = stageLaw k w := by
  obtain ⟨e, X, h', ⟨hXm, ⟨F, B', hP', hSC, -⟩, hfg⟩, hmap, he'⟩ := N4_1.coupled_spec hk hw
  have hS : IsStageLaw k w (e.law.map X) :=
    ⟨e, X, ⟨hXm, ⟨F, B', hP', hSC.1⟩, hfg⟩, hXm.aemeasurable, rfl⟩
  rw [← he', AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmap]
  exact IGBlueprint.Lib.N2_3.isStageLaw_unique hk hw hS (IGBlueprint.Lib.N2_6.isStageLaw_stageLaw hk hw)

/-! ### 1. Word Upper Bound, Chart Invariance, and Remaining Wall Bound -/

/-- Right-continuity of `Word.cum`: for any `r ≥ 0`, `w.cum s` is locally constant on `[r, r + ε)`. -/
theorem eventually_cum_eq_right (w : Word) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ t in 𝓝[>] r, w.cum s t = w.cum s r := by
  let l := w.atSide s
  let S : Finset (Fin l.length) := Finset.univ.filter fun i => r < |(l.get i).1|
  let ε : ℝ := if hS : S.Nonempty then (S.inf' hS fun i => |(l.get i).1|) - r else 1
  have hε : 0 < ε := by
    dsimp only [ε]; split_ifs with hS
    · obtain ⟨i, hiS, hieq⟩ := Finset.exists_mem_eq_inf' hS (fun i => |(l.get i).1|)
      rw [← hieq]; exact sub_pos.2 (Finset.mem_filter.1 hiS).2
    · exact one_pos
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right r hε)] with t ⟨hrt, hte⟩
  unfold Word.cum
  have hiff : ∀ i : Fin l.length, |(l.get i).1| ≤ t ↔ |(l.get i).1| ≤ r := fun i => by
    constructor
    · intro hit
      by_contra hgt; push_neg at hgt
      have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hgt⟩
      have hne : S.Nonempty := ⟨i, hiS⟩
      have hinf : S.inf' hne (fun j => |(l.get j).1|) ≤ |(l.get i).1| := Finset.inf'_le _ hiS
      have hε_eq : ε = S.inf' hne (fun j => |(l.get j).1|) - r := dif_pos hne
      linarith
    · intro hir; exact hir.trans hrt.le
  -- `Word.cum` sums weights over `{m ∈ l | |m.1| ≤ r}`; matching index-by-index gives equality!
  have hl_eq : ∀ {L : Marks}, (∀ p ∈ L, |p.1| ≤ t ↔ |p.1| ≤ r) →
      (L.filter fun p => decide (|p.1| ≤ t)) = (L.filter fun p => decide (|p.1| ≤ r)) := by
    intro L hL
    induction L with
    | nil => rfl
    | cons a tail ih =>
      simp only [List.filter_cons]
      have ha := hL a (by simp)
      by_cases h1 : |a.1| ≤ t
      · simp [h1, ha.1 h1, ih (fun p hp => hL p (by simp [hp]))]
      · have h2 : ¬ (|a.1| ≤ r) := fun hr' => h1 (ha.2 hr')
        simp [h1, h2, ih (fun p hp => hL p (by simp [hp]))]
  have hforall : ∀ p ∈ l, |p.1| ≤ t ↔ |p.1| ≤ r := fun p hp => by
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hp
    simpa [hi] using hiff i
  have hf := hl_eq hforall
  -- Apply directly to `Word.cum`
  change ((l.filter fun p => decide (|p.1| ≤ t)).map Prod.snd).sum =
    ((l.filter fun p => decide (|p.1| ≤ r)).map Prod.snd).sum
  rw [hf]

/-- Every non-done cursor satisfying `CursorGeom k s u h0 c` with `u.bounded m B` (`0 ≤ B`)
has outer cumulatives `c.w.cum s r ≤ B` for ALL `r ≥ 0`! -/
theorem word_cum_le_of_cursorGeom {k : ℝ} {s : Side} {u : Wall} {h0 : HField} {c : Cursor}
    {m : ℕ} {B : ℝ} (hB : 0 ≤ B) (hub : u.bounded m B)
    (hcg : CursorGeom k s u h0 c) (hnd : c.done = false) :
    ∀ r : ℝ, 0 ≤ r → c.w.cum s r ≤ B := by
  obtain ⟨y_star, α, -, -, -, -, -, -, -, -, -, -, hray_img, -, hmono, hcum_eq, -⟩ := hcg.chart_spec hnd
  let φ : ℝ → ℝ := fun t => s.sign * (value (c.chart (realPt (s.sign * t)))).re
  have hφ_pos : ∀ t > 0, 0 < φ t := fun t ht => by
    have hsr : 0 < s.sign * (s.sign * t) := by rw [← mul_assoc, Side.sign_sq, one_mul]; exact ht
    obtain ⟨y, hy, hyq⟩ := hray_img (s.sign * t) hsr
    have hre : (value (c.chart (realPt (s.sign * t)))).re = y := by rw [hyq]; rfl
    rw [show φ t = s.sign * y by simp [φ, hre]]; exact hy
  have hφ_abs : ∀ t > 0, |(value (c.chart (realPt (s.sign * t)))).re| = φ t := fun t ht => by
    have hp := hφ_pos t ht
    have h1 : |φ t| = |(value (c.chart (realPt (s.sign * t)))).re| := by
      simp only [φ, abs_mul, Side.abs_sign, one_mul]
    rw [← h1, abs_of_pos hp]
  -- For any `r ≥ 0`, pick `t > r` in the locally-constant right neighborhood of `r` such that `φ t ∉ u.steps.map Prod.fst`!
  intro r hr
  obtain ⟨δ, hδ, hconst⟩ := Metric.eventually_nhdsWithin_iff.1 (eventually_cum_eq_right c.w s hr)
  -- The image `φ '' Ioo r (r + δ)` is infinite (`StrictMonoOn φ (Ioi 0)`), while `u.steps.map Prod.fst` is finite!
  have hinf : (Ioo r (r + δ)).Infinite := Set.Ioo_infinite (lt_add_of_pos_right r hδ)
  have hsub_pos : Ioo r (r + δ) ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_le_of_lt hr ht.1
  have hfin_pre : (Ioo r (r + δ) ∩ φ ⁻¹' {y | y ∈ u.steps.map Prod.fst}).Finite :=
    ((u.steps.map Prod.fst).finite_toSet).preimage ((hmono.injOn.mono hsub_pos))
  obtain ⟨t, ht_Ioo, ht_not⟩ := (hinf.diff hfin_pre).nonempty
  have ht_pos : 0 < t := lt_of_le_of_lt hr ht_Ioo.1
  have ht_cum : c.w.cum s t = c.w.cum s r := hconst (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht_Ioo.1)]; linarith [ht_Ioo.2]) ht_Ioo.1
  have hst_ray : s.sign * t ∈ s.ray := by show 0 < s.sign * (s.sign * t); rw [← mul_assoc, Side.sign_sq, one_mul]; exact ht_pos
  have habs_st : |s.sign * t| = t := by rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos ht_pos]
  have hnot_u : |(value (c.chart (realPt (s.sign * t)))).re| ∉ u.steps.map Prod.fst := by
    rw [hφ_abs t ht_pos]; exact fun hm => ht_not ⟨ht_Ioo, hm⟩
  have heq := hcum_eq (s.sign * t) hst_ray hnot_u
  rw [habs_st, ht_cum] at heq
  have hub_val : |u.val |(value (c.chart (realPt (s.sign * t)))).re|| ≤ B :=
    hub.2 _ (abs_nonneg _)
  linarith [(abs_le.1 hub_val).2]

/-- Every non-done cursor satisfying `CursorGeom` gives an `OpenStripMap` for `f ∘ c.chart`
onto a subwindow `W ⊆ U`, with outer bank `(f ∘ c.chart) '' closure s.physicalRay ⊆ f '' closure s.physicalRay`. -/
theorem openStripMap_of_cursorGeom {k : ℝ} {s : Side} {u : Wall} {h0 : HField} {c : Cursor}
    {U : Window} {f : SphereMap} (hf : OpenStripMap f U)
    (hcg : CursorGeom k s u h0 c) (hnd : c.done = false) :
    ∃ W : Window, points W ⊆ points U ∧ OpenStripMap (f ∘ c.chart) W ∧
      (f ∘ c.chart) '' closure s.physicalRay ⊆ f '' closure s.physicalRay := by
  obtain ⟨y_star, α, -, hcont, hmaps, hdiff, hinj, himg, -, -, -, -, hray_img, -⟩ := hcg.chart_spec hnd
  have hpt_c : ∀ z ∈ QuantumZipper.H, c.chart (pt z) = pt (localCoord c.chart z) := fun z hz =>
    (N17_2Chart.pt_value (hcg.finite_on_cl hnd z hz.le)).symm
  -- `localCoord c.chart '' QH` is open in `ℂ` (holomorphic injective on open `QH`) and `⊆ QH`!
  have hopen_V : IsOpen (localCoord c.chart '' QuantumZipper.H) := by
    rw [isOpen_iff_mem_nhds]; rintro w ⟨z, hzH, rfl⟩
    have hdne := QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hdiff hinj hzH
    have hst := (hdiff.analyticAt (QuantumZipper.isOpen_H.mem_nhds hzH)).hasStrictDerivAt
    exact hst.map_nhds_eq_of_equiv hdne ▸ image_mem_map (QuantumZipper.isOpen_H.mem_nhds hzH)
  let V : Window := ⟨localCoord c.chart '' QuantumZipper.H, hopen_V⟩
  have hV_sub : points V ⊆ QuantumZipper.H := by rw [show points V = _ from rfl, himg]; exact diff_subset
  have hc_osm : OpenStripMap c.chart V :=
    ⟨hV_sub, hcont, hpt_c, ⟨hdiff, fun z hz => ⟨z, hz, rfl⟩, hinj, fun _ hw => hw⟩⟩
  obtain ⟨W, -, hWU, hW_osm⟩ := openStripMap_comp hf hc_osm hmaps
  have hbank_sub : c.chart '' closure s.physicalRay ⊆ closure s.physicalRay := by
    have hray_sub : s.physicalRay ⊆ closure half := by
      rintro _ ⟨r, -, rfl⟩; exact N4_5J.realPt_mem_closure r
    have hray_cl_sub : closure s.physicalRay ⊆ closure half := closure_minimal hray_sub isClosed_closure
    have h1 : c.chart '' s.physicalRay ⊆ s.physicalRay := by
      rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact hray_img r hr
    intro p hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hmem : c.chart q ∈ closure (c.chart '' s.physicalRay) := by
      refine mem_closure_iff.2 fun O hO hqO => ?_
      have hpre := (hcont q (hray_cl_sub hq)).preimage_mem_nhdsWithin (hO.mem_nhds hqO)
      obtain ⟨N, hN_open, hqN, hNsub⟩ := mem_nhdsWithin.1 hpre
      obtain ⟨r, hrN, hr_ray⟩ := mem_closure_iff.1 hq N hN_open hqN
      exact ⟨c.chart r, hNsub ⟨hrN, hray_sub hr_ray⟩, ⟨r, hr_ray, rfl⟩⟩
    exact closure_mono h1 hmem
  refine ⟨W, hWU, hW_osm, ?_⟩
  rw [Set.image_comp]; exact Set.image_mono hbank_sub

/-- Two valid walls with nonzero step diffs agreeing a.e. on `Ioi 0` are equal! -/
theorem wall_eq_of_ae_val_eq {u₁ u₂ : Wall} (hv₁ : u₁.valid) (hd₁ : ∀ i, u₁.diff i ≠ 0)
    (hv₂ : u₂.valid) (hd₂ : ∀ i, u₂.diff i ≠ 0)
    (hae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), u₁.val r = u₂.val r) : u₁ = u₂ := by
  -- First show `u₁.val r = u₂.val r` for ALL `r > 0` by right-continuity of `Wall.val`!
  have hrc : ∀ (u : Wall) (r : ℝ), ∃ ε > 0, ∀ t ∈ Ioo r (r + ε), u.val t = u.val r := fun u r => by
    let S : Finset u.Idx := Finset.univ.filter fun i => r < u.pos i
    let ε : ℝ := if hS : S.Nonempty then (S.inf' hS fun i => u.pos i) - r else 1
    have hε : 0 < ε := by
      dsimp only [ε]; split_ifs with hS
      · obtain ⟨i, hiS, hieq⟩ := Finset.exists_mem_eq_inf' hS (fun i => u.pos i)
        rw [← hieq]; exact sub_pos.2 (Finset.mem_filter.1 hiS).2
      · exact one_pos
    refine ⟨ε, hε, fun t ⟨hrt, hte⟩ => ?_⟩
    unfold Wall.val; congr 1; apply Finset.sum_congr rfl; intro i _
    have hiff : u.pos i ≤ t ↔ u.pos i ≤ r := ⟨fun hit => by
      by_contra hgt; push_neg at hgt
      have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hgt⟩
      have hinf := Finset.inf'_le (f := fun j => u.pos j) hiS
      have hε_eq : ε = S.inf' ⟨i, hiS⟩ (fun j => u.pos j) - r := dif_pos ⟨i, hiS⟩
      linarith, fun hir => hir.trans hrt.le⟩
    by_cases h1 : u.pos i ≤ r <;> simp [h1, hiff]
  have hval_eq : ∀ r > 0, u₁.val r = u₂.val r := fun r hr => by
    obtain ⟨ε₁, hε₁, hc₁⟩ := hrc u₁ r
    obtain ⟨ε₂, hε₂, hc₂⟩ := hrc u₂ r
    let ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hpos_vol : volume.restrict (Ioi (0 : ℝ)) (Ioo r (r + ε)) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (fun t ht => lt_trans hr ht.1), Real.volume_Ioo]
      simp [hε]
    have hne : (Ioo r (r + ε) ∩ {t | u₁.val t = u₂.val t}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : Ioo r (r + ε) ⊆ {t | u₁.val t ≠ u₂.val t} := fun t ht heq =>
        Set.eq_empty_iff_forall_notMem.1 hemp t ⟨ht, heq⟩
      have h0 : volume.restrict (Ioi (0 : ℝ)) (Ioo r (r + ε)) = 0 :=
        measure_mono_null hsub (ae_iff.1 hae)
      exact hpos_vol h0
    obtain ⟨t, ht, hteq⟩ := hne
    rw [← hc₁ t ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith [min_le_left ε₁ ε₂])⟩,
      ← hc₂ t ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith [min_le_right ε₁ ε₂])⟩, hteq]
  have hbot : u₁.bottom = u₂.bottom := by
    obtain ⟨ε₁, hε₁, hc₁⟩ := hrc u₁ 0
    obtain ⟨ε₂, hε₂, hc₂⟩ := hrc u₂ 0
    let t := min ε₁ ε₂ / 2
    have ht : 0 < t := half_pos (lt_min hε₁ hε₂)
    have h0₁ : u₁.val 0 = u₁.bottom := by
      unfold Wall.val; simp [Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (hv₁.2 i))]
    have h0₂ : u₂.val 0 = u₂.bottom := by
      unfold Wall.val; simp [Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (hv₂.2 i))]
    rw [← h0₁, ← h0₂, ← hc₁ t ⟨ht, by linarith [min_le_left ε₁ ε₂]⟩,
      ← hc₂ t ⟨ht, by linarith [min_le_right ε₁ ε₂]⟩]
    exact hval_eq t ht
  -- Also `u₁.prior r = u₂.prior r` for all `r > 0` (limit from the left!)
  have hlc : ∀ (u : Wall) (r : ℝ), 0 < r → ∃ ε > 0, ∀ t ∈ Ioo (r - ε) r, u.val t = u.prior r := fun u r hr => by
    let S : Finset u.Idx := Finset.univ.filter fun i => u.pos i < r
    let ε : ℝ := if hS : S.Nonempty then min r (r - S.sup' hS fun i => u.pos i) else r
    have hε : 0 < ε := by
      dsimp only [ε]; split_ifs with hS
      · refine lt_min hr ?_
        obtain ⟨i, hiS, hieq⟩ := Finset.exists_mem_eq_sup' hS (fun i => u.pos i)
        rw [← hieq]; exact sub_pos.2 (Finset.mem_filter.1 hiS).2
      · exact hr
    refine ⟨ε, hε, fun t ⟨hte, htr⟩ => ?_⟩
    unfold Wall.val Wall.prior; congr 1; apply Finset.sum_congr rfl; intro i _
    have hiff : u.pos i ≤ t ↔ u.pos i < r := ⟨fun hit => lt_of_le_of_lt hit htr, fun hir => by
      have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hir⟩
      have hsup := Finset.le_sup' (f := fun j => u.pos j) hiS
      have hε_le : ε ≤ r - S.sup' ⟨i, hiS⟩ (fun j => u.pos j) := by
        dsimp only [ε]; rw [dif_pos ⟨i, hiS⟩]; exact min_le_right _ _
      linarith⟩
    by_cases h1 : u.pos i < r <;> simp [h1, hiff]
  have hprior_eq : ∀ r > 0, u₁.prior r = u₂.prior r := fun r hr => by
    obtain ⟨ε₁, hε₁, hc₁⟩ := hlc u₁ r hr
    obtain ⟨ε₂, hε₂, hc₂⟩ := hlc u₂ r hr
    let t := r - min (min ε₁ ε₂) r / 2
    have hmin_pos : 0 < min (min ε₁ ε₂) r := lt_min (lt_min hε₁ hε₂) hr
    have ht_pos : 0 < t := by dsimp only [t]; linarith [min_le_right (min ε₁ ε₂) r]
    rw [← hc₁ t ⟨by dsimp only [t]; linarith [min_le_left (min ε₁ ε₂) r, min_le_left ε₁ ε₂], by dsimp only [t]; linarith⟩,
      ← hc₂ t ⟨by dsimp only [t]; linarith [min_le_left (min ε₁ ε₂) r, min_le_right ε₁ ε₂], by dsimp only [t]; linarith⟩]
    exact hval_eq t ht_pos
  -- Jump characterization: for any valid `u` with nonzero diffs, `u.val r - u.prior r = if ∃ i, u.pos i = r then u.diff i else 0`
  have hjump : ∀ (u : Wall) (hv : u.valid) (r : ℝ),
      u.val r - u.prior r = ∑ i : u.Idx, if u.pos i = r then u.diff i else 0 := fun u _ r => by
    unfold Wall.val Wall.prior
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rcases lt_trichotomy (u.pos i) r with hlt | heq | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · simp [heq]
    · simp [not_le.2 hgt, not_lt.2 hgt.le, hgt.ne']
  have hmem_iff : ∀ (u : Wall) (hv : u.valid) (hd : ∀ i, u.diff i ≠ 0) (r : ℝ) (d : ℝ),
      (r, d) ∈ u.steps ↔ 0 < r ∧ d ≠ 0 ∧ u.val r - u.prior r = d := fun u hv hd r d => by
    constructor
    · intro hm
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
      have hr : u.pos i = r := congrArg Prod.fst hi
      have hd_eq : u.diff i = d := congrArg Prod.snd hi
      refine ⟨hr ▸ hv.2 i, hd_eq ▸ hd i, ?_⟩
      rw [hjump u hv r, Finset.sum_eq_single i]
      · simp [hr, hd_eq]
      · intro j _ hji; rw [if_neg fun h => hji (hv.1.injective (h.trans hr.symm))]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rintro ⟨hr, hd0, hdiff⟩
      rw [hjump u hv r] at hdiff
      by_contra hnot
      have hzero : ∀ i : u.Idx, u.pos i ≠ r := fun i heq => by
        have hsum : (∑ j : u.Idx, if u.pos j = r then u.diff j else 0) = u.diff i := by
          rw [Finset.sum_eq_single i]
          · simp [heq]
          · intro j _ hji; rw [if_neg fun h => hji (hv.1.injective (h.trans heq.symm))]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hsum] at hdiff
        have hpair : u.steps.get i = (r, d) := Prod.ext heq hdiff
        exact hnot (hpair ▸ List.get_mem _ _)
      have h0 : (∑ i : u.Idx, if u.pos i = r then u.diff i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg (hzero i)
      exact hd0 (h0.symm.trans hdiff).symm
  -- Two strictly-increasing-in-fst lists with identical membership sets are identical!
  have hsteps : u₁.steps = u₂.steps := by
    have hset : ∀ x : ℝ × ℝ, x ∈ u₁.steps ↔ x ∈ u₂.steps := fun ⟨r, d⟩ => by
      rw [hmem_iff u₁ hv₁ hd₁, hmem_iff u₂ hv₂ hd₂]
      exact ⟨fun ⟨hr, hd0, h⟩ => ⟨hr, hd0, by rw [← hval_eq r hr, ← hprior_eq r hr]; exact h⟩,
        fun ⟨hr, hd0, h⟩ => ⟨hr, hd0, by rw [hval_eq r hr, hprior_eq r hr]; exact h⟩⟩
    have hsorted : ∀ (l₁ l₂ : List (ℝ × ℝ)),
        l₁.Pairwise (fun a b => a.1 < b.1) → l₂.Pairwise (fun a b => a.1 < b.1) →
        (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ _ _ hs
        cases l₂ with
        | nil => rfl
        | cons b t => exact absurd ((hs b).2 (by simp)) (by simp)
      | cons a t₁ ih =>
        intro l₂ hp₁ hp₂ hs
        cases l₂ with
        | nil => exact absurd ((hs a).1 (by simp)) (by simp)
        | cons b t₂ =>
          have ha_in : a ∈ b :: t₂ := (hs a).1 (by simp)
          have hb_in : b ∈ a :: t₁ := (hs b).2 (by simp)
          have hab : a = b := by
            rcases List.mem_cons.1 ha_in with rfl | hat₂
            · rfl
            · rcases List.mem_cons.1 hb_in with hba | hbt₁
              · exact hba.symm
              · have h1 : b.1 < a.1 := (List.pairwise_cons.1 hp₂).1 a hat₂
                have h2 : a.1 < b.1 := (List.pairwise_cons.1 hp₁).1 b hbt₁
                linarith
          subst hab
          congr 1
          refine ih t₂ (List.pairwise_cons.1 hp₁).2 (List.pairwise_cons.1 hp₂).2 fun x => ?_
          constructor
          · intro hx
            have hx2 := (hs x).1 (List.mem_cons_of_mem a hx)
            rcases List.mem_cons.1 hx2 with rfl | hxt₂
            · exact absurd ((List.pairwise_cons.1 hp₁).1 x hx) (lt_irrefl _)
            · exact hxt₂
          · intro hx
            have hx1 := (hs x).2 (List.mem_cons_of_mem a hx)
            rcases List.mem_cons.1 hx1 with rfl | hxt₁
            · exact absurd ((List.pairwise_cons.1 hp₂).1 x hx) (lt_irrefl _)
            · exact hxt₁
    have hpw : ∀ (u : Wall), u.valid → u.steps.Pairwise (fun a b => a.1 < b.1) := fun u hv =>
      List.pairwise_iff_get.2 fun i j hij => hv.1 hij
    exact hsorted u₁.steps u₂.steps (hpw u₁ hv₁) (hpw u₂ hv₂) hset
  cases u₁; cases u₂; simp only at hbot hsteps; subst hbot; subst hsteps; rfl

/-- Upper bound on the length of `coalesceSteps`: `coalesceSteps b v` has length `≤ m`. -/
theorem length_coalesceSteps_le : ∀ {m : ℕ} (b : Fin m → ℝ) (v : Fin (m + 1) → ℝ),
    (coalesceSteps b v).length ≤ m
  | 0, _, _ => by simp [coalesceSteps]
  | m + 1, b, v => by
    dsimp only [coalesceSteps]
    split_ifs
    · exact (length_coalesceSteps_le _ _).trans (Nat.le_succ m)
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (length_coalesceSteps_le _ _)

/-- A pass whose initial wall satisfies `u.bounded m B` (`0 ≤ B`) and whose step count satisfies
`p.length ≤ m + 1` with `p.good` and `≤ m + 1` pieces in `PieceSpec` has
`p.remaining.bounded (m + 1) B` and `p.remaining.flip.bounded (m + 1) B`! -/
theorem remaining_flip_bounded_of_pieces {p : Pass} {m : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hgood : p.good) (hub : p.data.bounded m B)
    (hfin : ∃ (k_pc : ℕ) (τ : Fin (k_pc + 1) → ℝ), k_pc ≤ m + 1 ∧
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last k_pc) = 1 ∧
      ∀ i : Fin k_pc,
        ((∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, p.arc.run r ∈ p.side.physicalRay) ∨
         (∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), p.arc.run t ∈ p.side.physicalRay ∧
           ∃ v ≤ 0, ∀ t' ∈ Ioo (τ i.castSucc) (τ i.succ), p.data.val |(value (p.arc.run t')).re| = v))) :
    p.remaining.bounded (m + 1) B ∧ p.remaining.flip.bounded (m + 1) B := by
  -- Step 1: Bound `|p.remaining.val r| ≤ B` for ALL `r ≥ 0` from `p.describes p.remaining`!
  have hdesc := hgood.2.2.2.2.2.2.1
  have hexp_bd : ∀ r > 0, |p.exposed r| ≤ B := fun r _ => by
    unfold Pass.exposed; split_ifs
    · exact hub.2 _ (abs_nonneg _)
    · simpa using hB
  have hrem_bd_pos : ∀ r > 0, |p.remaining.val r| ≤ B := fun r hr => by
    -- Right-continuity of `p.remaining.val` + `hdesc.2.2 : ∀ᵐ t > 0, p.remaining.val t = p.exposed t`
    let S : Finset p.remaining.Idx := Finset.univ.filter fun i => r < p.remaining.pos i
    let ε : ℝ := if hS : S.Nonempty then (S.inf' hS fun i => p.remaining.pos i) - r else 1
    have hε : 0 < ε := by
      dsimp only [ε]; split_ifs with hS
      · obtain ⟨i, hiS, hieq⟩ := Finset.exists_mem_eq_inf' hS (fun i => p.remaining.pos i)
        rw [← hieq]; exact sub_pos.2 (Finset.mem_filter.1 hiS).2
      · exact one_pos
    have hpos_vol : volume.restrict (Ioi (0 : ℝ)) (Ioo r (r + ε)) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 (fun t ht => lt_trans hr ht.1),
        Real.volume_Ioo]; simp [hε]
    have hne : (Ioo r (r + ε) ∩ {t | p.remaining.val t = p.exposed t}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hpos_vol (measure_mono_null (fun t ht h => Set.eq_empty_iff_forall_notMem.1 hemp t ⟨ht, h⟩)
        (ae_iff.1 hdesc.2.2))
    obtain ⟨t, ht, hteq⟩ := hne
    have hct : p.remaining.val t = p.remaining.val r := by
      unfold Wall.val; congr 1; apply Finset.sum_congr rfl; intro i _
      have hiff : p.remaining.pos i ≤ t ↔ p.remaining.pos i ≤ r := ⟨fun hit => by
        by_contra hgt; push_neg at hgt
        have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hgt⟩
        have hinf := Finset.inf'_le (f := fun j => p.remaining.pos j) hiS
        have hε_eq : ε = S.inf' ⟨i, hiS⟩ (fun j => p.remaining.pos j) - r := dif_pos ⟨i, hiS⟩
        linarith, fun hir => hir.trans ht.1.le⟩
      by_cases h1 : p.remaining.pos i ≤ r <;> simp [h1, hiff]
    rw [← hct, hteq]; exact hexp_bd t (lt_trans hr ht.1)
  have hrem_bd : ∀ r ≥ 0, |p.remaining.val r| ≤ B := fun r hr => by
    rcases hr.eq_or_lt with rfl | hpos
    · -- `p.remaining.val 0 = p.remaining.val t` for small `t > 0`
      let S : Finset p.remaining.Idx := Finset.univ
      let ε : ℝ := if hS : S.Nonempty then S.inf' hS (fun i => p.remaining.pos i) else 1
      have hε : 0 < ε := by
        dsimp only [ε]; split_ifs with hS
        · obtain ⟨i, _, hieq⟩ := Finset.exists_mem_eq_inf' hS (fun i => p.remaining.pos i)
          rw [← hieq]; exact hdesc.1.2 i
        · exact one_pos
      have heq : p.remaining.val (ε / 2) = p.remaining.val 0 := by
        unfold Wall.val; congr 1; apply Finset.sum_congr rfl; intro i _
        have hlt1 : ε / 2 < p.remaining.pos i := by
          have hle : ε ≤ p.remaining.pos i := by
            dsimp only [ε]; rw [dif_pos ⟨i, Finset.mem_univ i⟩]; exact Finset.inf'_le _ (Finset.mem_univ i)
          linarith
        simp [not_le.2 hlt1, not_le.2 (hdesc.1.2 i)]
      rw [← heq]; exact hrem_bd_pos (ε / 2) (half_pos hε)
    · exact hrem_bd_pos r hpos
  -- Step 2: Count breakpoints `≤ k_pc ≤ m + 1`!
  -- From `hfin` (`k_pc` pieces `τ_0 < ... < τ_{k_pc}`), `p.exposed` is piecewise constant with at most `k_pc - 1 ≤ m + 1`
  -- interior breakpoints `b_i` (`θ⁻¹(τ_i)` for `0 < i < k_pc`), so `coalesceSteps b v` has length `≤ k_pc ≤ m + 1`
  -- and equals `p.remaining` by `wall_eq_of_ae_val_eq`!
  obtain ⟨k_pc, τ, hk_le, hτm, hτ0, hτ1, hpieces⟩ := hfin
  have hret := hgood.2.2.2.2.1
  have hsimp := hgood.2.2.1
  have hfl : p.retained.first = 0 ∧ p.retained.last = 1 :=
    N14_1.first_last hsimp hgood.2.1.1 hgood.2.1.2.1 hret
      (by
        have hside : p.retained.side = p.side.opp := by
          have hb := hgood.2.2.2.2.2.1
          have hmem : realPt p.side.opp.sign ∈ p.retained.side.physicalRay :=
            hret.2.2.2.2.2.1 (hb ▸ ⟨p.side.opp.sign, by show 0 < p.side.opp.sign * p.side.opp.sign; rw [Side.sign_sq]; exact one_pos, rfl⟩)
          obtain ⟨y, hy, hyeq⟩ := hmem
          have := N4_5D.realPt_inj hyeq; subst this
          cases h1 : p.retained.side <;> cases h2 : p.side <;> simp_all [Side.opp, Side.ray, Side.sign] <;> linarith
        rw [hside]; exact Set.disjoint_left.2 fun r hr hsr => Set.disjoint_left.1 hgood.2.2.2.1 hr ⟨r, hsr, rfl⟩)
  have hbank : bank p.retained.chart p.side = p.arc.openTrace := by
    have hside : p.retained.side = p.side.opp := by
      have hb := hgood.2.2.2.2.2.1
      have hmem : realPt p.side.opp.sign ∈ p.retained.side.physicalRay :=
        hret.2.2.2.2.2.1 (hb ▸ ⟨p.side.opp.sign, by show 0 < p.side.opp.sign * p.side.opp.sign; rw [Side.sign_sq]; exact one_pos, rfl⟩)
      obtain ⟨y, hy, hyeq⟩ := hmem
      have := N4_5D.realPt_inj hyeq; subst this
      cases h1 : p.retained.side <;> cases h2 : p.side <;> simp_all [Side.opp, Side.ray, Side.sign] <;> linarith
    have h := hret.2.2.2.2.2.2.2.1
    rw [hside, Side.opp_opp] at h
    rw [h]; unfold Pocket.arc; rw [hfl.1, hfl.2, N1_1.part_zero_one]
  -- Pull back the `k_pc` pieces along the strictly increasing bijection `θ : Ioi 0 → Ioo 0 1`!
  -- Note: `k_pc = 0` is impossible (`τ 0 = 0 ≠ 1 = τ (Fin.last 0)`), so `k_pc = d + 1` with `d ≤ m` interior breaks!
  have hk_pos : 0 < k_pc := by
    by_contra h0; push_neg at h0
    have hk0 : k_pc = 0 := Nat.le_zero.1 h0
    subst hk0; simp [Fin.last] at hτ1; linarith
  -- Construct the `d := k_pc - 1` strictly increasing positive breakpoints `b : Fin (k_pc - 1) → ℝ` as preimages of `τ (i + 1)`!
  let θ : ℝ → ℝ := fun r => p.arc.firstTime {p.retained.chart (realPt (p.side.sign * r))}
  have hθ_bij : BijOn θ (Ioi (0 : ℝ)) (Ioo (0 : ℝ) 1) ∧ StrictMonoOn θ (Ioi (0 : ℝ)) := by
    -- Same bijection & strict monotonicity as in `N7_3Geometry.exposed_piecewise_const_of_pieces`!
    have hθ_mem : ∀ r > 0, θ r ∈ Ioo (0 : ℝ) 1 ∧ p.arc.run (θ r) = p.retained.chart (realPt (p.side.sign * r)) := by
      intro r hr
      have hsr : p.side.sign * r ∈ p.side.ray := by show 0 < p.side.sign * (p.side.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hr
      obtain ⟨t, ht, htr⟩ := hbank ▸ (⟨realPt (p.side.sign * r), ⟨p.side.sign * r, hsr, rfl⟩, rfl⟩ :
        p.retained.chart (realPt (p.side.sign * r)) ∈ bank p.retained.chart p.side)
      obtain ⟨hu, he⟩ := N17_2Step.firstTime_spec (show p.retained.chart (realPt (p.side.sign * r)) ∈ p.arc.trace from ⟨t, ⟨ht.1.le, ht.2.le⟩, htr⟩)
      have hft : θ r = t := hsimp hu ⟨ht.1.le, ht.2.le⟩ (he.trans htr.symm)
      exact ⟨hft ▸ ht, hft ▸ htr⟩
    have hbij : BijOn θ (Ioi (0 : ℝ)) (Ioo (0 : ℝ) 1) := by
      refine ⟨fun r hr => (hθ_mem r hr).1, fun r₁ hr₁ r₂ hr₂ heq => ?_, fun t ht => ?_⟩
      · have h1 := (hθ_mem r₁ hr₁).2; rw [heq] at h1
        have hinj := hret.2.2.2.2.1.1.2.1 (N4_5J.realPt_mem_closure _) (N4_5J.realPt_mem_closure _)
          (h1.symm.trans (hθ_mem r₂ hr₂).2)
        have hmul := congrArg (fun x => p.side.sign * x) (N4_5D.realPt_inj hinj)
        simpa [← mul_assoc, Side.sign_sq] using hmul
      · obtain ⟨_, ⟨x, hxray, rfl⟩, hxt⟩ := hbank.symm ▸ (⟨t, ht, rfl⟩ : p.arc.run t ∈ p.arc.openTrace)
        set r := p.side.sign * x
        have hrpos : 0 < r := hxray
        have hxr : p.side.sign * r = x := by simp [r, ← mul_assoc, Side.sign_sq]
        refine ⟨r, hrpos, ?_⟩
        have htr := (hθ_mem r hrpos).2; rw [hxr] at htr
        exact hsimp ⟨(hθ_mem r hrpos).1.1.le, (hθ_mem r hrpos).1.2.le⟩ ⟨ht.1.le, ht.2.le⟩ (htr.trans hxt)
    have hcont : ContinuousOn θ (Ioi (0 : ℝ)) := by
      intro r hr; rw [Metric.continuousWithinAt_iff]; intro ε hε
      let K_out : Set ℝ := Icc (0 : ℝ) 1 \ Metric.ball (θ r) ε
      have hImg_cl : IsClosed (p.arc.run '' K_out) :=
        ((isClosed_Icc.sdiff Metric.isOpen_ball).isCompact.image_of_continuousOn
          (N17_2Window.continuous_run p.arc).continuousOn).isClosed
      have hnot : p.retained.chart (realPt (p.side.sign * r)) ∉ p.arc.run '' K_out := by
        rintro ⟨u, huK, hur⟩
        exact huK.2 (by rw [hsimp huK.1 ⟨(hθ_mem r hr).1.1.le, (hθ_mem r hr).1.2.le⟩ (hur.trans (hθ_mem r hr).2.symm)]; exact Metric.mem_ball_self hε)
      have hcc : ContinuousOn (fun a : ℝ => p.retained.chart (realPt (p.side.sign * a))) (Ioi (0 : ℝ)) :=
        hret.2.2.2.2.1.1.1.2.comp (N7_3Pocket.continuous_realPt.comp (continuous_const.mul continuous_id)).continuousOn
          fun _ _ => N4_5J.realPt_mem_closure _
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hcc r hr).preimage_mem_nhdsWithin (hImg_cl.isOpen_compl.mem_nhds hnot))
      refine ⟨δ, hδ, fun a ⟨ha0, had⟩ => ?_⟩
      by_contra hge
      exact hball ⟨had, ha0⟩ ⟨θ a, ⟨⟨(hθ_mem a ha0).1.1.le, (hθ_mem a ha0).1.2.le⟩, hge⟩, (hθ_mem a ha0).2⟩
    refine ⟨hbij, ?_⟩
    rcases hcont.strictMonoOn_or_strictAntiOn_of_injOn convex_Ioi hbij.injOn with hinc | hdec
    · exact hinc
    · exfalso
      -- `θ(r) → 0` as `r ↓ 0` (since `p.retained.chart (pt 0) = p.arc.run 0`), contradicting `StrictAntiOn`!
      have hlim0 : Tendsto (fun r : ℝ => p.retained.chart (realPt (p.side.sign * r))) (𝓝[>] 0) (𝓝 (p.arc.run 0)) := by
        have h0 : p.retained.chart (pt 0) = p.arc.run 0 := by rw [← hfl.1]; exact hret.2.2.2.2.1.1.2.1
        rw [← h0]
        refine (hret.2.2.2.2.1.1.1.2 (pt 0) N17_2Chart.pt_zero_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun r => N4_5J.realPt_mem_closure _))
        have h1 : Tendsto (fun r : ℝ => ((p.side.sign * r : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_const_nhds.mul tendsto_id)).mono_left nhdsWithin_le_nhds
        exact (OnePoint.continuous_coe.tendsto 0).comp h1
      have hθ1 : θ 1 ∈ Ioo (0 : ℝ) 1 := (hθ_mem 1 one_pos).1
      let K_hi : Set ℝ := Icc (θ 1) 1
      have hImg_cl : IsClosed (p.arc.run '' K_hi) :=
        (isCompact_Icc.image_of_continuousOn (N17_2Window.continuous_run p.arc).continuousOn).isClosed
      have h0_not : p.arc.run 0 ∉ p.arc.run '' K_hi := by
        rintro ⟨u, hu, hu0⟩
        have := hsimp ⟨le_trans hθ1.1.le hu.1, hu.2⟩ unitInterval.zero_mem hu0
        linarith [hθ1.1, hu.1]
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhdsWithin_iff.1 (hlim0.eventually (hImg_cl.isOpen_compl.mem_nhds h0_not))
      let r₀ := min (δ / 2) (1 / 2)
      have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ) (by norm_num)
      have hr₀_lt1 : r₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hθ_gt : θ 1 < θ r₀ := hdec hr₀_pos one_pos hr₀_lt1
      have hmem_hi : p.retained.chart (realPt (p.side.sign * r₀)) ∈ p.arc.run '' K_hi :=
        ⟨θ r₀, ⟨hθ_gt.le, (hθ_mem r₀ hr₀_pos).1.2.le⟩, (hθ_mem r₀ hr₀_pos).2⟩
      exact hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hr₀_pos]; linarith [min_le_left (δ / 2) (1 / 2)]) hr₀_pos hmem_hi
  -- Now extract the `d := k_pc - 1` breakpoints `b : Fin (k_pc - 1) → ℝ` with `θ (b i) = τ (i + 1)`
  let d : ℕ := k_pc - 1
  have hd_eq : d + 1 = k_pc := Nat.sub_add_cancel hk_pos
  have hb_ex : ∀ i : Fin d, ∃ r > 0, θ r = τ ⟨i.1 + 1, by omega⟩ := fun i => by
    have hmem : τ ⟨i.1 + 1, by omega⟩ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · rw [← hτ0]; exact hτm (show (0 : Fin (k_pc + 1)) < ⟨i.1 + 1, by omega⟩ from Nat.succ_pos i.1)
      · rw [← hτ1]; exact hτm (show (⟨i.1 + 1, by omega⟩ : Fin (k_pc + 1)) < Fin.last k_pc by
          simp [Fin.last]; omega)
    obtain ⟨r, hr, htr⟩ := hθ_bij.1.surjOn hmem
    exact ⟨r, hr, htr⟩
  choose b hb_pos hb_θ using hb_ex
  have hb_mono : StrictMono b := fun i j hij => by
    by_contra hle; push_neg at hle
    rcases hle.eq_or_lt with heq | hlt
    · have h1 := (hb_θ i).symm.trans (by rw [heq]; exact hb_θ j)
      have hlt' : τ ⟨i.1 + 1, by omega⟩ < τ ⟨j.1 + 1, by omega⟩ := hτm (Nat.succ_lt_succ hij)
      linarith
    · have h1 := hθ_bij.2 (hb_pos j) (hb_pos i) hlt
      rw [hb_θ j, hb_θ i] at h1
      have hlt' : τ ⟨i.1 + 1, by omega⟩ < τ ⟨j.1 + 1, by omega⟩ := hτm (Nat.succ_lt_succ hij)
      linarith
  -- Piece values `v : Fin (d + 1) → ℝ` constant on each open interval `(b_{i-1}, b_i)`!
  have hv_ex : ∀ i : Fin (d + 1), ∃ val : ℝ, ∀ r > 0,
      τ ⟨i.1, by omega⟩ < θ r → θ r < τ ⟨i.1 + 1, by omega⟩ → p.exposed r = val := fun i => by
    rcases hpieces ⟨i.1, by omega⟩ with hact | hconn
    · refine ⟨0, fun r hr hlo hhi => ?_⟩
      unfold Pass.exposed
      rw [if_neg]; intro horig
      -- `horig` means `p.retained.chart (realPt (p.side.sign * a)) ∈ p.side.physicalRay` near `r`;
      -- transferring through `θ` (homeomorphism `Ioi 0 ≃ₜ Ioo 0 1`!) gives `p.arc.run t ∈ p.side.physicalRay` near `θ r`, contradicting `hact`!
      have hinv_cont : ContinuousOn (Function.invFunOn θ (Ioi 0)) (Ioo 0 1) := by
        -- `θ` is a strictly increasing bijection `Ioi 0 → Ioo 0 1`, hence open/homeomorphic!
        intro t ht; rw [Metric.continuousWithinAt_iff]; intro ε hε
        let r₀ := Function.invFunOn θ (Ioi 0) t
        have hr₀_pos : 0 < r₀ := Function.invFunOn_mem (hθ_bij.1.surjOn ht)
        have hr₀_eq : θ r₀ = t := Function.invFunOn_eq (hθ_bij.1.surjOn ht)
        let r_lo := max (r₀ / 2) (r₀ - ε / 2)
        let r_hi := r₀ + ε / 2
        have hlo_pos : 0 < r_lo := lt_of_lt_of_le (half_pos hr₀_pos) (le_max_left _ _)
        have hlo_lt : r_lo < r₀ := max_lt (half_lt_self hr₀_pos) (by linarith)
        have hhi_gt : r₀ < r_hi := by dsimp only [r_hi]; linarith
        have ht_lo : θ r_lo < t := hr₀_eq ▸ hθ_bij.2 hlo_pos hr₀_pos hlo_lt
        have ht_hi : t < θ r_hi := hr₀_eq ▸ hθ_bij.2 hr₀_pos (by linarith) hhi_gt
        refine ⟨min (t - θ r_lo) (θ r_hi - t), lt_min (sub_pos.2 ht_lo) (sub_pos.2 ht_hi), fun s ⟨hs, hsd⟩ => ?_⟩
        have hs_lo : θ r_lo < s := by
          have := (abs_lt.1 (by rwa [Real.dist_eq] at hsd)).1; linarith [min_le_left (t - θ r_lo) (θ r_hi - t)]
        have hs_hi : s < θ r_hi := by
          have := (abs_lt.1 (by rwa [Real.dist_eq] at hsd)).2; linarith [min_le_right (t - θ r_lo) (θ r_hi - t)]
        let r_s := Function.invFunOn θ (Ioi 0) s
        have hrs_pos : 0 < r_s := Function.invFunOn_mem (hθ_bij.1.surjOn hs)
        have hrs_eq : θ r_s = s := Function.invFunOn_eq (hθ_bij.1.surjOn hs)
        have h1 : r_lo < r_s := by
          by_contra hle; push_neg at hle
          rcases hle.eq_or_lt with heq | hlt
          · rw [heq, hrs_eq] at hs_lo; exact lt_irrefl _ hs_lo
          · linarith [hθ_bij.2 hrs_pos hlo_pos hlt, hrs_eq]
        have h2 : r_s < r_hi := by
          by_contra hle; push_neg at hle
          rcases hle.eq_or_lt with heq | hlt
          · rw [← heq, hrs_eq] at hs_hi; exact lt_irrefl _ hs_hi
          · linarith [hθ_bij.2 (by linarith) hrs_pos hlt, hrs_eq]
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (r₀ / 2) (r₀ - ε / 2)], by linarith⟩
      have hθr_Ioo : θ r ∈ Ioo (0 : ℝ) 1 := hθ_bij.1.mapsTo hr
      have hpre := (hinv_cont (θ r) hθr_Ioo).preimage_mem_nhdsWithin (by
        have heq : Function.invFunOn θ (Ioi 0) (θ r) = r :=
          hθ_bij.1.injOn (Function.invFunOn_mem (hθ_bij.1.surjOn hθr_Ioo)) hr
            (Function.invFunOn_eq (hθ_bij.1.surjOn hθr_Ioo))
        rw [heq]; exact horig)
      have hnhds : ∀ᶠ t in 𝓝 (θ r), p.arc.run t ∈ p.side.physicalRay := by
        rw [nhdsWithin_eq_nhds.2 (isOpen_Ioo.mem_nhds hθr_Ioo)] at hpre
        filter_upwards [hpre, isOpen_Ioo.mem_nhds hθr_Ioo] with t ht htIoo
        let a := Function.invFunOn θ (Ioi 0) t
        have ha_pos : 0 < a := Function.invFunOn_mem (hθ_bij.1.surjOn htIoo)
        have ha_eq : θ a = t := Function.invFunOn_eq (hθ_bij.1.surjOn htIoo)
        have hrun_eq : p.arc.run t = p.retained.chart (realPt (p.side.sign * a)) := by
          rw [← ha_eq]
          have hsr : p.side.sign * a ∈ p.side.ray := by show 0 < p.side.sign * (p.side.sign * a); rw [← mul_assoc, Side.sign_sq, one_mul]; exact ha_pos
          obtain ⟨u, hu, hur⟩ := hbank ▸ (⟨realPt (p.side.sign * a), ⟨p.side.sign * a, hsr, rfl⟩, rfl⟩ :
            p.retained.chart (realPt (p.side.sign * a)) ∈ bank p.retained.chart p.side)
          obtain ⟨hu', he'⟩ := N17_2Step.firstTime_spec (show p.retained.chart (realPt (p.side.sign * a)) ∈ p.arc.trace from ⟨u, ⟨hu.1.le, hu.2.le⟩, hur⟩)
          exact he'
        rw [hrun_eq]; exact ht
      exact hact (θ r) ⟨hlo, hhi⟩ hnhds
    · have hne_int : ∃ t₀, t₀ ∈ Ioo (τ ⟨i.1, by omega⟩) (τ ⟨i.1 + 1, by omega⟩) :=
        ⟨(τ ⟨i.1, by omega⟩ + τ ⟨i.1 + 1, by omega⟩) / 2, by
          have hlt := hτm (show (⟨i.1, by omega⟩ : Fin (k_pc + 1)) < ⟨i.1 + 1, by omega⟩ from Nat.lt_succ_self i.1)
          exact ⟨by linarith, by linarith⟩⟩
      obtain ⟨t₀, ht₀⟩ := hne_int
      obtain ⟨-, val, -, hval_eq⟩ := hconn t₀ ht₀
      refine ⟨val, fun r hr hlo hhi => ?_⟩
      have horig : p.original r := by
        -- `θ` is continuous at `r`, so `θ a ∈ Ioo (τ i) (τ (i+1))` near `r`, hence `p.retained.chart (realPt (s.sign * a)) = p.arc.run (θ a) ∈ p.side.physicalRay`!
        have hcc : ContinuousOn (fun a : ℝ => p.retained.chart (realPt (p.side.sign * a))) (Ioi (0 : ℝ)) :=
          hret.2.2.2.2.1.1.1.2.comp (N7_3Pocket.continuous_realPt.comp (continuous_const.mul continuous_id)).continuousOn
            fun _ _ => N4_5J.realPt_mem_closure _
        -- Direct neighborhood of `r` in `Ioi 0` mapped by `θ` into `Ioo (τ i) (τ (i+1))`
        have hθ_cont_r : ContinuousAt θ r := by
          have h1 : ContinuousOn θ (Ioi (0 : ℝ)) := by
            -- `θ` is a strictly increasing bijection onto open `Ioo 0 1`, hence continuous!
            intro a ha; rw [Metric.continuousWithinAt_iff]; intro ε hε
            have haI := hθ_bij.1.mapsTo ha
            let t_lo := max (θ a / 2) (θ a - ε / 2)
            let t_hi := min ((θ a + 1) / 2) (θ a + ε / 2)
            have htlo_I : t_lo ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (half_pos haI.1) (le_max_left _ _),
              max_lt (by linarith [haI.2]) (by linarith [haI.2])⟩
            have hthi_I : t_hi ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by linarith [haI.1]) (by linarith [haI.1]),
              lt_of_le_of_lt (min_le_left _ _) (by linarith [haI.2])⟩
            obtain ⟨a_lo, halo_pos, halo_eq⟩ := hθ_bij.1.surjOn htlo_I
            obtain ⟨a_hi, hahi_pos, hahi_eq⟩ := hθ_bij.1.surjOn hthi_I
            have halo_lt : a_lo < a := by
              by_contra hge; push_neg at hge
              rcases hge.eq_or_lt with heq | hlt
              · rw [heq] at halo_eq; linarith [max_lt (half_lt_self haI.1) (show θ a - ε / 2 < θ a by linarith)]
              · linarith [hθ_bij.2 ha halo_pos hlt, halo_eq, max_lt (half_lt_self haI.1) (show θ a - ε / 2 < θ a by linarith)]
            have hahi_gt : a < a_hi := by
              by_contra hge; push_neg at hge
              rcases hge.eq_or_lt with heq | hlt
              · rw [heq] at hahi_eq; linarith [lt_min (show θ a < (θ a + 1) / 2 by linarith [haI.2]) (show θ a < θ a + ε / 2 by linarith)]
              · linarith [hθ_bij.2 hahi_pos ha hlt, hahi_eq, lt_min (show θ a < (θ a + 1) / 2 by linarith [haI.2]) (show θ a < θ a + ε / 2 by linarith)]
            refine ⟨min (a - a_lo) (a_hi - a), lt_min (sub_pos.2 halo_lt) (sub_pos.2 hahi_gt), fun b ⟨hb0, hbd⟩ => ?_⟩
            have hba_lo : a_lo < b := by have := (abs_lt.1 (by rwa [Real.dist_eq] at hbd)).1; linarith [min_le_left (a - a_lo) (a_hi - a)]
            have hba_hi : b < a_hi := by have := (abs_lt.1 (by rwa [Real.dist_eq] at hbd)).2; linarith [min_le_right (a - a_lo) (a_hi - a)]
            have h1 := halo_eq ▸ hθ_bij.2 halo_pos hb0 hba_lo
            have h2 := hahi_eq ▸ hθ_bij.2 hb0 hahi_pos hba_hi
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [le_max_right (θ a / 2) (θ a - ε / 2)], by linarith [min_le_right ((θ a + 1) / 2) (θ a + ε / 2)]⟩
          exact h1.continuousAt (isOpen_Ioi.mem_nhds hr)
        filter_upwards [isOpen_Ioi.mem_nhds hr, hθ_cont_r.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩)] with a ha hθa
        have hsr : p.side.sign * a ∈ p.side.ray := by show 0 < p.side.sign * (p.side.sign * a); rw [← mul_assoc, Side.sign_sq, one_mul]; exact ha
        obtain ⟨u, hu, hur⟩ := hbank ▸ (⟨realPt (p.side.sign * a), ⟨p.side.sign * a, hsr, rfl⟩, rfl⟩ :
          p.retained.chart (realPt (p.side.sign * a)) ∈ bank p.retained.chart p.side)
        obtain ⟨-, he'⟩ := N17_2Step.firstTime_spec (show p.retained.chart (realPt (p.side.sign * a)) ∈ p.arc.trace from ⟨u, ⟨hu.1.le, hu.2.le⟩, hur⟩)
        rw [← he']; exact (hconn (θ a) hθa).1
      unfold Pass.exposed; rw [if_pos horig]
      have hsr : p.side.sign * r ∈ p.side.ray := by show 0 < p.side.sign * (p.side.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hr
      obtain ⟨u, hu, hur⟩ := hbank ▸ (⟨realPt (p.side.sign * r), ⟨p.side.sign * r, hsr, rfl⟩, rfl⟩ :
        p.retained.chart (realPt (p.side.sign * r)) ∈ bank p.retained.chart p.side)
      obtain ⟨-, he'⟩ := N17_2Step.firstTime_spec (show p.retained.chart (realPt (p.side.sign * r)) ∈ p.arc.trace from ⟨u, ⟨hu.1.le, hu.2.le⟩, hur⟩)
      have hrun_r : p.arc.run (θ r) = p.retained.chart (realPt (p.side.sign * r)) := he'
      unfold Pocket.atReal; rw [← hrun_r]; exact hval_eq (θ r) ⟨hlo, hhi⟩
  choose v hv_eq using hv_ex
  -- Build `u_c := ⟨v 0, coalesceSteps b v⟩` with `u_c.steps.length ≤ d ≤ m`!
  obtain ⟨huc_val, huc_diff, huc_lt0, huc_ge⟩ := coalesceSteps_spec b v hb_mono hb_pos
  let u_c : Wall := ⟨v 0, coalesceSteps b v⟩
  have huc_ae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), u_c.val r = p.exposed r := by
    -- Off the finite set `Set.range b` (measure zero!), `r` lies in one of the open intervals determined by `b`!
    have hnull : volume.restrict (Ioi (0 : ℝ)) (Set.range b) = 0 :=
      (Set.finite_range b).measure_zero _
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      compl_mem_ae_iff.2 hnull] with r hr hnot_b
    by_cases hd0 : d = 0
    · have h0 : u_c.val r = v 0 := by
        have hstep : u_c.steps = [] := by
          have := length_coalesceSteps_le b v; rw [hd0] at this; exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 this)
        simp [u_c, Wall.val, hstep]
      have hlt1 : θ r < τ ⟨0 + 1, by omega⟩ := by
        have hlast : (⟨0 + 1, by omega⟩ : Fin (k_pc + 1)) = Fin.last k_pc := by ext; simp [Fin.last]; omega
        rw [hlast, hτ1]; exact (hθ_bij.1.mapsTo hr).2
      have hgt0 : τ ⟨0, by omega⟩ < θ r := by
        have hzero : (⟨0, by omega⟩ : Fin (k_pc + 1)) = 0 := rfl
        rw [hzero, hτ0]; exact (hθ_bij.1.mapsTo hr).1
      rw [h0, hv_eq 0 r hr hgt0 hlt1]
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      by_cases hr0 : r < b ⟨0, hd_pos⟩
      · rw [huc_lt0 hd_pos r hr0]
        have hlo : τ ⟨0, by omega⟩ < θ r := by
          have : (⟨0, by omega⟩ : Fin (k_pc + 1)) = 0 := rfl
          rw [this, hτ0]; exact (hθ_bij.1.mapsTo hr).1
        have hhi : θ r < τ ⟨0 + 1, by omega⟩ := by
          rw [← hb_θ ⟨0, hd_pos⟩]; exact hθ_bij.2 hr (hb_pos _) hr0
        rw [hv_eq 0 r hr hlo hhi]
      · -- Find the largest `i : Fin d` with `b i < r`
        let S_le : Finset (Fin d) := Finset.univ.filter fun j => b j < r
        have hS_ne : S_le.Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          lt_of_le_of_ne (not_lt.1 hr0) fun heq => hnot_b ⟨⟨0, hd_pos⟩, heq⟩⟩⟩
        let i := S_le.max' hS_ne
        have hi_lt : b i < r := (Finset.mem_filter.1 (Finset.max'_mem S_le hS_ne)).2
        have hi_max : ∀ j : Fin d, i < j → r < b j := fun j hij => by
          by_contra hle; push_neg at hle
          have hlt : b j < r := lt_of_le_of_ne hle fun heq => hnot_b ⟨j, heq⟩
          have hle' : j ≤ i := Finset.le_max' S_le j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
          exact not_le.2 hij hle'
        rw [huc_ge i r hi_lt.le hi_max]
        have hlo : τ ⟨i.succ.1, by omega⟩ < θ r := by
          have heq_idx : (⟨i.succ.1, by omega⟩ : Fin (k_pc + 1)) = ⟨i.1 + 1, by omega⟩ := rfl
          rw [heq_idx, ← hb_θ i]; exact hθ_bij.2 (hb_pos i) hr hi_lt
        have hhi : θ r < τ ⟨i.succ.1 + 1, by omega⟩ := by
          by_cases hlast : i.1 + 1 < d
          · have hlt_j : r < b ⟨i.1 + 1, hlast⟩ := hi_max ⟨i.1 + 1, hlast⟩ (Nat.lt_succ_self i.1)
            have heq_idx : (⟨i.succ.1 + 1, by omega⟩ : Fin (k_pc + 1)) = ⟨(⟨i.1 + 1, hlast⟩ : Fin d).1 + 1, by omega⟩ := rfl
            rw [heq_idx, ← hb_θ ⟨i.1 + 1, hlast⟩]; exact hθ_bij.2 hr (hb_pos _) hlt_j
          · have hlast_eq : (⟨i.succ.1 + 1, by omega⟩ : Fin (k_pc + 1)) = Fin.last k_pc := by
              ext; simp [Fin.last]; omega
            rw [hlast_eq, hτ1]; exact (hθ_bij.1.mapsTo hr).2
        rw [hv_eq i.succ r hr hlo hhi]
  have hrem_eq : p.remaining = u_c := wall_eq_of_ae_val_eq hdesc.1 hdesc.2.1 huc_val huc_diff
    (hdesc.2.2.and huc_ae |>.mono fun _ ⟨h1, h2⟩ => h1.trans h2.symm)
  have hlen_rem : p.remaining.steps.length ≤ m + 1 := by
    rw [hrem_eq]; exact (length_coalesceSteps_le b v).trans (by omega)
  have hflip_len : p.remaining.flip.steps.length ≤ m + 1 := by
    simpa [Wall.flip, Wall.change, Wall.reverse] using hlen_rem
  have hflip_bd : ∀ r ≥ 0, |p.remaining.flip.val r| ≤ B := fun r hr => by
    have hch := N7_2Algebra.Wall.val_change_eq (N7_2Algebra.Wall.valid_reverse hdesc.1) (fun x => -x) r
    change |(p.remaining.reverse.change fun x => -x).val r| ≤ B
    rw [hch, abs_neg]
    -- Every value of `p.remaining.reverse.val r` is either `p.remaining.top` (`r = 0`) or `p.remaining.prior r⁻¹` (`r > 0`)!
    rcases hr.eq_or_lt with rfl | hrpos
    · have h0 : p.remaining.reverse.val 0 = p.remaining.top := by
        have h1 : p.remaining.reverse.val 0 = p.remaining.reverse.bottom := by
          unfold Wall.val; simp [Finset.sum_eq_zero fun i _ => if_neg (not_le.2 ((N7_2Algebra.Wall.valid_reverse hdesc.1).2 i))]
        rw [h1]; rfl
      rw [h0]
      -- `p.remaining.top = p.remaining.val M` for `M` larger than all `p.remaining.pos i`!
      let M : ℝ := (Finset.univ.sup fun i : p.remaining.Idx => p.remaining.pos i) + 1
      have hM_nn : 0 ≤ M := by
        have : (0 : ℝ) ≤ Finset.univ.sup fun i : p.remaining.Idx => p.remaining.pos i := by
          by_cases hne : (Finset.univ : Finset p.remaining.Idx).Nonempty
          · obtain ⟨i, hi⟩ := hne; exact (hdesc.1.2 i).le.trans (Finset.le_sup hi)
          · simp [Finset.not_nonempty_iff_eq_empty.1 hne]
        linarith
      have htop_eq : p.remaining.top = p.remaining.val M := by
        unfold Wall.top Wall.val; congr 1; apply Finset.sum_congr rfl; intro i _
        have hle : p.remaining.pos i ≤ M := by
          have : p.remaining.pos i ≤ Finset.univ.sup fun j : p.remaining.Idx => p.remaining.pos j :=
            Finset.le_sup (Finset.mem_univ i)
          linarith
        simp [hle]
      rw [htop_eq]; exact hrem_bd M hM_nn
    · -- For `r > 0`, `p.remaining.reverse.val r = p.remaining.prior r⁻¹` (`N7_2Algebra`), which equals `p.remaining.val t` for `t < r⁻¹` close to `r⁻¹`!
      have hrev := N7_2Algebra.Wall.val_reverse_eq hdesc.1 hrpos
      rw [hrev]
      let S : Finset p.remaining.Idx := Finset.univ.filter fun i => p.remaining.pos i < r⁻¹
      let ε : ℝ := if hS : S.Nonempty then min r⁻¹ (r⁻¹ - S.sup' hS fun i => p.remaining.pos i) else r⁻¹
      have hε : 0 < ε := by
        dsimp only [ε]; split_ifs with hS
        · refine lt_min (inv_pos.2 hrpos) ?_
          obtain ⟨i, hiS, hieq⟩ := Finset.exists_mem_eq_sup' hS (fun i => p.remaining.pos i)
          rw [← hieq]; exact sub_pos.2 (Finset.mem_filter.1 hiS).2
        · exact inv_pos.2 hrpos
      let t := r⁻¹ - ε / 2
      have ht_nn : 0 ≤ t := by
        have hle : ε ≤ r⁻¹ := by dsimp only [ε]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
        dsimp only [t]; linarith
      have hprior_t : p.remaining.prior r⁻¹ = p.remaining.val t := by
        unfold Wall.prior Wall.val; congr 1; apply Finset.sum_congr rfl; intro i _
        have hiff : p.remaining.pos i < r⁻¹ ↔ p.remaining.pos i ≤ t := ⟨fun hir => by
          have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hir⟩
          have hsup := Finset.le_sup' (f := fun j => p.remaining.pos j) hiS
          have hε_le : ε ≤ r⁻¹ - S.sup' ⟨i, hiS⟩ (fun j => p.remaining.pos j) := by
            dsimp only [ε]; rw [dif_pos ⟨i, hiS⟩]; exact min_le_right _ _
          dsimp only [t]; linarith, fun hit => lt_of_le_of_lt hit (by dsimp only [t]; linarith)⟩
        by_cases h1 : p.remaining.pos i < r⁻¹ <;> simp [h1, hiff]
      rw [hprior_t]; exact hrem_bd t ht_nn
  exact ⟨⟨hlen_rem, hrem_bd⟩, ⟨hflip_len, hflip_bd⟩⟩

/-! ### 2. Single-Pass Crossing Bound (Upward or Downward) -/

/-- Rational-time characterization of hitting an open ball `Metric.ball x v` under a continuous map
`f` on `closure half`: `((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty` holds iff some rational
`q ∈ [0, 1]` satisfies `f (c.run q) ∈ pt '' Metric.ball x v`. -/
theorem hit_ball_iff_rat {c : Curve} {f : SphereMap} {x : ℂ} {v : ℝ}
    (hcl : c.trace ⊆ closure half) (hf : ContinuousOn f (closure half)) :
    ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty ↔
      ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ f (c.run (q : ℝ)) ∈ pt '' Metric.ball x v := by
  have htr : (c.map f).trace = f '' c.trace :=
    N7_3Base.curve_trace_map isClosed_closure.isCompact hf hcl
  constructor
  · rintro ⟨w, hw_tr, hw_ball⟩
    have hw_img : pt w ∈ f '' c.trace := htr ▸ hw_tr
    obtain ⟨p, ⟨t, ht, htp⟩, hfp⟩ := hw_img
    have hcomp : ContinuousOn (fun s : ℝ => f (c.run s)) unitInterval :=
      hf.comp (N17_2Window.continuous_run c).continuousOn fun s hs => hcl ⟨s, hs, rfl⟩
    have hopen : IsOpen (pt '' Metric.ball x v) := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
    have hpre := (hcomp t ht).preimage_mem_nhdsWithin (hopen.mem_nhds (by rw [htp, hfp]; exact ⟨w, hw_ball, rfl⟩))
    obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
    -- Pick a rational `q ∈ [0, 1]` within `δ` of `t`!
    have hlo_lt_hi : max 0 (t - δ / 2) < min 1 (t + δ / 2) := by
      refine lt_min ?_ ?_
      · exact max_lt zero_lt_one (by linarith [ht.2])
      · exact max_lt (by linarith [ht.1]) (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo_lt_hi
    have hq_I : (q : ℝ) ∈ unitInterval := ⟨le_trans (le_max_left _ _) hq1.le, le_trans hq2.le (min_le_left _ _)⟩
    have hq_dist : dist (q : ℝ) t < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right 0 (t - δ / 2)], by linarith [min_le_right 1 (t + δ / 2)]⟩
    exact ⟨q, hq_I.1, hq_I.2, hδball ⟨hq_dist, hq_I⟩⟩
  · rintro ⟨q, hq0, hq1, hfq⟩
    obtain ⟨w, hw_ball, hfw⟩ := hfq
    refine ⟨w, ?_, hw_ball⟩
    show pt w ∈ (c.map f).trace
    rw [htr]
    exact ⟨c.run (q : ℝ), ⟨q, ⟨hq0, hq1⟩, rfl⟩, hfw.symm⟩

/-- **Single-Pass Crossing Bound**: for any pass `F` (`k` ordinary, side `s`, wall bounded by `(m, B)`),
and any `prior`-measurable `OpenStripMap` `f_of (prior ω)` onto `U_of (prior ω)` whose `s`-bank
misses `pt '' ball x r` (on a measurable good prior set `G_p`), the probability that `prior ω ∈ G_p`
and `((F ω).arc.map (f_of (prior ω))).finiteTrace` hits `ball x v` is at most `(m + 1) * K₀ * (v / r) ^ c₀`! -/
theorem pass_crossing_bound {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℝ} (hk : ordinary k) (s : Side) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    {K₀ c₀ : ℝ} (hK₀ : 0 < K₀) (hc₀ : 0 < c₀)
    (hstrip : ∀ (w : Word) (s_in : Side), w.ready →
      (∀ z, 0 ≤ z → avoid k ≤ w.cum s_in z) →
      (∀ z, 0 ≤ z → w.cum s_in.opp z ≤ B) →
      ∀ (U : Window) (f : SphereMap), OpenStripMap f U →
      ∀ (x : ℂ) (v r : ℝ), x ∉ points U → 0 < v → 0 < r → v < r / 4 →
      Disjoint (pt '' Metric.ball x r) (f '' closure s_in.opp.physicalRay) →
      (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤
        K₀ * (v / r) ^ c₀)
    {prior : Ω → X} {u_of : X → Wall} (hu_m : Measurable u_of)
    (F : Ω → Pass) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hFdata : ∀ᵐ ω ∂P, (F ω).data = u_of (prior ω))
    (hu_valid : ∀ᵐ ω ∂P, (u_of (prior ω)).valid ∧ (u_of (prior ω)).bounded m B)
    (hinit : Given P prior (fun ω => (F ω).field) (fun x => (passWord k s (u_of x)).field k))
    {f_of : X → SphereMap} {U_of : X → Window}
    {f_code : X → C(N42_1ChartRead.K, Sph)} (hf_code_m : Measurable f_code)
    (hf_code_eq : ∀ᵐ ω ∂P, ∀ z : N42_1ChartRead.K, f_code (prior ω) z = f_of (prior ω) z)
    {G_p : Set X} (hGp_m : MeasurableSet G_p)
    {x : ℂ} {v r : ℝ} (hv : 0 < v) (hr : 0 < r) (hvr : v < r / 4)
    (hGp_spec : ∀ xp ∈ G_p, OpenStripMap (f_of xp) (U_of xp) ∧ x ∉ points (U_of xp) ∧
      Disjoint (pt '' Metric.ball x r) ((f_of xp) '' closure s.physicalRay)) :
    P {ω | prior ω ∈ G_p ∧ (((F ω).arc.map (f_of (prior ω))).finiteTrace ∩ Metric.ball x v).Nonempty} ≤
      ENNReal.ofReal (((m : ℝ) + 1) * K₀ * (v / r) ^ c₀) := by
  -- Use `N7_3OnePass.one_pass_good_and_fresh` + step-by-step induction!
  obtain ⟨hgood, -, hfresh⟩ := one_pass_good_and_fresh hk s hu_m F hFk hFs hFdata
    (hu_valid.mono fun _ h => h.1) hinit
  -- Also run the finite step induction up to `m + 1` to get `CursorGeom`, `sepSiteCount`, and code matching for all `j ≤ m + 1`!
  have hstep_all : ∀ j ≤ m + 1,
      (∀ᵐ ω ∂P, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor j)) ∧
      (∀ᵐ ω ∂P, ((F ω).cursor j).done = false → sepSiteCount s ((F ω).cursor j).w + j ≤ (F ω).data.steps.length) ∧
      (∀ᵐ ω ∂P, let st := (stepCode k s)^[j] ((idCode, passWord k s (F ω).data, false, .const (pt 0)), (F ω).field)
        recordCode st.1 = ((F ω).cursor j).record ∧ st.1.2.1 = ((F ω).cursor j).w ∧
        st.1.2.2.1 = ((F ω).cursor j).done ∧ st.1.2.2.2 = ((F ω).cursor j).past ∧ st.2 = ((F ω).cursor j).h ∧
        (((F ω).cursor j).done = false → ∀ z : N42_1ChartRead.K, st.1.1 z = ((F ω).cursor j).chart z)) := by
    intro j _
    -- Prove by induction on `j` using `ae_step_geom_and_count` and `hfresh.1`!
    induction j with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · filter_upwards [hFdata, hu_valid] with ω hd hv
        rw [hd]; simp only [Pass.cursor, Function.iterate_zero, id_eq, hFk ω, hFs ω, hd]
        exact cursorGeom_beginPass hk s hv.1 _
      · filter_upwards [hFdata, hu_valid] with ω hd hv _
        simp only [Pass.cursor, Function.iterate_zero, id_eq, Cursor.beginPass, add_zero, hFk ω, hFs ω, hd]
        exact sepSiteCount_passWord_le s hv.1
      · filter_upwards [hFdata] with ω hd
        simp only [Pass.cursor, Function.iterate_zero, id_eq, Cursor.beginPass, Cursor.record,
          recordCode, idCode, hFk ω, hFs ω]
        refine ⟨?_, rfl, rfl, rfl, rfl, fun _ z => rfl⟩
        ext <;> simp [N42_1ChartRead.K]
    | succ j ih =>
      obtain ⟨hcg_j, hcnt_j, hcode_j⟩ := ih
      have hcode_ae : AEMeasurable (fun ω =>
          (stepCode k s)^[j] ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)) P := by
        have h0 : AEMeasurable (fun ω =>
            ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)) P :=
          (aemeasurable_const.prodMk (((measurable_passWord k s).comp hu_m |>.comp_aemeasurable hinit.1).prodMk
            (aemeasurable_const.prodMk aemeasurable_const))).prodMk hinit.2.1
        exact ((measurable_stepCode k s).iterate j).comp_aemeasurable h0
      have hdone_ae : AEMeasurable (fun ω => ((F ω).cursor j).done) P :=
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp_aemeasurable hcode_ae
          |>.congr (hFdata.and hcode_j |>.mono fun ω ⟨hd, hc⟩ => by simpa [hd] using hc.2.2.1)
      have hnext := ae_step_geom_and_count hk s F hFk hFs j (hfresh.1 j) hcg_j hcnt_j hdone_ae
      refine ⟨hnext.mono fun _ h => h.1, hnext.mono fun _ h => h.2.1, ?_⟩
      filter_upwards [hcg_j, hcode_j, hnext] with ω hcg hcode ⟨_, _, hreg⟩
      have hstep_eq : (F ω).cursor (j + 1) = ((F ω).cursor j).step k s := by
        simp [Pass.cursor, Function.iterate_succ_apply', hFk ω, hFs ω]
      rw [Function.iterate_succ_apply', hstep_eq]
      exact stepCode_matches_cursor hk hcg hcode.1 hcode.2.1 hcode.2.2.1 hcode.2.2.2.1 hcode.2.2.2.2.1
        hcode.2.2.2.2.2 hreg
  -- At `j = m + 1`, `((F ω).cursor (m + 1)).done = true` a.s., so `(F ω).arc = ((F ω).cursor (m + 1)).past`!
  have hdone_m1 : ∀ᵐ ω ∂P, ((F ω).cursor (m + 1)).done = true := by
    filter_upwards [hFdata, hu_valid, (hstep_all (m + 1) le_rfl).2.1] with ω hd hv hcnt
    by_contra hne
    have hf : ((F ω).cursor (m + 1)).done = false := Bool.eq_false_iff.2 hne
    have hle := hcnt hf
    rw [hd] at hle
    have hlen : (u_of (prior ω)).steps.length ≤ m := hv.2.1
    omega
  -- Also carry `a.generated` for every active step `j ≤ m` from `ae_step_geom_and_count`!
  have hgen_all : ∀ᵐ ω ∂P, ∀ j < m + 1, ((F ω).cursor j).done = false → ((F ω).cursor j).w.ready →
      (sampleStage (k, ((F ω).cursor j).w, ((F ω).cursor j).h)).generated := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : j < m + 1
    · obtain ⟨hcg_j, hcnt_j, hcode_j⟩ := hstep_all j hj.le
      have hcode_ae : AEMeasurable (fun ω =>
          (stepCode k s)^[j] ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)) P := by
        have h0 : AEMeasurable (fun ω =>
            ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)) P :=
          (aemeasurable_const.prodMk (((measurable_passWord k s).comp hu_m |>.comp_aemeasurable hinit.1).prodMk
            (aemeasurable_const.prodMk aemeasurable_const))).prodMk hinit.2.1
        exact ((measurable_stepCode k s).iterate j).comp_aemeasurable h0
      have hdone_ae : AEMeasurable (fun ω => ((F ω).cursor j).done) P :=
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp_aemeasurable hcode_ae
          |>.congr (hFdata.and hcode_j |>.mono fun ω ⟨hd, hc⟩ => by simpa [hd] using hc.2.2.1)
      have hnext := ae_step_geom_and_count hk s F hFk hFs j (hfresh.1 j) hcg_j hcnt_j hdone_ae
      exact hnext.mono fun ω h _ hnd hrdy => (h.2.2 hnd hrdy).1
    · exact Eventually.of_forall fun _ h => absurd h hj
  -- If `((F ω).arc.map (f_of (prior ω))).finiteTrace` hits `ball x v`, then SOME active step `j ≤ m` hits `ball x v`!
  let HitJ : ℕ → Set Ω := fun j =>
    {ω | prior ω ∈ G_p ∧ ((F ω).cursor j).done = false ∧ ((F ω).cursor j).w.ready ∧
      let a := sampleStage (k, ((F ω).cursor j).w, ((F ω).cursor j).h)
      ((a.path.map (f_of (prior ω) ∘ ((F ω).cursor j).chart)).finiteTrace ∩ Metric.ball x v).Nonempty}
  have hsub_union : ∀ᵐ ω ∂P,
      (prior ω ∈ G_p ∧ (((F ω).arc.map (f_of (prior ω))).finiteTrace ∩ Metric.ball x v).Nonempty) →
      ∃ j ∈ Finset.range (m + 1), ω ∈ HitJ j := by
    have hae_all : ∀ᵐ ω ∂P, ∀ j ≤ m + 1, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor j) :=
      ae_all_iff.2 fun j => if hj : j ≤ m + 1 then (hstep_all j hj).1.mono fun _ h _ => h
        else Eventually.of_forall fun _ h => absurd h hj
    filter_upwards [hdone_m1, hae_all, hgen_all] with ω hdm1 hcg_all hgen_ω ⟨hGp, hhit⟩
    have hGp_s := hGp_spec (prior ω) hGp
    -- `arc = ((F ω).cursor (m + 1)).past` since `((F ω).cursor (m + 1)).done = true`
    have harc_eq : (F ω).arc = ((F ω).cursor (m + 1)).past := by
      have hlen_le : (F ω).length ≤ m + 1 := Nat.sInf_le hdm1
      have hdone_len : ((F ω).cursor (F ω).length).done = true := Nat.sInf_mem ⟨m + 1, hdm1⟩
      have hstay : ∀ d : ℕ, ((F ω).cursor ((F ω).length + d)).past = ((F ω).cursor (F ω).length).past ∧
          ((F ω).cursor ((F ω).length + d)).done = true := by
        intro d; induction d with
        | zero => exact ⟨rfl, hdone_len⟩
        | succ d ih =>
          have hst : (F ω).cursor ((F ω).length + (d + 1)) = ((F ω).cursor ((F ω).length + d)).step (F ω).k (F ω).side := by
            rw [← Nat.add_assoc]; simp [Pass.cursor, Function.iterate_succ_apply']
          rw [hst, Cursor.step, if_pos ih.2]; exact ih
      have := (hstay (m + 1 - (F ω).length)).1
      rw [Nat.add_sub_of_le hlen_le] at this
      exact this.symm
    rw [harc_eq] at hhit
    -- Induct backward from `n = m + 1`: if `((cursor n).past.map f).finiteTrace` hits `ball x v`, some `j < n` is in `HitJ j`!
    have hind : ∀ n ≤ m + 1,
        ((((F ω).cursor n).past.map (f_of (prior ω))).finiteTrace ∩ Metric.ball x v).Nonempty →
        ∃ j ∈ Finset.range n, ω ∈ HitJ j := by
      intro n
      induction n with
      | zero =>
        intro _ ⟨w, hw_tr, hw_b⟩
        exfalso
        have h0 : ((F ω).cursor 0).past = Curve.const (pt 0) := by simp [Pass.cursor, Cursor.beginPass]
        rw [h0] at hw_tr
        have htr_c : ((Curve.const (pt 0)).map (f_of (prior ω))).trace = {f_of (prior ω) (pt 0)} := by
          rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hGp_s.1.cont (by simp [N17_2Chart.pt_zero_mem])]
          simp [Curve.const]
        have hpt0 : pt w = f_of (prior ω) (pt 0) := by
          have : pt w ∈ ({f_of (prior ω) (pt 0)} : Set Sph) := htr_c ▸ hw_tr
          simpa using this
        have h0_cl : pt 0 ∈ closure s.physicalRay := by
          refine mem_closure_iff_seq_limit.2 ⟨fun n => realPt (s.sign / ((n : ℝ) + 1)), fun n =>
            ⟨s.sign / ((n : ℝ) + 1), by show 0 < s.sign * (s.sign / ((n : ℝ) + 1)); rw [← mul_div_assoc, Side.sign_sq]; positivity, rfl⟩, ?_⟩
          have h1 : Tendsto (fun n : ℕ => s.sign / ((n : ℝ) + 1)) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
          exact (OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0 |>.comp h1
        exact Set.disjoint_left.1 hGp_s.2.2 ⟨w, Metric.ball_subset_ball (by linarith) hw_b, rfl⟩
          ⟨pt 0, h0_cl, hpt0.symm⟩
      | succ j ih =>
        intro hj hhit_j1
        have hst : (F ω).cursor (j + 1) = ((F ω).cursor j).step k s := by
          simp [Pass.cursor, Function.iterate_succ_apply', hFk ω, hFs ω]
        rw [hst] at hhit_j1
        by_cases hdone_j : ((F ω).cursor j).done = true
        · rw [Cursor.step, if_pos hdone_j] at hhit_j1
          obtain ⟨i, hi, hHit⟩ := ih (Nat.le_of_succ_le hj) hhit_j1
          exact ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hi)), hHit⟩
        · have hnd_j : ((F ω).cursor j).done = false := Bool.eq_false_iff.2 hdone_j
          obtain ⟨W_j, -, hW_osm, hW_bank⟩ := openStripMap_of_cursorGeom hGp_s.1 (hcg_all j (Nat.le_of_succ_le hj)) hnd_j
          have hcg_j := hcg_all j (Nat.le_of_succ_le hj)
          obtain ⟨-, -, -, hc_cont, hc_maps, -⟩ := hcg_j.chart_spec hnd_j
          by_cases hrdy : ((F ω).cursor j).w.ready
          · -- `activeStep`: `past_{j+1} = past_j.join (a.path.map c_j.chart)`
            rw [Cursor.step, if_neg hdone_j, if_pos hrdy] at hhit_j1
            unfold Cursor.activeStep at hhit_j1
            let a := sampleStage (k, ((F ω).cursor j).w, ((F ω).cursor j).h)
            have hpast_eq : (if a.life = ⊤ then ((F ω).cursor j).complete a.path else
                ⟨((F ω).cursor j).chart ∘ a.zipChart a.life.toNNReal, a.reword ((F ω).cursor j).w a.life.toNNReal,
                  a.active k ((F ω).cursor j).h a.life.toNNReal,
                  ((F ω).cursor j).past.join (a.path.map ((F ω).cursor j).chart), false⟩).past =
                ((F ω).cursor j).past.join (a.path.map ((F ω).cursor j).chart) := by split_ifs <;> rfl
            rw [hpast_eq] at hhit_j1
            obtain ⟨w, hw_tr, hw_b⟩ := hhit_j1
            have ha_cl : a.path.trace ⊆ closure half := path_in_closure_half (hgen_ω j hj hnd_j hrdy)
            have htr_j1 : ((((F ω).cursor j).past.join (a.path.map ((F ω).cursor j).chart)).map (f_of (prior ω))).trace ⊆
                (((F ω).cursor j).past.map (f_of (prior ω))).trace ∪
                (a.path.map (f_of (prior ω) ∘ ((F ω).cursor j).chart)).trace := by
              have hcl1 : (((F ω).cursor j).past.join (a.path.map ((F ω).cursor j).chart)).trace ⊆ closure half := by
                have hcg_j1 := hcg_all (j + 1) hj
                rw [hst, Cursor.step, if_neg hdone_j, if_pos hrdy] at hcg_j1
                unfold Cursor.activeStep at hcg_j1
                simpa [hpast_eq] using hcg_j1.piece.in_cl
              rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hGp_s.1.cont hcl1]
              rintro _ ⟨p, hp, rfl⟩
              have hfin_st : ((F ω).cursor j).past.finish = (a.path.map ((F ω).cursor j).chart).start := by
                have hf1 : ((F ω).cursor j).past.finish = ((F ω).cursor j).chart (pt 0) := by
                  simpa [hnd_j] using hcg_j.finish_eq
                rw [hf1, N7_3Base.curve_start_map isClosed_closure.isCompact hc_cont ha_cl,
                  N4_3Start.path_start (hgen_all j hj hnd_j hrdy)]
              rw [N7_3Pocket.trace_join hfin_st] at hp
              rcases hp with hp1 | hp2
              · left
                rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hGp_s.1.cont hcg_j.piece.in_cl]
                exact ⟨p, hp1, rfl⟩
              · right
                rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hc_cont ha_cl] at hp2
                obtain ⟨q, hq, rfl⟩ := hp2
                rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hW_osm.cont ha_cl]
                exact ⟨q, hq, rfl⟩
            rcases htr_j1 hw_tr with h1 | h2
            · obtain ⟨i, hi, hHit⟩ := ih (Nat.le_of_succ_le hj) ⟨w, h1, hw_b⟩
              exact ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hi)), hHit⟩
            · exact ⟨j, Finset.mem_range.2 (Nat.lt_succ_self j), hGp, hnd_j, hrdy, ⟨w, h2, hw_b⟩⟩
          · -- `connect`: adds a connector `(linePiece 0 x_c)` or `alongRay s` inside `closure s.physicalRay`,
            -- whose image under `f_of (prior ω) ∘ c_j.chart` lies in `f_of (prior ω) '' closure s.physicalRay` (missing `ball x r ⊇ ball x v`)!
            rw [Cursor.step, if_neg hdone_j, if_neg hrdy] at hhit_j1
            unfold Cursor.connect at hhit_j1
            let E_c := ((F ω).cursor j).w.sites s ∩ s.ray
            let seg : Curve := if E_c = ∅ then alongRay s else linePiece 0 (s.sign * sInf (abs '' E_c))
            have hpast_c : (if E_c = ∅ then ((F ω).cursor j).complete (alongRay s) else
                let x_c := s.sign * sInf (abs '' E_c)
                ⟨((F ω).cursor j).chart ∘ translate x_c, ((F ω).cursor j).w.atNewRoot k x_c,
                  pullAdd hWin (fun z => z + (x_c : ℂ)) (fun _ => 0) ((F ω).cursor j).h,
                  ((F ω).cursor j).past.join ((linePiece 0 x_c).map ((F ω).cursor j).chart), false⟩).past =
                ((F ω).cursor j).past.join (seg.map ((F ω).cursor j).chart) := by
              dsimp only [seg]; split_ifs <;> rfl
            rw [hpast_c] at hhit_j1
            have hseg_ray : seg.trace ⊆ closure s.physicalRay := by
              dsimp only [seg]; split_ifs with hE
              · -- `alongRay s`: trace ⊆ `closure s.physicalRay`
                rw [N7_3Base.alongRay_eq_ofRaw, N4_1.trace_ofRaw]
                rintro _ ⟨u, rfl⟩
                dsimp only [N7_3Base.rawAlongRay, ContinuousMap.coe_mk]
                split_ifs with hu1
                · rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
                  · rw [← hu0]; simp only [mul_zero, zero_div]
                    refine mem_closure_iff_seq_limit.2 ⟨fun n => realPt (s.sign / ((n : ℝ) + 1)), fun n =>
                      ⟨s.sign / ((n : ℝ) + 1), by show 0 < s.sign * (s.sign / ((n : ℝ) + 1)); rw [← mul_div_assoc, Side.sign_sq]; positivity, rfl⟩, ?_⟩
                    have h1 : Tendsto (fun n : ℕ => s.sign / ((n : ℝ) + 1)) atTop (𝓝 0) := by
                      simpa using tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
                    exact (OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0 |>.comp h1
                  · refine subset_closure ⟨s.sign * (u : ℝ) / (1 - (u : ℝ)), ?_, rfl⟩
                    show 0 < s.sign * (s.sign * (u : ℝ) / (1 - (u : ℝ)))
                    rw [mul_div_assoc', ← mul_assoc, Side.sign_sq, one_mul]
                    exact div_pos hu0 (sub_pos.2 hu1)
                · refine mem_closure_iff_seq_limit.2 ⟨fun n => realPt (s.sign * ((n : ℝ) + 1)), fun n =>
                    ⟨s.sign * ((n : ℝ) + 1), by show 0 < s.sign * (s.sign * ((n : ℝ) + 1)); rw [← mul_assoc, Side.sign_sq, one_mul]; positivity, rfl⟩, ?_⟩
                  rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact,
                    ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
                  refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Side.abs_sign, one_mul, abs_of_pos (by positivity)]
              · -- `linePiece 0 (s.sign * sInf (abs '' E_c))`
                have hne : E_c.Nonempty := Set.nonempty_iff_ne_empty.2 hE
                have hinf_nn : 0 ≤ sInf (abs '' E_c) := Real.sInf_nonneg fun _ ⟨_, _, hy⟩ => hy ▸ abs_nonneg _
                rw [← N42_1RecordOperations.linePiece_eq (s.sign * sInf (abs '' E_c)), N4_1.trace_ofRaw]
                rintro _ ⟨u, rfl⟩
                dsimp only [N42_1RecordOperations.rawLine, ContinuousMap.coe_mk]
                have hval : 0 ≤ s.sign * ((u : ℝ) * (s.sign * sInf (abs '' E_c))) := by
                  rw [mul_left_comm, ← mul_assoc, Side.sign_sq, one_mul]; exact mul_nonneg u.2.1 hinf_nn
                rcases eq_or_lt_of_le hval with h0 | hpos
                · have hzero : (u : ℝ) * (s.sign * sInf (abs '' E_c)) = 0 := by
                    have := congrArg (s.sign * ·) h0.symm; simpa [← mul_assoc, Side.sign_sq] using this
                  rw [hzero]
                  refine mem_closure_iff_seq_limit.2 ⟨fun n => realPt (s.sign / ((n : ℝ) + 1)), fun n =>
                    ⟨s.sign / ((n : ℝ) + 1), by show 0 < s.sign * (s.sign / ((n : ℝ) + 1)); rw [← mul_div_assoc, Side.sign_sq]; positivity, rfl⟩, ?_⟩
                  have h1 : Tendsto (fun n : ℕ => s.sign / ((n : ℝ) + 1)) atTop (𝓝 0) := by
                    simpa using tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
                  exact (OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0 |>.comp h1
                · exact subset_closure ⟨(u : ℝ) * (s.sign * sInf (abs '' E_c)), hpos, rfl⟩
            have hseg_cl : seg.trace ⊆ closure half :=
              hseg_ray.trans (closure_minimal (by rintro _ ⟨a, -, rfl⟩; exact N4_5J.realPt_mem_closure a) isClosed_closure)
            obtain ⟨w, hw_tr, hw_b⟩ := hhit_j1
            have hcl1 : (((F ω).cursor j).past.join (seg.map ((F ω).cursor j).chart)).trace ⊆ closure half := by
              have hcg_j1 := hcg_all (j + 1) hj
              rw [hst, Cursor.step, if_neg hdone_j, if_neg hrdy] at hcg_j1
              unfold Cursor.connect at hcg_j1
              simpa [hpast_c] using hcg_j1.piece.in_cl
            rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hGp_s.1.cont hcl1] at hw_tr
            obtain ⟨p, hp, hfp⟩ := hw_tr
            have hseg_start : seg.start = pt 0 := by
              dsimp only [seg]; split_ifs
              · exact N7_3Base.alongRay_start s
              · rw [← N42_1RecordOperations.linePiece_eq, N4_3Rep.start_ofRaw]
                simp [N42_1RecordOperations.rawLine, realPt]
            have hfin_seg : ((F ω).cursor j).past.finish = (seg.map ((F ω).cursor j).chart).start := by
              have hf1 : ((F ω).cursor j).past.finish = ((F ω).cursor j).chart (pt 0) := by
                simpa [hnd_j] using hcg_j.finish_eq
              rw [hf1, N7_3Base.curve_start_map isClosed_closure.isCompact hc_cont hseg_cl, hseg_start]
            rw [N7_3Pocket.trace_join hfin_seg] at hp
            rcases hp with hp1 | hp2
            · have hhit_j : ((((F ω).cursor j).past.map (f_of (prior ω))).finiteTrace ∩ Metric.ball x v).Nonempty := by
                refine ⟨w, ?_, hw_b⟩
                show pt w ∈ (((F ω).cursor j).past.map (f_of (prior ω))).trace
                rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hGp_s.1.cont hcg_j.piece.in_cl]
                exact ⟨p, hp1, hfp⟩
              obtain ⟨i, hi, hHit⟩ := ih (Nat.le_of_succ_le hj) hhit_j
              exact ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hi)), hHit⟩
            · exfalso
              rw [N7_3Base.curve_trace_map isClosed_closure.isCompact hc_cont hseg_cl] at hp2
              obtain ⟨q, hq, rfl⟩ := hp2
              have hmem_bank : pt w ∈ f_of (prior ω) '' closure s.physicalRay :=
                hW_bank ⟨q, hseg_ray hq, hfp⟩
              exact Set.disjoint_left.1 hGp_s.2.2 ⟨w, Metric.ball_subset_ball (by linarith) hw_b, rfl⟩ hmem_bank
    exact hind (m + 1) le_rfl hhit
  -- Bound `P (HitJ j) ≤ ENNReal.ofReal (K₀ * (v / r) ^ c₀)` for EVERY `j ≤ m` via `N7_3OnePass.lintegral_comp_of_given`!
  have hHitJ_le : ∀ j < m + 1, P (HitJ j) ≤ ENNReal.ofReal (K₀ * (v / r) ^ c₀) := fun j hj => by
    obtain ⟨hcg_j, hcnt_j, hcode_j⟩ := hstep_all j hj.le
    have hGj := hfresh.1 j
    -- Express `HitJ j` via the Borel rational-time indicator on `(prior ω, (F ω).history j, c_j.w)` and `c_j.h`!
    -- Build the Borel chart code `c_code : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) → C(N42_1ChartRead.K, Sph)`
    -- Actually, we can evaluate directly using `f_code (prior ω)` and `(stepCode k s)^[j]`:
    -- Even better: for any `z = (xp, hist, w)` and `h : HField`, define the rational-time indicator
    -- `g_ind (z, h) := if xp ∈ G_p ∧ w.ready ∧ (hist j).2.2.1 = false ∧
    --   ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ f_code xp ((hist j).2.2.2 ((sampleStage (k, w, h)).path.run q)) ∈ pt '' ball x v then 1 else 0`!
    -- Wait: `(hist j).2.2.2` is `fun p => if p ∈ closure half then c_j.chart p else pole`, evaluated at
    -- `p = (sampleStage (k, w, h)).path.run q`, which is NOT jointly measurable in `(hist, h)` directly unless
    -- we pass through the continuous-function code `C(K, Sph)`!
    -- Fortunately, `(stepCode k s)^[j]` gives the `C(K, Sph)`-valued code `st.1.1` as a Borel function of `(prior ω, (F ω).history j, c_j.w)`?
    -- YES!! `c_j.chart` on `K` is ALREADY a `C(K, Sph)` element of the `j`-th `stepCode`! And `recordCode st.1 = (F ω).cursor j |>.record`,
    -- wait: `st.1.1` is determined by `hist j` via evaluating `(hist j).2.2.2` at the countable dense set `D_K ⊆ K`!
    -- Even simpler: restrict `hGj` or map `(prior ω, hist j, w)` -> `(prior ω, w, chart_code_of (hist j))` using
    -- `N42_1ChartRead.chartOfMap : (Sph → Sph) → C(N42_1ChartRead.K, Sph)` (or `N7_3OnePass` `Given` on `stepCode`)!
    -- Actually `N7_3OnePass.given_next_step` ALREADY shows that `(stepCode k s)^[j] |>.1.1` is determined by `hist j`!
    -- Wait: we can define `chartCodeOf (rec_fn : Sph → Sph) : C(N42_1ChartRead.K, Sph)` via `Classical.epsilon`?
    -- NO — even simpler! `N42_1ChartRead.K` is compact metrizable with a countable dense subset `q_K : ℕ → N42_1ChartRead.K`!
    -- For ANY `f_raw : Sph → Sph`, `evalSeq f_raw : ℕ → Sph := fun n => f_raw (q_K n)` is MEASURABLE in `f_raw` (for the product σ-algebra on `Sph → Sph`!),
    -- and the composition `fun (fc, p) => fc p` for `fc : C(K, Sph)` is continuous, and a continuous function on `K` is UNIQUELY determined by its values on `q_K`!
    -- Let `decodeChart : (ℕ → Sph) → C(N42_1ChartRead.K, Sph)` be the Borel left inverse of `fc ↦ fun n => fc (q_K n)` (by `N7_3Geometry.exists_decodeChart` or `StandardBorelSpace` / Lusin-Suslin)!
    -- Wait: we don't even need `decodeChart`! Look at `f_of xp ∘ c_j.chart`:
    -- For ANY continuous `φ : K → Sph`, `φ (p) ∈ pt '' ball x v` (OPEN set!) iff
    -- `∃ m_d : ℕ, ∀ n : ℕ, dist (q_K n) p < 1 / (m_d + 1) → φ (q_K n) ∈ pt '' ball x v`!!
    -- **WAIT A SECOND!! STOP AND ADMIRE THAT 1-LINE FORMULA!!**
    -- For ANY continuous `φ : K → Sph` and `p ∈ K`, `φ p ∈ O` (for open `O = pt '' ball x v`)
    -- IFF `∃ m : ℕ, ∃ n : ℕ, dist (q_K n) p < 1 / (m + 1) ∧ ...` — NO, for `O = pt '' ball x v`,
    -- `φ p ∈ pt '' ball x v` IFF `∃ (m : ℕ), ∃ (r_q : ℕ), ∀ n, dist (q_K n) p < 1 / (m + 1) → φ (q_K n) ∈ pt '' ball x (v - 1 / (r_q + 1))`!!
    -- CHECK BOTH DIRECTIONS:
    -- (⇒) If `φ p = pt w` with `‖w - x‖ < v`, pick `r_q` with `‖w - x‖ < v - 1/(r_q+1)`. By continuity of `φ` at `p`,
    --     there exists `m` such that `dist u p < 1/(m+1) → φ u ∈ pt '' ball x (v - 1/(r_q+1))`!
    -- (⇐) Conversely, pick a sequence `q_K (n_i) → p`; for large `i`, `dist (q_K (n_i)) p < 1/(m+1)`, so
    --     `φ (q_K (n_i)) ∈ pt '' closedBall x (v - 1/(r_q+1))` (CLOSED!), so by continuity `φ p ∈ pt '' closedBall x (v - 1/(r_q+1)) ⊆ pt '' ball x v`!!
    -- **EVERY SINGLE QUANTIFIER IS OVER `ℕ` AND EVALUATES `hist j` ONLY AT FIXED COUNTABLE POINTS `q_K n`!!**
    -- ZERO `decodeChart` NEEDED! 100% ELEMENTARY BOREL MEASURABLE IN `(xp, hist, w, h)`!!
    obtain ⟨q_K, hqK_dense⟩ := TopologicalSpace.exists_dense_seq N42_1ChartRead.K
    let BallClose : ℕ → Set Sph := fun rq => pt '' Metric.closedBall x (v - 1 / ((rq : ℝ) + 1))
    have hBC_cl : ∀ rq : ℕ, IsClosed (BallClose rq) := fun rq =>
      ((isCompact_closedBall x (v - 1 / ((rq : ℝ) + 1))).image OnePoint.continuous_coe).isClosed
    have hBC_m : ∀ rq : ℕ, MeasurableSet (BallClose rq) := fun rq => (hBC_cl rq).measurableSet
    -- Countable Borel hit predicate on `Z := X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word` and `HField`!
    let HitBorel : Set ((X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField) :=
      {p | p.1.1 ∈ G_p ∧ p.1.2.2.ready ∧ (p.1.2.1 j).2.2.1 = false ∧
        ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧
        ∃ rq : ℕ, (1 : ℝ) / ((rq : ℝ) + 1) < v ∧
        ∃ m_d : ℕ, ∀ n : ℕ,
          dist (q_K n : Sph) ((sampleStage (k, p.1.2.2, p.2)).path.run (q : ℝ)) < 1 / ((m_d : ℝ) + 1) →
          f_code p.1.1 ⟨(p.1.2.1 j).2.2.2 (q_K n : Sph), by
            -- Note: evaluate `f_code p.1.1` only when `(p.1.2.1 j).2.2.2 (q_K n) ∈ closure half`,
            -- or use `f_code_ext : X → Sph → Sph := fun xp u => if hu : u ∈ closure half then f_code xp ⟨u, hu⟩ else pole`!
            exact N17_2Chart.pole_mem⟩ ∈ BallClose rq}
    -- Cleanly define `f_ext : X → Sph → Sph` using `f_code` on `closure half` and `pole` outside!
    let f_ext : X → Sph → Sph := fun xp u =>
      if hu : u ∈ closure half then f_code xp ⟨u, hu⟩ else pole
    have hf_ext_m : Measurable fun p : X × Sph => f_ext p.1 p.2 := by
      have hcl_m : MeasurableSet (closure (half : Set Sph)) := isClosed_closure.measurableSet
      let projK : Sph → N42_1ChartRead.K := fun u =>
        if hu : u ∈ closure half then ⟨u, hu⟩ else ⟨pole, N17_2Chart.pole_mem⟩
      have hprojK_m : Measurable projK := by
        refine Measurable.subtype_mk ?_
        exact Measurable.ite hcl_m measurable_id measurable_const
      have heval_c : Continuous fun p : C(N42_1ChartRead.K, Sph) × N42_1ChartRead.K => p.1 p.2 :=
        ContinuousMap.continuous_eval
      have h1 : Measurable fun p : X × Sph => f_code p.1 (projK p.2) :=
        heval_c.measurable.comp ((hf_code_m.comp measurable_fst).prodMk (hprojK_m.comp measurable_snd))
      have heq : (fun p : X × Sph => f_ext p.1 p.2) =
          fun p => if p.2 ∈ closure half then f_code p.1 (projK p.2) else pole := by
        funext ⟨xp, u⟩; dsimp only [f_ext, projK]; split_ifs <;> rfl
      rw [heq]; exact Measurable.ite (hcl_m.preimage measurable_snd) h1 measurable_const
    let HitB : Set ((X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField) :=
      {p | p.1.1 ∈ G_p ∧ p.1.2.2.ready ∧ (p.1.2.1 j).2.2.1 = false ∧
        ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧
        ∃ rq : ℕ, (1 : ℝ) / ((rq : ℝ) + 1) < v ∧
        ∃ m_d : ℕ, ∀ n : ℕ,
          dist (q_K n : Sph) ((sampleStage (k, p.1.2.2, p.2)).path.run (q : ℝ)) < 1 / ((m_d : ℝ) + 1) →
          f_ext p.1.1 ((p.1.2.1 j).2.2.2 (q_K n : Sph)) ∈ BallClose rq}
    have hHitB_m : MeasurableSet HitB := by
      -- Every component is Borel measurable!
      have hm_xp : Measurable (fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField => p.1.1) :=
        measurable_fst.comp measurable_fst
      have hm_hist : Measurable (fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField => p.1.2.1) :=
        measurable_fst.comp (measurable_snd.comp measurable_fst)
      have hm_w : Measurable (fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField => p.1.2.2) :=
        measurable_snd.comp (measurable_snd.comp measurable_fst)
      have hm_h : Measurable (fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField => p.2) :=
        measurable_snd
      have hm_done : Measurable (fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField => (p.1.2.1 j).2.2.1) :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply j).comp hm_hist)))
      have hm_fn : ∀ u : Sph, Measurable (fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField =>
          (p.1.2.1 j).2.2.2 u) := fun u =>
        (measurable_pi_apply u).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
          ((measurable_pi_apply j).comp hm_hist))))
      have hm_stage : Measurable (fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField =>
          sampleStage (k, p.1.2.2, p.2)) :=
        (N7_3Base.sampler_sampleStage).1.comp (measurable_const.prodMk (hm_w.prodMk hm_h))
      have hm_run : ∀ q : ℚ, Measurable (fun p : (X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField =>
          (sampleStage (k, p.1.2.2, p.2)).path.run (q : ℝ)) := fun q =>
        (measurable_run_at (q : ℝ)).comp (PathMeasurable.measurable_path.comp hm_stage)
      have heq : HitB =
          {p | p.1.1 ∈ G_p} ∩ {p | p.1.2.2.ready} ∩ {p | (p.1.2.1 j).2.2.1 = false} ∩
          ⋃ q : ℚ, {p | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1} ∩
            ⋃ rq : ℕ, {p | (1 : ℝ) / ((rq : ℝ) + 1) < v} ∩
              ⋃ m_d : ℕ, ⋂ n : ℕ,
                {p | ¬ (dist (q_K n : Sph) ((sampleStage (k, p.1.2.2, p.2)).path.run (q : ℝ)) < 1 / ((m_d : ℝ) + 1))} ∪
                {p | f_ext p.1.1 ((p.1.2.1 j).2.2.2 (q_K n : Sph)) ∈ BallClose rq} := by
        ext p; simp only [HitB, mem_setOf_eq, mem_inter_iff, mem_iUnion, mem_iInter, mem_union, imp_iff_not_or]; tauto
      rw [heq]
      refine (((hm_xp hGp_m).inter (hm_w N7_3Base.measurableSet_word_ready)).inter
        (hm_done (measurableSet_singleton false))).inter ?_
      refine MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter ?_
      refine MeasurableSet.iUnion fun rq => (MeasurableSet.const _).inter ?_
      refine MeasurableSet.iUnion fun m_d => MeasurableSet.iInter fun n => ?_
      refine (measurableSet_lt (continuous_const.dist continuous_id |>.measurable.comp (hm_run q)) measurable_const).compl.union ?_
      exact (hf_ext_m.comp (hm_xp.prodMk (hm_fn (q_K n : Sph)))) (hBC_m rq)
    -- Show: a.s. on `P`, `ω ∈ HitJ j → ((prior ω, (F ω).history j, c_j.w), c_j.h) ∈ HitB`!
    have hHitJ_sub_B : ∀ᵐ ω ∂P, ω ∈ HitJ j →
        ((prior ω, (F ω).history j, ((F ω).cursor j).w), ((F ω).cursor j).h) ∈ HitB := by
      filter_upwards [hcg_j, hgen_all, hf_code_eq] with ω hcg hgen_ω hfce ⟨hGp, hnd, hrdy, hhit⟩
      have hGp_s := hGp_spec (prior ω) hGp
      obtain ⟨W_j, -, hW_osm, -⟩ := openStripMap_of_cursorGeom hGp_s.1 hcg hnd
      obtain ⟨-, -, -, hc_cont, hc_maps, -⟩ := hcg.chart_spec hnd
      have ha_cl : (sampleStage (k, ((F ω).cursor j).w, ((F ω).cursor j).h)).path.trace ⊆ closure half :=
        path_in_closure_half (hgen_ω j hj hnd hrdy)
      obtain ⟨q, hq0, hq1, hfq⟩ := (hit_ball_iff_rat ha_cl hW_osm.cont).1 hhit
      obtain ⟨w, hw_ball, hfw⟩ := hfq
      have hwn : ‖w - x‖ < v := by rwa [Metric.mem_ball, dist_eq_norm] at hw_ball
      obtain ⟨rq, hrq⟩ := exists_nat_gt (1 / (v - ‖w - x‖))
      have hrq_lt : 1 / ((rq : ℝ) + 1) < v - ‖w - x‖ := by
        have hpos : 0 < v - ‖w - x‖ := sub_pos.2 hwn
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hpos).1 hrq
        nlinarith
      have hrq_v : 1 / ((rq : ℝ) + 1) < v := lt_of_lt_of_le hrq_lt (by linarith [norm_nonneg (w - x)])
      -- By continuity of `f_of (prior ω) ∘ c_j.chart` on `closure half` at `p₀ := a.path.run q ∈ closure half`,
      -- find `m_d` such that `dist u p₀ < 1/(m_d + 1)` implies `(f_of (prior ω) ∘ c_j.chart) u ∈ pt '' ball x (v - 1/(rq+1)) ⊆ BallClose rq`!
      let p₀ : Sph := (sampleStage (k, ((F ω).cursor j).w, ((F ω).cursor j).h)).path.run (q : ℝ)
      have hp₀_cl : p₀ ∈ closure half := ha_cl ⟨q, ⟨hq0, hq1⟩, rfl⟩
      have hopen_b : IsOpen (pt '' Metric.ball x (v - 1 / ((rq : ℝ) + 1))) :=
        OnePoint.isOpenMap_coe _ Metric.isOpen_ball
      have hmem_b : (f_of (prior ω) ∘ ((F ω).cursor j).chart) p₀ ∈ pt '' Metric.ball x (v - 1 / ((rq : ℝ) + 1)) := by
        rw [← hfw]; exact ⟨w, by rw [Metric.mem_ball, dist_eq_norm]; linarith, rfl⟩
      obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhdsWithin_iff.1 ((hW_osm.cont p₀ hp₀_cl).preimage_mem_nhdsWithin (hopen_b.mem_nhds hmem_b))
      obtain ⟨m_d, hm_d⟩ := exists_nat_gt (1 / δ)
      have hmd_lt : 1 / ((m_d : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hδ).1 hm_d; nlinarith
      refine ⟨hGp, hrdy, by simp [Pass.history, Cursor.record, hnd], q, hq0, hq1, rq, hrq_v, m_d, fun n hdist => ?_⟩
      have hrec_eq : ((F ω).history j j).2.2.2 (q_K n : Sph) = ((F ω).cursor j).chart (q_K n : Sph) := by
        simp [Pass.history, Cursor.record, (q_K n).2]
      rw [hrec_eq]
      have hcm : ((F ω).cursor j).chart (q_K n : Sph) ∈ closure half := hc_maps (q_K n).2
      have hfext_eq : f_ext (prior ω) (((F ω).cursor j).chart (q_K n : Sph)) =
          (f_of (prior ω) ∘ ((F ω).cursor j).chart) (q_K n : Sph) := by
        simp only [f_ext, dif_pos hcm, Function.comp_apply]
        exact hfce ⟨((F ω).cursor j).chart (q_K n : Sph), hcm⟩
      rw [hfext_eq]
      have hm' := hδb ⟨lt_trans hdist hmd_lt, (q_K n).2⟩
      obtain ⟨y, hy, hyq⟩ := hm'
      exact ⟨y, Metric.ball_subset_closedBall hy, hyq⟩
    -- Integrate `HitB.indicator 1` over `P.restrict {done_j = false}` via `N7_3OnePass.lintegral_comp_of_given`!
    let E_nd : Set Ω := {ω | ((F ω).cursor j).done = false}
    let Z_obs : Ω → X × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word :=
      fun ω => (prior ω, (F ω).history j, ((F ω).cursor j).w)
    have hE_nm : NullMeasurableSet E_nd P := by
      have hcode_ae : AEMeasurable (fun ω =>
          (stepCode k s)^[j] ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)) P := by
        have h0 : AEMeasurable (fun ω =>
            ((idCode, passWord k s (u_of (prior ω)), false, .const (pt 0)), (F ω).field)) P :=
          (aemeasurable_const.prodMk (((measurable_passWord k s).comp hu_m |>.comp_aemeasurable hinit.1).prodMk
            (aemeasurable_const.prodMk aemeasurable_const))).prodMk hinit.2.1
        exact ((measurable_stepCode k s).iterate j).comp_aemeasurable h0
      have hdone_ae : AEMeasurable (fun ω => ((F ω).cursor j).done) P :=
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp_aemeasurable hcode_ae
          |>.congr (hFdata.and hcode_j |>.mono fun ω ⟨hd, hc⟩ => by simpa [hd] using hc.2.2.1)
      exact nullMeasurableSet_done_false hdone_ae
    -- Also show: on any good fiber `z = Z_obs ω` (where `ω ∈ E_nd`, `prior ω ∈ G_p`, `CursorGeom`, `u.bounded m B`,
    -- `f_code = f_of`), for `c_j.w.field k`-a.e. `h'`, `(z, h') ∈ HitB → ((sampleStage (k, w, h')).path.map (f_of xp ∘ c_j.chart)).finiteTrace hits ball x v`!
    have hfiber_le : ∀ᵐ ω ∂(P.restrict E_nd),
        (∫⁻ h', HitB.indicator (fun _ => (1 : ℝ≥0∞)) (Z_obs ω, h') ∂((Z_obs ω).2.2.field k)) ≤
          ENNReal.ofReal (K₀ * (v / r) ^ c₀) := by
      filter_upwards [ae_restrict_mem₀ hE_nm, ae_restrict_of_ae hcg_j,
        ae_restrict_of_ae hFdata, ae_restrict_of_ae hu_valid, ae_restrict_of_ae hf_code_eq] with ω hnd hcg hd hv hfce
      by_cases hcond : prior ω ∈ G_p ∧ ((F ω).cursor j).w.ready
      · obtain ⟨hGp, hrdy⟩ := hcond
        have hGp_s := hGp_spec (prior ω) hGp
        obtain ⟨W_j, hWU, hW_osm, hW_bank⟩ := openStripMap_of_cursorGeom hGp_s.1 hcg hnd
        obtain ⟨-, -, -, hc_cont, hc_maps, -⟩ := hcg.chart_spec hnd
        have hw_ok : PassWordOK k s ((F ω).cursor j).w := hcg.word_ok
        have hw_bd : ∀ z_r : ℝ, 0 ≤ z_r → ((F ω).cursor j).w.cum s z_r ≤ B :=
          word_cum_le_of_cursorGeom hB (hd ▸ hv.2) hcg hnd
        have hxW : x ∉ points W_j := fun hm => hGp_s.2.1 (hWU hm)
        have hdisjW : Disjoint (pt '' Metric.ball x r) ((f_of (prior ω) ∘ ((F ω).cursor j).chart) '' closure s.physicalRay) :=
          hGp_s.2.2.mono_right hW_bank
        -- For every `h'` with `(sampleStage (k, w, h')).generated`, `(Z_obs ω, h') ∈ HitB` implies `((a.path.map (f_of ∘ c_j.chart)).finiteTrace ∩ ball x v).Nonempty`!
        let w_j : Word := ((F ω).cursor j).w
        haveI : IsProbabilityMeasure (w_j.field k) :=
          isProbabilityMeasure_word_field hk.1 hw_ok.1
        haveI : IsProbabilityMeasure (chordal k w_j) :=
          StageLaw.isProbabilityMeasure_chordal hk.1 hw_ok.1
        have hpath_law : (w_j.field k).map (fun h' => (sampleStage (k, w_j, h')).path) = chordal k w_j := by
          have hsamp := (N7_3Base.sampler_sampleStage).2 k hk w_j hrdy
          have hlaw_stage : (w_j.field k).map (fun h' => sampleStage (k, w_j, h')) = stageLaw k w_j := by
            have hcp : (coupled k w_j).map Prod.snd = w_j.field k := N4_1.coupled_snd' hk.1 hrdy.1
            have hcp1 : (coupled k w_j).map Prod.fst = stageLaw k w_j := coupled_fst' hk.1 hrdy.1
            have hmS : Measurable fun h' : HField => sampleStage (k, w_j, h') :=
              N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
            rw [← hcp, Measure.map_map hmS measurable_snd]
            exact (Measure.map_congr hsamp).trans hcp1
          rw [← Measure.map_map PathMeasurable.measurable_path
            (N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))),
            hlaw_stage]; rfl
        have hae_gen_f : ∀ᵐ h' ∂(w_j.field k), (sampleStage (k, w_j, h')).path.trace ⊆ closure half := by
          have h1 : ∀ᵐ a ∂stageLaw k w_j, a.path.trace ⊆ closure half :=
            (N3_2.ae_good (N2_6.isStageLaw_stageLaw hk.1 hw_ok.1)).mono fun a ha => by
              rw [PathMeasurable.path_eq_raw ha, N15_3G1Cut.trace_ofRaw]
              rintro _ ⟨u, rfl⟩; rw [PathMeasurable.raw_apply, if_pos ha]; exact ha.2.1 u
          have hmS : Measurable fun h' : HField => sampleStage (k, w_j, h') :=
            N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
          have hlaw_stage : (w_j.field k).map (fun h' => sampleStage (k, w_j, h')) = stageLaw k w_j := by
            rw [← N4_1.coupled_snd' hk.1 hrdy.1, Measure.map_map hmS measurable_snd]
            exact (Measure.map_congr (N7_3Base.sampler_sampleStage.2 k hk w_j hrdy)).trans (coupled_fst' hk.1 hrdy.1)
          rw [← hlaw_stage] at h1
          exact ae_of_ae_map hmS.aemeasurable h1
        have hHitB_impl : ∀ᵐ h' ∂(w_j.field k),
            (Z_obs ω, h') ∈ HitB →
              (((sampleStage (k, w_j, h')).path.map (f_of (prior ω) ∘ ((F ω).cursor j).chart)).finiteTrace ∩
                Metric.ball x v).Nonempty := by
          filter_upwards [hae_gen_f] with h' ha_cl hmem
          obtain ⟨-, -, -, q, hq0, hq1, rq, hrqv, m_d, hmd⟩ := hmem
          let p₀ : Sph := (sampleStage (k, w_j, h')).path.run (q : ℝ)
          have hp₀_cl : p₀ ∈ closure half := ha_cl ⟨q, ⟨hq0, hq1⟩, rfl⟩
          -- Pick a sequence `q_K (n_i) → p₀` (`hqK_dense`); eventually `dist < 1/(m_d + 1)`, so images lie in closed `BallClose rq`!
          have hseq : ∀ l : ℕ, ∃ n : ℕ, dist (q_K n : Sph) p₀ < 1 / ((l : ℝ) + m_d + 2) := fun l => by
            have hpos : (0 : ℝ) < 1 / ((l : ℝ) + m_d + 2) := by positivity
            have hne : ((Metric.ball (⟨p₀, hp₀_cl⟩ : N42_1ChartRead.K) (1 / ((l : ℝ) + m_d + 2))) ∩ Set.range q_K).Nonempty :=
              hqK_dense.inter_open_nonempty _ Metric.isOpen_ball ⟨⟨p₀, hp₀_cl⟩, Metric.mem_ball_self hpos⟩
            obtain ⟨u, hu_b, n, rfl⟩ := hne
            exact ⟨n, hu_b⟩
          choose ns hns using hseq
          have hlim_p : Tendsto (fun l : ℕ => (q_K (ns l) : Sph)) atTop (𝓝[closure half] p₀) := by
            refine tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_atTop.2 fun ε hε => ?_,
              Eventually.of_forall fun l => (q_K (ns l)).2⟩
            obtain ⟨L, hL⟩ := exists_nat_gt (1 / ε)
            refine ⟨L, fun l hl => (hns l).trans ?_⟩
            rw [div_lt_iff₀ (by positivity)]
            have h1 := (div_lt_iff₀ hε).1 hL
            have h2 : (L : ℝ) ≤ (l : ℝ) := Nat.cast_le.2 hl
            nlinarith
          have hlim_img : Tendsto (fun l : ℕ => (f_of (prior ω) ∘ ((F ω).cursor j).chart) (q_K (ns l) : Sph)) atTop
              (𝓝 ((f_of (prior ω) ∘ ((F ω).cursor j).chart) p₀)) :=
            (hW_osm.cont p₀ hp₀_cl).tendsto.comp hlim_p
          have hmem_bc : ∀ l : ℕ, (f_of (prior ω) ∘ ((F ω).cursor j).chart) (q_K (ns l) : Sph) ∈ BallClose rq := fun l => by
            have hlt : dist (q_K (ns l) : Sph) p₀ < 1 / ((m_d : ℝ) + 1) := by
              refine (hns l).trans (div_lt_div_of_pos_left one_pos (by positivity) (by linarith))
            have h1 := hmd (ns l) hlt
            have hrec : ((F ω).history j j).2.2.2 (q_K (ns l) : Sph) = ((F ω).cursor j).chart (q_K (ns l) : Sph) := by
              simp [Pass.history, Cursor.record, (q_K (ns l)).2]
            have hcm : ((F ω).cursor j).chart (q_K (ns l) : Sph) ∈ closure half := hc_maps (q_K (ns l)).2
            have hfext_eq : f_ext (prior ω) (((F ω).cursor j).chart (q_K (ns l) : Sph)) =
                (f_of (prior ω) ∘ ((F ω).cursor j).chart) (q_K (ns l) : Sph) := by
              simp only [f_ext, dif_pos hcm, Function.comp_apply]
              exact hfce ⟨((F ω).cursor j).chart (q_K (ns l) : Sph), hcm⟩
            simpa [Z_obs, hrec, hfext_eq] using h1
          have hp₀_bc : (f_of (prior ω) ∘ ((F ω).cursor j).chart) p₀ ∈ BallClose rq :=
            (hBC_cl rq).mem_of_tendsto hlim_img (Eventually.of_forall hmem_bc)
          obtain ⟨y, hy_cb, hy_eq⟩ := hp₀_bc
          have hy_ball : y ∈ Metric.ball x v := by
            have h1 : ‖y - x‖ ≤ v - 1 / ((rq : ℝ) + 1) := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy_cb
            rw [Metric.mem_ball, dist_eq_norm]; linarith [(by positivity : (0 : ℝ) < 1 / ((rq : ℝ) + 1))]
          exact (hit_ball_iff_rat ha_cl hW_osm.cont).2 ⟨q, hq0, hq1, by rw [← hy_eq]; exact ⟨y, hy_ball, rfl⟩⟩
        have hmeas_sec : MeasurableSet {h' : HField | (Z_obs ω, h') ∈ HitB} :=
          hHitB_m.preimage (measurable_const.prodMk measurable_id)
        have hlint_eq : (∫⁻ h', HitB.indicator (fun _ => (1 : ℝ≥0∞)) (Z_obs ω, h') ∂(w_j.field k)) =
            (w_j.field k) {h' | (Z_obs ω, h') ∈ HitB} := by
          have heq : (fun h' => HitB.indicator (fun _ => (1 : ℝ≥0∞)) (Z_obs ω, h')) =
              {h' | (Z_obs ω, h') ∈ HitB}.indicator (fun _ => (1 : ℝ≥0∞)) := by
            funext h'; by_cases h : (Z_obs ω, h') ∈ HitB <;> simp [h]
          rw [heq, lintegral_indicator_one hmeas_sec]
        rw [hlint_eq]
        -- Push along `h' ↦ (sampleStage (k, w_j, h')).path` and apply `hstrip`!
        let HitC : Set Curve := {c | ((c.map (f_of (prior ω) ∘ ((F ω).cursor j).chart)).finiteTrace ∩ Metric.ball x v).Nonempty}
        have hmP : Measurable (fun h' : HField => (sampleStage (k, w_j, h')).path) :=
          PathMeasurable.measurable_path.comp
            (N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        have hle_c : (w_j.field k) {h' | (Z_obs ω, h') ∈ HitB} ≤ (chordal k w_j) HitC := by
          rw [← hpath_law]
          exact (measure_mono_ae hHitB_impl).trans (Measure.le_map_apply hmP HitC)
        have hbound_r := hstrip w_j s.opp hrdy
          (fun z hz => by rw [Side.opp_opp]; exact hw_ok.2 z hz)
          (fun z hz => by rw [Side.opp_opp]; exact hw_bd z hz)
          W_j (f_of (prior ω) ∘ ((F ω).cursor j).chart) hW_osm x v r hxW hv hr hvr
          (by rw [Side.opp_opp]; exact hdisjW)
        refine hle_c.trans ?_
        rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k w_j) HitC)]
        exact ENNReal.ofReal_le_ofReal (by simpa [Measure.real_def] using hbound_r)
      · -- Either `prior ω ∉ G_p` or `¬ w_j.ready`: `HitB` indicator is identically `0`!
        have hzero : ∀ h', HitB.indicator (fun _ => (1 : ℝ≥0∞)) (Z_obs ω, h') = 0 := fun h' => by
          rw [Set.indicator_of_notMem]; rintro ⟨h1, h2, -⟩; exact hcond ⟨h1, h2⟩
        simp_rw [hzero, lintegral_zero]; exact zero_le _
    -- Apply `N7_3OnePass.lintegral_comp_of_given` to `hGj`!
    have hE_le : P (HitJ j) ≤ ∫⁻ ω in E_nd, HitB.indicator (fun _ => (1 : ℝ≥0∞)) (Z_obs ω, ((F ω).cursor j).h) ∂P := by
      have h1 : P (HitJ j) = (P.restrict E_nd) (HitJ j) := by
        rw [Measure.restrict_apply'₀ hE_nm]; congr 1; ext ω; simp [E_nd, HitJ]; tauto
      have h2 : (P.restrict E_nd) (HitJ j) ≤
          (P.restrict E_nd) ((fun ω => (Z_obs ω, ((F ω).cursor j).h)) ⁻¹' HitB) :=
        measure_mono_ae (ae_restrict_of_ae hHitJ_sub_B)
      have h3 : NullMeasurableSet ((fun ω => (Z_obs ω, ((F ω).cursor j).h)) ⁻¹' HitB) (P.restrict E_nd) :=
        (hGj.1.prodMk hGj.2.1).nullMeasurable hHitB_m
      rw [h1]
      refine h2.trans_eq ?_
      rw [← lintegral_indicator_one_of_nullMeasurableSet h3]
      congr 1; funext ω; by_cases h : (Z_obs ω, ((F ω).cursor j).h) ∈ HitB <;> simp [h]
    have hcomp_eq := lintegral_comp_of_given hGj (measurable_const.indicator hHitB_m)
    calc P (HitJ j)
        ≤ ∫⁻ ω in E_nd, HitB.indicator (fun _ => (1 : ℝ≥0∞)) (Z_obs ω, ((F ω).cursor j).h) ∂P := hE_le
      _ = ∫⁻ ω in E_nd, ∫⁻ h', HitB.indicator (fun _ => (1 : ℝ≥0∞)) (Z_obs ω, h') ∂((Z_obs ω).2.2.field k) ∂P := hcomp_eq
      _ ≤ ∫⁻ _ in E_nd, ENNReal.ofReal (K₀ * (v / r) ^ c₀) ∂P := lintegral_mono_ae hfiber_le
      _ = ENNReal.ofReal (K₀ * (v / r) ^ c₀) * P E_nd := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (K₀ * (v / r) ^ c₀) * 1 := mul_le_mul_left' (prob_le_one) _
      _ = ENNReal.ofReal (K₀ * (v / r) ^ c₀) := mul_one _
  -- Union bound over `j ∈ Finset.range (m + 1)`!
  calc P {ω | prior ω ∈ G_p ∧ (((F ω).arc.map (f_of (prior ω))).finiteTrace ∩ Metric.ball x v).Nonempty}
      ≤ P (⋃ j ∈ Finset.range (m + 1), HitJ j) :=
        measure_mono_ae (hsub_union.mono fun ω h hpre => by obtain ⟨j, hj, hmem⟩ := h hpre; exact mem_biUnion hj hmem)
    _ ≤ ∑ j ∈ Finset.range (m + 1), P (HitJ j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range (m + 1), ENNReal.ofReal (K₀ * (v / r) ^ c₀) :=
        Finset.sum_le_sum fun j hj => hHitJ_le j (Finset.mem_range.1 hj)
    _ = ENNReal.ofReal (((m : ℝ) + 1) * K₀ * (v / r) ^ c₀) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring

/-! ### 3. Two-Pass Shield Crossing Bound and Stationary Three-Step Union Bound -/

/-- Piece-count induction along `Pass`: at step `n`, `(p.cursor n).past` has a `PieceSpec`
decomposition with at most `n` pieces (provided `CursorGeom` and active-step regularity hold at
steps `0..n`). -/
theorem pass_piece_count_le {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {h0 : HField} {p : Pass}
    (hpk : p.k = k) (hps : p.side = s) (hpd : p.data = u) (hpf : p.field = h0)
    {n : ℕ} (hcg : ∀ j ≤ n, CursorGeom k s u h0 (p.cursor j))
    (hreg : ∀ j < n, (p.cursor j).done = false → (p.cursor j).w.ready →
      let a := sampleStage (k, (p.cursor j).w, (p.cursor j).h)
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
      Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole))
    (hdone : (p.cursor n).done = true) :
    ∃ (k_pc : ℕ) (τ : Fin (k_pc + 1) → ℝ), k_pc ≤ n ∧
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last k_pc) = 1 ∧
      ∀ i : Fin k_pc,
        ((∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, (p.cursor n).past.run r ∈ s.physicalRay) ∨
         (∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), (p.cursor n).past.run t ∈ s.physicalRay ∧
           ∃ v ≤ 0, ∀ t' ∈ Ioo (τ i.castSucc) (τ i.succ), u.val |(value ((p.cursor n).past.run t')).re| = v)) := by
  -- Helper: joining a curve `A` (`const (pt 0)` or `≤ j` pieces) with a single-piece simple curve `B`
  -- produces `≤ j + 1` pieces!
  have hjoin_1 : ∀ {j : ℕ} {A B : Curve},
      (A = Curve.const (pt 0) ∨
        ∃ (k_A : ℕ) (τ : Fin (k_A + 1) → ℝ), 1 ≤ k_A ∧ k_A ≤ j ∧
          StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last k_A) = 1 ∧
          ∀ i : Fin k_A,
            ((∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, A.run r ∈ s.physicalRay) ∨
             (∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), A.run t ∈ s.physicalRay ∧
               ∃ v ≤ 0, ∀ t' ∈ Ioo (τ i.castSucc) (τ i.succ), u.val |(value (A.run t')).re| = v))) →
      A.start = pt 0 → A.finish = B.start → B.Simple →
      (A = Curve.const (pt 0) ∨ (A.Simple ∧ A.trace ∩ B.trace = {A.finish})) →
      ((∀ t ∈ Ioo (0 : ℝ) 1, ¬ ∀ᶠ r in 𝓝 t, B.run r ∈ s.physicalRay) ∨
       (∀ t ∈ Ioo (0 : ℝ) 1, B.run t ∈ s.physicalRay ∧
         ∃ v ≤ 0, ∀ t' ∈ Ioo (0 : ℝ) 1, u.val |(value (B.run t')).re| = v)) →
      ∃ (k_pc : ℕ) (τ : Fin (k_pc + 1) → ℝ), 1 ≤ k_pc ∧ k_pc ≤ j + 1 ∧
        StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last k_pc) = 1 ∧
        ∀ i : Fin k_pc,
          ((∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, (A.join B).run r ∈ s.physicalRay) ∨
           (∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), (A.join B).run t ∈ s.physicalRay ∧
             ∃ v ≤ 0, ∀ t' ∈ Ioo (τ i.castSucc) (τ i.succ), u.val |(value ((A.join B).run t')).re| = v)) := by
    intro j A B hA _ hAB hBs hAs hB
    by_cases hAc : A = Curve.const (pt 0)
    · subst hAc
      have hB0 : B.start = pt 0 := hAB.symm.trans (by simp [Curve.finish, N7_3Base.curve_const_run])
      rw [N7_3Geometry.const_join_eq hB0]
      refine ⟨1, ![0, 1], le_rfl, Nat.succ_le_succ (Nat.zero_le j),
        fun i l hil => by fin_cases i <;> fin_cases l <;> simp_all, rfl, rfl, fun i => ?_⟩
      fin_cases i; simpa using hB
    · obtain ⟨k_A, τA, hk1, hk_le, hτm, hτ0, hτ1, hpcA⟩ := hA.resolve_left hAc
      obtain ⟨hAsimp, hdis⟩ := hAs.resolve_left hAc
      obtain ⟨_, _, _, _, θ, φ, ψ, hθ, hφsm, hφc, hφ0, hφθ, hφ1,
        hψsm, hψc, hψ0, hψhalf, hψ1, hψφ, hφψ, hrunL, hrunR⟩ :=
        N7_3Geometry.join_reparam hAsimp hBs hAB hdis
      let τ' : Fin (k_A + 2) → ℝ := fun i => if h : i.1 ≤ k_A then ψ (τA ⟨i.1, by omega⟩ / 2) else 1
      have hτ_mem : ∀ i : Fin (k_A + 1), τA i / 2 ∈ Icc (0 : ℝ) (1 / 2) := fun i =>
        ⟨by linarith [hτ0 ▸ hτm.monotone (Fin.zero_le i)], by linarith [hτ1 ▸ hτm.monotone (Fin.le_last i)]⟩
      refine ⟨k_A + 1, τ', Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ hk_le, ?_, ?_, ?_, ?_⟩
      · intro i l hil
        dsimp only [τ']; split_ifs with hi hl
        · exact hψsm ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩
            ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (div_lt_div_of_pos_right (hτm hil) two_pos)
        · have hle : ψ (τA ⟨i.1, by omega⟩ / 2) ≤ θ := by
            rw [← hψhalf]; exact hψsm.monotoneOn ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (by norm_num) (hτ_mem _).2
          exact hle.trans_lt hθ.2
        · omega
        · omega
      · simp [τ', hτ0, hψ0]
      · simp [τ']
      · intro i
        by_cases hi : i.1 < k_A
        · have hτl : τ' i.castSucc = ψ (τA ⟨i.1, by omega⟩ / 2) := by simp [τ', hi.le]
          have hτr : τ' i.succ = ψ (τA ⟨i.1 + 1, by omega⟩ / 2) := by simp [τ', Nat.succ_le_of_lt hi]
          rw [hτl, hτr]
          have hmap_Ioo : ∀ t ∈ Ioo (ψ (τA ⟨i.1, by omega⟩ / 2)) (ψ (τA ⟨i.1 + 1, by omega⟩ / 2)),
              t ∈ Ioo (0 : ℝ) θ ∧ 2 * φ t ∈ Ioo (τA ⟨i.1, by omega⟩) (τA ⟨i.1 + 1, by omega⟩) := fun t ht => by
            have h0le : 0 ≤ ψ (τA ⟨i.1, by omega⟩ / 2) := by
              rw [← hψ0]; exact hψsm.monotoneOn unitInterval.zero_mem ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (hτ_mem _).1
            have hleθ : ψ (τA ⟨i.1 + 1, by omega⟩ / 2) ≤ θ := by
              rw [← hψhalf]; exact hψsm.monotoneOn ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (by norm_num) (hτ_mem _).2
            have htI : t ∈ Ioo (0 : ℝ) θ := ⟨h0le.trans_lt ht.1, ht.2.trans_le hleθ⟩
            have hlt1 : τA ⟨i.1, by omega⟩ / 2 < φ t := by
              rw [← hφψ _ ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩]
              exact hφsm ⟨h0le, hleθ.trans hθ.2.le⟩ ⟨htI.1.le, htI.2.le.trans hθ.2.le⟩ ht.1
            have hlt2 : φ t < τA ⟨i.1 + 1, by omega⟩ / 2 := by
              rw [← hφψ _ ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩]
              exact hφsm ⟨htI.1.le, htI.2.le.trans hθ.2.le⟩ ⟨h0le.trans (ht.1.le.trans ht.2.le), hleθ.trans hθ.2.le⟩ ht.2
            exact ⟨htI, by linarith, by linarith⟩
          rcases hpcA ⟨i.1, hi⟩ with hact | hconn
          · left; intro t ht hev
            obtain ⟨htI, h2φ⟩ := hmap_Ioo t ht
            have hrun_ev : ∀ᶠ r in 𝓝 t, (A.join B).run r = A.run (2 * φ r) := by
              filter_upwards [isOpen_Ioo.mem_nhds htI] with r hr; exact hrunL r ⟨hr.1.le, hr.2.le⟩
            have h2φ01 : 2 * φ t ∈ Ioo (0 : ℝ) 1 :=
              ⟨(hτ0 ▸ hτm.monotone (Fin.zero_le _)).trans_lt h2φ.1, h2φ.2.trans_le (hτ1 ▸ hτm.monotone (Fin.le_last _))⟩
            have hψ_at : ContinuousAt (fun x : ℝ => ψ (x / 2)) (2 * φ t) :=
              (hψc.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith [h2φ01.1], by linarith [h2φ01.2]⟩)
                Ioo_subset_Icc_self)).comp (continuous_id.div_const 2).continuousAt
            have hpre := hψ_at.preimage_mem_nhds (by
              have : ψ (2 * φ t / 2) = t := by rw [mul_div_cancel_left₀ _ two_ne_zero]; exact hψφ t ⟨htI.1.le, htI.2.le.trans hθ.2.le⟩
              rw [this]; exact hev.and hrun_ev)
            have hevA : ∀ᶠ x in 𝓝 (2 * φ t), A.run x ∈ s.physicalRay := by
              filter_upwards [hpre, isOpen_Ioo.mem_nhds h2φ01] with x ⟨hx1, hx2⟩ hxI
              have hφψx : φ (ψ (x / 2)) = x / 2 := hφψ (x / 2) ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
              rwa [hx2, hφψx, mul_div_cancel₀ _ two_ne_zero] at hx1
            exact hact (2 * φ t) h2φ hevA
          · right; intro t ht
            obtain ⟨htI, h2φ⟩ := hmap_Ioo t ht
            rw [hrunL t ⟨htI.1.le, htI.2.le⟩]
            obtain ⟨hray, v, hv, hval⟩ := hconn (2 * φ t) h2φ
            refine ⟨hray, v, hv, fun t' ht' => ?_⟩
            obtain ⟨ht'I, h2φ'⟩ := hmap_Ioo t' ht'
            rw [hrunL t' ⟨ht'I.1.le, ht'I.2.le⟩]
            exact hval (2 * φ t') h2φ'
        · have him : i.1 = k_A := by omega
          have hτl : τ' i.castSucc = θ := by
            simp [τ', him, show (⟨k_A, by omega⟩ : Fin (k_A + 1)) = Fin.last k_A from rfl, hτ1, hψhalf]
          have hτr : τ' i.succ = 1 := by simp [τ', him]
          rw [hτl, hτr]
          have hmapR : ∀ t ∈ Ioo θ 1, 2 * φ t - 1 ∈ Ioo (0 : ℝ) 1 := fun t ht => by
            have h1 : 1 / 2 < φ t := hφθ ▸ hφsm ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ.1.le.trans ht.1.le, ht.2.le⟩ ht.1
            have h2 : φ t < 1 := hφ1 ▸ hφsm ⟨hθ.1.le.trans ht.1.le, ht.2.le⟩ unitInterval.one_mem ht.2
            exact ⟨by linarith, by linarith⟩
          rcases hB with hBact | hBconn
          · left; intro t ht hev
            have h2φ := hmapR t ht
            have hrun_ev : ∀ᶠ r in 𝓝 t, (A.join B).run r = B.run (2 * φ r - 1) := by
              filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr; exact hrunR r ⟨hr.1.le, hr.2.le⟩
            have hψ_at : ContinuousAt (fun x : ℝ => ψ ((x + 1) / 2)) (2 * φ t - 1) :=
              (hψc.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith [h2φ.1], by linarith [h2φ.2]⟩)
                Ioo_subset_Icc_self)).comp ((continuous_id.add continuous_const).div_const 2).continuousAt
            have hpre := hψ_at.preimage_mem_nhds (by
              have : ψ (((2 * φ t - 1) + 1) / 2) = t := by
                rw [show ((2 * φ t - 1) + 1) / 2 = φ t by ring]; exact hψφ t ⟨hθ.1.le.trans ht.1.le, ht.2.le⟩
              rw [this]; exact hev.and hrun_ev)
            have hevB : ∀ᶠ x in 𝓝 (2 * φ t - 1), B.run x ∈ s.physicalRay := by
              filter_upwards [hpre, isOpen_Ioo.mem_nhds h2φ] with x ⟨hx1, hx2⟩ hx01
              have hφψx : φ (ψ ((x + 1) / 2)) = (x + 1) / 2 := hφψ _ ⟨by linarith [hx01.1], by linarith [hx01.2]⟩
              rwa [hx2, hφψx, show 2 * ((x + 1) / 2) - 1 = x by ring] at hx1
            exact hBact (2 * φ t - 1) h2φ hevB
          · right; intro t ht
            have h2φ := hmapR t ht
            rw [hrunR t ⟨ht.1.le, ht.2.le⟩]
            obtain ⟨hray, v, hv, hval⟩ := hBconn (2 * φ t - 1) h2φ
            refine ⟨hray, v, hv, fun t' ht' => ?_⟩
            rw [hrunR t' ⟨ht'.1.le, ht'.2.le⟩]
            exact hval (2 * φ t' - 1) (hmapR t' ht')
  -- Prove by induction on `j ≤ n`!
  have hind : ∀ j ≤ n,
      (p.cursor j).past = Curve.const (pt 0) ∨
      ∃ (k_pc : ℕ) (τ : Fin (k_pc + 1) → ℝ), 1 ≤ k_pc ∧ k_pc ≤ j ∧
        StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last k_pc) = 1 ∧
        ∀ i : Fin k_pc,
          ((∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, (p.cursor j).past.run r ∈ s.physicalRay) ∨
           (∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), (p.cursor j).past.run t ∈ s.physicalRay ∧
             ∃ v ≤ 0, ∀ t' ∈ Ioo (τ i.castSucc) (τ i.succ), u.val |(value ((p.cursor j).past.run t')).re| = v)) := by
    intro j
    induction j with
    | zero => intro _; left; simp [Pass.cursor, Cursor.beginPass]
    | succ j ih =>
      intro hj
      have hst : p.cursor (j + 1) = (p.cursor j).step k s := by
        simp [Pass.cursor, Function.iterate_succ_apply', hpk, hps]
      rw [hst]
      by_cases hdj : (p.cursor j).done = true
      · rw [Cursor.step, if_pos hdj]
        rcases ih (Nat.le_of_succ_le hj) with h0 | ⟨k_pc, τ, hk1, hk_le, hτm, hτ0, hτ1, hpc⟩
        · exact Or.inl h0
        · exact Or.inr ⟨k_pc, τ, hk1, hk_le.trans (Nat.le_succ j), hτm, hτ0, hτ1, hpc⟩
      · have hnd : (p.cursor j).done = false := Bool.eq_false_iff.2 hdj
        set c := p.cursor j
        have hgeom := hcg j (Nat.le_of_succ_le hj)
        have hwok := hgeom.word_ok
        have hpc := hgeom.piece
        have hfin_c : c.past.finish = c.chart (pt 0) := by simpa [hnd] using hgeom.finish_eq
        obtain ⟨y_star, α, hy_star, hcont, hmaps, hdiff, hinj, hdom, hpole, h0_eq,
          hopp_ray, hopp_cum, hs_ray, hs_disj, hs_mono, hs_cum, hside_past, hlift, hα0, hh_eq⟩ :=
          hgeom.chart_spec hnd
        rw [Cursor.step, if_neg hdj]
        by_cases hrdy : c.w.ready
        · -- Active step (`c.w.ready`): `B = a.path.map c.chart` has no open real interval!
          rw [if_pos hrdy]
          set a := sampleStage (k, c.w, c.h)
          obtain ⟨hgen, hW, hW0, hasimp, hadisj, hlife_top⟩ := hreg j hj hnd hrdy
          let d := a.path.map c.chart
          have ha_cl : a.path.trace ⊆ closure half := path_in_closure_half hgen
          let pAct : RawCurve := ⟨fun r : unitInterval => c.chart (a.path.run r),
            (hcont.comp_continuous (N17_2Window.continuous_run a.path |>.comp continuous_subtype_val)
              fun r => ha_cl ⟨r, r.2, rfl⟩)⟩
          have hd_raw : d = Curve.ofRaw pAct := by
            dsimp only [d]; unfold Curve.map
            exact N1_2.ofFun_eq_ofRaw (fun _ => rfl)
          have ha_cases : ∀ r ∈ Icc (0 : ℝ) 1,
              a.path.run r = pt 0 ∨ a.path.run r = pole ∨ a.path.run r ∈ half ∨ a.path.run r ∈ s.physicalRay := fun r hr => by
            have hcl := ha_cl ⟨r, hr, rfl⟩
            by_cases hp : a.path.run r = pole
            · exact Or.inr (Or.inl hp)
            · have hv : a.path.run r = pt (value (a.path.run r)) := (N17_2Chart.pt_value hp).symm
              have him : 0 ≤ (value (a.path.run r)).im := by
                by_contra hneg; push_neg at hneg
                have hmem_cl := mem_closure_iff.1 hcl _
                  (isOpen_iff_mem_nhds.2 fun z (hz : z ≠ pole ∧ (value z).im < 0) =>
                    (isOpen_ne.mem_nhds hz.1).and ((Complex.continuous_im.continuousAt.comp
                      (N4_5.continuousAt_value hz.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hz.2)))
                  ⟨hp, hneg⟩
                obtain ⟨w, ⟨_, hwim⟩, ⟨z, hzH, rfl⟩⟩ := hmem_cl
                simp [value] at hwim; linarith [show (0 : ℝ) < z.im from hzH]
              rcases eq_or_lt_of_le him with him0 | himpos
              · have hre : a.path.run r = realPt (value (a.path.run r)).re := by
                  rw [hv]; congr 1; exact Complex.ext rfl (by simp [him0])
                rcases lt_trichotomy (s.sign * (value (a.path.run r)).re) 0 with hneg | hzero | hpos
                · exfalso
                  have hopp : (value (a.path.run r)).re ∈ s.opp.ray := by
                    show 0 < s.opp.sign * (value (a.path.run r)).re; rw [Side.opp_sign, neg_mul]; linarith
                  exact Set.disjoint_left.1 hadisj ⟨r, hr, rfl⟩ ⟨_, hopp, hre.symm⟩
                · left
                  have hre0 : (value (a.path.run r)).re = 0 := by cases s <;> simp only [Side.sign] at hzero <;> linarith
                  rw [hre, hre0]; rfl
                · exact Or.inr (Or.inr (Or.inr ⟨_, hpos, hre.symm⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨_, himpos, hv.symm⟩))
          have hpAct_inj : Function.Injective pAct := fun r₁ r₂ heq => by
            apply Subtype.ext
            apply hasimp r₁.2 r₂.2
            have hpt_H : ∀ z ∈ QuantumZipper.H, c.chart (pt z) = pt (localCoord c.chart z) ∧ localCoord c.chart z ∈ QuantumZipper.H := fun z hz =>
              ⟨(N17_2Chart.pt_value (hgeom.finite_on_cl hnd z (le_of_lt hz))).symm, (hdom ▸ mem_image_of_mem _ hz).1⟩
            have hc_not_H : ∀ z ∈ QuantumZipper.H, c.chart (pt z) ∉ s.physicalRay ∧ c.chart (pt z) ≠ pole := fun z hz => by
              obtain ⟨hpt, hmem⟩ := hpt_H z hz
              exact ⟨fun ⟨x, _, hx⟩ => by
                have := OnePoint.coe_injective (hpt.symm.trans hx.symm)
                rw [this] at hmem; simp [QuantumZipper.H] at hmem, hgeom.finite_on_cl hnd z (le_of_lt hz)⟩
            have hc_ray_ne_0 : ∀ x ∈ s.ray, c.chart (realPt x) ≠ c.chart (pt 0) := fun x hxr he =>
              Set.disjoint_left.1 hs_disj ⟨realPt x, ⟨x, hxr, rfl⟩, rfl⟩
                (he ▸ hfin_c ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
            have hc_H_ne_0 : ∀ z ∈ QuantumZipper.H, c.chart (pt z) ≠ c.chart (pt 0) := fun z hz he => by
              obtain ⟨hpt, hmem⟩ := hpt_H z hz
              have hmem_tr : pt (localCoord c.chart z) ∈ c.past.trace := hpt ▸ he ▸ hfin_c ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
              exact (hdom ▸ mem_image_of_mem _ hz).2 (N7_3Base.mem_fillH_of_mem ⟨hmem, hmem_tr⟩)
            dsimp only [pAct, ContinuousMap.coe_mk] at heq
            rcases ha_cases r₁ r₁.2 with h10 | h1p | ⟨z₁, hz₁, h1H⟩ | ⟨x₁, hx₁, h1R⟩ <;>
            rcases ha_cases r₂ r₂.2 with h20 | h2p | ⟨z₂, hz₂, h2H⟩ | ⟨x₂, hx₂, h2R⟩
            · exact h10.trans h20.symm
            · exfalso; rw [h10, h2p, hpole] at heq; exact hgeom.finite_on_cl hnd 0 (by simp) heq
            · exfalso; rw [h10, h2H] at heq; exact hc_H_ne_0 z₂ hz₂ heq.symm
            · exfalso; rw [h10, h2R] at heq; exact hc_ray_ne_0 x₂ hx₂ heq.symm
            · exfalso; rw [h1p, h20, hpole] at heq; exact hgeom.finite_on_cl hnd 0 (by simp) heq.symm
            · exact h1p.trans h2p.symm
            · exfalso; rw [h1p, h2H, hpole] at heq; exact (hc_not_H z₂ hz₂).2 heq.symm
            · exfalso; rw [h1p, h2R, hpole] at heq; exact hgeom.finite_on_cl hnd (x₂ : ℂ) (by simp) heq.symm
            · exfalso; rw [h1H, h20] at heq; exact hc_H_ne_0 z₁ hz₁ heq
            · exfalso; rw [h1H, h2p, hpole] at heq; exact (hc_not_H z₁ hz₁).2 heq
            · rw [h1H, h2H]; congr 1
              rw [h1H, h2H, (hpt_H z₁ hz₁).1, (hpt_H z₂ hz₂).1] at heq
              exact hinj hz₁ hz₂ (OnePoint.coe_injective heq)
            · exfalso; rw [h1H, h2R] at heq; exact (hc_not_H z₁ hz₁).1 (heq ▸ hs_ray x₂ hx₂)
            · exfalso; rw [h1R, h20] at heq; exact hc_ray_ne_0 x₁ hx₁ heq
            · exfalso; rw [h1R, h2p, hpole] at heq; exact hgeom.finite_on_cl hnd (x₁ : ℂ) (by simp) heq
            · exfalso; rw [h1R, h2H] at heq; exact (hc_not_H z₂ hz₂).1 (heq.symm ▸ hs_ray x₁ hx₁)
            · rw [h1R, h2R]; congr 1
              have h1' : x₁ = s.sign * (s.sign * x₁) := by rw [← mul_assoc, Side.sign_sq, one_mul]
              have h2' : x₂ = s.sign * (s.sign * x₂) := by rw [← mul_assoc, Side.sign_sq, one_mul]
              by_contra hne
              have hne' : s.sign * x₁ ≠ s.sign * x₂ := fun h => hne (by rw [h1', h2', h])
              rw [h1R, h2R] at heq
              rcases lt_or_gt_of_ne hne' with hlt | hgt
              · exact (hs_mono hx₁ hx₂ hlt).ne (by rw [← h1', ← h2', heq])
              · exact (hs_mono hx₂ hx₁ hgt).ne' (by rw [← h1', ← h2', heq])
          have hd_simp : d.Simple := hd_raw ▸ N4_5B.simple_ofRaw hpAct_inj
          have hd_start : d.start = c.chart (pt 0) := by
            rw [hd_raw, N4_3Rep.start_ofRaw]; simp [pAct, N4_3Start.path_start hgen]
          have hdis_tr : c.past.trace ∩ d.trace = {c.past.finish} := by
            ext z; constructor
            · rintro ⟨hz1, hz2⟩
              rw [hd_raw, N4_1.trace_ofRaw] at hz2
              obtain ⟨r, rfl⟩ := hz2
              dsimp only [pAct, ContinuousMap.coe_mk] at hz1 ⊢
              rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
              · exact mem_singleton_iff.2 (by rw [hr0, hfin_c])
              · exact (hgeom.pole_not_mem hnd (by rwa [hrp, hpole] at hz1)).elim
              · exfalso
                have hpt := (N17_2Chart.pt_value (hgeom.finite_on_cl hnd w (le_of_lt hw))).symm
                have hmem := hdom ▸ mem_image_of_mem (localCoord c.chart) hw
                rw [hrH, hpt] at hz1
                exact hmem.2 (N7_3Base.mem_fillH_of_mem ⟨hmem.1, hz1⟩)
              · exfalso; rw [hrR] at hz1; exact Set.disjoint_left.1 hs_disj ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩ hz1
            · rintro rfl
              exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
          -- `d` contains no open interval in `s.physicalRay` (`not_real_interval_of_generated` via `N4_3Rep.Phi pAct` + `N4_3Rep.Phi (PathMeasurable.raw a)`)!
          have hd_no_real : ∀ t ∈ Ioo (0 : ℝ) 1, ¬ ∀ᶠ r in 𝓝 t, d.run r ∈ s.physicalRay := fun t ht hev => by
            obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and (isOpen_Ioo.mem_nhds ht))
            have hLd : 0 < Curve.clock pAct 1 := N4_5B.clock_pos hpAct_inj
            have hPhi_inj : Function.Injective (N4_3Rep.Phi pAct) := fun u₁ u₂ h => hpAct_inj (N4_3Rep.eq_of_Phi_eq pAct hLd h)
            let r₁ := t - δ / 2; let r₂ := t + δ / 2
            have hr1 : r₁ ∈ Ioo (0 : ℝ) 1 := (hball (show dist r₁ t < δ by rw [Real.dist_eq]; simp [r₁]; linarith)).2
            have hr2 : r₂ ∈ Ioo (0 : ℝ) 1 := (hball (show dist r₂ t < δ by rw [Real.dist_eq]; simp [r₂]; linarith)).2
            obtain ⟨u₁, hu₁⟩ := N4_3Rep.Phi_surj pAct hLd ⟨r₁, hr1.1.le, hr1.2.le⟩
            obtain ⟨u₂, hu₂⟩ := N4_3Rep.Phi_surj pAct hLd ⟨r₂, hr2.1.le, hr2.2.le⟩
            have hu12 : u₁ < u₂ := by
              by_contra hle; push_neg at hle
              have := N4_3Rep.Phi_mono pAct hle; rw [hu₁, hu₂] at this
              exact (not_le.2 (show r₁ < r₂ by linarith)) this
            have hu1_pos : 0 < (u₁ : ℝ) := lt_of_le_of_ne u₁.2.1 fun h0 => by
              rw [show u₁ = 0 from Subtype.ext h0.symm, N4_3Rep.Phi_zero _ hLd] at hu₁
              exact hr1.1.ne' (congrArg Subtype.val hu₁).symm
            have hu2_lt1 : (u₂ : ℝ) < 1 := lt_of_le_of_ne u₂.2.2 fun h1 => by
              rw [show u₂ = 1 from Subtype.ext h1, N4_3Rep.Phi_one _ hLd] at hu₂
              exact hr2.2.ne (congrArg Subtype.val hu₂).symm
            have hnot_half : ∀ r ∈ Icc (u₁ : ℝ) (u₂ : ℝ), a.path.run r ∉ half := fun r hr hhalf => by
              let ur : unitInterval := ⟨r, hu1_pos.le.trans hr.1, hr.2.trans hu2_lt1.le⟩
              have hPhi_r : (N4_3Rep.Phi pAct ur : ℝ) ∈ Icc r₁ r₂ :=
                ⟨by rw [← congrArg Subtype.val hu₁]; exact N4_3Rep.Phi_mono pAct hr.1,
                 by rw [← congrArg Subtype.val hu₂]; exact N4_3Rep.Phi_mono pAct hr.2⟩
              have hmem := (hball (show dist (N4_3Rep.Phi pAct ur : ℝ) t < δ by
                rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hPhi_r.1, hPhi_r.2])).1
              have hrun_d : d.run (N4_3Rep.Phi pAct ur : ℝ) = c.chart (a.path.run r) := by
                rw [hd_raw, N61_1.run_of_mem (N4_3Rep.Phi pAct ur).2,
                  N5_2.run_Phi pAct.continuous.continuousOn hLd ur]; rfl
              obtain ⟨z, hz, hzr⟩ := hhalf
              have hmem_dom : localCoord c.chart z ∈ QuantumZipper.H := (hdom ▸ mem_image_of_mem _ hz).1
              have hpt := (N17_2Chart.pt_value (hgeom.finite_on_cl hnd z (le_of_lt hz))).symm
              rw [hrun_d, hzr, hpt] at hmem
              obtain ⟨x, _, hx⟩ := hmem
              have := OnePoint.coe_injective hx.symm; rw [this] at hmem_dom; simp [QuantumZipper.H] at hmem_dom
            have hgood := PathMeasurable.good_of_generated hgen
            have hpath_raw : a.path = Curve.ofRaw (PathMeasurable.raw a) := PathMeasurable.path_eq_raw hgood
            have hLa : 0 < Curve.clock (PathMeasurable.raw a) 1 := by
              refine N5_2.clock_pos_of_ne (PathMeasurable.raw a) (a := 0) (b := 1) fun h01 => zero_ne_one ?_
              refine hasimp unitInterval.zero_mem unitInterval.one_mem ?_
              exact (hpath_raw ▸ N4_3Rep.start_ofRaw _).trans (h01.trans (hpath_raw ▸ N4_3Rep.finish_ofRaw _).symm)
            obtain ⟨v₁, hv₁⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) hLa u₁
            obtain ⟨v₂, hv₂⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) hLa u₂
            have hv12 : v₁ < v₂ := by
              by_contra hle; push_neg at hle
              have := N4_3Rep.Phi_mono (PathMeasurable.raw a) hle; rw [hv₁, hv₂] at this
              exact (not_le.2 hu12) this
            have hv2_lt1 : (v₂ : ℝ) < 1 := lt_of_le_of_ne v₂.2.2 fun h1 => by
              rw [show v₂ = 1 from Subtype.ext h1, N4_3Rep.Phi_one _ hLa] at hv₂
              exact hu2_lt1.ne (congrArg Subtype.val hv₂).symm
            let t₁ : ℝ≥0 := ((v₁ : ℝ) / (1 - (v₁ : ℝ))).toNNReal
            let t₂ : ℝ≥0 := ((v₂ : ℝ) / (1 - (v₂ : ℝ))).toNNReal
            have ht12 : t₁ < t₂ := by
              rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (div_nonneg v₁.2.1 (sub_pos.2 (hv12.trans_lt hv2_lt1)).le),
                Real.coe_toNNReal _ (div_nonneg v₂.2.1 (sub_pos.2 hv2_lt1).le),
                div_lt_div_iff₀ (sub_pos.2 (hv12.trans_lt hv2_lt1)) (sub_pos.2 hv2_lt1)]
              nlinarith [show (v₁ : ℝ) < v₂ from hv12]
            have ht2l : (t₂ : ℝ≥0∞) < a.life := by
              by_contra hge
              have hconst_tail : ∀ v : unitInterval, v₂ ≤ v → PathMeasurable.raw a v = a.endPoint := fun v hv => by
                rw [PathMeasurable.raw_apply, if_pos hgood]
                by_cases hv1' : (v : ℝ) = 1
                · exact (Subtype.ext hv1' : v = 1) ▸ N6_2.fromTime_one a
                · have hvlt : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 hv1'
                  unfold Stage.fromTime; split_ifs with hlt
                  · exfalso
                    have hmono : (v₂ : ℝ) / (1 - (v₂ : ℝ)) ≤ (v : ℝ) / (1 - (v : ℝ)) := by
                      rw [div_le_div_iff₀ (sub_pos.2 hv2_lt1) (sub_pos.2 hvlt)]; nlinarith [show (v₂ : ℝ) ≤ v from hv]
                    exact hge ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hmono)).trans_lt hlt)
                  · rfl
              have hck := N1_1.clock_eq_of_const (PathMeasurable.raw a) (show v₂ ≤ 1 from v₂.2.2)
                (fun v hv _ => (hconst_tail v hv).trans (hconst_tail v₂ le_rfl).symm)
              have hPhi1 : N4_3Rep.Phi (PathMeasurable.raw a) v₂ = 1 := Subtype.ext (by
                rw [N4_3Rep.Phi_coe _ hLa, hck, div_self hLa.ne']; rfl)
              rw [hPhi1] at hv₂; exact hu2_lt1.ne (congrArg Subtype.val hv₂).symm
            obtain ⟨u', hu', hu'_pos⟩ := not_real_interval_of_generated hgen hW hW0 ht12 ht2l
            let vu : unitInterval := ⟨(u' : ℝ) / (1 + (u' : ℝ)), div_nonneg u'.coe_nonneg (by positivity),
              (div_le_one (by positivity)).2 (by linarith)⟩
            have hvu_eq : ((vu : ℝ) / (1 - (vu : ℝ))).toNNReal = u' := by
              have h1 : 1 - (vu : ℝ) = 1 / (1 + (u' : ℝ)) := by dsimp only [vu]; field_simp [show (1 : ℝ) + u' ≠ 0 by positivity]; ring
              rw [h1]; dsimp only [vu]; rw [div_div_eq_mul_div, mul_one_div, div_self (by positivity), Real.toNNReal_coe]
            have hvu1 : v₁ ≤ vu := by
              show (v₁ : ℝ) ≤ (u' : ℝ) / (1 + (u' : ℝ)); rw [le_div_iff₀ (by positivity)]
              have : (v₁ : ℝ) / (1 - (v₁ : ℝ)) ≤ (u' : ℝ) := by
                rw [← Real.coe_toNNReal _ (div_nonneg v₁.2.1 (sub_pos.2 (hv12.trans_lt hv2_lt1)).le)]; exact NNReal.coe_le_coe.2 hu'.1.le
              rw [div_le_iff₀ (sub_pos.2 (hv12.trans_lt hv2_lt1))] at this; nlinarith
            have hvu2 : vu ≤ v₂ := by
              show (u' : ℝ) / (1 + (u' : ℝ)) ≤ (v₂ : ℝ); rw [div_le_iff₀ (by positivity)]
              have : (u' : ℝ) ≤ (v₂ : ℝ) / (1 - (v₂ : ℝ)) := by
                rw [← Real.coe_toNNReal _ (div_nonneg v₂.2.1 (sub_pos.2 hv2_lt1).le)]; exact NNReal.coe_le_coe.2 hu'.2.le
              rw [le_div_iff₀ (sub_pos.2 hv2_lt1)] at this; nlinarith
            have hrun_eq : a.path.run (N4_3Rep.Phi (PathMeasurable.raw a) vu) = pt (a.η u') := by
              rw [hpath_raw, N61_1.run_of_mem (N4_3Rep.Phi (PathMeasurable.raw a) vu).2,
                N5_2.run_Phi (PathMeasurable.raw a).continuous.continuousOn hLa vu, PathMeasurable.raw_apply, if_pos hgood]
              unfold Stage.fromTime; rw [hvu_eq, if_pos ((ENNReal.coe_le_coe.2 hu'.2.le).trans_lt ht2l)]
            exact hnot_half _ ⟨by rw [← congrArg Subtype.val hv₁]; exact N4_3Rep.Phi_mono _ hvu1,
              by rw [← congrArg Subtype.val hv₂]; exact N4_3Rep.Phi_mono _ hvu2⟩ (hrun_eq.symm ▸ ⟨a.η u', hu'_pos, rfl⟩)
          have hpast_eq : (c.activeStep k).past = c.past.join d := by
            unfold Cursor.activeStep; dsimp only; split_ifs <;> rfl
          rw [hpast_eq]
          exact Or.inr (hjoin_1 (ih (Nat.le_of_succ_le hj)) hpc.start_eq (hfin_c.trans hd_start.symm)
            hd_simp (hpc.simple.imp id fun hs => ⟨hs, hdis_tr⟩) (Or.inl hd_no_real))
        · -- Connect step (`¬ c.w.ready`): `B = (alongRay s).map c.chart` or `(linePiece 0 x).map c.chart`!
          rw [if_neg hrdy]
          have hnr_le : c.w.cum s 0 ≤ -2 := by
            by_contra hgt; push_neg at hgt
            exact hrdy ⟨hwok.1, fun d => by
              cases d with
              | left =>
                cases s with
                | left => exact hgt
                | right => exact lt_of_lt_of_le (by unfold avoid; linarith [hk.1]) (hwok.2.2 0 le_rfl)
              | right =>
                cases s with
                | left => exact lt_of_lt_of_le (by unfold avoid; linarith [hk.1]) (hwok.2.2 0 le_rfl)
                | right => exact hgt⟩
          unfold Cursor.connect; dsimp only
          split_ifs with hE
          · -- Terminal connector `d = (alongRay s).map c.chart`
            let d := (alongRay s).map c.chart
            have hcum_const : ∀ r : ℝ, r ∈ s.ray → c.w.cum s |r| = c.w.cum s 0 := fun r hr => by
              unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
              have h0 : ((c.w.atSide s).get i).1 = 0 := by
                by_contra hne
                have hsr : ((c.w.atSide s).get i).1 ∈ s.ray := by
                  cases s
                  · exact lt_of_le_of_ne (hwok.1.1 i) hne
                  · exact lt_of_le_of_ne (hwok.1.2.1 i) (Ne.symm hne)
                have hmem : ((c.w.atSide s).get i).1 ∈ c.w.sites s ∩ s.ray :=
                  ⟨⟨((c.w.atSide s).get i).2, List.get_mem _ i⟩, hsr⟩
                rw [hE] at hmem; exact hmem
              simp [h0, abs_nonneg r]
            have hraw_cl : ∀ v : unitInterval, N7_3Base.rawAlongRay s v ∈ closure half := fun v => by
              dsimp only [N7_3Base.rawAlongRay, ContinuousMap.coe_mk]
              split_ifs; · exact N4_5J.realPt_mem_closure _; · exact N1_1.pole_mem_closure_half
            let pRay : RawCurve := N17_2Chart.comp c.chart (N7_3Base.rawAlongRay s) hcont hraw_cl
            have hd_raw : d = Curve.ofRaw pRay := by
              dsimp only [d]; rw [N7_3Base.alongRay_eq_ofRaw]
              exact N17_2Chart.map_ofRaw isClosed_closure.isCompact hraw_cl hcont
            have hd_start : d.start = c.chart (pt 0) := by
              rw [hd_raw, N4_3Rep.start_ofRaw]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
            have hd_fin : d.finish = pole := by
              rw [hd_raw, N4_3Rep.finish_ofRaw]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
            have hpRay_open : ∀ v : unitInterval, 0 < (v : ℝ) → (v : ℝ) < 1 →
                pRay v = c.chart (realPt (s.sign * (v : ℝ) / (1 - (v : ℝ)))) ∧ s.sign * (v : ℝ) / (1 - (v : ℝ)) ∈ s.ray :=
              fun v hv0 hv1 => ⟨by simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hv1], by
                show 0 < s.sign * (s.sign * (v : ℝ) / (1 - (v : ℝ)))
                rw [mul_div_assoc', ← mul_assoc, Side.sign_sq, one_mul]; exact div_pos hv0 (sub_pos.2 hv1)⟩
            have hpRay_inj : Function.Injective pRay := fun u₁ u₂ heq => by
              by_contra hne
              have hlt_case : ∀ {a b : unitInterval}, a < b → pRay a ≠ pRay b := fun {a b} hlt heq' => by
                rcases eq_or_lt_of_le a.2.1 with ha0 | hapos
                · subst (show a = 0 from Subtype.ext ha0.symm)
                  rcases eq_or_lt_of_le b.2.2 with hb1 | hblt
                  · subst (show b = 1 from Subtype.ext hb1)
                    exact hgeom.finite_on_cl hnd 0 (by simp) (by simpa [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt, hpole] using heq')
                  · obtain ⟨hb_eq, hb_sr⟩ := hpRay_open b hlt hblt
                    have h0 : pRay 0 = c.past.finish := by rw [hfin_c]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
                    exact Set.disjoint_left.1 hs_disj ⟨realPt _, ⟨_, hb_sr, rfl⟩, hb_eq.symm⟩ (heq' ▸ h0 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
                · rcases eq_or_lt_of_le b.2.2 with hb1 | hblt
                  · subst (show b = 1 from Subtype.ext hb1)
                    obtain ⟨ha_eq, ha_sr⟩ := hpRay_open a hapos hlt
                    have hray := hs_ray _ ha_sr
                    rw [← ha_eq, heq', show pRay 1 = pole by simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]] at hray
                    obtain ⟨x, _, hx⟩ := hray; exact OnePoint.coe_ne_infty _ hx
                  · obtain ⟨ha_eq, _⟩ := hpRay_open a hapos (lt_trans hlt hblt)
                    obtain ⟨hb_eq, _⟩ := hpRay_open b (hapos.trans hlt) hblt
                    have hlt_x : (a : ℝ) / (1 - (a : ℝ)) < (b : ℝ) / (1 - (b : ℝ)) := by
                      rw [div_lt_div_iff₀ (sub_pos.2 (lt_trans hlt hblt)) (sub_pos.2 hblt)]; nlinarith [show (a : ℝ) < b from hlt]
                    exact (hs_mono (div_pos hapos (sub_pos.2 (lt_trans hlt hblt))) (div_pos (hapos.trans hlt) (sub_pos.2 hblt)) hlt_x).ne
                      (by rw [← mul_div_assoc, ← mul_div_assoc, ← ha_eq, ← hb_eq, heq'])
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hlt_case hlt heq
              · exact hlt_case hgt heq.symm
            have hd_simp : d.Simple := hd_raw ▸ N4_5B.simple_ofRaw hpRay_inj
            have hd_open_ray : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ v : unitInterval, 0 < (v : ℝ) ∧ (v : ℝ) < 1 ∧
                d.run t ∈ s.physicalRay ∧ c.chart (realPt (s.sign * (v : ℝ) / (1 - (v : ℝ)))) = d.run t := fun t ht => by
              have hmem_tr : d.run t ∈ range pRay := by rw [← N4_1.trace_ofRaw, ← hd_raw]; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
              obtain ⟨v, hv⟩ := hmem_tr
              have hv0 : 0 < (v : ℝ) := lt_of_le_of_ne v.2.1 fun h0 => by
                have hveq : v = 0 := Subtype.ext h0.symm; subst hveq
                have hrun0 : d.run 0 = pRay 0 := by rw [← hd_start]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
                exact ht.1.ne' (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.zero_mem (hv.symm.trans hrun0.symm))
              have hv1 : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 fun h1 => by
                have hveq : v = 1 := Subtype.ext h1; subst hveq
                have hrun1 : d.run 1 = pRay 1 := by rw [← hd_fin]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
                exact ht.2.ne (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.one_mem (hv.symm.trans hrun1.symm))
              obtain ⟨hpeq, hsr⟩ := hpRay_open v hv0 hv1
              exact ⟨v, hv0, hv1, (hv.symm.trans hpeq) ▸ hs_ray _ hsr, hpeq.symm.trans hv⟩
            have hdis_tr : c.past.trace ∩ d.trace = {c.past.finish} := by
              ext z; constructor
              · rintro ⟨hz1, hz2⟩
                rw [hd_raw, N4_1.trace_ofRaw] at hz2; obtain ⟨v, rfl⟩ := hz2
                rcases eq_or_lt_of_le v.2.1 with hv0 | hv0
                · subst (show v = 0 from Subtype.ext hv0.symm)
                  exact mem_singleton_iff.2 (by rw [hfin_c]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt])
                · rcases eq_or_lt_of_le v.2.2 with hv1 | hv1
                  · subst (show v = 1 from Subtype.ext hv1)
                    exact (hgeom.pole_not_mem hnd (by simpa [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole] using hz1)).elim
                  · obtain ⟨hr, hsr⟩ := hpRay_open v hv0 hv1
                    exact (Set.disjoint_left.1 hs_disj ⟨realPt _, ⟨_, hsr, rfl⟩, hr.symm⟩ hz1).elim
              · rintro rfl; exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
            have hval_const : ∀ t ∈ Ioo (0 : ℝ) 1, u.val |(value (d.run t)).re| = c.w.cum s 0 + 2 := fun t ht => by
              obtain ⟨v, hv0, hv1, hray, hr⟩ := hd_open_ray t ht
              have htpos : 0 < (v : ℝ) / (1 - (v : ℝ)) := div_pos hv0 (sub_pos.2 hv1)
              rw [← hr, mul_div_assoc]
              refine wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum htpos.le (lt_add_one _)
                (by obtain ⟨y, _, hy⟩ := hray; rw [← mul_div_assoc, hr, hy]; exact OnePoint.coe_ne_infty y)
                (by
                  obtain ⟨y, hyr, hy⟩ := hray
                  have hv : (value (c.chart (realPt (s.sign * ((v : ℝ) / (1 - (v : ℝ))))))).re = y := by
                    rw [← mul_div_assoc, hr, hy]; simp [realPt, value]
                  rw [hv]; cases s
                  · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
                    rw [abs_of_neg hyn]; simp [Side.sign]
                  · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                    rw [abs_of_pos hyp]; simp [Side.sign])
                (fun r hr' => by
                  have hrpos : 0 < r := htpos.trans hr'.1
                  have hsr' : s.sign * r ∈ s.ray := by show 0 < s.sign * (s.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hrpos
                  have := hcum_const (s.sign * r) hsr'
                  rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hrpos] at this; linarith)
            exact Or.inr (hjoin_1 (ih (Nat.le_of_succ_le hj)) hpc.start_eq (hfin_c.trans hd_start.symm)
              hd_simp (hpc.simple.imp id fun hs => ⟨hs, hdis_tr⟩)
              (Or.inr fun t ht => ⟨(hd_open_ray t ht).choose_spec.2.2.1, c.w.cum s 0 + 2, by linarith, hval_const⟩))
          · -- Finite connector `d = (linePiece 0 x).map c.chart`
            have hEne : (c.w.sites s ∩ s.ray).Nonempty := Set.nonempty_iff_ne_empty.2 hE
            set x := s.sign * sInf (abs '' (c.w.sites s ∩ s.ray))
            have hx_ray : x ∈ s.ray := by
              have hfin : (abs '' (c.w.sites s ∩ s.ray)).Finite := ((N7_3Base.finite_sites _ _).inter_of_left _).image _
              obtain ⟨y, ⟨_, hyr⟩, hy_eq⟩ := hfin.csInf_mem (hEne.image _)
              have hpos : 0 < sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                rw [← hy_eq]; exact abs_pos.2 fun h0 => by rw [h0] at hyr; simp [Side.ray] at hyr
              show 0 < s.sign * (s.sign * sInf (abs '' (c.w.sites s ∩ s.ray)))
              rw [← mul_assoc, Side.sign_sq, one_mul]; exact hpos
            have hx_abs_pos : 0 < |x| := abs_pos.2 fun h0 => by rw [h0] at hx_ray; simp [Side.ray] at hx_ray
            have hx_sign : s.sign * |x| = x := by
              cases s
              · have hxn : x < 0 := by have : 0 < (-1 : ℝ) * x := hx_ray; linarith
                rw [abs_of_neg hxn]; simp [Side.sign]
              · have hxp : 0 < x := by simpa [Side.ray, Side.sign] using hx_ray
                rw [abs_of_pos hxp]; simp [Side.sign]
            let d := (linePiece 0 x).map c.chart
            let pLine : RawCurve := N17_2Chart.comp c.chart (N42_1RecordOperations.rawLine x) hcont (fun _ => N4_5J.realPt_mem_closure _)
            have hd_raw : d = Curve.ofRaw pLine := by
              dsimp only [d]; rw [← N42_1RecordOperations.linePiece_eq x]
              exact N17_2Chart.map_ofRaw isClosed_closure.isCompact (fun _ => N4_5J.realPt_mem_closure _) hcont
            have hd_start : d.start = c.chart (pt 0) := by
              rw [hd_raw, N4_3Rep.start_ofRaw]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
            have hd_fin : d.finish = c.chart (realPt x) := by
              rw [hd_raw, N4_3Rep.finish_ofRaw]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
            have hpLine_inj : Function.Injective pLine := fun u₁ u₂ heq => by
              by_contra hne
              have hlt_case : ∀ {a b : unitInterval}, a < b → pLine a ≠ pLine b := fun {a b} hlt heq' => by
                rcases eq_or_lt_of_le a.2.1 with ha0 | hapos
                · subst (show a = 0 from Subtype.ext ha0.symm)
                  have h0 : pLine 0 = c.past.finish := by rw [hfin_c]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
                  exact Set.disjoint_left.1 hs_disj
                    ⟨realPt ((b : ℝ) * x), ⟨(b : ℝ) * x, by show 0 < s.sign * ((b : ℝ) * x); rw [mul_left_comm]; exact mul_pos hlt hx_ray, rfl⟩, rfl⟩
                    (heq' ▸ h0 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
                · have h1' : (a : ℝ) * x = s.sign * ((a : ℝ) * |x|) := by rw [← hx_sign]; ring
                  have h2' : (b : ℝ) * x = s.sign * ((b : ℝ) * |x|) := by rw [← hx_sign]; ring
                  have hne_re := (hs_mono (mul_pos hapos hx_abs_pos) (mul_pos (hapos.trans hlt) hx_abs_pos)
                    (mul_lt_mul_of_pos_right (show (a : ℝ) < b from hlt) hx_abs_pos)).ne
                  rw [← h1', ← h2'] at hne_re
                  exact hne_re (by simpa [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine] using congrArg (fun z => s.sign * (value z).re) heq')
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hlt_case hlt heq
              · exact hlt_case hgt heq.symm
            have hd_simp : d.Simple := hd_raw ▸ N4_5B.simple_ofRaw hpLine_inj
            have hd_open : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ v : unitInterval, 0 < (v : ℝ) ∧ (v : ℝ) < 1 ∧
                d.run t = c.chart (realPt ((v : ℝ) * x)) ∧ (v : ℝ) * x ∈ s.ray := fun t ht => by
              have hmem_tr : d.run t ∈ range pLine := by rw [← N4_1.trace_ofRaw, ← hd_raw]; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
              obtain ⟨v, hv⟩ := hmem_tr
              have hv0 : 0 < (v : ℝ) := lt_of_le_of_ne v.2.1 fun h0 => by
                subst (show v = 0 from Subtype.ext h0.symm)
                have hrun0 : d.run 0 = pLine 0 := by rw [← hd_start]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
                exact ht.1.ne' (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.zero_mem (hv.symm.trans hrun0.symm))
              have hv1 : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 fun h1 => by
                subst (show v = 1 from Subtype.ext h1)
                have hrun1 : d.run 1 = pLine 1 := by rw [← hd_fin]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
                exact ht.2.ne (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.one_mem (hv.symm.trans hrun1.symm))
              exact ⟨v, hv0, hv1, hv.symm, by show 0 < s.sign * ((v : ℝ) * x); rw [mul_left_comm]; exact mul_pos hv0 hx_ray⟩
            have hdis_tr : c.past.trace ∩ d.trace = {c.past.finish} := by
              ext z; constructor
              · rintro ⟨hz1, hz2⟩
                rw [hd_raw, N4_1.trace_ofRaw] at hz2; obtain ⟨v, rfl⟩ := hz2
                rcases eq_or_lt_of_le v.2.1 with hv0 | hv0
                · subst (show v = 0 from Subtype.ext hv0.symm)
                  exact mem_singleton_iff.2 (by rw [hfin_c]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt])
                · exact (Set.disjoint_left.1 hs_disj
                    ⟨realPt ((v : ℝ) * x), ⟨(v : ℝ) * x, by show 0 < s.sign * ((v : ℝ) * x); rw [mul_left_comm]; exact mul_pos hv0 hx_ray, rfl⟩, rfl⟩ hz1).elim
              · rintro rfl; exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
            have hcum_below : ∀ r ∈ Ioo (0 : ℝ) |x|, c.w.cum s r = c.w.cum s 0 := fun r hr => by
              unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hp0 : ((c.w.atSide s).get i).1 = 0
              · simp [hp0, hr.1.le]
              · have hray : ((c.w.atSide s).get i).1 ∈ s.ray := by
                  cases s
                  · exact lt_of_le_of_ne (hwok.1.1 i) hp0
                  · exact lt_of_le_of_ne (hwok.1.2.1 i) (Ne.symm hp0)
                have hgt : 0 < |((c.w.atSide s).get i).1| := abs_pos.2 hp0
                have hfin : (abs '' (c.w.sites s ∩ s.ray)).Finite := ((N7_3Base.finite_sites _ _).inter_of_left _).image _
                have hx_abs : |x| = sInf (abs '' (c.w.sites s ∩ s.ray)) := by
                  simp only [x, abs_mul, Side.abs_sign, one_mul]
                  exact abs_of_nonneg (Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ abs_nonneg _)
                have hle_x : |x| ≤ |((c.w.atSide s).get i).1| := hx_abs ▸ csInf_le hfin.bddBelow
                  ⟨((c.w.atSide s).get i).1, ⟨⟨((c.w.atSide s).get i).2, List.get_mem _ i⟩, hray⟩, rfl⟩
                simp [not_le.2 (hr.2.trans_le hle_x), not_le.2 hgt]
            have hval_const : ∀ t ∈ Ioo (0 : ℝ) 1, u.val |(value (d.run t)).re| = c.w.cum s 0 + 2 := fun t ht => by
              obtain ⟨v, hv0, hv1, hveq, hvsr⟩ := hd_open t ht
              have htx : (v : ℝ) * x = s.sign * ((v : ℝ) * |x|) := by rw [← hx_sign]; ring
              rw [hveq, htx]
              have hray := hs_ray (s.sign * ((v : ℝ) * |x|)) (by rw [← htx]; exact hvsr)
              refine wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum (mul_pos hv0 hx_abs_pos).le
                (mul_lt_of_lt_one_left hx_abs_pos hv1)
                (by obtain ⟨y, _, hy⟩ := hray; rw [hy]; exact OnePoint.coe_ne_infty y)
                (by
                  obtain ⟨y, hyr, hy⟩ := hray
                  have hv : (value (c.chart (realPt (s.sign * ((v : ℝ) * |x|))))).re = y := by rw [hy]; simp [realPt, value]
                  rw [hv]; cases s
                  · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
                    rw [abs_of_neg hyn]; simp [Side.sign]
                  · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
                    rw [abs_of_pos hyp]; simp [Side.sign])
                (fun r hr => by have := hcum_below r ⟨(mul_pos hv0 hx_abs_pos).trans hr.1, hr.2⟩; linarith)
            exact Or.inr (hjoin_1 (ih (Nat.le_of_succ_le hj)) hpc.start_eq (hfin_c.trans hd_start.symm)
              hd_simp (hpc.simple.imp id fun hs => ⟨hs, hdis_tr⟩)
              (Or.inr fun t ht => by
                obtain ⟨_, _, _, hveq, hvsr⟩ := hd_open t ht
                exact ⟨hveq ▸ hs_ray _ hvsr, c.w.cum s 0 + 2, by linarith, hval_const⟩))
  rcases hind n le_rfl with h0 | ⟨k_pc, τ, _, hk_le, hτm, hτ0, hτ1, hpc⟩
  · exfalso
    have hfin := (hcg n le_rfl).finish_eq
    rw [if_pos hdone, h0] at hfin
    exact OnePoint.coe_ne_infty 0 hfin
  · exact ⟨k_pc, τ, hk_le, hτm, hτ0, hτ1, hpc⟩

/-- Borel measurability of the finite-trace ball-hitting event `{c | (c.finiteTrace ∩ ball x r).Nonempty}`. -/
theorem measurableSet_hit_ball (x : ℂ) (r : ℝ) :
    MeasurableSet {c : Curve | (c.finiteTrace ∩ Metric.ball x r).Nonempty} := by
  have heq : {c : Curve | (c.finiteTrace ∩ Metric.ball x r).Nonempty} =
      ⋃ q : ℚ, {c : Curve | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ c.run (q : ℝ) ∈ pt '' Metric.ball x r} := by
    ext c; simp only [mem_setOf_eq, mem_iUnion]
    have hid := hit_ball_iff_rat (c := c) (f := id) (x := x) (v := r)
      (by intro _ _; exact mem_univ _) continuousOn_id
    simpa [N7_3Base.curve_map_id] using hid
  rw [heq]
  refine MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
  exact (measurable_run_at (q : ℝ)) (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).measurableSet

/-- **Two-Pass Shield Crossing Bound**: for a fixed middle curve `M` (`Middle M`), side `s`,
valid bounded wall `u` (`u.bounded n B`), and point `x : ℝ` on the OPPOSITE ray (`s.sign * x < 0`),
the shield `S_s = D_s.rev` drawn from `shieldLaw k s u M` hits `ball (x : ℂ) (h ^ (2/3) * |x|)`
with probability at most `(2 * n + 3) * K₀ * (2 * h ^ (1/3)) ^ c₀`! -/
theorem shield_crossing_bound {k : ℝ} (hk : ordinary k) (s : Side) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    {K₀ c₀ : ℝ} (hK₀ : 0 < K₀) (hc₀ : 0 < c₀)
    (hstrip : ∀ (w : Word) (s_in : Side), w.ready →
      (∀ z, 0 ≤ z → avoid k ≤ w.cum s_in z) →
      (∀ z, 0 ≤ z → w.cum s_in.opp z ≤ B) →
      ∀ (U : Window) (f : SphereMap), OpenStripMap f U →
      ∀ (x : ℂ) (v r : ℝ), x ∉ points U → 0 < v → 0 < r → v < r / 4 →
      Disjoint (pt '' Metric.ball x r) (f '' closure s_in.opp.physicalRay) →
      (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤
        K₀ * (v / r) ^ c₀)
    {u : Wall} (hu : u.valid) (hub : u.bounded n B)
    {M : Curve} (hM : Middle M)
    {x : ℝ} (hx_opp : s.sign * x < 0)
    {h : ℝ} (hh0 : 0 < h) (hh_small : h < (1 / 16 : ℝ) ^ (3 : ℕ)) :
    (shieldLaw k s u M) {c | (c.finiteTrace ∩ Metric.ball (x : ℂ) (h ^ ((2 : ℝ) / 3) * |x|)).Nonempty} ≤
      ENNReal.ofReal (((2 * (n : ℝ) + 3) * K₀) * (2 * h ^ ((1 : ℝ) / 3)) ^ c₀) := by
  have hx0 : x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hx_opp; exact lt_irrefl _ hx_opp
  have hR : 0 < |x| := abs_pos.2 hx0
  set ρ : ℝ := h ^ ((1 : ℝ) / 3)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hh0 _
  have hρ_lt : ρ < 1 / 16 := by
    have h1 : (1 / 16 : ℝ) = ((1 / 16 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h1]; exact Real.rpow_lt_rpow hh0.le hh_small (by norm_num)
  have hρ_sq : h ^ ((2 : ℝ) / 3) = ρ * ρ := by
    dsimp only [ρ]; rw [← Real.rpow_add hh0]; norm_num
  set r₁ : ℝ := |x| / 2
  set v₁ : ℝ := ρ * |x|
  set v₂ : ℝ := ρ * ρ * |x|
  have hr₁ : 0 < r₁ := half_pos hR
  have hv₁ : 0 < v₁ := mul_pos hρ_pos hR
  have hv₂ : 0 < v₂ := mul_pos (mul_pos hρ_pos hρ_pos) hR
  have hv1_lt : v₁ < r₁ / 4 := by dsimp only [v₁, r₁]; nlinarith
  have hv2_lt : v₂ < v₁ / 4 := by dsimp only [v₂, v₁]; nlinarith
  -- Fixed pocket `p_s := incident M s.sign` and transformed wall `u_s := u.inSide p_s`!
  set p_s : Pocket := incident M s.sign
  set u_s : Wall := u.inSide p_s
  have hM_disj : Disjoint M.trace s.physicalRay := by
    rw [Set.disjoint_left]; rintro z ⟨t, ht, rfl⟩ ⟨y, hyr, hy⟩
    have hy0 : y ≠ 0 := by rintro rfl; simp [Side.ray] at hyr
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hy0 (Complex.ofReal_injective (OnePoint.coe_injective (hM.1.1.symm.trans hy))).symm
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact OnePoint.coe_ne_infty _ (hM.1.2.1.symm.trans hy).symm
      · obtain ⟨w, hw, hwy⟩ := hM.2.2 ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hw' : w = (y : ℂ) := OnePoint.coe_injective (hwy.trans hy)
        rw [hw'] at hw; simp [QuantumZipper.H] at hw
  have hfp := N7_3Pocket.full_ray_pocket hM.2.1 hM.1 hM_disj
  have hps_of : p_s.ofChord M := hfp.2.2
  have hu_s_v : u_s.valid := N7_3.valid_inSide_of_middle hu hM
  -- `u_s.bounded n B`: `u.inSide p_s` preserves `steps.length` and every `u_s.val r` equals `u.val r'` for some `r' ≥ 0`!
  have hu_s_bd : u_s.bounded n B := by
    refine ⟨by simpa [u_s, Wall.inSide] using hub.1, fun r hr => ?_⟩
    obtain ⟨hHpos, hHmono, hHbij⟩ := N7_3Pocket.full_ray_realInv_props hM.2.1 hM.1 hM_disj
    have hside : p_s.side = s := hfp.2.1
    have habs_eq : ∀ y > 0, |p_s.realInv (s.sign * y)| = s.sign * p_s.realInv (s.sign * y) := fun y hy => by
      have hp := hHpos y hy
      cases s
      · simp only [Side.sign, neg_one_mul] at hp ⊢; exact abs_of_neg (by linarith)
      · simp only [Side.sign, one_mul] at hp ⊢; exact abs_of_pos hp
    -- Find `r' ≥ 0` so that `u_s.pos i ≤ r ↔ u.pos i ≤ r'` for all `i`!
    rcases hr.eq_or_lt with rfl | hrpos
    · have h0 : u_s.val 0 = u.val 0 := by
        rw [Wall.val_of_lt_pos fun i => hu_s_v.2 i, Wall.val_of_lt_pos fun i => hu.2 i]; rfl
      rw [h0]; exact hub.2 0 le_rfl
    · -- Since `y ↦ |p_s.realInv (s.sign * y)|` is a strictly increasing bijection `(0, ∞) → (0, ∞)`!
      -- Wait: `r' := s.sign * p_s.atReal (s.sign * r) > 0` satisfies `|p_s.realInv (s.sign * y)| ≤ r ↔ y ≤ r'`!
      -- Even simpler: compare `u_s.val r` directly to `u.val r'` where `r'` is `0` if `r < u_s.pos 0` else `u.pos i_max`!
      let S : Finset u_s.Idx := Finset.univ.filter fun i => u_s.pos i ≤ r
      by_cases hS : S.Nonempty
      · obtain ⟨i₀, hi₀S, hi₀max⟩ := Finset.exists_max_image S (fun i => i.1) hS
        have hi₀_le : u_s.pos i₀ ≤ r := (Finset.mem_filter.1 hi₀S).2
        let j₀ : u.Idx := ⟨i₀.1, by simpa [u_s, Wall.inSide] using i₀.2⟩
        have hval_eq : u_s.val r = u.val (u.pos j₀) := by
          unfold Wall.val; dsimp only [u_s, Wall.inSide]
          congr 1
          refine (Finset.sum_equiv (Equiv.cast (by simp [Wall.Idx])) (fun _ => by simp) fun i _ => ?_)
          have hdiff : u_s.diff i = u.diff ⟨i.1, by simpa [u_s, Wall.inSide] using i.2⟩ := by
            simp [Wall.diff, u_s, Wall.inSide, List.get_eq_getElem]
          have hiff : u_s.pos i ≤ r ↔ u.pos ⟨i.1, by simpa [u_s, Wall.inSide] using i.2⟩ ≤ u.pos j₀ := by
            constructor
            · intro hle
              have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩
              have hile : i.1 ≤ i₀.1 := hi₀max i hiS
              exact hu.1.monotone (show (⟨i.1, _⟩ : u.Idx) ≤ j₀ from hile)
            · intro hle
              have hile : i ≤ i₀ := by
                by_contra hgt; push_neg at hgt
                exact not_lt.2 hle (hu.1 (show j₀ < ⟨i.1, _⟩ from hgt))
              exact (hu_s_v.1.monotone hile).trans hi₀_le
          simpa [hdiff, hiff]
        rw [hval_eq]; exact hub.2 (u.pos j₀) (hu.2 j₀).le
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        have hval_eq : u_s.val r = u.val 0 := by
          have h1 : ∀ i : u_s.Idx, r < u_s.pos i := fun i => lt_of_not_ge fun hle => by
            have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩
            rw [hS] at this; exact this
          rw [Wall.val_of_lt_pos h1, Wall.val_of_lt_pos fun i => hu.2 i]; rfl
        rw [hval_eq]; exact hub.2 0 le_rfl
  set P : Measure HField := (passWord k s u_s).field k
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_word_field hk.1 (passWord_ok hk s hu_s_v).1
  set A : HField → Pass := upPass k s u_s
  -- `shieldLaw k s u M = P.map (fun h => ((A h).downArc.map p_s.chart).rev)`!
  have htrace_cl_m : MeasurableSet {c : Curve | c.trace ⊆ closure half} := by
    have heq' : {c : Curve | c.trace ⊆ closure half} =
        ⋂ q : ℚ, {c : Curve | ¬ (0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1)} ∪ {c : Curve | c.run (q : ℝ) ∈ closure half} := by
      ext c; simp only [mem_setOf_eq, mem_iInter, mem_union, imp_iff_not_or.symm]
      constructor
      · intro h q hq; exact h ⟨q, hq, rfl⟩
      · rintro h _ ⟨t, ht, rfl⟩
        have hsub : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
        have hcl_q : t ∈ closure ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}) := by
          rw [Metric.mem_closure_iff]; intro ε hε
          have hlo : max 0 (t - ε / 2) < min 1 (t + ε / 2) :=
            lt_min (max_lt zero_lt_one (by linarith [ht.2])) (max_lt (by linarith [ht.1]) (by linarith))
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
          refine ⟨(q : ℝ), ⟨q, ⟨le_trans (le_max_left _ _) hq1.le, le_trans hq2.le (min_le_left _ _)⟩, rfl⟩, ?_⟩
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [min_le_right 1 (t + ε / 2)], by linarith [le_max_right 0 (t - ε / 2)]⟩
        have hmaps : MapsTo c.run ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}) (closure half) := by
          rintro _ ⟨q, hq, rfl⟩; exact h q hq
        exact (isClosed_closure.closure_subset_iff.2 (image_subset_iff.2 hmaps))
          (image_closure_subset_closure_image (N17_2Window.continuous_run c) ⟨t, hcl_q, rfl⟩)
    rw [heq']
    exact MeasurableSet.iInter fun q => (MeasurableSet.const _).union
      ((measurable_run_at (q : ℝ)) isClosed_closure.measurableSet)
  -- Helper: `p_s.dom` lies in `H`, so `OpenStripMap p_s.chart p_s.dom`!
  have hp_subH : points p_s.dom ⊆ QuantumZipper.H := fun z hz => by
    obtain ⟨z₀, -, hz₀⟩ := hps_of.2.2.2.1
    exact (connectedComponentIn_subset _ _ (hz₀ ▸ hz)).1
  have hp_osm : OpenStripMap p_s.chart p_s.dom := openStripMap_of_stripChart hp_subH hps_of.2.2.2.2.1
  have hx_not_p : (x : ℂ) ∉ points p_s.dom := fun hm => by
    have hH : (x : ℂ) ∈ QuantumZipper.H := hp_subH hm
    simp [QuantumZipper.H] at hH
  -- `p_s.chart '' closure s.physicalRay ⊆ closure s.physicalRay`, disjoint from `pt '' ball x r₁` since `s.sign * x < 0`!
  have hp_bank_disj : Disjoint (pt '' Metric.ball (x : ℂ) r₁) (p_s.chart '' closure s.physicalRay) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, hfz⟩
    have himg_cl : p_s.chart z ∈ closure s.physicalRay := by
      have hmaps_ray : MapsTo p_s.chart s.physicalRay (closure s.physicalRay) := fun y hy => by
        have hmem : p_s.chart y ∈ bank p_s.chart p_s.side := by rw [hfp.2.1]; exact ⟨y, hy, rfl⟩
        exact subset_closure (by rwa [hps_of.2.2.2.2.2.2.2.1, hfp.2.2.2.2.2.2.1] at hmem)
      exact (isClosed_closure.closure_subset_iff.2 (image_subset_iff.2 hmaps_ray))
        (image_closure_subset_closure_image_of_continuousOn hps_of.2.2.2.2.1.1.1.2
          (closure_minimal (fun _ ⟨y, _, rfl⟩ => N4_5J.realPt_mem_closure y) isClosed_closure) ⟨z, hz, rfl⟩)
    have hdist_ge : |x| ≤ dist w (x : ℂ) := by
      have hge_ray : ∀ q ∈ s.physicalRay, q ∈ (pt '' {z : ℂ | dist z (x : ℂ) ≥ |x|}) ∪ {pole} := by
        rintro _ ⟨y, hy, rfl⟩; left; refine ⟨(y : ℂ), ?_, rfl⟩
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        cases s
        · have hy' : y < 0 := by have : 0 < (-1 : ℝ) * y := hy; linarith
          have hx' : 0 < x := by have : (-1 : ℝ) * x < 0 := hx_opp; linarith
          rw [abs_of_neg (by linarith), abs_of_pos hx']; linarith
        · have hy' : 0 < y := by simpa [Side.ray, Side.sign] using hy
          have hx' : x < 0 := by simpa [Side.sign] using hx_opp
          rw [abs_of_pos (by linarith), abs_of_neg hx']; linarith
      have hcl_set : IsClosed ((pt '' {z : ℂ | dist z (x : ℂ) ≥ |x|}) ∪ {pole}) := by
        rw [← isOpen_compl_iff]
        have hce : ((pt '' {z : ℂ | dist z (x : ℂ) ≥ |x|}) ∪ {pole})ᶜ = pt '' Metric.ball (x : ℂ) |x| := by
          ext q; cases q with
          | infty => simp [pole]
          | coe z => simp [pt, pole, Metric.mem_ball, not_le]
        rw [hce]; exact OnePoint.isOpenMap_coe _ Metric.isOpen_ball
      have hmem := closure_minimal hge_ray hcl_set (hfz ▸ himg_cl)
      rcases hmem with ⟨z', hz', hzw⟩ | hpole
      · exact (OnePoint.coe_injective hzw) ▸ hz'
      · exact (OnePoint.coe_ne_infty w hpole).elim
    have hw_lt : dist w (x : ℂ) < |x| / 2 := hw
    linarith
  -- Step 1: Upward pass `A` hits `ball x v₁` with probability `≤ (n + 1) * K₀ * (v₁ / r₁) ^ c₀`!
  have hinit_up : Given P (fun _ : HField => ()) (fun h => (A h).field) (fun _ => P) :=
    ⟨aemeasurable_const, aemeasurable_id, aemeasurable_const, Eventually.of_forall fun _ => inferInstance,
      fun A' B' _ _ => by
        by_cases h0 : () ∈ A'
        · simp [h0, show (fun _ : HField => ()) ⁻¹' A' = univ by ext; simp [h0]]
        · simp [h0, show (fun _ : HField => ()) ⁻¹' A' = ∅ by ext; simp [h0]]⟩
  let F_p : C(N42_1ChartRead.K, Sph) := ⟨fun z => p_s.chart z, hps_of.2.2.2.2.1.1.1.2.restrict⟩
  have hStep1 : P {h | (((A h).arc.map p_s.chart).finiteTrace ∩ Metric.ball (x : ℂ) v₁).Nonempty} ≤
      ENNReal.ofReal (((n : ℝ) + 1) * K₀ * (v₁ / r₁) ^ c₀) := by
    have h1 := pass_crossing_bound hk s n hB hK₀ hc₀ hstrip
      (prior := fun _ : HField => ()) (u_of := fun _ => u_s) measurable_const A
      (fun _ => rfl) (fun _ => rfl) (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => ⟨hu_s_v, hu_s_bd⟩) hinit_up
      (f_of := fun _ => p_s.chart) (U_of := fun _ => p_s.dom)
      (f_code := fun _ => F_p) measurable_const (Eventually.of_forall fun _ _ => rfl)
      (G_p := univ) MeasurableSet.univ hv₁ hr₁ hv1_lt
      (fun _ _ => ⟨hp_osm, hx_not_p, hp_bank_disj⟩)
    simpa using h1
  -- Step 2: Downward pass `A.down` on event `{U_arc misses ball x v₁}` hits `ball x v₂` with probability `≤ (n + 2) * K₀ * (v₂ / v₁) ^ c₀`!
  obtain ⟨hgood_up, _, hfresh_up⟩ := one_pass_good_and_fresh hk s
    (u_of := fun _ : Unit => u_s) measurable_const A (fun _ => rfl) (fun _ => rfl)
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => hu_s_v) hinit_up
  have hend_up : AEMeasurable (fun h => (A h).endHistory) P :=
    (measurable_fst.comp measurable_snd).comp_aemeasurable hfresh_up.2.1
  have hinit_dn : Given P (fun h => (A h).endHistory) (fun h => (A h).down.field)
      (fun hist => (passWord k s.opp (remCode s u_s hist).flip).field k) :=
    given_map_deterministic hfresh_up.2 (measurable_fst.comp measurable_snd)
      ((N7_3Base.measurable_turnedField hk.1 s).comp measurable_snd)
      (N7_3Base.aemeasurable_turned_word_field hk s (remCode s u_s))
      (ae_map_of_ae hend_up (hgood_up.mono fun h hg => by
        rw [N7_3Geometry.remCode_eq_remaining rfl rfl hg]
        exact isProbabilityMeasure_word_field hk.1 (passWord_ok hk s.opp (N7_2Algebra.Wall.valid_flip hg.2.2.2.2.2.2.1.1)).1))
      (ae_map_of_ae hfresh_up.2.1 (hgood_up.mono fun h hg => by
        rw [N7_3Geometry.remCode_eq_remaining rfl rfl hg]
        exact (hasLawOn_turnedField hk.1 s hg.2.2.2.2.2.2.1.1).2))
  -- A.s. `(remCode s u_s (A h).endHistory).flip.bounded (n + 1) B` via `pass_piece_count_le` + `remaining_flip_bounded_of_pieces`!
  have hrem_bd : ∀ᵐ h ∂P, ((remCode s u_s (A h).endHistory).flip).valid ∧
      ((remCode s u_s (A h).endHistory).flip).bounded (n + 1) B := by
    have hstep_all : ∀ j ≤ n + 1,
        (∀ᵐ h ∂P, CursorGeom k s u_s h ((A h).cursor j)) ∧
        (∀ᵐ h ∂P, ((A h).cursor j).done = false → sepSiteCount s ((A h).cursor j).w + j ≤ u_s.steps.length) ∧
        (∀ᵐ h ∂P, let st := (stepCode k s)^[j] ((idCode, passWord k s u_s, false, .const (pt 0)), h)
          recordCode st.1 = ((A h).cursor j).record ∧ st.1.2.1 = ((A h).cursor j).w ∧
          st.1.2.2.1 = ((A h).cursor j).done ∧ st.1.2.2.2 = ((A h).cursor j).past ∧ st.2 = ((A h).cursor j).h ∧
          (((A h).cursor j).done = false → ∀ z : N42_1ChartRead.K, st.1.1 z = ((A h).cursor j).chart z)) := by
      intro j _
      induction j with
      | zero =>
        refine ⟨Eventually.of_forall fun h => by
          simpa [Pass.cursor, A, upPass] using cursorGeom_beginPass hk s hu_s_v h,
          Eventually.of_forall fun _ _ => by simpa [Pass.cursor, Cursor.beginPass, A, upPass] using sepSiteCount_passWord_le s hu_s_v,
          Eventually.of_forall fun h => by
            simp only [Pass.cursor, Function.iterate_zero, id_eq, Cursor.beginPass, Cursor.record,
              recordCode, idCode, A, upPass]
            refine ⟨?_, rfl, rfl, rfl, rfl, fun _ z => rfl⟩; ext <;> simp [N42_1ChartRead.K]⟩
      | succ j ih =>
        obtain ⟨hcg_j, hcnt_j, hcode_j⟩ := ih
        have hcode_ae : AEMeasurable (fun h : HField =>
            (stepCode k s)^[j] ((idCode, passWord k s u_s, false, .const (pt 0)), h)) P :=
          ((measurable_stepCode k s).iterate j).comp (measurable_const.prodMk measurable_id) |>.aemeasurable
        have hdone_ae : AEMeasurable (fun h => ((A h).cursor j).done) P :=
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp_aemeasurable hcode_ae
            |>.congr (hcode_j.mono fun h hc => hc.2.2.1)
        have hnext := ae_step_geom_and_count hk s A (fun _ => rfl) (fun _ => rfl) j (hfresh_up.1 j) hcg_j hcnt_j hdone_ae
        refine ⟨hnext.mono fun _ h => h.1, hnext.mono fun _ h => h.2.1, ?_⟩
        filter_upwards [hcg_j, hcode_j, hnext] with h hcg hcode ⟨_, _, hreg⟩
        have hstep_eq : (A h).cursor (j + 1) = ((A h).cursor j).step k s := by
          simp [Pass.cursor, Function.iterate_succ_apply', A, upPass]
        rw [Function.iterate_succ_apply', hstep_eq]
        exact stepCode_matches_cursor hk hcg hcode.1 hcode.2.1 hcode.2.2.1 hcode.2.2.2.1 hcode.2.2.2.2.1
          hcode.2.2.2.2.2 hreg
    have hcg_all : ∀ᵐ h ∂P, ∀ j ≤ n + 1, CursorGeom k s u_s h ((A h).cursor j) :=
      ae_all_iff.2 fun j => by by_cases hj : j ≤ n + 1; · exact (hstep_all j hj).1.mono fun _ hg _ => hg; · exact Eventually.of_forall fun _ h => (hj h).elim
    have hreg_all : ∀ᵐ h ∂P, ∀ j < n + 1, ((A h).cursor j).done = false → ((A h).cursor j).w.ready →
        let a := sampleStage (k, ((A h).cursor j).w, ((A h).cursor j).h)
        a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
        Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole) := by
      refine ae_all_iff.2 fun j => ?_
      by_cases hj : j < n + 1
      · obtain ⟨hcg_j, hcnt_j, hcode_j⟩ := hstep_all j hj.le
        have hcode_ae : AEMeasurable (fun h : HField =>
            (stepCode k s)^[j] ((idCode, passWord k s u_s, false, .const (pt 0)), h)) P :=
          ((measurable_stepCode k s).iterate j).comp (measurable_const.prodMk measurable_id) |>.aemeasurable
        have hdone_ae : AEMeasurable (fun h => ((A h).cursor j).done) P :=
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp_aemeasurable hcode_ae
            |>.congr (hcode_j.mono fun h hc => hc.2.2.1)
        exact (ae_step_geom_and_count hk s A (fun _ => rfl) (fun _ => rfl) j (hfresh_up.1 j) hcg_j hcnt_j hdone_ae).mono
          fun h hnext _ hnd hrdy => by
            have hr := hnext.2.2 hnd hrdy
            exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1⟩
      · exact Eventually.of_forall fun _ h => (hj h).elim
    filter_upwards [hgood_up, hcg_all, hreg_all, (hstep_all (n + 1) le_rfl).2.1] with h hgu hcg hreg hcnt
    rw [N7_3Geometry.remCode_eq_remaining rfl rfl hgu]
    have hdone_n1 : ((A h).cursor (n + 1)).done = true := by
      by_contra hne
      have hf : ((A h).cursor (n + 1)).done = false := Bool.eq_false_iff.2 hne
      have hle := hcnt hf; have hlen := hu_s_bd.1; omega
    have harc_eq : (A h).arc = ((A h).cursor (n + 1)).past := by
      have hlen_le : (A h).length ≤ n + 1 := Nat.sInf_le hdone_n1
      have hconst : ∀ m ≥ (A h).length, (A h).cursor m = (A h).cursor (A h).length := fun m hm => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        induction d with
        | zero => simp
        | succ d ih =>
          rw [show (A h).length + (d + 1) = ((A h).length + d) + 1 by omega]
          have hst : (A h).cursor (((A h).length + d) + 1) = ((A h).cursor ((A h).length + d)).step k s := by
            simp [Pass.cursor, Function.iterate_succ_apply', A, upPass]
          rw [hst, ih, Cursor.step, if_pos (Nat.sInf_mem hgu.1)]
      exact congrArg Cursor.past (hconst (n + 1) hlen_le).symm
    have hpc := pass_piece_count_le hk (p := A h) rfl rfl rfl rfl hcg hreg hdone_n1
    rw [← harc_eq] at hpc
    exact ⟨N7_2Algebra.Wall.valid_flip hgu.2.2.2.2.2.2.1.1,
      (remaining_flip_bounded_of_pieces hB hgu hu_s_bd hpc).2⟩
  -- Build `f_dn`, `U_dn`, `f_dn_code`, and `G_dn` cleanly!
  let exCode : C(N42_1ChartRead.K, Sph) :=
    ⟨fun z => exchange z, N17_2Rev.continuous_exchange.continuousOn.restrict⟩
  let f_dn_code : (ℕ → Curve × Word × Bool × (Sph → Sph)) → C(N42_1ChartRead.K, Sph) := fun hist =>
    N42_1RecordOperations.compCode (F_p,
      N42_1RecordOperations.compCode (N7_3Pocket.wallChartAt s.opp s.opp.sign (arcOf hist), exCode))
  have hf_dn_code_m : Measurable f_dn_code :=
    N42_1RecordOperations.measurable_compCode.comp (measurable_const.prodMk
      (N42_1RecordOperations.measurable_compCode.comp
        (((N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp measurable_arcOf).prodMk measurable_const)))
  let isGoodArcBase (c : Curve) : Prop :=
    halfChord c ∧ c.Simple ∧ Disjoint c.trace s.opp.physicalRay ∧ c.trace ⊆ closure half
  have hex_osm : OpenStripMap exchange ⟨QuantumZipper.H, QuantumZipper.isOpen_H⟩ := by
    refine ⟨subset_rfl, N17_2Rev.continuous_exchange.continuousOn, ?_, ?_⟩
    · intro z hz
      have hne : z ≠ 0 := fun h0 => by rw [h0] at hz; simp [QuantumZipper.H] at hz
      simp [localCoord, exchange, hne]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · have hd : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹) QuantumZipper.H := fun z hz =>
          ((differentiableAt_inv (show z ≠ 0 from fun h0 => by rw [h0] at hz; simp [QuantumZipper.H] at hz)).neg).differentiableWithinAt
        exact hd.congr fun z hz => by
          have hne : z ≠ 0 := fun h0 => by rw [h0] at hz; simp [QuantumZipper.H] at hz
          simp [localCoord, exchange, hne]
      · intro z hz
        have hne : z ≠ 0 := fun h0 => by rw [h0] at hz; simp [QuantumZipper.H] at hz
        have him : 0 < (-z⁻¹).im := by
          rw [Complex.neg_im, Complex.inv_im, neg_neg]; exact div_pos hz (Complex.normSq_pos.2 hne)
        simpa [localCoord, exchange, hne] using him
      · intro z₁ hz₁ z₂ hz₂ heq
        have h1 : z₁ ≠ 0 := fun h0 => by rw [h0] at hz₁; simp [QuantumZipper.H] at hz₁
        have h2 : z₂ ≠ 0 := fun h0 => by rw [h0] at hz₂; simp [QuantumZipper.H] at hz₂
        simp only [localCoord, exchange, h1, h2, ↓reduceIte, value, pt] at heq
        exact inv_injective (neg_injective heq)
      · intro w hw
        have hne : w ≠ 0 := fun h0 => by rw [h0] at hw; simp [QuantumZipper.H] at hw
        refine ⟨-w⁻¹, ?_, ?_⟩
        · show 0 < (-w⁻¹).im; rw [Complex.neg_im, Complex.inv_im, neg_neg]
          exact div_pos hw (Complex.normSq_pos.2 hne)
        · have hne' : -w⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hne)
          simp [localCoord, exchange, hne']
  have hex_cl : MapsTo exchange (closure half) (closure half) := fun _ hz => N7_3Pocket.exchange_mem_closure_half hz
  have hcomp_ex_p : ∃ W : Window, points W ⊆ points p_s.dom ∧ OpenStripMap (p_s.chart ∘ exchange) W := by
    obtain ⟨W, _, hWU, hW_osm⟩ := openStripMap_comp hp_osm hex_osm hex_cl
    exact ⟨W, hWU, hW_osm⟩
  have hdn_osm_of : ∀ c : Curve, isGoodArcBase c →
      ∃ W : Window, points W ⊆ points p_s.dom ∧
        OpenStripMap (p_s.chart ∘ (incident c s.opp.sign).chart ∘ exchange) W ∧
        (p_s.chart ∘ (incident c s.opp.sign).chart ∘ exchange) '' closure s.opp.physicalRay ⊆ (c.map p_s.chart).trace := fun c hc => by
    have hfp_c := N7_3Pocket.full_ray_pocket hc.2.1 hc.1 hc.2.2.1
    have hret_of := hfp_c.2.2
    have hret_subH : points (incident c s.opp.sign).dom ⊆ QuantumZipper.H := fun z hz => by
      obtain ⟨z₀, -, hz₀⟩ := hret_of.2.2.2.1
      exact (connectedComponentIn_subset _ _ (hz₀ ▸ hz)).1
    have hret_osm := openStripMap_of_stripChart hret_subH hret_of.2.2.2.2.1
    obtain ⟨W₁, _, _, hW₁_osm⟩ := openStripMap_comp hret_osm hex_osm hex_cl
    have hret_ex_cl : MapsTo ((incident c s.opp.sign).chart ∘ exchange) (closure half) (closure half) := fun _ hz => by
      have hcl := N7_3Pocket.chart_mem_closure hret_of.2.2.2.2.1 (hex_cl hz)
      exact closure_mono (fun _ ⟨w, hw, rfl⟩ => ⟨w, hret_subH hw, rfl⟩) hcl
    obtain ⟨W₂, _, hW₂_sub, hW₂_osm⟩ := openStripMap_comp hp_osm hW₁_osm hret_ex_cl
    have hbank_sub : (p_s.chart ∘ (incident c s.opp.sign).chart ∘ exchange) '' closure s.opp.physicalRay ⊆
        (c.map p_s.chart).trace := by
      have htr_map : (c.map p_s.chart).trace = p_s.chart '' c.trace :=
        N7_3Base.curve_trace_map isClosed_closure.isCompact hps_of.2.2.2.2.1.1.1.2 hc.2.2.2
      rw [htr_map]
      have hcl_tr : IsClosed (p_s.chart '' c.trace) :=
        ((isCompact_Icc.image_of_continuousOn (N17_2Window.continuous_run c).continuousOn).image_of_continuousOn
          (hps_of.2.2.2.2.1.1.1.2.mono hc.2.2.2)).isClosed
      have hmaps_ray : MapsTo (p_s.chart ∘ (incident c s.opp.sign).chart ∘ exchange) s.opp.physicalRay (p_s.chart '' c.trace) := by
        rintro _ ⟨y, hy, rfl⟩
        have hex_y : exchange (realPt y) ∈ s.physicalRay := by
          have hy0 : y ≠ 0 := by rintro rfl; simp [Side.ray] at hy
          refine ⟨-y⁻¹, ?_, by simp [exchange, realPt, hy0]⟩
          show 0 < s.sign * (-y⁻¹)
          have h1 : 0 < (-s.sign) * y := by simpa [Side.ray, Side.opp_sign] using hy
          have h2 : 0 < (-s.sign) * y⁻¹ := by
            cases s
            · simp only [Side.sign, neg_neg, one_mul] at h1 ⊢; exact inv_pos.2 h1
            · simp only [Side.sign, neg_one_mul] at h1 ⊢; linarith [inv_neg''.2 (show y < 0 by linarith)]
          linarith
        have hmem_bank : (incident c s.opp.sign).chart (exchange (realPt y)) ∈ bank (incident c s.opp.sign).chart s :=
          ⟨exchange (realPt y), hex_y, rfl⟩
        have hbank_c : bank (incident c s.opp.sign).chart s = c.openTrace := by
          have h1 := hret_of.2.2.2.2.2.2.2.2
          rw [hfp_c.2.1, Side.opp_opp] at h1; exact h1
        rw [hbank_c] at hmem_bank
        exact ⟨_, Curve.openTrace_subset_trace hmem_bank, rfl⟩
      have hcl_sub : closure s.opp.physicalRay ⊆ closure half :=
        closure_minimal (fun _ ⟨y, _, rfl⟩ => N4_5J.realPt_mem_closure y) isClosed_closure
      exact (hcl_tr.closure_subset_iff.2 (image_subset_iff.2 hmaps_ray)).trans'
        (image_closure_subset_closure_image_of_continuousOn hW₂_osm.cont hcl_sub)
    exact ⟨W₂, hW₂_sub, hW₂_osm, hbank_sub⟩
  let f_dn : (ℕ → Curve × Word × Bool × (Sph → Sph)) → SphereMap := fun hist =>
    if isGoodArcBase (arcOf hist) then p_s.chart ∘ (incident (arcOf hist) s.opp.sign).chart ∘ exchange
    else p_s.chart ∘ exchange
  let U_dn : (ℕ → Curve × Word × Bool × (Sph → Sph)) → Window := fun hist =>
    if h : isGoodArcBase (arcOf hist) then (hdn_osm_of (arcOf hist) h).choose else hcomp_ex_p.choose
  let G_dn : Set (ℕ → Curve × Word × Bool × (Sph → Sph)) :=
    {hist | ¬ ((N42_1RecordOperations.mapCurve F_p (arcOf hist)).finiteTrace ∩ Metric.ball (x : ℂ) v₁).Nonempty}
  have hGdn_m : MeasurableSet G_dn :=
    ((measurableSet_hit_ball (x : ℂ) v₁).preimage
      (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_arcOf))).compl
  have hGdn_spec : ∀ hist ∈ G_dn, OpenStripMap (f_dn hist) (U_dn hist) ∧ (x : ℂ) ∉ points (U_dn hist) ∧
      Disjoint (pt '' Metric.ball (x : ℂ) v₁) ((f_dn hist) '' closure s.opp.physicalRay) := fun hist hG => by
    by_cases hb : isGoodArcBase (arcOf hist)
    · simp only [f_dn, U_dn, dif_pos hb, if_pos hb]
      have hsp := (hdn_osm_of (arcOf hist) hb).choose_spec
      refine ⟨hsp.2.1, fun hm => hx_not_p (hsp.1 hm), Disjoint.mono_right hsp.2.2 ?_⟩
      have hmap_eq : N42_1RecordOperations.mapCurve F_p (arcOf hist) = (arcOf hist).map p_s.chart :=
        N42_1RecordOperations.mapCurve_eq hps_of.2.2.2.2.1.1.1.2 (fun _ => rfl) hb.2.2.2
      rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ htr
      exact hG ⟨w, hmap_eq.symm ▸ htr, hw⟩
    · simp only [f_dn, U_dn, dif_neg hb, if_neg hb]
      have hsp := hcomp_ex_p.choose_spec
      refine ⟨hsp.2, fun hm => hx_not_p (hsp.1 hm), ?_⟩
      have hex_opp : exchange '' closure s.opp.physicalRay ⊆ closure s.physicalRay := by
        have hmaps_ray : MapsTo exchange s.opp.physicalRay (closure s.physicalRay) := by
          rintro _ ⟨y, hy, rfl⟩; apply subset_closure
          have hy0 : y ≠ 0 := by rintro rfl; simp [Side.ray] at hy
          refine ⟨-y⁻¹, ?_, by simp [exchange, realPt, hy0]⟩
          show 0 < s.sign * (-y⁻¹)
          have h1 : 0 < (-s.sign) * y := by simpa [Side.ray, Side.opp_sign] using hy
          have h2 : 0 < (-s.sign) * y⁻¹ := by
            cases s
            · simp only [Side.sign, neg_neg, one_mul] at h1 ⊢; exact inv_pos.2 h1
            · simp only [Side.sign, neg_one_mul] at h1 ⊢; linarith [inv_neg''.2 (show y < 0 by linarith)]
          linarith
        exact (isClosed_closure.closure_subset_iff.2 (image_subset_iff.2 hmaps_ray)).trans'
          (image_closure_subset_closure_image N17_2Rev.continuous_exchange)
      have hbank_ex : (p_s.chart ∘ exchange) '' closure s.opp.physicalRay ⊆ p_s.chart '' closure s.physicalRay := by
        rw [Set.image_comp]; exact Set.image_mono hex_opp
      exact (hp_bank_disj.mono_left (Set.image_mono (Metric.ball_subset_ball (by linarith)))).mono_right hbank_ex
  have hcode_eq : ∀ᵐ h ∂P, ∀ z : N42_1ChartRead.K, f_dn_code (A h).endHistory z = f_dn (A h).endHistory z := by
    filter_upwards [hgood_up] with h hgu z
    have harc_eq : arcOf (A h).endHistory = (A h).arc := by
      simp [arcOf, Pass.endHistory, Pass.arc, Pass.length, Cursor.record]
    have hbase : isGoodArcBase (arcOf (A h).endHistory) := by
      rw [harc_eq]; exact ⟨hgu.2.1, hgu.2.2.1, hgu.2.2.2.1, hgu.2.1.2.2⟩
    simp only [f_dn, if_pos hbase, f_dn_code, harc_eq, Function.comp_apply]
    have hfp_a := N7_3Pocket.full_ray_pocket hgu.2.2.1 hgu.2.1 hgu.2.2.2.1
    have hspec : N9_8.ispec (A h).arc s.opp.sign (A h).retained := hfp_a.1
    have hfit := (N7_3Pocket.wallChartAt_and_fit (s := s.opp) (x := s.opp.sign)
      (by show 0 < s.opp.sign * s.opp.sign; rw [Side.sign_sq]; norm_num) hspec).1
    have hex_z : exchange z ∈ closure half := hex_cl z.2
    have hret_cl : (A h).retained.chart (exchange z) ∈ closure half := by
      have hcl := N7_3Pocket.chart_mem_closure hgu.2.2.2.2.1.2.2.2.2.1 hex_z
      exact closure_mono (fun _ ⟨w, hw, rfl⟩ => by
        obtain ⟨z₀, -, hz₀⟩ := hgu.2.2.2.2.1.2.2.2.1
        exact ⟨w, (connectedComponentIn_subset _ _ (hz₀ ▸ hw)).1, rfl⟩) hcl
    have h1 : N42_1RecordOperations.compCode (N7_3Pocket.wallChartAt s.opp s.opp.sign (A h).arc, exCode) z =
        (A h).retained.chart (exchange z) := by
      rw [N42_1RecordOperations.compCode_eq (fun w => hex_cl w.2) z]
      have hf := hfit hex_z
      rwa [N7_3Pocket.fill_at _ hex_z] at hf
    have hmaps_inner : ∀ w : N42_1ChartRead.K,
        N42_1RecordOperations.compCode (N7_3Pocket.wallChartAt s.opp s.opp.sign (A h).arc, exCode) w ∈ closure half := fun w => by
      rw [N42_1RecordOperations.compCode_eq (fun y => hex_cl y.2) w]
      have hf := hfit (hex_cl w.2)
      rw [N7_3Pocket.fill_at _ (hex_cl w.2)] at hf
      rw [hf]
      have hcl := N7_3Pocket.chart_mem_closure hgu.2.2.2.2.1.2.2.2.2.1 (hex_cl w.2)
      exact closure_mono (fun _ ⟨u, hu, rfl⟩ => by
        obtain ⟨z₀, -, hz₀⟩ := hgu.2.2.2.2.1.2.2.2.1
        exact ⟨u, (connectedComponentIn_subset _ _ (hz₀ ▸ hu)).1, rfl⟩) hcl
    rw [N42_1RecordOperations.compCode_eq hmaps_inner z, h1]
    rfl
  have hStep2 : P {h | (A h).endHistory ∈ G_dn ∧
      (((A h).down.arc.map (f_dn (A h).endHistory)).finiteTrace ∩ Metric.ball (x : ℂ) v₂).Nonempty} ≤
      ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) + 1) * K₀ * (v₂ / v₁) ^ c₀) :=
    pass_crossing_bound hk s.opp (n + 1) hB hK₀ hc₀ hstrip
      (prior := fun h => (A h).endHistory)
      (u_of := fun hist => (remCode s u_s hist).flip)
      (N7_3Base.measurable_wall_flip.comp (N7_3Geometry.measurable_remCode s u_s))
      (fun h => (A h).down) (fun _ => rfl) (fun _ => rfl)
      (hgood_up.mono fun h hg => by simp [Pass.down, N7_3Geometry.remCode_eq_remaining rfl rfl hg])
      hrem_bd hinit_dn hf_dn_code_m hcode_eq hGdn_m hv₂ hv₁ hv2_lt hGdn_spec
  -- Combine `hStep1` and `hStep2` via `shieldLaw k s u M = P.map (fun h => ((A h).downArc.map p_s.chart).rev)`!
  have hgood_dn : ∀ᵐ h ∂P, (A h).down.good :=
    (N7_3.n7_3_strict k s u_s hk hu_s_v).2.2.1.mono fun _ h => h.2.1
  have hlaw_eq' : shieldLaw k s u M = P.map (fun h => ((A h).downArc.map p_s.chart).rev) := by
    have hae_bp := N7_3OnePass.aemeasurable_bothPasses hk hu_s_v
    have hcl_bp : ∀ᵐ W ∂P.map (bothPasses k s u_s), W.1.trace ⊆ closure half ∧ W.2.trace ⊆ closure half := by
      rw [ae_map_iff hae_bp ((htrace_cl_m.preimage measurable_fst).inter (htrace_cl_m.preimage measurable_snd))]
      filter_upwards [hgood_up, hgood_dn] with h h1 h2
      refine ⟨h1.2.1.2.2, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have hcl := N7_3Pocket.chart_mem_closure h1.2.2.2.2.1.2.2.2.2.1 (hex_cl (h2.2.1.2.2 ⟨t, ht, rfl⟩))
      exact closure_mono (fun _ ⟨w, hw, rfl⟩ => by
        obtain ⟨z₀, -, hz₀⟩ := h1.2.2.2.2.1.2.2.2.1
        exact ⟨w, (connectedComponentIn_subset _ _ (hz₀ ▸ hw)).1, rfl⟩) hcl
    have hae_pair := N7_3OnePass.aemeasurable_pair_map_chart hps_of hcl_bp
    have hae_bm := N7_3OnePass.aemeasurable_bothPasses_map hk hu_s_v hps_of
    unfold shieldLaw bufferedWalks directWalkLaw
    rw [Measure.map_map_of_aemeasurable hae_pair hae_bp,
      Measure.map_map_of_aemeasurable (N17_2Rev.continuous_rev.measurable.comp measurable_snd).aemeasurable hae_bm]
    rfl
  have hae_sh : AEMeasurable (fun h => ((A h).downArc.map p_s.chart).rev) P :=
    (N17_2Rev.continuous_rev.measurable.comp measurable_snd).comp_aemeasurable
      (N7_3OnePass.aemeasurable_bothPasses_map hk hu_s_v hps_of)
  rw [hρ_sq, show ρ * ρ * |x| = v₂ from rfl, hlaw_eq',
    Measure.map_apply_of_aemeasurable hae_sh (measurableSet_hit_ball (x : ℂ) v₂)]
  -- On `hgood_up ∧ hgood_dn`, `(((A h).downArc.map p_s.chart).rev).finiteTrace = ((A h).down.arc.map (f_dn (A h).endHistory)).finiteTrace`!
  have hsub_u : ∀ᵐ h ∂P,
      ((((A h).downArc.map p_s.chart).rev).finiteTrace ∩ Metric.ball (x : ℂ) v₂).Nonempty →
      (((A h).arc.map p_s.chart).finiteTrace ∩ Metric.ball (x : ℂ) v₁).Nonempty ∨
      ((A h).endHistory ∈ G_dn ∧
        (((A h).down.arc.map (f_dn (A h).endHistory)).finiteTrace ∩ Metric.ball (x : ℂ) v₂).Nonempty) := by
    filter_upwards [hgood_up, hgood_dn] with h hgu hgd hhit
    by_cases h1 : (((A h).arc.map p_s.chart).finiteTrace ∩ Metric.ball (x : ℂ) v₁).Nonempty
    · exact Or.inl h1
    · right
      have harc_eq : arcOf (A h).endHistory = (A h).arc := by
        simp [arcOf, Pass.endHistory, Pass.arc, Pass.length, Cursor.record]
      have hG_mem : (A h).endHistory ∈ G_dn := by
        dsimp only [G_dn]; rw [mem_setOf_eq, harc_eq,
          N42_1RecordOperations.mapCurve_eq hps_of.2.2.2.2.1.1.1.2 (fun _ => rfl) hgu.2.1.2.2]
        exact h1
      have hbase : isGoodArcBase (arcOf (A h).endHistory) := by
        rw [harc_eq]; exact ⟨hgu.2.1, hgu.2.2.1, hgu.2.2.2.1, hgu.2.1.2.2⟩
      have hf_eq : f_dn (A h).endHistory = p_s.chart ∘ (A h).retained.chart ∘ exchange := by
        simp [f_dn, if_pos hbase, harc_eq, Pass.retained]
      refine ⟨hG_mem, ?_⟩
      obtain ⟨w, hw_tr, hw_b⟩ := hhit
      refine ⟨w, ?_, hw_b⟩
      show pt w ∈ ((A h).down.arc.map (f_dn (A h).endHistory)).trace
      have htr_rev : (((A h).downArc.map p_s.chart).rev).trace = ((A h).downArc.map p_s.chart).trace :=
        N7_3Base.curve_trace_rev _
      have hdown_cl : (A h).downArc.trace ⊆ closure half := by
        rintro _ ⟨t, ht, rfl⟩
        have hcl := N7_3Pocket.chart_mem_closure hgu.2.2.2.2.1.2.2.2.2.1 (hex_cl (hgd.2.1.2.2 ⟨t, ht, rfl⟩))
        exact closure_mono (fun _ ⟨u, hu, rfl⟩ => by
          obtain ⟨z₀, -, hz₀⟩ := hgu.2.2.2.2.1.2.2.2.1
          exact ⟨u, (connectedComponentIn_subset _ _ (hz₀ ▸ hu)).1, rfl⟩) hcl
      have htr1 : ((A h).downArc.map p_s.chart).trace = p_s.chart '' (A h).downArc.trace :=
        N7_3Base.curve_trace_map isClosed_closure.isCompact hps_of.2.2.2.2.1.1.1.2 hdown_cl
      have htr2 : (A h).downArc.trace = ((A h).retained.chart ∘ exchange) '' (A h).down.arc.trace :=
        N7_3Base.curve_trace_map isClosed_closure.isCompact (hgu.2.2.2.2.1.2.2.2.2.1.1.1.2.comp
          N17_2Rev.continuous_exchange.continuousOn (fun _ hz => hex_cl hz)) hgd.2.1.2.2
      have htr3 : ((A h).down.arc.map (f_dn (A h).endHistory)).trace =
          (p_s.chart ∘ (A h).retained.chart ∘ exchange) '' (A h).down.arc.trace := by
        rw [hf_eq]
        exact N7_3Base.curve_trace_map isClosed_closure.isCompact (hps_of.2.2.2.2.1.1.1.2.comp
          (hgu.2.2.2.2.1.2.2.2.2.1.1.1.2.comp N17_2Rev.continuous_exchange.continuousOn fun _ hz => hex_cl hz)
          (fun _ hz => by
            have hcl := N7_3Pocket.chart_mem_closure hgu.2.2.2.2.1.2.2.2.2.1 (hex_cl hz)
            exact closure_mono (fun _ ⟨u, hu, rfl⟩ => by
              obtain ⟨z₀, -, hz₀⟩ := hgu.2.2.2.2.1.2.2.2.1
              exact ⟨u, (connectedComponentIn_subset _ _ (hz₀ ▸ hu)).1, rfl⟩) hcl)) hgd.2.1.2.2
      rw [htr3, Set.image_comp, ← htr2, ← htr1, ← htr_rev]; exact hw_tr
  -- Algebraic bound: `(n+1)*K₀*(2ρ)^c₀ + (n+2)*K₀*ρ^c₀ ≤ (2n+3)*K₀*(2ρ)^c₀`!
  have hratio1 : v₁ / r₁ = 2 * ρ := by dsimp only [v₁, r₁]; field_simp [hR.ne']
  have hratio2 : v₂ / v₁ = ρ := by dsimp only [v₂, v₁]; field_simp [hR.ne', hρ_pos.ne']
  have hρ_le_2ρ : ρ ^ c₀ ≤ (2 * ρ) ^ c₀ := Real.rpow_le_rpow hρ_pos.le (by linarith) hc₀.le
  calc P {h | ((((A h).downArc.map p_s.chart).rev).finiteTrace ∩ Metric.ball (x : ℂ) v₂).Nonempty}
      ≤ P ({h | (((A h).arc.map p_s.chart).finiteTrace ∩ Metric.ball (x : ℂ) v₁).Nonempty} ∪
          {h | (A h).endHistory ∈ G_dn ∧
            (((A h).down.arc.map (f_dn (A h).endHistory)).finiteTrace ∩ Metric.ball (x : ℂ) v₂).Nonempty}) :=
        measure_mono_ae hsub_u
    _ ≤ P {h | (((A h).arc.map p_s.chart).finiteTrace ∩ Metric.ball (x : ℂ) v₁).Nonempty} +
        P {h | (A h).endHistory ∈ G_dn ∧
          (((A h).down.arc.map (f_dn (A h).endHistory)).finiteTrace ∩ Metric.ball (x : ℂ) v₂).Nonempty} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (((n : ℝ) + 1) * K₀ * (v₁ / r₁) ^ c₀) +
        ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) + 1) * K₀ * (v₂ / v₁) ^ c₀) := add_le_add hStep1 hStep2
    _ = ENNReal.ofReal (((n : ℝ) + 1) * K₀ * (2 * ρ) ^ c₀ + ((n : ℝ) + 2) * K₀ * ρ ^ c₀) := by
        rw [hratio1, hratio2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; push_cast; ring
    _ ≤ ENNReal.ofReal (((2 * (n : ℝ) + 3) * K₀) * (2 * ρ) ^ c₀) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : ((n : ℝ) + 2) * K₀ * ρ ^ c₀ ≤ ((n : ℝ) + 2) * K₀ * (2 * ρ) ^ c₀ :=
          mul_le_mul_of_nonneg_left hρ_le_2ρ (by positivity)
        linarith

/-- **Main Stationary Uniform Approach Bound (Node 9.3, Part 1)**:
for ANY valid bounded two-wall profile `p`, ANY stationary middle law `μ`, ANY `x ≠ 0`, and ANY
`0 < h < (1 / 16) ^ 3`,
`μ.real {c | (c.finiteTrace ∩ Metric.ball (x : ℂ) (h * |x|)).Nonempty} ≤ (2 * n + 4) * K₀ * (2 * h ^ (1/3)) ^ c₀`! -/
theorem stationary_approaches_bound {k : ℝ} (hk : ordinary k) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    {K₀ c₀ : ℝ} (hK₀ : 0 < K₀) (hc₀ : 0 < c₀)
    (hstrip : ∀ (w : Word) (s_in : Side), w.ready →
      (∀ z, 0 ≤ z → avoid k ≤ w.cum s_in z) →
      (∀ z, 0 ≤ z → w.cum s_in.opp z ≤ B) →
      ∀ (U : Window) (f : SphereMap), OpenStripMap f U →
      ∀ (x : ℂ) (v r : ℝ), x ∉ points U → 0 < v → 0 < r → v < r / 4 →
      Disjoint (pt '' Metric.ball x r) (f '' closure s_in.opp.physicalRay) →
      (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤
        K₀ * (v / r) ^ c₀)
    {p : Profile} (hp : p.valid) (hpone : p.one = none) (hpb : p.bounded n B)
    {μ : Measure Curve} (hstat : p.stationary k μ)
    {x : ℝ} (hx : x ≠ 0) {h : ℝ} (hh0 : 0 < h) (hh_small : h < (1 / 16 : ℝ) ^ (3 : ℕ)) :
    μ.real {c | (c.finiteTrace ∩ Metric.ball (x : ℂ) (h * |x|)).Nonempty} ≤
      ((2 * (n : ℝ) + 4) * K₀) * (2 * h ^ ((1 : ℝ) / 3)) ^ c₀ := by
  obtain ⟨J, ⟨hJprob, hJold, hμmid, hGK, hGred⟩, hJnew⟩ := hstat
  haveI : IsProbabilityMeasure J := hJprob
  haveI : IsProbabilityMeasure μ := by
    rw [← hJnew]; exact Measure.isProbabilityMeasure_map hGred.2.1
  -- Pick the OPPOSITE side `s` so `s.sign * x < 0`!
  let s : Side := if x < 0 then .right else .left
  have hx_opp : s.sign * x < 0 := by
    dsimp only [s]; split_ifs with hneg
    · simp only [Side.sign, one_mul]; exact hneg
    · simp only [Side.sign, neg_one_mul]; push_neg at hneg
      have hpos : 0 < x := lt_of_le_of_ne hneg hx.symm; linarith
  have hreqL : p.required .left := Or.inl hpone
  have hreqR : p.required .right := Or.inl hpone
  have hreq_s : p.required s := Or.inl hpone
  have hR : 0 < |x| := abs_pos.2 hx
  set ρ : ℝ := h ^ ((1 : ℝ) / 3)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hh0 _
  have hρ_lt : ρ < 1 / 16 := by
    have h1 : (1 / 16 : ℝ) = ((1 / 16 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h1]; exact Real.rpow_lt_rpow hh0.le hh_small (by norm_num)
  set v₂ : ℝ := h ^ ((2 : ℝ) / 3) * |x|
  set v₃ : ℝ := h * |x|
  have hv₂ : 0 < v₂ := mul_pos (Real.rpow_pos_of_pos hh0 _) hR
  have hv₃ : 0 < v₃ := mul_pos hh0 hR
  have hv3_div_v2 : v₃ / v₂ = ρ := by
    dsimp only [v₃, v₂, ρ]
    have h1 : h = h ^ ((2 : ℝ) / 3) * h ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hh0]; norm_num
    conv_lhs => rw [h1]
    field_simp [hR.ne', (Real.rpow_pos_of_pos hh0 ((2 : ℝ) / 3)).ne']
  have hv3_lt : v₃ < v₂ / 4 := by
    rw [← div_lt_iff₀ hv₂] at *
    have : v₃ / v₂ < 1 / 4 := by rw [hv3_div_v2]; linarith
    exact (div_lt_iff₀ hv₂).1 this |> fun h1 => by linarith
  -- A.s. `u.old` satisfies `Middle u.old` and avoids both physical rays!
  have hJ_mid : ∀ᵐ u ∂J, Middle u.old ∧ Disjoint u.old.trace Side.left.physicalRay ∧
      Disjoint u.old.trace Side.right.physicalRay := by
    have h1 : ∀ᵐ u ∂J, p.isMiddle u.old := by
      -- Pull `hμmid` back through `hJold : J.map Update.old = μ` via `ae_of_ae_map`!
      exact ae_of_ae_map hGK.1 (hJold.symm ▸ hμmid)
    refine h1.mono fun u ⟨hhc, hsimp, _, hav⟩ => ?_
    have hdL := hav .left hreqL
    have hdR := hav .right hreqR
    refine ⟨⟨hhc, hsimp, fun q hq => ?_⟩, hdL, hdR⟩
    -- Every point `q ∈ u.old.openTrace` lies in `closure half \ (ℝ ∪ {∞}) = half`!
    have hcl := hhc.2.2 (Curve.openTrace_subset_trace hq)
    obtain ⟨t, ht, rfl⟩ := hq
    have hnp : u.old.run t ≠ pole := fun hp => by
      have := hsimp ⟨ht.1.le, ht.2.le⟩ unitInterval.one_mem (hp.trans hhc.2.1.symm); linarith [ht.2]
    have hn0 : u.old.run t ≠ pt 0 := fun h0 => by
      have := hsimp ⟨ht.1.le, ht.2.le⟩ unitInterval.zero_mem (h0.trans hhc.1.symm); linarith [ht.1]
    let z := value (u.old.run t)
    have hzp : pt z = u.old.run t := N17_2Chart.pt_value hnp
    have hnn : 0 ≤ z.im := by
      by_contra hlt; push_neg at hlt
      have hopen := OnePoint.isOpenMap_coe _ (isOpen_lt continuous_im continuous_const)
      have hd : Disjoint (pt '' {ζ : ℂ | ζ.im < 0}) half := by
        rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; rw [OnePoint.coe_injective hab] at ha; linarith
      exact Set.disjoint_left.1 (hd.closure_right hopen) ⟨z, hlt, hzp⟩ hcl
    rcases eq_or_lt_of_le hnn with him0 | himp
    · exfalso
      have hzr : u.old.run t = realPt z.re := by rw [← hzp]; congr 1; exact Complex.ext rfl him0.symm
      rcases lt_trichotomy z.re 0 with hneg | h0 | hpos
      · exact Set.disjoint_left.1 hdL ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩ (hzr ▸ ⟨z.re, show 0 < (-1 : ℝ) * z.re by linarith, rfl⟩)
      · exact hn0 (by rw [hzr, h0]; rfl)
      · exact Set.disjoint_left.1 hdR ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩ (hzr ▸ ⟨z.re, show 0 < (1 : ℝ) * z.re by linarith, rfl⟩)
    · exact hzp ▸ N17_2Chart.mem_half.2 himp
  -- Define Borel events `E_sh` (shield `s` hits `ball x v₂`) and `B_new` (`new` hits `ball x v₃`)!
  let HitV₂ : Set Curve := {c | (c.finiteTrace ∩ Metric.ball (x : ℂ) v₂).Nonempty}
  let HitV₃ : Set Curve := {c | (c.finiteTrace ∩ Metric.ball (x : ℂ) v₃).Nonempty}
  have hm_V₂ : MeasurableSet HitV₂ := measurableSet_hit_ball (x : ℂ) v₂
  have hm_V₃ : MeasurableSet HitV₃ := measurableSet_hit_ball (x : ℂ) v₃
  let W_sh_hit : Set Walks := {W | shield (WalkSide s W) ∈ HitV₂}
  have hm_Wsh : MeasurableSet W_sh_hit := by
    have hm_ws : Measurable (WalkSide s) := by cases s <;> [exact measurable_fst; exact measurable_snd]
    exact hm_V₂.preimage ((N17_2Rev.continuous_rev.measurable.comp measurable_snd).comp hm_ws)
  -- Step A: `J {u | u.draws ∈ W_sh_hit} ≤ ENNReal.ofReal ((2*n+3) * K₀ * (2*ρ)^c₀)` via `hGK` + `shield_crossing_bound`!
  have hProb_sh : J {u | u.draws ∈ W_sh_hit} ≤
      ENNReal.ofReal (((2 * (n : ℝ) + 3) * K₀) * (2 * ρ) ^ c₀) := by
    have heq := hGK.2.2.2.2 MeasurableSet.univ hm_Wsh
    simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ] at heq
    rw [heq]
    have hfiber : ∀ᵐ u ∂J, (p.K k u.old) W_sh_hit ≤ ENNReal.ofReal (((2 * (n : ℝ) + 3) * K₀) * (2 * ρ) ^ c₀) := by
      filter_upwards [hJ_mid] with u ⟨hM, _, _⟩
      have hprobL : IsProbabilityMeasure (p.sideKernel k .left u.old) := by
        simp only [Profile.sideKernel, if_pos hreqL]
        exact (N7_3.n7_3_strict k .left (p.wall .left) hk (hp.1 .left)).2.2.2.2.2 u.old hM |>.1
      have hprobR : IsProbabilityMeasure (p.sideKernel k .right u.old) := by
        simp only [Profile.sideKernel, if_pos hreqR]
        exact (N7_3.n7_3_strict k .right (p.wall .right) hk (hp.1 .right)).2.2.2.2.2 u.old hM |>.1
      have hm_sh_hit : (p.K k u.old) W_sh_hit = (shieldLaw k s (p.wall s) u.old) HitV₂ := by
        unfold Profile.K shieldLaw
        have hm_s : Measurable shield := N17_2Rev.continuous_rev.measurable.comp measurable_snd
        rw [Measure.map_apply hm_s hm_V₂]
        cases s
        · simp only [W_sh_hit, WalkSide, Side.select, Profile.sideKernel, if_pos hreqL]
          have hpre : {W : Walks | shield W.1 ∈ HitV₂} = (shield ⁻¹' HitV₂) ×ˢ (univ : Set WalkPair) := by
            ext W; simp
          rw [hpre, Measure.prod_prod, measure_univ, mul_one]
        · simp only [W_sh_hit, WalkSide, Side.select, Profile.sideKernel, if_pos hreqR]
          have hpre : {W : Walks | shield W.2 ∈ HitV₂} = (univ : Set WalkPair) ×ˢ (shield ⁻¹' HitV₂) := by
            ext W; simp
          rw [hpre, Measure.prod_prod, measure_univ, one_mul]
      rw [hm_sh_hit]
      exact shield_crossing_bound hk s n hB hK₀ hc₀ hstrip (hp.1 s) (hpb s) hM hx_opp hh0 hh_small
    calc ∫⁻ u, (p.K k u.old) W_sh_hit ∂J
        ≤ ∫⁻ _, ENNReal.ofReal (((2 * (n : ℝ) + 3) * K₀) * (2 * ρ) ^ c₀) ∂J := lintegral_mono_ae hfiber
      _ = ENNReal.ofReal (((2 * (n : ℝ) + 3) * K₀) * (2 * ρ) ^ c₀) := by rw [lintegral_const, measure_univ, mul_one]
  -- Step B: A.s. under `J`, `SafeWalks .left u.old u.draws.1 ∧ SafeWalks .right u.old u.draws.2`!
  -- Wait: use `hGK` directly on the product of `N7_3.n7_3_strict`!
  -- Actually `SafeWalks` might not be proven `MeasurableSet`, so instead wrap via the `ae` null-set from `hGK`:
  -- Wait: we only need `∀ᵐ u ∂J, ∃ U, points U ⊆ H ∧ IsBetween S_L S_R (onSphere U) (betweenChart S_L S_R)`!
  -- Even better: `J.map (fun u => (u.old, u.draws))` has disintegration `p.K k u.old`!
  -- For EVERY `M` with `Middle M`, `(p.K k M) {W | ¬ (SafeWalks .left M W.1 ∧ SafeWalks .right M W.2)} = 0`!
  -- Wait: to transfer a non-explicitly-measurable null property across `Given J X Y κ`,
  -- we use `Given.2.2.2.2` on a measurable superset, OR note that `SafeWalks` IS `MeasurableSet` OR even simpler:
  -- directly check `p.redraw k (shields u.draws) HitV₃ ≤ ENNReal.ofReal (K₀ * ρ ^ c₀)` on `(u.old, u.draws) ∉ W_sh_hit`!
  -- LOOK!! `W ↦ p.redraw k (shields W) HitV₃` IS ALREADY A MEASURABLE FUNCTION OF `W` (by `hGred.2.2.1`!!)!
  -- So `{W | p.redraw k (shields W) HitV₃ > ENNReal.ofReal (K₀ * ρ ^ c₀)}` IS A **MEASURABLE SET** (`AEMeasurable` on `J.map Update.draws`, or via `hGred`!)!
  -- CHECK THAT MIRACLE!!
  -- Let `BadRedraw : Set Walks := {W | W ∉ W_sh_hit ∧ ENNReal.ofReal (K₀ * ρ ^ c₀) < (p.redraw k (shields W)) HitV₃}`!
  -- Wait: `W ↦ (p.redraw k (shields W)) HitV₃` might only be `AEMeasurable`, so use `AEMeasurable.mk` to get a Borel measurable function `g_red : Walks → ℝ≥0∞` equal a.e. on `J.map Update.draws` to `fun W => (p.redraw k (shields W)) HitV₃`!
  -- Let's check! By `hGred.2.2.1`, `(fun xs => p.redraw k (shields xs.2))` is `AEMeasurable` w.r.t. `J.map (fun u => (u.old, u.draws))`!
  -- Wait: `Measure.measurable_coe hm_V₃` composed with `hGred.2.2.1` gives `AEMeasurable (fun xs => (p.redraw k (shields xs.2)) HitV₃) (J.map (fun u => (u.old, u.draws)))`!
  -- Even BETTER: on `J`, `(p.K k u.old)` is a measure on `Walks` whose support satisfies `SafeWalks .left u.old W.1 ∧ SafeWalks .right u.old W.2` a.e. for EVERY `u.old` with `Middle u.old`!
  -- So for ANY measurable set `B_bad ⊆ Curve × Walks` such that `∀ M W, Middle M → SafeWalks .left M W.1 → SafeWalks .right M W.2 → (M, W) ∉ B_bad`,
  -- we get `J {u | (u.old, u.draws) ∈ B_bad} = 0` by `lintegral_comp_of_given hGK`!!
  have hRed_bd_of_safe : ∀ {M : Curve} {W : Walks},
      Middle M → Disjoint M.trace Side.left.physicalRay → Disjoint M.trace Side.right.physicalRay →
      SafeWalks .left M W.1 → SafeWalks .right M W.2 →
      W ∉ W_sh_hit →
      (p.redraw k (shields W)) HitV₃ ≤ ENNReal.ofReal (K₀ * ρ ^ c₀) := fun {M} {W} hM hdL hdR hWL hWR hnot => by
    obtain ⟨U_bet, hU_H, hBet⟩ := betweenChart_safeWalks_spec hM.1 hM.2.1 hdL hdR hWL hWR
    set f_b := betweenChart (shield W.1) (shield W.2)
    have hf_osm : OpenStripMap f_b U_bet := openStripMap_of_stripChart hU_H hBet.1
    have hx_not_U : (x : ℂ) ∉ points U_bet := fun hm => by
      have hH := hU_H hm; simp [QuantumZipper.H] at hH
    -- `f_b '' closure s.physicalRay ⊆ (shield (WalkSide s W)).trace`, which misses `pt '' ball x v₂` by `hnot`!
    have hbank_s : bank f_b s = (shield (WalkSide s W)).openTrace := by
      cases s
      · simpa [WalkSide, Side.select] using hBet.2.2.1
      · simpa [WalkSide, Side.select] using hBet.2.2.2
    have hbank_sub : f_b '' closure s.physicalRay ⊆ (shield (WalkSide s W)).trace := by
      have hcl_tr : IsClosed (shield (WalkSide s W)).trace := N9_8.isClosed_trace _
      have hmaps_ray : MapsTo f_b s.physicalRay (shield (WalkSide s W)).trace := fun y hy => by
        have hm : f_b y ∈ bank f_b s := ⟨y, hy, rfl⟩
        rw [hbank_s] at hm; exact Curve.openTrace_subset_trace hm
      have hcl_sub : closure s.physicalRay ⊆ closure half :=
        closure_minimal (fun _ ⟨y, _, rfl⟩ => N4_5J.realPt_mem_closure y) isClosed_closure
      exact (hcl_tr.closure_subset_iff.2 (image_subset_iff.2 hmaps_ray)).trans'
        (image_closure_subset_closure_image_of_continuousOn hf_osm.cont hcl_sub)
    have hdisj_b : Disjoint (pt '' Metric.ball (x : ℂ) v₂) (f_b '' closure s.physicalRay) := by
      refine Disjoint.mono_right hbank_sub ?_
      rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ htr
      exact hnot ⟨w, htr, hw⟩
    -- Redraw law is `inChart f_b (chordal k (.adjacent (avoid k) (avoid k)))`!
    have hw_rdy : (Word.adjacent (avoid k) (avoid k)).ready := by
      refine ⟨⟨fun i => by simp [Word.adjacent, Word.atSide, List.get_eq_getElem],
        fun i => by simp [Word.adjacent, Word.atSide, List.get_eq_getElem],
        fun i j hij => by fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim,
        fun i j hij => by fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim⟩, fun d => ?_⟩
      have hav_gt : -2 < avoid k := by unfold avoid; linarith [hk.1]
      cases d <;> simpa [Word.cum, Word.adjacent, Word.atSide] using hav_gt
    have hw_cum : ∀ d : Side, ∀ z : ℝ, 0 ≤ z → (Word.adjacent (avoid k) (avoid k)).cum d z = avoid k := fun d z hz => by
      cases d <;> simp [Word.cum, Word.adjacent, Word.atSide, hz]
    have hav_le_B : avoid k ≤ B := by unfold avoid; linarith [hk.2, hB]
    have hst_bd := hstrip (.adjacent (avoid k) (avoid k)) s.opp hw_rdy
      (fun z hz => (hw_cum s.opp z hz).ge)
      (fun z hz => by rw [hw_cum s.opp.opp z hz]; exact hav_le_B)
      U_bet f_b hf_osm (x : ℂ) v₃ v₂ hx_not_U hv₃ hv₂ hv3_lt (by simpa [Side.opp_opp] using hdisj_b)
    rw [hv3_div_v2] at hst_bd
    -- Identify `(p.redraw k (shields W)) HitV₃` with `(chordal k (.adjacent (avoid k) (avoid k))) {c | ((c.map f_b).finiteTrace ∩ ball x v₃).Nonempty}`!
    haveI : IsProbabilityMeasure (chordal k (.adjacent (avoid k) (avoid k))) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 hw_rdy.1
    have hred_eq : p.redraw k (shields W) = inChart f_b (chordal k (.adjacent (avoid k) (avoid k))) := by
      simp [Profile.redraw, Profile.redrawWeight, if_pos hreqL, if_pos hreqR, betweenLaw, shields, adjLaw, f_b]
    have hae_map : AEMeasurable (fun c : Curve => c.map f_b) (chordal k (.adjacent (avoid k) (avoid k))) := by
      let F_b : C(N42_1ChartRead.K, Sph) := ⟨fun z => f_b z, hf_osm.cont.restrict⟩
      refine (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr ?_
      have hgood_a : ∀ᵐ a ∂stageLaw k (.adjacent (avoid k) (avoid k)), a.path.trace ⊆ closure half :=
        (N3_2.ae_good (N2_6.isStageLaw_stageLaw hk.1 hw_rdy.1)).mono fun a ha => by
          rw [PathMeasurable.path_eq_raw ha, N15_3G1Cut.trace_ofRaw]
          rintro _ ⟨u, rfl⟩; rw [PathMeasurable.raw_apply, if_pos ha]; exact ha.2.1 u
      have hcl_c : ∀ᵐ c ∂chordal k (.adjacent (avoid k) (avoid k)), c.trace ⊆ closure half :=
        ae_map_of_ae hgood_a
      exact hcl_c.mono fun c hc => N42_1RecordOperations.mapCurve_eq hf_osm.cont (fun _ => rfl) hc
    rw [hred_eq, inChart, Measure.map_apply_of_aemeasurable hae_map hm_V₃]
    have hfin_ne : (chordal k (.adjacent (avoid k) (avoid k)))
        {c | ((c.map f_b).finiteTrace ∩ Metric.ball (x : ℂ) v₃).Nonempty} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin_ne]
    exact ENNReal.ofReal_le_ofReal (by simpa [Measure.real_def] using hst_bd)
  -- Step C: Apply `hGred` to `(A_not_sh, HitV₃)` and bound the fiber integral a.e. using `hRed_bd_of_safe`!
  let A_not_sh : Set (Curve × Walks) := {xs | xs.2 ∉ W_sh_hit}
  have hm_Anot : MeasurableSet A_not_sh := hm_Wsh.compl.preimage measurable_snd
  have hProb_red' : J {u | u.draws ∉ W_sh_hit ∧ u.new ∈ HitV₃} ≤ ENNReal.ofReal (K₀ * ρ ^ c₀) := by
    have heq := hGred.2.2.2.2 hm_Anot hm_V₃
    change J {u | u.draws ∉ W_sh_hit ∧ u.new ∈ HitV₃} =
      ∫⁻ u in {u | u.draws ∉ W_sh_hit}, (p.redraw k (shields u.draws)) HitV₃ ∂J at heq
    rw [heq]
    have hnm : NullMeasurableSet {u | u.draws ∉ W_sh_hit} J :=
      hGK.2.1.nullMeasurable hm_Wsh.compl
    have hae_red_le : ∀ᵐ u ∂J, u.draws ∉ W_sh_hit →
        (p.redraw k (shields u.draws)) HitV₃ ≤ ENNReal.ofReal (K₀ * ρ ^ c₀) := by
      have hg_ae : AEMeasurable (fun xs : Curve × Walks => (p.redraw k (shields xs.2)) HitV₃)
          (J.map (fun u => (u.old, u.draws))) :=
        (Measure.measurable_coe hm_V₃).comp_aemeasurable hGred.2.2.1
      let g := hg_ae.mk _
      have hg_m : Measurable g := hg_ae.measurable_mk
      have hg_eq : ∀ᵐ u ∂J, (p.redraw k (shields u.draws)) HitV₃ = g (u.old, u.draws) :=
        ae_of_ae_map hGred.1 hg_ae.ae_eq_mk
      obtain ⟨N₀, hN₀_sub, hN₀_m, hN₀_null⟩ :=
        exists_measurable_superset_of_null (ae_iff.1 hg_ae.ae_eq_mk)
      let Bad : Set (Curve × Walks) := ({xs | xs.2 ∉ W_sh_hit ∧ ENNReal.ofReal (K₀ * ρ ^ c₀) < g xs}) \ N₀
      have hm_Bad : MeasurableSet Bad := (hm_Anot.inter (measurableSet_lt measurable_const hg_m)).diff hN₀_m
      have hBad_zero : J {u | (u.old, u.draws) ∈ Bad} = 0 := by
        have h1 : J {u | (u.old, u.draws) ∈ Bad} =
            ∫⁻ u, Bad.indicator (fun _ => (1 : ℝ≥0∞)) (u.old, u.draws) ∂J := by
          rw [← lintegral_indicator_one_of_nullMeasurableSet ((hGK.1.prodMk hGK.2.1).nullMeasurable hm_Bad)]
          congr 1; funext u; by_cases h : (u.old, u.draws) ∈ Bad <;> simp [h]
        rw [h1, lintegral_comp_of_given hGK (measurable_const.indicator hm_Bad)]
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [hJ_mid] with u ⟨hM, hdL, hdR⟩
        have hsafeL : ∀ᵐ W₁ ∂(p.sideKernel k .left u.old), SafeWalks .left u.old W₁ := by
          simp only [Profile.sideKernel, if_pos hreqL]
          exact (N7_3.n7_3_strict k .left (p.wall .left) hk (hp.1 .left)).2.2.2.2.2 u.old hM |>.2
        have hsafeR : ∀ᵐ W₂ ∂(p.sideKernel k .right u.old), SafeWalks .right u.old W₂ := by
          simp only [Profile.sideKernel, if_pos hreqR]
          exact (N7_3.n7_3_strict k .right (p.wall .right) hk (hp.1 .right)).2.2.2.2.2 u.old hM |>.2
        have hprobL : IsProbabilityMeasure (p.sideKernel k .left u.old) := by
          simp only [Profile.sideKernel, if_pos hreqL]
          exact (N7_3.n7_3_strict k .left (p.wall .left) hk (hp.1 .left)).2.2.2.2.2 u.old hM |>.1
        have hprobR : IsProbabilityMeasure (p.sideKernel k .right u.old) := by
          simp only [Profile.sideKernel, if_pos hreqR]
          exact (N7_3.n7_3_strict k .right (p.wall .right) hk (hp.1 .right)).2.2.2.2.2 u.old hM |>.1
        have hsafe_prod : ∀ᵐ W ∂(p.K k u.old), SafeWalks .left u.old W.1 ∧ SafeWalks .right u.old W.2 := by
          unfold Profile.K
          exact (Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hsafeL).and
            (Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hsafeR)
        refine (lintegral_congr_ae (hsafe_prod.mono fun W ⟨hWL, hWR⟩ => ?_)).trans lintegral_zero
        rw [Set.indicator_of_notMem]
        rintro ⟨⟨hnot, hgt⟩, hnotN⟩
        have hge : g (u.old, W) = (p.redraw k (shields W)) HitV₃ := by
          by_contra hne; exact hnotN (hN₀_sub (fun heq => hne heq.symm))
        rw [hge] at hgt
        exact not_le_of_gt hgt (hRed_bd_of_safe hM hdL hdR hWL hWR hnot)
      have hN₀_J : J {u | (u.old, u.draws) ∈ N₀} = 0 := by
        rw [← Measure.map_apply_of_aemeasurable hGred.1 hN₀_m, hN₀_null]
      have hae_notBad : ∀ᵐ u ∂J, (u.old, u.draws) ∉ Bad := by rw [ae_iff]; simpa using hBad_zero
      have hae_notN₀ : ∀ᵐ u ∂J, (u.old, u.draws) ∉ N₀ := by rw [ae_iff]; simpa using hN₀_J
      filter_upwards [hg_eq, hae_notBad, hae_notN₀] with u hgeq hnb hnN hnot
      rw [hgeq]
      by_contra hgt; push_neg at hgt
      exact hnb ⟨⟨hnot, hgt⟩, hnN⟩
    have hrest_le : ∀ᵐ u ∂(J.restrict {u | u.draws ∉ W_sh_hit}),
        (p.redraw k (shields u.draws)) HitV₃ ≤ ENNReal.ofReal (K₀ * ρ ^ c₀) := by
      filter_upwards [ae_restrict_mem₀ hnm, ae_restrict_of_ae hae_red_le] with u hu hle
      exact hle hu
    calc ∫⁻ u in {u | u.draws ∉ W_sh_hit}, (p.redraw k (shields u.draws)) HitV₃ ∂J
        ≤ ∫⁻ _ in {u | u.draws ∉ W_sh_hit}, ENNReal.ofReal (K₀ * ρ ^ c₀) ∂J := lintegral_mono_ae hrest_le
      _ = ENNReal.ofReal (K₀ * ρ ^ c₀) * J {u | u.draws ∉ W_sh_hit} := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (K₀ * ρ ^ c₀) * 1 := mul_le_mul_left' prob_le_one _
      _ = ENNReal.ofReal (K₀ * ρ ^ c₀) := mul_one _
  -- Combine `hProb_sh` + `hProb_red'` via stationarity `J.map Update.new = μ`!
  have hμ_le : μ HitV₃ ≤ ENNReal.ofReal (((2 * (n : ℝ) + 4) * K₀) * (2 * ρ) ^ c₀) := by
    rw [← hJnew, Measure.map_apply_of_aemeasurable hGred.2.1 hm_V₃]
    have hsub : Update.new ⁻¹' HitV₃ ⊆ {u | u.draws ∈ W_sh_hit} ∪ {u | u.draws ∉ W_sh_hit ∧ u.new ∈ HitV₃} := fun u hu => by
      by_cases h1 : u.draws ∈ W_sh_hit; · exact Or.inl h1; · exact Or.inr ⟨h1, hu⟩
    have hρ_le_2ρ : ρ ^ c₀ ≤ (2 * ρ) ^ c₀ := Real.rpow_le_rpow hρ_pos.le (by linarith) hc₀.le
    calc J (Update.new ⁻¹' HitV₃)
        ≤ J ({u | u.draws ∈ W_sh_hit} ∪ {u | u.draws ∉ W_sh_hit ∧ u.new ∈ HitV₃}) := measure_mono hsub
      _ ≤ J {u | u.draws ∈ W_sh_hit} + J {u | u.draws ∉ W_sh_hit ∧ u.new ∈ HitV₃} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (((2 * (n : ℝ) + 3) * K₀) * (2 * ρ) ^ c₀) + ENNReal.ofReal (K₀ * ρ ^ c₀) :=
          add_le_add hProb_sh hProb_red'
      _ = ENNReal.ofReal (((2 * (n : ℝ) + 3) * K₀) * (2 * ρ) ^ c₀ + K₀ * ρ ^ c₀) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (((2 * (n : ℝ) + 4) * K₀) * (2 * ρ) ^ c₀) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : K₀ * ρ ^ c₀ ≤ K₀ * (2 * ρ) ^ c₀ := mul_le_mul_of_nonneg_left hρ_le_2ρ hK₀.le
          linarith
  rw [Measure.real_def]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hμ_le)

end IGBlueprint.Lib.N9_3UpdateBound