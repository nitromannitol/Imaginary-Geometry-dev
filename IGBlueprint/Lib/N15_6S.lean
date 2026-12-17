import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N2_7Run
import IGBlueprint.Lib.N1_1Stage
import IGBlueprint.Lib.N6_3Init

/-!
# Node 15.6: the landing of the outgoing stage

IG.tex 7377-7383. The outgoing word for `k = dual K ∈ (2, 4)` has the left marks `(0, k/2 - 2)`,
`(-1, -k/2)` and the right mark `(0, -k/2)`. We work with its mirror image `wr k` (right marks
`(0, k/2 - 2)`, `(1, -k/2)`, left mark `(0, -k/2)`), where the right-side tools apply, and reflect
at the end (`runs_refl`: negate the driver and exchange the sides).

Along a run of `wr k`:
* node 2.6 at the extreme right mark `1`: `1` is swallowed, or the lifetime is finite with `1`
  still exposed;
* the second alternative is impossible: at a finite lifetime the threshold condition holds, but
  the coordinate of `1` stays strictly right of the driver (`gap_pos_of_exposed`), and every other
  group has weight above `-2` (`not_thr`);
* a swallowing of `1` happens at the lifetime: the coordinate of `1` meets the driver
  (`contact_of_swallows_lt`), so does the coordinate of `0` between them, and the group
  `{0, 1}` has weight `k/2 - 2 - k/2 = -2` (`thr_of`), which is not allowed before the lifetime;
* the tip at the lifetime is a new right record at least `1` (node 2.8) and not `1` (node 2.5);
* before the lifetime no real point of `(0, 1)` is visited (Lemma GB7a, the cumulative at `0` is
  `k/2 - 2`), and no real point `≥ 1`, since `1` is still exposed (`lt_of_exposed_stage`).

`n15_6_run` is node 15.6.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_6P

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel

/-! ### The reflected word -/

/-- The mirror image of the outgoing word. -/
def wr (k : ℝ) : Word := ⟨[(0, -k / 2)], [(0, avoid k), (1, -k / 2)]⟩

theorem wr_ordered (k : ℝ) : (wr k).ordered := by
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i; fin_cases j; exact le_rfl
  · fin_cases i; simp [Word.xL, wr]
  · fin_cases i <;> fin_cases j <;> simp_all [Word.xR, wr]
  · fin_cases i <;> simp [Word.xR, wr]

theorem wr_ready {k : ℝ} (hk : 0 < k) (hk4 : k < 4) : (wr k).ready := by
  refine N61_1.ready_of (wr_ordered k) fun s => ?_
  cases s
  · show -2 < ∑ i : Fin 1, (if |([((0 : ℝ), -k / 2)].get i).1| ≤ 0 then
      ([((0 : ℝ), -k / 2)].get i).2 else 0)
    rw [Fin.sum_univ_one]
    show -2 < (if |(0 : ℝ)| ≤ 0 then -k / 2 else 0)
    rw [abs_zero, if_pos le_rfl]
    linarith
  · show -2 < ∑ i : Fin 2, (if |([((0 : ℝ), avoid k), (1, -k / 2)].get i).1| ≤ 0 then
      ([((0 : ℝ), avoid k), (1, -k / 2)].get i).2 else 0)
    rw [Fin.sum_univ_two]
    show -2 < (if |(0 : ℝ)| ≤ 0 then avoid k else 0) + (if |(1 : ℝ)| ≤ 0 then -k / 2 else 0)
    rw [abs_zero, if_pos le_rfl, if_neg (by norm_num), add_zero]
    exact N2_7.neg_two_lt_avoid hk

theorem wr_total_right {k : ℝ} (hk : 0 < k) : (wr k).total .right < avoid k := by
  show ∑ i : Fin 2, ([((0 : ℝ), avoid k), (1, -k / 2)].get i).2 < avoid k
  rw [Fin.sum_univ_two]
  show avoid k + -k / 2 < avoid k
  linarith

theorem wr_total_left {k : ℝ} (hk4 : k < 4) : -2 < (wr k).total .left := by
  show -2 < ∑ i : Fin 1, ([((0 : ℝ), -k / 2)].get i).2
  rw [Fin.sum_univ_one]
  show -2 < -k / 2
  linarith

theorem wr_greatest (k : ℝ) : IsGreatest ((wr k).sites .right) 1 := by
  refine ⟨⟨-k / 2, ?_⟩, ?_⟩
  · show ((1 : ℝ), -k / 2) ∈ [((0 : ℝ), avoid k), (1, -k / 2)]
    simp
  · rintro x ⟨b, hb⟩
    change (x, b) ∈ [((0 : ℝ), avoid k), (1, -k / 2)] at hb
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
    rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

theorem wr_nearer {k : ℝ} (hk : 0 < k) : (wr k).nearerLegal .right 1 := by
  intro r hr0 hr1
  rw [abs_one] at hr1
  show -2 < ∑ i : Fin 2, (if |([((0 : ℝ), avoid k), (1, -k / 2)].get i).1| ≤ r then
      ([((0 : ℝ), avoid k), (1, -k / 2)].get i).2 else 0)
  rw [Fin.sum_univ_two]
  show -2 < (if |(0 : ℝ)| ≤ r then avoid k else 0) + (if |(1 : ℝ)| ≤ r then -k / 2 else 0)
  rw [abs_zero, abs_one, if_pos hr0, if_neg (not_le.2 hr1), add_zero]
  exact N2_7.neg_two_lt_avoid hk

theorem wr_crit {k : ℝ} (hk4 : k < 4) : crit k < (wr k).cum .right |1| := by
  rw [abs_one]
  show crit k < ∑ i : Fin 2, (if |([((0 : ℝ), avoid k), (1, -k / 2)].get i).1| ≤ 1 then
      ([((0 : ℝ), avoid k), (1, -k / 2)].get i).2 else 0)
  rw [Fin.sum_univ_two]
  show crit k < (if |(0 : ℝ)| ≤ 1 then avoid k else 0) + (if |(1 : ℝ)| ≤ 1 then -k / 2 else 0)
  rw [abs_zero, abs_one, if_pos zero_le_one, if_pos le_rfl]
  unfold crit avoid
  linarith

/-! ### Threshold computations -/

/-- The group `{0, 1}` on the right has weight `-2`. -/
theorem thr_of (k : ℝ) {w₀ : ℝ} {vL : Fin (wr k).left.length → ℝ}
    {vR : Fin (wr k).right.length → ℝ} (h0 : vR (0 : Fin 2) = w₀) (h1 : vR (1 : Fin 2) = w₀) :
    InteractingSLE.ForceWord.ThresholdCondition (wr k).ρL (wr k).ρR w₀ vL vR := by
  right
  rw [Finset.sum_filter]
  change (∑ i : Fin 2, if vR i = w₀ then (wr k).ρR i else 0) ≤ -2
  rw [Fin.sum_univ_two, if_pos h0, if_pos h1]
  show avoid k + -k / 2 ≤ -2
  unfold avoid
  linarith

/-- Without the coordinate of `1` at the driver, no group has weight `≤ -2`. -/
theorem not_thr {k : ℝ} (hk : 0 < k) (hk4 : k < 4) {w₀ : ℝ} {vL : Fin (wr k).left.length → ℝ}
    {vR : Fin (wr k).right.length → ℝ} (h1 : vR (1 : Fin 2) ≠ w₀) :
    ¬ InteractingSLE.ForceWord.ThresholdCondition (wr k).ρL (wr k).ρR w₀ vL vR := by
  have ha : -2 < avoid k := N2_7.neg_two_lt_avoid hk
  rintro (h | h)
  · rw [Finset.sum_filter] at h
    change (∑ i : Fin 1, if vL i = w₀ then (wr k).ρL i else 0) ≤ -2 at h
    rw [Fin.sum_univ_one] at h
    split_ifs at h
    · change -k / 2 ≤ -2 at h
      linarith
    · linarith
  · rw [Finset.sum_filter] at h
    change (∑ i : Fin 2, if vR i = w₀ then (wr k).ρR i else 0) ≤ -2 at h
    rw [Fin.sum_univ_two, if_neg h1, add_zero] at h
    split_ifs at h
    · change avoid k ≤ -2 at h
      linarith
    · linarith

/-! ### One run -/

/-- A real tip before the lifetime lies below every exposed point. -/
theorem lt_of_exposed_stage {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {x y : ℝ} (hηt : a.η t = (x : ℂ))
    (hy : 0 < y) (hex : a.toDrive.exposed y t) : x < y := by
  obtain ⟨T₂, htT, hTζ⟩ : ∃ T₂ : ℝ≥0, t < T₂ ∧ (T₂ : ℝ≥0∞) ≤ a.life := by
    rcases eq_or_ne a.life ⊤ with h | h
    · exact ⟨t + 1, lt_add_one t, by rw [h]; exact le_top⟩
    · refine ⟨a.life.toNNReal, ?_, ENNReal.coe_toNNReal_le_self⟩
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal h]
      exact ht
  have hηT := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hg.1 hTζ
    (U := fun s : ℝ => a.W s.toNNReal) fun s _ _ => rfl
  have hWr : Continuous (fun s : ℝ => a.W s.toNNReal) := hW.comp continuous_real_toNNReal
  have hWr0 : (fun s : ℝ => a.W s.toNNReal) 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hW0]
  obtain ⟨u, hu⟩ := hex
  have hz : (fun s : ℝ => a.η s.toNNReal) (t : ℝ) = (x : ℂ) := by
    show a.η (t : ℝ).toNNReal = x
    rw [Real.toNNReal_coe, hηt]
  exact N2_7Run.lt_of_exposed hWr hWr0 hηT t.coe_nonneg (NNReal.coe_lt_coe.2 htT) hz hy hu

/-- The landing statement for a stage of the reflected word. -/
def WLand (a : Stage) : Prop :=
  a.life < ⊤ ∧ 0 < a.life ∧ (a.η a.life.toNNReal).im = 0 ∧ 1 < (a.η a.life.toNNReal).re ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → (a.η t).im = 0 → (a.η t).re ≤ 0

/-- **The landing along one run of the reflected word.** -/
theorem wland_of {k : ℝ} (hk : 0 < k) (hk4 : k < 4) (a : Stage) {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath k (wr k).xL (wr k).xR (wr k).ρL (wr k).ρR a.W
      (fun i t => a.toDrive.left (wr k) i t) (fun i t => a.toDrive.right (wr k) i t) b a.life)
    (hfr : a.toDrive.frozen (wr k)) (hg : a.generated)
    (h26 : (∃ t, a.toDrive.swallows 1 t) ∨ (a.life < ⊤ ∧ a.toDrive.exposed 1 a.life.toNNReal))
    (h25 : ∀ t, a.toDrive.swallows 1 t → a.η t ≠ (1 : ℂ)) (hsimp : SimpleStage a)
    (hgb : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ∀ y ∈ Ioo (0 : ℝ) 1, a.η t ≠ (y : ℂ)) :
    WLand a := by
  have hfp := hp.isForcePath
  have hW : Continuous a.W := hfr.1
  have hW0 : a.W 0 = 0 := hfp.w_zero
  have hV1 : Continuous (a.V .right 1) := hfr.2.1 .right 1
  have hcV : Continuous (fun s => (a.W s, fun i => a.toDrive.left (wr k) i s,
      fun i => a.toDrive.right (wr k) i s)) :=
    hW.prodMk ((continuous_pi fun (i : Fin (wr k).left.length) => hfr.2.1 .left i.val).prodMk
      (continuous_pi fun (i : Fin (wr k).right.length) => hfr.2.1 .right i.val))
  -- a swallowing of `1` happens at the lifetime
  have hA : ∀ t, a.toDrive.swallows 1 t → (t : ℝ≥0∞) = a.life := by
    intro t hs
    have hlt : ∀ v : ℝ≥0, v < t → (v : ℝ≥0∞) < a.life := fun v hv =>
      lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hv) hs.2.1
    have hc := N2_7Life.contact_of_swallows_lt a.toDrive hW hW0 hV1 one_pos
      (hfp.vR_zero (1 : Fin 2)) (fun v hv => hfp.w_le_vR (hlt v hv) (1 : Fin 2))
      (fun v hv => hfp.vR_eq (hlt v hv) (1 : Fin 2))
      (fun v hv => hfp.intervalIntegrable_forceR (hlt v hv) (1 : Fin 2)) hs
    refine le_antisymm hs.2.1 (not_lt.1 fun htl => hfp.not_threshold htl ?_)
    have h01 : a.V .right 0 t ≤ a.V .right 1 t :=
      hfp.monotone_vR htl (show (0 : Fin 2) ≤ 1 by decide)
    have hw0 : a.W t ≤ a.V .right 0 t := hfp.w_le_vR htl (0 : Fin 2)
    have hc1 : a.V .right 1 t = a.W t := hc.1
    exact thr_of k (show a.V .right 0 t = a.W t by linarith) hc1
  -- the lifetime is not reached with `1` exposed
  have hB : ¬ (a.life < ⊤ ∧ a.toDrive.exposed 1 a.life.toNNReal) := by
    rintro ⟨hfin, hex⟩
    have hTl : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin.ne
    rcases (zero_le : (0 : ℝ≥0) ≤ a.life.toNNReal).eq_or_lt with h0 | h0
    · have hl0 : a.life = 0 := by rw [← hTl, ← h0]; rfl
      exact (wr_ready hk hk4).2 (hfp.threshold_of_eq_zero hl0)
    · have hlt : ∀ s : ℝ≥0, s < a.life.toNNReal → (s : ℝ≥0∞) < a.life := fun s hs => by
        rw [← hTl]; exact ENNReal.coe_lt_coe.2 hs
      have hgap : a.W a.life.toNNReal < a.V .right 1 a.life.toNNReal :=
        N2_7Run.gap_pos_of_exposed a.toDrive hW hW0 hV1 one_pos (hfp.vR_zero (1 : Fin 2))
          (fun s hs => hfp.w_le_vR (hlt s hs) (1 : Fin 2))
          (fun s hs => hfp.vR_eq (hlt s hs) (1 : Fin 2))
          (fun s hs => hfp.intervalIntegrable_forceR (hlt s hs) (1 : Fin 2)) hex
      exact not_thr hk hk4 (show a.V .right 1 a.life.toNNReal ≠ a.W a.life.toNNReal from hgap.ne')
        (hfp.threshold_of_tendsto h0 hTl ((hcV.tendsto _).mono_left nhdsWithin_le_nhds))
  obtain ⟨t, hs⟩ := h26.resolve_right hB
  have htl := hA t hs
  have hfin : a.life < ⊤ := by rw [← htl]; exact ENNReal.coe_lt_top
  have hLt : a.life.toNNReal = t := by rw [← htl]; rfl
  have hpos : 0 < a.life := by
    rw [← htl]; exact ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hs.1)
  obtain ⟨⟨hrIm, hrRe, -⟩, habs⟩ :=
    hsimp.2.2 .right 1 (by simp [Side.ray, Side.sign]) t hs
  have hre0 : 0 < (a.η t).re := by simpa [Side.ray, Side.sign] using hrRe
  have hreal : ∀ u : ℝ≥0, (a.η u).im = 0 → a.η u = (((a.η u).re : ℝ) : ℂ) := fun u hu =>
    Complex.ext (by simp) (by simp [hu])
  have hre1 : 1 < (a.η t).re := by
    rw [abs_one, abs_of_pos hre0] at habs
    refine lt_of_le_of_ne habs fun he => h25 t hs ?_
    rw [hreal t hrIm, ← he]
    simp
  refine ⟨hfin, hpos, by rw [hLt]; exact hrIm, by rw [hLt]; exact hre1, fun u hu him => ?_⟩
  by_contra hre
  push Not at hre
  rcases lt_or_ge (a.η u).re 1 with h1 | h1
  · exact hgb u hu.le _ ⟨hre, h1⟩ (hreal u him)
  · have hut : u < t := by
      rw [← htl] at hu
      exact ENNReal.coe_lt_coe.1 hu
    have := lt_of_exposed_stage hg hW hW0 hu (hreal u him) one_pos (hs.2.2.2 u hut)
    linarith

/-- **The landing almost surely along a run of the reflected word**, with the simple stage
property of node 2.8. -/
theorem ae_wland {k : ℝ} (hk : 0 < k) (hk4 : k < 4) {e : Experiment} {X : e.space → Stage}
    (hR : Runs k (wr k) e.law X) (hlaw : e.law.map X = stageLaw k (wr k)) :
    ∀ᵐ ω ∂e.law, WLand (X ω) ∧ SimpleStage (X ω) := by
  have hw := wr_ready hk hk4
  have h26 := IGBlueprint.n2_6 k (wr k) hk hw (wr_total_right hk) (wr_total_left hk4) 1
    (wr_greatest k)
  have h25 := IGBlueprint.n2_5 k (wr k) .right 1 hk hw.1 (wr_greatest k).1
    (by simp [Side.ray, Side.sign]) (wr_nearer hk) (wr_crit hk4)
  have h28 := IGBlueprint.n2_8 k (wr k) ⟨hk, hk4.le⟩ hw
  rw [← hlaw] at h26 h25 h28
  have hXa : AEMeasurable X e.law := hR.1.aemeasurable
  have h26' := ae_of_ae_map hXa h26
  have h25' := ae_of_ae_map hXa h25
  have h28' := ae_of_ae_map hXa h28
  obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
  haveI := hP
  have hnext : ∀ j, (wr k).xR (0 : Fin 2) < (wr k).xR j → (1 : ℝ) ≤ (wr k).xR j := by
    intro j hj
    have hR2 : (wr k).right.length = 2 := rfl
    rcases j with ⟨j, hj'⟩
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hj2 with rfl | rfl
    · exact absurd hj (lt_irrefl _)
    · show (1 : ℝ) ≤ 1
      exact le_rfl
  have hS : k / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => (wr k).xR i ≤ (wr k).xR (0 : Fin 2)),
      (wr k).ρR i := by
    rw [Finset.sum_filter]
    change k / 2 - 2 ≤ ∑ i : Fin 2, if (wr k).xR i ≤ 0 then (wr k).ρR i else 0
    rw [Fin.sum_univ_two]
    change k / 2 - 2 ≤ (if (0 : ℝ) ≤ 0 then avoid k else 0) + (if (1 : ℝ) ≤ 0 then -k / 2 else 0)
    rw [if_pos le_rfl, if_neg (by norm_num), add_zero]
    exact le_rfl
  have hgb := InteractingSLE.Sec5.GB7aAbove4.gb7aEvol_right_any (η := fun ω => (X ω).η) hk hw.1
    hE (by filter_upwards [hae] with ω hω using hω.2.1) hnext hS
  filter_upwards [h26', h25', h28', hgb, hE.2.2.2.2, hae] with ω h6 h5 h8 hg hp hfg
  refine ⟨wland_of hk hk4 (X ω) hp hfg.1 hfg.2 ?_ h5 h8 ?_, h8⟩
  · rcases h6 with h | h | h
    · norm_num at h
    · exact Or.inl h
    · exact Or.inr h
  · intro t ht y hy
    exact hg t ht y hy

/-! ### Reflection to the outgoing word -/

theorem length_atSide_wr (k : ℝ) (s : Side) :
    ((outgoing k).atSide s).length = ((wr k).atSide s.opp).length := by
  cases s <;> rfl

theorem evolves_refl_wr {q k : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : Ω → Drive} {B : ℝ≥0 → Ω → ℝ}
    (h : Evolves q (wr k) P 𝓕 X B) :
    Evolves q (outgoing k) P 𝓕 (N1_1.reflDrive ∘ X) (-B) := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2.reflect
  have hR2 : (wr k).right.length = 2 := rfl
  have hL1 : (wr k).left.length = 1 := rfl
  refine N1_1.evo_congr (xL := -(wr k).xR) (xR := -(wr k).xL)
    (ρL := (wr k).ρR) (ρR := (wr k).ρL) ?_ ?_ ?_ ?_ h2
  · funext i
    rcases i with ⟨j, hj⟩
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hj2 with rfl | rfl
    · show -(0 : ℝ) = 0
      simp
    · show -(1 : ℝ) = -1
      rfl
  · funext i
    rcases i with ⟨j, hj⟩
    obtain rfl : j = 0 := by omega
    show -(0 : ℝ) = 0
    simp
  · funext i
    rcases i with ⟨j, hj⟩
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hj2 with rfl | rfl <;> rfl
  · funext i
    rcases i with ⟨j, hj⟩
    obtain rfl : j = 0 := by omega
    rfl

theorem frozen_refl_wr {k : ℝ} {d : Drive} (h : d.frozen (wr k)) :
    (N1_1.reflDrive d).frozen (outgoing k) := by
  obtain ⟨hW, hV, hpad, hfr⟩ := h
  refine ⟨hW.neg, fun s i => (hV s.opp i).neg, fun s i hi => ?_, fun t ht => ?_⟩
  · rw [length_atSide_wr] at hi
    funext t
    show -d.V s.opp i t = 0
    rw [hpad s.opp i hi]
    simp
  · obtain ⟨h1, h2⟩ := hfr t ht
    exact ⟨by simp [N1_1.reflDrive, h1], fun s i => by simp [N1_1.reflDrive, h2]⟩

/-- **Reflected runs**: a run of `wr k` reflects to a run of the outgoing word. -/
theorem runs_refl {q k : ℝ} {e : Experiment} {X : e.space → Stage} (h : Runs q (wr k) e.law X) :
    Runs q (outgoing k) e.law (N1_1.reflStage ∘ X) := by
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := h
  refine ⟨N1_1.measurable_reflStage.comp hXm, ⟨F, -B, evolves_refl_wr hE⟩, ?_⟩
  filter_upwards [hae] with ω hω
  exact ⟨frozen_refl_wr hω.1, N1_1.generated_refl hω.2⟩

theorem injOn_refl {a : Stage} (h : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}) :
    InjOn (N1_1.reflStage a).η {t : ℝ≥0 | (t : ℝ≥0∞) < (N1_1.reflStage a).life} := by
  intro s hs t ht hst
  have hinj : Function.Injective InteractingSLE.LP.reflectC :=
    Function.LeftInverse.injective InteractingSLE.LP.reflectC_reflectC
  exact h hs ht (hinj hst)

/-- The landing statement of the reflected stage. -/
theorem land_refl {a : Stage} (h : WLand a) :
    (N1_1.reflStage a).life < ⊤ ∧ 0 < (N1_1.reflStage a).life ∧
      ((N1_1.reflStage a).η (N1_1.reflStage a).life.toNNReal).im = 0 ∧
      ((N1_1.reflStage a).η (N1_1.reflStage a).life.toNNReal).re < -1 ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < (N1_1.reflStage a).life → ((N1_1.reflStage a).η t).im = 0 →
        0 ≤ ((N1_1.reflStage a).η t).re := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hre : ∀ z : ℂ, (InteractingSLE.LP.reflectC z).re = -z.re := fun z => by
    simp [InteractingSLE.LP.reflectC]
  have him : ∀ z : ℂ, (InteractingSLE.LP.reflectC z).im = z.im := fun z => by
    simp [InteractingSLE.LP.reflectC]
  refine ⟨h1, h2, ?_, ?_, fun t ht hi => ?_⟩
  · show (InteractingSLE.LP.reflectC (a.η a.life.toNNReal)).im = 0
    rw [him]
    exact h3
  · show (InteractingSLE.LP.reflectC (a.η a.life.toNNReal)).re < -1
    rw [hre]
    linarith
  · have hi' : (InteractingSLE.LP.reflectC (a.η t)).im = 0 := hi
    rw [him] at hi'
    show 0 ≤ (InteractingSLE.LP.reflectC (a.η t)).re
    rw [hre]
    have := h5 t ht hi'
    linarith

/-! ### Node 15.6 -/

/-- **The outgoing chord lies in `Good`** almost surely. -/
theorem ae_good_run {K : ℝ} (hK : narrow K) :
    ∀ᵐ c ∂chordal (dual K) (outgoing (dual K)), c ∈ Good := by
  have hk : 0 < dual K := N15_6.dual_pos hK
  have hk4 : dual K < 4 := dual_lt_four hK
  have hw := wr_ready hk hk4
  obtain ⟨e, X, hR, -, hlaw₀⟩ : IsStageLaw (dual K) (wr (dual K)) (stageLaw (dual K) (wr (dual K))) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  have hlaw : e.law.map X = stageLaw (dual K) (wr (dual K)) := hlaw₀
  have hL := ae_wland hk hk4 hR hlaw
  have hR' := runs_refl hR
  rw [N6_3.chordal_eq_raw hk (N15_6.outgoing_ordered _) hR']
  refine (ae_map_iff (p := fun c => c ∈ Good)
    (PathMeasurable.measurable_path'.comp hR'.1).aemeasurable measurableSet_Good).2 ?_
  filter_upwards [hL, hR'.2.2] with ω hl hfg
  have hg : (N1_1.reflStage (X ω)).generated := hfg.2
  show Curve.ofRaw (PathMeasurable.raw (N1_1.reflStage (X ω))) ∈ Good
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)]
  obtain ⟨hfin, hpos, hti, htr, hra⟩ := land_refl hl.1
  exact Lands.path_good ⟨(PathMeasurable.good_of_generated hg).1, injOn_refl hl.2.1, hfin, hpos,
    hg.2.1, hg.2.2.1, hti, htr, hra⟩

/-- **The curve conjuncts of `landed`.** -/
theorem outgoing_curve_run {K : ℝ} (hK : narrow K) :
    ∀ᵐ c ∂chordal (dual K) (outgoing (dual K)), c.Simple ∧ c.start = pt 0 ∧
      c.finish ∈ realPt '' Iio (-1) ∧ c.run '' Ico 0 1 ⊆ half ∪ realPt '' Ici 0 := by
  filter_upwards [ae_good_run hK, N15_1.ae_start_ready (N15_6.dual_pos hK)
    (outgoing_ready (N15_6.dual_pos hK) (dual_lt_four hK))] with c hc h0
  exact ⟨hc.1.1.1, h0, hc.1.1.2, range_of_good hc⟩

/-- **Node 15.6.** -/
theorem n15_6_run (K : ℝ) (hK : narrow K) (z : ℝ) :
    HasLawOn (stripGff (dual K)) (stripFlow (dual K) z) (chordal (dual K) (outgoing (dual K))) ∧
      ∀ᵐ c ∂chordal (dual K) (outgoing (dual K)), landed c :=
  N15_6.n15_6_of_landed K hK z (ae_landed_of (outgoing_curve_run hK))

end IGBlueprint.Lib.N15_6P
