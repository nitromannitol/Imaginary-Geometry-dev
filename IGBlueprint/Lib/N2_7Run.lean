import IGBlueprint.Lib.N2_7Life
import IGBlueprint.Lib.N2_5Every
import IGBlueprint.Lib.N2_5NoDefect
import InteractingSLE.Spec.Sec5.GB7aAbove4
import InteractingSLE.Spec.Supplement.G12Max

/-!
# Node 2.7 on every run

A right mark `x = x_k > 0` that is the farthest mark swallowed at its swallowing time `t`, with
`crit q < cum x`, `-2 < cum x` and the nearer cumulatives above `-2`, satisfies
`cum x < avoid q` almost surely. Suppose instead `avoid q ≤ cum x`.

* At `t` the coordinate `V_k` meets the driver (`N2_7Life.ae_contact`), while every farther mark is
  still exposed at `t` (it is not swallowed at `t`), so its coordinate stays strictly right of the
  driver (`gap_pos_of_exposed`).
* Hence `t` is strictly before the lifetime (`lt_life`): at the lifetime the colliding right group
  would be the marks up to `x`, of weight `cum x > -2`, against the threshold condition of the path.
* At a collision before the lifetime the tip `η t` is a real point `z ≥ x`
  (Leo's `IsLoewnerTraceLT.exists_tip_real_of_collision_right`, `tip_of_collision`), and `z` lies
  below every farther mark, since an exposed point is not on the trace (`lt_of_exposed`).
* `z = x` is excluded by node 2.5 on the runs (`N2_5.ae_ne_of_runs`,
  `N2_5.ae_ne_of_runs_uncovered_good`), and `z` between `x` and the next mark by Leo's Lemma GB7a
  (`Sec5.GB7aAbove4.gb7aEvol_right_any`, every `κ > 0`), which needs `κ/2 - 2 ≤ cum x`.

`core_runs` is the hypothesis of `N2_7Life.core_of_runs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_7Run

open IGBlueprint IGBlueprint.Lib.N2_6 IGBlueprint.Lib.N2_7 IGBlueprint.Lib.N2_7Contact
  InteractingSLE InteractingSLE.MartChar.RealFlow

/-! ### Deterministic facts -/

theorem le_at {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g) {t : ℝ≥0} (ht : 0 < t)
    (h : ∀ s : ℝ≥0, s < t → f s ≤ g s) : f t ≤ g t := by
  have hcl : IsClosed {s : ℝ≥0 | f s ≤ g s} := isClosed_le hf hg
  have hmem : t ∈ closure (Iio t) := by
    rw [closure_Iio' (a := t) ⟨0, ht⟩]
    exact Set.mem_Iic.2 le_rfl
  exact hcl.closure_subset_iff.2 (fun s hs => h s hs) hmem

/-- Exposure is an up-set in the point. -/
theorem exposed_of_le (a : Drive) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) {v : ℝ≥0} (h : a.exposed x v) : a.exposed y v := by
  have hwc : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  have hx' : a.W 0 < x := by rw [hW0]; exact hx
  have hy' : a.W 0 < y := lt_of_lt_of_le hx' hxy
  exact (exposed_iff_alive a hW hy' v).2 (((exposed_iff_alive a hW hx' v).1 h).of_le hwc hxy v.2)

/-- **An exposed mark is strictly right of the driver**, its equation being assumed only before
`t`. -/
theorem gap_pos_of_exposed (a : Drive) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {V : ℝ≥0 → ℝ} (hVc : Continuous V) {x : ℝ} (hx : 0 < x) (hV0 : V 0 = x) {t : ℝ≥0}
    (hle : ∀ s : ℝ≥0, s < t → a.W s ≤ V s)
    (hV : ∀ s : ℝ≥0, s < t → V s = x + ∫ r in (0 : ℝ)..s, 2 / gapF V a.W r)
    (hint : ∀ s : ℝ≥0, s < t → IntervalIntegrable (fun r => 2 / gapF V a.W r) volume 0 s)
    (hexp : a.exposed x t) : a.W t < V t := by
  have hbefore : ∀ s : ℝ≥0, s < t → a.W s < V s := fun s hs =>
    lt_of_le_of_ne (hle s hs) fun he =>
      not_exposed_of_contact_local a hW hW0 hVc hx hV0 (fun u hu => hV u (lt_of_le_of_lt hu hs))
        (hint s hs) he.symm (exposed_mono a hexp hs.le)
  rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with h0 | ht0
  · rw [← h0, hV0, hW0]; exact hx
  have ht0' : (0 : ℝ) < t := NNReal.coe_pos.2 ht0
  have hwc : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  have hx' : a.W 0 < x := by rw [hW0]; exact hx
  have hA : Alive a.realDriver x t := (exposed_iff_alive a hW hx' t).1 hexp
  have hX := hA.isPosSol hwc
  have hfc : Continuous (gapF V a.W) :=
    (hVc.comp continuous_real_toNNReal).sub (hW.comp continuous_real_toNNReal)
  have hpos : ∀ s : ℝ, 0 ≤ s → s < t → IsPosSol a.realDriver x s (gapF V a.W) := by
    intro s hs0 hst
    refine ⟨hfc.continuousOn, fun r hr => ?_⟩
    have hrt : r.toNNReal < t := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr.1]; exact hr.2.trans_lt hst
    refine ⟨?_, ?_⟩
    · show 0 < V r.toNNReal - a.W r.toNNReal
      exact sub_pos.2 (hbefore _ hrt)
    · have h := hV _ hrt
      rw [Real.coe_toNNReal _ hr.1] at h
      show V r.toNNReal - a.W r.toNNReal =
        x - a.W r.toNNReal + ∫ u in (0 : ℝ)..r, 2 / gapF V a.W u
      rw [h]; ring
  have heqO : EqOn (gapF V a.W) (cflow a.realDriver x) (Ico 0 (t : ℝ)) := fun r hr =>
    isPosSol_unique hwc (hpos r hr.1 hr.2) (hX.mono hr.2.le) hr.1 ⟨hr.1, le_rfl⟩
  have hcl := heqO.of_subset_closure hfc.continuousOn hX.1 Ico_subset_Icc_self
    (fun z hz => by rw [closure_Ico ht0'.ne]; exact hz)
  have h1 := hcl ⟨t.coe_nonneg, le_rfl⟩
  have h2 := hA.cflow_pos hwc ⟨t.coe_nonneg, le_rfl⟩
  have h3 : 0 < gapF V a.W (t : ℝ) := by rw [h1]; exact h2
  change 0 < V (t : ℝ).toNNReal - a.W (t : ℝ).toNNReal at h3
  rw [Real.toNNReal_coe] at h3
  linarith

section Path

variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞}

/-- **A collision of the outer group of weight above `-2` happens before the lifetime.** -/
theorem lt_life (h : Sec2.IsForcePath xL xR ρL ρR w vL vR ζ) (hord : IsOrderedForceWord xL xR)
    (hwc : Continuous w) (hLc : ∀ i, Continuous (vL i)) (hRc : ∀ j, Continuous (vR j))
    {k : Fin nR} (hxk : 0 < xR k) {t : ℝ≥0} (ht0 : 0 < t) (htζ : (t : ℝ≥0∞) ≤ ζ)
    (hk : vR k t = w t) (hbey : ∀ j, xR k < xR j → vR j t ≠ w t)
    (hS : -2 < ∑ j ∈ Finset.univ.filter (fun j => xR j ≤ xR k), ρR j) : (t : ℝ≥0∞) < ζ := by
  refine lt_of_le_of_ne htζ fun heq => ?_
  have hlt : ∀ s : ℝ≥0, s < t → (s : ℝ≥0∞) < ζ := fun s hs => heq ▸ ENNReal.coe_lt_coe.2 hs
  have hT : Tendsto (fun s => (w s, fun i => vL i s, fun i => vR i s)) (𝓝[<] t)
      (𝓝 (w t, fun i => vL i t, fun i => vR i t)) := by
    have hc : Continuous (fun s => (w s, fun i => vL i s, fun i => vR i s)) :=
      hwc.prodMk ((continuous_pi hLc).prodMk (continuous_pi hRc))
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hthr := h.threshold_of_tendsto ht0 heq hT
  have hL : ∑ i ∈ Finset.univ.filter (fun i => vL i t = w t), ρL i = 0 := by
    refine Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 ?_
    have h1 : vL i t ≤ xL i :=
      le_at (hLc i) continuous_const ht0 fun s hs => h.vL_le_xL (hlt s hs) i
    have h2 : xR k ≤ vR k t :=
      le_at continuous_const (hRc k) ht0 fun s hs => h.xR_le_vR (hlt s hs) k
    have h3 := hord.2.1 i
    intro he
    linarith
  have hR : Finset.univ.filter (fun j => vR j t = w t) =
      Finset.univ.filter (fun j => xR j ≤ xR k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro he
      by_contra hlt'
      exact hbey j (lt_of_not_ge hlt') he
    · intro hjk
      have h1 : w t ≤ vR j t := le_at hwc (hRc j) ht0 fun s hs => h.w_le_vR (hlt s hs) j
      have h2 : vR j t ≤ vR k t := le_at (hRc j) (hRc k) ht0 fun s hs =>
        Sec2.le_of_forceEq_right (τ := ζ) (w := w) (u := vR k) (v := vR j) (x := xR j)
          (y := xR k) hjk (h.continuousOn_vR k) (h.continuousOn_vR j) (fun ht => h.vR_eq ht k)
          (fun ht => h.vR_eq ht j) (fun ht => h.intervalIntegrable_forceR ht k)
          (fun ht => h.intervalIntegrable_forceR ht j) (fun ht => h.w_le_vR ht k)
          (h.volume_collisionR k) (hlt s hs)
      linarith
  rcases hthr with h1 | h1
  · rw [hL] at h1; linarith
  · rw [hR] at h1; linarith

end Path

/-- **The tip at a collision before the lifetime** is a real point `z ≥ x`. -/
theorem tip_of_collision {w v : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {η : ℝ≥0 → ℂ} {x : ℝ}
    (hη : IsGeneratingTrace w ζ η) (hwc : Continuous w) (hw0 : w 0 = 0)
    (hvc : ContinuousOn v {s | (s : ℝ≥0∞) < ζ}) (hwc' : ContinuousOn w {s | (s : ℝ≥0∞) < ζ})
    (hint : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ →
      IntervalIntegrable (fun r : ℝ => (w r.toNNReal - v r.toNNReal)⁻¹) volume 0 s)
    (heq : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ →
      v s = x + ∫ r in (0 : ℝ)..s, 2 / (v r.toNNReal - w r.toNNReal))
    (hnull : volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = v s.toNNReal} = 0)
    (hle : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ → w s ≤ v s) (hv0 : v 0 = x)
    {t : ℝ≥0} (htζ : (t : ℝ≥0∞) < ζ) (hvt : v t = w t) :
    ∃ T₂ : ℝ≥0, t < T₂ ∧
      IsLoewnerTraceLT (fun s : ℝ => w s.toNNReal) T₂ (fun s : ℝ => η s.toNNReal) ∧
      ∃ z : ℝ, η t = z ∧ x ≤ z := by
  obtain ⟨T₂, htT, hTζ⟩ : ∃ T₂ : ℝ≥0, t < T₂ ∧ (T₂ : ℝ≥0∞) ≤ ζ := by
    rcases eq_or_ne ζ ⊤ with h | h
    · exact ⟨t + 1, lt_add_one t, by rw [h]; exact le_top⟩
    · refine ⟨ζ.toNNReal, ?_, ENNReal.coe_toNNReal_le_self⟩
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal h]
      exact htζ
  have hUw : ∀ s : ℝ, 0 ≤ s → s < T₂ → (fun s : ℝ => w s.toNNReal) s = w s.toNNReal :=
    fun _ _ _ => rfl
  have hηR := GB7a.isLoewnerTraceLT_of_agree hη hTζ hUw
  have htT' : (t : ℝ) < T₂ := NNReal.coe_lt_coe.2 htT
  obtain ⟨hc, hue, hi, hn⟩ := GB7a.centredPkg hwc' hvc hint heq hnull hTζ hUw t.coe_nonneg htT'
  have hnn : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ v s.toNNReal - w s.toNNReal := fun s hs =>
    sub_nonneg.2 (hle _ (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Sec2.toNNReal_le_of_mem_Icc hs)) htζ))
  have hgt : v (t : ℝ).toNNReal - w (t : ℝ).toNNReal = 0 := by
    rw [Real.toNNReal_coe, hvt, sub_self]
  have hW0' : (fun s : ℝ => w s.toNNReal) 0 = 0 := by
    show w (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hw0]
  obtain ⟨z, hz, hz0, -⟩ := hηR.exists_tip_real_of_collision_right
    (hwc.comp continuous_real_toNNReal) hW0' t.coe_nonneg htT' hc hnn hue hi hn hgt
  refine ⟨T₂, htT, hηR, z, ?_, ?_⟩
  · simpa using hz
  · have h0 : v (0 : ℝ).toNNReal - w (0 : ℝ).toNNReal ≤ z := hz0
    rw [Real.toNNReal_zero, hv0, hw0, sub_zero] at h0
    exact h0

/-- **A real tip lies below every exposed point.** -/
theorem lt_of_exposed {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {T₂ : ℝ} {η : ℝ → ℂ}
    (hη : IsLoewnerTraceLT W T₂ η) {t : ℝ} (ht : 0 ≤ t) (htT : t < T₂) {z y : ℝ}
    (hz : η t = z) (hy : 0 < y) {u : ℝ → ℂ} (hu : QuantumZipper.IsForwardSol W (y : ℂ) t u) :
    z < y := by
  by_contra hle
  push Not at hle
  have hA : Alive W y t := alive_of_isForwardSol ht (by rw [hW0]; exact hy) hu
  obtain ⟨v, hv⟩ := isForwardSol_of_alive (hA.of_le hW hle ht)
  exact hη.ofReal_not_mem_image_of_isForwardSol hW hW0 ht htT hv ⟨t, ⟨ht, le_rfl⟩, hz⟩

/-- The right cumulative at a right mark, as a filtered sum. -/
theorem cum_eq {w : Word} (hw : w.ordered) (k : Fin w.right.length) :
    w.cum .right (w.xR k) = ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ w.xR k), w.ρR i := by
  rw [Finset.sum_filter]
  show (∑ i : Fin w.right.length, if |w.xR i| ≤ w.xR k then w.ρR i else 0) = _
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  rw [abs_of_nonneg (hw.2.2.2 i)]

/-! ### One path -/

/-- **Node 2.7 along one path**, given the contact property and the two non-visit properties. -/
theorem path_core {q : ℝ} {w : Word} (hw : w.ordered) (a : Stage) {b : ℝ≥0 → ℝ}
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (fun i t => a.toDrive.left w i t)
      (fun i t => a.toDrive.right w i t) b a.life)
    (hfr : a.toDrive.frozen w) (hgen : a.generated)
    (E0 : ∀ i : Fin w.right.length, 0 < w.xR i → ∀ t : ℝ≥0, a.toDrive.swallows (w.xR i) t →
      a.V .right i t = a.W t ∧ ∀ v : ℝ≥0, v < t → a.W v < a.V .right i v)
    (E1 : ∀ (k : Fin w.right.length) (r : ℚ), (∀ j, w.xR k < w.xR j → (r : ℝ) ≤ w.xR j) →
      q / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ w.xR k), w.ρR i →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ∀ y ∈ Ioo (w.xR k) (r : ℝ), a.η t ≠ (y : ℂ))
    (E2 : ∀ k : Fin w.right.length, 0 < w.xR k → w.nearerLegal .right (w.xR k) →
      crit q < w.cum .right |w.xR k| → ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → a.η t ≠ (w.xR k : ℂ))
    (x : ℝ) (t : ℝ≥0) (hl : LastSw a.toDrive w .right x t) (hn : w.nearerLegal .right x)
    (hx : 0 < x) (h1 : crit q < w.cum .right x) (h2 : -2 < w.cum .right x) :
    w.cum .right x < avoid q := by
  by_contra hc
  push Not at hc
  obtain ⟨k, rfl⟩ := N2_7Life.mem_sites_right.1 hl.1
  have hfp := hp.isForcePath
  have hWc : Continuous a.W := hfr.1
  have hW0 : a.W 0 = 0 := hfp.w_zero
  have ht0 : 0 < t := pos_iff_ne_zero.2 hl.2.1.1
  have htl : (t : ℝ≥0∞) ≤ a.life := hl.2.1.2.1
  have hlt : ∀ s : ℝ≥0, s < t → (s : ℝ≥0∞) < a.life := fun s hs =>
    lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hs) htl
  have hcum := cum_eq hw k
  obtain ⟨hkt, -⟩ := E0 k hx t hl.2.1
  -- the farther marks are exposed at `t`, hence strictly right of the driver
  have hexpB : ∀ j, w.xR k < w.xR j → a.toDrive.exposed (w.xR j) t := by
    intro j hj
    by_contra hne
    have hsw : a.toDrive.swallows (w.xR j) t := ⟨hl.2.1.1, htl, hne, fun v hv =>
      exposed_of_le a.toDrive hWc hW0 hx hj.le (hl.2.1.2.2.2 v hv)⟩
    have h := hl.2.2 (w.xR j) (N2_7Life.mem_sites_right.2 ⟨j, rfl⟩) hsw
    rw [abs_of_pos (hx.trans hj), abs_of_pos hx] at h
    linarith
  have hgapB : ∀ j, w.xR k < w.xR j → a.W t < a.V .right j t := fun j hj =>
    gap_pos_of_exposed a.toDrive hWc hW0 (hfr.2.1 .right j) (hx.trans hj) (hfp.vR_zero j)
      (fun s hs => hfp.w_le_vR (hlt s hs) j) (fun s hs => hfp.vR_eq (hlt s hs) j)
      (fun s hs => hfp.intervalIntegrable_forceR (hlt s hs) j) (hexpB j hj)
  -- the collision is before the lifetime
  have htlt : (t : ℝ≥0∞) < a.life :=
    lt_life hfp hw hWc (fun i => hfr.2.1 .left i) (fun j => hfr.2.1 .right j) hx ht0 htl hkt
      (fun j hj => (hgapB j hj).ne') (by rw [← hcum]; exact h2)
  -- the tip
  obtain ⟨T₂, htT, hηR, z, hz, hzx⟩ := tip_of_collision hgen.1 hWc hW0 (hfp.continuousOn_vR k)
    hfp.continuousOn_w (fun s hs => hfp.integrable_gapR hs k) (fun s hs => hfp.vR_eq hs k)
    (hfp.volume_collisionR k) (fun s hs => hfp.w_le_vR hs k) (hfp.vR_zero k) htlt hkt
  have htT' : (t : ℝ) < T₂ := NNReal.coe_lt_coe.2 htT
  have hzR : (fun s : ℝ => a.η s.toNNReal) (t : ℝ) = z := by
    simp only [Real.toNNReal_coe]; exact hz
  have hzB : ∀ j, w.xR k < w.xR j → z < w.xR j := fun j hj => by
    obtain ⟨u, hu⟩ := hexpB j hj
    exact lt_of_exposed (hWc.comp continuous_real_toNNReal)
      (by show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, hW0]) hηR t.coe_nonneg htT' hzR
      (hx.trans hj) hu
  rcases hzx.eq_or_lt with hzeq | hzgt
  · -- the tip is the mark: node 2.5
    refine E2 k hx hn (by rw [abs_of_pos hx]; exact h1) t htl ?_
    rw [hz, ← hzeq]
  · -- the tip is between the mark and the next one: Lemma GB7a
    set s : Finset ℝ := insert (z + 1)
      ((Finset.univ.filter fun j => w.xR k < w.xR j).image w.xR) with hs
    have hsne : s.Nonempty := Finset.insert_nonempty _ _
    have hzm : z < s.min' hsne := by
      refine (Finset.lt_min'_iff s hsne).2 fun y hy => ?_
      rcases Finset.mem_insert.1 hy with rfl | hy
      · linarith
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
        exact hzB j (Finset.mem_filter.1 hj).2
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hzm
    have hr : ∀ j, w.xR k < w.xR j → (r : ℝ) ≤ w.xR j := fun j hj =>
      hr2.le.trans (Finset.min'_le s _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))))
    have hS : q / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ w.xR k), w.ρR i := by
      rw [← hcum]; exact hc
    exact E1 k r hr hS t htl z ⟨hzgt, hr1⟩ hz

/-! ### The runs -/

/-- **The hypothesis of `N2_7Life.core_of_runs`.** -/
theorem core_runs {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) :
    ∀ (e : Experiment) (X : e.space → Stage), Runs q w e.law X →
      ∀ᵐ ω ∂e.law, ∀ (x : ℝ) (t : ℝ≥0), LastSw (X ω).toDrive w .right x t →
        w.nearerLegal .right x → 0 < x → crit q < w.cum .right x → -2 < w.cum .right x →
        w.cum .right x < avoid q := by
  intro e X hR
  have h0 := N2_7Life.ae_contact hR
  have E2 : ∀ᵐ ω ∂e.law, ∀ k : Fin w.right.length, 0 < w.xR k →
      w.nearerLegal .right (w.xR k) → crit q < w.cum .right |w.xR k| →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (w.xR k : ℂ) := by
    rw [ae_all_iff]
    intro k
    by_cases hA : 0 < w.xR k ∧ w.nearerLegal .right (w.xR k) ∧ crit q < w.cum .right |w.xR k|
    · obtain ⟨hk0, hkn, hkc⟩ := hA
      have hsep : w.xR k ∈ Side.right.ray := by simpa [Side.ray, Side.sign] using hk0
      by_cases hcov : ∃ y ∈ w.sites .right, |y| < |w.xR k|
      · filter_upwards [N2_5.ae_ne_of_runs hq hw hsep hcov hkn hkc hR] with ω hω _ _ _
        exact hω
      · filter_upwards [N2_5.ae_ne_of_runs_uncovered_good N2_5.seedNoDefect hq hw hsep hcov hkc hR]
          with ω hω _ _ _
        exact hω
    · exact Eventually.of_forall fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hA
  obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
  have := hP
  have E1 : ∀ᵐ ω ∂e.law, ∀ (k : Fin w.right.length) (r : ℚ),
      (∀ j, w.xR k < w.xR j → (r : ℝ) ≤ w.xR j) →
      q / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ w.xR k), w.ρR i →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → ∀ y ∈ Ioo (w.xR k) (r : ℝ), (X ω).η t ≠ (y : ℂ) := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro r
    by_cases hA : ∀ j, w.xR k < w.xR j → (r : ℝ) ≤ w.xR j
    · by_cases hB : q / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ w.xR k), w.ρR i
      · filter_upwards [Sec5.GB7aAbove4.gb7aEvol_right_any (η := fun ω => (X ω).η) hq hw hE
          (by filter_upwards [hae] with ω hω using hω.2.1) hA hB] with ω hω _ _
        exact hω
      · exact Eventually.of_forall fun ω _ hB' => absurd hB' hB
    · exact Eventually.of_forall fun ω hA' => absurd hA' hA
  filter_upwards [h0, E1, E2, hE.2.2.2.2, hae] with ω e0 e1 e2 hp hfg
  exact path_core hw (X ω) hp hfg.1 hfg.2 e0 e1 e2

end IGBlueprint.Lib.N2_7Run
