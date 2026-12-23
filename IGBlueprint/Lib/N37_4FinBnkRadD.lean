import IGBlueprint.Lib.N37_4FinBnkRadC
import IGBlueprint.Lib.N76_10FinStep
import IGBlueprint.Lib.N77_2FinNrm
import IGBlueprint.Lib.N20_1T

/-!
# Node 37.4, parts of `BankPath`: times after the first visit of a ball, and paths which are joined at a time

`rad_open`: if the radius to the tip is mapped off a compact set at the time `S`, this holds also shortly after `S`. `rad_pick`: so it holds at a
rational time at which the gap is open. `hitW K`: a measurable set of drivers which describes the visit of `K`. `joinW`: two drivers joined at a time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N20_1T (tipM measurable_tipM tipM_eq)

variable {W W' : Angle} {K : Set ℂ}

theorem rad_seg {a θ : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : (a : ℂ) * cis θ ∈ closure D := by
  rw [rad_mem_cl, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1, rad_norm_cis, mul_one]; exact ha.2

/-- The preimage of a compact set in the closed disk. -/
theorem rad_pre (hA : AllGen W) (S : ℝ≥0) (hK : IsCompact K) : IsCompact (closure D ∩ radialInv W S ⁻¹' K) := by
  have hcomp : IsCompact (closure D) := by rw [D, closure_ball (0 : ℂ) one_ne_zero]; exact isCompact_closedBall _ _
  exact hcomp.of_isClosed_subset ((hA.gen0 S).1.preimage_isClosed_of_isClosed isClosed_closure hK.isClosed) inter_subset_left

theorem rad_open (hA : AllGen W) (hK : IsCompact K) {S : ℝ≥0} (h : ∀ a ∈ Icc (0 : ℝ) 1, radialInv W S ((a : ℂ) * cis (W S)) ∉ K) :
    ∃ δ > 0, ∀ t : ℝ≥0, S ≤ t → (t : ℝ) < S + δ → ∀ a ∈ Icc (0 : ℝ) 1, radialInv W t ((a : ℂ) * cis (W t)) ∉ K := by
  have hseg : IsCompact ((fun a : ℝ => (a : ℂ) * cis (W S)) '' Icc 0 1) := isCompact_Icc.image (by fun_prop)
  have hdis : Disjoint ((fun a : ℝ => (a : ℂ) * cis (W S)) '' Icc 0 1) (closure D ∩ radialInv W S ⁻¹' K) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ h2
    exact h a ha h2.2
  obtain ⟨d, hd, hd2⟩ := hdis.exists_thickenings hseg (rad_pre hA S hK).isClosed
  set κ := min (1 / 4) (d / 42)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 4 := min_le_left _ _
  have hκ2 : κ ≤ d / 42 := min_le_right _ _
  obtain ⟨δ, hδ, hδW⟩ := Metric.continuousAt_iff.1 (hA.cont.continuousAt (x := S)) κ hκ
  refine ⟨min δ (κ ^ 2), by positivity, fun t hSt ht a ha hbad => ?_⟩
  have hosc : ∀ r ≤ t - S, |W (S + r) - W S| ≤ κ := fun r hr => by
    have h1 : dist (S + r) S < δ := by
      rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, NNReal.abs_eq]
      have : (r : ℝ) ≤ t - S := by rw [← NNReal.coe_sub hSt]; exact hr
      linarith [min_le_left δ (κ ^ 2)]
    have h2 := hδW h1
    rw [Real.dist_eq] at h2
    exact h2.le
  have hnear := N76_10Fin.near hA.cont (s := S) (c := t - S) hκ hκ1
    (by rw [NNReal.coe_sub hSt]; linarith [min_le_right δ (κ ^ 2)]) hosc
  have hv := rad_seg (θ := W t) ha
  obtain ⟨h1, h2⟩ := rad_add hA hSt hv
  set v := (a : ℂ) * cis (W t)
  have h3 : ‖radialInv (shiftW W S) (t - S) v - v‖ ≤ 20 * κ := by
    have hc : ContinuousOn (fun z => ‖radialInv (shiftW W S) (t - S) z - z‖) (closure D) :=
      ((hA.gen S (t - S)).1.sub continuousOn_id).norm
    exact le_on_closure hnear hc continuousOn_const hv
  have h4 : ‖v - (a : ℂ) * cis (W S)‖ ≤ κ := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1]
    have h5 := N20_1T.norm_cis_sub_le (W t) (W S)
    have h6 := hosc (t - S) le_rfl
    rw [add_tsub_cancel_of_le hSt] at h6
    nlinarith [norm_nonneg (cis (W t) - cis (W S)), ha.1, ha.2]
  rw [h2] at hbad
  refine disjoint_left.1 hd2 (mem_thickening_iff.2 ⟨_, ⟨a, ha, rfl⟩, ?_⟩) (self_subset_thickening hd _ ⟨h1, hbad⟩)
  rw [dist_eq_norm]
  have := norm_sub_le_norm_sub_add_norm_sub (radialInv (shiftW W S) (t - S) v) v ((a : ℂ) * cis (W S))
  linarith

/-- **The choice of a rational time.** -/
theorem rad_pick {r : Radial} (hA : AllGen r.W) (hG : Continuous r.oneGap) (hocc : ∀ t, noCollisionTime r.oneGap t) (hK : IsCompact K) {S : ℝ≥0}
    (h : ∀ a ∈ Icc (0 : ℝ) 1, radialInv r.W S ((a : ℂ) * cis (r.W S)) ∉ K) (hS : ∀ t ≤ S, r.tip t ∉ K) :
    ∃ p : ℚ, (∀ t ≤ (p : ℝ).toNNReal, r.tip t ∉ K) ∧ r.oneGap (p : ℝ).toNNReal ∈ Ioo 0 (2 * π) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, radialInv r.W (p : ℝ).toNNReal ((a : ℂ) * cis (r.W (p : ℝ).toNNReal)) ∉ K := by
  obtain ⟨δ, hδ, h1⟩ := rad_open hA hK h
  have htc : Continuous r.tip := hA.tip0
  obtain ⟨δ', hδ', h2⟩ := Metric.isOpen_iff.1 (hK.isClosed.isOpen_compl.preimage htc) S (hS S le_rfl)
  set b := min δ δ'
  have hb : 0 < b := lt_min hδ hδ'
  let O : Set ℝ := Ioo (S : ℝ) (S + b) ∩ (fun t : ℝ => r.oneGap t.toNNReal) ⁻¹' Ioo 0 (2 * π)
  have hO : IsOpen O := isOpen_Ioo.inter (isOpen_Ioo.preimage (hG.comp continuous_real_toNNReal))
  have hS0 : (0 : ℝ) ≤ S := S.2
  have hne : O.Nonempty := by
    let T : ℝ≥0 := S + b.toNNReal
    have hT : (T : ℝ) = S + b := by simp [T, hb.le]
    have hsub : Ioo (S : ℝ) (S + b) ⊆ Icc (0 : ℝ) T := fun x hx => ⟨hS0.trans hx.1.le, by rw [hT]; exact hx.2.le⟩
    have hpos : (volume.restrict (Icc (0 : ℝ) T)) (Ioo (S : ℝ) (S + b)) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsub, Real.volume_Ioo]
      simp [hb]
    by_contra hn
    refine hpos (measure_eq_zero_iff_ae_notMem.2 ((hocc T).1.mono fun u hu huO => hn ⟨u, huO, hu⟩))
  obtain ⟨u, hu⟩ := hne
  obtain ⟨p, hp⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hO ⟨u, hu⟩
  have hp0 : (0 : ℝ) ≤ p := hS0.trans hp.1.1.le
  have hpc : (((p : ℝ).toNNReal : ℝ≥0) : ℝ) = p := Real.coe_toNNReal _ hp0
  refine ⟨p, fun t ht => ?_, hp.2, h1 _ (NNReal.coe_le_coe.1 (by rw [hpc]; exact hp.1.1.le)) (by
    rw [hpc]; linarith [hp.1.2, min_le_left δ δ'])⟩
  rcases le_total t S with h3 | h3
  · exact hS t h3
  · refine h2 ?_
    have h4 : (t : ℝ) ≤ p := by rw [← hpc]; exact ht
    rw [mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h3))]
    linarith [hp.1.2, min_le_right δ δ']

/-! ### A measurable form of the visit -/

/-- The drivers whose tip comes to `K`, read at rational times. -/
def hitW (K : Set ℂ) : Set (ℝ≥0 → ℝ) :=
  {g | ∃ n : ℕ, ∀ k : ℕ, ∃ u : ℚ, (u : ℝ).toNNReal ≤ n ∧ tipM (u : ℝ).toNNReal g ∈ thickening (1 / ((k : ℝ) + 1)) K}

theorem measurableSet_hitW : MeasurableSet (hitW K) := by
  have e : hitW K = ⋃ n : ℕ, ⋂ k : ℕ, ⋃ u : ℚ, {g | (u : ℝ).toNNReal ≤ (n : ℝ≥0) ∧ tipM (u : ℝ).toNNReal g ∈ thickening (1 / ((k : ℝ) + 1)) K} := by
    ext g; simp [hitW]
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun u =>
    (MeasurableSet.const _).inter (measurable_tipM _ isOpen_thickening.measurableSet)

theorem mem_hitW (hc : Continuous W) (hg : ∀ t, diskGenerated W t) (ht : Continuous (radialTip W)) (hK : IsCompact K) :
    W ∈ hitW K ↔ ∃ t, radialTip W t ∈ K := by
  have e : ∀ u : ℚ, tipM (u : ℝ).toNNReal W = radialTip W (u : ℝ).toNNReal := fun u => tipM_eq hc (hg _)
  constructor
  · rintro ⟨n, hn⟩
    by_contra! hno
    have h1 : IsCompact (radialTip W '' Icc 0 (n : ℝ≥0)) := isCompact_Icc.image ht
    have h2 : Disjoint (radialTip W '' Icc 0 (n : ℝ≥0)) K := by
      refine disjoint_left.2 ?_
      rintro _ ⟨t, -, rfl⟩; exact hno t
    obtain ⟨d, hd, hd2⟩ := h2.exists_thickenings h1 hK.isClosed
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hd
    obtain ⟨u, hu, hu2⟩ := hn k
    rw [e] at hu2
    exact disjoint_left.1 hd2 (self_subset_thickening hd _ ⟨_, ⟨bot_le, hu⟩, rfl⟩) (thickening_mono hk.le _ hu2)
  · rintro ⟨t, htK⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
    refine ⟨n, fun k => ?_⟩
    have ho : IsOpen (Iio (n : ℝ) ∩ (fun u : ℝ => radialTip W u.toNNReal) ⁻¹' thickening (1 / ((k : ℝ) + 1)) K) :=
      isOpen_Iio.inter (isOpen_thickening.preimage (ht.comp continuous_real_toNNReal))
    obtain ⟨u, hu⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ho
      ⟨t, hn, by simpa using self_subset_thickening (by positivity) _ htK⟩
    refine ⟨u, Real.toNNReal_le_iff_le_coe.2 (by
      have h1 : (u : ℝ) < n := hu.1
      simpa using h1.le), ?_⟩
    rw [e]; exact hu.2

/-! ### Drivers joined at a time -/

/-- The driver `a` up to the time `T`, then the driver `b`. -/
def joinW (T : ℝ≥0) (a b : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := fun u => if u ≤ T then a u else b (u - T)

theorem measurable_joinW (T : ℝ≥0) : Measurable fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) => joinW T p.1 p.2 := by
  refine measurable_pi_iff.2 fun u => ?_
  unfold joinW
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

theorem joinW_self (T : ℝ≥0) (W : Angle) : joinW T (fun s => W (min T s)) (fun t => W (T + t)) = W := by
  funext u
  unfold joinW
  split_ifs with h
  · exact congrArg W (min_eq_right h)
  · exact congrArg W (add_tsub_cancel_of_le (not_le.1 h).le)

/-- The flow of joined drivers. -/
theorem joinW_flow (hA : AllGen W) (hA' : AllGen W') {T : ℝ≥0} (h0 : W' 0 = W T) :
    let g := joinW T (fun s => W (min T s)) W'
    Continuous g ∧ (∀ t, diskGenerated g t) ∧ Continuous (radialTip g) ∧ (∀ t ≤ T, radialTip g t = radialTip W t) ∧
      ∀ t, radialTip g (T + t) = radialInv W T (radialTip W' t) := by
  intro g
  have h1 : ∀ u ≤ T, g u = W u := fun u hu => by simp only [g, joinW, ite_eq_left hu, min_eq_right hu]
  have h2 : ∀ u, g (T + u) = W' u := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    · rw [add_zero, h1 T le_rfl, h0]
    · have : ¬ T + u ≤ T := by simpa using hu
      simp only [g, joinW, ite_eq_right this, add_tsub_cancel_left]
  have hc : Continuous g := by
    refine Continuous.if_le (hA.cont.comp (continuous_const.min continuous_id)) (hA'.cont.comp (continuous_id.sub continuous_const)) continuous_id
      continuous_const fun u hu => ?_
    have hu' : u = T := hu
    simp [hu', h0]
  have hs : shiftW g T = W' := funext h2
  have hgT : ∀ t ≤ T, diskGenerated g t := fun t ht => N77_2Fin.gen_congr (fun u hu => by rw [h1 u (hu.trans ht)]) (hA.gen0 t)
  have hgs : ∀ t, diskGenerated g (T + t) := fun t => RadSew.diskGenerated_add hc (hgT T le_rfl) fun t' _ => by rw [hs]; exact hA'.gen0 t'
  have hinv : radialInv g T = radialInv W T := N77_2Fin.inv_congr' fun u hu => by rw [h1 u hu]
  have ht1 : ∀ t ≤ T, radialTip g t = radialTip W t := fun t ht => N77_2Fin.tip_congr' fun u hu => by rw [h1 u (hu.trans ht)]
  have ht2 : ∀ t, radialTip g (T + t) = radialInv W T (radialTip W' t) := fun t => by
    have := RadSew.radialTip_add hc (s := T) (r := t) (hgT T le_rfl).1 (by rw [hs]; exact (hA'.gen0 t).1)
    rw [this, hs, hinv]
  refine ⟨hc, fun t => ?_, ?_, ht1, ht2⟩
  · rcases le_total t T with h | h
    · exact hgT t h
    · rw [← add_tsub_cancel_of_le h]; exact hgs _
  · have h3 : ContinuousOn (radialTip g) (Iic T) := hA.tip0.continuousOn.congr fun t ht => ht1 t ht
    have h4 : ContinuousOn (radialTip g) (Ici T) := by
      have h5 : Continuous fun t : ℝ≥0 => radialInv W T (radialTip W' (t - T)) :=
        (hA.gen0 T).1.comp_continuous (hA'.tip0.comp (continuous_id.sub continuous_const)) fun t => RadSew.tip_mem_closure hA'.cont (hA'.gen0 _)
      refine h5.continuousOn.congr fun t ht => ?_
      have := ht2 (t - T)
      rwa [add_tsub_cancel_of_le (show T ≤ t from ht)] at this
    have h6 := h3.union_of_isClosed h4 isClosed_Iic isClosed_Ici
    rwa [Iic_union_Ici, continuousOn_univ] at h6

end IGBlueprint.Lib.N37_4Fin
