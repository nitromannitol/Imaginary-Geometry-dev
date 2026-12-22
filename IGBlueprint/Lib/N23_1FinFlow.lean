import IGBlueprint.Lib.N23_1CoverSew
import IGBlueprint.Lib.N23_1CoverTip

/-! The lifted inverse transitions between two capacity times of one
radial driver, their composition rule and their uniform closeness to the
identity on short windows. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew

/-- All restarts of the driver at all real capacity times are generated
by continuous curves. -/
structure AllGen (W : Angle) : Prop where
  cont : Continuous W
  gen : ∀ s t, diskGenerated (shiftW W s) t
  tip : ∀ s, Continuous (radialTip (shiftW W s))

/-- The lifted inverse transition from time `v` back to time `u`. -/
def coverStep (W : Angle) (u v : ℝ≥0) : ℂ → ℂ := radialCoverInv (shiftW W u) (v-u)

theorem shiftW_shiftW (W : Angle) (u a : ℝ≥0) : shiftW (shiftW W u) a = shiftW W (u+a) := by
  funext r
  simp only [shiftW,add_assoc]

theorem shiftW_zero (W : Angle) : shiftW W 0 = W := funext fun r => by simp [shiftW]

variable {W : Angle} (hA : AllGen W)
include hA

theorem AllGen.gen0 (t : ℝ≥0) : diskGenerated W t := by
  have h := hA.gen 0 t
  rwa [shiftW_zero] at h

theorem AllGen.tip0 : Continuous (radialTip W) := by
  have h := hA.tip 0
  rwa [shiftW_zero] at h

theorem coverStep_im {u v : ℝ≥0} {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (coverStep W u v z).im :=
  (radialCoverInv_spec (continuous_shiftW hA.cont u) (hA.gen u (v-u))).2.2.1 hz

theorem coverStep_deck {u v : ℝ≥0} (z : ℂ) (n : ℤ) :
    coverStep W u v (z+2*π*n) = coverStep W u v z+2*π*n :=
  (radialCoverInv_spec (continuous_shiftW hA.cont u) (hA.gen u (v-u))).2.2.2.2.2.2 z n

theorem coverStep_exp {u v : ℝ≥0} {z : ℂ} (hz : 0 ≤ z.im) :
    Complex.exp (Complex.I*coverStep W u v z) =
      radialInv (shiftW W u) (v-u) (Complex.exp (Complex.I*z)) :=
  (radialCoverInv_spec (continuous_shiftW hA.cont u) (hA.gen u (v-u))).2.2.2.2.2.1 z hz

theorem coverStep_comp {u v w : ℝ≥0} (huv : u ≤ v) (hvw : v ≤ w) {z : ℂ} (hz : 0 ≤ z.im) :
    coverStep W u w z = coverStep W u v (coverStep W v w z) := by
  have he : w-u = (v-u)+(w-v) := by rw [add_comm]; exact (tsub_add_tsub_cancel hvw huv).symm
  have hs : shiftW (shiftW W u) (v-u) = shiftW W v := by rw [shiftW_shiftW,add_tsub_cancel_of_le huv]
  have h := radialCoverInv_add (continuous_shiftW hA.cont u) (s := v-u) (t := w-v) (hA.gen u _)
    (by rw [hs]; exact hA.gen v _) (hA.gen u _) hz
  rw [hs] at h
  unfold coverStep
  rw [he]
  exact h

/-- Uniform closeness of short transitions to the identity. -/
theorem coverStep_near (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ≥0, u ≤ v → v ≤ T → (v : ℝ)-u < δ →
      ∀ z : ℂ, 0 ≤ z.im → ‖coverStep W u v z-z‖ ≤ ε := by
  let κ := min (ε/60) (1/80)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ ε/60 := min_le_left _ _
  have hκ2 : κ ≤ 1/80 := min_le_right _ _
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).uniformContinuousOn_of_continuous hA.cont.continuousOn
  obtain ⟨δ,hδ,hδc⟩ := Metric.uniformContinuousOn_iff.1 huc κ hκ
  refine ⟨min δ (κ^2),by positivity,fun u v huv hvT hd z hz => ?_⟩
  have hdc : ((v-u : ℝ≥0) : ℝ) = v-u := NNReal.coe_sub huv
  have hnear := N29_1.radialInv_near_of_osc (W := shiftW W u) (c := v-u) (continuous_shiftW hA.cont u) hκ
    (by linarith) (by rw [hdc]; exact (hd.trans_le (min_le_right _ _)).le) (fun r hr => by
      have hru : r.toNNReal ≤ v-u := Real.toNNReal_le_iff_le_coe.2 hr.2
      have h1 : u+r.toNNReal ≤ T := (add_le_add_right hru u).trans (by rw [add_tsub_cancel_of_le huv]; exact hvT)
      have h := hδc (u+r.toNNReal) ⟨bot_le,h1⟩ u ⟨bot_le,huv.trans hvT⟩ (by
        rw [NNReal.dist_eq,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (NNReal.coe_nonneg _)]
        have h2 : (r.toNNReal : ℝ) ≤ v-u := by rw [←hdc]; exact NNReal.coe_le_coe.2 hru
        exact h2.trans_lt (hd.trans_le (min_le_left _ _)))
      rw [Real.dist_eq] at h
      simpa only [shiftW,add_zero] using h.le)
  have h := radialCoverInv_norm_sub_le (continuous_shiftW hA.cont u) (hA.gen u (v-u)) (ε := 20*κ)
    (by linarith) hnear hz
  exact h.trans (by linarith)

/-- The backward image of a fixed access is continuous in the time. -/
theorem continuousOn_coverStep (T : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) :
    ContinuousOn (fun u : ℝ≥0 => coverStep W u T z) (Iic T) := by
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  obtain ⟨δ,hδ,hδc⟩ := coverStep_near hA T (half_pos hε)
  have key (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ T) (hd : (b : ℝ)-a < δ) :
      ‖coverStep W a T z-coverStep W b T z‖ < ε := by
    rw [coverStep_comp hA hab hb hz]
    exact (hδc a b hab hb hd _ (coverStep_im hA hz)).trans_lt (half_lt_self hε)
  refine ⟨δ,hδ,fun b hb hd => ?_⟩
  rw [NNReal.dist_eq] at hd
  rw [dist_eq_norm]
  rcases le_total a b with h | h
  · rw [norm_sub_rev]
    exact key a b h hb ((le_abs_self _).trans_lt hd)
  · exact key b a h ha (by rw [abs_sub_comm] at hd; exact (le_abs_self _).trans_lt hd)

omit hA in
/-- The lifted tip at `v` read in the coordinates at an earlier time. -/
theorem tip_step (u v : ℝ≥0) (h : u ≤ v) :
    radialCoverTip (shiftW W u) (v-u) = coverStep W u v (W v) := by
  unfold radialCoverTip coverStep
  rw [show shiftW W u (v-u) = W v by simp only [shiftW,add_tsub_cancel_of_le h]]

theorem coverInv_step {u v : ℝ≥0} (h : u ≤ v) {z : ℂ} (hz : 0 ≤ z.im) :
    radialCoverInv W v z = radialCoverInv W u (coverStep W u v z) := by
  have h0 := coverStep_comp hA (u := 0) bot_le h hz
  unfold coverStep at h0 ⊢
  rwa [shiftW_zero,tsub_zero,tsub_zero] at h0

theorem coverTip_step {u v : ℝ≥0} (h : u ≤ v) :
    radialCoverTip W v = radialCoverInv W u (radialCoverTip (shiftW W u) (v-u)) := by
  rw [tip_step u v h]
  exact coverInv_step hA h (by simp)

theorem radialCoverTip_im_nonneg' (u t : ℝ≥0) : 0 ≤ (radialCoverTip (shiftW W u) t).im :=
  (radialCoverInv_spec (continuous_shiftW hA.cont u) (hA.gen u t)).2.2.1
    (show 0 ≤ (shiftW W u t : ℂ).im by simp)

/-- The lifted tip is continuous on the whole capacity clock. -/
theorem continuous_coverTip : Continuous (radialCoverTip W) := by
  have hshort (u v : ℝ≥0) (huv : u ≤ v) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ a : ℝ≥0, a ≤ v → v ≤ a+1 →
      ContinuousOn (radialCoverTip (shiftW W a)) (Iic δ) := by
    have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := v+1)).uniformContinuousOn_of_continuous hA.cont.continuousOn
    obtain ⟨δ,hδ,hδc⟩ := Metric.uniformContinuousOn_iff.1 huc (1/80) (by norm_num)
    let d := min (δ/2) ((1/80 : ℝ)^2)
    have hd : 0 < d := by positivity
    have hdδ : d < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hd2 : d ≤ (1/80 : ℝ)^2 := min_le_right _ _
    refine ⟨⟨d,hd.le⟩,hd,fun a ha _ => ?_⟩
    apply continuousOn_radialCoverTip_short (T := ⟨d,hd.le⟩) (continuous_shiftW hA.cont a) (κ := 1/80)
      (fun t _ => hA.gen a t) (hA.tip a).continuousOn (by norm_num) le_rfl hd2
    intro r hr
    have hr' : (r : ℝ) ≤ d := hr
    have hr1 : r ≤ 1 := by
      apply NNReal.coe_le_coe.1
      rw [NNReal.coe_one]
      norm_num at hd2
      linarith
    have h := hδc (a+r) ⟨bot_le,add_le_add ha hr1⟩ a ⟨bot_le,ha.trans (by simp)⟩ (by
      rw [NNReal.dist_eq,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg r.coe_nonneg]
      linarith)
    rw [Real.dist_eq] at h
    simpa only [shiftW,add_zero] using h.le
  rw [continuous_iff_continuousAt]
  intro v
  obtain ⟨δ,hδ,hδc⟩ := hshort v v le_rfl
  let u := v-min (δ/2) 1
  have hm : 0 < min (δ/2) 1 := lt_min (half_pos hδ) one_pos
  have huv : u ≤ v := tsub_le_self
  have hvu : v ≤ u+min (δ/2) 1 := le_tsub_add
  have hvd : v < u+δ := hvu.trans_lt (by gcongr; exact (min_le_left _ _).trans_lt (NNReal.half_lt_self hδ.ne'))
  have hc := hδc u huv (hvu.trans (by gcongr; exact min_le_right _ _))
  have hread : ContinuousOn (fun t => radialCoverInv W u (radialCoverTip (shiftW W u) (t-u))) (Icc u (u+δ)) := by
    have hi := (radialCoverInv_spec hA.cont (hA.gen0 u)).1
    refine hi.comp (hc.comp (continuous_id.sub continuous_const).continuousOn fun t ht => tsub_le_iff_left.2 ht.2) fun t ht => ?_
    exact radialCoverTip_im_nonneg' hA u (t-u)
  have hread' : ContinuousOn (radialCoverTip W) (Icc u (u+δ)) :=
    hread.congr fun t ht => coverTip_step hA ht.1
  by_cases hv0 : v = 0
  · have hu0 : u = 0 := le_antisymm (hv0 ▸ huv) bot_le
    apply (hread' v ⟨huv,hvd.le⟩).continuousAt
    rw [hu0,hv0,zero_add]
    exact mem_of_superset (Iio_mem_nhds hδ) fun t ht => ⟨bot_le,le_of_lt ht⟩
  · have huv' : u < v := tsub_lt_self (pos_iff_ne_zero.2 hv0) hm
    exact (hread' v ⟨huv,hvd.le⟩).continuousAt (Icc_mem_nhds huv' hvd)

end IGBlueprint.Lib.N23_1Fin
