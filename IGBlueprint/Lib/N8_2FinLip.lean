import IGBlueprint.Lib.N8_2FinOsc
import IGBlueprint.Lib.N8_2FinDrv
import IGBlueprint.Lib.N8_2FinCong
import IGBlueprint.Lib.N1_1Runs

/-!
# Node 8.2: the images of the marks are Lipschitz in the driver

`rightImg_near`: the image of a mark at the time `t` moves by at most `ε` when the driver moves by at
most `ε` on `[0,t]`. `pstn e y t W`: the distances from the tip of the left mark `-e`, the right mark
`0+` and the right marks `y i` at the time `t`. `lipF_pos`: a bounded Lipschitz function of `pstn` is a
Lipschitz functional of the driver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.StageLaw (reg reg_eq continuous_reg measurable_reg)

/-- The image under a nearby driver stays below the shifted image of a surviving point. -/
theorem rightImg_le_gImg_add {W W' : ℝ → ℝ} (hW : Continuous W) (hW' : Continuous W') {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (h : ∀ s ∈ Icc (0 : ℝ) t, |W s - W' s| ≤ ε) {x y : ℝ} (hxy : x < y)
    (hy : Alive W y t) : rightImg W' x t ≤ gImg W y t + ε := by
  by_contra hcon
  have hcon := not_le.1 hcon
  set D : ℝ → ℝ := fun s => rightImg W' x s - gImg W y s with hD
  have hgc : ContinuousOn (gImg W y) (Icc 0 t) := by
    have h1 : ContinuousOn (fun s => W s + cflow W y s) (Icc 0 t) :=
      hW.continuousOn.add (hy.isPosSol hW).1
    exact h1
  have hDc : ContinuousOn D (Icc 0 t) :=
    ((continuousOn_rightImg hW' x).mono Icc_subset_Ici_self).sub hgc
  have hy0 : gImg W y 0 = y := gImg_zero hW (hy.mono ht)
  have hD0 : D 0 ≤ ε := by
    have h1 := hy.lt_gImg hW ⟨le_rfl, ht⟩
    rw [hy0] at h1
    have h2 := (abs_le.1 (h 0 ⟨le_rfl, ht⟩)).1
    have h3 : Alive W' (y + ε) 0 := alive_of_forall_lt hW' le_rfl fun s hs => by
      rw [le_antisymm hs.2 hs.1]; linarith
    have h4 := rightImg_le_gImg hW' le_rfl (show x < y + ε by linarith) h3
    rw [gImg_zero hW' h3] at h4
    simp only [hD, hy0]
    linarith
  -- the last time below the level
  set S : Set ℝ := Icc 0 t ∩ D ⁻¹' Iic ε with hS
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hDc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨a, ha, hmax⟩ := hSc.exists_isGreatest ⟨0, ⟨le_rfl, ht⟩, hD0⟩
  have hat : a < t := lt_of_le_of_ne ha.1.2 fun e => by
    have h1 := ha.2
    rw [e] at h1
    have h2 : D t ≤ ε := h1
    simp only [hD] at h2
    linarith
  have hgt : ∀ s ∈ Ioc a t, ε < D s := fun s hs => not_le.1 fun hle =>
    absurd (hmax ⟨⟨ha.1.1.trans hs.1.le, hs.2⟩, hle⟩) (not_le.2 hs.1)
  have hanti : AntitoneOn D (Icc a t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (hDc.mono (Icc_subset_Icc_left ha.1.1))
      (f' := fun s => 2 / (rightImg W' x s - W' s) - 2 / cflow W y s) (fun s hs => ?_) fun s hs => ?_
    all_goals
      rw [interior_Icc] at hs
      have hs0 : 0 < s := ha.1.1.trans_lt hs.1
      have hsI : s ∈ Icc (0 : ℝ) t := ⟨hs0.le, hs.2.le⟩
      have h1 := hgt s ⟨hs.1, hs.2.le⟩
      have h2 := hy.cflow_pos hW hsI
      have h3 := (abs_le.1 (h s hsI)).1
      have h4 : cflow W y s < rightImg W' x s - W' s := by
        simp only [hD, gImg] at h1
        linarith
    · exact ((hasDerivAt_rightImg hW' hs0 (by linarith)).sub
        (hy.hasDerivAt_gImg hW ⟨hs0, hs.2⟩)).hasDerivWithinAt
    · exact sub_nonpos.2 (div_le_div_of_nonneg_left zero_le_two h2 h4.le)
  have h5 := hanti ⟨le_rfl, hat.le⟩ ⟨hat.le, le_rfl⟩ hat.le
  have h6 := hgt t ⟨hat, le_rfl⟩
  have h7 : D a ≤ ε := ha.2
  linarith

theorem rightImg_near_le {W W' : ℝ → ℝ} (hW : Continuous W) (hW' : Continuous W') {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (h : ∀ s ∈ Icc (0 : ℝ) t, |W s - W' s| ≤ ε) (x x' : ℝ) :
    rightImg W' x' t ≤ rightImg W x t + ε + |x - x'| := by
  have h1 : rightImg W' x t ≤ rightImg W x t + ε := by
    rw [← sub_le_iff_le_add]
    refine le_csInf (imgSet_nonempty hW x ht) ?_
    rintro _ ⟨y, hxy, hy, rfl⟩
    linarith [rightImg_le_gImg_add hW hW' ht hε h hxy hy]
  have h2 : rightImg W' x' t ≤ rightImg W' x t + |x - x'| := by
    rcases le_total x x' with hx | hx
    · refine (Sec7.R5Fresh.rightImg_le_add_index hW' ht hx).trans ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx)]
    · exact (Sec7.Aux37Side.rightImg_mono hW' hx ht).trans (by linarith [abs_nonneg (x - x')])
  linarith

/-- **The images of the marks are Lipschitz in the driver and in the mark.** -/
theorem rightImg_near {W W' : ℝ → ℝ} (hW : Continuous W) (hW' : Continuous W') {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (h : ∀ s ∈ Icc (0 : ℝ) t, |W s - W' s| ≤ ε) (x x' : ℝ) :
    |rightImg W x t - rightImg W' x' t| ≤ ε + |x - x'| := by
  have h1 := rightImg_near_le hW hW' ht hε h x x'
  have h2 := rightImg_near_le hW' hW ht hε (fun s hs => by rw [abs_sub_comm]; exact h s hs) x' x
  rw [abs_sub_comm x' x] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {n : ℕ}

/-- The distances from the tip of the left mark `-e`, the right mark `0+` and the right marks `y i`. -/
def pstn (e : ℝ) (y : Fin n → ℝ) (t : ℝ) (W : ℝ → ℝ) : ℝ × ℝ × (Fin n → ℝ) :=
  (-N6_4Fin.posL W t (-e), N6_4Fin.posR W t 0, fun i => N6_4Fin.posR W t (y i))

theorem pstn_near {W W' : ℝ → ℝ} (hW : Continuous W) (hW' : Continuous W') {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (h : ∀ s ∈ Icc (0 : ℝ) t, |W s - W' s| ≤ ε) (e e' : ℝ) (y y' : Fin n → ℝ) :
    dist (pstn e y t W) (pstn e' y' t W') ≤ 2 * ε + max |e - e'| (dist y y') := by
  have h0 := h t ⟨ht, le_rfl⟩
  have hR : ∀ x x' : ℝ, dist (N6_4Fin.posR W t x) (N6_4Fin.posR W' t x') ≤ 2 * ε + |x - x'| := fun x x' => by
    unfold N6_4Fin.posR
    rw [Real.dist_eq, show rightImg W x t - W t - (rightImg W' x' t - W' t) =
      (rightImg W x t - rightImg W' x' t) - (W t - W' t) by ring]
    have := (abs_sub _ _).trans (add_le_add (rightImg_near hW hW' ht hε h x x') h0)
    linarith
  have hL : dist (-N6_4Fin.posL W t (-e)) (-N6_4Fin.posL W' t (-e')) ≤ 2 * ε + |e - e'| := by
    unfold N6_4Fin.posL
    rw [Real.dist_eq, neg_neg, neg_neg, show -(-rightImg (fun s => -W s) e t - W t) -
      -(-rightImg (fun s => -W' s) e' t - W' t) =
      (rightImg (fun s => -W s) e t - rightImg (fun s => -W' s) e' t) - -(W t - W' t) by ring]
    have h1 := rightImg_near hW.neg hW'.neg ht hε (fun s hs => by
      show |-W s - -W' s| ≤ ε; rw [show -W s - -W' s = -(W s - W' s) by ring, abs_neg]; exact h s hs) e e'
    have h2 := (abs_sub _ _).trans (add_le_add h1 (le_of_eq (abs_neg (W t - W' t))))
    exact h2.trans (by linarith)
  have hm : 0 ≤ max |e - e'| (dist y y') := (abs_nonneg _).trans (le_max_left _ _)
  refine max_le (hL.trans (by gcongr; exact le_max_left _ _)) (max_le ?_ ?_)
  · have := hR 0 0
    rw [sub_zero, abs_zero] at this
    exact this.trans (by linarith)
  · refine (dist_pi_le_iff (by positivity)).2 fun i => (hR _ _).trans ?_
    gcongr
    exact ((Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist y y' i)).trans (le_max_right _ _)

/-- The driver as a function on the line, made continuous. -/
def rx (x : Pth) (r : ℝ) : ℝ := reg x r.toNNReal

theorem continuous_rx (x : Pth) : Continuous (rx x) := (continuous_reg x).comp continuous_real_toNNReal

theorem rx_eq {x : Pth} (hx : Continuous x) : rx x = fun r => x r.toNNReal := by
  unfold rx
  rw [reg_eq hx]

theorem measurable_pstn (e : ℝ) (y : Fin n → ℝ) (t : ℝ≥0) : Measurable fun x : Pth => pstn e y t (rx x) := by
  have hm : ∀ u, Measurable fun x : Pth => reg x u := fun u =>
    (measurable_pi_apply u).comp (measurable_reg (X := fun u (x : Pth) => x u) fun s => measurable_pi_apply s)
  have h1 : ∀ z, Measurable fun x : Pth => rightImg (rx x) z t := fun z =>
    MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 _ le_rfl)
      (W := fun u (x : Pth) => reg x u) hm (fun a => continuous_reg _) z t
  have h2 : ∀ z, Measurable fun x : Pth => rightImg (fun s => -rx x s) z t := fun z =>
    MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 _ le_rfl)
      (W := fun u (x : Pth) => -reg x u) (fun u => (hm u).neg) (fun a => (continuous_reg _).neg) z t
  have h3 : Measurable fun x : Pth => rx x t := hm _
  have hR : ∀ z, Measurable fun x : Pth => N6_4Fin.posR (rx x) t z := fun z => (h1 z).sub h3
  have hL : ∀ z, Measurable fun x : Pth => N6_4Fin.posL (rx x) t z := fun z => ((h2 (-z)).neg).sub h3
  exact (hL _).neg.prodMk ((hR _).prodMk (measurable_pi_iff.2 fun i => hR _))

/-- **Lipschitz functions of the positions of the marks** are Lipschitz functionals of the driver. -/
theorem lipF_pos {G : ℝ × ℝ × (Fin n → ℝ) → ℝ} {L C : ℝ} (hL : 0 ≤ L)
    (hG : ∀ a b, |G a - G b| ≤ L * dist a b) (hC : ∀ a, |G a| ≤ C) (e : ℝ) (y : Fin n → ℝ) (t : ℝ≥0) :
    LipF (fun x => G (pstn e y t (rx x))) t C (2 * L + 2 * C) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hGc : Continuous G := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun a b => by
    rw [Real.dist_eq]; exact hG a b).continuous
  refine ⟨hGc.measurable.comp (measurable_pstn e y t), fun x => hC _, by positivity, fun x x' hx hx' => ?_⟩
  by_cases hd : dS t x x' < 1
  · have h1 : ∀ s ∈ Icc (0 : ℝ) t, |rx x s - rx x' s| ≤ dS t x x' := fun s hs => by
      rw [rx_eq hx, rx_eq hx']
      have h2 := le_dS hx hx' (S := t) (u := s.toNNReal) (Real.toNNReal_le_iff_le_coe.2 hs.2)
      unfold m1 at h2
      rcases min_le_iff.1 h2 with h3 | h3
      · linarith
      · exact h3
    have h4 := pstn_near (continuous_rx x) (continuous_rx x') t.coe_nonneg dS_nonneg h1 e e y y
    rw [sub_self, abs_zero, _root_.dist_self, max_self, add_zero] at h4
    calc _ ≤ L * dist _ _ := hG _ _
      _ ≤ L * (2 * dS t x x') := mul_le_mul_of_nonneg_left h4 hL
      _ ≤ _ := by nlinarith [dS_nonneg (S := t) (x := x) (x' := x')]
  · calc _ ≤ C + C := (abs_sub _ _).trans (add_le_add (hC _) (hC _))
      _ ≤ (2 * L + 2 * C) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (not_lt.1 hd) (by positivity)

end IGBlueprint.Lib.N8_2Fin
