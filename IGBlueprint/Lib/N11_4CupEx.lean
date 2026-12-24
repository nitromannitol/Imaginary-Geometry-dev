import IGBlueprint.Lib.N11_4CupPart
import IGBlueprint.Lib.SphereTopology

/-!
# Node 11.4: the two comparisons of the example are valid with the new gate clause
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint
open scoped Real

namespace IGBlueprint.Lib.N11_4

/-! ## The inversion -/

theorem exchange_pt_ne {a : ℂ} (ha : a ≠ 0) : exchange (pt a) = pt (-a⁻¹) := by
  show dilation (-1) (if a = 0 then pole else pt a⁻¹) = _
  rw [if_neg ha]
  show pt ((((-1 : ℝ)) : ℂ) * a⁻¹) = _
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]

theorem exchange_cont : Continuous exchange := by
  have h1 : ((-1 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_neg, Complex.ofReal_one]
    exact neg_ne_zero.2 one_ne_zero
  have e : dilation (-1) = OnePoint.map (Homeomorph.mulLeft₀ (((-1 : ℝ)) : ℂ) h1) := rfl
  have h2 : Continuous (dilation (-1)) := by
    rw [e]
    exact (Homeomorph.onePointCongr (Homeomorph.mulLeft₀ (((-1 : ℝ)) : ℂ) h1)).continuous
  exact h2.comp SphereTopology.continuous_invert

theorem neg_inv_im (z : ℂ) : (-z⁻¹).im = z.im / Complex.normSq z := by
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]

theorem exchange_maps : MapsTo exchange (closure half) (closure half) := by
  intro p hp
  rcases closure_half_cases hp with rfl | ⟨z, hz, rfl⟩
  · have e : exchange pole = pt 0 := by
      show pt ((((-1 : ℝ)) : ℂ) * 0) = _
      rw [mul_zero]
    rw [e]
    exact mem_closure_pt.2 (by simp)
  by_cases h : z = 0
  · have e : exchange (pt 0) = pole := by
      show dilation (-1) (if (0 : ℂ) = 0 then pole else pt (0 : ℂ)⁻¹) = _
      rw [if_pos rfl]
      rfl
    rw [h, e]
    exact N4_5.pole_mem_closure_half
  rw [exchange_pt_ne h]
  exact mem_closure_pt.2 (by rw [neg_inv_im]; exact div_nonneg hz (Complex.normSq_nonneg _))

/-! ## The stages -/

theorem ext_of {f : SphereMap} {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ {z : ℂ | 0 < z.im})
    (hi : InjOn φ {z : ℂ | 0 < z.im}) (hf : ∀ z : ℂ, 0 < z.im → f (pt z) = pt (φ z))
    (hc : ContinuousOn f (closure half)) : Extended f half (f '' half) := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have e : f '' half = pt '' (φ '' {z : ℂ | 0 < z.im}) := by
    show f '' (pt '' {z : ℂ | 0 < z.im}) = _
    rw [image_image, image_image]
    exact image_congr fun z hz => hf z hz
  have hopen : IsOpen (φ '' {z : ℂ | 0 < z.im}) := by
    rcases AnalyticOnNhd.is_constant_or_isOpen (hd.analyticOnNhd ho)
      (convex_halfSpace_im_gt 0).isPreconnected with ⟨w, hw⟩ | h
    · have h1 : I ∈ {z : ℂ | 0 < z.im} := by simp
      have h2 : 2 * I ∈ {z : ℂ | 0 < z.im} := by simp
      have h3 := hi h1 h2 ((hw _ h1).trans (hw _ h2).symm)
      have h4 := congrArg Complex.im h3
      norm_num at h4
    · exact h _ subset_rfl ho
  refine ⟨⟨⟨half_open, half_conn⟩, ⟨?_, ?_⟩, ?_, hc.mono subset_closure, ?_⟩, hc⟩
  · rw [e]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hopen
  · exact half_conn.image _ (hc.mono subset_closure)
  · refine InjOn.bijOn_image ?_
    intro p hp q hq h
    obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨w, hw, rfl⟩ := hq
    rw [hf z hz, hf w hw] at h
    rw [hi hz hw (pt_inj h)]
  · intro z hz _
    have hz' : 0 < z.im := mem_half.1 hz
    refine (hd.differentiableAt (ho.mem_nhds hz')).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hz'] with w hw
    show value (f (pt w)) = φ w
    rw [hf w hw]
    rfl

theorem good_of {d : ChordData} (hw : d.w.ready) {φ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ φ {z : ℂ | 0 < z.im}) (hi : InjOn φ {z : ℂ | 0 < z.im})
    (hf : ∀ z : ℂ, 0 < z.im → d.f (pt z) = pt (φ z)) (hc : ContinuousOn d.f (closure half))
    (hm : ∀ z : ℂ, 0 < z.im → 0 < (φ z).im) : d.good := by
  refine ⟨hw, ext_of hd hi hf hc, ?_⟩
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [hf z hz]
  exact mem_half.2 (hm z hz)

theorem good_true (r : Side → ℝ) (hr : ∀ s, -2 < r s) : (trueStage r).good := by
  have hw : (trueStage r).w.ready := by
    refine ready_of_cum0 ?_ fun s => ?_
    · refine ⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
      · change Fin 1 at i j
        obtain rfl : i = j := Subsingleton.elim i j
        exact le_rfl
      · change Fin 1 at i
        fin_cases i
        exact le_refl (0:ℝ)
      · change Fin 1 at i j
        obtain rfl : i = j := Subsingleton.elim i j
        exact le_rfl
      · change Fin 1 at i
        fin_cases i
        exact le_refl (0:ℝ)
    · rw [cum_eq]
      cases s <;> simpa [trueStage, Word.atSide, Side.select] using hr _
  exact good_of (φ := id) hw differentiableOn_id (injOn_id _) (fun _ _ => rfl) continuousOn_id
    fun _ h => h

theorem cup_maps_im (z : ℂ) (hz : 0 < z.im) : 0 < (cupF z).im := cupF_im_pos hz

theorem good_cut (r : Side → ℝ) (hr : ∀ s, -2 < r s) : (cutStage r).good := by
  have hw : (cutStage r).w.ready := by
    refine ready_of_cum0 ?_ fun s => ?_
    · refine ⟨fun i j h => ?_, fun i => ?_, fun i j h => ?_, fun i => ?_⟩
      · change Fin 2 at i j
        fin_cases i <;> fin_cases j <;> simp [cutStage, Word.xL] at h ⊢
      · change Fin 2 at i
        fin_cases i <;> simp [cutStage, Word.xL]
      · change Fin 2 at i j
        fin_cases i <;> fin_cases j <;> simp [cutStage, Word.xR] at h ⊢
      · change Fin 2 at i
        fin_cases i <;> simp [cutStage, Word.xR]
    · rw [cum_eq]
      have h1 : ¬ (1 : ℝ) ≤ 0 := by norm_num
      cases s <;> simpa [cutStage, Word.atSide, Side.select, h1] using hr _
  exact good_of (φ := cupF) hw cupF_diff (fun z hz w hw h => cupF_inj (le_of_lt hz) (le_of_lt hw) h)
    (fun z _ => cup_pt z) cup_cont cup_maps_im

theorem good_fixed_of {w : Word} (hw : w.ready) : ChordData.good ⟨w, cup ∘ exchange⟩ := by
  have hne : ∀ z : ℂ, 0 < z.im → z ≠ 0 := by
    rintro z hz rfl
    simp at hz
  have hm : ∀ z : ℂ, 0 < z.im → 0 < (-z⁻¹).im := fun z hz => by
    rw [neg_inv_im]
    exact div_pos hz (Complex.normSq_pos.2 (hne z hz))
  refine good_of (φ := fun z => cupF (-z⁻¹)) hw ?_ ?_ (fun z hz => ?_) ?_
    (fun z hz => cupF_im_pos (hm z hz))
  · exact cupF_diff.comp (differentiableOn_id.inv fun z hz => hne z hz).neg fun z hz => hm z hz
  · intro z hz w hw h
    have h1 := cupF_inj (hm z hz).le (hm w hw).le h
    exact inv_injective (neg_injective h1)
  · show cup (exchange (pt z)) = _
    rw [exchange_pt_ne (hne z hz), cup_pt]
  · exact cup_cont.comp exchange_cont.continuousOn exchange_maps

theorem good_back (r : Side → ℝ) : (cutStage r).reverse.good := by
  rw [check_cut]
  refine good_fixed_of (ready_of_cum0 ?_ fun s => ?_)
  · refine ⟨fun i j h => ?_, fun i => ?_, fun i j h => ?_, fun i => ?_⟩
    · change Fin 2 at i j
      fin_cases i <;> fin_cases j <;> simp [Word.xL] at h ⊢
    · change Fin 2 at i
      fin_cases i <;> simp [Word.xL]
    · change Fin 2 at i j
      fin_cases i <;> fin_cases j <;> simp [Word.xR] at h ⊢
    · change Fin 2 at i
      fin_cases i <;> simp [Word.xR]
  · rw [cum_eq]
    have h1 : ¬ (1 : ℝ) ≤ 0 := by norm_num
    cases s <;> simp [Word.atSide, Side.select, h1]

theorem good_fixed : fixedStage.good := by
  refine good_fixed_of (ready_of_cum0 ?_ fun s => ?_)
  · refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> exact Fin.elim0 i
  · rw [cum_eq]
    cases s <;> simp [Word.bare, Word.atSide, Side.select]

/-! ## Size and sites of the words -/

theorem bdd_true {r : Side → ℝ} {N : ℕ} {B : ℝ} (hN : 2 ≤ N) (hB : ∀ s, |r s| ≤ B) :
    (trueStage r).bounded N B := by
  intro s
  refine ⟨?_, fun x hx => ?_⟩
  · cases s <;> exact le_trans (by simp [trueStage, Word.atSide, Side.select]) hN
  · have e : (trueStage r).w.cum s x = r s := by
      rw [cum_eq]
      cases s <;> simp [trueStage, Word.atSide, Side.select, hx]
    rw [e]
    exact hB s

theorem bdd_cut {r : Side → ℝ} {N : ℕ} {B : ℝ} (hN : 2 ≤ N) (hB : ∀ s, |r s| ≤ B) :
    (cutStage r).bounded N B := by
  intro s
  refine ⟨?_, fun x hx => ?_⟩
  · cases s <;> exact le_trans (by simp [cutStage, Word.atSide, Side.select]) hN
  · have e : (cutStage r).w.cum s x = if 1 ≤ x then 0 else r s := by
      rw [cum_eq]
      cases s <;> by_cases h : 1 ≤ x <;> simp [cutStage, Word.atSide, Side.select, hx, h]
    rw [e]
    split
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hB s)
    · exact hB s

theorem bdd_back {r : Side → ℝ} {N : ℕ} {B : ℝ} (hN : 2 ≤ N) (hB : ∀ s, |r s| ≤ B) :
    (cutStage r).reverse.bounded N B := by
  rw [check_cut]
  intro s
  have h0 : 0 ≤ B := (abs_nonneg _).trans (hB .left)
  refine ⟨?_, fun x hx => ?_⟩
  · cases s <;> exact le_trans (by simp [Word.atSide, Side.select]) hN
  · rw [cum_eq]
    cases s <;> by_cases h : 1 ≤ x <;> simp [Word.atSide, Side.select, hx, h, h0, hB]

theorem bdd_fixed {N : ℕ} {B : ℝ} (hB : 0 ≤ B) : fixedStage.bounded N B := by
  intro s
  refine ⟨?_, fun x _ => ?_⟩
  · cases s <;> exact Nat.zero_le _
  · have e : fixedStage.w.cum s x = 0 := by
      rw [cum_eq]
      cases s <;> simp [fixedStage, Word.bare, Word.atSide, Side.select]
    rw [e, abs_zero]
    exact hB

theorem sites_true (r : Side → ℝ) : Sites (trueStage r).w := by
  intro s m hm
  cases s <;> simp [trueStage, Word.atSide, Side.select] at hm <;> simp [hm]

theorem sites_cut (r : Side → ℝ) : Sites (cutStage r).w := by
  intro s m hm
  cases s <;> simp [cutStage, Word.atSide, Side.select] at hm <;> rcases hm with rfl | rfl <;> simp

theorem sites_back (r : Side → ℝ) : Sites (cutStage r).reverse.w := by
  rw [check_cut]
  intro s m hm
  cases s <;> simp [Word.atSide, Side.select] at hm <;> rcases hm with rfl | rfl <;> simp

theorem sites_fixed : Sites fixedStage.w := by
  intro s m hm
  cases s <;> simp [fixedStage, Word.bare, Word.atSide, Side.select] at hm

/-! ## The four partitions -/

def partTrue (η : ℝ) (r : Side → ℝ) : Partition 1 := partK (trueStage r) id (1 - η) (η / 16)
def partCut (η : ℝ) (r : Side → ℝ) : Partition 1 := partK (cutStage r) hF (1 - η) (η / 16)
def partBack (r : Side → ℝ) : Partition 1 := partK (cutStage r).reverse id (1 / 2) (1 / 16)
def partFixed : Partition 1 := partK fixedStage id (1 / 2) (1 / 16)

structure Eta (η : ℝ) : Prop where
  pos : 0 < η
  le : η ≤ 1 / 20

theorem Eta.small {η : ℝ} (h : Eta η) : Small (1 - η) (η / 16) := by
  have h1 := h.pos
  have h2 := h.le
  refine ⟨by linarith, by linarith, ?_, by linarith⟩
  have h3 : 1 - η ≤ Real.exp (-η) := by
    have := Real.add_one_le_exp (-η)
    linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) ?_
  rw [← Real.exp_add, Real.exp_lt_one_iff]
  linarith

theorem small_half : Small (1 / 2) (1 / 16) := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  have h : Real.exp (4 * (1 / 16)) < 2 := by
    have h1 := Real.abs_exp_sub_one_le (x := 1 / 4) (by rw [abs_of_nonneg] <;> norm_num)
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 4)] at h1
    have h2 := (abs_le.1 h1).2
    have e : (4:ℝ) * (1 / 16) = 1 / 4 := by norm_num
    rw [e]
    linarith
  linarith

/-- The chart of the gates of the two inverted partitions. -/
def Gback (z : ℂ) : ℂ := cupF (-((1 / 2 : ℝ) * Complex.exp (π * z))⁻¹)

def κback : ℝ := ‖deriv Gback rCenter‖ / ‖Gback rCenter‖

theorem exp_rCenter : Complex.exp (π * rCenter) = I := by
  have e : (π : ℂ) * rCenter = π / 2 * I := by
    unfold rCenter
    ring
  rw [e, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_add, one_mul]

theorem back_arg : -((1 / 2 : ℝ) * Complex.exp (π * rCenter))⁻¹ = 2 * I := by
  rw [exp_rCenter, mul_inv, Complex.inv_I]
  push_cast
  ring

theorem κback_pos : 0 < κback := by
  have h2 : (0:ℝ) < (2 * I).im := by simp
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hq : DifferentiableAt ℂ cupF (2 * I) := cupF_diff.differentiableAt (ho.mem_nhds h2)
  have hn : cupF (2 * I) ≠ 0 := by
    intro h
    have h1 := hF_cupF h2.le
    rw [h] at h1
    have h3 := congrArg Complex.im h1
    simp [hF] at h3
  have hd : deriv cupF (2 * I) ≠ 0 := by
    intro h0
    have h1 : HasDerivAt (fun z => hF (cupF z)) 0 (2 * I) := by
      have h3 : DifferentiableAt ℂ hF (cupF (2 * I)) := by
        refine hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ?_))
        exact cupF_norm_lt h2
      have h4 := h3.hasDerivAt.comp (2 * I) hq.hasDerivAt
      rw [h0, mul_zero] at h4
      exact h4
    have h5 : HasDerivAt (fun z => hF (cupF z)) 1 (2 * I) := by
      refine (hasDerivAt_id (2 * I)).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds h2] with w hw
      exact hF_cupF (le_of_lt hw)
    exact one_ne_zero (h5.unique h1)
  have hin : HasDerivAt (fun z : ℂ => -((1 / 2 : ℝ) * Complex.exp (π * z))⁻¹) (-(2 * π * I))
      rCenter := by
    have h1 : HasDerivAt (fun z : ℂ => ((1 / 2 : ℝ) : ℂ) * Complex.exp (π * z))
        (((1 / 2 : ℝ) : ℂ) * (I * π)) rCenter := by
      have h2 : HasDerivAt (fun z : ℂ => (π : ℂ) * z) π rCenter := by
        simpa using (hasDerivAt_id rCenter).const_mul (π : ℂ)
      have h3 := h2.cexp.const_mul (((1 / 2 : ℝ)) : ℂ)
      rwa [exp_rCenter] at h3
    have h4 : ((1 / 2 : ℝ) : ℂ) * Complex.exp (π * rCenter) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
    refine (h1.inv h4).neg.congr_deriv ?_
    rw [exp_rCenter]
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  have h6 : HasDerivAt Gback (deriv cupF (2 * I) * -(2 * π * I)) rCenter := by
    have h7 : HasDerivAt cupF (deriv cupF (2 * I))
        (-((1 / 2 : ℝ) * Complex.exp (π * rCenter))⁻¹) := by
      rw [back_arg]
      exact hq.hasDerivAt
    exact h7.comp rCenter hin
  refine div_pos (norm_pos_iff.2 ?_) (norm_pos_iff.2 ?_)
  · rw [h6.deriv]
    refine mul_ne_zero hd (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero))
    exact Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  · show cupF _ ≠ 0
    rw [back_arg]
    exact hn

theorem arc_stretch (ρ : ℝ) {c : ℝ} (hc : c ≠ 0) (z : ℂ) :
    arcC ρ c (stretch (c / π) z) = ρ * Complex.exp (π * z) := by
  have e2 : ((c * (z.re / (c / π)) : ℝ) : ℂ) + π * z.im * I = π * z := by
    have e3 : c * (z.re / (c / π)) = π * z.re := by field_simp
    conv_rhs => rw [← Complex.re_add_im z]
    rw [e3]
    push_cast
    ring
  rw [arcC]
  simp only [stretch]
  rw [e2]

theorem ratio_exp {ρ : ℝ} (hρ : ρ ≠ 0) :
    ‖deriv (fun z : ℂ => (ρ:ℂ) * Complex.exp (π * z)) rCenter‖ /
      ‖(ρ:ℂ) * Complex.exp (π * rCenter)‖ = π := by
  have h2 : HasDerivAt (fun z : ℂ => (π : ℂ) * z) π rCenter := by
    simpa using (hasDerivAt_id rCenter).const_mul (π : ℂ)
  have h3 := h2.cexp.const_mul (ρ : ℂ)
  have h4 : (ρ:ℂ) * Complex.exp (π * rCenter) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hρ) (Complex.exp_ne_zero _)
  rw [h3.deriv, ← mul_assoc, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 h4),
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

/-- The bound on the clearance of the gates of the example. -/
structure Delta (δ η : ℝ) : Prop where
  pos : 0 < δ
  eta : δ ≤ η / 16 / π
  back : δ ≤ κback

theorem Delta.le_pi {δ η : ℝ} (h : Delta δ η) (he : Eta η) : δ ≤ π := by
  have h1 : η / 16 / π ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [he.le, Real.two_le_pi]
  linarith [h.eta, Real.two_le_pi]

theorem Delta.half {δ η : ℝ} (h : Delta δ η) (he : Eta η) : δ ≤ 1 / 16 / π :=
  h.eta.trans (by
    refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
    linarith [he.le])

section Valid

variable {η δ B : ℝ} {N : ℕ} {r : Side → ℝ}

theorem valid_true (he : Eta η) (hd : Delta δ η) (hr : ∀ s, -2 < r s) (hN : 2 ≤ N)
    (hB : ∀ s, |r s| ≤ B) : Partition.validW (partTrue η r) N B δ := by
  have hs := he.small
  refine validW_K frame_id hs _ (good_true r hr) (bdd_true hN hB) (sites_true r) hd.eta
    (G := fun z => ((1 - η : ℝ) : ℂ) * Complex.exp (π * z)) (Eventually.of_forall fun z => ?_) ?_
  · show arcC (1 - η) (η / 16) (stretch (η / 16 / π) z) = _
    exact arc_stretch _ hs.cpos.ne' z
  · rw [ratio_exp hs.pos.ne']
    exact hd.le_pi he

theorem valid_cut (he : Eta η) (hd : Delta δ η) (hr : ∀ s, -2 < r s) (hN : 2 ≤ N)
    (hB : ∀ s, |r s| ≤ B) : Partition.validW (partCut η r) N B δ := by
  have hs := he.small
  refine validW_K frame_hF hs _ (good_cut r hr) (bdd_cut hN hB) (sites_cut r) hd.eta
    (G := fun z => ((1 - η : ℝ) : ℂ) * Complex.exp (π * z)) ?_ ?_
  · have h1 : ((1 - η : ℝ) : ℂ) * Complex.exp (π * rCenter) ∈ HD := by
      rw [exp_rCenter]
      refine ⟨?_, by simpa using hs.pos⟩
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.pos.le]
      exact hs.lt_one
    have ho : IsOpen HD := (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
    have hc : Continuous fun z : ℂ => ((1 - η : ℝ) : ℂ) * Complex.exp (π * z) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (ho.mem_nhds h1)] with z hz
    show value (cup (pt (hF (arcC (1 - η) (η / 16) (stretch (η / 16 / π) z))))) = _
    rw [arc_stretch _ hs.cpos.ne', cup_pt]
    exact cupF_hF hz
  · rw [ratio_exp hs.pos.ne']
    exact hd.le_pi he

theorem back_germ (z : ℂ) :
    value ((cup ∘ exchange) (gateK id (1 / 2) (1 / 16) (stretch (1 / 16 / π) z))) = Gback z := by
  show value (cup (exchange (pt (arcC (1 / 2) (1 / 16) (stretch (1 / 16 / π) z))))) = _
  rw [arc_stretch _ (by norm_num), exchange_pt_ne
    (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)), cup_pt]
  rfl

theorem valid_back (he : Eta η) (hd : Delta δ η) (hN : 2 ≤ N) (hB : ∀ s, |r s| ≤ B) :
    Partition.validW (partBack r) N B δ := by
  have hf : (cutStage r).reverse.f = cup ∘ exchange := by rw [check_cut]
  refine validW_K frame_id small_half _ (good_back r) (bdd_back hN hB) (sites_back r) (hd.half he)
    (G := Gback) (Eventually.of_forall fun z => ?_) hd.back
  rw [hf]
  exact back_germ z

theorem valid_fixed (he : Eta η) (hd : Delta δ η) (hB : 0 ≤ B) :
    Partition.validW partFixed N B δ :=
  validW_K frame_id small_half _ good_fixed (bdd_fixed hB) sites_fixed (hd.half he)
    (G := Gback) (Eventually.of_forall back_germ) hd.back

end Valid

/-! ## The two comparisons -/

def stop0 : PrefixStop := ⟨∅, id⟩

theorem stop0_valid : stop0.Valid :=
  ⟨MeasurableSet.empty, measurable_id, fun _ h => h.elim⟩

def exA (η : ℝ) (r : Side → ℝ) : Comparison 1 :=
  ⟨fun t => bif t then partCut η r else partTrue η r, stop0, univ⟩

def exE (r : Side → ℝ) : Comparison 1 :=
  ⟨fun t => bif t then partFixed else partBack r, stop0, univ⟩

theorem cup_disc {p : Sph} (hp : p ∈ closure half) :
    ∃ w : ℂ, cup p = pt w ∧ ‖w‖ ≤ 1 ∧ 0 ≤ w.im := by
  rcases closure_half_cases hp with rfl | ⟨z, hz, rfl⟩
  · exact ⟨I, cup_pole, Complex.norm_I.le, by simp⟩
  · exact ⟨cupF z, cup_pt z, cupF_norm_le hz, cupF_im_nonneg hz⟩

theorem cup_back_arc {η : ℝ} (he : Eta η) {w : ℂ} (hw : ‖w‖ < 1) (hw0 : 0 ≤ w.im) :
    cup (pt (hF w)) = pt w := by
  rw [cup_pt, cupF_hF_closed hw hw0]

theorem hF_real (t : ℝ) : pt (hF t) = realPt (2 * t / (1 + t ^ 2)) := by
  rw [realPt, hF]
  push_cast
  rfl

theorem validW_A {η δ B : ℝ} {N : ℕ} {r : Side → ℝ} (he : Eta η) (hd : Delta δ η)
    (hr : ∀ s, -2 < r s) (hN : 2 ≤ N) (hB : ∀ s, |r s| ≤ B) :
    Comparison.validW (exA η r) N B δ := by
  have hs := he.small
  refine ⟨stop0_valid, MeasurableSet.univ, ⟨?_, ?_, Or.inr ⟨0, ?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨w, hw, hw1, hw0⟩ := cup_disc hp
    have h1 : ‖((1 - η : ℝ) : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.pos.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hs.pos.le hw1) hs.lt_one
    have h2 : 0 ≤ (((1 - η : ℝ) : ℂ) * w).im := by
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg hs.pos.le hw0
    show atInfinity id (dilation (1 - η) (cup p)) =
      cup (atInfinity hF (dilation (1 - η) (cup p)))
    rw [hw]
    exact (cup_back_arc he h1 h2).symm
  · intro p hp hw
    obtain ⟨t, ht, e⟩ := core_boundary (k := id) (d := trueStage r) (c := η / 16) hs hp hw
    have e' : dilation (1 - η) (cup p) = pt t := by
      have h1 : ∀ q : Sph, atInfinity id q = q := fun q => by
        show OnePoint.map id q = q
        rw [OnePoint.map_id]
        rfl
      rw [← h1 (dilation (1 - η) (cup p))]
      exact e
    have e2 : coreK hF (1 - η) p = realPt (2 * t / (1 + t ^ 2)) := by
      show atInfinity hF (dilation (1 - η) (cup p)) = _
      rw [e']
      exact hF_real t
    show (trueStage r).sameReading (cutStage r) (coreK id (1 - η) p) (coreK hF (1 - η) p)
    rw [e, e2]
    exact read_tc r ht
  · exact inCap_K frame_id hs _ (T := (1 - η) * Real.exp (η / 16))
      (mul_pos hs.pos (Real.exp_pos _)) (by rw [id, Complex.ofReal_mul]) (ray_id hs)
  · set s : ℝ := (1 - η) * Real.exp (η / 16) with hsdef
    have hs0 : 0 < s := mul_pos hs.pos (Real.exp_pos _)
    have hρs : 1 - η < s := lt_mul_of_one_lt_right hs.pos (Real.one_lt_exp_iff.2 hs.cpos)
    have hs1 : s < 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hs.pos.le) hs.outer
      linarith [hs.cpos]
    have h1s : (0:ℝ) < 1 - s ^ 2 := by nlinarith
    refine inCap_K frame_hF hs _ (T := 2 * s / (1 - s ^ 2)) (div_pos (by positivity) h1s) ?_ ?_
    · have e : ((1 - η : ℝ) : ℂ) * (Real.exp (η / 16) : ℂ) * I = (s : ℂ) * I := by
        rw [hsdef, Complex.ofReal_mul]
      have e2 : (1 : ℂ) + ((s:ℂ) * I) ^ 2 = ((1 - s ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq]
        push_cast
        ring
      rw [e, hF, e2]
      push_cast
      ring
    · intro t ht
      by_contra h
      rw [not_lt] at h
      have ht0 : 0 < t := (div_pos (by positivity) h1s).trans_le ht
      have h2 : (0:ℝ) < ((t:ℂ) * I).im := by simpa using ht0
      have h3 := hF_cupF h2.le
      set w := cupF ((t:ℂ) * I)
      have h4 : ‖w‖ < 1 := h.trans_lt hs.lt_one
      have h5 : 1 - ‖w‖ ^ 2 ≤ ‖1 + w ^ 2‖ := by
        have := norm_sub_norm_le (1:ℂ) (-(w ^ 2))
        rwa [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at this
      have h6 : (0:ℝ) < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have h7 : ‖hF w‖ ≤ 2 * ‖w‖ / (1 - ‖w‖ ^ 2) := by
        rw [hF, norm_div, norm_mul, Complex.norm_two]
        exact div_le_div_of_nonneg_left (by positivity) h6 h5
      have h8 : 2 * ‖w‖ / (1 - ‖w‖ ^ 2) < 2 * s / (1 - s ^ 2) := by
        have h9 : ‖w‖ < s := h.trans_lt hρs
        rw [div_lt_div_iff₀ h6 h1s]
        nlinarith [mul_pos (sub_pos.2 h9) (by nlinarith [norm_nonneg w] : (0:ℝ) < 1 + ‖w‖ * s)]
      rw [h3, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        at h7
      exact absurd (h7.trans_lt h8) (not_lt.2 ht)
  · rintro (_ | _)
    · exact valid_true he hd hr hN hB
    · exact valid_cut he hd hr hN hB
  · intro i z hz
    show pt (arcC (1 - η) (η / 16) z) = cup (pt (hF (arcC (1 - η) (η / 16) z)))
    exact (cup_back_arc he (hs.arc_lt hz.1) (arcC_im_nonneg hs.pos _ hz.2)).symm
  · intro i z hz
    obtain ⟨t, u, ht, -, e, -⟩ := gate_rail frame_id hs hz
    show (trueStage r).sameReading (cutStage r) (pt (arcC (1 - η) (η / 16) z))
      (pt (hF (arcC (1 - η) (η / 16) z)))
    rw [e, hF_real]
    exact read_tc r ht

theorem validW_E {η δ B : ℝ} {N : ℕ} {r : Side → ℝ} (he : Eta η) (hd : Delta δ η) (hN : 2 ≤ N)
    (hB : ∀ s, |r s| ≤ B) : Comparison.validW (exE r) N B δ := by
  have hs := small_half
  have hf : (cutStage r).reverse.f = cup ∘ exchange := by rw [check_cut]
  have hcap : ∀ d : ChordData, (partK d id (1 / 2) (1 / 16)).inCap 0 pole := fun d =>
    inCap_K frame_id hs d (T := 1 / 2 * Real.exp (1 / 16))
      (mul_pos hs.pos (Real.exp_pos _)) (by rw [id, Complex.ofReal_mul]) (ray_id hs)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB .left)
  refine ⟨stop0_valid, MeasurableSet.univ, ⟨?_, ?_, Or.inr ⟨0, hcap _, hcap _⟩⟩, ?_, ?_, ?_⟩
  · intro p _
    show (cutStage r).reverse.f (coreK id (1 / 2) p) = (cup ∘ exchange) (coreK id (1 / 2) p)
    rw [hf]
  · intro p hp hw
    obtain ⟨t, ht, e⟩ :=
      core_boundary (k := id) (d := (cutStage r).reverse) (c := 1 / 16) hs hp hw
    show (cutStage r).reverse.sameReading fixedStage (coreK id (1 / 2) p) (coreK id (1 / 2) p)
    rw [e]
    exact read_bf r ht
  · rintro (_ | _)
    · exact valid_back he hd hN hB
    · exact valid_fixed he hd hB0
  · intro i z _
    show (cutStage r).reverse.f (gateK id (1 / 2) (1 / 16) z) =
      (cup ∘ exchange) (gateK id (1 / 2) (1 / 16) z)
    rw [hf]
  · intro i z hz
    obtain ⟨t, u, ht, -, e, -⟩ := gate_rail frame_id hs hz
    show (cutStage r).reverse.sameReading fixedStage (pt (arcC (1 / 2) (1 / 16) z))
      (pt (arcC (1 / 2) (1 / 16) z))
    rw [e]
    exact read_bf r ht

theorem abs_log_le_one {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 1) : |Real.log x| ≤ 1 := by
  have h0 : 0 < x := by linarith
  rw [abs_le]
  refine ⟨?_, (Real.log_nonpos h0.le h2).trans zero_le_one⟩
  have h3 := Real.log_le_log (by norm_num : (0:ℝ) < 1 / 2) h1
  have h4 : Real.log (1 / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith

theorem bands_A {η H : ℝ} {r : Side → ℝ} (he : Eta η) (hH : 1 ≤ H) : (exA η r).bands H := by
  intro i
  have hs := he.small
  have e : (exA η r).before.place i rCenter = pt (arcC (1 - η) (η / 16) rCenter) := rfl
  have e2 : ‖arcC (1 - η) (η / 16) rCenter‖ = 1 - η := by
    have h0 : rCenter.re = 0 := by simp [rCenter]
    rw [arcC_norm hs.pos, h0, mul_zero, Real.exp_zero, mul_one]
  rw [e]
  show |Real.log ‖arcC (1 - η) (η / 16) rCenter‖| ≤ H
  rw [e2]
  exact (abs_log_le_one (by linarith [he.le]) (by linarith [he.pos])).trans hH

theorem norm_Gback : 1 / 2 ≤ ‖Gback rCenter‖ ∧ ‖Gback rCenter‖ ≤ 1 := by
  have h2 : (0:ℝ) < (2 * I).im := by simp
  have e : Gback rCenter = cupF (2 * I) := by rw [Gback, back_arg]
  rw [e]
  have h1 := hF_cupF h2.le
  set w := cupF (2 * I) with hw
  have h3 : ‖w‖ < 1 := by
    rw [hw]
    exact cupF_norm_lt h2
  refine ⟨?_, h3.le⟩
  by_contra h
  rw [not_le] at h
  have h5 : 1 - ‖w‖ ^ 2 ≤ ‖1 + w ^ 2‖ := by
    have := norm_sub_norm_le (1:ℂ) (-(w ^ 2))
    rwa [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at this
  have h6 : (0:ℝ) < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h7 : ‖hF w‖ ≤ 2 * ‖w‖ / (1 - ‖w‖ ^ 2) := by
    rw [hF, norm_div, norm_mul, Complex.norm_two]
    exact div_le_div_of_nonneg_left (by positivity) h6 h5
  rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, le_div_iff₀ h6] at h7
  nlinarith [norm_nonneg w]

theorem bands_E {H : ℝ} {r : Side → ℝ} (hH : 1 ≤ H) : (exE r).bands H := by
  intro i
  have hf : (cutStage r).reverse.f = cup ∘ exchange := by rw [check_cut]
  have e : (exE r).before.place i rCenter =
      (cup ∘ exchange) (gateK id (1 / 2) (1 / 16) rCenter) := by
    show (cutStage r).reverse.f (gateK id (1 / 2) (1 / 16) rCenter) = _
    rw [hf]
  have e2 : value ((cup ∘ exchange) (gateK id (1 / 2) (1 / 16) rCenter)) = Gback rCenter := by
    have h1 : stretch (1 / 16 / π) rCenter = rCenter := by
      have h0 : rCenter.re = 0 := by simp [rCenter]
      apply Complex.ext
      · simp [stretch, h0]
      · rfl
    have h2 := back_germ rCenter
    rwa [h1] at h2
  rw [e]
  show |Real.log ‖value ((cup ∘ exchange) (gateK id (1 / 2) (1 / 16) rCenter))‖| ≤ H
  rw [e2]
  exact (abs_log_le_one norm_Gback.1 norm_Gback.2).trans hH

end IGBlueprint.Lib.N11_4
