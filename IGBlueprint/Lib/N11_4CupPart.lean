import IGBlueprint.Lib.N11_4GateDefs
import IGBlueprint.Lib.N11_4CupMap
import IGBlueprint.Lib.N11_4Mod

/-!
# Node 11.4: the partitions and the two comparisons of the example

The true stage has one reading on each side and aims at the pole. The cut stage has in addition
the unit half-circle as a slit, with reading `0`, and aims at `i`. Its partition is the true one
read through `cup`. All gates are half-annuli.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint
open scoped Real

namespace IGBlueprint.Lib.N11_4

/-! ## Words -/

theorem cum_eq (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun m => if |m.1| ≤ r then m.2 else 0).sum :=
  Fin.sum_univ_fun_getElem (w.atSide s) fun m => if |m.1| ≤ r then m.2 else 0

theorem word_total_eq (w : Word) (s : Side) : w.total s = ((w.atSide s).map Prod.snd).sum :=
  Fin.sum_univ_fun_getElem (w.atSide s) Prod.snd

theorem ready_of_cum0 {w : Word} (hw : w.ordered) (h : ∀ s, -2 < w.cum s 0) : w.ready := by
  refine ⟨hw, ?_⟩
  rintro (h' | h')
  · refine absurd h' (not_le.2 ?_)
    rw [Finset.sum_filter]
    refine lt_of_lt_of_eq (h .left) (Finset.sum_congr rfl fun i _ => ?_)
    show (if |w.xL i| ≤ 0 then (w.left.get i).2 else 0) = if w.xL i = 0 then _ else 0
    simp only [abs_nonpos_iff]
    rfl
  · refine absurd h' (not_le.2 ?_)
    rw [Finset.sum_filter]
    refine lt_of_lt_of_eq (h .right) (Finset.sum_congr rfl fun i _ => ?_)
    show (if |w.xR i| ≤ 0 then (w.right.get i).2 else 0) = if w.xR i = 0 then _ else 0
    simp only [abs_nonpos_iff]
    rfl

theorem notMem_marks {w : Word} {x : ℝ} (h0 : x ≠ 0) (h : ∀ s, ∀ m ∈ w.atSide s, m.1 ≠ x) :
    x ∉ w.marks := by
  rintro (h' | h' | h')
  · exact h0 h'
  · obtain ⟨i, hi⟩ := h'
    exact h .left _ (List.get_mem _ i) hi
  · obtain ⟨i, hi⟩ := h'
    exact h .right _ (List.get_mem _ i) hi

/-- All sites of the words of the example are `0`, `1` or `-1`. -/
def Sites (w : Word) : Prop := ∀ s, ∀ m ∈ w.atSide s, m.1 = 0 ∨ m.1 = 1 ∨ m.1 = -1

def trueStage (r : Side → ℝ) : ChordData := ⟨⟨[(0, r .left)], [(0, r .right)]⟩, id⟩

def cutStage (r : Side → ℝ) : ChordData :=
  ⟨⟨[(0, r .left), (-1, -r .left)], [(0, r .right), (1, -r .right)]⟩, cup⟩

def fixedStage : ChordData := ⟨Word.bare, cup ∘ exchange⟩

theorem check_cut (r : Side → ℝ) :
    (cutStage r).reverse = ⟨⟨[(0, 0), (-1, r .right)], [(0, 0), (1, r .left)]⟩, cup ∘ exchange⟩ := by
  unfold ChordData.reverse cutStage
  simp [Word.check, Word.checkSide, word_total_eq, Word.atSide, Side.select, inv_neg]

/-! ## The frame -/

/-- The point of the half-annulus with coordinates `z`. -/
def arcC (ρ c : ℝ) (z : ℂ) : ℂ := ρ * Complex.exp ((c * z.re : ℝ) + π * z.im * I)

theorem arcC_cont (ρ c : ℝ) : Continuous (arcC ρ c) := by
  unfold arcC; fun_prop

theorem arcC_norm {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) (z : ℂ) : ‖arcC ρ c z‖ = ρ * Real.exp (c * z.re) := by
  rw [arcC, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, Complex.norm_exp]
  simp

theorem arcC_im (ρ c : ℝ) (z : ℂ) :
    (arcC ρ c z).im = ρ * (Real.exp (c * z.re) * Real.sin (π * z.im)) := by
  rw [arcC, Complex.im_ofReal_mul, Complex.exp_im]
  simp

theorem arcC_im_nonneg {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) {z : ℂ} (hz : z.im ∈ Icc (0:ℝ) 1) :
    0 ≤ (arcC ρ c z).im := by
  rw [arcC_im]
  have h : 0 ≤ Real.sin (π * z.im) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hz.1)
      (mul_le_of_le_one_right Real.pi_pos.le hz.2)
  exact mul_nonneg hρ.le (mul_nonneg (Real.exp_pos _).le h)

theorem arcC_im_pos {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) {z : ℂ} (hz : z.im ∈ Ioo (0:ℝ) 1) :
    0 < (arcC ρ c z).im := by
  rw [arcC_im]
  have h : 0 < Real.sin (π * z.im) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hz.1)
      (mul_lt_of_lt_one_right Real.pi_pos hz.2)
  exact mul_pos hρ (mul_pos (Real.exp_pos _) h)

theorem arcC_inj {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) : InjOn (arcC ρ c) withRails := by
  intro z hz w hw h
  have h1 := congrArg norm h
  rw [arcC_norm hρ, arcC_norm hρ] at h1
  have h2 : z.re = w.re := by
    have h3 := Real.exp_injective (mul_left_cancel₀ hρ.ne' h1)
    exact mul_left_cancel₀ hc.ne' h3
  have h4 : Complex.exp (π * z.im * I) = Complex.exp (π * w.im * I) := by
    unfold arcC at h
    have h5 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') h
    rw [Complex.exp_add, Complex.exp_add, h2] at h5
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h5
  have hb : ∀ u : ℂ, u.im ∈ Icc (0:ℝ) 1 → -π < (π * u.im * I : ℂ).im ∧ (π * u.im * I : ℂ).im ≤ π := by
    intro u hu
    have e : (π * u.im * I : ℂ).im = π * u.im := by simp
    rw [e]
    exact ⟨lt_of_lt_of_le (neg_neg_of_pos Real.pi_pos) (mul_nonneg Real.pi_pos.le hu.1),
      mul_le_of_le_one_right Real.pi_pos.le hu.2⟩
  have h6 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hb z hz.2).1 (hb z hz.2).2 (hb w hw.2).1
    (hb w hw.2).2 h4
  have h7 := congrArg Complex.im h6
  have h8 : π * z.im = π * w.im := by simpa using h7
  exact Complex.ext h2 (mul_left_cancel₀ Real.pi_ne_zero h8)

/-- What the partitions of the example use of the chart `k` of the half-disc. -/
structure Frame (k l : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ k (ball 0 1)
  inj : InjOn k (ball 0 1)
  zero : k 0 = 0
  up : ∀ c ∈ HD, 0 < (k c).im
  down : ∀ z : ℂ, 0 < z.im → 0 < (l z).im
  lk : ∀ c : ℂ, ‖c‖ < 1 → 0 ≤ c.im → l (k c) = c
  real : ∀ t : ℝ, |t| < 1 → ∃ u : ℝ, k t = u ∧ |u| < 1 ∧ (0 < t → 0 < u) ∧ (t < 0 → u < 0)

theorem frame_id : Frame id id where
  diff := differentiableOn_id
  inj := injOn_id _
  zero := rfl
  up _ h := h.2
  down _ h := h
  lk _ _ _ := rfl
  real t ht := ⟨t, rfl, ht, id, id⟩

theorem cupF_hF_closed {c : ℂ} (hc : ‖c‖ < 1) (hc0 : 0 ≤ c.im) : cupF (hF c) = c := by
  set S : Set ℂ := {c : ℂ | ‖c‖ < 1 ∧ 0 ≤ c.im} with hS
  have h1 : EqOn (fun c => cupF (hF c)) id HD := fun c hc => cupF_hF hc
  have hcont : ContinuousOn (fun c => cupF (hF c)) S := by
    refine cupF_cont.comp_continuousOn ?_
    exact (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add (continuousOn_id.pow 2)) fun c hc => one_add_sq_ne hc.1
  refine h1.of_subset_closure hcont continuousOn_id (fun c hc => ⟨hc.1, hc.2.le⟩)
    (fun c hc => ?_) ⟨hc, hc0⟩
  have h2 : Tendsto (fun t : ℝ => c + t * I) (𝓝[>] 0) (𝓝 c) := by
    have h3 : Continuous fun t : ℝ => c + t * I := by fun_prop
    have h4 := h3.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h2 ?_
  have h5 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖c + t * I‖ < 1 :=
    h2.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds hc.1)
  filter_upwards [h5, self_mem_nhdsWithin] with t ht ht0
  have ht' : (0:ℝ) < t := ht0
  refine ⟨ht, ?_⟩
  simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
  linarith [hc.2]

theorem hF_inj : InjOn hF (ball 0 1) := by
  intro a ha b hb h
  rw [mem_ball_zero_iff] at ha hb
  have hna := one_add_sq_ne ha
  have hnb := one_add_sq_ne hb
  rw [hF, hF, div_eq_div_iff hna hnb] at h
  have h1 : (a - b) * (1 - a * b) = 0 := by linear_combination (1 / 2 : ℂ) * h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact sub_eq_zero.1 h2
  · have h3 : a * b = 1 := by linear_combination -h2
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    nlinarith [norm_nonneg a, norm_nonneg b]

theorem hF_diff : DifferentiableOn ℂ hF (ball 0 1) :=
  (differentiableOn_id.const_mul 2).div ((differentiableOn_const 1).add (differentiableOn_id.pow 2))
    fun c hc => one_add_sq_ne (mem_ball_zero_iff.1 hc)

theorem frame_hF : Frame hF cupF where
  diff := hF_diff
  inj := hF_inj
  zero := by simp [hF]
  up _ h := hF_im_pos h
  down _ h := cupF_im_pos h
  lk _ h h0 := cupF_hF_closed h h0
  real t ht := by
    have h1 : (0:ℝ) < 1 + t ^ 2 := by positivity
    have h2 := abs_lt.1 ht
    refine ⟨2 * t / (1 + t ^ 2), by rw [hF]; push_cast; rfl, ?_, fun h => by positivity,
      fun h => div_neg_of_neg_of_pos (by linarith) h1⟩
    rw [abs_lt, lt_div_iff₀ h1, div_lt_iff₀ h1]
    constructor
    · nlinarith [mul_pos (sub_pos.2 h2.1) (sub_pos.2 h2.1)]
    · nlinarith [mul_pos (sub_pos.2 h2.2) (sub_pos.2 h2.2)]

def gateK (k : ℂ → ℂ) (ρ c : ℝ) : Gate := fun z => pt (k (arcC ρ c z))

def coreK (k : ℂ → ℂ) (ρ : ℝ) : SphereMap := atInfinity k ∘ dilation ρ ∘ cup

def partK (d : ChordData) (k : ℂ → ℂ) (ρ c : ℝ) : Partition 1 :=
  ⟨d, coreK k ρ, fun _ => gateK k ρ c⟩

theorem coreK_pt (k : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : coreK k ρ (pt z) = pt (k (ρ * cupF z)) := rfl
theorem coreK_pole (k : ℂ → ℂ) (ρ : ℝ) : coreK k ρ pole = pt (k (ρ * I)) := rfl

/-- The size conditions on a half-annulus. -/
structure Small (ρ c : ℝ) : Prop where
  pos : 0 < ρ
  cpos : 0 < c
  outer : ρ * Real.exp (4 * c) < 1
  cle : c ≤ 1

theorem Small.lt_one {ρ c : ℝ} (h : Small ρ c) : ρ < 1 := by
  have h1 : 1 ≤ Real.exp (4 * c) := Real.one_le_exp (by linarith [h.cpos])
  exact lt_of_le_of_lt (le_mul_of_one_le_right h.pos.le h1) h.outer

theorem Small.arc_lt {ρ c : ℝ} (h : Small ρ c) {z : ℂ} (hz : |z.re| < 4) : ‖arcC ρ c z‖ < 1 := by
  rw [arcC_norm h.pos]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.pos.le) h.outer
  have := (abs_lt.1 hz).2
  nlinarith [h.cpos]

/-- The half-disc of radius `ρ`. -/
def HDr (ρ : ℝ) : Set ℂ := {w | ‖w‖ < ρ ∧ 0 < w.im}

theorem cupF_image : cupF '' {z : ℂ | 0 < z.im} = HD := by
  refine Subset.antisymm ?_ fun c hc => ⟨hF c, hF_im_pos hc, cupF_hF hc⟩
  rintro _ ⟨z, hz, rfl⟩
  exact cupF_mem_HD hz

theorem dil_HD {ρ : ℝ} (hρ : 0 < ρ) : (fun w : ℂ => (ρ:ℂ) * w) '' HD = HDr ρ := by
  have hρc : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · show ‖(ρ:ℂ) * w‖ < ρ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      exact mul_lt_of_lt_one_right hρ hw.1
    · show 0 < ((ρ:ℂ) * w).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos hρ hw.2
  · refine ⟨w / ρ, ⟨?_, ?_⟩, by field_simp⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]
      exact hw.1
    · rw [Complex.div_ofReal_im]
      exact div_pos hw.2 hρ

theorem common_eq {k : ℂ → ℂ} {d : ChordData} {ρ c : ℝ} (hρ : 0 < ρ) :
    (partK d k ρ c).common = pt '' (k '' HDr ρ) := by
  rw [← dil_HD hρ, ← cupF_image]
  show coreK k ρ '' (pt '' {z : ℂ | 0 < z.im}) = _
  simp only [image_image]
  rfl

theorem HDr_sub {ρ : ℝ} (hρ : ρ < 1) : HDr ρ ⊆ ball (0:ℂ) 1 := fun _ h =>
  mem_ball_zero_iff.2 (h.1.trans hρ)

theorem HDr_open (ρ : ℝ) : IsOpen (HDr ρ) :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)

theorem HDr_conn {ρ : ℝ} (hρ : 0 < ρ) : IsConnected (HDr ρ) := by
  have e : HDr ρ = ball (0:ℂ) ρ ∩ {w : ℂ | 0 < w.im} := by
    ext w
    simp [HDr]
  refine ⟨⟨(ρ/2 : ℝ) * I, ?_, ?_⟩, ?_⟩
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  · simpa using hρ
  · rw [e]
    exact ((convex_ball (0:ℂ) ρ).inter (convex_halfSpace_im_gt 0)).isPreconnected

theorem Frame.open_image {k l : ℂ → ℂ} (hf : Frame k l) {s : Set ℂ} (hs : s ⊆ ball 0 1)
    (ho : IsOpen s) : IsOpen (k '' s) := disc_open hf.diff hf.inj hs ho

theorem half_conn : IsConnected half := by
  refine ⟨⟨pt I, mem_half.2 (by simp)⟩, ?_⟩
  exact (convex_halfSpace_im_gt 0).isPreconnected.image _ pt_cont.continuousOn

theorem half_open : IsOpen half :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)

theorem stripChart_K {k l : ℂ → ℂ} (hf : Frame k l) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (d : ChordData) (c : ℝ) :
    StripChart (coreK k ρ) (partK d k ρ c).common (pt 0) (coreK k ρ pole) := by
  have hdil : ∀ w : ℂ, ‖w‖ ≤ 1 → (ρ:ℂ) * w ∈ ball (0:ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hρ.le hw) hρ1
  have hI : ‖I‖ ≤ 1 := Complex.norm_I.le
  have hfin : ∀ z : ℂ, 0 ≤ z.im → (ρ:ℂ) * cupF z ∈ ball (0:ℂ) 1 := fun z hz =>
    hdil _ (cupF_norm_le hz)
  have hinj : InjOn (coreK k ρ) (closure half) := by
    have hk : ∀ a b : ℂ, a ∈ ball (0:ℂ) 1 → b ∈ ball (0:ℂ) 1 → pt (k a) = pt (k b) → a = b :=
      fun a b ha hb h => hf.inj ha hb (pt_inj h)
    have hρc : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    intro p hp q hq h
    rcases closure_half_cases hp with rfl | ⟨z, hz, rfl⟩ <;>
      rcases closure_half_cases hq with rfl | ⟨w, hw, rfl⟩
    · rfl
    · have h1 := hk _ _ (hdil I hI) (hfin w hw) h
      exact absurd (mul_left_cancel₀ hρc h1).symm (cupF_ne_I hw)
    · have h1 := hk _ _ (hfin z hz) (hdil I hI) h
      exact absurd (mul_left_cancel₀ hρc h1) (cupF_ne_I hz)
    · have h1 := hk _ _ (hfin z hz) (hfin w hw) h
      rw [cupF_inj hz hw (mul_left_cancel₀ hρc h1)]
  have hcont : ContinuousOn (coreK k ρ) (closure half) := by
    have hm : ContinuousOn (atInfinity k) (pt '' ball (0:ℂ) 1) := by
      rintro _ ⟨w, hw, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      show ContinuousAt (atInfinity k) ((w : ℂ) : OnePoint ℂ)
      rw [OnePoint.continuousAt_coe]
      exact pt_cont.continuousAt.comp (hf.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hw))
    have hd : Continuous (dilation ρ) := by
      have e : dilation ρ = OnePoint.map (Homeomorph.mulLeft₀ (ρ:ℂ) (Complex.ofReal_ne_zero.2 hρ.ne')) := rfl
      rw [e]
      exact (Homeomorph.onePointCongr (Homeomorph.mulLeft₀ (ρ:ℂ)
        (Complex.ofReal_ne_zero.2 hρ.ne'))).continuous
    refine hm.comp (hd.comp_continuousOn cup_cont) fun p hp => ?_
    rcases closure_half_cases hp with rfl | ⟨z, hz, rfl⟩
    · exact ⟨_, hdil I hI, rfl⟩
    · exact ⟨_, hfin z hz, rfl⟩
  have hcom : (partK d k ρ c).common = coreK k ρ '' half := rfl
  refine ⟨⟨⟨⟨⟨half_open, half_conn⟩, ?_, ?_, hcont.mono subset_closure, ?_⟩, hcont⟩, ?_, rfl⟩, hinj⟩
  · refine ⟨?_, ?_⟩
    · rw [common_eq hρ]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (hf.open_image (HDr_sub hρ1) (HDr_open ρ))
    · rw [hcom]
      exact half_conn.image _ (hcont.mono subset_closure)
  · exact (hinj.mono subset_closure).bijOn_image
  · intro z hz _
    have hz' : 0 < z.im := mem_half.1 hz
    have e : localCoord (coreK k ρ) = fun z => k (ρ * cupF z) := rfl
    rw [e]
    have h1 : DifferentiableAt ℂ cupF z :=
      cupF_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz')
    have h2 := hf.diff.differentiableAt (isOpen_ball.mem_nhds (hfin z hz'.le))
    exact h2.comp z (h1.const_mul _)
  · rw [coreK_pt, cupF_zero, mul_zero, hf.zero]

theorem wall_sub {k : ℂ → ℂ} {d : ChordData} {ρ c : ℝ} (hρ : 0 < ρ) :
    (partK d k ρ c).wall ⊆ pt '' (k '' {w : ℂ | ‖w‖ = ρ ∧ 0 ≤ w.im}) := by
  intro p hp
  obtain ⟨_, z, hz, rfl⟩ := mem_iUnion.1 hp
  refine ⟨_, ⟨arcC ρ c z, ⟨?_, arcC_im_nonneg hρ c hz.1.2⟩, rfl⟩, rfl⟩
  rw [arcC_norm hρ, hz.2, mul_zero, Real.exp_zero, mul_one]

theorem mem_wall {k : ℂ → ℂ} {d : ChordData} {ρ c : ℝ} (hρ : 0 < ρ) {w : ℂ} (hw : ‖w‖ = ρ)
    (hw0 : 0 ≤ w.im) : pt (k w) ∈ (partK d k ρ c).wall := by
  refine mem_iUnion.2 ⟨0, ⟨0, w.arg / π⟩, ⟨⟨by simp, ?_⟩, rfl⟩, ?_⟩
  · exact ⟨div_nonneg (Complex.arg_nonneg_iff.2 hw0) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Complex.arg_le_pi w)⟩
  · have e : arcC ρ c ⟨0, w.arg / π⟩ = w := by
      have e1 : ((π:ℂ) * ((w.arg / π : ℝ) : ℂ) * I) = w.arg * I := by
        push_cast
        field_simp
      rw [arcC]
      simp only [mul_zero, Complex.ofReal_zero, zero_add]
      rw [e1, ← hw, Complex.norm_mul_exp_arg_mul_I]
    show pt (k (arcC ρ c ⟨0, w.arg / π⟩)) = _
    rw [e]

theorem isComp_K {k l : ℂ → ℂ} (hf : Frame k l) {ρ c : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (d : ChordData) : IsComp (half \ (partK d k ρ c).wall) (partK d k ρ c).common := by
  set W := (partK d k ρ c).wall with hW
  set U := (partK d k ρ c).common with hU
  have hUe : U = pt '' (k '' HDr ρ) := common_eq hρ
  have hUo : IsOpen U := by
    rw [hUe]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (hf.open_image (HDr_sub hρ1) (HDr_open ρ))
  have hUc : IsConnected U := by
    rw [hUe]
    exact ((HDr_conn hρ).image _ (hf.diff.continuousOn.mono (HDr_sub hρ1))).image _
      pt_cont.continuousOn
  have hsub : U ⊆ half \ W := by
    rw [hUe]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨mem_half.2 (hf.up w ⟨hw.1.trans hρ1, hw.2⟩), fun h => ?_⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := wall_sub hρ h
    have h1 := hf.inj (mem_ball_zero_iff.2 (hv.1.trans_lt hρ1)) (HDr_sub hρ1 hw) (pt_inj e)
    rw [h1] at hv
    exact hw.1.ne hv.1
  obtain ⟨p, hp⟩ := hUc.nonempty
  refine ⟨p, hsub hp, Subset.antisymm (hUc.isPreconnected.subset_connectedComponentIn hp hsub) ?_⟩
  set K : Set ℂ := closedBall 0 ρ ∩ {w : ℂ | 0 ≤ w.im} with hK
  have hKb : K ⊆ ball (0:ℂ) 1 := fun w hw =>
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw.1).trans_lt hρ1)
  have hKc : IsClosed (pt '' (k '' K)) := by
    refine ((IsCompact.image_of_continuousOn ?_ (hf.diff.continuousOn.mono hKb)).image
      pt_cont).isClosed
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hUK : closure U ⊆ pt '' (k '' K) := by
    refine closure_minimal ?_ hKc
    rw [hUe]
    exact image_mono (image_mono fun w hw => ⟨mem_closedBall_zero_iff.2 hw.1.le, hw.2.le⟩)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hUo
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
    (fun q hq => ?_) ⟨p, mem_connectedComponentIn (hsub hp), hp⟩
  by_cases hqc : q ∈ closure U
  swap
  · exact Or.inr hqc
  refine Or.inl ?_
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hUK hqc
  have hq' := connectedComponentIn_subset _ _ hq
  have h1 : 0 < (k w).im := mem_half.1 hq'.1
  have h2 := hf.down _ h1
  have h3 : l (k w) = w := hf.lk w (mem_ball_zero_iff.1 (hKb hw)) hw.2
  rw [h3] at h2
  have h4 : ‖w‖ < ρ := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw.1) fun h => hq'.2 ?_
    exact mem_wall hρ h hw.2
  rw [hUe]
  exact ⟨_, ⟨w, ⟨h4, h2⟩, rfl⟩, rfl⟩

theorem gate_common {k l : ℂ → ℂ} (hf : Frame k l) {ρ c : ℝ} (hs : Small ρ c) (d : ChordData)
    {z : ℂ} (hz : z ∈ rect) : gateK k ρ c z ∈ (partK d k ρ c).common ↔ z.re < 0 := by
  have hn : ‖arcC ρ c z‖ < ρ ↔ z.re < 0 := by
    rw [arcC_norm hs.pos, mul_lt_iff_lt_one_right hs.pos, Real.exp_lt_one_iff]
    exact ⟨fun h => by nlinarith [hs.cpos], fun h => by nlinarith [hs.cpos]⟩
  rw [common_eq hs.pos, ← hn]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, e⟩
    have h1 := hf.inj (HDr_sub hs.lt_one hw) (mem_ball_zero_iff.2 (hs.arc_lt hz.1)) (pt_inj e)
    rw [← h1]
    exact hw.1
  · intro h
    exact ⟨_, ⟨_, ⟨h, arcC_im_pos hs.pos c hz.2⟩, rfl⟩, rfl⟩

/-- The point of a rail: a real point of the gate. -/
theorem gate_rail {k l : ℂ → ℂ} (hf : Frame k l) {ρ c : ℝ} (hs : Small ρ c) {z : ℂ}
    (hz : z ∈ withRails \ rect) :
    ∃ t u : ℝ, |t| < 1 ∧ t ≠ 0 ∧ arcC ρ c z = t ∧ k t = u ∧ |u| < 1 ∧ u ≠ 0 ∧
      ∃ s : Side, u ∈ s.ray := by
  have him : z.im = 0 ∨ z.im = 1 := by
    have h1 := hz.1.2
    by_contra h
    push Not at h
    exact hz.2 ⟨hz.1.1, lt_of_le_of_ne h1.1 h.1.symm, lt_of_le_of_ne h1.2 h.2⟩
  have hlt : ρ * Real.exp (c * z.re) < 1 := arcC_norm hs.pos c z ▸ hs.arc_lt hz.1.1
  have hpos : 0 < ρ * Real.exp (c * z.re) := mul_pos hs.pos (Real.exp_pos _)
  obtain ⟨t, ht1, ht0, e⟩ : ∃ t : ℝ, |t| < 1 ∧ t ≠ 0 ∧ arcC ρ c z = t := by
    rcases him with h | h
    · refine ⟨ρ * Real.exp (c * z.re), by rwa [abs_of_pos hpos], hpos.ne', ?_⟩
      rw [arcC, h]
      push_cast
      simp
    · refine ⟨-(ρ * Real.exp (c * z.re)), by rwa [abs_neg, abs_of_pos hpos], by linarith, ?_⟩
      rw [arcC, h, Complex.exp_add]
      push_cast
      rw [mul_one, Complex.exp_pi_mul_I]
      ring
  obtain ⟨u, hu, hu1, hup, hun⟩ := hf.real t ht1
  rcases lt_or_gt_of_ne ht0 with h | h
  · exact ⟨t, u, ht1, ht0, e, hu, hu1, (hun h).ne, .left, by
      simpa [Side.ray, Side.sign] using hun h⟩
  · exact ⟨t, u, ht1, ht0, e, hu, hu1, (hup h).ne', .right, by
      simpa [Side.ray, Side.sign] using hup h⟩

theorem clearW_K {k l : ℂ → ℂ} (hf : Frame k l) {ρ c : ℝ} (hs : Small ρ c) (d : ChordData)
    (hsites : Sites d.w) {δ : ℝ} (hδ : δ ≤ c / π) {G : ℂ → ℂ}
    (hG : (value ∘ d.f ∘ gateK k ρ c ∘ stretch (c / π)) =ᶠ[𝓝 rCenter] G)
    (hr : δ ≤ ‖deriv G rCenter‖ / ‖G rCenter‖) : clearW (gateK k ρ c) d δ := by
  have hsub : arcC ρ c '' withRails ⊆ ball (0:ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_ball_zero_iff.2 (hs.arc_lt hz.1)
  have hrect : rect ⊆ withRails := fun z h => ⟨h.1, Ioo_subset_Icc_self h.2⟩
  have hc1 : c / π ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [hs.cle, Real.two_le_pi]
  refine ⟨?_, ?_, ?_, ?_, c / π, ⟨(min_le_left _ _).trans hδ, hc1⟩, ?_, ?_⟩
  · exact pt_cont.comp_continuousOn
      (hf.diff.continuousOn.comp (arcC_cont ρ c).continuousOn (mapsTo_iff_image_subset.2 hsub))
  · intro z hz w hw h
    exact arcC_inj hs.pos hs.cpos hz hw
      (hf.inj (hsub ⟨z, hz, rfl⟩) (hsub ⟨w, hw, rfl⟩) (pt_inj h))
  · intro z hz
    exact mem_half.2 (hf.up _ ⟨mem_ball_zero_iff.1 (hsub ⟨z, hrect hz, rfl⟩),
      arcC_im_pos hs.pos c hz.2⟩)
  · intro z hz
    obtain ⟨t, u, -, -, e, hu, hu1, hu0, s, hus⟩ := gate_rail hf hs hz
    refine ⟨s, u, hus, by rw [gateK, e, hu]; rfl, notMem_marks hu0 fun s' m hm h => ?_⟩
    have h1 := abs_lt.1 hu1
    rcases hsites s' m hm with h2 | h2 | h2 <;> rw [h2] at h
    · exact hu0 h.symm
    · linarith [h1.2]
    · linarith [h1.1]
  · have e : (value ∘ gateK k ρ c ∘ stretch (c / π)) = fun z => k (ρ * Complex.exp (π * z)) := by
      funext z
      show k (arcC ρ c (stretch (c / π) z)) = _
      have e1 : arcC ρ c (stretch (c / π) z) = ρ * Complex.exp (π * z) := by
        have e2 : ((c * (z.re / (c / π)) : ℝ) : ℂ) + π * z.im * I = π * z := by
          have e3 : c * (z.re / (c / π)) = π * z.re := by
            have := hs.cpos.ne'
            field_simp
          conv_rhs => rw [← Complex.re_add_im z]
          rw [e3]
          push_cast
          ring
        rw [arcC]
        simp only [stretch]
        rw [e2]
      rw [e1]
    rw [e]
    intro z hz
    have h1 : ‖(ρ:ℂ) * Complex.exp (π * z)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.pos.le, Complex.norm_exp,
        Complex.re_ofReal_mul]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hs.pos.le) hs.outer
      have h2 := (abs_lt.1 hz.1).2
      have h3 : π * (4 * (c / π)) = 4 * c := by
        have := Real.pi_ne_zero
        field_simp
      have h4 := mul_lt_mul_of_pos_left h2 Real.pi_pos
      linarith
    refine DifferentiableAt.differentiableWithinAt ?_
    have h5 : DifferentiableAt ℂ (fun z => (ρ:ℂ) * Complex.exp (π * z)) z := by fun_prop
    exact (hf.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1))).comp z h5
  · show δ ≤ ‖deriv (value ∘ d.f ∘ gateK k ρ c ∘ stretch (c / π)) rCenter‖ /
      ‖(value ∘ d.f ∘ gateK k ρ c ∘ stretch (c / π)) rCenter‖
    rw [hG.deriv_eq, hG.eq_of_nhds]
    exact hr

theorem validW_K {k l : ℂ → ℂ} (hf : Frame k l) {ρ c : ℝ} (hs : Small ρ c) (d : ChordData)
    (hgood : d.good) {N : ℕ} {B δ : ℝ} (hb : d.bounded N B) (hsites : Sites d.w)
    (hδ : δ ≤ c / π) {G : ℂ → ℂ}
    (hG : (value ∘ d.f ∘ gateK k ρ c ∘ stretch (c / π)) =ᶠ[𝓝 rCenter] G)
    (hr : δ ≤ ‖deriv G rCenter‖ / ‖G rCenter‖) : Partition.validW (partK d k ρ c) N B δ :=
  ⟨hgood, hb, fun _ => clearW_K hf hs d hsites hδ hG hr,
    fun i j h => absurd (Subsingleton.elim i j) h,
    stripChart_K hf hs.pos hs.lt_one d c, isComp_K hf hs.pos hs.lt_one d,
    fun _ z hz => gate_common hf hs d hz⟩

/-- A cap which contains the pole: a ray of the imaginary axis misses the wall. -/
theorem inCap_K {k l : ℂ → ℂ} (hf : Frame k l) {ρ c : ℝ} (hs : Small ρ c) (d : ChordData)
    {T : ℝ} (hT0 : 0 < T) (hT : k (ρ * Real.exp c * I) = T * I)
    (hray : ∀ t : ℝ, T ≤ t → ρ < ‖l (t * I)‖) : (partK d k ρ c).inCap 0 pole := by
  have hg : gateK k ρ c (1 + rCenter) = pt (T * I) := by
    have e : arcC ρ c (1 + rCenter) = ρ * Real.exp c * I := by
      have h1 : (1 + rCenter).re = 1 := by simp [rCenter]
      have h2 : (1 + rCenter).im = 1 / 2 := by simp [rCenter]
      rw [arcC, h1, h2, mul_one, Complex.exp_add, ← Complex.ofReal_exp]
      have e3 : (π : ℂ) * ((1 / 2 : ℝ) : ℂ) * I = π / 2 * I := by push_cast; ring
      rw [e3, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      ring
    rw [gateK, e, hT]
  set R : Set Sph := (fun t : ℝ => pt (t * I)) '' Ici T with hR
  have hRc : IsPreconnected R := isPreconnected_Ici.image _
    (pt_cont.comp (by fun_prop)).continuousOn
  have hpole : pole ∈ closure R := by
    have h : Tendsto (fun n : ℕ => pt (((T + n : ℝ) : ℂ) * I)) atTop (𝓝 pole) := by
      have h1 : Tendsto (fun n : ℕ => ((T + n : ℝ) : ℂ) * I) atTop (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        have e : (fun n : ℕ => ‖((T + n : ℝ) : ℂ) * I‖) = fun n : ℕ => T + n := by
          funext n
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg]
          positivity
        rw [e]
        exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
      have h2 : Tendsto ((↑) : ℂ → OnePoint ℂ) (Filter.coclosedCompact ℂ) (𝓝 ∞) :=
        OnePoint.tendsto_coe_infty
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h2
      exact h2.comp h1
    exact mem_closure_of_tendsto h (Eventually.of_forall fun n =>
      ⟨T + n, by simp, rfl⟩)
  have hRp : IsPreconnected (insert pole R) :=
    hRc.subset_closure (subset_insert _ _) (insert_subset hpole subset_closure)
  have hsub : insert pole R ⊆ closure half \ ((partK d k ρ c).gate 0 '' transverse) := by
    have htr : ∀ p ∈ (partK d k ρ c).gate 0 '' transverse,
        ∃ w : ℂ, ‖w‖ = ρ ∧ 0 ≤ w.im ∧ p = pt (k w) := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨arcC ρ c z, ?_, arcC_im_nonneg hs.pos c hz.1.2, rfl⟩
      rw [arcC_norm hs.pos, hz.2, mul_zero, Real.exp_zero, mul_one]
    rintro p (rfl | ⟨t, ht, rfl⟩)
    · refine ⟨N4_5.pole_mem_closure_half, fun h => ?_⟩
      obtain ⟨w, -, -, e⟩ := htr _ h
      exact pt_ne_pole _ e.symm
    · have ht0 : 0 < t := hT0.trans_le ht
      refine ⟨subset_closure (mem_half.2 (by simpa using ht0)), fun h => ?_⟩
      obtain ⟨w, hw, hw0, e⟩ := htr _ h
      have h1 := hray t ht
      rw [pt_inj e, hf.lk w (hw.trans_lt hs.lt_one) hw0, hw] at h1
      exact lt_irrefl _ h1
  show pole ∈ connectedComponentIn (closure half \ ((partK d k ρ c).gate 0 '' transverse))
    ((partK d k ρ c).gate 0 (1 + rCenter))
  refine hRp.subset_connectedComponentIn (mem_insert_of_mem _ ?_) hsub (mem_insert _ _)
  exact ⟨T, self_mem_Ici, hg.symm⟩

theorem ray_id {ρ c : ℝ} (hs : Small ρ c) (t : ℝ) (ht : ρ * Real.exp c ≤ t) :
    ρ < ‖(id (t * I) : ℂ)‖ := by
  have h1 : ρ < ρ * Real.exp c := lt_mul_of_one_lt_right hs.pos (Real.one_lt_exp_iff.2 hs.cpos)
  have h2 : ρ < t := h1.trans_le ht
  rw [id, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (hs.pos.trans h2).le]
  exact h2

/-! ## Boundary points -/

/-- On the real line `cup` is either inside the interval or on the unit circle. -/
theorem cupF_real (x : ℝ) :
    (∃ t : ℝ, |t| < 1 ∧ cupF x = t) ∨ (‖cupF x‖ = 1 ∧ 0 ≤ (cupF x).im) := by
  have h0 : (0:ℝ) ≤ (x:ℂ).im := by simp
  have hs := cupW_sq h0
  have h1 := congrArg Complex.re hs
  have h2 := congrArg Complex.im hs
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
    add_zero] at h1 h2
  have hv := cupW_im x
  rcases lt_or_ge (x * x) 1 with h | h
  · have hu : (cupW x).re = 0 := by
      rcases mul_eq_zero.1 (show (cupW x).re * (cupW x).im = 0 by linarith) with h' | h'
      · exact h'
      · rw [h'] at h1
        nlinarith [mul_self_nonneg (cupW x).re]
    have e : cupDen x = ((1 + (cupW x).im : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [cupDen_re, Complex.ofReal_re]
      · rw [cupDen_im, hu, neg_zero, Complex.ofReal_im]
    have hd : 0 < 1 + (cupW x).im := by linarith
    refine Or.inl ⟨x / (1 + (cupW x).im), ?_, by rw [cupF, e, Complex.ofReal_div]⟩
    rw [abs_div, abs_of_pos hd, div_lt_one hd]
    have h3 : |x| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith
    linarith
  · have hv0 : (cupW x).im = 0 := by
      rcases mul_eq_zero.1 (show (cupW x).re * (cupW x).im = 0 by linarith) with h' | h'
      · rw [h'] at h1
        nlinarith [mul_self_nonneg (cupW x).im]
      · exact h'
    refine Or.inr ⟨?_, cupF_im_nonneg h0⟩
    have h3 : ‖cupDen x‖ = ‖(x:ℂ)‖ := by
      have h4 : ‖cupDen x‖ ^ 2 = ‖(x:ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
          cupDen_re, cupDen_im, Complex.ofReal_re, Complex.ofReal_im, hv0]
        rw [hv0] at h1
        linear_combination h1
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4
    rw [cupF, norm_div, h3]
    refine div_self (norm_ne_zero_iff.2 (Complex.ofReal_ne_zero.2 fun hx => ?_))
    rw [hx] at h
    norm_num at h

/-- A boundary point whose image by the core is not on the wall goes to a real point of the gate
chart. -/
theorem core_boundary {k : ℂ → ℂ} {d : ChordData} {ρ c : ℝ} (hs : Small ρ c) {p : Sph}
    (hp : p ∈ closure half \ half) (hw : coreK k ρ p ∉ (partK d k ρ c).wall) :
    ∃ t : ℝ, |t| < 1 ∧ coreK k ρ p = pt (k t) := by
  rcases closure_half_cases hp.1 with rfl | ⟨z, hz, rfl⟩
  · refine absurd (mem_wall (k := k) (d := d) (c := c) hs.pos (w := ρ * I) ?_ ?_) hw
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.pos.le]
    · simpa using hs.pos.le
  have hz0 : z.im = 0 := le_antisymm (not_lt.1 fun h => hp.2 (mem_half.2 h)) hz
  have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz0])
  rcases cupF_real z.re with ⟨t, ht, h⟩ | ⟨h1, h2⟩
  · refine ⟨ρ * t, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hs.pos]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hs.pos.le ht.le) hs.lt_one
    · rw [e, coreK_pt, h, Complex.ofReal_mul]
  · refine absurd ?_ hw
    rw [e, coreK_pt]
    refine mem_wall hs.pos ?_ ?_
    · rw [norm_mul, h1, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.pos.le]
    · rw [Complex.im_ofReal_mul]
      exact mul_nonneg hs.pos.le h2

/-! ## Readings -/

theorem read_tc (r : Side → ℝ) {t : ℝ} (ht : |t| < 1) :
    (trueStage r).sameReading (cutStage r) (realPt t) (realPt (2 * t / (1 + t ^ 2))) := by
  have h1 : (0:ℝ) < 1 + t ^ 2 := by positivity
  have hu : |2 * t / (1 + t ^ 2)| < 1 := by
    have h2 := abs_lt.1 ht
    rw [abs_lt, lt_div_iff₀ h1, div_lt_iff₀ h1]
    constructor
    · nlinarith [mul_pos (sub_pos.2 h2.1) (sub_pos.2 h2.1)]
    · nlinarith [mul_pos (sub_pos.2 h2.2) (sub_pos.2 h2.2)]
  have hu' : ¬ (1 : ℝ) ≤ |2 * t / (1 + t ^ 2)| := not_le.2 hu
  rcases lt_trichotomy t 0 with h | h | h
  · have h3 : 2 * t / (1 + t ^ 2) < 0 := div_neg_of_neg_of_pos (by linarith) h1
    refine Or.inr (Or.inr ⟨.left, t, by simpa [Side.ray, Side.sign] using h, _,
      by simpa [Side.ray, Side.sign] using h3, rfl, rfl, ?_⟩)
    simp [cum_eq, trueStage, cutStage, Word.atSide, Side.select, hu']
  · subst h
    exact Or.inr (Or.inl ⟨rfl, by norm_num [realPt]⟩)
  · have h3 : 0 < 2 * t / (1 + t ^ 2) := by positivity
    refine Or.inr (Or.inr ⟨.right, t, by simpa [Side.ray, Side.sign] using h, _,
      by simpa [Side.ray, Side.sign] using h3, rfl, rfl, ?_⟩)
    simp [cum_eq, trueStage, cutStage, Word.atSide, Side.select, hu']

theorem read_bf (r : Side → ℝ) {t : ℝ} (ht : |t| < 1) :
    (cutStage r).reverse.sameReading fixedStage (realPt t) (realPt t) := by
  have ht' : ¬ (1 : ℝ) ≤ |t| := not_le.2 ht
  have hc : ∀ s : Side, (cutStage r).reverse.w.cum s |t| = fixedStage.w.cum s |t| := by
    intro s
    rw [check_cut]
    cases s <;> simp [cum_eq, fixedStage, Word.bare, Word.atSide, Side.select, ht']
  rcases lt_trichotomy t 0 with h | h | h
  · exact Or.inr (Or.inr ⟨.left, t, by simpa [Side.ray, Side.sign] using h, t,
      by simpa [Side.ray, Side.sign] using h, rfl, rfl, hc _⟩)
  · subst h
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨.right, t, by simpa [Side.ray, Side.sign] using h, t,
      by simpa [Side.ray, Side.sign] using h, rfl, rfl, hc _⟩)

end IGBlueprint.Lib.N11_4
