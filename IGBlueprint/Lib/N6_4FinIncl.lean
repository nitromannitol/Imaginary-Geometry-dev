import IGBlueprint.Lib.N6_4FinPow
import IGBlueprint.Lib.N4_6ForwardCoord

/-!
# Node 6.4: inclusions of half-plane coordinates

`Incl F a b`: `F` embeds the closed half-plane in itself, fixes `0` and `∞`, and maps the real line
off `[a, b]` to the real line (`0 < a < b`). In the finite coordinate `z ↦ z / (1 - z / j)`, `j` in the
missing interval, `F` becomes an embedding `hat` which is real on one interval containing the images
of both `0` and `∞`. So its derivative has one argument with limit zero at all these points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint

/-- An inclusion of half-plane coordinates which is real off `[a, b]`. -/
structure Incl (F : SphereMap) (a b : ℝ) : Prop where
  apos : 0 < a
  ab : a < b
  cont : ContinuousOn F (closure half)
  inj : InjOn F (closure half)
  maps : MapsTo F half half
  diff : DifferentiableOn ℂ (localCoord F) H
  zero : F (pt 0) = pt 0
  top : F pole = pole
  real : ∀ x : ℝ, x ∉ Icc a b → ∃ y : ℝ, F (realPt x) = realPt y
  gap : ∃ j : ℝ, realPt j ∉ F '' closure half

theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z
theorem realPt_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := by
  exact_mod_cast OnePoint.coe_injective h
theorem realPt_mem (x : ℝ) : realPt x ∈ closure half := N4_5.pt_mem_closure_half (by simp)
theorem pole_mem : pole ∈ closure half := N4_5.pole_mem_closure_half

namespace Incl

variable {F : SphereMap} {a b : ℝ}

theorem mapsCl (I : Incl F a b) : MapsTo F (closure half) (closure half) :=
  I.maps.closure_of_continuousOn I.cont

theorem comp (I : Incl F a b) {L : SphereMap} {a' b' : ℝ} (J : Incl L a' b')
    (h : ∀ x : ℝ, x ∉ Icc a' b' → ∃ y : ℝ, y ∉ Icc a b ∧ L (realPt x) = realPt y) :
    Incl (F ∘ L) a' b' where
  apos := J.apos
  ab := J.ab
  cont := I.cont.comp J.cont J.mapsCl
  inj := I.inj.comp J.inj J.mapsCl
  maps := I.maps.comp J.maps
  diff := by
    have hm : MapsTo (localCoord L) H H := fun z hz => by
      obtain ⟨w, hw, he⟩ := J.maps ⟨z, hz, rfl⟩
      show value (L (pt z)) ∈ H
      rw [← he]
      exact hw
    refine (I.diff.comp J.diff hm).congr fun z hz => ?_
    obtain ⟨w, hw, he⟩ := J.maps ⟨z, hz, rfl⟩
    show value (F (L (pt z))) = value (F (pt (value (L (pt z)))))
    rw [← he]
    rfl
  zero := by rw [Function.comp_apply, J.zero, I.zero]
  top := by rw [Function.comp_apply, J.top, I.top]
  real := fun x hx => by
    obtain ⟨y, hy, he⟩ := h x hx
    obtain ⟨y', hy'⟩ := I.real y hy
    exact ⟨y', by rw [Function.comp_apply, he, hy']⟩
  gap := by
    obtain ⟨j, hj⟩ := I.gap
    refine ⟨j, fun h => hj ?_⟩
    obtain ⟨x, hx, he⟩ := h
    exact ⟨L x, J.mapsCl hx, he⟩

end Incl

/-- Strict monotonicity of the boundary values of an embedding. -/
theorem strictMono_of {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H)
    (hm : MapsTo f H H) (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im}) {l r : ℝ}
    (hr : ∀ t ∈ Ioo l r, (f (t : ℂ)).im = 0) :
    StrictMonoOn (fun t : ℝ => (f (t : ℂ)).re) (Ioo l r) := by
  have hext : ∀ x ∈ Ioo l r, ∃ δ > 0, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (x : ℂ) δ) ∧
      EqOn G f (ball (x : ℂ) δ ∩ QuantumZipper.H) ∧
      (∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (G z).im = 0) ∧
      MapsTo G (ball (x : ℂ) δ ∩ QuantumZipper.H) QuantumZipper.H ∧
      InjOn G (ball (x : ℂ) δ ∩ QuantumZipper.H) ∧ G x = f x := by
    intro x hx
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
    have hre : ∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (f z).im = 0 := fun z hz hz0 => by
      have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz0])
      rw [e]
      refine hr _ (hb ?_)
      rw [e, mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] at hz
      rwa [mem_ball, Real.dist_eq]
    obtain ⟨G, hG, hGe, -⟩ := QuantumZipper.CA.exists_reflection_extension (g := f) (x := x) (r := δ)
      (hd.mono inter_subset_left) (hc.mono inter_subset_left) hre
    have he : EqOn G f (ball (x : ℂ) δ ∩ QuantumZipper.H) := fun z hz =>
      hGe ⟨(show 0 < z.im from hz.2).le, hz.1⟩
    refine ⟨δ, hδ, G, hG, he, fun z hz hz0 => ?_, fun z hz => ?_, fun z hz w hw h => ?_, ?_⟩
    · rw [hGe ⟨hz0.ge, hz⟩]
      exact hre z hz hz0
    · rw [he hz]
      exact hm hz.2
    · rw [he hz, he hw] at h
      exact hi hz.2 hw.2 h
    · exact hGe ⟨by simp [QuantumZipper.Hbar], mem_ball_self hδ⟩
  have h1 := (N4_6ForwardCoord.forward_real_mono (F := f) (l := l) (r := r) fun x hx => by
    obtain ⟨δ, hδ, G, h1, h2, h3, h4, h5, -⟩ := hext x hx
    exact ⟨δ, hδ, G, h1, h2, h3, h4, h5⟩).2
  refine h1.congr fun x hx => ?_
  obtain ⟨δ, hδ, G, h1, h2, h3, h4, h5, h6⟩ := hext x hx
  rw [(N4_6ForwardCoord.realValue_eq h1.continuousOn h2 (mem_ball_self hδ)).2, h6]

theorem value_real (x : ℝ) : value (realPt x) = x := rfl

/-- The finite coordinate which sends `j` to `∞`, `0` to `0` and `∞` to `-j`. -/
abbrev up (j : ℝ) : SphereMap := mb j (j ^ 2) (-j)
/-- Its inverse. -/
abbrev dn (j : ℝ) : SphereMap := mb (-j) (j ^ 2) j

theorem up_zero {j : ℝ} (hj : j ≠ 0) : up j (pt 0) = pt 0 := by
  have h := mb_real (p := j) (c := j ^ 2) (d := -j) (x := 0) hj.symm
  have e : -j - j ^ 2 / (0 - j) = 0 := by field_simp; ring
  rw [e] at h
  simpa [realPt] using h

theorem dn_up {j : ℝ} (hj : j ≠ 0) (x : Sph) : dn j (up j x) = x := mb_mb (pow_ne_zero 2 hj) x
theorem up_dn {j : ℝ} (hj : j ≠ 0) (x : Sph) : up j (dn j x) = x := mb_mb (pow_ne_zero 2 hj) x

theorem dn_zero {j : ℝ} (hj : j ≠ 0) : dn j (pt 0) = pt 0 := by
  rw [← up_zero hj, dn_up hj, up_zero hj]

theorem up_pt {j : ℝ} {z : ℂ} (hz : z ≠ j) : up j (pt z) = pt (mc j (j ^ 2) (-j) z) := mb_pt hz
theorem dn_pt {j : ℝ} {z : ℂ} (hz : z ≠ (-j : ℝ)) : dn j (pt z) = pt (mc (-j) (j ^ 2) j z) :=
  mb_pt hz
theorem up_pole {j : ℝ} : up j pole = realPt (-j) := mb_pole
theorem up_real {j x : ℝ} (hx : x ≠ j) : up j (realPt x) = realPt (-j - j ^ 2 / (x - j)) :=
  mb_real hx
theorem dn_real {j x : ℝ} (hx : x ≠ -j) : dn j (realPt x) = realPt (j - j ^ 2 / (x - -j)) :=
  mb_real hx

/-- The images of the two ends of the missing interval. -/
def lo (j b : ℝ) : ℝ := -j - j ^ 2 / (b - j)
def hi (j a : ℝ) : ℝ := -j - j ^ 2 / (a - j)

theorem lo_lt {j b : ℝ} (hj : 0 < j) (hb : j < b) : lo j b < -j := by
  have : 0 < j ^ 2 / (b - j) := div_pos (by positivity) (by linarith)
  unfold lo; linarith

theorem hi_pos {j a : ℝ} (ha : 0 < a) (haj : a < j) : 0 < hi j a := by
  have hj : 0 < j := ha.trans haj
  have h1 : 0 < j - a := by linarith
  have e : hi j a = j * a / (j - a) := by
    unfold hi
    rw [show a - j = -(j - a) by ring, div_neg]
    field_simp
    ring
  rw [e]
  positivity

/-- Below the pole of `dn` the real values are above `b`, beyond it below `a`. -/
theorem dn_real_gt {j a t : ℝ} (hj : 0 < j) (haj : a < j) (h1 : -j < t) (h2 : t < hi j a) :
    dn j (realPt t) = realPt (j - j ^ 2 / (t - -j)) ∧ j - j ^ 2 / (t - -j) < a := by
  refine ⟨mb_real h1.ne', ?_⟩
  have h3 : 0 < t - -j := by linarith
  have h4 : 0 < j - a := by linarith
  have h5 : t - -j < j ^ 2 / (j - a) := by
    unfold hi at h2
    rw [show a - j = -(j - a) by ring, div_neg] at h2
    linarith
  rw [lt_div_iff₀ h4] at h5
  have h6 : j - a < j ^ 2 / (t - -j) := by rw [lt_div_iff₀ h3]; linarith
  linarith

theorem dn_real_lt {j b t : ℝ} (hj : 0 < j) (hjb : j < b) (h1 : t < -j) (h2 : lo j b < t) :
    dn j (realPt t) = realPt (j - j ^ 2 / (t - -j)) ∧ b < j - j ^ 2 / (t - -j) := by
  refine ⟨mb_real h1.ne, ?_⟩
  have h3 : 0 < -j - t := by linarith
  have h4 : 0 < b - j := by linarith
  have h5 : -j - t < j ^ 2 / (b - j) := by unfold lo at h2; linarith
  rw [lt_div_iff₀ h4] at h5
  have h6 : b - j < j ^ 2 / (-j - t) := by rw [lt_div_iff₀ h3]; linarith
  have e : j ^ 2 / (t - -j) = -(j ^ 2 / (-j - t)) := by
    rw [show t - -j = -(-j - t) by ring, div_neg]
  linarith

theorem dn_pole {j : ℝ} : dn j (realPt (-j)) = pole := mb_self

/-- The inclusion in the finite coordinates. -/
def hat (F : SphereMap) (j j' : ℝ) : ℂ → ℂ := localCoord (up j' ∘ F ∘ dn j)

section Hat

variable {F : SphereMap} {a b j j' : ℝ}

theorem gap_ne (I : Incl F a b) (hj' : realPt j' ∉ F '' closure half) : j' ≠ 0 := by
  rintro rfl
  exact hj' ⟨pt 0, N4_5.pt_mem_closure_half (by simp), by rw [I.zero]; simp [realPt]⟩

theorem hat_pt (I : Incl F a b) (hj : 0 < j) (hj' : realPt j' ∉ F '' closure half) {z : ℂ}
    (hz : 0 ≤ z.im) : up j' (F (dn j (pt z))) = pt (hat F j j' z) := by
  have h1 : dn j (pt z) ∈ closure half := mb_closure (by positivity) (N4_5.pt_mem_closure_half hz)
  have h2 : up j' (F (dn j (pt z))) ≠ pole := by
    intro h
    refine hj' ⟨_, h1, mb_inj (p := j') (c := j' ^ 2) (d := -j') (pow_ne_zero 2 (gap_ne I hj')) ?_⟩
    rw [show mb j' (j' ^ 2) (-j') (F (dn j (pt z))) = pole from h]
    exact mb_self.symm
  exact (N4_5.pt_value' h2).symm

theorem hat_cont (I : Incl F a b) (hj : 0 < j) (hj' : realPt j' ∉ F '' closure half) :
    ContinuousOn (hat F j j') {z : ℂ | 0 ≤ z.im} := by
  have h1 : ContinuousOn (fun z : ℂ => up j' (F (dn j (pt z)))) {z : ℂ | 0 ≤ z.im} :=
    (continuous_mb (pow_ne_zero 2 (gap_ne I hj'))).comp_continuousOn (I.cont.comp
      ((continuous_mb (pow_ne_zero 2 hj.ne')).comp OnePoint.continuous_coe).continuousOn
        fun z hz => mb_closure (by positivity) (N4_5.pt_mem_closure_half hz))
  intro z hz
  refine (N4_5.continuousAt_value ?_).comp_continuousWithinAt (h1 z hz)
  show up j' (F (dn j (pt z))) ≠ pole
  rw [hat_pt I hj hj' hz]
  exact pt_ne_pole _

theorem hat_inj (I : Incl F a b) (hj : 0 < j) (hj' : realPt j' ∉ F '' closure half) :
    InjOn (hat F j j') {z : ℂ | 0 ≤ z.im} := by
  intro z hz w hw h
  have h1 : ∀ z : ℂ, 0 ≤ z.im → dn j (pt z) ∈ closure half := fun z hz =>
    mb_closure (by positivity) (N4_5.pt_mem_closure_half hz)
  have h2 := congrArg pt h
  rw [← hat_pt I hj hj' hz, ← hat_pt I hj hj' hw] at h2
  exact OnePoint.coe_injective (mb_inj (pow_ne_zero 2 hj.ne') (I.inj (h1 z hz) (h1 w hw)
    (mb_inj (pow_ne_zero 2 (gap_ne I hj')) h2)))

theorem hat_maps (I : Incl F a b) (hj : 0 < j) (hj' : realPt j' ∉ F '' closure half) :
    MapsTo (hat F j j') H H := by
  intro z hz
  have h1 : up j' (F (dn j (pt z))) ∈ half :=
    mb_half (by have := gap_ne I hj'; positivity) (I.maps (mb_half (by positivity) ⟨z, hz, rfl⟩))
  rw [hat_pt I hj hj' (show 0 < z.im from hz).le] at h1
  exact N4_5.mem_H_of_pt h1

theorem coord_maps (I : Incl F a b) : MapsTo (localCoord F) H H := fun z hz => by
  obtain ⟨w, hw, he⟩ := I.maps ⟨z, hz, rfl⟩
  show value (F (pt z)) ∈ H
  rw [← he]
  exact hw

theorem coord_pt (I : Incl F a b) {z : ℂ} (hz : z ∈ H) : F (pt z) = pt (localCoord F z) := by
  obtain ⟨w, hw, he⟩ := I.maps ⟨z, hz, rfl⟩
  show F (pt z) = pt (value (F (pt z)))
  rw [← he]
  rfl

theorem hat_eq (I : Incl F a b) (hj : 0 < j) (hj' : realPt j' ∉ F '' closure half) {z : ℂ}
    (hz : z ∈ H) : hat F j j' z = mc j' (j' ^ 2) (-j') (localCoord F (mc (-j) (j ^ 2) j z)) := by
  have hz' : 0 < z.im := hz
  have h0 := hat_pt I hj hj' hz'.le
  have h1 : mc (-j) (j ^ 2) j z ∈ H := mc_im_pos (by positivity) hz'
  have h2 := coord_maps I h1
  rw [dn_pt (ne_real_of_im hz' _), coord_pt I h1, up_pt (ne_real_of_im h2 _)] at h0
  exact (OnePoint.coe_injective h0).symm

theorem hat_diff (I : Incl F a b) (hj : 0 < j) (hj' : realPt j' ∉ F '' closure half) :
    DifferentiableOn ℂ (hat F j j') H := by
  have h1 : MapsTo (mc (-j) (j ^ 2) j) H H := fun z hz => mc_im_pos (by positivity) hz
  exact (diff_mc.comp (I.diff.comp diff_mc h1) ((coord_maps I).comp h1)).congr
    fun z hz => hat_eq I hj hj' hz

theorem hat_mid (I : Incl F a b) (hj' : realPt j' ∉ F '' closure half) :
    hat F j j' ((-j : ℝ) : ℂ) = ((-j' : ℝ) : ℂ) := by
  show value (up j' (F (dn j (realPt (-j))))) = _
  rw [dn_pole, I.top, up_pole]
  rfl

theorem hat_zero (I : Incl F a b) (hj : 0 < j) (hj' : realPt j' ∉ F '' closure half) :
    hat F j j' ((0 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := by
  show value (up j' (F (dn j (realPt 0)))) = _
  rw [show realPt 0 = pt 0 by simp [realPt], dn_zero hj.ne', I.zero, up_zero (gap_ne I hj')]
  simp [value, pt]

theorem hat_real (I : Incl F a b) (hj : j ∈ Ioo a b) (hj' : realPt j' ∉ F '' closure half) {t : ℝ}
    (ht : t ∈ Ioo (lo j b) (hi j a)) : hat F j j' (t : ℂ) = (((hat F j j' t).re : ℝ) : ℂ) := by
  have hj0 : 0 < j := I.apos.trans hj.1
  have key : ∀ x : ℝ, x ∉ Icc a b → ∃ y : ℝ, value (up j' (F (realPt x))) = (y : ℂ) := by
    intro x hx
    obtain ⟨y, hy⟩ := I.real x hx
    have hne : y ≠ j' := by
      rintro rfl
      exact hj' ⟨_, realPt_mem x, hy⟩
    exact ⟨_, by rw [hy, up_real hne]; rfl⟩
  have h : ∃ y : ℝ, hat F j j' (t : ℂ) = (y : ℂ) := by
    rcases lt_trichotomy t (-j) with h | h | h
    · obtain ⟨h1, h2⟩ := dn_real_lt hj0 hj.2 h ht.1
      show ∃ y : ℝ, value (up j' (F (dn j (realPt t)))) = _
      rw [h1]
      exact key _ fun h' => absurd h'.2 (not_le.2 h2)
    · rw [h]
      exact ⟨_, hat_mid I hj'⟩
    · obtain ⟨h1, h2⟩ := dn_real_gt hj0 hj.1 h ht.2
      show ∃ y : ℝ, value (up j' (F (dn j (realPt t)))) = _
      rw [h1]
      exact key _ fun h' => absurd h'.1 (not_le.2 h2)
  obtain ⟨y, hy⟩ := h
  rw [hy]
  rfl

theorem hat_mono (I : Incl F a b) (hj : j ∈ Ioo a b) (hj' : realPt j' ∉ F '' closure half) :
    StrictMonoOn (fun t : ℝ => (hat F j j' (t : ℂ)).re) (Ioo (lo j b) (hi j a)) := by
  have hj0 : 0 < j := I.apos.trans hj.1
  refine strictMono_of (hat_diff I hj0 hj') ((hat_inj I hj0 hj').mono fun z hz => ?_)
    (hat_maps I hj0 hj') (hat_cont I hj0 hj') fun t ht => ?_
  · exact (show 0 < z.im from hz).le
  · rw [hat_real I hj hj' ht]
    exact Complex.ofReal_im _

/-- **The argument of the inclusion** in the finite coordinates has limit zero on one interval. -/
theorem hat_lift (I : Incl F a b) (hj : j ∈ Ioo a b) (hj' : realPt j' ∉ F '' closure half) :
    ∃ A : ℂ → ℝ, Lift H (hat F j j') A ∧
      ∀ t ∈ Ioo (lo j b) (hi j a), Tendsto A (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hj0 : 0 < j := I.apos.trans hj.1
  have hs : QuantumZipper.H ∪ (fun r : ℝ => (r : ℂ)) '' Ioo (lo j b) (hi j a) ⊆
      {z : ℂ | 0 ≤ z.im} := by
    rintro z (hz | ⟨t, -, rfl⟩)
    · exact (show 0 < z.im from hz).le
    · simp
  exact N4_5.exists_lift_calibrated (hat_diff I hj0 hj') (hat_maps I hj0 hj') isOpen_Ioo
    isPreconnected_Ioo ((hat_cont I hj0 hj').mono hs) ((hat_inj I hj0 hj').mono hs) fun t ht => by
      rw [hat_real I hj hj' ht]
      exact Complex.ofReal_im _

theorem mid_mem (hj0 : 0 < j) (ha : 0 < a) (hj : j ∈ Ioo a b) : -j ∈ Ioo (lo j b) (hi j a) :=
  ⟨lo_lt hj0 hj.2, by linarith [hi_pos ha hj.1]⟩

theorem zero_mem (hj0 : 0 < j) (ha : 0 < a) (hj : j ∈ Ioo a b) : 0 ∈ Ioo (lo j b) (hi j a) :=
  ⟨by linarith [lo_lt hj0 hj.2], hi_pos ha hj.1⟩

theorem gap_pos (I : Incl F a b) (hj' : realPt j' ∉ F '' closure half) : 0 < j' := by
  obtain ⟨j, hj⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 I.ab
  have hj0 : 0 < j := I.apos.trans hj.1
  have h := hat_mono I hj hj' (mid_mem hj0 I.apos hj) (zero_mem hj0 I.apos hj) (by linarith)
  simp only [hat_mid I hj', hat_zero I hj0 hj', Complex.ofReal_re] at h
  linarith

/-- The boundary value of the inclusion. -/
def rl (F : SphereMap) (x : ℝ) : ℝ := (value (F (realPt x))).re

theorem rl_spec (I : Incl F a b) {x : ℝ} (hx : x ∉ Icc a b) : F (realPt x) = realPt (rl F x) := by
  obtain ⟨y, hy⟩ := I.real x hx
  unfold rl
  rw [hy]
  rfl

theorem rl_zero (I : Incl F a b) : rl F 0 = 0 := by
  unfold rl
  rw [show realPt 0 = pt 0 by simp [realPt], I.zero]
  rfl

theorem up_real_lt {x : ℝ} (hj0 : 0 < j) (haj : a < j) (hx : x < a) :
    up j (realPt x) = realPt (hi j x) ∧ hi j x ∈ Ioo (-j) (hi j a) := by
  have h1 : 0 < j - x := by linarith
  have h2 : 0 < j - a := by linarith
  have e : ∀ y : ℝ, hi j y = -j + j ^ 2 / (j - y) := fun y => by
    unfold hi
    rw [show y - j = -(j - y) by ring, div_neg]
    ring
  refine ⟨mb_real (by linarith), ?_, ?_⟩
  · rw [e]
    have : 0 < j ^ 2 / (j - x) := by positivity
    linarith
  · rw [e, e]
    have := div_lt_div_of_pos_left (show 0 < j ^ 2 by positivity) h2 (show j - a < j - x by linarith)
    linarith

theorem up_real_gt {x : ℝ} (hj0 : 0 < j) (hjb : j < b) (hx : b < x) :
    up j (realPt x) = realPt (lo j x) ∧ lo j x ∈ Ioo (lo j b) (-j) := by
  have h1 : 0 < x - j := by linarith
  have h2 : 0 < b - j := by linarith
  refine ⟨mb_real (by linarith), ?_, lo_lt hj0 (by linarith)⟩
  unfold lo
  have := div_lt_div_of_pos_left (show 0 < j ^ 2 by positivity) h2 (show b - j < x - j by linarith)
  linarith

theorem F_eq (I : Incl F a b) (hj0 : 0 < j) (hj' : realPt j' ∉ F '' closure half) {x t : ℝ}
    (h : up j (realPt x) = realPt t) : F (realPt x) = dn j' (pt (hat F j j' t)) := by
  rw [← hat_pt I hj0 hj' (z := (t : ℂ)) (by simp)]
  show _ = dn j' (up j' (F (dn j (realPt t))))
  rw [dn_up (gap_ne I hj'), ← h, dn_up hj0.ne']

theorem rl_formula (I : Incl F a b) (hj : j ∈ Ioo a b) (hj' : realPt j' ∉ F '' closure half)
    {x t : ℝ} (h : up j (realPt x) = realPt t) (ht : t ∈ Ioo (lo j b) (hi j a)) (hne : t ≠ -j) :
    rl F x = j' - j' ^ 2 / ((hat F j j' t).re - -j') := by
  have hj0 : 0 < j := I.apos.trans hj.1
  have h1 := F_eq I hj0 hj' h
  have h2 : (hat F j j' t).re ≠ -j' := by
    intro h2
    refine hne ((hat_mono I hj hj').injOn ht (mid_mem hj0 I.apos hj) ?_)
    simp only [hat_mid I hj', Complex.ofReal_re]
    exact h2
  unfold rl
  rw [h1, hat_real I hj hj' ht]
  show (value (dn j' (realPt (hat F j j' t).re))).re = _
  rw [dn_real h2]
  rfl

theorem rl_lt (I : Incl F a b) (hj' : realPt j' ∉ F '' closure half) {x : ℝ} (hx : x < a) :
    rl F x < j' := by
  obtain ⟨j, hj⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 I.ab
  have hj0 : 0 < j := I.apos.trans hj.1
  obtain ⟨h1, h2⟩ := up_real_lt hj0 hj.1 hx
  have hm := mid_mem hj0 I.apos hj
  have ht : hi j x ∈ Ioo (lo j b) (hi j a) := ⟨hm.1.trans h2.1, h2.2⟩
  have h3 := hat_mono I hj hj' hm ht h2.1
  simp only [hat_mid I hj', Complex.ofReal_re] at h3
  rw [rl_formula I hj hj' h1 ht h2.1.ne']
  have : 0 < j' ^ 2 / ((hat F j j' (hi j x)).re - -j') :=
    div_pos (by have := gap_pos I hj'; positivity) (by linarith)
  linarith

theorem rl_gt (I : Incl F a b) (hj' : realPt j' ∉ F '' closure half) {x : ℝ} (hx : b < x) :
    j' < rl F x := by
  obtain ⟨j, hj⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 I.ab
  have hj0 : 0 < j := I.apos.trans hj.1
  obtain ⟨h1, h2⟩ := up_real_gt hj0 hj.2 hx
  have hm := mid_mem hj0 I.apos hj
  have ht : lo j x ∈ Ioo (lo j b) (hi j a) := ⟨h2.1, h2.2.trans hm.2⟩
  have h3 := hat_mono I hj hj' ht hm h2.2
  simp only [hat_mid I hj', Complex.ofReal_re] at h3
  rw [rl_formula I hj hj' h1 ht h2.2.ne]
  have h4 : 0 < j' ^ 2 := by have := gap_pos I hj'; positivity
  have : j' ^ 2 / ((hat F j j' (lo j x)).re - -j') < 0 := div_neg_of_pos_of_neg h4 (by linarith)
  linarith

theorem rl_mono (I : Incl F a b) : StrictMonoOn (rl F) (Iio a) := by
  obtain ⟨j, hj⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 I.ab
  obtain ⟨j', hj'⟩ := I.gap
  have hj0 : 0 < j := I.apos.trans hj.1
  intro x hx y hy hxy
  obtain ⟨h1, h2⟩ := up_real_lt hj0 hj.1 hx
  obtain ⟨k1, k2⟩ := up_real_lt hj0 hj.1 hy
  have k3 := (up_real_lt hj0 (lt_trans hy hj.1) hxy).2.2
  have hm := mid_mem hj0 I.apos hj
  have ht : hi j x ∈ Ioo (lo j b) (hi j a) := ⟨hm.1.trans h2.1, h2.2⟩
  have ht' : hi j y ∈ Ioo (lo j b) (hi j a) := ⟨hm.1.trans k2.1, k2.2⟩
  have h3 := hat_mono I hj hj' hm ht h2.1
  simp only [hat_mid I hj', Complex.ofReal_re] at h3
  have h4 := hat_mono I hj hj' ht ht' k3
  simp only at h4
  rw [rl_formula I hj hj' h1 ht h2.1.ne', rl_formula I hj hj' k1 ht' k2.1.ne']
  have := div_lt_div_of_pos_left (show 0 < j' ^ 2 by have := gap_pos I hj'; positivity)
    (show 0 < (hat F j j' (hi j x)).re - -j' by linarith)
    (show (hat F j j' (hi j x)).re - -j' < (hat F j j' (hi j y)).re - -j' by linarith)
  linarith

end Hat

end IGBlueprint.Lib.N6_4Fin
