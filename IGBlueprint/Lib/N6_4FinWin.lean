import IGBlueprint.Lib.N6_4FinEmb

/-!
# Node 6.4: the window of a lens

`kap L j` is an inclusion `L` followed by the finite coordinate, `lensWin` its image for a lens.
* `kap_lift`: its derivative has an argument with limit zero at the real points before the missing
  interval;
* `obs_lens`: the image has compact closure and contains both ends in the interior of its contact set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint

/-- An inclusion followed by the finite coordinate. -/
def kap (L : SphereMap) (j : ℝ) (z : ℂ) : ℂ := mc j (j ^ 2) (-j) (localCoord L z)

variable {L : SphereMap} {a b j a₀ b₀ s : ℝ}

theorem kap_pt (I : Incl L a b) {z : ℂ} (hz : z ∈ H) : pt (kap L j z) = up j (L (pt z)) := by
  rw [coord_pt I hz, up_pt (ne_real_of_im (coord_maps I hz) _)]
  rfl

theorem kap_maps (I : Incl L a b) (hj : 0 < j) : MapsTo (kap L j) H H := fun _ hz =>
  mc_im_pos (by positivity) (coord_maps I hz)

theorem kap_diff (I : Incl L a b) : DifferentiableOn ℂ (kap L j) H :=
  diff_mc.comp I.diff (coord_maps I)

theorem half_im {z : ℂ} (hz : z ∈ H) : pt z ∈ closure half := subset_closure ⟨z, hz, rfl⟩

theorem kap_inj (I : Incl L a b) (hj : 0 < j) : InjOn (kap L j) H := fun z hz w hw h => by
  have h1 := congrArg pt h
  rw [kap_pt I hz, kap_pt I hw] at h1
  exact OnePoint.coe_injective (I.inj (half_im hz) (half_im hw)
    (mb_inj (pow_ne_zero 2 hj.ne') h1))

theorem dn_kap (I : Incl L a b) (hj : 0 < j) {z : ℂ} (hz : z ∈ H) :
    mc (-j) (j ^ 2) j (kap L j z) = localCoord L z :=
  mc_mc (p := j) (c := j ^ 2) (d := -j) (pow_ne_zero 2 hj.ne') (ne_real_of_im (coord_maps I hz) _)

/-- The calibrated argument before the missing interval. -/
theorem kap_lift (I : Incl L a b) (hj : realPt j ∉ L '' closure half) :
    ∃ A, Lift H (kap L j) A ∧ ∀ t < a, Tendsto A (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hj0 := gap_pos I hj
  -- the extension of `kap` by continuity
  let G : ℂ → ℂ := localCoord (up j ∘ L)
  have hG : ∀ z : ℂ, 0 ≤ z.im → up j (L (pt z)) ≠ pole → pt (G z) = up j (L (pt z)) :=
    fun z _ h => N4_5.pt_value' h
  have hne : ∀ z : ℂ, 0 ≤ z.im → up j (L (pt z)) ≠ pole := fun z hz h =>
    hj ⟨pt z, N4_5.pt_mem_closure_half hz, mb_inj (p := j) (c := j ^ 2) (d := -j)
      (pow_ne_zero 2 hj0.ne') (h.trans mb_self.symm)⟩
  have he : EqOn G (kap L j) H := fun z hz => by
    have h1 : 0 ≤ z.im := (show 0 < z.im from hz).le
    exact OnePoint.coe_injective ((hG z h1 (hne z h1)).trans (kap_pt I hz).symm)
  have hs : ∀ z ∈ QuantumZipper.H ∪ (fun r : ℝ => (r : ℂ)) '' Iio a, 0 ≤ z.im := by
    rintro z (hz | ⟨t, -, rfl⟩)
    · exact (show 0 < z.im from hz).le
    · simp
  have hc : ContinuousOn G {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    have h1 : ContinuousWithinAt (fun w : ℂ => L (pt w)) {z : ℂ | 0 ≤ z.im} z :=
      (I.cont _ (N4_5.pt_mem_closure_half hz)).comp OnePoint.continuous_coe.continuousWithinAt
        fun w hw => N4_5.pt_mem_closure_half hw
    have h2 : ContinuousWithinAt (fun w : ℂ => up j (L (pt w))) {z : ℂ | 0 ≤ z.im} z :=
      (continuous_mb (pow_ne_zero 2 hj0.ne')).continuousAt.comp_continuousWithinAt h1
    exact (N4_5.continuousAt_value (hne z hz)).tendsto.comp h2
  have hi : InjOn G {z : ℂ | 0 ≤ z.im} := fun z hz w hw h => by
    have h1 := congrArg pt h
    rw [hG z hz (hne z hz), hG w hw (hne w hw)] at h1
    exact OnePoint.coe_injective (I.inj (N4_5.pt_mem_closure_half hz)
      (N4_5.pt_mem_closure_half hw) (mb_inj (pow_ne_zero 2 hj0.ne') h1))
  obtain ⟨A, hA, hA0⟩ := N4_5.exists_lift_calibrated (F := G) (I := Iio a)
    ((kap_diff I).congr he) (fun z hz => by rw [he hz]; exact kap_maps I hj0 hz) isOpen_Iio
    isPreconnected_Iio (hc.mono hs) (hi.mono hs) fun t ht => by
      show (value (up j (L (realPt t)))).im = 0
      have h1 : t ∉ Icc a b := fun h => absurd h.1 (not_le.2 ht)
      rw [rl_spec I h1, up_real (rl_lt I hj ht).ne]
      exact Complex.ofReal_im _
  refine ⟨A, ⟨hA.1, fun z hz => ?_⟩, hA0⟩
  rw [← he.deriv QuantumZipper.isOpen_H hz]
  exact hA.2 z hz

/-- The image of a lens in the finite coordinate. -/
def lensWin (a₀ b₀ s j : ℝ) : Window := win (kap (lens a₀ b₀ s) j '' H)

theorem kap_open (I : Incl L a b) (hj : 0 < j) : IsOpen (kap L j '' H) :=
  SmallGammaGeodesics.CC.isOpen_image_conf QuantumZipper.isOpen_H (kap_diff I) (kap_inj I hj)

theorem points_win {U : Set ℂ} (hU : IsOpen U) : points (win U) = U := hU.interior_eq

theorem ar_out (hab : a < b) {x : ℝ} (hx : x ∉ Icc a b) : ar a b (realPt x) = 0 := by
  obtain ⟨h1, -, h3⟩ := pos_of_out hab hx
  unfold ar
  rw [mb_real h3]
  exact Complex.arg_ofReal_of_nonneg h1.le

/-- **The window of a lens.** -/
theorem obs_lens (ha₀ : 0 < a₀) (ha : a₀ < a) (hb : b < b₀) (hs : 0 < s) (hs1 : s < 1)
    (hj : j ∈ Ioo a b) : Obs (lensWin a₀ b₀ s j) j a b := by
  have hab := hj.1.trans hj.2
  have hj0 : 0 < j := ha₀.trans (ha.trans hj.1)
  have hj₀ : j ∈ Ioo a₀ b₀ := ⟨ha.trans hj.1, hj.2.trans hb⟩
  have h₀ : a₀ < b₀ := hj₀.1.trans hj₀.2
  have I := lens_incl ha₀ h₀ hs hs1
  have hgap := lens_gap h₀ hs hs1 ha₀ hj₀
  have hj2 : j ^ 2 ≠ 0 := pow_ne_zero 2 hj0.ne'
  have hp : points (lensWin a₀ b₀ s j) = kap (lens a₀ b₀ s) j '' H := points_win (kap_open I hj0)
  -- the compact image of the closed half-plane
  set f : Sph → ℂ := fun x => value (up j (lens a₀ b₀ s x)) with hf
  have hfne : ∀ x ∈ closure half, up j (lens a₀ b₀ s x) ≠ pole := fun x hx h =>
    hgap ⟨x, hx, mb_inj (p := j) (c := j ^ 2) (d := -j) hj2 (h.trans mb_self.symm)⟩
  have hfc : ContinuousOn f (closure half) := fun x hx => by
    have h2 : ContinuousWithinAt (fun x => up j (lens a₀ b₀ s x)) (closure half) x :=
      (continuous_mb hj2).continuousAt.comp_continuousWithinAt (I.cont x hx)
    exact (N4_5.continuousAt_value (hfne x hx)).tendsto.comp h2
  have hQ : IsCompact (f '' closure half) := isClosed_closure.isCompact.image_of_continuousOn hfc
  have hfk : f '' half = kap (lens a₀ b₀ s) j '' H := by
    have h1 : ∀ z ∈ H, f (pt z) = kap (lens a₀ b₀ s) j z := fun z hz => by
      show value (up j (lens a₀ b₀ s (pt z))) = _
      rw [← kap_pt I hz]
      rfl
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, (h1 z hz).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, h1 z hz⟩
  have hcl : closure (points (lensWin a₀ b₀ s j)) = f '' closure half := by
    rw [hp, ← hfk]
    exact Subset.antisymm (closure_minimal (image_mono subset_closure) hQ.isClosed)
      hfc.image_closure
  have hiff : ∀ t : ℝ, (t : ℂ) ∈ closure (points (lensWin a₀ b₀ s j)) ↔
      ∃ x ∈ closure half, lens a₀ b₀ s x = dn j (realPt t) := fun t => by
    rw [hcl]
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨x, hx, ?_⟩
      have h1 : up j (lens a₀ b₀ s x) = realPt t :=
        (N4_5.pt_value' (hfne x hx)).symm.trans (congrArg pt h)
      rw [← h1, dn_up hj0.ne']
    · rintro ⟨x, hx, h⟩
      refine ⟨x, hx, ?_⟩
      show value (up j (lens a₀ b₀ s x)) = _
      rw [h, up_dn hj0.ne']
      rfl
  have hin : Ioo (lo j b₀) (hi j a₀) ⊆ {t : ℝ | (t : ℂ) ∈ closure (points (lensWin a₀ b₀ s j))} := by
    intro t ht
    refine (hiff t).2 ?_
    by_cases htj : t = -j
    · exact ⟨pole, pole_mem, by rw [htj, dn_pole, I.top]⟩
    · obtain ⟨h1, h2⟩ := dn_cases hj0 hj₀ ht htj
      obtain ⟨x, hx, -, h3⟩ := mem_lens ha₀ h₀ hs (realPt_mem (back j t))
        (fun ⟨y, hy, he⟩ => h2 (realPt_inj he ▸ hy)) (by rw [ar_out h₀ h2]; positivity)
      exact ⟨x, hx, h3.trans h1.symm⟩
  refine ⟨?_, ?_, hcl ▸ hQ, fun t ht => ?_, ?_, ?_⟩
  · rw [hp]
    exact ⟨kap_open I hj0, isRegion_H.2.image _ (kap_diff I).continuousOn⟩
  · rw [hp]
    exact (kap_maps I hj0).image_subset
  · obtain ⟨x, hx, h⟩ := (hiff t).1 ht
    have hno : ∀ y ∈ Ioo a₀ b₀, dn j (realPt t) ≠ realPt y := fun y hy h' =>
      lens_gap h₀ hs hs1 ha₀ hy ⟨x, hx, h.trans h'⟩
    constructor
    · by_contra hlt
      have h1 : t < -j := (not_lt.1 hlt).trans_lt (lo_lt hj0 hj.2)
      refine hno (back j t) ?_ (dn_real h1.ne)
      have h3 : 0 < -j - t := by linarith
      have h4 : 0 < b - j := by linarith [hj.2]
      have h5 : j ^ 2 / (b - j) ≤ -j - t := by have := not_lt.1 hlt; unfold lo at this; linarith
      have h6 : j ^ 2 / (-j - t) ≤ b - j := by
        rw [div_le_iff₀ h4] at h5; rw [div_le_iff₀ h3]; linarith
      have h7 : 0 < j ^ 2 / (-j - t) := by positivity
      have e : back j t = j + j ^ 2 / (-j - t) := by
        unfold back
        rw [show t - -j = -(-j - t) by ring, div_neg]
        ring
      rw [e]
      constructor <;> linarith [hj₀.1]
    · by_contra hlt
      have h0 := hi_pos (ha₀.trans ha) hj.1
      have h1 : -j < t := by linarith [not_lt.1 hlt]
      refine hno (back j t) ?_ (dn_real h1.ne')
      have h3 : 0 < t - -j := by linarith
      have h4 : 0 < j - a := by linarith [hj.1]
      have h5 : j ^ 2 / (j - a) ≤ t - -j := by have := not_lt.1 hlt; rw [hi_eq] at this; linarith
      have h6 : j ^ 2 / (t - -j) ≤ j - a := by
        rw [div_le_iff₀ h4] at h5; rw [div_le_iff₀ h3]; linarith
      have h7 : 0 < j ^ 2 / (t - -j) := by positivity
      unfold back
      constructor <;> linarith [hj₀.2]
  · exact mem_interior.2 ⟨_, hin, isOpen_Ioo, zero_mem hj0 ha₀ hj₀⟩
  · exact mem_interior.2 ⟨_, hin, isOpen_Ioo, mid_mem hj0 ha₀ hj₀⟩

end IGBlueprint.Lib.N6_4Fin
