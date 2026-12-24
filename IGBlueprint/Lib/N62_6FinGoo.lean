import IGBlueprint.Lib.N62_6FinFlp
import IGBlueprint.Lib.N62_6FinWal
import IGBlueprint.Lib.N62_6FinRid

/-!
# Node 62.6: the steps at interior points and at the wall, for one sample

`InnerAt D F X L`: the conclusion of `ae_inner` for the window `D`. `goon_inner`: the step of `frame_follow` at an interior point. `ae_innerAt`: for
almost every field `g` this holds in every ball of a countable family. `goon_wall`: the step at a contact with the wall, from a receiver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N43_1Fin (Conf Enum)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)

variable {k φ : ℝ} {Ψ : SphereMap} {F : ℂ → ℂ} {A : ℂ → ℝ} {O : Set ℂ} {σ : Side} {g h : HField}

def InnerAt (D : Window) (F : ℂ → ℂ) (X L : Curve) : Prop :=
  ∀ ψ : SphereMap, (∀ z ∈ points D, ψ (pt z) = pt (F z)) → ∀ t ∈ Ioo (0:ℝ) 1, ∀ u ∈ Ioo (0:ℝ) 1, X.run t ∈ pt '' points D →
    ContinuousOn (ψ ∘ X.run) (Icc 0 t) → InjOn (ψ ∘ X.run) (Icc 0 t) → Lk (ψ ∘ X.run) L.run 0 0 t u →
      ∃ t' ∈ Ioo t 1, ∃ u' ∈ Ioo u 1, Lk (ψ ∘ X.run) L.run t u t' u'

/-- The step at an interior point. -/
theorem goon_inner (Fr : Frame k Ψ F A O σ g h) {c L : Curve} (hc : c.Simple) {ξ s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hin : ∀ r ∈ Icc 0 s, translate (ξ:ℂ) (c.run r) ∈ shut O) {D : Window} (hD : points D ⊆ H ∩ O) (hm : translate (ξ:ℂ) (c.run s) ∈ pt '' points D)
    (hI : InnerAt D F (c.map (translate (ξ:ℂ))) L) : Goon (img Ψ ξ c) L s := by
  intro t ht hl
  set X := c.map (translate (ξ:ℂ)) with hX
  obtain ⟨κ, hκ⟩ := exists_mv hc (ξ:ℂ)
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have hX' : X.Simple := simple_trn hc _
  have hinX : ∀ r ∈ Icc 0 (κ s), X.run r ∈ shut O := fun r hr => by
    have h1 := hκ.image_run h01 hs'
    rw [hκ.zero] at h1
    obtain ⟨_, ⟨p, hp, rfl⟩, e⟩ := h1.subset ⟨r, hr, rfl⟩
    show X.run r ∈ _
    rw [← e]; exact hin p hp
  have hl' : Lk (Ψ ∘ X.run) L.run 0 0 (κ s) t := by
    have h1 := (hκ.lkL (g := Ψ) (γ := L.run) (t₀ := 0) (t₁ := t) h01 hs').2 hl
    rwa [hκ.zero] at h1
  obtain ⟨t', ht', u', hu', h2⟩ := hI Ψ (fun z hz => Fr.val z (hD hz).2 (le_of_lt (show 0 < z.im from (hD hz).1))) (κ s) ((hκ.ioo hs').2 hs) t ht
    (by rw [hκ.run s hs']; exact hm) (Fr.sphere.1.comp (run_c X).continuousOn hinX)
    (Fr.sphere.2.1.comp (hX'.mono (Icc_subset_Icc le_rfl (hκ.maps hs').2)) hinX) hl'
  obtain ⟨s', hs'', rfl⟩ := hκ.surj (show t' ∈ Icc (0:ℝ) 1 from ⟨(hκ.maps hs').1.trans ht'.1.le, ht'.2.le⟩)
  exact ⟨s', ⟨(hκ.mono.lt_iff_lt hs' hs'').1 ht'.1, (hκ.lt_one hs'').1 ht'.2⟩, u', hu', (hκ.lkL (g := Ψ) hs' hs'').1 h2⟩

/-- The balls of the frame. -/
def ballW (p : ℚ × ℚ × ℚ) : Window := win (ball ((p.1:ℝ) + (p.2.1:ℝ)*Complex.I) (p.2.2:ℝ))

theorem ballW_pts (p : ℚ × ℚ × ℚ) : points (ballW p) = ball ((p.1:ℝ) + (p.2.1:ℝ)*Complex.I : ℂ) (p.2.2:ℝ) := isOpen_ball.interior_eq

theorem ballW_exists {W : Set ℂ} (hW : IsOpen W) {w : ℂ} (hw : w ∈ W) : ∃ p : ℚ × ℚ × ℚ, w ∈ points (ballW p) ∧ points (ballW p) ⊆ W := by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hW w hw
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0:ℝ) < ε/2 by linarith)
  have hr0' : (0:ℝ) < r := by exact_mod_cast hr0
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show w.re - r/2 < w.re by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show w.im - r/2 < w.im by linarith)
  have hd : ‖w - ((x:ℝ) + (y:ℝ)*Complex.I)‖ < r := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : (w - ((x:ℝ) + (y:ℝ)*Complex.I)).re = w.re - x := by simp
    have e2 : (w - ((x:ℝ) + (y:ℝ)*Complex.I)).im = w.im - y := by simp
    rw [e1, e2, abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  refine ⟨(x, y, r), ?_, ?_⟩
  · rw [ballW_pts, mem_ball_iff_norm]; exact hd
  · rw [ballW_pts]
    intro z hz
    refine h1 ?_
    rw [mem_ball_iff_norm] at hz ⊢
    have h2 : ‖z - w‖ ≤ ‖z - ((x:ℝ) + (y:ℝ)*Complex.I)‖ + ‖w - ((x:ℝ) + (y:ℝ)*Complex.I)‖ := by
      rw [norm_sub_rev w]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hz' : ‖z - ((x:ℝ) + (y:ℝ)*Complex.I)‖ < r := hz
    linarith

variable {b d : Steps} {d₀ : ℕ → ℂ} {ξ v : ℝ}

/-- What is used about the rays of the half-plane and the line `L` which rides on them. -/
structure Rider (k φ : ℝ) (d : Steps) (d₀ : ℕ → ℂ) (h : HField) (L : Curve) : Prop where
  rcv : Rcv k φ d d₀ d₀ h
  fine : ∀ i, N28_2Fin.Fine (around hWin (d₀ i)) (halfRay k φ d (d₀ i) h)
  simple : L.Simple
  upper : L.trace ⊆ closure half
  fol : N47_2Fin.Pie.Fol half L.run (QC.rays k φ d d₀ h)

theorem Rider.ride {L : Curve} (R : Rider k φ d d₀ h L) (hd : ∀ i, d₀ i ∈ H) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hh : L.run t ∈ half) :
    ∃ j τ, Ride (fun x => value (L.run x)) (Xr k φ d (d₀ j) h) (Lv k φ d (d₀ j) h) t τ :=
  rides hd R.fine R.simple R.upper R.fol ht hh

/-- **Interior steps for almost every field of the frame.** -/
theorem ae_innerAt (hk : flowing k) (hb : b.valid) (hd : denseList hWin d₀) (hξ : ξ ∉ (b.changes : Set ℝ)) (hv : |b.value ξ + φ * chi k| < lam k)
    (hr : (b.word k ξ φ).ready) (hO : IsOpen O) (hF : DifferentiableOn ℂ F (H ∩ O)) (hi : InjOn F (H ∩ O)) (hA : Lift (H ∩ O) F A) (hm : MapsTo F (H ∩ O) H) :
    ∀ᵐ g ∂b.law, ∀ (Ψ : SphereMap) (σ : Side) (h : HField), Frame k Ψ F A O σ g h → ∀ (d : Steps) (L : Curve), Rider k φ d d₀ h L →
      ∀ p : ℚ × ℚ × ℚ, points (ballW p) ⊆ H ∩ O → (points (ballW p)).Nonempty → InnerAt (ballW p) F (b.line k ξ φ g) L := by
  have hdH : ∀ i, d₀ i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  obtain ⟨U, hU, hUg⟩ := N62_8Fin.exists_path_carrier (k := k) ⟨hk.1, hk.2.le⟩
  have key : ∀ p : ℚ × ℚ × ℚ, points (ballW p) ⊆ H ∩ O → (points (ballW p)).Nonempty →
      ∀ᵐ g ∂b.law, ∀ (Ψ : SphereMap) (σ : Side) (h : HField), Frame k Ψ F A O σ g h → ∀ (d : Steps) (L : Curve), Rider k φ d d₀ h L →
        InnerAt (ballW p) F (b.line k ξ φ g) L := by
    intro p hp hne
    have hpH : points (ballW p) ⊆ H := hp.trans inter_subset_left
    have hsc := N43_1Fin.sc_convex (W := ballW p) (by rw [ballW_pts]; exact convex_ball _ _) hne (fun e => by
      have h1 : (0:ℂ) ∈ H := hpH (by rw [e]; exact mem_univ _)
      exact lt_irrefl (0:ℝ) (show (0:ℝ) < (0:ℂ).im from h1))
    obtain ⟨hV, C⟩ := N43_1Fin.conf_of hsc (hF.mono hp) (hi.mono hp) (hA.1.mono hp) fun u hu => hA.2 u (hp hu)
    have hVH : N43_1Fin.imW F (ballW p) ≤ hWin := by
      show points _ ⊆ points hWin
      rw [hV]; rintro _ ⟨w, hw, rfl⟩; exact hm (hp hw)
    obtain ⟨e, he⟩ := N43_1Fin.exists_enum_dense hd hVH (by rw [hV]; exact hne.image _)
    filter_upwards [ae_inner (b' := b) (d' := d₀) hk hb hdH C (show ballW p ≤ hWin from hpH) hVH he, line_fol hk hb hd hξ hv, ae_fine hk hb hdH φ,
      sample_ae hk hb hr hU] with g h1 h2 h3 h4 Ψ σ h Fr d L R
    have gc := hUg _ h4
    have hXs : (b.line k ξ φ g).Simple := simple_trn gc.simple _
    have hXu : (b.line k ξ φ g).trace ⊆ closure half := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨κ, hκ⟩ := exists_mv gc.simple (ξ:ℂ)
      obtain ⟨u, hu', rfl⟩ := hκ.surj hu
      show ((chd b k ξ φ g).map (translate (ξ:ℂ))).run (κ u) ∈ _
      rw [hκ.run u hu']
      exact N5_2L.translate_closure (Complex.ofReal_im ξ) (gc.upper ⟨u, hu', rfl⟩)
    refine h1 h (fun W _ hW => Fr.on ((subset_closure.trans hW).trans hp)) d d₀ R.rcv R.fine (b.line k ξ φ g) L R.simple (fun t ht hh => ?_)
      fun u hu hh => R.ride hdH hu hh
    obtain ⟨j, τ, h5⟩ := rides hdH h3 hXs hXu h2 ht hh
    exact ⟨j, τ, h5.mem, h5.germ⟩
  have key' : ∀ p : ℚ × ℚ × ℚ, ∀ᵐ g ∂b.law, points (ballW p) ⊆ H ∩ O → (points (ballW p)).Nonempty →
      ∀ (Ψ : SphereMap) (σ : Side) (h : HField), Frame k Ψ F A O σ g h → ∀ (d : Steps) (L : Curve), Rider k φ d d₀ h L →
        InnerAt (ballW p) F (b.line k ξ φ g) L := fun p => by
    by_cases h1 : points (ballW p) ⊆ H ∩ O
    · by_cases h2 : (points (ballW p)).Nonempty
      · exact (key p h1 h2).mono fun g hg _ _ => hg
      · exact Eventually.of_forall fun g _ h => absurd h h2
    · exact Eventually.of_forall fun g h => absurd h h1
  exact (ae_all_iff.2 key').mono fun g hg Ψ σ h Fr d L R p hp hne => hg p hp hne Ψ σ h Fr d L R

/-- The step at every interior point. -/
theorem goon_interior (Fr : Frame k Ψ F A O σ g h) {c L : Curve} (hc : c.Simple) {ξ s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hin : ∀ r ∈ Icc 0 s, translate (ξ:ℂ) (c.run r) ∈ shut O) (hm : translate (ξ:ℂ) (c.run s) ∈ pt '' (H ∩ O))
    (hI : ∀ p : ℚ × ℚ × ℚ, points (ballW p) ⊆ H ∩ O → (points (ballW p)).Nonempty → InnerAt (ballW p) F (c.map (translate (ξ:ℂ))) L) :
    Goon (img Ψ ξ c) L s := by
  obtain ⟨w, hw, e⟩ := hm
  obtain ⟨p, h1, h2⟩ := ballW_exists (N1_1.isOpen_H.inter Fr.op) hw
  exact goon_inner Fr hc hs hin h2 ⟨w, h1, e⟩ (hI p h2 ⟨w, h1⟩)

/-- **The step at a contact with the wall.** -/
theorem goon_wall (Fr : Frame k Ψ F A O σ g h) {c L : Curve} (hc : Good c) (R : Rider k φ d d₀ h L) (hd : ∀ i, d₀ i ∈ H) {ξ s y : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hin : ∀ r ∈ Icc 0 s, translate (ξ:ℂ) (c.run r) ∈ shut O) (hy : (y:ℂ) ∈ O) (hy0 : σ.sign * y < 0) (hsy : translate (ξ:ℂ) (c.run s) = realPt y)
    {r : Receiver} (r0 : 0 < r.radius) (rc : r.center = y - ξ) (rF : ∀ p ∈ r.rim, r.F p = Ψ (translate (ξ:ℂ) p)) (r1 : ContinuousOn r.F r.rim)
    (r2 : InjOn r.F r.rim)
    (r3 : ∀ j, ∀ u ∈ (Passage.ray hWin (d₀ j) (halfRay k φ d (d₀ j) h) k φ).I, (Passage.ray hWin (d₀ j) (halfRay k φ d (d₀ j) h) k φ).localArc u →
      r.F (c.run s) = pt ((Passage.ray hWin (d₀ j) (halfRay k φ d (d₀ j) h) k φ).pos u) →
        r.continues c (Passage.ray hWin (d₀ j) (halfRay k φ d (d₀ j) h) k φ) s u) : Goon (img Ψ ξ c) L s := by
  intro t ht hl
  have hLt : L.run t = pt (F y) := by
    rw [← hl.top]
    show Ψ (translate (ξ:ℂ) (c.run s)) = _
    rw [hsy]; exact Fr.val y hy (Complex.ofReal_im y).ge
  have hLh : L.run t ∈ half := by rw [hLt]; exact ⟨F y, Fr.bank y hy hy0, rfl⟩
  obtain ⟨j, τ, hr⟩ := R.ride hd ht hLh
  have hcs : c.run s = realPt (y - ξ) := by rw [← trn_real', ← hsy, trn_back]
  have hrim : r.rim ∈ 𝓝[closure half] (c.run s) := by
    rw [hcs, ← rc]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (N62_8Fin.rim_nhds r0 (x := r.center) ⟨by linarith, by linarith⟩), self_mem_nhdsWithin] with p h1 h2
    exact h1 h2
  exact wall_step (R.fine j) hc.1 hc.2.2.2 R.simple hs ht hr (r3 j) r1 r2 rF hrim (Fr.img_cont hin) (Fr.img_inj hc.1 hs.2.le hin)
    (by rw [hLt]; exact OnePoint.coe_ne_infty _) hl

end IGBlueprint.Lib.N62_6Fin
