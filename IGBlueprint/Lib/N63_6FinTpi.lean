import IGBlueprint.Lib.N63_6FinTph
import IGBlueprint.Lib.N63_6FinFld

/-!
# Node 63.6: the fields in common charts

`Rdr f β`: a chart of the half-plane with a lift of its argument, which has limit `0` at the positive real points. `field_match`: in common
charts the two pulled-back fields agree, if the fields agree in the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (Hc hf ext)
open IGBlueprint.Lib.N62_7Fin (Slit)

/-- A chart of the half-plane with a lift of its argument. -/
structure Rdr (f : ℂ → ℂ) (β : ℂ → ℝ) : Prop where
  hol : DifferentiableOn ℂ f H
  inj : InjOn f H
  maps : MapsTo f H H
  lift : Lift H f β
  out : ∀ y : ℝ, 0 < y → Tendsto β (𝓝[H] (y : ℂ)) (𝓝 0)
  real : ∀ y : ℝ, 0 < y → (f y).im = 0

/-- A chart of the window with a lift of its argument. -/
structure Wdr (G : ℂ → ℂ) (β : ℂ → ℝ) : Prop where
  gc : Gc G
  lift : Lift (halfDisk 2) G β
  out : ∀ y : ℝ, |y| < 2 → Tendsto β (𝓝[halfDisk 2] (y : ℂ)) (𝓝 0)

variable {f f' G G' φ h t θ θ' : ℂ → ℂ} {β β' γ γ' : ℂ → ℝ}

/-- One side of `field_match`: the argument of the inner map, and its limit at `1/2`. -/
theorem inner_half (S : Sym φ θ) (F : Rdr f β) (W : Wdr G γ) (htc : ContinuousOn t Up) (hd : DifferentiableOn ℂ t (halfDisk 1))
    (hu : MapsTo t (halfDisk 1) (halfDisk 2)) (hm : ∀ u ∈ Up, t u ∈ ball (0:ℂ) 2) (hr : (t (1/2:ℝ)).im = 0)
    (he : ∀ u ∈ Up, G (t u) = f (φ u)) :
    Lift (halfDisk 1) t (fun u => (θ u).im + β (φ u) - γ (t u)) ∧
      Tendsto (fun u => (θ u).im + β (φ u) - γ (t u)) (𝓝[halfDisk 1] ((1/2:ℝ):ℂ)) (𝓝 0) := by
  have ho : IsOpen (halfDisk 1) := N26_2.isOpen_halfDisk 1
  have ho2 : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
  have hφc : ContinuousOn φ (ball 0 1) := S.hol.continuousOn
  have hφH : MapsTo φ (halfDisk 1) H := S.maps
  refine ⟨⟨((S.lift.1).add (F.lift.1.comp (hφc.mono inter_subset_right) hφH)).sub (W.lift.1.comp hd.continuousOn hu), fun u hu' => ?_⟩, ?_⟩
  · have d1 := (F.hol.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hφH hu'))).hasDerivAt
    have d2 := (hd.differentiableAt (ho.mem_nhds hu')).hasDerivAt
    have d3 := d1.comp u (S.deriv_at hu'.2)
    have d4 := ((W.gc.hol.differentiableAt (isOpen_ball.mem_nhds (hu hu').2)).hasDerivAt).comp u d2
    have e1 : (f ∘ φ) =ᶠ[𝓝 u] (G ∘ t) := by filter_upwards [ho.mem_nhds hu'] with v hv using (he v (half_up hv)).symm
    have e2 : deriv f (φ u) * exp (θ u) = deriv G (t u) * deriv t u := by rw [← d3.deriv, ← d4.deriv]; exact e1.deriv_eq
    have a1 := N4_5X.argOf_mul (F.lift.2 _ (hφH hu')) (S.lift.2 _ hu')
    rw [← S.texp _ hu'.2, e2] at a1
    have a2 := W.lift.2 _ (hu hu')
    have a3 := N5_3LiftDivide.argOf_quotient a1 a2
    rw [mul_div_cancel_left₀ _ a2.1] at a3
    rwa [add_comm (β (φ u))] at a3
  · have h2 : (1/2:ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
    have hb := real_ball h2
    have hU : ((1/2:ℝ):ℂ) ∈ Up := ⟨hb, by rw [ofReal_im]⟩
    have l1 : Tendsto (fun u => (θ u).im) (𝓝[halfDisk 1] ((1/2:ℝ):ℂ)) (𝓝 0) := by
      have := (continuous_im.continuousAt.comp ((S.thol.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt)).tendsto
      rw [Function.comp_apply, S.realT h2] at this
      exact this.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun u => β (φ u)) (𝓝[halfDisk 1] ((1/2:ℝ):ℂ)) (𝓝 0) := by
      have hy : 0 < (φ (1/2:ℝ)).re := by
        have := S.mono (a := 0) (b := 1/2) ⟨by norm_num, one_pos⟩ h2 (by norm_num)
        simp only [S.zero_re] at this; exact this
      refine (F.out _ hy).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · rw [← S.real h2]; exact ((S.hol.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv using hφH hv
    have l3 : Tendsto (fun u => γ (t u)) (𝓝[halfDisk 1] ((1/2:ℝ):ℂ)) (𝓝 0) := by
      have e : t (1/2:ℝ) = (((t (1/2:ℝ)).re : ℝ) : ℂ) := real_of hr
      have hlt : |(t (1/2:ℝ)).re| < 2 := (abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 (hm _ hU))
      refine (W.out _ hlt).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · rw [← e]; exact (htc _ hU).tendsto.mono_left (nhdsWithin_mono _ half_up)
      · filter_upwards [self_mem_nhdsWithin] with v hv using hu hv
    have := (l1.add l2).sub l3
    rwa [add_zero, sub_zero] at this

/-- **The fields agree in common charts.** -/
theorem field_match {k ρ w w' : ℝ} {U U' : Set ℂ} (C : Chs G G' f f' U U' w w' ρ φ h t) (S : Sym φ θ) (S' : Sym h θ') (F : Rdr f β)
    (F' : Rdr f' β') (W : Wdr G γ) (W' : Wdr G' γ') {g g' : HField}
    (hg : coordField (hCap 2) G γ (chi k) g = coordField (hCap 2) G' γ' (chi k) g') :
    coordField (hCap 1) φ (fun u => (θ u).im) (chi k) (coordField hWin f β (chi k) g) =
      coordField (hCap 1) h (fun u => (θ' u).im) (chi k) (coordField hWin f' β' (chi k) g') := by
  have hcap : points (hCap 1) = halfDisk 1 := cap_points 1
  have hcap2 : points (hCap 2) = halfDisk 2 := cap_points 2
  have h2 : (1/2:ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have hU : ((1/2:ℝ):ℂ) ∈ Up := ⟨real_ball h2, by rw [ofReal_im]⟩
  have hr : (t (1/2:ℝ)).im = 0 := by
    refine W.gc.im_zero (C.mem _ hU).1 ?_
    have hy : 0 < (φ (1/2:ℝ)).re := by
      have := S.mono (a := 0) (b := 1/2) ⟨by norm_num, one_pos⟩ h2 (by norm_num)
      simp only [S.zero_re] at this; exact this
    have h3 := (C.val _ hU).2
    rw [h3, S.real h2]; exact F.real _ hy
  obtain ⟨a1, a2⟩ := inner_half S F W C.cont C.hol C.up (fun u hu => (C.mem u hu).1) hr fun u hu => (C.val u hu).2
  obtain ⟨b1, b2⟩ := inner_half S' F' W' C.cont C.hol C.up (fun u hu => (C.mem u hu).1) hr fun u hu => (C.val' u hu).2
  have hρ : EqOn (fun u => (θ u).im + β (φ u) - γ (t u)) (fun u => (θ' u).im + β' (h u) - γ' (t u)) (halfDisk 1) := by
    have h3 := (a2.sub b2).abs
    rw [sub_zero, abs_zero] at h3
    have : (𝓝[halfDisk 1] ((1/2:ℝ):ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (up_closure hU)
    obtain ⟨u, h4, h5⟩ := ((h3.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).and self_mem_nhdsWithin).exists
    exact lifts_near ((convex_halfSpace_im_gt 0).inter (convex_ball (0:ℂ) 1)).isPreconnected a1.1 b1.1 a1.2 b1.2 h5
      (h4.trans (by linarith [Real.pi_gt_three]))
  have e : ∀ {f φ θ : ℂ → ℂ} {β : ℂ → ℝ} (g : HField), Sym φ θ → Rdr f β → coordField (hCap 1) φ (fun u => (θ u).im) (chi k) (coordField hWin f β (chi k) g) =
      coordField (hCap 1) (f ∘ φ) (fun u => β (φ u) + (θ u).im) (chi k) g := fun g S F =>
    N14_1.coordField_comp_on (chi k) F.hol F.inj F.maps F.lift.1 (by rw [hcap]; exact S.hol.mono inter_subset_right)
      (by rw [hcap]; exact S.inj.mono inter_subset_right) (by rw [hcap]; exact S.maps) (by rw [hcap]; exact S.lift.1) (fun _ _ => rfl) (fun _ _ => rfl) g
  rw [e g S F, e g' S' F']
  have hsub : halfDisk 2 ⊆ ball (0:ℂ) 2 := inter_subset_right
  refine N62_4.composite_field_read (V := hCap 2) (W := hCap 1) (R := t) (a := fun u => (θ u).im + β (φ u) - γ (t u))
    (by rw [hcap2]; exact W.gc.hol.mono hsub) (by rw [hcap2]; exact W.gc.inj.mono hsub) (by rw [hcap2]; exact fun z hz => W.gc.up z hz.2 hz.1)
    (by rw [hcap2]; exact W'.gc.hol.mono hsub) (by rw [hcap2]; exact W'.gc.inj.mono hsub) (by rw [hcap2]; exact fun z hz => W'.gc.up z hz.2 hz.1)
    (by rw [hcap]; exact C.hol) (by rw [hcap]; exact C.inj) (by rw [hcap, hcap2]; exact C.up) (by rw [hcap2]; exact W.lift.1)
    (by rw [hcap2]; exact W'.lift.1) (by rw [hcap]; exact a1.1) hg (fun u hu => ?_) (fun u hu => ?_) (fun u hu => by simp only; ring) (fun u hu => ?_)
  · rw [hcap] at hu; exact (C.val u (half_up hu)).2.symm
  · rw [hcap] at hu; exact (C.val' u (half_up hu)).2.symm
  · rw [hcap] at hu
    have := hρ hu
    simp only at this ⊢
    rw [this]; ring

/-- Beyond the corner. -/
theorem beyond {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} (S : Slit A z x e p) (s : Side) {y : ℝ} (hy : y ∉ Icc (-(e .right - e .left)) 0) :
    e s + s.sign * y ∉ Icc (e .left) (e .right) := fun h => hy (by
  cases s
  · simp only [Side.sign] at h; exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · simp only [Side.sign] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩)

/-- The chart of a slit from a corner. -/
theorem rdr_of {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} (S : Slit A z x e p) (s : Side) : Rdr (fs A s (e s)) (bs A s (e s)) where
  hol := (slc_of S s).hol
  inj := (slc_of S s).bij.injOn
  maps := fun _ hv => ((slc_of S s).sub ((slc_of S s).bij.mapsTo hv)).1
  lift := bs_lift S s _
  out := fun y hy => bs_out S s (beyond S s fun h => absurd h.2 (not_le.2 hy))
  real := fun y hy => by
    have h1 := (S.out_real (beyond S s fun h => absurd h.2 (not_le.2 hy))).2
    unfold fs
    rw [sg_im, sg_real, ← ofReal_add, h1, ofReal_im]

theorem wdr_of {E : SharedEnd} {G : ℂ → ℂ} (w : Win E G) (hE : E.valid) (ω : Side) : Wdr (gw ω G) (fun u => ω.sign * E.arg (sg ω u)) :=
  ⟨gc_gw w ω, win_lift w hE ω, fun _ hy => win_out hE ω hy⟩

/-- **The fields seen from the corners at one side of the window agree in common charts.** -/
theorem viewed_match {E E' : SharedEnd} {O : Region} {a b : Arrival} (hC : Comp E E' O a b) (hk : b.k = a.k)
    (S : Slit a.stem a.z a.x a.port a.seam) (S' : Slit b.stem b.z b.x b.port b.seam) (w : Win E G) (w' : Win E' G') (ω : Side) {ρ : ℝ} {U U' : Set ℂ}
    (C : Chs (gw ω G) (gw ω G') (fs a.stem (tw ω E.ori) (a.port (tw ω E.ori))) (fs b.stem (tw ω E'.ori) (b.port (tw ω E'.ori)))
      U U' a.width b.width ρ φ h t) (T : Sym φ θ) (T' : Sym h θ') :
    coordField (hCap 1) φ (fun u => (θ u).im) (chi a.k) (N62_7Fin.viewed N43_3Fin.flip a (tw ω E.ori)) =
      coordField (hCap 1) h (fun u => (θ' u).im) (chi b.k) (N62_7Fin.viewed N43_3Fin.flip b (tw ω E'.ori)) := by
  rw [viewed_eq S, viewed_eq S', hk]
  exact field_match C T T' (rdr_of S _) (rdr_of S' _) (wdr_of w hC.1 ω) (wdr_of w' hC.2.1 ω) (win_field hC hk w w' ω)

end IGBlueprint.Lib.N63_6Fin
