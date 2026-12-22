import IGBlueprint.Lib.N15_8FinConf
import IGBlueprint.Lib.N3_2Conjugate

/-!
# Node 15.8: the pocket of the image path

`fit_comp`: the normalized chart of a pocket after the normalized chart of another one.
`chart_image`: `y` is a path which misses the negative ray, `b` a path from `0`, `D` the reflected image
of `b` in the left pocket of `y`. The chart of the pocket of `D` over `1`, read after `stripMirror`, is
the image of the chart of the pocket of `b` over `1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

theorem fit_comp {A E D : Curve} {f g : SphereMap} (h1 : Fit A .right f) (h2 : Fit E .right g)
    (hr : ∀ t, 0 < t → ∃ s, 0 < s ∧ g (realPt t) = realPt s) (hE : E.trace ⊆ closure half)
    (hD : D.trace = f '' E.trace) : Fit D .right (f ∘ g) := by
  have hgm : MapsTo g (closure half) (closure half) := by
    have h := (show MapsTo g half (closure half) from fun z hz =>
      subset_closure (h2.inside ⟨z, hz, rfl⟩).1).closure_of_continuousOn h2.ext.2
    rwa [closure_closure] at h
  have hi : InjOn (f ∘ g) (closure half) := fun a ha b hb e =>
    h2.inj ha hb (h1.inj (hgm ha) (hgm hb) e)
  have hoff : ∀ {z}, z ∈ closure half → g z ∉ E.trace → f (g z) ∉ D.trace := by
    intro z hz hn
    rw [hD]
    rintro ⟨w, hw, he⟩
    exact hn (h1.inj (hE hw) (hgm hz) he ▸ hw)
  have hon : ∀ {z}, g z ∈ E.trace → f (g z) ∈ D.trace := fun h => by rw [hD]; exact ⟨_, h, rfl⟩
  have hpos : ∀ {t : ℝ}, t ∈ Side.right.ray → 0 < t := fun {t} ht => by
    have : 0 < (1 : ℝ) * t := ht
    linarith
  have hh : ∀ {z}, z ∈ half → g z ∈ half := fun hz => (h2.inside ⟨_, hz, rfl⟩).1
  refine ⟨?_, hi, ?_, ?_, fun t ht => hon (h2.opposite t ht), hon h2.entry, hon h2.exit, ?_⟩
  · refine ext_of_upper (u := localCoord f ∘ localCoord g) ?_ (fun z hz => ?_)
      (h1.ext.2.comp h2.ext.2 hgm) hi
    · intro z hz
      have hu := h2.upper hz
      have hd2 := h2.ext.1.2.2.2.2 _ (N6_6.pt_mem_half hz) (by rw [hu.2]; exact OnePoint.coe_ne_infty _)
      have hd1 := h1.ext.1.2.2.2.2 _ (N6_6.pt_mem_half hu.1)
        (by rw [(h1.upper hu.1).2]; exact OnePoint.coe_ne_infty _)
      exact (hd1.comp z hd2).differentiableWithinAt
    · have hu := h2.upper hz
      show f (g (pt z)) = _
      rw [hu.2, (h1.upper hu.1).2]
      rfl
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(h1.inside ⟨_, hh hz, rfl⟩).1, hoff (subset_closure hz) (h2.inside ⟨z, hz, rfl⟩).2⟩
  · intro t ht
    obtain ⟨s, hs, he⟩ := hr t (hpos ht)
    refine ⟨?_, hoff (N9_8.realPt_mem_closure_half t) (h2.shore t ht).2⟩
    show f (g (realPt t)) ∉ half
    rw [he]
    exact (h1.shore s (show 0 < (1 : ℝ) * s by linarith)).1
  · show f (g (realPt Side.right.sign)) = _
    rw [h2.mark, h1.mark]

theorem sm_eq : stripMirror = down ∘ antiExchange ∘ up := by
  unfold stripMirror down up
  rw [Complex.ofReal_one]

theorem up_sm (z : Sph) : up (stripMirror z) = antiExchange (up z) := by
  rw [sm_eq]; exact up_down _

theorem sm_cont : Continuous stripMirror := by
  rw [sm_eq]; exact cont_down.comp (continuous_antiExchange.comp cont_up)

theorem sm_invol (z : Sph) : stripMirror (stripMirror z) = z := by
  rw [sm_eq]
  show down (antiExchange (up (down (antiExchange (up z))))) = z
  rw [up_down, anti_invol, down_up]

theorem sm_inj : Function.Injective stripMirror := Function.LeftInverse.injective sm_invol

theorem sm_closure {z : Sph} (h : z ∈ closure half) : stripMirror z ∈ closure half := by
  rw [sm_eq]; exact down_closure (mapsTo_antiExchange (up_closure h))

theorem sm_zero : stripMirror (pt 0) = pt 0 := by
  rw [sm_eq]
  show down (antiExchange (up (pt 0))) = _
  rw [up_zero, anti_real one_ne_zero, inv_one, down_real, sub_self]
  rfl

theorem sm_low {y : ℝ} (hy : y < -1) : stripMirror (realPt y) = realPt ((y + 1)⁻¹ - 1) := by
  rw [sm_eq]
  show down (antiExchange (up (realPt y))) = _
  rw [up_real, anti_real (by linarith), down_real]

/-- The reflected chart of the left pocket. -/
def side (y : Curve) : SphereMap := mirror ∘ incomingChart y

theorem inn_eq {y : Curve} {p : Pocket} (h : Inn y p) (hp : p = incident y (-1)) :
    inn y = incomingChart y ∘ up := by rw [h.eq, hp]; rfl

variable {y b D : Curve}

theorem side_facts (h : N15_5Fin.Open .left y) :
    ContinuousOn (side y) (closure half) ∧ InjOn (side y) (closure half) ∧
      side y (pt 0) = pole ∧ side y pole = pt 0 ∧ MapsTo (side y) (closure half) (closure half) := by
  have hL := N15_7Fin.left_of h h.spec.1 (N15_5Fin.spec_side h.spec)
  have hc : ContinuousOn (incident y (-1)).chart (closure half) := hL.cont
  have hi : InjOn (incident y (-1)).chart (closure half) := hL.inj
  refine ⟨continuous_mirror.comp_continuousOn (hc.comp N17_2Rev.continuous_exchange.continuousOn
    fun _ hz => N3_2.mapsTo_exchange hz), fun a ha b hb e => N7_1C.exchange_injective
      (hi (N3_2.mapsTo_exchange ha) (N3_2.mapsTo_exchange hb) (N15_3S.mirror_injective e)), ?_, ?_, ?_⟩
  · show mirror ((incident y (-1)).chart (exchange (pt 0))) = _
    rw [N6_3.exchange_zero, show (incident y (-1)).chart pole = pole from hL.pole, N1_1.mirror_pole]
  · show mirror ((incident y (-1)).chart (exchange pole)) = _
    rw [N6_3.exchange_pole, show (incident y (-1)).chart (pt 0) = pt 0 from hL.zero,
      N5_4.mirror_pt_zero]
  · intro z hz
    refine mapsTo_mirror (?_ : (incident y (-1)).chart (exchange z) ∈ closure half)
    have h2 := (show MapsTo (incident y (-1)).chart half (closure half) from fun z hz =>
      subset_closure (hL.inside hz).1).closure_of_continuousOn hc
    rw [closure_closure] at h2
    exact h2 (N3_2.mapsTo_exchange hz)

/-- **The pocket of the image path.** -/
theorem chart_image (h : N15_5Fin.Open .left y) (hb : Good b) (h1 : realPt 1 ∉ b.trace)
    (hD : D.Simple) (hD0 : D.start = pt 0) (hD1 : D.finish = pole)
    (ht : D.trace = side y '' b.trace) :
    Good D ∧ realPt 1 ∉ D.trace ∧ ∀ z ∈ closure half, out D (stripMirror z) = side y (out b z) := by
  obtain ⟨-, -, -, -, hm⟩ := side_facts h
  have hG : Good D := ⟨hD, hD0, hD1, by
    rw [ht]; rintro _ ⟨z, hz, rfl⟩; exact hm (hb.2.2.2 hz)⟩
  have hO := exists_out hb h1
  have hf1 := N15_5Fin.fit_mirror (wallChart_and_fit h.spec).2
  have hs1 : N9_8.ispec b Side.right.sign (incident b 1) := by
    rw [show Side.right.sign = 1 from rfl]; exact hO.spec
  have hf2 := (wallChart_and_fit hs1).2.inverted
  have hray : ∀ t, 0 < t → ∃ s, 0 < s ∧
      (antiExchange ∘ (incident b 1).chart ∘ antiExchange) (realPt t) = realPt s := by
    intro t ht
    have h3 : 0 < (incident b 1).side.sign * t⁻¹ := by
      rw [hO.sign, one_mul]; exact inv_pos.2 ht
    have h4 := N5_3Fin.coord_base hO.spec.1 h3
    have h5 : 0 < (incident b 1).side.sign * (incident b 1).atReal t⁻¹ := h4.2.2
    rw [hO.sign, one_mul] at h5
    refine ⟨((incident b 1).atReal t⁻¹)⁻¹, inv_pos.2 h5, ?_⟩
    show antiExchange ((incident b 1).chart (antiExchange (realPt t))) = _
    rw [anti_real ht.ne', h4.1, anti_real h5.ne']
  have hE : (starPath b).trace ⊆ closure half := by
    rw [trace_star]; rintro _ ⟨z, hz, rfl⟩; exact mapsTo_antiExchange (hb.2.2.2 hz)
  have hmx : ∀ z, mirror (antiExchange z) = exchange z := fun z => N1_1.mirror_mirror _
  have hfit := fit_comp (D := D) hf1 hf2 hray hE (by
    rw [ht, trace_star, image_image]
    refine image_congr fun z _ => ?_
    show _ = mirror ((incident y (-1)).chart (mirror (antiExchange z)))
    rw [hmx]; rfl)
  have h1D : realPt 1 ∉ D.trace := by
    have h5 := hfit.shore 1 (show 0 < (1 : ℝ) * 1 by norm_num)
    have h6 := hfit.mark
    rw [show Side.right.sign = 1 from rfl] at h6
    rw [h6] at h5
    exact h5.2
  refine ⟨hG, h1D, fun z hz => ?_⟩
  have hOD := exists_out hG h1D
  have hs2 : N9_8.ispec D Side.right.sign (incident D 1) := by
    rw [show Side.right.sign = 1 from rfl]; exact hOD.spec
  rw [hOD.eq, hO.eq]
  show (incident D 1).chart (up (stripMirror z)) = side y ((incident b 1).chart (up z))
  rw [up_sm, (wallChart_and_fit hs2).2.unique hfit (mapsTo_antiExchange (up_closure hz))]
  show mirror ((incident y (-1)).chart (mirror (antiExchange ((incident b 1).chart
    (antiExchange (antiExchange (up z))))))) = _
  rw [hmx, anti_invol]
  rfl

end IGBlueprint.Lib.N15_8Fin
