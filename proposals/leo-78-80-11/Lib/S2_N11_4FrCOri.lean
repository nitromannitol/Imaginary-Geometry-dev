import IGBlueprint.Lib.S2_N11_4FrCArc
import IGBlueprint.Lib.S2_N11_4Orient
import IGBlueprint.Lib.N77_3FinFac

/-!
# Node 11.4, `ChartStep`: the chart keeps the direction of the line

`line_mono`: the arc of `line_arc` increases. Seen from the end, the chart is a conformal map near `0` which is real
on the line, so it increases there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4FrC

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {J : Junction} {r₀ : ℝ} {K₁ U S : Set Sph} {f : SphereMap}

theorem turn_holo (e : End) (w : ℂ) (h : turnHomeo e (pt w) ≠ pole) : SphereRiemann.HoloAt (turnHomeo e) w := by
  cases e
  · exact (differentiableAt_id : DifferentiableAt ℂ (id : ℂ → ℂ) w)
  have hw : w ≠ 0 := by
    rintro rfl
    exact h N33_1Fin.exchange_zero
  have h2 : DifferentiableAt ℂ (fun z : ℂ => -z⁻¹) w := (differentiableAt_id.inv hw).neg
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw] with z hz
  show value (exchange (pt z)) = _
  rw [N33_1Fin.exchange_pt hz]
  rfl

theorem line_mono (hJ : J.OK) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0))
    {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (g0 : g 0 = 0) (gi : InjOn g (Ioo (-R) R)) (gc : ContinuousOn g (Ioo (-R) R))
    (ge : ∀ t ∈ Ioo (-R) R, f (realPt (g t)) = J.e.turn (realPt t)) : StrictMonoOn g (Ioo (-R) R) := by
  rcases gc.strictMonoOn_of_injOn_Ioo (by linarith) gi with h | hanti
  · exact h
  exfalso
  set ψ : SphereMap := turnHomeo J.e ∘ f with hψd
  have hψ := N77_3Fin.Sup.ext_post hf.1 (turnHomeo J.e) (turn_holo J.e)
  have tt : ∀ p, turnHomeo J.e (J.e.turn p) = p := fun p => (turnHomeo J.e).symm_apply_apply p
  have hψ0 : ψ (pt 0) = pt 0 := by show turnHomeo J.e (f (pt 0)) = _; rw [hf.2.1, tt]
  have e0 : (pt 0 : Sph) = realPt 0 := by simp [realPt]
  have h0c : (pt 0 : Sph) ∈ closure half := e0 ▸ line_cl 0
  have h0K : f (pt 0) ∉ K₁ := by
    rw [hf.2.1]
    exact line_K D (turn_ne _) (by rw [e0, turn_win, abs_zero]; exact Real.exp_pos _)
  -- a half disc on which all is finite and off `K₁`
  obtain ⟨δ, hδ, hn⟩ : ∃ δ > 0, ∀ z ∈ Metric.ball (0 : ℂ) δ, 0 ≤ z.im → pt z ∈ closure half ∧ f (pt z) ∉ K₁ ∧ ψ (pt z) ≠ pole := by
    have h1 : ∀ᶠ q in 𝓝[closure half] (pt 0), f q ∉ K₁ :=
      (hf.1.2 _ h0c).eventually (D.closed.isOpen_compl.mem_nhds h0K)
    have h2 : ∀ᶠ q in 𝓝[closure half] (pt 0), ψ q ≠ pole :=
      (hψ.2 _ h0c).eventually (isOpen_ne.mem_nhds (by
        show ψ (pt 0) ≠ pole
        rw [hψ0]; exact OnePoint.coe_ne_infty 0))
    have h3 := h1.and h2
    rw [eventually_nhdsWithin_iff] at h3
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (OnePoint.continuous_coe.continuousAt.eventually h3)
    refine ⟨δ, hδ, fun z hz hi => ?_⟩
    have h5 : pt z ∈ closure half := StrongMarkov.pt_mem_closure_half' hi
    exact ⟨h5, h4 z hz h5⟩
  set F : ℂ → ℂ := fun z => value (ψ (pt z)) with hF
  have hv : ∀ z ∈ Metric.ball (0 : ℂ) δ, 0 ≤ z.im → pt (F z) = ψ (pt z) := fun z hz hi => N17_2Chart.pt_value (hn z hz hi).2.2
  have hb : ∀ t ∈ Ioo (-δ) δ, (t : ℂ) ∈ Metric.ball (0 : ℂ) δ := fun t ht => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
    exact ht
  have hr : ∀ z ∈ Metric.ball (0 : ℂ) δ, z.im = 0 → (F z).im = 0 := fun z hz hi => by
    obtain ⟨n1, n2, n3⟩ := hn z hz hi.ge
    have h1 : pt z ∉ half := by
      rintro ⟨w, hw, h'⟩
      rw [OnePoint.coe_injective h'] at hw
      exact absurd hi (ne_of_gt hw)
    have h2 : f (pt z) ∉ half := (cl_cut D (im_cl hf n1) (im_out hJ D hf n1 h1)).resolve_right n2
    have h3 : pt (F z) ∉ half := by
      rw [hv z hz hi.ge]
      exact fun h => h2 ((turn_mem_half J.e _).1 h)
    have h4 : pt (F z) ∈ closure half := by
      rw [hv z hz hi.ge]
      exact turn_cl J.e (U_cl D (im_cl hf n1))
    exact le_antisymm (not_lt.1 fun h => h3 (mem_image_of_mem pt h)) (im_nonneg_of_mem_closure_half h4)
  have hm : StrictMonoOn (fun t : ℝ => (F t).re) (Ioo (-δ) δ) := by
    refine strictMonoOn_of_upper hδ (fun z hz => ?_) (fun z hz => ?_) hr (fun z hz hi => ?_) fun s hs t ht e => ?_
    · refine ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hn z hz.1 hz.2).2.2) ?_
      exact (hψ.2 _ (hn z hz.1 hz.2).1).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => (hn w hw.1 hw.2).1
    · exact (hψ.1.2.2.2.2 z (mem_image_of_mem pt hz.2) (hn z hz.1 (le_of_lt hz.2)).2.2).differentiableWithinAt
    · have h1 : pt (F z) ∈ half := by
        rw [hv z hz hi.le]
        exact (turn_mem_half J.e _).2 (U_half D (im_in hf (mem_image_of_mem pt hi)))
      obtain ⟨w, hw, h'⟩ := h1
      exact OnePoint.coe_injective h' ▸ hw
    · have hs0 : (0 : ℝ) ≤ (s : ℂ).im := by simp
      have ht0 : (0 : ℝ) ≤ (t : ℂ).im := by simp
      have h1 : F s = F t := Complex.ext e (by rw [hr _ (hb s hs) (by simp), hr _ (hb t ht) (by simp)])
      have h2 : ψ (pt s) = ψ (pt t) := by rw [← hv _ (hb s hs) hs0, ← hv _ (hb t ht) ht0, h1]
      have h3 := uniq_off hJ D hf (hn _ (hb t ht) ht0).1 (hn _ (hb s hs) hs0).1 (hn _ (hb t ht) ht0).2.1
        ((turnHomeo J.e).injective h2)
      exact_mod_cast OnePoint.coe_injective h3
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  -- there the chart undoes `g`
  have hF' : ∀ t ∈ Ioo (-R) R, (F (g t)).re = t := fun t ht => by
    show (value (turnHomeo J.e (f (realPt (g t))))).re = t
    rw [ge t ht, tt]
    exact ofReal_re t
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ Ioo (-δ) δ :=
    nhdsWithin_le_nhds ((gc.continuousAt (Ioo_mem_nhds h0.1 h0.2)).eventually
      (by rw [g0]; exact Ioo_mem_nhds (by linarith) hδ))
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (-R) R := nhdsWithin_le_nhds (Ioo_mem_nhds h0.1 h0.2)
  obtain ⟨t, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  have h6 : g t < g 0 := hanti h0 h4 h5
  have h7 := hm h3 (by rw [g0]; exact ⟨by linarith, hδ⟩ : g 0 ∈ Ioo (-δ) δ) h6
  simp only [hF' t h4, hF' 0 h0] at h7
  exact lt_asymm h7 h5

end Lib.N11_4FrC
end IGBlueprint
