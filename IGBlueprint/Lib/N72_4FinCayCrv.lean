import IGBlueprint.Lib.N72_4FinCayMap
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 72.4, part 7: a line of the chord world becomes a line of the field `f`

`Crd.pull`: the image of a path under the inverse of the coordinate, as a curve with its change of clock. `jl_of_cl`: a line `Cl` which joins the chord near the
contact becomes a line `Jl` of `f` which joins the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (shiftField)
open IGBlueprint.Lib.N62_6Fin (Lk)

variable {k : ℝ} {V : Window} {J : Set ℝ} {f : Fld V} {Θ : ℂ → ℂ} {θ : ℂ → ℝ} {F : HField}

theorem pt_cl {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  have h : z ∈ closure H := by
    rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; exact hz
  exact mem_closure_image OnePoint.continuous_coe.continuousAt h

/-- **The image of a path under the inverse of the coordinate** is a curve, with a change of clock `ω`. -/
theorem Crd.pull (h : Crd k J f Θ θ F) {γ : ℝ → Sph} {S : ℝ} (hS : 0 < S) (hγ : ContinuousOn γ (Icc 0 S)) (iγ : InjOn γ (Icc 0 S))
    (hin : ∀ r ∈ Icc 0 S, ∃ w ∈ dJ V J, γ r = pt (Θ w)) :
    ∃ (E : Curve) (ω : ℝ → ℝ), E.Simple ∧ ContinuousOn ω (Icc 0 1) ∧ StrictMonoOn ω (Icc 0 1) ∧ ω 0 = 0 ∧ ω 1 = S ∧
      ∀ q ∈ Icc (0:ℝ) 1, ω q ∈ Icc 0 S ∧ ∃ w ∈ dJ V J, E.run q = pt w ∧ γ (ω q) = pt (Θ w) := by
  choose! w hw hγw using hin
  have hwc : ContinuousOn w (Icc 0 S) := by
    intro r hr
    refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
    obtain ⟨O, h1, h2, h3⟩ := h.sph (hw r hr) hε
    filter_upwards [(hγ r hr).preimage_mem_nhdsWithin (h1.mem_nhds (by rw [hγw r hr]; exact h2)), self_mem_nhdsWithin] with r' h4 h5
    have h4' : γ r' ∈ O := h4
    rw [hγw r' h5] at h4'
    obtain ⟨z, h6, h7, h8⟩ := h3 _ h4' (pt_cl (h.im_nonneg (hw r' h5)))
    rw [h.inj (hw r' h5) h6 (OnePoint.coe_injective h8)]
    exact h7
  have hm : MapsTo (fun u : ℝ => S * u) (Icc 0 1) (Icc 0 S) := fun u hu => ⟨mul_nonneg hS.le hu.1, mul_le_of_le_one_right hS.le hu.2⟩
  set G : ℝ → Sph := fun u => pt (w (S * u)) with hG
  have hGc : ContinuousOn G (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn (hwc.comp (continuous_const.mul continuous_id).continuousOn hm)
  have hGi : InjOn G (Icc 0 1) := by
    intro u hu u' hu' e
    have e1 : w (S * u) = w (S * u') := OnePoint.coe_injective e
    exact mul_left_cancel₀ hS.ne' (iγ (hm hu) (hm hu') (by rw [hγw _ (hm hu), hγw _ (hm hu'), e1]))
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hGc
  have hφs : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun e =>
    hab.ne' (hGi ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ e)⟩
  choose! ψ hψ hψ' using fun (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) => hφ.surj hq
  have hψs : StrictMonoOn ψ (Icc 0 1) := fun q hq q' hq' hqq => (hφs.lt_iff_lt (hψ q hq) (hψ q' hq')).1 (by rwa [hψ' q hq, hψ' q' hq'])
  have hψc : N62_7Fin.Clk ψ := ⟨hψs.monotoneOn, hψ, fun u hu => ⟨φ u, hφ.maps hu, hφs.injOn (hψ _ (hφ.maps hu)) hu (hψ' _ (hφ.maps hu))⟩⟩
  refine ⟨Curve.ofFun G, fun q => S * ψ q, hφ.simple hGi, continuousOn_const.mul hψc.cont, fun q hq q' hq' hqq => mul_lt_mul_of_pos_left (hψs hq hq' hqq) hS,
    by simp only [hψc.zero, mul_zero], by simp only [hψc.one, mul_one], fun q hq => ⟨hm (hψ q hq), w (S * ψ q), hw _ (hm (hψ q hq)), ?_, hγw _ (hm (hψ q hq))⟩⟩
  have := hφ.run (ψ q) (hψ q hq)
  rwa [hψ' q hq] at this

theorem tr_pt {ξ : ℝ} {p : Sph} {z : ℂ} (h : translate (ξ : ℂ) p = pt z) : p = pt (z - (ξ:ℂ)) :=
  N5_2L.translate_injective _ (h.trans (show pt z = pt (z - (ξ:ℂ) + (ξ:ℂ)) by rw [sub_add_cancel]))

theorem tr_cl {ξ : ℝ} {p : Sph} (h : p ∈ closure half) : translate (ξ : ℂ) p ∈ closure half := by
  rcases N5_2Fin.closure_half_cases h with rfl | ⟨z, hz, rfl⟩
  · exact h
  · exact pt_cl (z := z + (ξ:ℂ)) (by simpa using hz)

variable {h m : ℝ} {U U' : TestFamily} {A : Curve} {ta tb : ℝ} {c : Curve} {τ : ℝ → ℝ}

/-- **A line of the chord world becomes a line of `f`** which joins the wall. `O` is a small neighbourhood of the contact, `t'` a time shortly before it. -/
theorem jl_of_cl (hv : View k h m U' J f A ta tb c F Θ θ τ) {x t t' ε : ℝ} (hx : x ∈ J) (ht : t ∈ Ioc ta tb) (ht' : t' ∈ Ioo ta t) {O : Set Sph}
    (hO : ∀ p ∈ O, p ∈ closure half → ∃ z ∈ dJ V J, z ∈ ball (x:ℂ) ε ∧ p = pt (Θ z)) (hO' : ∀ r ∈ Icc 0 (τ t'), c.run r ∉ O)
    (hfar : ∀ q ∈ Icc 0 ta, A.run q ∉ bl x ε) {a b ξ : ℝ} (ha : 0 ≤ a) (hbt : b ≤ τ t) (hC : Cl k h m U c F O (Θ x).re a b ξ) :
    ∃ y ∈ J, Θ y = (ξ:ℂ) ∧ ∃ v' ∈ Ioo t' t, τ v' ∈ Ioo a b ∧ ∀ a' b', v' ∈ Ioo a' b' → Jl k h U J f A x ε tb a' b' y := by
  obtain ⟨-, W, D, s, v, hWr, hU, hD, hFl, hDs, hD0, hDh, hs, hv0, hoff, hinO, hre, hlk⟩ := hC
  have hc := hv.crd
  have m1 : t' ∈ Ioc ta tb := ⟨ht'.1, ht'.2.le.trans ht.2⟩
  have m3 : tb ∈ Ioc ta tb := ⟨hv.lt, le_rfl⟩
  have sub : ∀ {p q}, p ∈ Ioc ta tb → q ∈ Ioc ta tb → Icc p q ⊆ Ioc ta tb := fun hp hq r hr => ⟨hp.1.trans_le hr.1, hr.2.trans hq.2⟩
  obtain ⟨s₁, hs₁, hl⟩ := hlk (τ tb) ⟨(hv0.2.le.trans hbt).trans (hv.mono.monotoneOn ht m3 ht.2), (hv.track tb m3).1.2⟩
  -- the time of the wall
  have hvt : τ t' < v := by
    by_contra hn
    refine hO' v ⟨(ha.trans hv0.1.le), not_lt.1 hn⟩ ?_
    have := hl.bot
    rw [← this]; exact hinO s ⟨hs.1.le, le_rfl⟩
  have hvt2 : v < τ t := hv0.2.trans_le hbt
  obtain ⟨v', hv1, rfl⟩ := intermediate_value_Icc ht'.2.le (hv.cont.mono (sub m1 ht)) ⟨hvt.le, hvt2.le⟩
  have mv : v' ∈ Ioc ta tb := sub m1 ht hv1
  have hv2 : v' ∈ Ioo t' t := ⟨(hv.mono.lt_iff_lt m1 mv).1 hvt, (hv.mono.lt_iff_lt mv ht).1 hvt2⟩
  -- the line, moved by `ξ`
  set γ : ℝ → Sph := fun r => translate (ξ:ℂ) (D.run r) with hγ
  have hs0 : 0 < s₁ := hs.1.trans_le hs₁.1
  have hγc : ContinuousOn γ (Icc 0 s₁) := ((N5_2.continuous_translate _).comp (N62_6Fin.run_c D)).continuousOn
  have hγi : InjOn γ (Icc 0 s₁) := fun r hr r' hr' e =>
    hDs ⟨hr.1, hr.2.trans hs₁.2.le⟩ ⟨hr'.1, hr'.2.trans hs₁.2.le⟩ (N5_2L.translate_injective _ e)
  have hγcl : ∀ r ∈ Icc 0 s₁, γ r ∈ closure half := fun r hr => tr_cl (hDh ⟨r, ⟨hr.1, hr.2.trans hs₁.2.le⟩, rfl⟩)
  -- times of the chord
  have hback : ∀ p ∈ Icc (τ v') (τ tb), ∃ q ∈ Icc v' tb, τ q = p := fun p hp => intermediate_value_Icc mv.2 (hv.cont.mono (sub mv m3)) hp
  obtain ⟨E, ω, hE, ωc, ωm, ω0, ω1, hEω⟩ := hc.pull hs0 hγc hγi fun r hr => by
    rcases le_total r s with h1 | h1
    · obtain ⟨z, h2, -, h3⟩ := hO _ (hinO r ⟨hr.1, h1⟩) (hγcl r hr)
      exact ⟨z, h2, h3⟩
    · obtain ⟨p, hp, e⟩ := (hl.image ▸ mem_image_of_mem γ ⟨h1, hr.2⟩ : γ r ∈ c.run '' Icc (τ v') (τ tb))
      obtain ⟨q, hq, rfl⟩ := hback p hp
      obtain ⟨-, w, h2, -, h3⟩ := hv.track q (sub mv m3 hq)
      exact ⟨w, h2, e.symm.trans h3⟩
  have key : ∀ q ∈ Icc (0:ℝ) 1, ∀ q' ∈ Ioc ta tb, E.run q = A.run q' ↔ γ (ω q) = c.run (τ q') := by
    intro q hq q' hq'
    obtain ⟨-, w, h1, h2, h3⟩ := hEω q hq
    obtain ⟨-, w', h4, h5, h6⟩ := hv.track q' hq'
    rw [h2, h3, h5, h6]
    exact ⟨fun e => by rw [OnePoint.coe_injective e], fun e => by rw [hc.inj h1 h4 (OnePoint.coe_injective e)]⟩
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ωs : ∀ r ∈ Icc 0 s₁, ∃ q ∈ Icc (0:ℝ) 1, ω q = r := fun r hr => intermediate_value_Icc zero_le_one ωc (by rwa [ω0, ω1])
  obtain ⟨σ, hσ, eσ⟩ := ωs s ⟨hs.1.le, hs₁.1⟩
  -- the start
  obtain ⟨y, hy, hyξ, hEy⟩ : ∃ y ∈ J, Θ y = (ξ:ℂ) ∧ E.run 0 = realPt y := by
    obtain ⟨-, w, h1, h2, h3⟩ := hEω 0 i0
    have h4 : γ (ω 0) = pt (ξ:ℂ) := by
      show translate (ξ:ℂ) (D.run (ω 0)) = _
      rw [ω0, hD0]
      show pt (0 + (ξ:ℂ)) = _
      rw [zero_add]
    have h5 : Θ w = (ξ:ℂ) := OnePoint.coe_injective (h3.symm.trans h4)
    obtain ⟨y, hy, rfl⟩ := hc.real_of h1 (by rw [h5]; simp)
    exact ⟨y, hy, h5, h2⟩
  have hball : ∀ r ∈ Icc 0 σ, E.run r ∈ bl x ε := by
    intro r hr
    have hr1 : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, hr.2.trans hσ.2⟩
    obtain ⟨h0, w, h1, h2, h3⟩ := hEω r hr1
    have h4 : ω r ≤ s := eσ ▸ ωm.monotoneOn hr1 hσ hr.2
    obtain ⟨z, h5, h6, h7⟩ := hO _ (hinO (ω r) ⟨h0.1, h4⟩) (hγcl _ h0)
    rw [h2, hc.inj h1 h5 (OnePoint.coe_injective (h3.symm.trans h7))]
    exact ⟨z, h6, rfl⟩
  refine ⟨y, hy, hyξ, v', hv2, hv0, fun a' b' hab => ⟨E, σ, v', 1, ?_, hE, hσ.1, hσ.2, le_rfl, hab, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨W, D, shiftField ξ F, fun z => Θ z - (ξ:ℂ), θ, ω, hWr, hU, hD, hc.turn ξ, hy, by simp [hyξ], ?_, hEy, ωc, ωm, ω0, fun q hq => ?_⟩
    · rintro _ ⟨y', hy', rfl⟩
      exact hFl _ ⟨(Θ y').re, hv.left y' hy', by simp⟩
    · obtain ⟨h0, w, h1, h2, h3⟩ := hEω q hq
      exact ⟨⟨h0.1, h0.2.trans hs₁.2.le⟩, w, h1, h2, tr_pt h3⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨-, w, h1, h2, -⟩ := hEω q hq
    rw [h2]; exact pt_cl (hc.flt.im h1)
  · rintro _ ⟨r, hr, rfl⟩; exact hball r hr
  · rintro r hr ⟨q, hq, e⟩
    rcases le_or_gt q ta with h1 | h1
    · exact hfar q ⟨hq.1, h1⟩ (e ▸ hball r ⟨hr.1, hr.2.le⟩)
    · have hr1 : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, hr.2.le.trans hσ.2⟩
      have h2 := (key r hr1 q ⟨h1, hq.2⟩).1 e.symm
      have h3 := (hv.track q ⟨h1, hq.2⟩).1
      exact hoff (ω r) ⟨(hEω r hr1).1.1, eσ ▸ ωm hr1 hσ hr.2⟩ (show γ (ω r) ∈ c.trace by rw [h2]; exact ⟨τ q, ⟨h3.1.le, h3.2.le⟩, rfl⟩)
  · refine ⟨hσ.2, mv.2, (key σ hσ v' mv).2 (by rw [eσ]; exact hl.bot), (key 1 i1 tb m3).2 (by rw [ω1]; exact hl.top), Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨r, hr, rfl⟩
      have hr1 : r ∈ Icc (0:ℝ) 1 := ⟨hσ.1.trans hr.1, hr.2⟩
      obtain ⟨p, hp, e⟩ := (hl.image ▸ mem_image_of_mem γ ⟨eσ ▸ ωm.monotoneOn hσ hr1 hr.1, (hEω r hr1).1.2⟩ : γ (ω r) ∈ c.run '' Icc (τ v') (τ tb))
      obtain ⟨q, hq, rfl⟩ := hback p hp
      exact ⟨q, hq, ((key r hr1 q (sub mv m3 hq)).2 e.symm).symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      have mq := sub mv m3 hq
      obtain ⟨r, hr, e⟩ := (hl.image.symm ▸ mem_image_of_mem c.run ⟨hv.mono.monotoneOn mv mq hq.1, hv.mono.monotoneOn mq m3 hq.2⟩ :
        c.run (τ q) ∈ γ '' Icc s s₁)
      obtain ⟨r', hr', rfl⟩ := ωs r ⟨hs.1.le.trans hr.1, hr.2⟩
      exact ⟨r', ⟨(ωm.le_iff_le hσ hr').1 (eσ.symm ▸ hr.1), hr'.2⟩, (key r' hr' q mq).2 e⟩
  · intro r hr y' e
    have hr1 : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, hr.2.trans hσ.2⟩
    obtain ⟨h0, w, h1, h2, h3⟩ := hEω r hr1
    obtain rfl : w = (y':ℂ) := OnePoint.coe_injective (h2.symm.trans e)
    have hy' := hc.flt.mem_real h1
    rw [hc.eq_re hy'] at h3
    exact (hc.mono.lt_iff_lt hx hy').1 (hre (ω r) ⟨h0.1, eσ ▸ ωm.monotoneOn hr1 hσ hr.2⟩ _ h3)

end IGBlueprint.Lib.N72_4Fin.Mg
