import IGBlueprint.Lib.N27_6FinFlj

/-!
# Node 27.6: the sector is outside of the past

`Flk.surj`: every late time is on the flank. `Flk.out`: the sector lies in the exterior of the ray at every time before the end of the
flank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall Rig nst mem_H
open IGBlueprint.Lib.N28_2Fin (isOpen_alive)

variable {p : Seed} {U : Window} {m : ℂ → ℝ} {W : WallCollar} {γ : Ray} {j : ℤ} {x R : ℝ} {e : Side} {S : Sector} {α : ℂ → ℝ}
  {ω : ℝ → ℝ} {f : ℂ → ℂ}

theorem Flk.surj (F : Flk W U γ j e R f ω) (hR : 0 < R) (hN : N28_2Fin.Fine U γ) {w₁ : ℝ} (hw₁ : w₁ ∈ Ioo 0 R) {t : ℝ}
    (ht : t ∈ Alive U γ) (hlt : ω w₁ < t) : ∃ w ∈ Ioo 0 w₁, ω w = t := by
  obtain ⟨T, hT, h1⟩ := F.near R hR
  have hNB := late_nebot hN hT
  obtain ⟨c, ⟨hc, htc⟩, -, hTc⟩ := hNB.nonempty_of_mem (Filter.inter_mem (N25_6Fin.late_mem ht) (N25_6Fin.late_mem hT))
  have htc : t < c := htc
  obtain ⟨w₂, hw₂, -, h2⟩ := h1 c hc hTc
  have h3 : w₂ < w₁ := by
    by_contra hn
    have := F.anti.antitoneOn hw₁ hw₂ (not_lt.1 hn)
    linarith
  obtain ⟨w, hw, h4⟩ := intermediate_value_Icc' h3.le (F.cont.mono fun v hv => ⟨hw₂.1.trans_le hv.1, hv.2.trans_lt hw₁.2⟩)
    (show t ∈ Icc (ω w₁) (ω w₂) from ⟨hlt.le, by rw [h2]; exact htc.le⟩)
  refine ⟨w, ⟨hw₂.1.trans_le hw.1, lt_of_le_of_ne hw.2 fun h => ?_⟩, h4⟩
  rw [h] at h4; linarith

/-- The map of the sector to the plane, at the flank. -/
theorem Flk.lim (F : Flk W U γ j e S.r S.f ω) (hW : W.good p U m) (hS : W.sector U p γ j x e S α) {w : ℝ} (hw : w ∈ Ioo 0 S.r) :
    Tendsto (W.f ∘ S.f) (𝓝[H] (fp e w)) (𝓝 (posAt U γ (ω w))) := by
  have h1 := sector_lim (t := e.sign * w) hS (by rw [sign_abs, abs_of_pos hw.1]; exact hw.2)
  have h2 := hW.1.2.1.continuousOn.continuousAt ((halfDisk_simply hW.1.1).1.mem_nhds (F.mem w hw))
  rw [← F.val w hw]
  exact h2.tendsto.comp (h1.mono_right nhdsWithin_le_nhds)

/-- **The sector is outside of the past.** -/
theorem Flk.out (F : Flk W U γ j e S.r S.f ω) (hW : W.good p U m) (hN : N28_2Fin.Fine U γ) (hS : W.sector U p γ j x e S α)
    {r : PlaneRay} (hr : N29_7Fin.Fine r) {q q' : ℝ} (hqq : q < q') (hq' : q' ∈ Alive U γ)
    (hc : Ray.atClock U γ q' = r.absolute q') {w₁ : ℝ} (hw₁ : w₁ ∈ Ioo 0 S.r) (hq : ω w₁ < q) :
    ∀ z ∈ halfDisk S.r, pt (W.f (S.f z)) ∈ r.domain q := by
  have hS' := hS
  obtain ⟨hr2, -, -, hSi, hSc, hS0, hSd, hSm, hdis, -⟩ := hS'
  have hr0 : 0 < S.r := by linarith
  have hg := hr.gen
  have hpos : ∀ t ≤ q', posAt U γ t = r.η t := fun t ht => by
    unfold posAt
    rw [clock_lower hN.walks ht hq' hc]
    show r.η (min t t) = _
    rw [min_self]
  have hal : ∀ t ≤ q', t ∈ Alive U γ := fun t ht => N28_2Fin.low_alive hq' ht
  set A : Set Sph := (fun z => pt (W.f (S.f z))) '' halfDisk S.r with hA
  have hcomp : ContinuousOn (fun z => W.f (S.f z)) (halfDisk S.r) :=
    hW.1.2.1.continuousOn.comp hSd.continuousOn hSm
  have hAc : IsPreconnected A := (halfDisk_simply hr0).2.1.isPreconnected.image _
    (OnePoint.continuous_coe.comp_continuousOn hcomp)
  have hAs : A ⊆ (pt '' r.trace q)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    have he : w = W.f (S.f z) := OnePoint.coe_injective he
    rcases hw with rfl | ⟨t, ht, rfl⟩
    · exact (hW.2.2.2.2.2.1 _ (hSm hz)).1 he.symm
    · have ht' : t ≤ q := ht
      refine disjoint_left.1 hdis ⟨z, hz, rfl⟩ ?_
      show W.f (S.f z) ∈ _
      rw [← he, ← hpos t (ht'.trans hqq.le)]
      exact posAt_range hN (hal t (ht'.trans hqq.le))
  -- a new point of the ray on the flank
  obtain ⟨t, htI, htn⟩ := N29_7Fin.exists_new hg (s := q) (t₁ := q) (t₂ := q') le_rfl hqq
  have hta := hal t htI.2
  obtain ⟨w, hw, hwt⟩ := F.surj hr0 hN hw₁ hta (hq.trans_le htI.1)
  have hwS : w ∈ Ioo 0 S.r := ⟨hw.1, hw.2.trans hw₁.2⟩
  have hO : IsOpen (pt '' r.trace q)ᶜ := (N28_1Fin.isClosed_pt_trace hg q).isOpen_compl
  have hmem : pt (r.η t) ∈ (pt '' r.trace q)ᶜ := by
    rintro ⟨v, hv, he⟩
    exact htn (OnePoint.coe_injective he ▸ hv)
  set V := connectedComponentIn (pt '' r.trace q)ᶜ (pt (r.η t)) with hV
  have hVo : IsOpen V := hO.connectedComponentIn
  have hVn : V ∈ 𝓝 (pt (r.η t)) := hVo.mem_nhds (mem_connectedComponentIn hmem)
  obtain ⟨y, hyV, hyd⟩ := mem_closure_iff_nhds.1 (N29_7Fin.later_closure hg htI.1) V hVn
  have hVd : V = r.domain q := (connectedComponentIn_eq hyV).trans (connectedComponentIn_eq hyd).symm
  have hlim : Tendsto (fun z => pt (W.f (S.f z))) (𝓝[H] (fp e w)) (𝓝 (pt (r.η t))) := by
    rw [← hpos t htI.2, ← hwt]
    exact (OnePoint.continuous_coe.tendsto _).comp (F.lim hW hS hwS)
  have hNB : (𝓝[H] (fp e w)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_closure_H _)
  have hev : ∀ᶠ z in 𝓝[H] (fp e w), z ∈ halfDisk S.r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds
      (show fp e w ∈ ball (0 : ℂ) S.r by
        unfold fp
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, sign_abs, abs_of_pos hw.1]; exact hwS.2))] with z h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨z₀, hz1, hz2⟩ := ((hlim.eventually hVn).and hev).exists
  have h1 := hAc.subset_connectedComponentIn (mem_image_of_mem _ hz2) hAs
  have h2 : connectedComponentIn (pt '' r.trace q)ᶜ (pt (W.f (S.f z₀))) = r.domain q := by
    rw [← hVd]; exact (connectedComponentIn_eq hz1).symm
  intro z hz
  rw [← h2]
  exact h1 (mem_image_of_mem _ hz)

end IGBlueprint.Lib.N27_6Fin
