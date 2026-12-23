import IGBlueprint.Lib.N79_1PosStaCodA
import IGBlueprint.Lib.N79_1PosStaCht
import IGBlueprint.Lib.N27_1FinCapC
import IGBlueprint.Lib.N27_1FinTrk

/-!
# Step 1a of 79.1, `CodeStep`: the narrow band in the half-plane of the chord

`pass`: the chart `F` of the narrow band, followed by the inverse of the chart `q` of the wide band, is a chart of caps `CapChart`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint
open IGBlueprint.Lib.N27_1Fin (FlatAt CapChart CapRegion hat hat_up kcap karc icap exists_flat_ext kcap_region closure_kcap)

variable {q F : SphereMap} {B B₁ : Set ℂ} {x y : Sph} {g k : ℂ → ℂ}

theorem ball_cast : ball ((0 : ℝ) : ℂ) 4 = ball (0 : ℂ) 4 := by rw [Complex.ofReal_zero]

theorem mem_cast {t : ℝ} (h : (t : ℂ) ∈ ball ((0 : ℝ) : ℂ) 4) : |t| < 4 := by
  rwa [ball_cast, mem_ball_zero_iff, Complex.norm_real] at h

/-- **The narrow band seen from the half-plane of the chord.** -/
theorem pass (hq : ChordChart q (pt '' B) x y) (hqi : InjOn q (closure half)) (hF : Extended F half (pt '' B₁)) (hB : B₁ ⊆ B)
    (h0 : F (pt 0) = x) (hr : ∀ t : ℝ, |t| < 4 → ∃ w, F (realPt t) = pt w ∧ w ∉ B ∧ y ≠ pt w) :
    ∃ g k, CapChart g 4 k ∧ (∀ z ∈ H, localCoord q (g z) = localCoord F z ∧ localCoord F z ∈ B₁) ∧
      ∀ z, (0 < z.im ∨ z.im = 0 ∧ z ∈ ball (0 : ℂ) 4) → q (pt (hat g k z)) = F (pt z) := by
  have hF' : ChordChart F (pt '' B₁) (F (pt 0)) (F pole) := ⟨hF, rfl, rfl⟩
  set g : ℂ → ℂ := fun z => inv q (localCoord F z) with hg
  have hm : MapsTo (localCoord F) H B := fun z hz => hB (chart_pt hF' hz).1
  have hd : DifferentiableOn ℂ g H := (inv_diff hq).comp (chart_diff hF') hm
  have hi : InjOn g H := fun a ha b hb h => chart_inj hF' ha hb (inv_inj hq (hm ha) (hm hb) h)
  have hH : MapsTo g H H := fun z hz => (inv_spec hq (hm hz)).1
  have hFl : ∀ {z : ℂ}, 0 ≤ z.im → Tendsto (fun u => F (pt u)) (𝓝[H] z) (𝓝 (F (pt z))) := fun {z} hz =>
    (hF.2 _ (N4_5.pt_mem_closure_half hz)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(OnePoint.continuous_coe.tendsto z).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun u hu => subset_closure ⟨u, hu, rfl⟩⟩)
  have him : ∀ t : ℝ, |t| < 4 → Tendsto (fun z => (g z).im) (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht => by
    obtain ⟨w, e, h1, h2⟩ := hr t ht
    refine (inv_edge hq h1 h2).comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono hm⟩)
    have h3 := hFl (z := (t : ℂ)) (by simp)
    rw [show F (pt (t : ℂ)) = pt w from e] at h3
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff]
    exact h3.congr' (eventually_mem_nhdsWithin.mono fun z hz => (chart_pt hF' hz).2)
  obtain ⟨k, hk, hke⟩ := exists_flat_ext (φ := g) (x := 0) (r := 4) (by norm_num) (hd.mono inter_subset_left) (hi.mono inter_subset_left)
    (hH.mono_left inter_subset_left) fun t ht => (him t (mem_cast ht)).mono_left (nhdsWithin_mono _ inter_subset_right)
  have hbd : ∀ t : ℝ, |t| < 4 → q (pt (k t)) = F (pt t) := fun t ht => by
    have ht' : (t : ℂ) ∈ ball ((0 : ℝ) : ℂ) 4 := by rw [ball_cast, mem_ball_zero_iff, Complex.norm_real]; exact ht
    have hb : (𝓝[H] (t : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; simp)
    have k0 : ∀ᶠ u in 𝓝[H] (t : ℂ), u ∈ H ∩ ball ((0 : ℝ) : ℂ) 4 :=
      eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (isOpen_ball.mem_nhds ht'))
    have k1 : Tendsto k (𝓝[H] (t : ℂ)) (𝓝 (k t)) :=
      (hk.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds ht')).tendsto.mono_left nhdsWithin_le_nhds
    have k2 : pt (k t) ∈ closure half := N4_5.pt_mem_closure_half (hk.real _ ht' (Complex.ofReal_im t)).ge
    have k3 : Tendsto (fun u => pt (k u)) (𝓝[H] (t : ℂ)) (𝓝[closure half] (pt (k t))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp k1, k0.mono fun u hu => subset_closure ⟨k u, ?_, rfl⟩⟩
      rw [hke hu]; exact hH hu.1
    refine tendsto_nhds_unique (((hq.1.2 _ k2).tendsto.comp k3).congr' (k0.mono fun u hu => ?_)) (hFl (z := (t : ℂ)) (by simp))
    show q (pt (k u)) = F (pt u)
    rw [hke hu, (chart_pt hq (hH hu.1)).2, (inv_spec hq (hm hu.1)).2, (chart_pt hF' hu.1).2]
  have hz : k 0 = 0 := by
    have h1 := hbd 0 (by norm_num)
    rw [Complex.ofReal_zero, h0, ← hq.2.1] at h1
    have h2 : 0 ≤ (k 0).im := (hk.real 0 (by rw [ball_cast]; exact mem_ball_self (by norm_num)) rfl).ge
    exact OnePoint.coe_injective (hqi (N4_5.pt_mem_closure_half h2) (N4_5.pt_mem_closure_half le_rfl) h1)
  refine ⟨g, k, ⟨by norm_num, hd, hi, hH, hk, hz, by rw [← ball_cast]; exact hke.symm⟩, fun z hz => ⟨(inv_spec hq (hm hz)).2, (chart_pt hF' hz).1⟩,
    fun z hz => ?_⟩
  by_cases h : 0 < z.im
  · rw [hat_up h, (chart_pt hq (hH h)).2, (inv_spec hq (hm h)).2, (chart_pt hF' h).2]
  · obtain ⟨h1, h2⟩ := hz.resolve_left h
    have e : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h1)
    rw [show hat g k z = k z by unfold hat; rw [ite_eq_right h], e]
    exact hbd _ (by rwa [e, mem_ball_zero_iff, Complex.norm_real] at h2)

end IGBlueprint.Lib.N79_1PosSta
