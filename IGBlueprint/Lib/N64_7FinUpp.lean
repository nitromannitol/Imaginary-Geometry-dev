import IGBlueprint.Lib.N64_7FinDwn
import IGBlueprint.Lib.N66_3FinUsdFil
import IGBlueprint.Lib.N24_3FinTopo

/-!
# Node 64.7: a point in the past of `i` (deterministic)

`r` is the branch to `i`. It separates the point `ζ` at a time `σ` at which the mark is apart from the tip. Shortly before `σ`, in the chart of the cut,
the point is enclosed near the driver by the rest of the path and by real points near the driver. These are points of the lifted path or of the lap at
its start. So a lift of the point is enclosed by the lifted path and the lap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)
open IGBlueprint.Lib.N49_2Fin (FineR ix gq bk)
open IGBlueprint.Lib.N57_2Fin (wp lc ph liftC wp_cont wp_inj wp_closure)
open IGBlueprint.Lib.N49_3Fin (toH)
open IGBlueprint.Lib.N36_2Fin (swl)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N66_3Fin (Gs lapS)

theorem wp_open {O : Set ℂ} (hO : IsOpen O) : IsOpen (wp '' O) := by
  have h1 : wp '' O = exchange ⁻¹' (pt '' O) := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (N3_2.exchange_exchange _).symm⟩
    · rintro ⟨z, hz, h⟩; exact ⟨z, hz, by show exchange (pt z) = x; rw [h, N3_2.exchange_exchange]⟩
  rw [h1]
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap O hO).preimage N17_2Rev.continuous_exchange

variable {s : Side} {ζ : ℂ} {r : Radial}

/-- The curve and the lap. -/
theorem ye_sub (hw : Whole r) (hA : AllGen r.W) {e : ℂ} (he : e ∈ Ye s r) : wp e ∈ (liftC r).trace ∪ lapS s := by
  rcases he with ⟨v, rfl⟩ | ⟨x, hx, rfl⟩
  · exact Or.inl (N67_2Fin.lift_mem hw hA v)
  · exact Or.inr (lap_mem hx)

theorem sub_gs {x : Sph} (h : x ∈ (liftC r).trace ∪ lapS s) : x ∈ Gs s (liftC r) := by
  by_contra hn
  exact connectedComponentIn_subset _ _ (N66_3Fin.mem_fill.1 hn) h

/-- **An open set whose boundary is on the path and the lap is enclosed.** -/
theorem in_gs {N : Set Sph} (hN : IsOpen N) (hc : N ⊆ closure half) (hb : closure N ⊆ N ∪ ((liftC r).trace ∪ lapS s)) :
    N ⊆ Gs s (liftC r) := by
  intro x hx
  by_contra hn
  have h1 := N66_3Fin.mem_fill.1 hn
  set A := (liftC r).trace ∪ lapS s with hAd
  have hsub : connectedComponentIn Aᶜ (north (-1)) ⊆ Aᶜ := connectedComponentIn_subset _ _
  have h0 : north (-1) ∈ Aᶜ := by
    by_contra h; rw [connectedComponentIn_eq_empty h] at h1; exact h1
  have h2 : north (-1) ∉ closure N := fun h =>
    (N57_2Fin.south_out : north (-1) ∈ (closure half)ᶜ) (closure_minimal hc isClosed_closure h)
  obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_connectedComponentIn (F := Aᶜ) (x := north (-1)) N (closure N)ᶜ hN isClosed_closure.isOpen_compl
    (fun y hy => by
      by_cases h : y ∈ closure N
      · exact Or.inl ((hb h).resolve_right (hsub hy))
      · exact Or.inr h) ⟨x, h1, hx⟩ ⟨_, mem_connectedComponentIn h0, h2⟩
  exact hy2 (subset_closure hy1)

/-- **A point in the past.** -/
theorem up_of (F : FineR s Complex.I r) (hA : AllGen r.W) {w : ℂ} (hζ : ζ ∈ D) (e : toH Complex.I ζ = pt w) (hd : ∃ t, ζ ∉ r.dom t)
    (hg : gq (ix s) r (swl r ζ) ∈ Ioo 0 (2 * π)) {z : ℂ} (hz : exchange (pt z) = pt w) : Up s r z := by
  have hw := F.whole
  have hz' : pt z = exchange (pt w) := by rw [← hz, N3_2.exchange_exchange]
  have hσ0 : 0 < swl r ζ := swl_pos F hg
  have hdead := swl_dead hw hd
  set σ := swl r ζ with hσ
  have hgc : Continuous (gq (ix s) r) := (F.cV _).sub F.cW
  set g := gq (ix s) r σ with hgd
  set δ := min (min g (2 * π - g)) 1 / 4 with hδ
  have hm : 0 < min (min g (2 * π - g)) 1 := lt_min (lt_min hg.1 (by linarith [hg.2])) one_pos
  have m1 : min (min g (2 * π - g)) 1 ≤ g := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min g (2 * π - g)) 1 ≤ 2 * π - g := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min g (2 * π - g)) 1 ≤ 1 := min_le_right _ _
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ < 1 := by rw [hδ]; linarith
  have hev : ∀ᶠ t in 𝓝 σ, gq (ix s) r t ∈ Ioo (2 * δ) (2 * π - 2 * δ) :=
    hgc.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨by rw [← hgd, hδ]; linarith, by rw [← hgd, hδ]; linarith⟩)
  obtain ⟨t, -, -, htσ, hq1, hq2⟩ := pick dense_univ (hev.and (near_end hA σ hδ0)) hσ0
  have hR := N61_2Fin.whole_rest hw hA t
  have hRA : AllGen (r.rest t).W := N28_1Fin.allGen_shift hA t
  have hc' := RadSew.contW hA.cont t
  have hζt : ζ ∈ radialDomain r.W t := alive_of_lt htσ
  set p := radialMap r.W t ζ with hp
  have hpD : p ∈ D := by
    obtain ⟨p₀, h1, h2⟩ := (RadGen.bijOn_radialInv hc').surjOn hζt
    rw [hp, ← h2, (RadGen.invOn_radial hc').1 h1]; exact h1
  have hinv : r.inv t p = ζ := (RadGen.invOn_radial hc').2 hζt
  have hpd : p ∉ (r.rest t).dom (σ - t) := fun h => hdead (by
    have k := (RadSew.mem_radialDomain_add_iff (W := r.W) (s := t) (r := σ - t)).2 ⟨hζt, h⟩
    rwa [add_tsub_cancel_of_le htσ.le] at k)
  have hb : ∀ u ≤ σ - t, radialCoverTip (r.rest t).W u ∈ Bx (r.W t) δ := fun u hu => hq2 htσ.le u hu
  have hlc : ∀ u : ℝ≥0, radialCoverInv r.W t (radialCoverTip (r.rest t).W u) - r.W 0 = lc r (t + u) := fun u => by
    have k := N23_1Fin.coverTip_step hA (u := t) (v := t + u) (le_add_of_nonneg_right zero_le)
    rw [add_tsub_cancel_left] at k
    show _ = radialCoverTip r.W (t + u) - r.W 0
    rw [k]; rfl
  by_cases ht : p ∈ (r.rest t).trace (σ - t)
  · obtain ⟨u, -, hu⟩ := ht
    have k1 : r.tip (t + u) = ζ := by
      have k := RadSew.radialTip_add hA.cont (s := t) (r := u) (hA.gen0 t).1 (hA.gen t u).1
      show radialTip r.W (t + u) = ζ
      rw [k, ← hinv]; exact congrArg _ hu
    refine ⟨lc r (t + u), ?_, sub_gs (Or.inl (N67_2Fin.lift_mem hw hA _)), ?_⟩
    · have k2 := N64_8Fin.lc_height hA F.start (t + u)
      have k3 := mem_ball_zero_iff.1 hζ
      rw [← k1, k2, Real.exp_lt_one_iff] at k3
      show 0 < (lc r (t + u)).im
      linarith
    · rw [out_eq, cov_lc hA F.start, k1, e, hz']
  obtain ⟨Q, z₀, hz₀, e0, hQo, hQH, hQB, hQf⟩ := enclose hR hRA hδ1 hb hpD hpd ht
  have hS := radialCoverInv_spec hA.cont (hA.gen0 t)
  set Λ : ℂ → ℂ := fun x => radialCoverInv r.W t x - r.W 0 with hΛ
  have hΛH : ∀ x ∈ H, 0 < (Λ x).im := fun x hx => by
    have k : 0 < (radialCoverInv r.W t x).im := hS.2.2.2.1 hx
    rw [hΛ]; simpa using k
  have hΛc : ContinuousOn Λ {x | 0 ≤ x.im} := hS.1.sub continuousOn_const
  have hΛo : IsOpen (Λ '' Q) := N24_3Fin.isOpen_image hQo ((hS.2.1.mono hQH).sub_const _) fun a ha b hb' h =>
    hS.2.2.2.2.1 (hQH ha) (hQH hb') (sub_left_injective h)
  have hN : wp '' (Λ '' Q) ⊆ Gs s (liftC r) := by
    refine in_gs (wp_open hΛo) ?_ ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact wp_closure (hΛH x (hQH hx)).le
    · have hcl0 : closure Q ⊆ {x | 0 ≤ x.im} :=
        closure_minimal (fun x hx => le_of_lt (show 0 < x.im from hQH hx)) (isClosed_le continuous_const Complex.continuous_im)
      have hclB : closure Q ⊆ Bx (r.W t) δ := closure_minimal hQB (bx_closed _ _)
      have hK : IsCompact (closure Q) := by
        refine Metric.isCompact_of_isClosed_isBounded isClosed_closure (Metric.isBounded_closedBall (x := (r.W t : ℂ)) (r := 2) |>.subset fun x hx => ?_)
        have k1 := hcl0 hx
        have k2 := hclB hx
        rw [mem_closedBall, dist_eq_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_nonneg (show 0 ≤ x.im from k1)]
        linarith [k2.1, k2.2]
      have hK2 : IsCompact (wp '' (Λ '' closure Q)) := (hK.image_of_continuousOn (hΛc.mono hcl0)).image wp_cont
      refine (closure_minimal (image_mono (image_mono subset_closure)) hK2.isClosed).trans ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rcases hQf x hx with h | ⟨u, -, rfl⟩ | h
      · exact Or.inl ⟨_, ⟨x, h, rfl⟩, rfl⟩
      · refine Or.inr (Or.inl ?_)
        rw [show Λ (radialCoverTip (r.rest t).W u) = lc r (t + u) from hlc u]
        exact N67_2Fin.lift_mem hw hA _
      · refine Or.inr (ye_sub hw hA ?_)
        have k2 := abs_le.1 (hclB hx).2
        have k3 : x = (x.re : ℂ) := Complex.ext rfl (by simpa using h)
        show radialCoverInv r.W t x - r.W 0 ∈ _
        rw [k3]
        exact ye_label F hA (by linarith [hq1.2, k2.1]) (by linarith [hq1.1, k2.2])
  refine ⟨Λ z₀, hΛH z₀ (hQH hz₀), hN ⟨_, ⟨z₀, hz₀, rfl⟩, rfl⟩, ?_⟩
  have k1 : Λ z₀ = ph r.W t (z₀ - r.W t) := by unfold ph; rw [sub_add_cancel]
  have k2 : 0 ≤ (z₀ - r.W t).im := by simpa using (show 0 < z₀.im from hQH hz₀).le
  rw [out_eq, k1, cov_ph hA F.start k2, sub_add_cancel, e0, hinv, e, hz']

end IGBlueprint.Lib.N64_7Fin
