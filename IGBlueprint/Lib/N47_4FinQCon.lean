import IGBlueprint.Lib.N64_5FinImg
import IGBlueprint.Lib.N43_4FinClk
import IGBlueprint.Lib.N47_4FinDefs
import IGBlueprint.Lib.N74_1Full

/-!
# Node 47.4: images of closed sets of the closed half-plane under a chart

* `closure_ne`: the closure of a region with a chart (up to the boundary, one to one) is not the whole sphere: the sphere is not separated by an arc,
  the closed half-plane is.
* `image_conn'`: the complement of the image of a closed set with connected complement is connected (`image_conn` of node 64.5 without a condition at
  infinity).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (outside_near real_cl)
open IGBlueprint.Lib.N38_1Fin (frontier_strip)

local notation "I" => unitInterval

variable {f F : SphereMap} {U : Region} {x y p : Sph}

/-- **The closure of a region with a chart is not the whole sphere.** -/
theorem closure_ne {u : ℂ} (hu : u ∈ H) (hf : StripChart f U x y) : closure U ≠ univ := by
  intro hU
  have hdc := (N59_2Fin.continuous_diskToHalf u hu)
  have hcU := frontier_strip hf
  set Φ : ℂ → Sph := fun z => f (diskToHalf u (pt z)) with hΦ
  have hm : ∀ z : ℂ, ‖z‖ ≤ 1 → diskToHalf u (pt z) ∈ closure half := fun z hz => N47_2Fin.dth_mem hu hz
  have hc : ContinuousOn Φ (Metric.closedBall 0 1) := hf.1.1.2.comp (hdc.comp OnePoint.continuous_coe).continuousOn
    fun z hz => hm z (mem_closedBall_zero_iff.1 hz)
  have hi : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → Φ z = Φ w → z = w := fun z w hz hw e =>
    OnePoint.coe_injective (N47_2Fin.injOn_dth hu (N47_2Fin.mem_cdisc.2 hz) (N47_2Fin.mem_cdisc.2 hw) (hf.2 (hm z hz) (hm w hw) e))
  have hs : ∀ q : Sph, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ Φ z = q := fun q => by
    have h1 : q ∈ closure U := hU ▸ mem_univ q
    rw [hcU.2.1] at h1
    obtain ⟨v, hv, rfl⟩ := h1
    have h2 : v ∈ diskToHalf u '' closure disc := by rw [N47_2Fin.image_dth hu]; exact hv
    obtain ⟨w, hw, rfl⟩ := h2
    rw [N47_2Fin.cdisc_eq] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨z, mem_closedBall_zero_iff.1 hz, rfl⟩
  -- the image of the diameter
  set γ : ℝ → Sph := fun t => Φ ((2 * t - 1 : ℝ) : ℂ) with hγ
  have hn : ∀ t ∈ I, ‖((2 * t - 1 : ℝ) : ℂ)‖ ≤ 1 := fun t ht => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγc : ContinuousOn γ I := hc.comp (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn fun t ht => mem_closedBall_zero_iff.2 (hn t ht)
  have hγi : InjOn γ I := fun s hs' t ht e => by
    have := Complex.ofReal_injective (hi _ _ (hn s hs') (hn t ht) e); linarith
  set A := Curve.ofFun γ with hA
  have htr : A.trace = γ '' I := N5_2.trace_ofFun hγc
  have hconn := (N74_1Full.isConnected_compl_trace (N11_3Fin.simple_ofFun hγc hγi)).isPreconnected
  rw [← hA, htr] at hconn
  have hdia : ∀ z : ℂ, ‖z‖ ≤ 1 → z.im = 0 → Φ z ∈ γ '' I := fun z hz h0 => by
    have h1 : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz
    have h2 := abs_le.1 h1
    refine ⟨(z.re + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    show Φ _ = Φ z
    congr 1
    apply Complex.ext
    · rw [Complex.ofReal_re]; ring
    · rw [Complex.ofReal_im, h0]
  have hcl : ∀ S : Set ℂ, IsClosed S → IsClosed (Φ '' (Metric.closedBall 0 1 ∩ S)) := fun S hS =>
    (((isCompact_closedBall (0 : ℂ) 1).inter_right hS).image_of_continuousOn (hc.mono inter_subset_left)).isClosed
  have h1 := isPreconnected_closed_iff.1 hconn _ _ (hcl _ (isClosed_le continuous_const Complex.continuous_im : IsClosed {z : ℂ | 0 ≤ z.im}))
    (hcl _ (isClosed_le Complex.continuous_im continuous_const : IsClosed {z : ℂ | z.im ≤ 0})) (fun q _ => by
      obtain ⟨z, hz, rfl⟩ := hs q
      rcases le_total 0 z.im with h | h
      · exact Or.inl ⟨z, ⟨mem_closedBall_zero_iff.2 hz, h⟩, rfl⟩
      · exact Or.inr ⟨z, ⟨mem_closedBall_zero_iff.2 hz, h⟩, rfl⟩)
  have hoff : ∀ z : ℂ, ‖z‖ ≤ 1 → z.im ≠ 0 → Φ z ∈ (γ '' I)ᶜ := by
    rintro z hz h0 ⟨t, ht, e⟩
    have := hi _ _ (hn t ht) hz e
    exact h0 (by rw [← this, Complex.ofReal_im])
  have hI : ‖Complex.I‖ ≤ 1 := by simp
  have hI' : ‖-Complex.I‖ ≤ 1 := by simp
  obtain ⟨q, hq, ⟨z, ⟨hz, hz'⟩, rfl⟩, ⟨w, ⟨hw, hw'⟩, e⟩⟩ := h1
    ⟨Φ Complex.I, hoff _ hI (by simp), _, ⟨mem_closedBall_zero_iff.2 hI, by simp⟩, rfl⟩
    ⟨Φ (-Complex.I), hoff _ hI' (by simp), _, ⟨mem_closedBall_zero_iff.2 hI', by simp⟩, rfl⟩
  have hzw := hi _ _ (mem_closedBall_zero_iff.1 hw) (mem_closedBall_zero_iff.1 hz) e
  subst hzw
  exact hq (hdia w (mem_closedBall_zero_iff.1 hw) (le_antisymm hw' hz'))

/-- **The complement of the image of a closed set of the closed half-plane is connected.** -/
theorem image_conn' (hF : StripChart F U x y) (hp : p ∉ closure U) {K : Set Sph} (hK : IsClosed K) (hKh : K ⊆ closure half)
    (hc : IsPreconnected Kᶜ) : IsPreconnected (F '' K)ᶜ := by
  have hUo : IsOpen (U : Set Sph) := hF.1.1.1.2.1.1
  have hcU := frontier_strip hF
  have hFK : IsClosed (F '' K) := (hK.isCompact.image_of_continuousOn (hF.1.1.2.mono hKh)).isClosed
  have hsub : (closure U)ᶜ ⊆ (F '' K)ᶜ := compl_subset_compl.2 (by rw [hcU.2.1]; exact image_mono hKh)
  suffices key : ∀ z ∈ (F '' K)ᶜ, p ∈ connectedComponentIn (F '' K)ᶜ z by
    have : (F '' K)ᶜ = connectedComponentIn (F '' K)ᶜ p := Subset.antisymm (fun z hz => by
      rw [← connectedComponentIn_eq (key z hz)]; exact mem_connectedComponentIn hz) (connectedComponentIn_subset _ _)
    rw [this]; exact isPreconnected_connectedComponentIn
  intro z hz
  by_contra hn
  set N := connectedComponentIn (F '' K)ᶜ z with hN
  have hzN : z ∈ N := mem_connectedComponentIn hz
  have hNo : IsOpen N := N47_2Fin.isOpen_comp hFK.isOpen_compl z
  have hNU : ∀ w ∈ N, w ∉ (closure U)ᶜ := fun w hw h1 => hn (by
    rw [hN, connectedComponentIn_eq hw]
    exact (N64_5Fin.strip_compl hF hp).subset_connectedComponentIn h1 hsub hp)
  have hNr : ∀ t : ℝ, F (realPt t) ∉ N := fun t hw => by
    obtain ⟨v, h4, h5⟩ := _root_.mem_closure_iff.1 (outside_near hF (fun e => hp (e ▸ mem_univ p)) t) N hNo hw
    exact hNU v h4 h5
  obtain ⟨G, hG, eG⟩ := (continuousOn_iff'.1 hF.1.1.2) N hNo
  have hGo : IsOpen (G ∩ half) := hG.inter N1_1.isOpen_half
  have hmem : ∀ w ∈ closure half, w ∈ G ↔ F w ∈ N := fun w hw => by
    constructor
    · intro h1; have : w ∈ G ∩ closure half := ⟨h1, hw⟩; rw [← eG] at this; exact this.1
    · intro h1; have : w ∈ F ⁻¹' N ∩ closure half := ⟨h1, hw⟩; rw [eG] at this; exact this.1
  have hNp : F pole ∉ N := fun hw => by
    have h1 : pole ∈ G := (hmem pole N17_2Chart.pole_mem).2 hw
    have h2 : Tendsto realPt atTop (𝓝 pole) := N1_1.tendsto_pole_of_norm (g := fun t : ℝ => (t : ℂ)) (by
      simpa using tendsto_abs_atTop_atTop)
    obtain ⟨t, ht⟩ := (h2.eventually (hG.mem_nhds h1)).exists
    exact hNr t ((hmem _ (real_cl t)).1 ht)
  have hNU' : N ⊆ U := fun w hw => by
    have h1 : w ∈ closure U := not_not.1 (hNU w hw)
    by_contra h2
    have h3 : w ∈ frontier U := by rw [hUo.frontier_eq]; exact ⟨h1, h2⟩
    rw [hcU.1] at h3
    obtain ⟨b, hb, rfl⟩ := h3
    rcases N17_2Far.frontier_half_cases hb with rfl | ⟨t, rfl⟩
    · exact hNp hw
    · exact hNr t hw
  have hall : Kᶜ ⊆ G ∩ half := by
    refine N14_1.subset_of_frontier hc hGo (fun w hw h1 => ?_) ?_
    · have hwh : w ∈ closure half := closure_mono inter_subset_right (frontier_subset_closure h1)
      have hFw : F w ∉ F '' K := fun ⟨k, hk, e⟩ => hw (hF.2 (hKh hk) hwh e ▸ hk)
      have hclN : F w ∈ closure N := by
        have h2 : ContinuousWithinAt F (G ∩ half) w := (hF.1.1.2 w hwh).mono (inter_subset_right.trans subset_closure)
        exact closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact (hmem v (subset_closure hv.2)).1 hv.1) (h2.mem_closure_image (frontier_subset_closure h1))
      have hFN : F w ∈ N := by
        obtain ⟨v, h3, h4⟩ := _root_.mem_closure_iff.1 hclN _ (N47_2Fin.isOpen_comp hFK.isOpen_compl (F w)) (mem_connectedComponentIn hFw)
        rw [hN, connectedComponentIn_eq h4, ← connectedComponentIn_eq h3]
        exact mem_connectedComponentIn hFw
      have hwh' : w ∈ half := by
        have h3 := hNU' hFN
        rw [hcU.2.2] at h3
        obtain ⟨v, hv, e⟩ := h3
        exact hF.2 (subset_closure hv) hwh e ▸ hv
      rw [hGo.frontier_eq] at h1
      exact h1.2 ⟨(hmem w hwh).2 hFN, hwh'⟩
    · have h3 := hNU' hzN
      rw [hcU.2.2] at h3
      obtain ⟨v, hv, rfl⟩ := h3
      exact ⟨v, fun h4 => hz ⟨v, h4, rfl⟩, (hmem v (subset_closure hv)).2 hzN, hv⟩
  have h1 := hall (show north (-1) ∈ Kᶜ from fun h1 => N57_2Fin.south_out (hKh h1))
  exact N57_2Fin.south_out (subset_closure h1.2)

end IGBlueprint.Lib.N47_4Fin
