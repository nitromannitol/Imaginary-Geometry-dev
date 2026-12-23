import IGBlueprint.Lib.S2_N11_4FreeModel
import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.N14_1FinTrcInnDom
import IGBlueprint.Lib.N11_3FinGeo

/-!
# Node 11.4, the alternative domain: the window, the shore, and images of the box

The far side of a window is the image of a closed disc, hence closed, connected and locally connected.
Along the part of the line inside the window every closed set off it leaves one connected collar.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4FrD

open IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N14_1FinTrcInn

/-- The image of a compact convex plane set in the sphere is locally connected. -/
theorem locConn_convex_image {g : ℂ → Sph} {A : Set ℂ} (hA : Convex ℝ A) (hc : IsCompact A)
    (hg : ContinuousOn g A) : SphereRiemann.LocConn (g '' A) := by
  have : LocallyPathConnectedSpace A := hA.locallyPathConnectedSpace
  have : CompactSpace A := isCompact_iff_compactSpace.1 hc
  let h : A → g '' A := fun t => ⟨g t, mem_image_of_mem g t.2⟩
  have hc : Continuous h := Continuous.subtype_mk
    (hg.comp_continuous continuous_subtype_val Subtype.prop) _
  have hs : Function.Surjective h := by
    rintro ⟨_, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  have hq : IsQuotientMap h := IsClosedMap.isQuotientMap hc.isClosedMap hc hs
  have := hq.locallyPathConnectedSpace
  exact @SphereRiemann.locConn_of_locallyConnectedSpace _ _ (g '' A) inferInstance

/-- The far side of a window is the image of a closed disc. -/
theorem far_image (e : End) (D : ℝ) : ∃ g : ℂ → Sph, Continuous g ∧
    (e.near (-D))ᶜ = g '' closedBall (0 : ℂ) (Real.exp (-D)) := by
  refine ⟨fun z => e.turn (exchange (pt z)), (turnHomeo e).continuous.comp
    (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe), ?_⟩
  have hR : (0 : ℝ) < Real.exp D := Real.exp_pos D
  have ex0 : exchange (pt 0) = pole := by
    show dilation (-1) (invert (pt 0)) = pole
    rw [show invert (pt 0) = pole from ite_eq_left rfl]
    rfl
  have key : (pt '' ball (0 : ℂ) (Real.exp D))ᶜ = (fun z => exchange (pt z)) '' closedBall (0 : ℂ) (Real.exp (-D)) := by
    ext p
    constructor
    · intro hp
      induction p using OnePoint.rec with
      | infty => exact ⟨0, mem_closedBall_self (Real.exp_pos _).le, ex0⟩
      | coe z =>
        have hz : Real.exp D ≤ ‖z‖ := by
          by_contra h
          exact hp ⟨z, mem_ball_zero_iff.2 (not_le.1 h), rfl⟩
        have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans_le hz)
        refine ⟨-z⁻¹, mem_closedBall_zero_iff.2 ?_, ?_⟩
        · rw [norm_neg, norm_inv, Real.exp_neg]
          exact inv_anti₀ hR hz
        · show exchange (pt (-z⁻¹)) = pt z
          rw [exchange_pt (neg_ne_zero.2 (inv_ne_zero hz0))]
          simp
    · rintro ⟨z, hz, rfl⟩ ⟨w, hw, e1⟩
      have hz := mem_closedBall_zero_iff.1 hz
      have hw := mem_ball_zero_iff.1 hw
      by_cases hz0 : z = 0
      · subst hz0
        exact OnePoint.coe_ne_infty w (e1.trans ex0)
      · have e2 : pt w = pt (-z⁻¹) := e1.trans (exchange_pt hz0)
        rw [OnePoint.coe_injective e2, norm_neg, norm_inv] at hw
        have := inv_anti₀ (norm_pos_iff.2 hz0) hz
        rw [← Real.exp_neg, neg_neg] at this
        exact absurd hw (not_lt.2 this)
  rw [near_eq_preimage, neg_neg, ← preimage_compl, key]
  ext p
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨z, hz, ((turnHomeo e).symm_apply_eq.2 h)⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨z, hz, ((turnHomeo e).symm_apply_eq.1 h)⟩

theorem far_closed (e : End) (D : ℝ) : IsClosed (e.near (-D))ᶜ := (isOpen_near e _).isClosed_compl

theorem far_conn (e : End) (D : ℝ) : IsConnected (e.near (-D))ᶜ := by
  obtain ⟨g, hg, h⟩ := far_image e D
  rw [h]
  exact ⟨⟨_, 0, mem_closedBall_self (Real.exp_pos _).le, rfl⟩,
    (convex_closedBall _ _).isPreconnected.image _ hg.continuousOn⟩

theorem far_loc (e : End) (D : ℝ) : SphereRiemann.LocConn (e.near (-D))ᶜ := by
  obtain ⟨g, hg, h⟩ := far_image e D
  rw [h]
  exact locConn_convex_image (convex_closedBall _ _) (isCompact_closedBall _ _) hg.continuousOn

/-- **The collar of the line**, in the plane. -/
theorem collar_plane {R : ℝ} (hR : 0 < R) {K : Set ℂ} (hK : IsClosed K) (hne : K.Nonempty)
    (hoff : ∀ x : ℝ, |x| < R → (x : ℂ) ∉ K) : ∃ C : Set ℂ, IsPreconnected C ∧ C.Nonempty ∧ C ⊆ {z | 0 < z.im} ∧
      Disjoint C K ∧ ∀ x : ℝ, |x| < R → ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 < z.im → z ∈ C := by
  set h : ℝ → ℝ := fun x => infDist (x : ℂ) K with hh
  have hhc : Continuous h := (continuous_infDist_pt K).comp continuous_ofReal
  have hpos : ∀ x : ℝ, |x| < R → 0 < h x := fun x hx => (hK.notMem_iff_infDist_pos hne).1 (hoff x hx)
  set G : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + ((p.2 * h p.1 : ℝ) : ℂ) * I with hG
  have hGc : Continuous G := by
    have := hhc.comp (continuous_fst (X := ℝ) (Y := ℝ))
    simp only [hG]
    fun_prop
  have hre : ∀ p, (G p).re = p.1 := fun p => by simp [hG]
  have him : ∀ p, (G p).im = p.2 * h p.1 := fun p => by simp [hG]
  refine ⟨G '' (Ioo (-R) R ×ˢ Ioo 0 1), ((isPreconnected_Ioo).prod isPreconnected_Ioo).image _ hGc.continuousOn,
    ⟨_, mem_image_of_mem G (show ((0 : ℝ), (1 / 2 : ℝ)) ∈ Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1 from
      ⟨⟨by simpa using hR, hR⟩, by norm_num⟩)⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    show 0 < (G p).im
    rw [him]
    exact mul_pos hp.2.1 (hpos _ (abs_lt.2 hp.1))
  · rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hk
    have h1 := hpos _ (abs_lt.2 hp.1)
    have h2 : h p.1 ≤ dist (p.1 : ℂ) (G p) := infDist_le_dist_of_mem hk
    have h3 : dist (p.1 : ℂ) (G p) = p.2 * h p.1 := by
      rw [dist_comm, dist_eq_norm]
      simp only [hG, add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos hp.2.1, abs_of_pos h1]
    nlinarith [hp.2.2]
  · intro x hx
    have e1 : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), |z.re| < R :=
      (continuous_abs.comp continuous_re).continuousAt.eventually_lt continuousAt_const (by simpa using hx)
    have e2 : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), z.im < h z.re :=
      continuous_im.continuousAt.eventually_lt (hhc.comp continuous_re).continuousAt (by simpa using hpos x hx)
    filter_upwards [e1, e2] with z h1 h2 h3
    have h4 := hpos _ h1
    refine ⟨(z.re, z.im / h z.re), ⟨abs_lt.1 h1, div_pos h3 h4, (div_lt_one h4).2 h2⟩, ?_⟩
    apply Complex.ext
    · rw [hre]
    · rw [him]; exact div_mul_cancel₀ _ h4.ne'

theorem half_eq (z : ℂ) : pt z ∈ half ↔ 0 < z.im := by
  constructor
  · rintro ⟨w, hw, e⟩
    rw [← OnePoint.coe_injective e]; exact hw
  · exact fun h => ⟨z, h, rfl⟩

/-- **The collar of the line** inside a window, off a closed set which holds the far side. -/
theorem collar (e : End) (D : ℝ) {K : Set Sph} (hK : IsClosed K) (hfar : (e.near (-D))ᶜ ⊆ K)
    (hlow : K ∩ halfᶜ ⊆ (e.near (-D))ᶜ) : ∃ C : Set Sph, IsPreconnected C ∧ C.Nonempty ∧ C ⊆ (halfᶜ ∪ K)ᶜ ∧
      ∀ p ∈ halfᶜ, p ∈ e.near (-D) → ∀ᶠ q in 𝓝 p, q ∈ half → q ∈ C := by
  set T := turnHomeo e with hT
  have hTh : ∀ p : Sph, T p ∈ half ↔ p ∈ half := fun p => turn_mem_half e p
  have hTT : ∀ p : Sph, T (T p) = p := fun p => T.symm_apply_apply p
  have hnear : ∀ z : ℂ, T (pt z) ∈ e.near (-D) ↔ z ∈ ball (0 : ℂ) (Real.exp D) := by
    intro z
    rw [near_eq_preimage, neg_neg]
    show T (T (pt z)) ∈ pt '' ball (0 : ℂ) (Real.exp D) ↔ _
    rw [hTT]
    exact ⟨fun ⟨w, hw, h⟩ => OnePoint.coe_injective h ▸ hw, fun h => ⟨z, h, rfl⟩⟩
  have hc : Continuous fun z : ℂ => T (pt z) := T.continuous.comp OnePoint.continuous_coe
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := collar_plane (Real.exp_pos D) (hK.preimage hc)
    ⟨((Real.exp D : ℝ) : ℂ), hfar fun h => by
      have := mem_ball_zero_iff.1 ((hnear _).1 h)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos D)] at this
      exact lt_irrefl _ this⟩ (fun x hx hk => hlow ⟨hk, fun h => by
        have := (half_eq _).1 ((hTh _).1 h)
        simp at this⟩ ((hnear _).2 (mem_ball_zero_iff.2 (by rwa [Complex.norm_real, Real.norm_eq_abs]))))
  refine ⟨(fun z : ℂ => T (pt z)) '' C, c1.image _ hc.continuousOn, c2.image _, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ (h | h)
    · exact h ((hTh _).2 ((half_eq z).2 (c3 hz)))
    · exact disjoint_left.1 c4 hz h
  · intro p hp hpn
    have hp2 := hpn
    rw [near_eq_preimage, neg_neg] at hp2
    obtain ⟨z, hz, hzp⟩ := hp2
    have hzp : T (pt z) = p := by rw [show pt z = T p from hzp, hTT]
    have hz0 : z.im ≤ 0 := by
      by_contra h
      exact hp (hzp ▸ (hTh _).2 ((half_eq z).2 (not_le.1 h)))
    have key : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im → w ∈ C := by
      rcases hz0.lt_or_eq with h | h
      · filter_upwards [continuous_im.continuousAt.eventually_lt continuousAt_const h] with w h1 h2
        exact absurd h1 (not_lt.2 h2.le)
      · have ez : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
        rw [ez] at hz ⊢
        exact c5 _ (by simpa using mem_ball_zero_iff.1 hz)
    have hm : map (fun w : ℂ => T (pt w)) (𝓝 z) = 𝓝 p := by
      rw [← hzp, show (fun w : ℂ => T (pt w)) = T ∘ pt from rfl, ← Filter.map_map]
      rw [show map pt (𝓝 z) = 𝓝 (pt z) from OnePoint.isOpenEmbedding_coe.map_nhds_eq z, T.map_nhds_eq]
    rw [← hm, eventually_map]
    filter_upwards [key] with w hw hq
    exact mem_image_of_mem _ (hw ((half_eq w).1 ((hTh _).1 hq)))

/-- **Along the shore.** A connected set off the cut and above the line, which meets the domain or the line,
has its part in the half plane in the domain. -/
theorem along {K U T : Set Sph} (hKc : IsClosed (halfᶜ ∪ K)) (hU : IsComp (halfᶜ ∪ K)ᶜ U)
    (hsh : ∀ p ∈ halfᶜ, p ∉ K → ∀ᶠ q in 𝓝 p, q ∈ half → q ∈ U)
    (hT : IsPreconnected T) (hTK : Disjoint T K) (hm : (T ∩ (halfᶜ ∪ U)).Nonempty) : T ∩ half ⊆ U := by
  obtain ⟨z, hz, rfl⟩ := hU
  have hA : IsOpen (halfᶜ ∪ K)ᶜ := hKc.isOpen_compl
  set A : Set Sph := (halfᶜ ∪ K)ᶜ with hAd
  set U := connectedComponentIn A z with hUd
  have hUo : IsOpen U := hA.connectedComponentIn
  set O : Set Sph := interior (halfᶜ ∪ U) with hO
  set V : Set Sph := ⋃ y ∈ A \ U, connectedComponentIn A y with hV
  have hVo : IsOpen V := isOpen_biUnion fun y _ => hA.connectedComponentIn
  have hVU : Disjoint V U := by
    rw [disjoint_left]
    intro q hq hqU
    obtain ⟨y, hy, hqy⟩ := mem_iUnion₂.1 hq
    have h1 := connectedComponentIn_eq hqy
    have h2 := connectedComponentIn_eq hqU
    exact hy.2 (hUd ▸ h2 ▸ h1 ▸ mem_connectedComponentIn hy.1)
  have hVA : V ⊆ A := iUnion₂_subset fun y _ => connectedComponentIn_subset _ _
  have hUO : U ⊆ O := interior_maximal subset_union_right hUo
  have hcov : T ⊆ O ∪ V := by
    intro p hp
    have hpK : p ∉ K := disjoint_left.1 hTK hp
    by_cases h : p ∈ half
    · have hpA : p ∈ A := by rintro (k | k); exacts [k h, hpK k]
      by_cases hpU : p ∈ U
      · exact Or.inl (hUO hpU)
      · exact Or.inr (mem_iUnion₂.2 ⟨p, ⟨hpA, hpU⟩, mem_connectedComponentIn hpA⟩)
    · refine Or.inl (mem_interior_iff_mem_nhds.2 ?_)
      filter_upwards [hsh p h hpK] with q hq
      by_cases k : q ∈ half
      exacts [Or.inr (hq k), Or.inl k]
  have hOV : ∀ q ∈ O, q ∉ V := by
    intro q hq hqV
    rcases interior_subset hq with k | k
    · exact hVA hqV (Or.inl k)
    · exact disjoint_left.1 hVU hqV k
  have hsub : T ⊆ O := by
    refine hT.subset_left_of_subset_union isOpen_interior hVo (disjoint_left.2 hOV) hcov ?_
    obtain ⟨p, hp, h⟩ := hm
    refine ⟨p, hp, ?_⟩
    rcases hcov hp with k | k
    · exact k
    · rcases h with h | h
      · exact absurd (Or.inl h) (hVA k)
      · exact hUO h
  rintro p ⟨hp, hph⟩
  rcases interior_subset (hsub hp) with k | k
  exacts [absurd hph k, k]

/-! ### Images of parts of a box -/

section Box

variable {B : EndBox} (hB : B.valid)
include hB

theorem box_isOpen {O : Set ℂ} (hO : IsOpen O) (h : O ⊆ ins) : IsOpen (B.F '' O) := by
  have h1 : B.F '' O = B.F '' ins \ B.F '' (EndBox.frame \ O) := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_image_of_mem _ (h hz), ?_⟩
      rintro ⟨w, hw, e⟩
      exact hw.2 (hB.2.1 hw.1 (ins_sub (h hz)) e ▸ hz)
    · rintro ⟨⟨z, hz, rfl⟩, hn⟩
      by_contra k
      exact hn ⟨z, ⟨ins_sub hz, fun hzO => k (mem_image_of_mem _ hzO)⟩, rfl⟩
  rw [h1]
  exact (box_open hB).sdiff (((N11_3Fin.frame_compact.diff hO).image_of_continuousOn
    (hB.1.mono sdiff_subset)).isClosed)

theorem box_compact {A : Set ℂ} (hA : IsClosed A) (h : A ⊆ EndBox.frame) : IsCompact (B.F '' A) :=
  (N11_3Fin.frame_compact.of_isClosed_subset hA h).image_of_continuousOn (hB.1.mono h)

theorem box_disj {A A' : Set ℂ} (h : A ⊆ EndBox.frame) (h' : A' ⊆ EndBox.frame) (hd : Disjoint A A') :
    Disjoint (B.F '' A) (B.F '' A') := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  exact disjoint_left.1 hd hz (hB.2.1 (h' hw) (h hz) e ▸ hw)

end Box

end Lib.N11_4FrD
end IGBlueprint
