import IGBlueprint.Lib.N14_1FinTrcFwdClt
import IGBlueprint.Lib.N14_1FinTrcRomCir
import IGBlueprint.Lib.N14_1FinTrcFwdDom
import IGBlueprint.Lib.N10_8FinStp
import IGBlueprint.Lib.N10_8FinSep
import IGBlueprint.Lib.N10_8FinSym
import IGBlueprint.Lib.N10_7FinMod

/-!
# The high part behind a low route splits into two regions

`Φ` is a chart, `K` a connected set in the closed half plane from `0` to far away, on which `Φ` is low.
* `cross`: a closed connected set with points of both real rays meets `K`.
* `split`: the part where `Φ` is high is the union of two relatively open sets, each of which meets only one of the real rays (`Reg`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N10_7Fin (Zp Reg lowC mem_lowC)

attribute [-instance] curveTopology

variable {Φ : SphereMap} {K : Set Sph} {j : Side} {β β' : ℝ}

/-- A low route in the chart `Φ`. -/
structure Low (Φ : SphereMap) (β : ℝ) (K : Set Sph) : Prop where
  conn : IsPreconnected K
  sub : K ⊆ closure half
  zero : pt 0 ∈ K
  inf : pole ∉ K
  far : ∀ R : ℝ, ∃ z : ℂ, pt z ∈ K ∧ R < ‖z‖
  low : ∀ p ∈ K, ¬ high β (Φ p)

theorem cross (hK : Low Φ β K) {J : Set Sph} (hJ : IsClosed J) (hJc : IsPreconnected J) (hJh : J ⊆ closure half) (hJp : pole ∉ J)
    {x x' : ℝ} (hx : x ∈ j.ray) (hx' : x' ∈ j.opp.ray) (h : realPt x ∈ J) (h' : realPt x' ∈ J) : (K ∩ J).Nonempty := by
  have hr : ∀ {A : Set Sph}, pole ∉ A → A ⊆ range pt := fun {A} hA p hp => by
    induction p using OnePoint.rec with
    | infty => exact absurd hp hA
    | coe z => exact ⟨z, rfl⟩
  have hc : ∀ {A : Set Sph}, pole ∉ A → IsPreconnected A → IsPreconnected (pt ⁻¹' A) := fun {A} h1 h2 =>
    h2.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenMap_coe (hr h1)
  have hJk : IsCompact (pt ⁻¹' J) := by
    have h1 : pt '' (pt ⁻¹' J) = J := image_preimage_eq_of_subset (hr hJp)
    refine (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff).2 ?_
    show IsCompact (pt '' (pt ⁻¹' J))
    rw [h1]; exact hJ.isCompact
  obtain ⟨R, hR⟩ := hJk.isBounded.exists_norm_le
  obtain ⟨b, hb, hbR⟩ := hK.far R
  have key : ∀ {xL xR : ℝ}, xL < 0 → 0 < xR → realPt xL ∈ J → realPt xR ∈ J → (K ∩ J).Nonempty := fun h1 h2 h3 h4 => by
    obtain ⟨z, hz, hz'⟩ := N10_8Fin.cross_far hJk (hc hJp hJc) (fun z hz => N6_3Fin.closure_half_coe (hJh hz)) h1 h2 h3 h4 (hc hK.inf hK.conn)
      (fun z hz => N6_3Fin.closure_half_coe (hK.sub hz)) hK.zero hb fun z hz => (hR z hz).trans_lt hbR
    exact ⟨_, hz, hz'⟩
  cases j <;> simp only [Side.ray, Side.sign, Side.opp, mem_ofPred_eq] at hx hx'
  · exact key (by linarith) (by linarith) h h'
  · exact key (by linarith) (by linarith) h' h

/-- The high part. -/
def Hi (Φ : SphereMap) (β : ℝ) : Set Sph := {p ∈ closure half | high β (Φ p)}

theorem high_mono {p : Sph} (h : β ≤ β') (hp : high β' p) : high β p := hp.imp id fun h1 => ⟨h1.1, h.trans_lt h1.2⟩

theorem high_of {p : Sph} (h : β < β') (hp : ¬ low β' p) : high β p := by
  by_cases h1 : p = pole
  · exact .inl h1
  · exact .inr ⟨fun e => hp (.inl e), h.trans_le (not_lt.1 fun h2 => hp (.inr ⟨h1, h2⟩))⟩

/-- Near a point of the high part, the high part contains a connected neighbourhood in the closed half plane. -/
theorem Hi.near (hΦ : ContinuousOn Φ (closure half)) (hp : ¬ high β (Φ pole)) {p : Sph} (h : p ∈ Hi Φ β) :
    ∃ O : Set Sph, IsOpen O ∧ p ∈ O ∧ O ∩ closure half ⊆ Hi Φ β ∧ IsPreconnected (O ∩ closure half) := by
  obtain ⟨V, hV, hVe⟩ := (continuousOn_iff'.1 hΦ) _ (N14_1.isOpen_high β)
  have hpV : p ∈ V := (hVe ▸ ⟨h.2, h.1⟩ : p ∈ V ∩ closure half).1
  induction p using OnePoint.rec with
  | infty => exact absurd h.2 hp
  | coe z =>
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 (hV.preimage OnePoint.continuous_coe) z hpV
    have e : pt '' ball z ε ∩ closure half = pt '' (ball z ε ∩ {w : ℂ | 0 ≤ w.im}) := by
      ext q
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, h2⟩; exact ⟨w, ⟨hw, N6_3Fin.closure_half_coe h2⟩, rfl⟩
      · rintro ⟨w, ⟨hw, h2⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, N1_1.pt_mem_cl h2⟩
    refine ⟨pt '' ball z ε, OnePoint.isOpenMap_coe _ isOpen_ball, ⟨z, mem_ball_self hε, rfl⟩, ?_, ?_⟩
    · rintro q ⟨⟨w, hw, rfl⟩, h2⟩
      exact ⟨h2, (hVe ▸ ⟨hεV hw, h2⟩ : pt w ∈ Φ ⁻¹' {p | high β p} ∩ closure half).1⟩
    · rw [e]
      exact ((convex_ball z ε).inter (convex_halfSpace_im_ge 0)).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

/-- The part of the high part whose components meet the ray of the side `j`. -/
def Wing (Φ : SphereMap) (β : ℝ) (j : Side) : Set Sph := {p ∈ Hi Φ β | (connectedComponentIn (Hi Φ β) p ∩ j.physicalRay).Nonempty}

theorem ray_cl {j : Side} {p : Sph} (h : p ∈ j.physicalRay) : p ∈ closure half := by
  obtain ⟨x, -, rfl⟩ := h; exact N2_9.realPt_mem_closure_half x

theorem reg_of {W : Set Sph} {s : Side} {β₁ : ℝ} (hΦ : ContinuousOn Φ (closure half)) (hW : W ⊆ Hi Φ β') (h0 : ¬ high β' (Φ (pt 0))) (hp : ¬ high β' (Φ pole))
    (hc : ∀ O : Set Sph, IsPreconnected (O ∩ closure half) → O ∩ closure half ⊆ Hi Φ β' → ∀ p ∈ O ∩ closure half, ∀ q ∈ O ∩ closure half, p ∈ W → q ∈ W)
    (hs : Disjoint W s.physicalRay) (hβ : β' < β₁) : Reg (exchange ∘ Φ) s W (Real.exp (-β₁)) where
  isOpen := by
    choose! O h1 h2 h3 h4 using fun p (h : p ∈ W) => Hi.near hΦ hp (hW h)
    refine ⟨⋃ p ∈ W, O p, isOpen_biUnion fun p hp => h1 p hp, ?_⟩
    ext q
    constructor
    · exact fun hq => ⟨mem_biUnion hq (h2 q hq), (hW hq).1⟩
    · rintro ⟨h5, h6⟩
      obtain ⟨p, hp, h7⟩ := mem_iUnion₂.1 h5
      exact hc _ (h4 p hp) (h3 p hp) p ⟨h2 p hp, (hW hp).1⟩ q ⟨h7, h6⟩ hp
  zero := fun h => h0 (hW h).2
  pole := fun h => hp (hW h).2
  high := fun p h1 h2 h3 => by
    have h4 : ¬ high β' (Φ p) := fun h5 => by
      have hH : p ∈ Hi Φ β' := ⟨h1, h5⟩
      rcases h3 with h3 | h3
      · obtain ⟨O, o1, o2, o3, o4⟩ := Hi.near hΦ hp hH
        obtain ⟨q, hq, hqW⟩ := mem_closure_iff.1 h2 O o1 o2
        exact h3 (hc O o4 o3 q ⟨hq, (hW hqW).1⟩ p ⟨o2, h1⟩ hqW)
      · by_cases hpW : p ∈ W
        · exact disjoint_left.1 hs hpW h3
        · obtain ⟨O, o1, o2, o3, o4⟩ := Hi.near hΦ hp hH
          obtain ⟨q, hq, hqW⟩ := mem_closure_iff.1 h2 O o1 o2
          exact hpW (hc O o4 o3 q ⟨hq, (hW hqW).1⟩ p ⟨o2, h1⟩ hqW)
    refine N10_7Fin.exchange_notMem (Real.exp_pos _).le ?_ (N10_8Fin.not_high.1 h4)
    rw [← Real.exp_add]; exact Real.exp_lt_one_iff.2 (by linarith)

/-- **The two regions.** -/
theorem split (hΦ : ContinuousOn Φ (closure half)) (hK : Low Φ β K) (hβ : β < β') {β₁ : ℝ} (hβ' : β' < β₁) (hp' : ¬ high β (Φ pole)) (j : Side) :
    Reg (exchange ∘ Φ) j.opp (Wing Φ β' j) (Real.exp (-β₁)) ∧ Reg (exchange ∘ Φ) j (Hi Φ β' \ Wing Φ β' j) (Real.exp (-β₁)) := by
  have h0 : ¬ high β' (Φ (pt 0)) := fun h => hK.low _ hK.zero (high_mono hβ.le h)
  have hp : ¬ high β' (Φ pole) := fun h => hp' (high_mono hβ.le h)
  have same : ∀ O : Set Sph, IsPreconnected (O ∩ closure half) → O ∩ closure half ⊆ Hi Φ β' → ∀ p ∈ O ∩ closure half, ∀ q ∈ O ∩ closure half,
      connectedComponentIn (Hi Φ β') p = connectedComponentIn (Hi Φ β') q := fun O h1 h2 p hp q hq =>
    connectedComponentIn_eq ((h1.subset_connectedComponentIn hp h2) hq)
  constructor
  · refine reg_of hΦ (fun p h => h.1) h0 hp (fun O h1 h2 p hp q hq h3 => ⟨h2 hq, by rw [← same O h1 h2 p hp q hq]; exact h3.2⟩) (disjoint_left.2 ?_) hβ'
    rintro p ⟨h1, q, h2, h3⟩ h4
    set C := connectedComponentIn (Hi Φ β') p with hC
    have hCs : C ⊆ Hi Φ β' := connectedComponentIn_subset _ _
    have hCh : closure C ⊆ closure half := closure_minimal (fun z hz => (hCs hz).1) isClosed_closure
    have hcl : ∀ r ∈ closure C, high β (Φ r) := fun r hr => by
      have h8 : IsClosed (closure half ∩ Φ ⁻¹' {z | low β' z}ᶜ) := hΦ.preimage_isClosed_of_isClosed isClosed_closure (N14_1.isOpen_low β').isClosed_compl
      exact high_of hβ (closure_minimal (show C ⊆ closure half ∩ Φ ⁻¹' {z | low β' z}ᶜ from fun z hz => ⟨(hCs hz).1, fun h => N10_8Fin.high_not_low (hCs hz).2 h⟩) h8 hr).2
    obtain ⟨x, hx, rfl⟩ := h3
    obtain ⟨x', hx', rfl⟩ := h4
    obtain ⟨r, hr, hr'⟩ := cross hK isClosed_closure isPreconnected_connectedComponentIn.closure hCh (fun h => hp' (hcl _ h)) hx hx'
      (subset_closure h2) (subset_closure (mem_connectedComponentIn h1))
    exact hK.low r hr (hcl r hr')
  · refine reg_of hΦ (fun p h => h.1) h0 hp (fun O h1 h2 p hp q hq h3 => ⟨h2 hq, fun h4 => h3.2 ⟨h3.1, by rw [same O h1 h2 p hp q hq]; exact h4.2⟩⟩)
      (disjoint_left.2 ?_) hβ'
    rintro p ⟨h1, h2⟩ h3
    exact h2 ⟨h1, p, mem_connectedComponentIn h1, h3⟩

end IGBlueprint.Lib.N14_1FinTrcFwd
