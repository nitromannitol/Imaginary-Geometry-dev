import IGBlueprint.Lib.N12_1FinLc
import IGBlueprint.Lib.N9_3FinWalks
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.N7_3FinBuf

/-!
# Node 12.1: charts of regions behind chords which agree near the root

`Reg τ C G`: `G` is a chart of the region of the half-plane behind `C` next to the shore `τ`.
`Reg.lc`: if `Φ, Φ'` agree near the root up to a symmetric map and the images of `C, C'` agree near the
image of the root, then the charts `Φ ∘ G, Φ' ∘ G'` agree near the root up to a symmetric map. The
same at the pole follows from `Reg.exch`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht cht_exchange)
open IGBlueprint.Lib.N5_2Fin (Sym)
open IGBlueprint.Lib.N7_3Fin (Side1 Walk realPt_mem)

/-- A chart of the region behind `C` next to the shore `τ`. -/
structure Reg (τ : Side) (C : Set Sph) (G : SphereMap) : Prop where
  cht : Cht G
  zero : G (pt 0) = pt 0
  inf : G pole = pole
  clo : IsClosed C
  sub : C ⊆ closure half
  avoid : ∀ p ∈ half, G p ∉ C
  base : ∀ p ∈ τ.physicalRay, G p ∈ τ.physicalRay
  absorb : ∀ E ⊆ half, IsPreconnected E → Disjoint E C → (∃ q ∈ τ.physicalRay, q ∈ closure E) → E ⊆ G '' half

theorem side1_reg {s : Side} {A : Curve} {r : Pocket} (h : Side1 s A r) : Reg s.opp A.trace r.chart where
  cht := h.emb.cht
  zero := h.ends.1
  inf := h.ends.2
  clo := (N4_1.isCompact_trace A).isClosed
  sub := h.walk.sub
  avoid p hp hm := by
    have h1 : r.chart p ∈ onSphere r.dom := h.image ▸ ⟨p, hp, rfl⟩
    obtain ⟨z, hz, he⟩ := h1
    exact (h.dom_sub hz).2 (show pt z ∈ A.trace from he ▸ hm)
  base p hp := by
    have h1 := h.base
    rw [Pocket.base, bank, h.side] at h1
    exact h1 ▸ ⟨p, hp, rfl⟩
  absorb E hE hEc hd hq := by
    obtain ⟨q, ⟨v, hv, rfl⟩, hq⟩ := hq
    obtain ⟨ε, hε, h1⟩ := N9_3Fin.S1.near h (v := v) (N7_3Fin.mem_opp.1 ⟨v, hv, rfl⟩)
    obtain ⟨p, hp, hpE⟩ := mem_closure_iff_nhds.1 hq _ ((OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds
      (show realPt v ∈ pt '' ball (v : ℂ) ε from ⟨_, mem_ball_self hε, rfl⟩))
    obtain ⟨w, hw, rfl⟩ := hp
    have hwd : w ∈ points r.dom := h1 ⟨hw, mem_half.1 (hE hpE)⟩
    have hEr : pt '' (pt ⁻¹' E) = E := image_preimage_eq_of_subset fun x hx => by
      obtain ⟨z, -, rfl⟩ := hE hx; exact ⟨z, rfl⟩
    have hEc' : IsPreconnected (pt ⁻¹' E) := by
      rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image]
      exact hEr.symm ▸ hEc
    rw [h.image, onSphere, ← hEr]
    refine image_mono ?_
    obtain ⟨z, -, e⟩ := h.chord.2.2.2.1
    rw [e] at hwd ⊢
    rw [connectedComponentIn_eq hwd]
    exact hEc'.subset_connectedComponentIn hpE fun x hx =>
      ⟨mem_half.1 (hE hx), fun hm => disjoint_left.1 hd hx hm⟩

theorem ex_ex (x : Sph) : exchange (exchange x) = x := N3_2.exchange_exchange x

theorem ex_ray {s : Side} {p : Sph} (h : p ∈ s.physicalRay) : exchange p ∈ s.opp.physicalRay :=
  N7_3Fin.exchange_ray (by rwa [ex_ex])

/-- The same region seen from the pole. -/
theorem Reg.exch {τ : Side} {C : Set Sph} {G : SphereMap} (h : Reg τ C G) :
    Reg τ.opp (exchange '' C) (exchange ∘ G ∘ exchange) where
  cht := cht_exchange.comp (h.cht.comp cht_exchange)
  zero := by
    show exchange (G (exchange (pt 0))) = pt 0
    rw [N17_2Ends.exchange_pt_zero, h.inf, N17_2Ends.exchange_pole]
  inf := by
    show exchange (G (exchange pole)) = pole
    rw [N17_2Ends.exchange_pole, h.zero, N17_2Ends.exchange_pt_zero]
  clo := (h.clo.isCompact.image N17_2Rev.continuous_exchange).isClosed
  sub := by
    rintro _ ⟨p, hp, rfl⟩
    exact cht_exchange.maps (h.sub hp)
  avoid p hp hm := by
    obtain ⟨q, hq, he⟩ := hm
    have h1 : q = G (exchange p) := cht_exchange.inj (h.sub hq) (h.cht.maps (subset_closure (cht_exchange.up hp))) he
    exact h.avoid _ (cht_exchange.up hp) (h1 ▸ hq)
  base p hp := by
    have h1 := ex_ray hp
    rw [opp_opp] at h1
    exact ex_ray (h.base _ h1)
  absorb E hE hEc hd hq := by
    obtain ⟨q, hq, hqE⟩ := hq
    have h1 := h.absorb (exchange '' E) (by rintro _ ⟨p, hp, rfl⟩; exact cht_exchange.up (hE hp))
      (hEc.image _ N17_2Rev.continuous_exchange.continuousOn) (by
        refine disjoint_left.2 ?_
        rintro _ ⟨p, hp, rfl⟩ hC
        exact disjoint_left.1 hd hp ⟨_, hC, ex_ex p⟩)
      ⟨exchange q, by have := ex_ray hq; rwa [opp_opp] at this,
        image_closure_subset_closure_image N17_2Rev.continuous_exchange ⟨q, hqE, rfl⟩⟩
    intro p hp
    obtain ⟨x, hx, he⟩ := h1 ⟨p, hp, rfl⟩
    refine ⟨exchange x, cht_exchange.up hx, ?_⟩
    show exchange (G (exchange (exchange x))) = p
    rw [ex_ex, he, ex_ex]

theorem conv_half (ρ : ℝ) : IsPreconnected {z : ℂ | 0 < z.im ∧ ‖z‖ < ρ} := by
  have h : {z : ℂ | 0 < z.im ∧ ‖z‖ < ρ} = {z : ℂ | 0 < z.im} ∩ ball 0 ρ := by
    ext z; simp
  rw [h]
  exact ((convex_halfSpace_im_gt 0).inter (convex_ball 0 ρ)).isPreconnected

theorem reg_half {τ : Side} {Φ Φ' G G' : SphereMap} {C C' : Set Sph} (hΦ : Cht Φ) (hΦ' : Cht Φ') (hL : LC Φ Φ')
    (hG : Reg τ C G) (hG' : Reg τ C' G') (hn : Near (Φ (pt 0)) (Φ '' C) (Φ' '' C')) :
    ∃ ρ > 0, ∀ z : ℂ, 0 < z.im → ‖z‖ < ρ → (Φ ∘ G) (pt z) ∈ (Φ' ∘ G') '' half := by
  obtain ⟨R, Q, hQ, he⟩ := hL
  obtain ⟨r, hr, hrR, hC⟩ := lc_far hΦ hΦ' hQ he hG.sub hG'.sub hn
  have h1 : Tendsto (fun z : ℂ => G (pt z)) (𝓝[{z : ℂ | 0 ≤ z.im}] 0) (𝓝 (pt 0)) := by
    have := ((hG.cht.cont _ (mem_cl.2 le_rfl)).comp (OnePoint.continuous_coe.continuousWithinAt (x := (0 : ℂ)))
      fun z (hz : z ∈ {z : ℂ | 0 ≤ z.im}) => mem_cl.2 hz).tendsto
    have e : (G ∘ pt) 0 = pt 0 := hG.zero
    rwa [e] at this
  obtain ⟨ρ, hρ, h2⟩ := Metric.mem_nhdsWithin_iff.1 (h1.eventually
    ((OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds (show pt 0 ∈ pt '' ball (0 : ℂ) r from ⟨0, mem_ball_self hr, rfl⟩)))
  have key : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < ρ → ∃ w : ℂ, G (pt z) = pt w ∧ ‖w‖ < r ∧ 0 ≤ w.im := fun z hz hzr => by
    obtain ⟨w, hw, hwe⟩ := h2 ⟨mem_ball_zero_iff.2 hzr, hz⟩
    exact ⟨w, hwe.symm, mem_ball_zero_iff.1 hw, mem_cl.1 (show pt w ∈ _ from (show pt w = G (pt z) from hwe) ▸ hG.cht.maps (mem_cl.2 hz))⟩
  set h : ℂ → Sph := fun z => pt (Q (value (G (pt z)))) with hh
  have hcont : ContinuousOn h {z : ℂ | 0 ≤ z.im ∧ ‖z‖ < ρ} := by
    intro z hz
    obtain ⟨w, a1, a2, a3⟩ := key z hz.1 hz.2
    have b1 : ContinuousWithinAt (fun z : ℂ => G (pt z)) {z : ℂ | 0 ≤ z.im ∧ ‖z‖ < ρ} z :=
      (hG.cht.cont _ (mem_cl.2 hz.1)).comp OnePoint.continuous_coe.continuousWithinAt fun z hz => mem_cl.2 hz.1
    have b2 : ContinuousAt (fun p : Sph => pt (Q (value p))) (G (pt z)) := by
      rw [a1]
      have c1 : ContinuousAt Q w := (hQ.diff.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (a2.trans_le hrR)))).continuousAt
      exact OnePoint.continuous_coe.continuousAt.comp
        (ContinuousAt.comp (g := Q) (f := value) (x := pt w) c1 (N1_1.continuousAt_value w))
    exact ContinuousAt.comp_continuousWithinAt (g := fun p : Sph => pt (Q (value p))) (f := fun z : ℂ => G (pt z)) b2 b1
  set D : Set ℂ := {z : ℂ | 0 < z.im ∧ ‖z‖ < ρ} with hD
  have hDs : D ⊆ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ < ρ} := fun z hz => ⟨hz.1.le, hz.2⟩
  have hval : ∀ z : ℂ, 0 < z.im → ‖z‖ < ρ → ∃ w : ℂ, G (pt z) = pt w ∧ h z = pt (Q w) ∧ 0 < w.im ∧ ‖w‖ < r :=
    fun z hz hzr => by
      obtain ⟨w, a1, a2, a3⟩ := key z hz.le hzr
      refine ⟨w, a1, by simp only [hh, a1]; rfl, ?_, a2⟩
      exact mem_half.1 (a1 ▸ hG.cht.up (mem_half.2 hz))
  have hE : h '' D ⊆ G' '' half := by
    refine hG'.absorb _ ?_ ((conv_half ρ).image _ (hcont.mono hDs)) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, -, a2, a3, a4⟩ := hval z hz.1 hz.2
      rw [a2]
      exact mem_half.2 (hQ.up w (mem_ball_zero_iff.2 (a4.trans_le hrR)) a3)
    · refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ hm
      obtain ⟨w, a1, a2, a3, a4⟩ := hval z hz.1 hz.2
      rw [a2] at hm
      exact hG.avoid _ (mem_half.2 hz.1) (a1 ▸ (hC w a3.le a4).2 hm)
    · set x : ℝ := τ.sign * (ρ / 2) with hx
      have hxr : ‖(x : ℂ)‖ < ρ := by
        rw [Complex.norm_real, Real.norm_eq_abs, hx, sgn_abs, abs_of_pos (by positivity)]; linarith
      have hxray : realPt x ∈ τ.physicalRay := ⟨x, by
        show 0 < τ.sign * (τ.sign * (ρ / 2))
        rw [← mul_assoc]
        rcases sgn τ with h | h <;> rw [h] <;> linarith, rfl⟩
      obtain ⟨w, a1, a2, a3⟩ := key x (by simp) hxr
      obtain ⟨y, hy, hye⟩ := hG.base _ hxray
      have e1 : w = (y : ℂ) := pt_inj (a1.symm.trans hye.symm)
      subst e1
      have hyR : |y| < R := by simpa using a2.trans_le hrR
      have e2 : h x = realPt (Q y).re := by
        show pt (Q (value (G (pt x)))) = pt _
        rw [a1]
        exact congrArg pt (hQ.real_eq hyR)
      refine ⟨h x, ?_, ?_⟩
      · rw [e2]
        refine ⟨_, ?_, rfl⟩
        have hm := hQ.strictMono
        have h0 : |(0 : ℝ)| < R := by simpa using hQ.pos
        have e3 : (Q ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, hQ.zero]; rfl
        have hy' : 0 < τ.sign * y := hy
        show 0 < τ.sign * (Q y).re
        rcases sgn τ with h | h <;> rw [h] at hy' ⊢
        · have := hm h0 hyR (by linarith : (0 : ℝ) < y)
          simp only at this
          rw [e3] at this; linarith
        · have := hm hyR h0 (by linarith : y < (0 : ℝ))
          simp only at this
          rw [e3] at this; linarith
      · refine ((hcont x ⟨by simp, hxr⟩).mono hDs).mem_closure_image ?_
        have h3 := closure_ball_half (z := (x : ℂ)) (by simp) hxr
        rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
        exact h3
  refine ⟨ρ, hρ, fun z hz hzr => ?_⟩
  obtain ⟨w, a1, a2, a3, a4⟩ := hval z hz hzr
  obtain ⟨p, hp, hpe⟩ := hE ⟨z, ⟨hz, hzr⟩, rfl⟩
  refine ⟨p, hp, ?_⟩
  show Φ' (G' p) = Φ (G (pt z))
  rw [hpe, a2, a1, he w a3.le (a4.trans_le hrR)]

/-- **Regions behind chords which agree near the root.** -/
theorem Reg.lc {τ : Side} {Φ Φ' G G' : SphereMap} {C C' : Set Sph} (hΦ : Cht Φ) (hΦ' : Cht Φ') (hL : LC Φ Φ')
    (hG : Reg τ C G) (hG' : Reg τ C' G') (hn : Near (Φ (pt 0)) (Φ '' C) (Φ' '' C')) : LC (Φ ∘ G) (Φ' ∘ G') := by
  obtain ⟨ρ, h1, h2⟩ := reg_half hΦ hΦ' hL hG hG' hn
  obtain ⟨ρ', h1', h2'⟩ := reg_half hΦ' hΦ (hL.symm hΦ hΦ') hG' hG (hL.zero ▸ hn.symm)
  refine lc_of_regions (hΦ.comp hG.cht) (hΦ'.comp hG'.cht) ?_ (lt_min h1 h1')
    (fun z hz hzr => h2 z hz (hzr.trans_le (min_le_left _ _)))
    fun z hz hzr => h2' z hz (hzr.trans_le (min_le_right _ _))
  show Φ (G (pt 0)) = Φ' (G' (pt 0))
  rw [hG.zero, hG'.zero, hL.zero]

/-- Agreement at both ends. -/
def LC2 (f f' : SphereMap) : Prop := LC f f' ∧ LC (f ∘ exchange) (f' ∘ exchange)

theorem LC2.refl (f : SphereMap) : LC2 f f := ⟨LC.refl f, LC.refl _⟩

theorem ex_comp (f : SphereMap) : (f ∘ exchange) ∘ exchange = f := funext fun x => congrArg f (ex_ex x)

theorem LC2.exch {f f' : SphereMap} (h : LC2 f f') : LC2 (f ∘ exchange) (f' ∘ exchange) :=
  ⟨h.2, by rw [ex_comp, ex_comp]; exact h.1⟩

/-- **The step of the comparison of charts.** -/
theorem Reg.lc2 {τ : Side} {Φ Φ' G G' : SphereMap} {C C' : Set Sph} (hΦ : Cht Φ) (hΦ' : Cht Φ') (hL : LC2 Φ Φ')
    (hG : Reg τ C G) (hG' : Reg τ C' G') (hn : Near (Φ (pt 0)) (Φ '' C) (Φ' '' C'))
    (hn' : Near (Φ pole) (Φ '' C) (Φ' '' C')) : LC2 (Φ ∘ G) (Φ' ∘ G') := by
  refine ⟨Reg.lc hΦ hΦ' hL.1 hG hG' hn, ?_⟩
  have e : ∀ f G : SphereMap, (f ∘ exchange) ∘ (exchange ∘ G ∘ exchange) = (f ∘ G) ∘ exchange := fun f G =>
    funext fun x => congrArg f (ex_ex _)
  have e' : ∀ (f : SphereMap) (C : Set Sph), (f ∘ exchange) '' (exchange '' C) = f '' C := fun f C => by
    rw [← image_comp, ex_comp]
  have h := Reg.lc (hΦ.comp cht_exchange) (hΦ'.comp cht_exchange) hL.2 hG.exch hG'.exch (by
    rw [e', e']
    show Near (Φ (exchange (pt 0))) _ _
    rwa [N17_2Ends.exchange_pt_zero])
  rwa [e, e] at h

end IGBlueprint.Lib.N12_1Fin
