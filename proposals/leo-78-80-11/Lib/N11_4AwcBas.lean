import IGBlueprint.Lib.N11_4AwcDefs
import IGBlueprint.Lib.N11_4AvcBnk
import IGBlueprint.Lib.N11_4WlkRchShr
import IGBlueprint.Lib.N11_4ArwLft

/-!
# Node 11.4, `ChartStepC`: a chart of the domain of a key and its crosscuts

`Ctx`: a chart from the tip of the slit to the end. `cross_end`: an arc off the domain from the end to a point over the side `s` separates
what the chart sees before this point from the tip. `cross_tip`: the same for an arc from the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Awc

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N11_4FrC (line_cl line_off pole_off turn_ne line_turn turn_cl turn_holo on_line)
open IGBlueprint.Lib.N11_4Wlk.Rch (end_win low low_cont low_zero low_one low_inj low_im low_norm below_off ball_near line_pt)

variable {J : Junction} {S : Set Sph} {k : Key} {U : Set Sph} {f : SphereMap}

/-- A chart of the domain of a key, from the tip to the end. -/
structure Ctx (J : Junction) (S : Set Sph) (k : Key) (U : Set Sph) (f : SphereMap) : Prop where
  ok : Fit J
  slit : SlitA J k
  slitCl : k.2.trace ⊆ closure half
  apart : ApartA J k
  shore : ∀ t, shoreOf J k t ⊆ closure half
  dom : DomB J S k U
  chart : ChordChart f U k.2.start (J.e.turn (pt 0))

theorem trace_closed (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

theorem start_mem (c : Curve) : c.start ∈ c.trace := mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩

theorem start_half (hJ : Fit J) (hk : SlitA J k) : k.2.start ∈ half := by
  have hv : (J.box .free).F.box.valid := hJ.box.valid.1
  obtain ⟨z, hz, e⟩ := hk.start
  exact e ▸ hv.2.2 ⟨z, hz.1, rfl⟩

theorem end_slit (hk : SlitA J k) : J.e.turn (pt 0) ∉ k.2.trace := fun h =>
  disjoint_left.1 hk.low h (subset_closure (point_near J _))

theorem dom_sub (D : DomB J S k U) : U ⊆ (gcut J k)ᶜ := by
  obtain ⟨z, -, e⟩ := D.comp
  exact e ▸ connectedComponentIn_subset _ _

theorem dom_half (D : DomB J S k U) : U ⊆ half := fun _ hp => by_contra fun h => dom_sub D hp (low_gcut h)

theorem exists_chart (hJ : Fit J) (hk : SlitA J k) (hl : k.2.trace ⊆ closure half) (ha : ApartA J k)
    (hs : ∀ t, shoreOf J k t ⊆ closure half) (D : DomB J S k U) : ∃ f, Ctx J S k U f := by
  obtain ⟨C, -, hC, h1, h2, h3⟩ := D.join
  have hne : k.2.start ≠ J.e.turn (pt 0) := fun e => turn_ne J.e (e ▸ start_half hJ hk)
  obtain ⟨f, hf⟩ := N77_3Fin.exists_chordChart (isClosed_gcut J k).isCompact D.conn
    ⟨pole, low_gcut pole_off, pt 0, low_gcut (turn_ne .bottom), OnePoint.infty_ne_coe 0⟩ D.loc D.comp
    ⟨N11_4Avc.end_cl hC.2 h1 h2 hne h3, fun h => dom_sub D h (slit_gcut (start_mem _))⟩
    ⟨N11_4Avc.end_cl hC.2 h2 h1 hne.symm (by rwa [pair_comm]), fun h => turn_ne _ (dom_half D h)⟩ hne
  exact ⟨f, hJ, hk, hl, ha, hs, D, hf⟩

/-- The crosscut lemma on both sides of `0`. -/
theorem cross0 {ψ : SphereMap} {V : Region} (hψ : Extended ψ half V) (hV : pole ∉ V) {b u : ℝ}
    (hbu : (0 < b ∧ b < u) ∨ (u < b ∧ b < 0)) {τ : ℝ → ℂ} (hτ : ContinuousOn τ (Icc 0 1)) (hi : InjOn τ (Icc 0 1))
    (h0 : ψ (pt 0) = pt (τ 0)) (h1 : ψ (realPt u) = pt (τ 1)) (hoff : ∀ t ∈ Icc (0 : ℝ) 1, pt (τ t) ∉ V) {N : Set Sph}
    (hN : IsPreconnected N) (hNV : Disjoint N V) (hNτ : ∀ t ∈ Icc (0 : ℝ) 1, pt (τ t) ∉ N) (hb : ψ (realPt b) ∈ N) (hd : ψ pole ∈ N) :
    False := by
  have h0' : ψ (realPt 0) = pt (τ 0) := by rw [← h0]; simp [realPt]
  rcases hbu with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact N11_4Rch.crosscut hψ hV h2 h3 hτ hi h0' h1 hoff hN hNV hNτ hb hd
  · have m : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact N11_4Rch.crosscut (τ := fun t => τ (1 - t)) hψ hV h2 h3 (hτ.comp (by fun_prop) m)
      (fun s hs t ht e => by have := hi (m s hs) (m t ht) e; linarith) (by simpa using h1) (by simpa using h0')
      (fun t ht => hoff _ (m t ht)) hN hNV (fun t ht => hNτ _ (m t ht)) hb hd

theorem exch_side (s : Side) {y : ℝ} (hy : 0 < y) : exchange (realPt (-(s.sign * y)⁻¹)) = realPt (s.sign * y) := by
  have h : s.sign * y ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hy.ne'
  rw [N11_4Avc.exch_real (neg_ne_zero.2 (inv_ne_zero h))]
  simp

theorem inv_between (s : Side) {y y₁ : ℝ} (h0 : 0 < y) (h : y < y₁) :
    (0 < -(s.sign * y₁)⁻¹ ∧ -(s.sign * y₁)⁻¹ < -(s.sign * y)⁻¹) ∨ (-(s.sign * y)⁻¹ < -(s.sign * y₁)⁻¹ ∧ -(s.sign * y₁)⁻¹ < 0) := by
  have h1 := inv_strictAnti₀ h0 h
  have h2 : 0 < y₁⁻¹ := inv_pos.2 (h0.trans h)
  cases s
  · left
    simp only [Side.sign, neg_one_mul, inv_neg, neg_neg]
    exact ⟨h2, h1⟩
  · right
    simp only [Side.sign, one_mul]
    constructor <;> linarith

namespace Ctx

variable (X : Ctx J S k U f)
include X

theorem pole_U : pole ∉ U := fun h => pole_off (dom_half X.dom h)

theorem cont : ContinuousOn f (closure half) := X.chart.1.2

theorem tip_val : f (pt 0) = k.2.start := X.chart.2.1

theorem end_val : f pole = J.e.turn (pt 0) := X.chart.2.2

theorem im_in {u : Sph} (hu : u ∈ half) : f u ∈ U := X.chart.1.1.2.2.1.mapsTo hu

theorem im_out {u : Sph} (hu : u ∈ closure half) (hn : u ∉ half) : f u ∉ U := N77_3Fin.Sup.ext_out X.chart.1 hu hn

theorem im_clU {u : Sph} (hu : u ∈ closure half) : f u ∈ closure U := (N77_3Fin.closure_eq X.chart.1) ▸ mem_image_of_mem _ hu

theorem im_cl {u : Sph} (hu : u ∈ closure half) : f u ∈ closure half := closure_mono (dom_half X.dom) (X.im_clU hu)

theorem im_cut {u : Sph} (hu : u ∈ closure half) (hn : u ∉ half) : f u ∈ gcut J k :=
  N11_4Wlk.Rch.comp_cut X.dom.comp (X.im_clU hu) (X.im_out hu hn)

/-- In the window and off the slit every point is seen once. -/
theorem uniq {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half) (hw : f u ∈ Win J) (hk : f u ∉ k.2.trace) (e : f v = f u) :
    v = u := by
  by_cases h : f u ∈ U
  · have h1 : u ∈ half := by_contra fun q => X.im_out hu q h
    have h2 : v ∈ half := by_contra fun q => X.im_out hv q (e ▸ h)
    exact X.chart.1.1.2.2.1.injOn h2 h1 e
  · exact preimage_unique (isClosed_gcut J k) X.dom.comp X.chart.1 (N11_4Wlk.Rch.comp_cut X.dom.comp (X.im_clU hu) h)
      (X.dom.punct _ (X.im_clU hu) hw hk) hv hu e rfl

theorem uniq_tip {v : Sph} (hv : v ∈ closure half) (e : f v = k.2.start) : v = pt 0 :=
  preimage_unique (isClosed_gcut J k) X.dom.comp X.chart.1 (slit_gcut (start_mem _)) X.dom.tip hv zero_mem_closure_half e X.tip_val

/-- A point over a side, in the window and off the slit, is on the line or on a flank with a shield. -/
theorem line_im {y : ℝ} (hw : f (realPt y) ∈ Win J) (hk : f (realPt y) ∉ k.2.trace) :
    f (realPt y) ∉ half ∨ ∃ t, J.e.wallValue (J.p.wall t) ≠ 0 ∧ f (realPt y) ∈ shoreOf J k t := by
  rcases X.im_cut (line_cl y) (line_off y) with ((h | h) | h) | h
  · exact Or.inl h
  · exact absurd hw h
  · exact absurd h hk
  · obtain ⟨t, h⟩ := mem_iUnion.1 h
    by_cases ht : J.e.wallValue (J.p.wall t) = 0
    · rw [N11_4Wlk.Rch.shore_wall ht] at h
      exact Or.inl (N11_4Wlk.Rch.ray_off t h)
    · exact Or.inr ⟨t, ht, h⟩

theorem ne_end (y : ℝ) : f (realPt y) ≠ J.e.turn (pt 0) := fun h => by
  have h1 := X.uniq N4_5.pole_mem_closure_half (line_cl y) (by rw [X.end_val]; exact end_win J)
    (by rw [X.end_val]; exact end_slit X.slit) (h.trans X.end_val.symm)
  exact OnePoint.coe_ne_infty _ h1

/-- **An arc from the end** to a point over the side `s`. -/
theorem cross_end (s : Side) {y y₁ : ℝ} (hy : 0 < y) (h1 : y < y₁) {γ : ℝ → Sph} (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (g0 : γ 0 = J.e.turn (pt 0)) (g1 : γ 1 = f (realPt (s.sign * y))) (hw : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Win J)
    (hoff : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ U) {N : Set Sph} (hN : IsPreconnected N) (hNU : Disjoint N U)
    (hNγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ N) (hb : f (realPt (s.sign * y₁)) ∈ N) (hd : k.2.start ∈ N) : False := by
  have hψ := N77_3Fin.Sup.ext_post (N16_1Fin.mob_exchange.pre X.chart.1) (turnHomeo J.e) (turn_holo J.e)
  have hm : ∀ (A : Set Sph) (p : Sph), p ∈ turnHomeo J.e '' A ↔ J.e.turn p ∈ A := fun A p => by
    constructor
    · rintro ⟨q, hq, rfl⟩
      rwa [show J.e.turn (turnHomeo J.e q) = q from N11_4Avc.turn_turn _ _]
    · exact fun h => ⟨_, h, N11_4Avc.turn_turn _ _⟩
  have hfin : ∀ t ∈ Icc (0 : ℝ) 1, J.e.turn (γ t) ≠ pole := fun t ht e => by
    have h1 := hw t ht
    rw [← N11_4Avc.turn_turn J.e (γ t), e] at h1
    exact goal_out J.e _ h1
  have hτ : ∀ t ∈ Icc (0 : ℝ) 1, pt (value (J.e.turn (γ t))) = J.e.turn (γ t) := fun t ht => N17_2Chart.pt_value (hfin t ht)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs1 : ∀ z : ℝ, 0 < z → ((turnHomeo J.e) ∘ (f ∘ exchange)) (realPt (-(s.sign * z)⁻¹)) = J.e.turn (f (realPt (s.sign * z))) :=
    fun z hz => by
      show J.e.turn (f (exchange _)) = _
      rw [exch_side s hz]
  refine cross0 hψ (fun h => X.pole_U ?_) (inv_between s hy h1) (τ := fun t => value (J.e.turn (γ t))) ?_ ?_ ?_ ?_ (fun t ht h => ?_)
    (hN.image (turnHomeo J.e) (turnHomeo J.e).continuous.continuousOn) ((disjoint_image_iff (turnHomeo J.e).injective).2 hNU) (fun t ht h => ?_) ?_ ?_
  · exact absurd (dom_half X.dom ((hm _ _).1 h)) fun h' => pole_off ((turn_mem_half J.e _).1 h')
  · intro t ht
    refine ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hfin t ht)) ?_
    exact (turnHomeo J.e).continuous.continuousAt.comp_continuousWithinAt (hγ t ht)
  · intro a ha b hb e
    have h2 : J.e.turn (γ a) = J.e.turn (γ b) := by rw [← hτ a ha, ← hτ b hb, show value _ = value _ from e]
    exact hi ha hb ((turnHomeo J.e).injective h2)
  · show J.e.turn (f (exchange (pt 0))) = _
    rw [hτ 0 m0, N33_1Fin.exchange_zero, X.end_val, g0]
  · rw [hτ 1 m1, hs1 y hy, g1]
  · rw [hτ t ht, hm, N11_4Avc.turn_turn] at h
    exact hoff t ht h
  · rw [hτ t ht, hm, N11_4Avc.turn_turn] at h
    exact hNγ t ht h
  · rw [hs1 y₁ (hy.trans h1), hm, N11_4Avc.turn_turn]; exact hb
  · show J.e.turn (f (exchange pole)) ∈ _
    rw [N33_1Fin.exchange_pole, hm, N11_4Avc.turn_turn, X.tip_val]; exact hd

/-- **An arc from the tip** to a point over the side `s`. -/
theorem cross_tip (s : Side) {y y₁ : ℝ} (hy₁ : 0 < y₁) (h1 : y₁ < y) {γ : ℝ → Sph} (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (g0 : γ 0 = k.2.start) (g1 : γ 1 = f (realPt (s.sign * y))) (hw : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ pole)
    (hoff : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ U) {N : Set Sph} (hN : IsPreconnected N) (hNU : Disjoint N U)
    (hNγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ N) (hb : f (realPt (s.sign * y₁)) ∈ N) (hd : J.e.turn (pt 0) ∈ N) : False := by
  have hτ : ∀ t ∈ Icc (0 : ℝ) 1, pt (value (γ t)) = γ t := fun t ht => N17_2Chart.pt_value (hw t ht)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine cross0 X.chart.1 X.pole_U (N11_4Wlk.Rch.between s hy₁ h1) (τ := fun t => value (γ t)) ?_ ?_ ?_ ?_ (fun t ht => ?_)
    hN hNU (fun t ht => ?_) hb (X.end_val ▸ hd)
  · intro t ht
    exact ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hw t ht)) (hγ t ht)
  · intro a ha b hb e
    exact hi ha hb (by rw [← hτ a ha, ← hτ b hb, show value _ = value _ from e])
  · rw [hτ 0 m0, g0, X.tip_val]
  · rw [hτ 1 m1, g1]
  · rw [hτ t ht]; exact hoff t ht
  · rw [hτ t ht]; exact hNγ t ht

/-- **An arc below the line** from the end to a point of the line over the side `s`. -/
theorem cross_low (s : Side) {y y₁ : ℝ} (hy : 0 < y) (h1 : y < y₁) (hn : f (realPt (s.sign * y)) ∉ half) (hw : f (realPt (s.sign * y)) ∈ Win J)
    {N : Set Sph} (hN : IsPreconnected N) (hNU : Disjoint N U) (hNw : ∀ p ∈ N, p ∈ Win J → p ∈ closure half) (h0 : J.e.turn (pt 0) ∉ N)
    (hyN : f (realPt (s.sign * y)) ∉ N) (hb : f (realPt (s.sign * y₁)) ∈ N) (hd : k.2.start ∈ N) : False := by
  obtain ⟨x, hx, e⟩ := line_pt (X.im_cl (line_cl _)) hn hw
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact X.ne_end _ (by rw [e]; simp [realPt])
  have ends : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (0 : ℝ) 1 ∨ t = 0 ∨ t = 1 := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl h.symm)
    · rcases ht.2.eq_or_lt with k | k
      · exact Or.inr (Or.inr k)
      · exact Or.inl ⟨h, k⟩
  have hin : ∀ t, J.e.turn (pt (N11_4Wlk.Rch.low x t)) ∈ Win J := fun t => ball_near J.e ((low_norm x t).trans_lt hx)
  refine X.cross_end s hy h1 (γ := fun t => J.e.turn (pt (N11_4Wlk.Rch.low x t))) ?_ ?_ ?_ ?_ (fun t _ => hin t) (fun t ht h => ?_) hN hNU (fun t ht h => ?_) hb hd
  · exact ((turnHomeo J.e).continuous.comp (OnePoint.continuous_coe.comp (low_cont x))).continuousOn
  · exact fun a ha b hb e => low_inj hx0 ha hb (OnePoint.coe_injective ((turnHomeo J.e).injective e))
  · show J.e.turn (pt (N11_4Wlk.Rch.low x 0)) = _
    rw [low_zero]
  · show J.e.turn (pt (N11_4Wlk.Rch.low x 1)) = _
    rw [low_one, e]; rfl
  · have h2 := dom_half X.dom h
    rcases ends t ht with k | rfl | rfl
    · exact below_off J.e (low_im hx0 k) (subset_closure h2)
    · rw [low_zero] at h2; exact turn_ne _ h2
    · rw [low_one] at h2; exact line_turn _ _ h2
  · rcases ends t ht with k | rfl | rfl
    · exact below_off J.e (low_im hx0 k) (hNw _ h (hin t))
    · rw [low_zero] at h; exact h0 h
    · rw [low_one] at h; exact hyN (e ▸ h)

end Ctx

end Lib.N11_4Awc
end IGBlueprint
