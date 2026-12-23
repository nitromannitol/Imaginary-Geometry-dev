import IGBlueprint.Lib.N67_1FinLnd
import IGBlueprint.Lib.N43_3FinExc

/-!
# Node 67.1: the rays of the two sheets, and the step at an interior time

`exch_paths`: the rays of the complementary word in the exchanged field are the exchanged rays (43.3). `RidesB.exch`: so a bank which runs along a ray in the first
plane runs along a ray in the second plane after the exchange. `inner_go`: two lifts with a common incoming arc at an interior point go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Meet Ahead co_of_meet ahead_of_co)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_2Fin (Co Fol neg LocArc)
open IGBlueprint.Lib.N33_1Fin (exchange_pt)

variable {K : ℝ} {w : Word} {z : ℕ → ℂ} {g : HField} {s : Side} {X : Curve} {u : ℂ}

/-- The dense list in the second plane. -/
def zex (z : ℕ → ℂ) (i : ℕ) : ℂ := -(z i)⁻¹

theorem opp_θ (s : Side) : s.opp.θ = s.θ + π ∨ s.opp.θ = s.θ - π := by
  cases s
  · right; show -(1:ℝ) * π / 2 = -(-1:ℝ) * π / 2 - π; ring
  · left; show -(-1:ℝ) * π / 2 = -(1:ℝ) * π / 2 + π; ring

/-- **The rays are exchanged.** -/
theorem exch_paths (hK : 4 < K) (hw : w.ordered) (hz : ∀ i, z i ∈ H) : ∀ᵐ g ∂w.field K, ∀ i, ∀ s : Side,
    halfPath (dual K) s.opp.θ ((w.complement K).outerSteps K) (zex z i) (centeredOut (dual K) (exchangeSigned K g)) =
      (halfPath (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)).map exchange := by
  have hk := N47_2Fin.dual_flowing hK
  have hK0 : 0 < K := by linarith
  have hall : ∀ᵐ h ∂(w.outerSteps K).law, ∀ i, ∀ s : Side,
      halfPath (dual K) s.opp.θ ((w.complement K).outerSteps K) (-(z i)⁻¹) (exchangeField (dual K) h) =
        (halfPath (dual K) s.θ (w.outerSteps K) (z i) h).map exchange := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun s => N43_3Fin.exchangeStep (dual K) s.θ s.opp.θ _ _ (z i) hk (N47_2Fin.outerSteps_valid K w)
      (N47_2Fin.outerSteps_valid K _) (hz i) (opp_θ s) outer_zero outer_zero (fun x hx => outer_compl hx) fun x hx => ?_
    rw [outer_rel hK0 hw hx]
    have h0 : x ≠ 0 := fun h => hx (h ▸ outer_zero)
    unfold period
    rcases h0.lt_or_gt with h | h
    · rw [ite_eq_right h.not_gt, ite_eq_left h]; ring
    · rw [ite_eq_left h, ite_eq_right h.not_gt]; ring
  rw [← N56_9Fin.out_law] at hall
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable hall] with g h1 i s
  have e : centeredOut (dual K) (exchangeSigned K g) = exchangeField (dual K) (centeredOut (dual K) g) := by
    rw [exch_signed K g, N43_3Fin.exch_exch]
  rw [e]; exact h1 i s

/-- The bank has common arcs with a ray of the list. -/
def RidesB (K : ℝ) (w : Word) (z : ℕ → ℂ) (s : Side) (g : HField) (X : Curve) (t : ℝ) : Prop :=
  ∃ i, ∃ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
    Both (fun x => value (X.run x)) (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) t τ

theorem ridesB {t : ℝ} (h : N65_4Fin.Rides K w z s g X t) : RidesB K w z s g X t := by
  obtain ⟨i, τ, hτ, hG⟩ := h; exact ⟨i, τ, hτ, both_germ hG⟩

theorem Rays.moves (h : Rays K w z g) (i : ℕ) (s : Side) : Moves (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g))
    (Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) := by
  intro a b hab hI
  obtain ⟨d, hd, -, hi⟩ := h.arc i s a (hI ⟨le_rfl, hab.le⟩)
  refine ⟨min b (a + d), ⟨le_min hab.le (by linarith), min_le_left _ _⟩, fun e => ?_⟩
  have h1 : a < min b (a + d) := lt_min hab (by linarith)
  exact h1.ne' (hi ⟨by linarith, min_le_right _ _⟩ ⟨by linarith, by linarith⟩ e)

/-- Points of the half-plane. -/
theorem pt_val {p : Sph} (h : p ∈ half) : pt (value p) = p := by obtain ⟨q, -, rfl⟩ := h; rfl

theorem near_half {A : Curve} {t : ℝ} (h : A.run t ∈ half) : {r | A.run r ∈ half} ∈ 𝓝 t :=
  (N17_2Window.continuous_run A).continuousAt.preimage_mem_nhds (N36_2Fin.isOpen_half.mem_nhds h)

/-- **Rides are exchanged.** -/
theorem RidesB.exch {w' : Word} {z' : ℕ → ℂ} {g' : HField} {s' : Side} (h : Rays K w z g) (h' : Rays K w' z' g')
    (e : ∀ i, halfPath (dual K) s'.θ (w'.outerSteps K) (z' i) (centeredOut (dual K) g') =
      (halfPath (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)).map exchange)
    {η : ℝ → ℝ} (hη : Pic exchange X η) (hs : StrictMonoOn η (Icc 0 1)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hh : X.run t ∈ half)
    (hr : RidesB K w z s g X t) : RidesB K w' z' s' g' (X.map exchange) (η t) := by
  obtain ⟨i, τ, hτ, hB⟩ := hr
  obtain ⟨q, φ, E, κ, r1⟩ := h.rd i s
  obtain ⟨q', φ', E', κ', r2⟩ := h'.rd i s'
  obtain ⟨τ', hτ', hB'⟩ := ray_both r2 r1 (h'.moves i s') (h.moves i s)
    (fun r hr e0 => by have := h.half i s r hr; rw [e0] at this; exact lt_irrefl (0:ℝ) this) (e i) hτ
  refine ⟨i, τ', hτ', ?_⟩
  have hN : {r | X.run r ∈ half} ∩ Icc 0 1 ∈ 𝓝 t := inter_mem (near_half hh) (Icc_mem_nhds ht.1 ht.2)
  have b1 : Both (fun r => -(value (X.run r))⁻¹) (fun r => value ((X.map exchange).run r)) t (η t) :=
    both_of hN (hη.cts.mono inter_subset_right) (hs.mono inter_subset_right) fun r hr => by
      show value ((X.map exchange).run (η r)) = _
      rw [hη.run r hr.2]
      obtain ⟨p, hp, e1⟩ := hr.1
      rw [← e1]
      show value (exchange (pt p)) = -(value (pt p))⁻¹
      rw [exchange_pt fun e0 => by rw [e0] at hp; exact lt_irrefl (0:ℝ) hp]; rfl
  exact (b1.symm.trans (hB.comp fun ζ => -ζ⁻¹)).trans hB'

/-- **Two banks along rays of one family which come in together go on together.** -/
theorem Rays.go (h : Rays K w z g) {x y : ℝ → ℂ} {t v : ℝ}
    (hx : ∃ i, ∃ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g), Both x (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) t τ)
    (hy : ∃ i, ∃ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g), Both y (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) v τ)
    (hc : Co (neg x) (neg y) (-t) (-v)) : Co x y t v := by
  obtain ⟨i, τ, hτ, b1⟩ := hx
  obtain ⟨j, τ', hτ', b2⟩ := hy
  have h1 := co_move_neg b1 b2 hc
  have h2 : Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) τ = Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g) τ' := by
    have := Co.pos h1
    simp only [neg, neg_neg] at this
    exact this.symm
  exact co_move b1.symm b2.symm (h.good.keep i j s τ hτ τ' hτ' h2 h1)

/-- A common arc of the images under a local homeomorphism is a common arc. -/
theorem co_lift {Ψ : ℂ → ℂ} {x y : ℝ → ℂ} {t v : ℝ} (hx : ContinuousAt x t) (hy : ContinuousAt y v) (e : x t = y v) {O : Set ℂ} (hO : O ∈ 𝓝 (x t))
    (hi : InjOn Ψ O) (h : Co (fun r => Ψ (x r)) (fun r => Ψ (y r)) t v) : Co x y t v := by
  obtain ⟨p, hp, σ, h0, hF⟩ := h
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (hx.preimage_mem_nhds hO)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 (hy.preimage_mem_nhds (e ▸ hO))
  rw [Real.ball_eq_Ioo] at h1 h2
  obtain ⟨p', hp', a1, a2⟩ := hF.short hp (ε := min (ε / 2) (δ / 2)) (lt_min (by linarith) (by linarith))
  have hF' := hF.mono' le_rfl hp'.2
  refine ⟨p', hp'.1, σ, h0, hF'.cont, hF'.mono, fun r hr => ?_⟩
  have h3 := hF'.maps hr
  rw [h0] at h3 a2
  have m1 := min_le_left (ε / 2) (δ / 2)
  have m2 := min_le_right (ε / 2) (δ / 2)
  exact hi (h2 ⟨by linarith [h3.1], by linarith [h3.2]⟩) (h1 ⟨by linarith [hr.1], by linarith [hr.2]⟩) (hF'.pos r hr)

/-- The image of a lift, in its own clock and in the clock of the image. -/
theorem both_pic {c : Curve} {φ : ℝ → ℝ} (hp : Pic (coverOut u) c φ) (hs : StrictMonoOn φ (Icc 0 1)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hh : c.run t ∈ half) :
    Both (fun r => value (coverOut u (pt (value (c.run r))))) (fun r => value ((c.map (coverOut u)).run r)) t (φ t) := by
  have hN : {r | c.run r ∈ half} ∩ Icc 0 1 ∈ 𝓝 t := inter_mem (near_half hh) (Icc_mem_nhds ht.1 ht.2)
  refine both_of hN (hp.cts.mono inter_subset_right) (hs.mono inter_subset_right) fun r hr => ?_
  show value ((c.map (coverOut u)).run (φ r)) = _
  rw [hp.run r hr.2, pt_val hr.1]

/-- **The step at an interior time.** -/
theorem inner_go (hu : u ∈ H) (h : Rays K w z g) {E F : Curve} (hE : E.Simple) (hF : F.Simple) {φ ψ : ℝ → ℝ} (pE : Pic (coverOut u) E φ)
    (sE : StrictMonoOn φ (Icc 0 1)) (pF : Pic (coverOut u) F ψ) (sF : StrictMonoOn ψ (Icc 0 1)) {t v : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hh : E.run t ∈ half) (hm : Meet E F t v) (rE : RidesB K w z s g (E.map (coverOut u)) (φ t)) (rF : RidesB K w z s g (F.map (coverOut u)) (ψ v)) :
    Ahead E F t v := by
  have hev : E.run t = F.run v := by obtain ⟨a, -, b, -, e⟩ := hm; exact (N59_1Fin.arc_run e).2
  have hhF : F.run v ∈ half := hev ▸ hh
  refine ahead_of_co hE hF ht hv hh hhF ?_
  set Ψ : ℂ → ℂ := fun ζ => value (coverOut u (pt ζ)) with hΨ
  have c1 : Co (neg fun r => Ψ (value (E.run r))) (neg fun r => Ψ (value (F.run r))) (-t) (-v) := co_comp Ψ (co_of_meet hE hF ht hv hm hh)
  obtain ⟨i, τ, hτ, b1⟩ := rE
  obtain ⟨j, τ', hτ', b2⟩ := rF
  have c2 : Co (fun r => Ψ (value (E.run r))) (fun r => Ψ (value (F.run r))) t v :=
    h.go (s := s) ⟨i, τ, hτ, (both_pic pE sE ht hh).trans b1⟩ ⟨j, τ', hτ', (both_pic pF sF hv hhF).trans b2⟩ c1
  have cval : ∀ {A : Curve} {r : ℝ}, A.run r ∈ half → ContinuousAt (fun r => value (A.run r)) r := fun {A r} h1 =>
    ContinuousAt.comp (f := A.run) (N4_5.continuousAt_value (by rw [← pt_val h1]; exact OnePoint.coe_ne_infty _)) (N17_2Window.continuous_run A).continuousAt
  -- the cover is injective near the point
  obtain ⟨p, hp, e1⟩ := hh
  have hvp : value (E.run t) = p := by rw [← e1]; rfl
  obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj hu (x := pt p) fun e0 => by
    rw [OnePoint.coe_injective e0] at hp; exact lt_irrefl (0:ℝ) hp
  have hcov : ContinuousAt (coverOut u) (pt p) := N59_2Fin.continuousAt_coverOut hu fun e0 => by
    rw [OnePoint.coe_injective e0] at hp; exact lt_irrefl (0:ℝ) hp
  have hO' : {ζ : ℂ | pt ζ ∈ O ∧ coverOut u (pt ζ) ∈ half} ∈ 𝓝 (value (E.run t)) := by
    rw [hvp]
    exact inter_mem (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hO) ((ContinuousAt.comp (f := fun ζ : ℂ => pt ζ) hcov
      OnePoint.continuous_coe.continuousAt).preimage_mem_nhds (N36_2Fin.isOpen_half.mem_nhds (cover_half hu ⟨p, hp, rfl⟩)))
  refine co_lift (Ψ := Ψ) (cval ⟨p, hp, e1⟩) (cval hhF) (by show value _ = value _; rw [hev]) hO' (fun a ha b hb e2 => ?_) c2
  have e3 : coverOut u (pt a) = coverOut u (pt b) := by rw [← pt_val ha.2, ← pt_val hb.2]; exact congrArg pt e2
  exact OnePoint.coe_injective (hi ha.1 hb.1 e3)

end IGBlueprint.Lib.N67_1Fin
