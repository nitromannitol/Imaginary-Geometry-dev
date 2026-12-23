import IGBlueprint.Lib.N11_1RepUnifTop

/-! # Node 11.1: uniform comparison of the two experiments

`unif : Unif`. The difference of the means in a gate is bounded and vanishes at the rails: the readings agree there and
the lifts have the same value (`top_eq`). The traces are bounded by `exists_uniform`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.N11_1FinCov (box box_mono cells exists_uniform)
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinDec (Van)

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint IGBlueprint.Lib.N11_1RepNear

/-- **(7) The two experiments are uniformly comparable.** -/
theorem unif : Unif := fun hstart k δ B n N hk hδ hB => by
  obtain ⟨c, hc, haf⟩ := exists_af n
  obtain ⟨τ₀, hτ₀, huni⟩ := exists_uniform n
  have hlam : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  have hKR := KR_pos
  have hCE : 0 < 2 * CE k B := by unfold CE; positivity
  refine ⟨Real.exp (-(τ₀ + τ₀ + c * (2 * CE k B) ^ 2) / 8), Real.exp_pos _, fun C hC e e' K K' m m' hL hL' => ?_⟩
  obtain ⟨s, mob, ho, hs⟩ := hstart k δ B n N hk hδ C hC
  have hv := hC.2.2.2.1
  have h := hv false
  have h' := hv true
  have hpl : ∀ i, EqOn ((C.A false).place i) ((C.A true).place i) withRails := hC.2.2.2.2.1
  have hVo : IsOpen (Qd (C.A false) e ∩ Qd (C.A true) e') := (Qd_open h e).inter (Qd_open h' e')
  have hVg : ∀ {a : ℝ}, a ≤ 4 → rw' (C.A false) '' box (cells n a) 0 1 ⊆ Qd (C.A false) e ∩ Qd (C.A true) e' := fun ha =>
    subset_inter (row_Qd h hL ha) (by rw [row_image hpl ha]; exact row_Qd h' hL' ha)
  have t1 : TrB (C.A false) (Qd (C.A false) e) (Qd (C.A false) e ∩ Qd (C.A true) e') τ₀ :=
    huni (rw' (C.A false)) (Qd (C.A false) e) _ (row_gated h (Qd_dm e) fun i z hz => gate_Qd h hL.off i hz)
      (Qd_open h e) (Qd_H h e) hVo inter_subset_left (hVg (by norm_num))
  have t2 : TrB (C.A false) (Qd (C.A true) e') (Qd (C.A false) e ∩ Qd (C.A true) e') τ₀ := by
    intro r Φ hΦ hor
    rw [row_image hpl (by norm_num)] at hΦ
    exact huni (rw' (C.A true)) (Qd (C.A true) e') _ (row_gated h' (Qd_dm e') fun i z hz => gate_Qd h' hL'.off i hz)
      (Qd_open h' e') (Qd_H h' e') hVo inter_subset_right (by rw [← row_image hpl (by norm_num)]; exact hVg (by norm_num))
      r Φ hΦ hor
  refine haf _ _ N B δ k e e' K K' m m' (2 * CE k B) τ₀ h h' hpl hL hL' hCE (fun i => ?_) t1 t2
  choose τ _ hτl using fun t => exists_top (hv t) i
  have g1 := gate_mean h hL i (hτl false)
  have g2 := gate_mean h' hL' i (hτl true)
  have hττ := top_eq hC ho hs i hτl
  have hht : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = 1) →
      (C.A false).d.w.heights k (gp (C.A false) i p).re = (C.A true).d.w.heights k (gp (C.A true) i p).re :=
    fun p h1 h2 => by
      refine same_heights h h' i h1 h2 (hC.2.2.2.2.2 i p ⟨withRails_eq ▸ rail_tall h1 h2, fun hr => ?_⟩)
      have h3 : 0 < p.im ∧ p.im < 1 := hr.2
      rcases h2 with h2 | h2 <;> rw [h2] at h3
      · exact lt_irrefl _ h3.1
      · exact lt_irrefl _ h3.2
  have hJ : ∀ {p : ℂ}, |p.re| < 7 / 2 → p.re ∈ J := fun hp => mem_J.2 (hp.trans (by norm_num))
  refine van_of (fun z hz => (g1.harm z hz).sub (g2.harm z hz)) (fun z hz => ?_) fun p hp hp' => ?_
  · obtain ⟨hzb, hzx⟩ := mb_box hz
    refine (abs_sub _ _).trans ?_
    linarith [g1.le z hzb (hzx.le.trans (by norm_num)), g2.le z hzb (hzx.le.trans (by norm_num))]
  · rcases hp' with h0 | h0
    · have h1 := (g1.low p (hJ hp) h0).sub (g2.low p (hJ hp) h0)
      rwa [hht p (hJ hp) (Or.inl h0), sub_self] at h1
    · have h1 := (g1.top p (hJ hp) h0).sub (g2.top p (hJ hp) h0)
      rwa [hht p (hJ hp) (Or.inr h0), hττ, sub_self] at h1

end IGBlueprint.Lib.N11_1Rep
