import IGBlueprint.Lib.N68_1FinWal
import IGBlueprint.Lib.N47_2FinPla

/-!
# Node 68.1: the order of the real points of a simple path

`hit_order`: a simple path from `0` in the closed half-plane visits the points of a shore in the order of their distance from `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Orientation InteractingSLE.WangWu
open IGBlueprint.Lib.N47_2Fin (Turn turn_exchange turn_translate roundIn_pole roundIn_zero continuousOn_roundIn pole_cdisc mem_cdisc)

local notation "I" => unitInterval

/-- **Two paths with interlaced ends meet.** -/
theorem Crs.meet {α p : ℝ → ℂ} (h : Crs α) (hp : ContinuousOn p (Icc 0 1)) (hs : p '' Icc 0 1 ⊆ closedBall 0 1) (hd : ∀ t ∈ Icc (0 : ℝ) 1, p t ∉ α '' Icc 0 1)
    (h0 : ‖p 0‖ = 1 ∧ (p 0).im < 0) (h1 : ‖p 1‖ = 1 ∧ 0 < (p 1).im) : False := by
  have hreal : ∀ t ∈ Icc (0 : ℝ) 1, ‖p t‖ = 1 → (p t).im ≠ 0 := fun t ht hn h4 => by
    have h5 : (p t).re = 1 ∨ (p t).re = -1 := by
      have h6 := Complex.sq_norm (p t)
      rw [hn, Complex.normSq_apply, h4] at h6
      exact mul_self_eq_one_iff.1 (by nlinarith)
    rcases h5 with h5 | h5
    · exact hd t ht ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [h.one]; exact Complex.ext (by simp [h5]) (by simp [h4])⟩
    · exact hd t ht ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h.zero]; exact Complex.ext (by simp [h5]) (by simp [h4])⟩
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, ‖p t‖ ≤ 1 := fun t ht => mem_closedBall_zero_iff.1 (hs ⟨t, ht, rfl⟩)
  set F : ℝ → ℝ × ℝ := fun t => (‖p t‖, (p t).im) with hF
  have hFc : ContinuousOn F (Icc 0 1) := hp.norm.prodMk (Complex.continuous_im.comp_continuousOn hp)
  -- the last time on the lower arc
  set A : Set ℝ := Icc 0 1 ∩ F ⁻¹' ({1} ×ˢ Iic 0) with hA
  have hAc : IsClosed A := hFc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton.prod isClosed_Iic)
  have hAn : A.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, h0.1, h0.2.le⟩
  have hAb : BddAbove A := ⟨1, fun t ht => ht.1.2⟩
  obtain ⟨haI, ha1, ha2⟩ := hAc.csSup_mem hAn hAb
  set a := sSup A
  have ha2' : (p a).im < 0 := lt_of_le_of_ne ha2 (hreal a haI ha1)
  -- the next time on the upper arc
  set B : Set ℝ := Icc a 1 ∩ F ⁻¹' ({1} ×ˢ Ici 0) with hB
  have hsub : Icc a 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc haI.1 le_rfl
  have hBc : IsClosed B := (hFc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton.prod isClosed_Ici)
  have hBn : B.Nonempty := ⟨1, ⟨haI.2, le_rfl⟩, h1.1, h1.2.le⟩
  have hBb : BddBelow B := ⟨a, fun t ht => ht.1.1⟩
  obtain ⟨hbI, hb1, hb2⟩ := hBc.csInf_mem hBn hBb
  set b := sInf B
  have hb2' : 0 < (p b).im := lt_of_le_of_ne hb2 (hreal b (hsub hbI) hb1).symm
  have hab : a < b := lt_of_le_of_ne hbI.1 fun e => by rw [e] at ha2'; linarith
  have hin : ∀ t ∈ Ioo a b, ‖p t‖ < 1 := fun t ht => by
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨haI.1.trans ht.1.le, ht.2.le.trans hbI.2⟩
    refine lt_of_le_of_ne (hle t htI) fun e => ?_
    rcases le_total (p t).im 0 with h2 | h2
    · exact ht.1.not_ge (le_csSup hAb ⟨htI, e, h2⟩)
    · exact ht.2.not_ge (csInf_le hBb ⟨⟨ht.1.le, htI.2⟩, e, h2⟩)
  have hsub' : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc haI.1 hbI.2
  have hcl : ∀ t ∈ Icc a b, p t ∈ closure (p '' Ioo a b) := fun t ht => by
    have h2 : t ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ht
    exact ((hp t (hsub' ht)).mono (Ioo_subset_Icc_self.trans hsub')).mem_closure_image h2
  have c1 : IsPreconnected (p '' Ioo a b) := isPreconnected_Ioo.image _ (hp.mono (Ioo_subset_Icc_self.trans hsub'))
  have c2 : p '' Ioo a b ⊆ ball 0 1 := by rintro _ ⟨t, ht, rfl⟩; exact mem_ball_zero_iff.2 (hin t ht)
  have c3 : Disjoint (p '' Ioo a b) (α '' Icc 0 1) := disjoint_left.2 (by rintro _ ⟨t, ht, rfl⟩; exact hd t (hsub' (Ioo_subset_Icc_self ht)))
  have hm : p ((a + b) / 2) ∈ p '' Ioo a b := ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  have e1 := h.low c1 c2 c3 (hcl a ⟨le_rfl, hab.le⟩) ha1 ha2' (hd a haI) hm
  have e2 := windNum_crossLoop_eq_one_of_mem_closure h.cont h.zero h.one h.sub c1 c2 c3 (hcl b ⟨hab.le, le_rfl⟩) hb1 hb2' (hd b (hsub hbI)) hm
  rw [e1] at e2; exact zero_ne_one e2

/-- The Möbius map `z ↦ z / (y (y - z))`. -/
def far (y : ℝ) : SphereMap := translate ((-y⁻¹ : ℝ) : ℂ) ∘ exchange ∘ translate ((-y : ℝ) : ℂ)

theorem far_turn (y : ℝ) : Turn (far y) := (turn_translate _).comp (turn_exchange.comp (turn_translate _))

theorem far_real {x y : ℝ} (hy : y ≠ 0) (hxy : x ≠ y) : far y (realPt x) = realPt (x / (y * (y - x))) := by
  have h1 : x + -y ≠ 0 := fun h => hxy (by linarith)
  have h2 : y - x ≠ 0 := fun h => hxy (by linarith)
  have e1 : translate ((-y : ℝ) : ℂ) (realPt x) = realPt (x + -y) := by
    show pt ((x : ℂ) + ((-y : ℝ) : ℂ)) = pt ((x + -y : ℝ) : ℂ); push_cast; rfl
  show translate _ (exchange (translate _ (realPt x))) = _
  rw [e1, N47_2Fin.exch_real h1]
  show pt (((-(x + -y)⁻¹ : ℝ) : ℂ) + ((-y⁻¹ : ℝ) : ℂ)) = pt ((x / (y * (y - x)) : ℝ) : ℂ)
  rw [← Complex.ofReal_add]
  congr 2
  field_simp
  ring

theorem far_self (y : ℝ) : far y (realPt y) = pole := by
  have e1 : translate ((-y : ℝ) : ℂ) (realPt y) = pt 0 := by
    show pt ((y : ℂ) + ((-y : ℝ) : ℂ)) = pt 0; push_cast; rw [add_neg_cancel]
  show translate _ (exchange (translate _ (realPt y))) = _
  rw [e1, N59_2Fin.exchange_zero]; rfl

theorem far_pole (y : ℝ) : far y pole = realPt (-y⁻¹) := by
  show translate _ (exchange pole) = _
  rw [N59_2Fin.exchange_pole]
  show pt ((0 : ℂ) + _) = _
  rw [zero_add]; rfl

/-- **The real points of a simple path from `0` are visited in order.** -/
theorem hit_order {c : Curve} (hc : c.Simple) (hs : c.trace ⊆ closure half) (h0 : c.start = pt 0) (h1 : c.finish = pole) {t r x y : ℝ} (ht : t ∈ I) (hr : r ∈ I)
    (hx : c.run t = realPt x) (hy : c.run r = realPt y) (hxy : (0 < x ∧ x < y) ∨ (y < x ∧ x < 0)) : t < r := by
  by_contra hn
  have hy0 : y ≠ 0 := by rcases hxy with h | h <;> [exact (h.1.trans h.2).ne'; exact (h.1.trans h.2).ne]
  have hne : x ≠ y := by rcases hxy with h | h <;> [exact h.2.ne; exact h.1.ne']
  have hx0 : x ≠ 0 := by rcases hxy with h | h <;> [exact h.1.ne'; exact h.2.ne]
  have hrt : r < t := lt_of_le_of_ne (not_lt.1 hn) fun e => by
    rw [e, hx] at hy; exact hne (by exact_mod_cast OnePoint.coe_injective hy)
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 fun e => by
    have h2 : c.run 0 = pt 0 := h0
    rw [e, hy] at h2; exact hy0 (by exact_mod_cast OnePoint.coe_injective h2)
  set f : Sph → ℂ := fun w => value (roundIn Complex.I (far y w)) with hf
  have hT := far_turn y
  have hfm : ∀ w ∈ closure half, far y w ∈ closure half := fun w hw => hT.maps' hw
  have hpt : ∀ w ∈ closure half, pt (f w) = roundIn Complex.I (far y w) := fun w hw => pt_val (rnd_ne (hfm w hw))
  have hfc : ContinuousOn f (closure half) :=
    (val_cont (A := closure disc) pole_cdisc).comp ((continuousOn_roundIn I_memH).comp hT.cont.continuousOn hfm) fun w hw => rnd_mem (hfm w hw)
  have hfi : InjOn f (closure half) := fun a ha b hb e => hT.inj (rnd_inj (hfm a ha) (hfm b hb) (by rw [← hpt a ha, ← hpt b hb, e]))
  have hf1 : ∀ w ∈ closure half, ‖f w‖ ≤ 1 := fun w hw => mem_cdisc.1 (hpt w hw ▸ rnd_mem (hfm w hw))
  have hrun : ∀ q ∈ I, c.run q ∈ closure half := fun q hq => hs (mem_image_of_mem _ hq)
  have hcr : ContinuousOn (fun q => f (c.run q)) I := hfc.comp (N17_2Window.continuous_run c).continuousOn hrun
  have hreal : ∀ v : ℝ, ∀ w, far y w = realPt v → ‖f w‖ = 1 ∧ (0 < v → (f w).im < 0) ∧ (v < 0 → 0 < (f w).im) := fun v w e => by
    obtain ⟨k, k1, k2, k3, k4⟩ := rnd_real v
    have : f w = k := by show value (roundIn Complex.I (far y w)) = k; rw [e, k1]; rfl
    rw [this]; exact ⟨k2, k3, k4⟩
  have m1 : ∀ q ∈ I, r * q ∈ I := fun q hq => ⟨mul_nonneg hr.1 hq.1, (mul_le_mul hr.2 hq.2 hq.1 zero_le_one).trans (by norm_num)⟩
  have hα : Crs fun q => f (c.run (r * q)) := by
    refine ⟨hcr.comp (by fun_prop) m1, ?_, ?_, ?_, fun a ha b hb e => ?_⟩
    · show f (c.run (r * 0)) = -1
      rw [mul_zero]
      show value (roundIn Complex.I (far y c.start)) = -1
      rw [h0, show (pt 0 : Sph) = realPt 0 from N7_3Fin.realPt_zero.symm, far_real hy0 hy0.symm, zero_div, N7_3Fin.realPt_zero, roundIn_zero I_memH,
        Complex.arg_I, show 2 * (π / 2) = π by ring]
      show cis π = -1
      unfold cis; exact Complex.exp_pi_mul_I
    · show f (c.run (r * 1)) = 1
      rw [mul_one, hy]
      show value (roundIn Complex.I (far y _)) = 1
      rw [far_self, roundIn_pole I_memH]; rfl
    · rintro _ ⟨q, hq, rfl⟩; exact mem_closedBall_zero_iff.2 (hf1 _ (hrun _ (m1 q hq)))
    · exact mul_left_cancel₀ hr0.ne' (hc (m1 a ha) (m1 b hb) (hfi (hrun _ (m1 a ha)) (hrun _ (m1 b hb)) e))
  have m2 : ∀ q ∈ I, t + (1 - t) * q ∈ Icc t 1 := fun q hq => ⟨by nlinarith [ht.2, hq.1], by nlinarith [ht.2, hq.2]⟩
  have m2' : ∀ q ∈ I, t + (1 - t) * q ∈ I := fun q hq => ⟨ht.1.trans (m2 q hq).1, (m2 q hq).2⟩
  have m3 : ∀ q ∈ I, 1 - q ∈ I := fun q hq => ⟨by linarith [hq.2], by linarith [hq.1]⟩
  set p : ℝ → ℂ := fun q => f (c.run (t + (1 - t) * q)) with hp
  have p1 : ContinuousOn p I := hcr.comp (by fun_prop) m2'
  have p2 : ∀ q ∈ I, p q ∉ (fun q => f (c.run (r * q))) '' Icc 0 1 := by
    rintro q hq ⟨q', hq', e⟩
    have h3 := hc (m1 q' hq') (m2' q hq) (hfi (hrun _ (m1 q' hq')) (hrun _ (m2' q hq)) e)
    have h4 := (m2 q hq).1
    have h5 : r * q' ≤ r := mul_le_of_le_one_right hr.1 hq'.2
    linarith
  have p3 : ∀ q ∈ I, ‖p q‖ ≤ 1 := fun q hq => hf1 _ (hrun _ (m2' q hq))
  have q0 : p 0 = f (realPt x) := by show f (c.run (t + (1 - t) * 0)) = _; rw [mul_zero, add_zero, hx]
  have q1 : p 1 = f pole := by
    show f (c.run (t + (1 - t) * 1)) = _
    rw [mul_one, add_sub_cancel]; exact congrArg f h1
  have s0 := hreal _ _ (far_real hy0 hne)
  have s1 := hreal _ _ (far_pole y)
  rcases hxy with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have hy1 : 0 < y := h2.trans h3
    refine hα.meet p1 (by rintro _ ⟨q, hq, rfl⟩; exact mem_closedBall_zero_iff.2 (p3 q hq)) p2 ?_ ?_
    · rw [q0]; exact ⟨s0.1, s0.2.1 (div_pos h2 (mul_pos hy1 (by linarith)))⟩
    · rw [q1]; exact ⟨s1.1, s1.2.2 (neg_neg_of_pos (inv_pos.2 hy1))⟩
  · have hy1 : y < 0 := h2.trans h3
    refine hα.meet (p := fun q => p (1 - q)) (p1.comp (by fun_prop) m3) (by rintro _ ⟨q, hq, rfl⟩; exact mem_closedBall_zero_iff.2 (p3 _ (m3 q hq)))
      (fun q hq => p2 _ (m3 q hq)) ?_ ?_
    · show ‖p (1 - 0)‖ = 1 ∧ (p (1 - 0)).im < 0
      rw [sub_zero, q1]; exact ⟨s1.1, s1.2.1 (neg_pos.2 (inv_lt_zero.2 hy1))⟩
    · show ‖p (1 - 1)‖ = 1 ∧ 0 < (p (1 - 1)).im
      rw [sub_self, q0]; exact ⟨s0.1, s0.2.2 (div_neg_of_neg_of_pos h3 (mul_pos_of_neg_of_neg hy1 (by linarith)))⟩

end IGBlueprint.Lib.N68_1Fin
