import IGBlueprint.Lib.N53_1FinWArc

/-!
# Node 53.1, landing of the arms: consecutive loops at an extreme point

`Rcv`: what is used of a flow path. `no_exit`: of two consecutive simple loops at an extreme point the first has no point outside of the second.
`no_equal`: their outsides are not equal. In both cases the two loops would have a common arc, which leads to a common incoming arc at the
two ends of the second loop.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N28_2FinPer (outer)

/-- The rules of a flow path in the logarithmic plane. -/
structure Rcv (z : ℝ → ℂ) : Prop where
  cont : Continuous z
  arc : ∀ s, LocArc (ex z) s
  nolim : ∀ x : ℂ, ¬ Tendsto z atTop (𝓝 x)
  cr : ∀ s t, z s = z t → CR (ex z) (ex z) s t
  loop : ∀ a b, a < b → z a = z b → InjOn z (Ico a b) → ¬ ∃ᶠ s in 𝓝[<] a, z s ∈ outer (z '' Icc a b)
  nomg : ∀ a b, a < b → z a = z b → InjOn z (Ico a b) → z a ∈ closure (outer (z '' Icc a b)) → ¬ Co (neg (ex z)) (neg (ex z)) (-a) (-b)

namespace Rcv

variable {z : ℝ → ℂ} (R : Rcv z) {a b c s v : ℝ}

include R

theorem larc (s : ℝ) : LocArc z s := locArc_of_ex R.cont R.arc s

theorem inj_near (s : ℝ) : ∃ ε > 0, InjOn z (Icc (s - ε) (s + ε)) := by
  obtain ⟨d, hd, -, h⟩ := R.larc s
  exact ⟨d, hd, h⟩

/-- A common arc is followed for ever. -/
theorem fol {q q' : ℝ} (h : Co z z q q') : ∃ σ, σ q = q' ∧ ∀ B, Fol z z q B σ := by
  refine fol_all R.larc fun B => ?_
  refine follow R.cont.continuousOn R.cont (fun b _ => R.larc b) (fun r _ => R.nolim _) (fun a _ b _ hab hc => ?_) h
  exact Co.log R.cont.continuousAt R.cont.continuousAt hab ((R.cr a b hab).keep (Co.exp (x := neg z) (y := neg z) hc))

/-- A piece of the path after `s` which lies in a strand at `v` runs along it. -/
theorem co_of_in {ε η : ℝ} (hε : 0 < ε) (hi : InjOn z (Icc s (s + ε))) (hi' : InjOn z (Icc (v - η) (v + η))) (hη : 0 < η)
    (he : z s = z v) (h : z '' Icc s (s + ε) ⊆ z '' Icc (v - η) (v + η)) : Co z z s v := by
  have m0 : s ∈ Icc s (s + ε) := ⟨le_rfl, by linarith⟩
  have hs : s < s + ε := by linarith
  obtain ⟨σ, h1, h2⟩ := arc_in hs R.cont.continuousOn hi R.cont.continuousOn hi' h
  have mv : v ∈ Icc (v - η) (v + η) := ⟨by linarith, by linarith⟩
  rcases h2 with h2 | h2
  · exact ⟨s + ε, hs, σ, hi' (h1 m0) mv ((h2.pos s m0).trans he), h2⟩
  · exfalso
    have h3 : σ s = v := hi' (h1 m0) mv (by
      have := h2.pos s m0
      have h4 : z (- -σ s) = z s := this
      rw [neg_neg] at h4; exact h4.trans he)
    refine (R.cr s v he).norev ?_
    exact Co.exp (x := z) (y := neg z) ⟨s + ε, hs, _, by rw [h3], h2⟩

/-- **A common arc of two consecutive loops gives a common incoming arc at the ends of the second.** -/
theorem co_ends (hab : a < b) (he : z a = z b) (hi : InjOn z (Ico a b)) (hbc : b < c) (he' : z b = z c)
    (hi' : InjOn z (Ico b c)) (hs : s ∈ Ioo a b) (hv : v ∈ Ioo b c) (h : Co z z s v) : Co (neg (ex z)) (neg (ex z)) (-b) (-c) := by
  obtain ⟨σ, h0, h1⟩ := R.fol h
  have hF := h1 b
  have mb : b ∈ Icc s b := ⟨hs.2.le, le_rfl⟩
  have ms : s ∈ Icc s b := ⟨le_rfl, hs.2.le⟩
  have h2 : z (σ b) = z b := hF.pos b mb
  have h3 : v < σ b := h0 ▸ hF.mono ms mb hs.2
  have h4 : c ≤ σ b := by
    by_contra h5
    have := hi' ⟨(hv.1.trans h3).le, not_le.1 h5⟩ ⟨le_rfl, hbc⟩ h2
    linarith [hv.1]
  have h5 : σ b = c := by
    refine le_antisymm (not_lt.1 fun h5 => ?_) h4
    obtain ⟨r, hr, h6⟩ := intermediate_value_Icc hs.2.le hF.cont (show c ∈ Icc (σ s) (σ b) from ⟨by rw [h0]; exact hv.2.le, h4⟩)
    have h7 : z r = z a := by rw [← hF.pos r hr, h6, ← he', he]
    rcases hr.2.lt_or_eq with h8 | h8
    · have := hi ⟨(hs.1.trans_le hr.1).le, h8⟩ ⟨le_rfl, hab⟩ h7
      linarith [hs.1, hr.1]
    · rw [h8] at h6; linarith
  have h6 : Co (neg z) (neg z) (-b) (-c) := ⟨-s, by linarith [hs.2], _, by simp [h5], fol_neg hF⟩
  exact Co.exp (x := neg z) (y := neg z) h6

/-- **The first loop does not leave the second.** -/
theorem no_exit (hab : a < b) (he : z a = z b) (hi : InjOn z (Ico a b)) (hbc : b < c) (he' : z b = z c)
    (hi' : InjOn z (Ico b c)) (hy : z b ∈ closure (outer (z '' Icc b c))) : ∀ r ∈ Icc a b, z r ∉ outer (z '' Icc b c) := by
  set C := z '' Icc b c with hC
  have hCc : IsClosed C := (isCompact_Icc.image R.cont).isClosed
  have hOo := outer_open hCc
  by_contra hcon
  push Not at hcon
  obtain ⟨r₀, hr₀, h0⟩ := hcon
  -- the last exit
  have hl := not_frequently.1 (R.loop b c hbc he' hi')
  obtain ⟨w, hw1, hw2, hw3⟩ := left_run hab hl
  have hbC : z b ∈ C := ⟨b, ⟨le_rfl, hbc.le⟩, rfl⟩
  have hoff : ∀ r ∈ Icc w b, z r ∉ outer C := fun r hr => by
    rcases hr.2.lt_or_eq with h | h
    · exact hw3 r ⟨hr.1, h⟩
    · rw [h]; exact fun h' => outer_off h' hbC
  let S : Set ℝ := {r | r ∈ Icc a b ∧ z r ∈ outer C}
  have hSb : BddAbove S := ⟨b, fun r hr => hr.1.2⟩
  have hSn : S.Nonempty := ⟨r₀, hr₀, h0⟩
  set s := sSup S with hs
  have hr₀s : r₀ ≤ s := le_csSup hSb ⟨hr₀, h0⟩
  have hsw : s ≤ w := csSup_le hSn fun r hr => not_lt.1 fun h => hoff r ⟨h.le, hr.1.2⟩ hr.2
  have hafter : ∀ r, s < r → r ≤ b → z r ∉ outer C := fun r h1 h2 h3 =>
    absurd (le_csSup hSb ⟨⟨hr₀.1.trans (hr₀s.trans h1.le), h2⟩, h3⟩) (not_le.2 h1)
  have hsO : z s ∉ outer C := fun h => by
    have h1 : ∀ᶠ r in 𝓝[>] s, z r ∈ outer C := nhdsWithin_le_nhds (R.cont.continuousAt.eventually (hOo.mem_nhds h))
    obtain ⟨r, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT (show s < b by linarith))).exists
    exact hafter r h3.1 h3.2.le h2
  have hfr : ∃ᶠ r in 𝓝[<] s, z r ∈ outer C := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨l, hl, h1⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hU
    obtain ⟨r, hr, h2⟩ := exists_lt_of_lt_csSup hSn hl
    have h3 : r < s := lt_of_le_of_ne (le_csSup hSb hr) fun h => hsO (h ▸ hr.2)
    exact ⟨r, h1 ⟨h2, h3⟩, hr.2⟩
  have hsa : a < s := by
    refine lt_of_le_of_ne (hr₀.1.trans hr₀s) fun h => ?_
    have : r₀ = s := le_antisymm hr₀s (h ▸ hr₀.1)
    exact hsO (this ▸ h0)
  have hsb : s < b := by linarith
  have hcl : z s ∈ closure (outer C) := by
    refine mem_closure_iff_frequently.2 ?_
    exact (R.cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).frequently hfr
  obtain ⟨v, hv, hsv⟩ := frontier_off hCc hcl hsO
  have hne : z s ≠ z b := fun h => by
    have := hi ⟨hsa.le, hsb⟩ ⟨le_rfl, hab⟩ (h.trans he.symm)
    linarith
  have hv' : v ∈ Ioo b c := by
    refine ⟨lt_of_le_of_ne hv.1 fun h => hne ?_, lt_of_le_of_ne hv.2 fun h => hne ?_⟩
    · rw [← hsv, ← h]
    · rw [← hsv, h, he']
  refine R.nomg b c hbc he' hi' hy (R.co_ends hab he hi hbc he' hi' ⟨hsa, hsb⟩ hv' ?_)
  -- the contact
  rcases (R.cr v s hsv).side with h | ⟨e, f, hf, hside⟩
  · exact (Co.log R.cont.continuousAt R.cont.continuousAt hsv h).symm
  obtain ⟨η, hη, hinjv⟩ := R.inj_near v
  obtain ⟨ε₀, hε₀, hinjs⟩ := R.inj_near s
  obtain ⟨ρ, hρ, κ, k1, k2, k3, k4⟩ := strand_chart R.cont hi' he' hv' hf (O := Icc (v - η) (v + η)) (Icc_mem_nhds (by linarith) (by linarith))
  have k3' : ∀ᶠ r in 𝓝 s, f.F (Complex.exp (z r)) ∈ ball (0 : ℂ) ρ ∧ κ (f.F (Complex.exp (z r))) = z r :=
    R.cont.continuousAt.eventually (by rw [← hsv]; exact k3)
  have hreal : ∀ r, (f.F (Complex.exp (z r)) ∈ ball (0 : ℂ) ρ ∧ κ (f.F (Complex.exp (z r))) = z r) → (f.F (Complex.exp (z r))).im = 0 →
      ∃ q ∈ Icc (v - η) (v + η) ∩ Ioo b c, z q = z r := fun r h1 h2 => by
    obtain ⟨q, hq, h3⟩ := k4 _ h1.1 h2
    exact ⟨q, hq, h3.trans h1.2⟩
  -- the side of the path is outside
  have hhalf : κ '' Hf e ρ ⊆ outer C := by
    obtain ⟨r, h1, h2, h3⟩ := (hfr.and_eventually (nhdsWithin_le_nhds (k3'.and hside))).exists
    refine half_sub k1 k2 (ζ := f.F (Complex.exp (z r))) ⟨h2.1, lt_of_le_of_ne h3 fun h4 => ?_⟩ (by rw [h2.2]; exact h1)
    have h5 : (f.F (Complex.exp (z r))).im = 0 := by
      have h6 : 0 = -e.sign * (f.F (Complex.exp (z r))).im := h4
      rcases mul_eq_zero.1 h6.symm with h7 | h7
      · cases e <;> simp [Side.sign] at h7
      · exact h7
    obtain ⟨q, hq, h6⟩ := hreal r h2 h5
    exact outer_off h1 ⟨q, Ioo_subset_Icc_self hq.2, h6⟩
  -- after the contact the path is on the strand
  have h1 : ∀ᶠ r in 𝓝 s, s < r → ∃ q ∈ Icc (v - η) (v + η) ∩ Ioo b c, z q = z r := by
    filter_upwards [k3', hside, Iio_mem_nhds hsb] with r h2 h3 h4 h5
    refine hreal r h2 (by_contra fun h6 => hafter r h5 (le_of_lt h4) ?_)
    rw [← h2.2]
    refine hhalf ⟨_, ⟨h2.1, lt_of_le_of_ne h3 fun h7 => h6 ?_⟩, rfl⟩
    have h8 : 0 = -e.sign * (f.F (Complex.exp (z r))).im := h7
    rcases mul_eq_zero.1 h8.symm with h9 | h9
    · cases e <;> simp [Side.sign] at h9
    · exact h9
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hm : 0 < min (δ / 2) ε₀ := lt_min (by linarith) hε₀
  have m1 := min_le_left (δ / 2) ε₀
  have m2 := min_le_right (δ / 2) ε₀
  refine R.co_of_in hm (hinjs.mono (Icc_subset_Icc (by linarith) (by linarith))) hinjv hη hsv.symm ?_
  rintro _ ⟨r, hr, rfl⟩
  rcases hr.1.eq_or_lt with h | h
  · exact ⟨v, ⟨by linarith, by linarith⟩, by rw [← h]; exact hsv⟩
  · obtain ⟨q, hq, h3⟩ := h2 (y := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.2]) h
    exact ⟨q, hq.1, h3⟩

/-- **The outsides of consecutive loops are not equal.** -/
theorem no_equal (hab : a < b) (he : z a = z b) (hi : InjOn z (Ico a b)) (hbc : b < c) (he' : z b = z c)
    (hi' : InjOn z (Ico b c)) (hy : z b ∈ closure (outer (z '' Icc b c))) : outer (z '' Icc a b) ≠ outer (z '' Icc b c) := by
  intro hO
  set C := z '' Icc b c with hC
  have hCc : IsClosed C := (isCompact_Icc.image R.cont).isClosed
  have hCc' : IsClosed (z '' Icc a b) := (isCompact_Icc.image R.cont).isClosed
  have hOo := outer_open hCc
  -- a boundary point different from the base point
  obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q ∈ closure (outer C), q ∉ outer C ∧ q ≠ z b := by
    by_contra hcon
    push Not at hcon
    have h1 : ({z b}ᶜ : Set ℂ) ⊆ outer C := by
      have hpc : IsPreconnected ({z b}ᶜ : Set ℂ) :=
        (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) (z b)).isPreconnected
      obtain ⟨w, hw⟩ : (outer C).Nonempty := closure_nonempty_iff.1 ⟨_, hy⟩
      refine hpc.subset_of_closure_inter_subset hOo ⟨w, fun h => ?_, hw⟩ fun x hx => ?_
      · have h : w = z b := h
        rw [h] at hw
        exact outer_off hw ⟨b, ⟨le_rfl, hbc.le⟩, rfl⟩
      · exact by_contra fun h => hx.2 (hcon x hx.1 h)
    have h2 : (b + c) / 2 ∈ Icc b c := ⟨by linarith, by linarith⟩
    refine outer_off (h1 (a := z ((b + c) / 2)) fun h => ?_) ⟨_, h2, rfl⟩
    have h : z ((b + c) / 2) = z b := h
    have := hi' ⟨by linarith, by linarith⟩ ⟨le_rfl, hbc⟩ h
    linarith
  obtain ⟨v, hv, hzv⟩ := frontier_off hCc hq1 hq2
  obtain ⟨s, hs, hzs⟩ := frontier_off hCc' (hO ▸ hq1) (hO ▸ hq2)
  have hv' : v ∈ Ioo b c := by
    refine ⟨lt_of_le_of_ne hv.1 fun h => hq3 ?_, lt_of_le_of_ne hv.2 fun h => hq3 ?_⟩
    · rw [← hzv, ← h]
    · rw [← hzv, h, he']
  have hs' : s ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hs.1 fun h => hq3 ?_, lt_of_le_of_ne hs.2 fun h => hq3 ?_⟩
    · rw [← hzs, ← h, he]
    · rw [← hzs, h]
  have hsv : z v = z s := hzv.trans hzs.symm
  refine R.nomg b c hbc he' hi' hy (R.co_ends hab he hi hbc he' hi' hs' hv' (Co.symm ?_))
  obtain ⟨f, hf⟩ := exists_flat (R.arc v)
  obtain ⟨η, hη, hinjs⟩ := R.inj_near s
  obtain ⟨ε₀, hε₀, hinjv⟩ := R.inj_near v
  obtain ⟨ρ, hρ, κ, k1, k2, k3, k4⟩ := strand_chart R.cont hi' he' hv' hf (O := univ) univ_mem
  obtain ⟨e, hhalf⟩ := half_ex hCc (hzv ▸ hq1) k1 k2 k3
  have k3' : ∀ᶠ r in 𝓝 v, f.F (Complex.exp (z r)) ∈ ball (0 : ℂ) ρ ∧ κ (f.F (Complex.exp (z r))) = z r := R.cont.continuousAt.eventually k3
  obtain ⟨-, -, M, hM, -, him⟩ := hf
  have hnear : ∀ᶠ r in 𝓝 v, z r ∈ z '' Icc a b → ∃ q ∈ Icc (s - η) (s + η) ∩ Ioo a b, z q = z r := R.cont.continuousAt.eventually (by
    rw [hsv]; exact near_loop R.cont hi he hs' (O := Icc (s - η) (s + η)) (Icc_mem_nhds (by linarith) (by linarith)))
  have h1 : ∀ᶠ r in 𝓝 v, z r ∈ z '' Icc (s - η) (s + η) := by
    filter_upwards [k3', hnear, hM, Ioo_mem_nhds hv'.1 hv'.2] with r h2 h3 h4 h5
    have hrC : z r ∈ C := ⟨r, Ioo_subset_Icc_self h5, rfl⟩
    have h6 : (f.F (Complex.exp (z r))).im = 0 := him r h4
    have h7 : z r ∈ closure (outer C) := by
      set ζ := f.F (Complex.exp (z r)) with hζ
      have h8 : ζ ∈ closure (Hf e ρ) := by
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        have h9 : ‖ζ‖ < ρ := mem_ball_zero_iff.1 h2.1
        set t := min (ε / 2) ((ρ - ‖ζ‖) / 2)
        have ht : 0 < t := lt_min (by linarith) (by linarith)
        have t1 : t ≤ ε / 2 := min_le_left _ _
        have t2 : t ≤ (ρ - ‖ζ‖) / 2 := min_le_right _ _
        have hE : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
        have hEn : ‖((-e.sign * t : ℝ) : ℂ) * Complex.I‖ = t := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
          have : |e.sign| = 1 := by cases e <;> simp [Side.sign]
          rw [this, one_mul, abs_of_pos ht]
        refine ⟨ζ + ((-e.sign * t : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
        · rw [mem_ball_zero_iff]
          refine (norm_add_le _ _).trans_lt ?_
          rw [hEn]; linarith
        · rw [Complex.add_im, h6, Complex.im_ofReal_mul, Complex.I_im, zero_add, mul_one]
          have : -e.sign * (-e.sign * t) = t := by linear_combination t * hE
          rw [this]; exact ht
        · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hEn]; linarith
      have h9 : ContinuousAt κ ζ := k1.continuousAt (isOpen_ball.mem_nhds h2.1)
      rw [← h2.2]
      exact closure_mono hhalf (mem_closure_image h9 h8)
    obtain ⟨q, hq, h8⟩ := h3 (frontier_off hCc' (hO ▸ h7) (hO ▸ fun h => outer_off h hrC))
    exact ⟨q, hq.1, h8⟩
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hm : 0 < min (δ / 2) ε₀ := lt_min (by linarith) hε₀
  have m1 := min_le_left (δ / 2) ε₀
  have m2 := min_le_right (δ / 2) ε₀
  refine R.co_of_in hm (hinjv.mono (Icc_subset_Icc (by linarith) (by linarith))) hinjs hη hsv ?_
  rintro _ ⟨r, hr, rfl⟩
  exact h2 (y := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])

end Rcv

end IGBlueprint.Lib.N53_1Fin
