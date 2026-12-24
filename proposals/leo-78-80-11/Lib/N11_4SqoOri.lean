import IGBlueprint.Lib.N11_4SqoLin
import IGBlueprint.Lib.S2_N11_4Orient
import IGBlueprint.Lib.N11_4ScwFrt
import IGBlueprint.Lib.N11_4GateDefs
import IGBlueprint.Lib.RingGrowth

/-! # Node 11.4, `FitStep`: the direction of the rails

`low_mono`, `up_anti`: a conformal rectangle in the half plane whose lower rail lies on the line runs there to the right, on the upper rail to the left.
`lift_conf`: the lift of a conformal rectangle is conformal. `line_mono`: a chart which is real on a piece of the line increases there. -/

set_option autoImplicit false
open Set Filter Topology Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw

/-- The strip on which the conformal clause speaks. -/
def strp (e : ℝ) : Set ℂ := {z : ℂ | |z.re| < 4 * e ∧ z.im ∈ Ioo 0 1}

theorem half_im {p : Sph} (h : p ∈ half) : 0 < (value p).im := by
  obtain ⟨w, hw, rfl⟩ := h; exact hw

theorem half_fin' {p : Sph} (h : p ∈ half) : p ≠ pole := N11_4Tfr.half_fin h

theorem st_long {e : ℝ} (he : 0 < e) {z : ℂ} (h1 : |z.re| ≤ 4 * e) (h2 : z.im ∈ Icc (0 : ℝ) 1) : N11_4.stretch e z ∈ long :=
  ⟨by show |z.re / e| ≤ 4; rw [abs_div, abs_of_pos he, div_le_iff₀ he]; exact h1, h2⟩

theorem st_inner {e : ℝ} (he : 0 < e) {z : ℂ} (h : z ∈ strp e) : N11_4.stretch e z ∈ N11_4Scw.inner :=
  ⟨st_long he h.1.le (Ioo_subset_Icc_self h.2), h.2⟩

theorem st_cont (e : ℝ) : Continuous (N11_4.stretch e) := by
  have h : N11_4.stretch e = fun z => ((z.re / e : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * I := by
    funext z; apply Complex.ext <;> simp [N11_4.stretch]
  rw [h]; fun_prop

theorem low_cont {G : ℂ → Sph} {p : ℝ → ℝ} (hc : ContinuousOn G long) (hl : ∀ t ∈ Icc (-4 : ℝ) 4, G ⟨t, 0⟩ = realPt (p t)) : ContinuousOn p (Icc (-4) 4) := by
  have k : Continuous fun t : ℝ => (⟨t, 0⟩ : ℂ) := Complex.continuous_ofReal
  have m : MapsTo (fun t : ℝ => (⟨t, 0⟩ : ℂ)) (Icc (-4) 4) long := fun t ht => ⟨abs_le.2 ht, le_rfl, zero_le_one⟩
  have h : ContinuousOn (fun t : ℝ => (value (G ⟨t, 0⟩)).re) (Icc (-4) 4) :=
    continuous_re.comp_continuousOn (value_cont.comp (hc.comp k.continuousOn m) fun t ht => by
      show G ⟨t, 0⟩ ≠ pole
      rw [hl t ht]; exact real_fin _)
  refine h.congr fun t ht => ?_
  show p t = (value (G ⟨t, 0⟩)).re
  rw [hl t ht]; rfl

theorem low_inj {G : ℂ → Sph} {p : ℝ → ℝ} (hi : InjOn G long) (hl : ∀ t ∈ Icc (-4 : ℝ) 4, G ⟨t, 0⟩ = realPt (p t)) : InjOn p (Icc (-4) 4) := fun s hs t ht e =>
  congrArg re (hi (⟨abs_le.2 hs, le_rfl, zero_le_one⟩ : (⟨s, 0⟩ : ℂ) ∈ long) (⟨abs_le.2 ht, le_rfl, zero_le_one⟩ : (⟨t, 0⟩ : ℂ) ∈ long) (by rw [hl s hs, hl t ht, e]))

/-- **The lower rail runs to the right.** -/
theorem low_mono {G : ℂ → Sph} {p : ℝ → ℝ} (hc : ContinuousOn G long) (hi : InjOn G long) (hu : ∀ z ∈ N11_4Scw.inner, G z ∈ half)
    (hl : ∀ t ∈ Icc (-4 : ℝ) 4, G ⟨t, 0⟩ = realPt (p t)) {e : ℝ} (he : e ∈ Ioc (0 : ℝ) 1) (hd : DifferentiableOn ℂ (value ∘ G ∘ N11_4.stretch e) (strp e)) :
    StrictMonoOn p (Icc (-4) 4) := by
  have he0 := he.1
  have hin := low_inj hi hl
  rcases (low_cont hc hl).strictMonoOn_of_injOn_Icc' (by norm_num) hin with h | h
  · exact h
  exfalso
  have small : ∀ z ∈ Metric.ball (0 : ℂ) e, |z.re| < e ∧ |z.im| < e := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    exact ⟨(abs_re_le_norm z).trans_lt hz, (abs_im_le_norm z).trans_lt hz⟩
  have sm : ∀ z ∈ Metric.ball (0 : ℂ) e, 0 ≤ z.im → |z.re| < 4 * e ∧ z.im < 1 := fun z hz h0 =>
    ⟨by have := (small z hz).1; linarith, ((le_abs_self _).trans_lt (small z hz).2).trans_le he.2⟩
  have re4 : ∀ z ∈ Metric.ball (0 : ℂ) e, z.re / e ∈ Icc (-4 : ℝ) 4 := fun z hz => by
    refine abs_le.1 ?_
    rw [abs_div, abs_of_pos he0, div_le_iff₀ he0]
    have := (small z hz).1; linarith
  have on0 : ∀ z ∈ Metric.ball (0 : ℂ) e, z.im = 0 → G (N11_4.stretch e z) = realPt (p (z.re / e)) := fun z hz h0 => by
    rw [← hl _ (re4 z hz)]
    show G ⟨z.re / e, z.im⟩ = _
    rw [h0]
  have fin : ∀ z ∈ Metric.ball (0 : ℂ) e ∩ {z | 0 ≤ z.im}, G (N11_4.stretch e z) ≠ pole := by
    rintro z ⟨hz, h0 : 0 ≤ z.im⟩
    rcases h0.eq_or_lt with h1 | h1
    · rw [on0 z hz h1.symm]; exact real_fin _
    · exact half_fin' (hu _ (st_inner he0 ⟨(sm z hz h0).1, h1, (sm z hz h0).2⟩))
  have re_t : ∀ t ∈ Ioo (-e) e, (t : ℂ) ∈ Metric.ball (0 : ℂ) e := fun t ht => by
    rw [mem_ball_zero_iff, Complex.norm_real]; exact abs_lt.2 ht
  have val : ∀ t ∈ Ioo (-e) e, ((value ∘ G ∘ N11_4.stretch e) (t : ℂ)).re = p (t / e) := fun t ht => by
    show (value (G (N11_4.stretch e t))).re = _
    rw [on0 _ (re_t t ht) (ofReal_im t), ofReal_re]; rfl
  have key := N11_4F.strictMonoOn_of_upper (f := value ∘ G ∘ N11_4.stretch e) he0
    (value_cont.comp (hc.comp (st_cont e).continuousOn fun z hz => st_long he0 (sm z hz.1 hz.2).1.le ⟨hz.2, (sm z hz.1 hz.2).2.le⟩) fin)
    (hd.mono fun z hz => ⟨(sm z hz.1 (le_of_lt hz.2)).1, hz.2, (sm z hz.1 (le_of_lt hz.2)).2⟩)
    (fun z hz h0 => by show (value (G (N11_4.stretch e z))).im = 0; rw [on0 z hz h0]; exact ofReal_im _)
    (fun z hz h0 => half_im (hu _ (st_inner he0 ⟨(sm z hz (le_of_lt h0)).1, h0, (sm z hz (le_of_lt h0)).2⟩)))
    (fun s hs t ht k => by
      have k : ((value ∘ G ∘ N11_4.stretch e) (s : ℂ)).re = ((value ∘ G ∘ N11_4.stretch e) (t : ℂ)).re := k
      rw [val s hs, val t ht] at k
      have a1 := re4 _ (re_t s hs); have a2 := re4 _ (re_t t ht)
      rw [ofReal_re] at a1 a2
      exact div_left_injective₀ he0.ne' (hin a1 a2 k))
  have m0 : (0 : ℝ) ∈ Ioo (-e) e := ⟨by linarith, he0⟩
  have m1 : e / 2 ∈ Ioo (-e) e := ⟨by linarith, by linarith⟩
  have k := key m0 m1 (by linarith)
  simp only at k
  rw [val _ m0, val _ m1] at k
  have a1 := re4 _ (re_t _ m0); have a2 := re4 _ (re_t _ m1)
  rw [ofReal_re] at a1 a2
  exact absurd (h a1 a2 (by gcongr; linarith)) (not_lt.2 k.le)

/-- The rectangle turned by a half turn. -/
def flp (z : ℂ) : ℂ := ⟨-z.re, 1 - z.im⟩

theorem flp_eq : flp = fun z => I - z := by funext z; apply Complex.ext <;> simp [flp]
theorem flp_long {z : ℂ} (h : z ∈ long) : flp z ∈ long := ⟨by show |-z.re| ≤ 4; rw [abs_neg]; exact h.1, by show 0 ≤ 1 - z.im; linarith [h.2.2], by show 1 - z.im ≤ 1; linarith [h.2.1]⟩
theorem flp_inner {z : ℂ} (h : z ∈ N11_4Scw.inner) : flp z ∈ N11_4Scw.inner := ⟨flp_long h.1, by show 0 < 1 - z.im; linarith [h.2.2], by show 1 - z.im < 1; linarith [h.2.1]⟩
theorem flp_strp {e : ℝ} {z : ℂ} (h : z ∈ strp e) : flp z ∈ strp e := ⟨by show |-z.re| < 4 * e; rw [abs_neg]; exact h.1, by show 0 < 1 - z.im; linarith [h.2.2], by show 1 - z.im < 1; linarith [h.2.1]⟩
theorem flp_inj : Function.Injective flp := by rw [flp_eq]; exact sub_right_injective
theorem flp_st (e : ℝ) (z : ℂ) : flp (N11_4.stretch e z) = N11_4.stretch e (flp z) := by
  apply Complex.ext <;> simp [flp, N11_4.stretch, neg_div]

/-- **The upper rail runs to the left.** -/
theorem up_anti {G : ℂ → Sph} {q : ℝ → ℝ} (hc : ContinuousOn G long) (hi : InjOn G long) (hu : ∀ z ∈ N11_4Scw.inner, G z ∈ half)
    (hl : ∀ t ∈ Icc (-4 : ℝ) 4, G ⟨t, 1⟩ = realPt (q t)) {e : ℝ} (he : e ∈ Ioc (0 : ℝ) 1) (hd : DifferentiableOn ℂ (value ∘ G ∘ N11_4.stretch e) (strp e)) :
    StrictAntiOn q (Icc (-4) 4) := by
  have fc : Continuous flp := by rw [flp_eq]; fun_prop
  have fd : Differentiable ℂ flp := by rw [flp_eq]; fun_prop
  have neg : ∀ {t : ℝ}, t ∈ Icc (-4 : ℝ) 4 → -t ∈ Icc (-4 : ℝ) 4 := fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
  have key := low_mono (G := G ∘ flp) (p := fun t => q (-t)) (hc.comp fc.continuousOn fun z hz => flp_long hz) (hi.comp flp_inj.injOn fun z hz => flp_long hz)
    (fun z hz => hu _ (flp_inner hz)) (fun t ht => by
      show G ⟨-t, 1 - 0⟩ = _
      rw [sub_zero]; exact hl _ (neg ht)) he (by
      have : value ∘ (G ∘ flp) ∘ N11_4.stretch e = (value ∘ G ∘ N11_4.stretch e) ∘ flp := by
        funext z; show value (G (flp (N11_4.stretch e z))) = _; rw [flp_st]; rfl
      rw [this]
      exact hd.comp fd.differentiableOn fun z hz => flp_strp hz)
  intro s hs t ht hst
  have := key (neg ht) (neg hs) (neg_lt_neg hst)
  simpa using this

/-- **The lift of a conformal rectangle is conformal.** -/
theorem lift_conf {f : SphereMap} {R : Region} (hf : Extended f half R) (hR : R ⊆ half) {g G : ℂ → Sph} (hG : ∀ z ∈ N11_4Scw.inner, G z ∈ half) (hp : ∀ z ∈ N11_4Scw.inner, f (G z) = g z)
    {e : ℝ} (he : 0 < e) (hd : DifferentiableOn ℂ (value ∘ g ∘ N11_4.stretch e) (strp e)) : DifferentiableOn ℂ (value ∘ G ∘ N11_4.stretch e) (strp e) := by
  have hv : ∀ w ∈ H, f (pt w) ∈ R := fun w hw => hf.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
  have hb : BijOn (localCoord f) H (localCoord f '' H) := by
    refine InjOn.bijOn_image fun w hw w' hw' k => ?_
    have h1 : f (pt w) = f (pt w') := by
      rw [← N17_2Chart.pt_value (half_fin' (hR (hv w hw))), ← N17_2Chart.pt_value (half_fin' (hR (hv w' hw')))]; exact congrArg pt k
    exact OnePoint.coe_injective (hf.1.2.2.1.injOn ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩ h1)
  have hdi : DifferentiableOn ℂ (localCoord f) H := fun w hw => (hf.1.2.2.2.2 w ⟨w, hw, rfl⟩ (half_fin' (hR (hv w hw)))).differentiableWithinAt
  have inv := IGBlueprint.Lib.RingGrowth.differentiableOn_inv N1_1.isOpen_H hdi hb
  have mem : ∀ z ∈ strp e, value (G (N11_4.stretch e z)) ∈ H := fun z hz => half_im (hG _ (st_inner he hz))
  have eq : ∀ z ∈ strp e, localCoord f (value (G (N11_4.stretch e z))) = value (g (N11_4.stretch e z)) := fun z hz => by
    show value (f (pt (value (G _)))) = _
    rw [N17_2Chart.pt_value (half_fin' (hG _ (st_inner he hz))), hp _ (st_inner he hz)]
  refine (inv.comp hd fun z hz => ⟨_, mem z hz, eq z hz⟩).congr fun z hz => ?_
  show value (G (N11_4.stretch e z)) = Function.invFunOn (localCoord f) H (value (g (N11_4.stretch e z)))
  rw [← eq z hz, hb.injOn.leftInvOn_invFunOn (mem z hz)]

/-- **A chart which is real on a piece of the line increases there.** -/
theorem line_mono {f : SphereMap} {R : Region} (hf : Extended f half R) (hR : R ⊆ half) {u v : ℝ} (huv : u < v) {ξ : ℝ → ℝ} (hi : InjOn ξ (Ioo u v))
    (he : ∀ y ∈ Ioo u v, f (realPt y) = realPt (ξ y)) : StrictMonoOn ξ (Ioo u v) := by
  have cl : ∀ y : ℝ, realPt y ∈ closure half := fun y => N7_3Fin.realPt_mem y
  have hc : ContinuousOn ξ (Ioo u v) := by
    have h : ContinuousOn (fun y : ℝ => (value (f (realPt y))).re) (Ioo u v) := continuous_re.comp_continuousOn
      (value_cont.comp (hf.2.comp real_cont.continuousOn fun y _ => cl y) fun y hy => by show f (realPt y) ≠ pole; rw [he y hy]; exact real_fin _)
    refine h.congr fun y hy => ?_
    show ξ y = (value (f (realPt y))).re
    rw [he y hy]; rfl
  rcases hc.strictMonoOn_of_injOn_Ioo huv hi with h | h
  · exact h
  exfalso
  set m := (u + v) / 2 with hm
  set d := (v - u) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have mem : ∀ t ∈ Ioo (-d) d, m + t ∈ Ioo u v := fun t ht => ⟨by have := ht.1; rw [hd] at this; rw [hm]; linarith, by have := ht.2; rw [hd] at this; rw [hm]; linarith⟩
  have small : ∀ z ∈ Metric.ball (0 : ℂ) d, z.re ∈ Ioo (-d) d := fun z hz => abs_lt.1 ((abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))
  have upc : ∀ z : ℂ, 0 < z.im → pt ((m : ℂ) + z) ∈ half := fun z hz => ⟨_, by show 0 < ((m : ℂ) + z).im; rw [add_im, ofReal_im, zero_add]; exact hz, rfl⟩
  have ln : ∀ z : ℂ, z.im = 0 → pt ((m : ℂ) + z) = realPt (m + z.re) := fun z hz => congrArg pt (Complex.ext (by simp) (by simp [hz]))
  let F : ℂ → ℂ := fun z => value (f (pt ((m : ℂ) + z)))
  have F0 : ∀ z ∈ Metric.ball (0 : ℂ) d, z.im = 0 → f (pt ((m : ℂ) + z)) = realPt (ξ (m + z.re)) := fun z hz h0 => by
    rw [ln z h0, he _ (mem _ (small z hz))]
  have Ft : ∀ t ∈ Ioo (-d) d, (F t).re = ξ (m + t) := fun t ht => by
    show (value (f (pt ((m : ℂ) + t)))).re = _
    rw [F0 t (by rw [mem_ball_zero_iff, Complex.norm_real]; exact abs_lt.2 ht) (ofReal_im t), ofReal_re]; rfl
  have key := N11_4F.strictMonoOn_of_upper (f := F) hd0
    (value_cont.comp (hf.2.comp (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun z : ℂ => (m : ℂ) + z)).continuousOn fun z hz => by
        rcases (show 0 ≤ z.im from hz.2).eq_or_lt with h1 | h1
        · show pt ((m : ℂ) + z) ∈ _
          rw [ln z h1.symm]; exact cl _
        · exact subset_closure (upc z h1)) fun z hz => by
      show f (pt ((m : ℂ) + z)) ≠ pole
      rcases (show 0 ≤ z.im from hz.2).eq_or_lt with h1 | h1
      · rw [F0 z hz.1 h1.symm]; exact real_fin _
      · exact half_fin' (hR (hf.1.2.2.1.mapsTo (upc z h1))))
    (fun z hz => by
      have h1 := hf.1.2.2.2.2 _ (upc z hz.2) (half_fin' (hR (hf.1.2.2.1.mapsTo (upc z hz.2))))
      exact (h1.comp z (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (m : ℂ) + z) z)).differentiableWithinAt)
    (fun z hz h0 => by show (value (f (pt ((m : ℂ) + z)))).im = 0; rw [F0 z hz h0]; exact ofReal_im _)
    (fun z hz h0 => half_im (hR (hf.1.2.2.1.mapsTo (upc z h0))))
    (fun s hs t ht k => by
      have k : (F s).re = (F t).re := k
      rw [Ft s hs, Ft t ht] at k
      exact add_left_cancel (hi (mem s hs) (mem t ht) k))
  have m0 : (0 : ℝ) ∈ Ioo (-d) d := ⟨by linarith, hd0⟩
  have m1 : d / 2 ∈ Ioo (-d) d := ⟨by linarith, by linarith⟩
  have k := key m0 m1 (by linarith)
  simp only at k
  rw [Ft _ m0, Ft _ m1] at k
  exact absurd (h (mem _ m0) (mem _ m1) (by linarith)) (not_lt.2 k.le)

end IGBlueprint.Lib.N11_4Sqo
