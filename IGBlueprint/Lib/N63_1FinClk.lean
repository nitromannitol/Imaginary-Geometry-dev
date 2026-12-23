import IGBlueprint.Lib.N17_3FinClock
import IGBlueprint.Lib.N28_4FinContact
import IGBlueprint.Lib.N60_1FinRun
import IGBlueprint.Lib.N49_4FinOne
import IGBlueprint.Lib.N51_2FinMap

/-!
# Node 63.1: pieces of a ray as changes of time

`cvd_fol`: if the image of a stretch of a path is a piece of the path of a ray, then inside the stretch the image follows the ray by an
increasing change of time. `fol_sub`: the converse.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N28_2Fin (Fol Co LocArc neg)
open IGBlueprint.Lib.N28_4Fin (Ridge pathX pathX_sig pathX_zero pathX_one crv CR Mat mat_of_rule)
open IGBlueprint.Lib.N24_5Ray (sig sig_pos sig_lt_one sig_mem sig_strictMono log_sig)

local notation "I" => unitInterval

/-- A path which rests on no interval. -/
def Mvs (q : ℝ → Sph) : Prop := ∀ a ∈ I, ∀ b ∈ I, a < b → ∃ x ∈ Icc a b, q x ≠ q a

variable {c : Curve} {q : ℝ → Sph} {φ : ℝ → ℝ}

theorem clk_strict (h : Clocked c q φ) (hq : Mvs q) : StrictMonoOn φ I := by
  intro a ha b hb hab
  obtain ⟨x, hx, hne⟩ := hq a ha b hb hab
  have hxI : x ∈ I := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hax : a < x := lt_of_le_of_ne hx.1 fun e => hne (by rw [e])
  exact (h.lt_of ha hxI hax hne.symm).trans_le (h.mono hxI hb hx.2)

theorem clk_cont (h : Clocked c q φ) : ContinuousOn φ I := by
  have hm : Monotone fun u : I => (⟨φ u, h.maps u.2⟩ : I) := fun u v huv => Subtype.coe_le_coe.1 (h.mono u.2 v.2 huv)
  have hsur : Function.Surjective fun u : I => (⟨φ u, h.maps u.2⟩ : I) := fun v => by
    obtain ⟨u, hu, he⟩ := h.surj v.2
    exact ⟨⟨u, hu⟩, Subtype.ext he⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (hm.continuous_of_surjective hsur)

/-- **The inverse clock.** -/
theorem clk_inv (h : Clocked c q φ) (hq : Mvs q) : ∃ ψ : ℝ → ℝ, ContinuousOn ψ I ∧ StrictMonoOn ψ I ∧ MapsTo ψ I I ∧ (∀ r ∈ I, c.run r = q (ψ r)) ∧
    ∀ r ∈ I, φ (ψ r) = r := by
  have hs := clk_strict h hq
  have hex : ∀ r : ℝ, ∃ x, r ∈ I → x ∈ I ∧ φ x = r := fun r => by
    by_cases hr : r ∈ I
    · obtain ⟨x, hx, e⟩ := h.surj hr
      exact ⟨x, fun _ => ⟨hx, e⟩⟩
    · exact ⟨0, fun h' => absurd h' hr⟩
  choose ψ hψ using hex
  have h1 : MapsTo ψ I I := fun r hr => (hψ r hr).1
  have h2 : ∀ {r}, r ∈ I → φ (ψ r) = r := fun hr => (hψ _ hr).2
  have hm : StrictMonoOn ψ I := fun a ha b hb hab => by
    by_contra hn
    push Not at hn
    have := h.mono (h1 hb) (h1 ha) hn
    rw [h2 ha, h2 hb] at this
    exact absurd hab (not_lt.2 this)
  refine ⟨ψ, ?_, hm, h1, fun r hr => by rw [← h.run _ (h1 hr), h2 hr], fun r hr => h2 hr⟩
  have hsur : Function.Surjective fun u : I => (⟨ψ u, h1 u.2⟩ : I) := fun v =>
    ⟨⟨φ v, h.maps v.2⟩, Subtype.ext (hs.injOn (h1 (h.maps v.2)) v.2 (h2 (h.maps v.2)))⟩
  have hmo : Monotone fun u : I => (⟨ψ u, h1 u.2⟩ : I) := fun u v huv => Subtype.coe_le_coe.1 (hm.monotoneOn u.2 v.2 huv)
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (hmo.continuous_of_surjective hsur)

variable {y : ℝ → ℂ} {z : ℂ}

theorem sig_log {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : sig (Real.log (x / (1 - x))) = x := by
  have h2 : 0 < 1 - x := by linarith
  unfold sig
  rw [Real.exp_log (div_pos h0 h2)]
  field_simp; ring

theorem mvs_ray (hR : Ridge y z) : Mvs (pathX y z) := by
  intro a ha b hb hab
  by_contra hn
  push Not at hn
  -- two points of a small arc in the middle
  set m := (a + b) / 2 with hm
  have m0 : 0 < m := by have := ha.1; linarith
  have m1 : m < 1 := by have := hb.2; linarith
  set s := Real.log (m / (1 - m)) with hs
  have es : sig s = m := sig_log m0 m1
  obtain ⟨d, hd, -, hi⟩ := hR.arc s
  have hc : ContinuousAt sig s := by
    have : Continuous sig := by
      unfold sig
      exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun x => by positivity
    exact this.continuousAt
  have h1 : ∀ᶠ r in 𝓝 s, sig r ∈ Ioo a b := hc.eventually (Ioo_mem_nhds (by rw [es]; linarith) (by rw [es]; linarith))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  set r := s + min (ε / 2) d with hr
  have hr0 : 0 < min (ε / 2) d := lt_min (by linarith) hd
  have h3 := h2 (y := r) (by rw [Real.dist_eq, hr, add_sub_cancel_left, abs_of_pos hr0]; exact (min_le_left _ _).trans_lt (by linarith))
  have h4 := h2 (y := s) (by rw [dist_self]; exact hε)
  have e1 := hn (sig r) (Ioo_subset_Icc_self h3)
  have e2 := hn (sig s) (Ioo_subset_Icc_self h4)
  have e3 : y r = y s := by
    have := e1.trans e2.symm
    rw [pathX_sig, pathX_sig] at this
    exact OnePoint.coe_injective this
  have := hi ⟨by linarith, by linarith [min_le_right (ε / 2) d]⟩ ⟨by linarith, by linarith⟩ e3
  linarith

theorem part_fun {X : Curve} {Ψ : SphereMap} {u v : ℝ} (huv : u ≤ v) {g : ℝ → ℂ}
    (hg : ∀ t ∈ Icc u v, Ψ (X.run t) = pt (g t)) (hc : ContinuousOn g (Icc u v)) :
    (X.part u v).map Ψ = Curve.ofFun fun r => pt (g (u + (v - u) * r)) := by
  have hm : ∀ r ∈ I, u + (v - u) * r ∈ Icc u v := fun r hr =>
    ⟨by nlinarith [mul_nonneg (sub_nonneg.2 huv) hr.1], by nlinarith [mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.2 huv)]⟩
  have h1 : ContinuousOn (fun r : ℝ => X.run (u + (v - u) * r)) I :=
    ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn
  have h2 : ContinuousOn (Ψ ∘ fun r : ℝ => X.run (u + (v - u) * r)) I := by
    have h3 : ContinuousOn (fun r : ℝ => pt (g (u + (v - u) * r))) I :=
      OnePoint.continuous_coe.comp_continuousOn (hc.comp (by fun_prop) hm)
    exact h3.congr fun r hr => hg _ (hm r hr)
  refine (N62_7Fin.map_ofFun h1 h2).trans (N1_2.ofFun_congr fun r hr => ?_)
  exact hg _ (hm r hr)

/-- **A stretch which is a piece of a ray follows the ray.** -/
theorem cvd_fol {X : Curve} {Ψ : SphereMap} (hR : Ridge y z) {u v : ℝ} (huv : u < v) {g : ℝ → ℂ}
    (hg : ∀ t ∈ Icc u v, Ψ (X.run t) = pt (g t)) (hc : ContinuousOn g (Icc u v)) (hi : InjOn g (Icc u v))
    (h : ((X.part u v).map Ψ).subarc (crv y z)) {u' v' : ℝ} (h1 : u < u') (h3 : v' < v) : ∃ σ, Fol g y u' v' σ := by
  have hd := sub_pos.2 huv
  rw [part_fun huv.le hg hc] at h
  obtain ⟨a, ha, b, hb, e⟩ := h
  have hm : ∀ r ∈ I, u + (v - u) * r ∈ Icc u v := fun r hr =>
    ⟨by nlinarith [mul_nonneg hd.le hr.1], by nlinarith [mul_le_mul_of_nonneg_left hr.2 hd.le]⟩
  have hfc : ContinuousOn (fun r : ℝ => pt (g (u + (v - u) * r))) I :=
    OnePoint.continuous_coe.comp_continuousOn (hc.comp (by fun_prop) hm)
  have hfm : Mvs fun r : ℝ => pt (g (u + (v - u) * r)) := fun r hr r' hr' hrr => ⟨r', ⟨hrr.le, le_rfl⟩, fun h' => by
    have := hi (hm _ hr') (hm _ hr) (OnePoint.coe_injective h')
    nlinarith⟩
  obtain ⟨φ₁, k1⟩ := clocked_fun hfc
  obtain ⟨φ, k⟩ := clocked_fun (q := pathX y z) hR.cont_path.continuousOn
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := clk_inv k (mvs_ray hR)
  -- the ray does not rest, also in its own clock
  have hcm : Mvs (crv y z).run := by
    intro r hr r' hr' hrr
    obtain ⟨x, hx, hne⟩ := mvs_ray hR _ (p3 hr) _ (p3 hr') (p2 hr hr' hrr)
    have hxI : x ∈ I := ⟨(p3 hr).1.trans hx.1, hx.2.trans (p3 hr').2⟩
    refine ⟨φ x, ⟨?_, ?_⟩, ?_⟩
    · rw [← p5 r hr]; exact k.mono (p3 hr) hxI hx.1
    · rw [← p5 r' hr']; exact k.mono hxI (p3 hr') hx.2
    · intro h'
      exact hne ((k.run x hxI).symm.trans (h'.trans (p4 r hr)))
  obtain ⟨φ₂, k2⟩ := N49_4Fin.part_clock (crv y z) a b
  have z0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have z1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hab : a < b := by
    refine lt_of_le_of_ne hb.1 fun h' => ?_
    subst h'
    have h5 : ∀ r ∈ I, ((crv y z).part a a).run r = (crv y z).run a := fun r hr => by
      obtain ⟨x, hx, rfl⟩ := k2.surj hr
      rw [k2.run x hx]; simp
    rw [e] at h5
    have h6 := (k1.run 0 z0).symm.trans ((h5 _ (k1.maps z0)).trans ((h5 _ (k1.maps z1)).symm.trans (k1.run 1 z1)))
    have h7 := hi (hm 0 z0) (hm 1 z1) (OnePoint.coe_injective h6)
    simp only [mul_zero, mul_one] at h7
    linarith
  have hda := sub_pos.2 hab
  have hm2 : ∀ r ∈ I, a + (b - a) * r ∈ I := fun r hr =>
    ⟨by nlinarith [mul_nonneg hda.le hr.1, ha.1], by nlinarith [mul_le_mul_of_nonneg_left hr.2 hda.le, hb.2]⟩
  have hpm : Mvs fun s => (crv y z).run (a + (b - a) * s) := by
    intro r hr r' hr' hrr
    obtain ⟨x, hx, hne⟩ := hcm _ (hm2 r hr) _ (hm2 r' hr') (by nlinarith)
    refine ⟨(x - a) / (b - a), ⟨(le_div_iff₀ hda).2 (by linarith [hx.1]), (div_le_iff₀ hda).2 (by linarith [hx.2])⟩, ?_⟩
    show (crv y z).run (a + (b - a) * ((x - a) / (b - a))) ≠ _
    rw [mul_div_cancel₀ _ hda.ne', add_sub_cancel]; exact hne
  obtain ⟨ψ₂, r1, r2, r3, r4, -⟩ := clk_inv k2 hpm
  rw [← e] at k1
  have s1 := clk_cont k1
  have s2 := clk_strict k1 hfm
  set w : ℝ → ℝ := fun x => ψ (a + (b - a) * ψ₂ (φ₁ x)) with hw
  have w1 : ContinuousOn w I := p1.comp ((continuousOn_const.add (continuousOn_const.mul (r1.comp s1 k1.maps)))) fun x hx => hm2 _ (r3 (k1.maps hx))
  have w2 : StrictMonoOn w I := fun x hx x' hx' hxx => p2 (hm2 _ (r3 (k1.maps hx))) (hm2 _ (r3 (k1.maps hx')))
    (by have := r2 (k1.maps hx) (k1.maps hx') (s2 hx hx' hxx); nlinarith)
  have w3 : MapsTo w I I := fun x hx => p3 (hm2 _ (r3 (k1.maps hx)))
  have w4 : ∀ x ∈ I, pathX y z (w x) = pt (g (u + (v - u) * x)) := fun x hx => by
    rw [← k1.run x hx, r4 _ (k1.maps hx)]
    exact (p4 _ (hm2 _ (r3 (k1.maps hx)))).symm
  -- the time of the ray
  have t1 : ∀ t ∈ Icc u' v', (t - u) / (v - u) ∈ Ioo (0:ℝ) 1 := fun t ht =>
    ⟨div_pos (by linarith [ht.1]) hd, (div_lt_one hd).2 (by linarith [ht.2])⟩
  have t2 : ∀ x ∈ Ioo (0:ℝ) 1, w x ∈ Ioo (0:ℝ) 1 := fun x hx =>
    ⟨(w3 z0).1.trans_lt (w2 z0 (Ioo_subset_Icc_self hx) hx.1), (w2 (Ioo_subset_Icc_self hx) z1 hx.2).trans_le (w3 z1).2⟩
  have t3 : ContinuousOn (fun t => w ((t - u) / (v - u))) (Icc u' v') := w1.comp (by fun_prop) fun t ht => Ioo_subset_Icc_self (t1 t ht)
  refine ⟨fun t => Real.log (w ((t - u) / (v - u)) / (1 - w ((t - u) / (v - u)))), ?_, ?_, fun t ht => ?_⟩
  · refine ContinuousOn.log (t3.div (continuousOn_const.sub t3) fun t ht => ?_) fun t ht => ?_
    · have := (t2 _ (t1 t ht)).2; linarith
    · have := t2 _ (t1 t ht); exact (div_pos this.1 (by linarith [this.2])).ne'
  · intro t ht t' ht' htt
    refine sig_strictMono.lt_iff_lt.1 ?_
    show sig (Real.log _) < sig (Real.log _)
    have a1 := t2 _ (t1 t ht)
    have a2 := t2 _ (t1 t' ht')
    rw [sig_log a1.1 a1.2, sig_log a2.1 a2.2]
    exact w2 (Ioo_subset_Icc_self (t1 t ht)) (Ioo_subset_Icc_self (t1 t' ht')) (div_lt_div_of_pos_right (by linarith) hd)
  · have a1 := t2 _ (t1 t ht)
    have a2 := w4 _ (Ioo_subset_Icc_self (t1 t ht))
    have e3 : u + (v - u) * ((t - u) / (v - u)) = t := by rw [mul_div_cancel₀ _ hd.ne']; ring
    rw [e3] at a2
    refine OnePoint.coe_injective (Eq.trans ?_ a2)
    show pt (y (Real.log _)) = _
    rw [← pathX_sig (z := z), sig_log a1.1 a1.2]

/-- **A followed stretch is a piece of the ray.** -/
theorem fol_sub {X : Curve} {Ψ : SphereMap} (hR : Ridge y z) {p r : ℝ} (hpr : p ≤ r) {g : ℝ → ℂ}
    (hg : ∀ t ∈ Icc p r, Ψ (X.run t) = pt (g t)) (hc : ContinuousOn g (Icc p r)) {σ : ℝ → ℝ} (h : Fol g y p r σ) :
    ((X.part p r).map Ψ).subarc (crv y z) := by
  rw [part_fun hpr hg hc]
  obtain ⟨φ, k⟩ := clocked_fun (q := pathX y z) hR.cont_path.continuousOn
  have hm : ∀ x ∈ I, p + (r - p) * x ∈ Icc p r := fun x hx =>
    ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hpr) hx.1], by nlinarith [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hpr)]⟩
  have hsc : Continuous sig := by
    unfold sig
    exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun x => by positivity
  refine N60_1Fin.subarc_of_clock (τ := fun x => φ (sig (σ (p + (r - p) * x)))) (fun x _ => k.maps (sig_mem _)) ?_ ?_ fun x hx => ?_
  · exact (clk_cont k).comp (hsc.comp_continuousOn (h.cont.comp (by fun_prop) hm)) fun _ _ => sig_mem _
  · intro x hx x' hx' hxx
    exact k.mono (sig_mem _) (sig_mem _) (sig_strictMono.monotone (h.mono.monotoneOn (hm _ hx) (hm _ hx')
      (by nlinarith [mul_le_mul_of_nonneg_left hxx (sub_nonneg.2 hpr)])))
  · show _ = (Curve.ofFun (pathX y z)).run _
    rw [k.run _ (sig_mem _), pathX_sig, h.pos _ (hm x hx)]

end IGBlueprint.Lib.N63_1Fin
