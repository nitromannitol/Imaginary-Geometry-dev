import IGBlueprint.Lib.N53_1FinPrs

/-!
# Node 53.1, `HostStep`: pieces of curves as changes of time

`follow`: a simple path whose curve is a piece of the curve of `q` follows `q` by a strictly increasing change of time. `LocI`: a curve which rests at one
point, or is simple for a while after each time; `loc_ae`: the curves of the list have this property for almost every field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N63_1Fin (Mvs clk_inv clk_cont clk_strict)
open IGBlueprint.Lib.N36_2Fin (ang codeO_congr ae_codeO stp_prefix restrict_two)
open IGBlueprint.Lib.N43_1Fin (Basis Pair codeO)
open IGBlueprint.Lib.N28_4Fin (plaw sd good ln Nice Ridge crv)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)

local notation "I" => unitInterval

/-- **A simple path which is a piece of a curve follows the curve.** -/
theorem follow {g q : ℝ → Sph} {u v : ℝ} (huv : u < v) (hc : ContinuousOn g (Icc u v)) (hi : InjOn g (Icc u v)) (hq : ContinuousOn q I) (hm : Mvs q)
    (h : (Curve.ofFun fun r => g (u + (v - u) * r)).subarc (Curve.ofFun q)) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc u v) ∧ StrictMonoOn σ (Icc u v) ∧ ∀ t ∈ Icc u v, σ t ∈ I ∧ q (σ t) = g t := by
  have hd := sub_pos.2 huv
  obtain ⟨a, ha, b, hb, e⟩ := h
  have hm' : ∀ r ∈ I, u + (v - u) * r ∈ Icc u v := fun r hr =>
    ⟨by nlinarith [mul_nonneg hd.le hr.1], by nlinarith [mul_le_mul_of_nonneg_left hr.2 hd.le]⟩
  have hfc : ContinuousOn (fun r : ℝ => g (u + (v - u) * r)) I := hc.comp (by fun_prop) hm'
  have hfm : Mvs fun r : ℝ => g (u + (v - u) * r) := fun r hr r' hr' hrr => ⟨r', ⟨hrr.le, le_rfl⟩, fun h' => by
    have := hi (hm' _ hr') (hm' _ hr) h'
    nlinarith⟩
  obtain ⟨φ₁, k1⟩ := clocked_fun hfc
  obtain ⟨φ, k⟩ := clocked_fun hq
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := clk_inv k hm
  have hcm : Mvs (Curve.ofFun q).run := by
    intro r hr r' hr' hrr
    obtain ⟨x, hx, hne⟩ := hm _ (p3 hr) _ (p3 hr') (p2 hr hr' hrr)
    have hxI : x ∈ I := ⟨(p3 hr).1.trans hx.1, hx.2.trans (p3 hr').2⟩
    refine ⟨φ x, ⟨?_, ?_⟩, ?_⟩
    · rw [← p5 r hr]; exact k.mono (p3 hr) hxI hx.1
    · rw [← p5 r' hr']; exact k.mono hxI (p3 hr') hx.2
    · intro h'
      exact hne ((k.run x hxI).symm.trans (h'.trans (p4 r hr)))
  obtain ⟨φ₂, k2⟩ := N49_4Fin.part_clock (Curve.ofFun q) a b
  have z0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have z1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hab : a < b := by
    refine lt_of_le_of_ne hb.1 fun h' => ?_
    subst h'
    have h5 : ∀ r ∈ I, ((Curve.ofFun q).part a a).run r = (Curve.ofFun q).run a := fun r hr => by
      obtain ⟨x, hx, rfl⟩ := k2.surj hr
      rw [k2.run x hx]; simp
    rw [e] at h5
    have h6 := (k1.run 0 z0).symm.trans ((h5 _ (k1.maps z0)).trans ((h5 _ (k1.maps z1)).symm.trans (k1.run 1 z1)))
    have h7 := hi (hm' 0 z0) (hm' 1 z1) h6
    simp only [mul_zero, mul_one] at h7
    linarith
  have hda := sub_pos.2 hab
  have hm2 : ∀ r ∈ I, a + (b - a) * r ∈ I := fun r hr =>
    ⟨by nlinarith [mul_nonneg hda.le hr.1, ha.1], by nlinarith [mul_le_mul_of_nonneg_left hr.2 hda.le, hb.2]⟩
  have hpm : Mvs fun s => (Curve.ofFun q).run (a + (b - a) * s) := by
    intro r hr r' hr' hrr
    obtain ⟨x, hx, hne⟩ := hcm _ (hm2 r hr) _ (hm2 r' hr') (by nlinarith)
    refine ⟨(x - a) / (b - a), ⟨(le_div_iff₀ hda).2 (by linarith [hx.1]), (div_le_iff₀ hda).2 (by linarith [hx.2])⟩, ?_⟩
    show (Curve.ofFun q).run (a + (b - a) * ((x - a) / (b - a))) ≠ _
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
  have w4 : ∀ x ∈ I, q (w x) = g (u + (v - u) * x) := fun x hx => by
    rw [← k1.run x hx, r4 _ (k1.maps hx)]
    exact (p4 _ (hm2 _ (r3 (k1.maps hx)))).symm
  have t1 : ∀ t ∈ Icc u v, (t - u) / (v - u) ∈ I := fun t ht =>
    ⟨div_nonneg (by linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
  refine ⟨fun t => w ((t - u) / (v - u)), w1.comp (by fun_prop) t1, fun t ht t' ht' htt => ?_, fun t ht => ⟨w3 (t1 t ht), ?_⟩⟩
  · exact w2 (t1 t ht) (t1 t' ht') (div_lt_div_of_pos_right (by linarith) hd)
  · have a2 := w4 _ (t1 t ht)
    have e3 : u + (v - u) * ((t - u) / (v - u)) = t := by rw [mul_div_cancel₀ _ hd.ne']; ring
    rwa [e3] at a2

/-- The curve rests at one point, or it is simple for a while after each time. -/
def LocI (c : Curve) : Prop := (∀ r ∈ I, c.run r = c.run 0) ∨ ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d > t, InjOn c.run (Icc t d)

theorem LocI.mvs {c : Curve} (h : LocI c) {r : ℝ} (hr : r ∈ I) (hne : c.run r ≠ c.run 0) : Mvs c.run := by
  have h' := h.resolve_left fun h' => hne (h' r hr)
  intro a ha b hb hab
  obtain ⟨d, hd, hi⟩ := h' ((a + b) / 2) ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have h1 : (a + b) / 2 < min d b := lt_min hd (by linarith)
  by_cases h2 : c.run ((a + b) / 2) = c.run a
  · refine ⟨min d b, ⟨by linarith, min_le_right _ _⟩, fun h3 => h1.ne ?_⟩
    exact hi ⟨le_rfl, hd.le⟩ ⟨h1.le, min_le_left _ _⟩ (h2.trans h3.symm)
  · exact ⟨_, ⟨by linarith, by linarith⟩, h2⟩

theorem locI_ridge {c : Curve} {y : ℝ → ℂ} {z : ℂ} (hy : Ridge y z) (h : c.Prefix (crv y z)) : LocI c := by
  rcases run_ridge hy h with h1 | ⟨u, uc, um, hu⟩
  · exact .inl fun r hr => (h1 r hr).trans (h1 0 ⟨le_rfl, zero_le_one⟩).symm
  · refine .inr fun t ht => ?_
    obtain ⟨d, hd, -, hi⟩ := hy.arc (u t)
    have h2 : ∀ᶠ r in 𝓝[>] t, u r < u t + d ∧ r ∈ Ioo t 1 := by
      refine Filter.Eventually.and ?_ (Ioo_mem_nhdsGT ht.2)
      exact (((uc.continuousAt (Ioo_mem_nhds ht.1 ht.2)).eventually_lt_const (show u t < u t + d by linarith)).filter_mono nhdsWithin_le_nhds)
    obtain ⟨r, h3, h4⟩ := h2.exists
    refine ⟨r, h4.1, fun a ha b hb e => ?_⟩
    have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans_le ha.1, ha.2.trans_lt h4.2⟩
    have hb' : b ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans_le hb.1, hb.2.trans_lt h4.2⟩
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans h4.1, h4.2⟩
    rw [hu a ha', hu b hb'] at e
    have m1 := um.monotoneOn ht ha' ha.1; have m2 := um.monotoneOn ha' hr' ha.2
    have m3 := um.monotoneOn ht hb' hb.1; have m4 := um.monotoneOn hb' hr' hb.2
    exact um.injOn ha' hb' (hi ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (OnePoint.coe_injective e))

/-- **The curves of the list are locally simple.** -/
theorem loc_ae {k : ℝ} (hk : flowing k) {ι : Type} [Countable ι] {q : ℕ → ℂ} {w : ι → Window × Window} (hw : Basis (points hWin) w) {m : ℂ → ℝ}
    (hm : Harmonic (points hWin) m) : ∀ᵐ h ∂gffLaw hWin m, ∀ (e : Side) (p : Ix q w), LocI (cds k (ang e) q w h p) := by
  refine ae_all_iff.2 fun e => ae_all_iff.2 fun p => ?_
  have hp := hw.pair p.1.2
  have hV := hp.inside subset_rfl
  have hne : (points (w p.1.2).2).Nonempty := ⟨_, hp.ins.2 (subset_closure p.2)⟩
  exact to_half' hk hm hV hne (Q := fun h => LocI (codeO (sd k) (q p.1.1) (ang e * (sd k).σ) (w p.1.2).1 (w p.1.2).2 h))
    (fun h h' H => by rw [codeO_congr H]) (by
      obtain ⟨F, hF⟩ := N36_2Fin.exists_version hk
      filter_upwards [ae_codeO (θ := ang e) hk hF (hp.mono (subset_univ _)) p.2, N28_4Fin.ae_ray hk hF (ang e) (q p.1.1)] with g a1 a2
      rw [a1]
      exact locI_ridge (a2.ridge _) (stp_prefix a2 hp.ins.1))

end IGBlueprint.Lib.N53_1Fin
