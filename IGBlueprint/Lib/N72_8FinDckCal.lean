import IGBlueprint.Lib.N72_8FinDckGeo
import IGBlueprint.Lib.N72_8FinGorLkB

/-!
# Node 72.8, the deck lemma: the secants one turn up

`B` runs along `up ∘ A` between the times `v` and `c`, with the clock `μ`; at `c` the point of `B` is negative and that of `A` is positive. `sec_up`: then the normalised
arguments of the secants differ by the turns `ph` of the two points, without an extra turn. `cal_up`: a chart with the right argument for `A` gives one for `B`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Dck

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (sh)
open IGBlueprint.Lib.N72_5Fin (SecantLift Calibrated)

variable {A B R : Curve} {f : SphereMap} {a : ℂ → ℝ}

theorem arg_re {θ : ℝ} {z : ℂ} (h : ArgOf θ z) : z.re = ‖z‖ * Real.cos θ := by
  have := congrArg Complex.re h.2
  rw [Complex.re_ofReal_mul] at this
  exact this.trans (congrArg _ (Complex.exp_ofReal_mul_I_re θ))

theorem arg_im {θ : ℝ} {z : ℂ} (h : ArgOf θ z) : z.im = ‖z‖ * Real.sin θ := by
  have := congrArg Complex.im h.2
  rw [Complex.im_ofReal_mul] at this
  exact this.trans (congrArg _ (Complex.exp_ofReal_mul_I_im θ))

/-- An inner point of a chord. -/
theorem inner_pt (hs : A.Simple) (hh : halfChord A) {o : ℝ} (ho : o ∈ Ioo (0 : ℝ) 1) : ∃ w : ℂ, A.run o = pt w ∧ 0 ≤ w.im ∧ w ≠ 0 := by
  have h1 : A.run o ≠ pole := fun e => ho.2.ne (hs ⟨ho.1.le, ho.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hh.2.1.symm))
  have h2 : A.run o ≠ pt 0 := fun e => ho.1.ne' (hs ⟨ho.1.le, ho.2.le⟩ ⟨le_rfl, zero_le_one⟩ (e.trans hh.1.symm))
  have h3 := N17_2Chart.pt_value h1
  refine ⟨value (A.run o), h3.symm, ?_, fun h => h2 (by rw [← h3, h])⟩
  have h4 : A.run o ∈ closure half := hh.2.2 ⟨o, ⟨ho.1.le, ho.2.le⟩, rfl⟩
  rw [← h3] at h4
  exact N27_4Fin.closure_half_im' h4

/-- The point one turn up, in the plane. -/
theorem up_val {w w' : ℂ} (h0 : w ≠ 0) (e : up (pt w) = pt w') : 1 - 2 * π * w ≠ 0 ∧ w' = w / (1 - 2 * π * w) := by
  have h1 : 1 - 2 * π * w ≠ 0 := fun h1 => by
    have h2 : up (pt w) = pole := by
      show exchange (translate (fullTurn * ((1 : ℤ) : ℂ)) (exchange (pt w))) = pole
      rw [N59_2Fin.exchange_of_ne h0, N59_2Fin.translate_pt]
      have h3 : (-w⁻¹ + fullTurn * ((1 : ℤ) : ℂ)) = 0 := by
        unfold fullTurn; push_cast; field_simp; linear_combination -h1
      rw [h3, N59_2Fin.exchange_zero]
    rw [h2] at e
    exact OnePoint.infty_ne_coe _ e
  refine ⟨h1, ?_⟩
  have h4 : sh 1 w = w' := OnePoint.coe_injective ((up_pt h1).symm.trans e)
  rw [← h4]; unfold sh; simp

theorem ph_val {w w' : ℂ} (e : up (pt w) = pt w') : ph (pt w) = w'.arg - w.arg := by
  unfold ph; rw [e]; rfl

theorem up_cl {w w' : ℂ} (h : 0 ≤ w.im) (e : up (pt w) = pt w') : 0 ≤ w'.im := by
  refine N27_4Fin.closure_half_im' (?_ : pt w' ∈ closure half)
  rw [← e]; exact map_mem_closure up_cont (N4_5.pt_mem_closure_half h) fun _ hy => up_half hy

theorem ph_of {w w' : ℂ} (h0 : w ≠ 0) (e : up (pt w) = pt w') : w' ≠ 0 ∧ ArgOf (ph (pt w)) (w' / w) := by
  obtain ⟨h1, h2⟩ := up_val h0 e
  have h3 : w' ≠ 0 := by rw [h2]; exact div_ne_zero h0 h1
  rw [ph_val e]
  exact ⟨h3, N27_1Fin.argOf_div' (N27_3Fin.argOf_arg h3) (N27_3Fin.argOf_arg h0)⟩

/-- **The turn is not negative.** -/
theorem ph_nonneg {w w' : ℂ} (h : 0 ≤ w.im) (h0 : w ≠ 0) (e : up (pt w) = pt w') : 0 ≤ ph (pt w) := by
  obtain ⟨h1, h2⟩ := up_val h0 e
  obtain ⟨h3, h4⟩ := ph_of h0 e
  have hp := Real.pi_pos
  have a1 : w'.arg ∈ Icc 0 π := ⟨Complex.arg_nonneg_iff.2 (up_cl h e), Complex.arg_le_pi _⟩
  have a2 : w.arg ∈ Icc 0 π := ⟨Complex.arg_nonneg_iff.2 h, Complex.arg_le_pi _⟩
  by_contra hn
  have hn := not_le.1 hn
  have h5 : w' / w = (1 - 2 * π * w)⁻¹ := by rw [h2]; field_simp
  have h6 : 0 ≤ (w' / w).im := by
    rw [h5, Complex.inv_im]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    have : (1 - 2 * π * w).im = -(2 * π * w.im) := by simp
    rw [this, neg_neg]; positivity
  have h7 := arg_im h4
  have h8 : 0 < ‖w' / w‖ := norm_pos_iff.2 (div_ne_zero h3 h0)
  have h9 : ph (pt w) = -π := by
    by_contra h10
    have h11 : -π < ph (pt w) := lt_of_le_of_ne (by rw [ph_val e]; linarith [a1.1, a2.2]) (Ne.symm h10)
    have := Real.sin_neg_of_neg_of_neg_pi_lt hn h11
    nlinarith
  rw [ph_val e] at h9
  have b1 : w'.arg = 0 := by linarith [a1.1, a2.2]
  have b2 : w.arg = π := by linarith [a1.1, a2.2]
  obtain ⟨c1, c2⟩ := Complex.arg_eq_pi_iff.1 b2
  obtain ⟨c3, -⟩ := Complex.arg_eq_zero_iff.1 b1
  have c4 : w = (w.re : ℂ) := Complex.ext rfl (by simpa using c2)
  have c5 : w'.re = w.re / (1 - 2 * π * w.re) := by
    have h10 : w' = ((w.re / (1 - 2 * π * w.re) : ℝ) : ℂ) := by rw [h2]; push_cast; rw [← c4]
    exact (congrArg Complex.re h10).trans (Complex.ofReal_re _)
  have c6 : 0 < 1 - 2 * π * w.re := by nlinarith
  rw [c5] at c3
  exact absurd c3 (not_le.2 (div_neg_of_neg_of_pos c1 c6))

theorem icc_conv (v c : ℝ) : Convex ℝ (secantDomain (Icc v c)) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(convex_Icc v c) hx.1 hy.1 ha hb hab, (convex_Icc v c) hx.2.1 hy.2.1 ha hb hab, ?_⟩
  have hx1 : x.1 < x.2 := hx.2.2
  have hy1 : y.1 < y.2 := hy.2.2
  change a * x.1 + b * y.1 < a * x.2 + b * y.2
  rcases eq_or_lt_of_le ha with h | h
  · have hb' : b = 1 := by linarith
    subst hb'; rw [← h]; linarith
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx1 h) (mul_le_mul_of_nonneg_left hy1.le hb)

/-- The curve `B` runs along `up ∘ A` between `v` and `c`, with the clock `μ`. -/
structure Rides (A B : Curve) (v c : ℝ) (μ : ℝ → ℝ) : Prop where
  lt : v < c
  pos : 0 ≤ v
  one : c < 1
  cont : ContinuousOn μ (Icc v c)
  mono : StrictMonoOn μ (Icc v c)
  maps : MapsTo μ (Icc v c) (Ioo 0 1)
  run : ∀ r ∈ Icc v c, B.run r = up (A.run (μ r))

/-- **The normalised secants of the curve one turn up.** -/
theorem sec_up (hAs : A.Simple) (hAh : halfChord A) (hBs : B.Simple) (hBh : halfChord B) {v c t₀ t₁ : ℝ} {μ : ℝ → ℝ} (h : Rides A B v c μ)
    (hB : B.run c = realPt t₀) (h0 : t₀ < 0) (hA : A.run (μ c) = realPt t₁) (h1 : 0 < t₁) {α β : ℝ → ℝ → ℝ} (hα : SecantLift A α) (hβ : SecantLift B β) :
    ∀ u u', v ≤ u → u < u' → u' ≤ c → β u u' = α (μ u) (μ u') + ph (A.run (μ u)) + ph (A.run (μ u')) := by
  have hp := Real.pi_pos
  have hvI : v ∈ Icc v c := ⟨le_rfl, h.lt.le⟩
  have hcI : c ∈ Icc v c := ⟨h.lt.le, le_rfl⟩
  have hc0 : 0 < c := h.pos.trans_lt h.lt
  have hP : ∀ r ∈ Icc v c, ∃ w w' : ℂ, A.run (μ r) = pt w ∧ 0 ≤ w.im ∧ w ≠ 0 ∧ up (pt w) = pt w' ∧ B.run r = pt w' := fun r hr => by
    obtain ⟨w, e1, e2, e3⟩ := inner_pt hAs hAh (h.maps hr)
    have e4 : B.run r ≠ pole := fun e => (hr.2.trans_lt h.one).ne (hBs ⟨h.pos.trans hr.1, (hr.2.trans_lt h.one).le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hBh.2.1.symm))
    have e5 := N17_2Chart.pt_value e4
    exact ⟨w, value (B.run r), e1, e2, e3, by rw [← e1, ← h.run r hr, e5], e5.symm⟩
  have hph : ContinuousOn (fun r => ph (A.run (μ r))) (Icc v c) := fun r hr => by
    obtain ⟨w, w', e1, e2, e3, e4, -⟩ := hP r hr
    have k1 := ph_cont e2 e3 e4
    rw [← e1] at k1
    refine ContinuousWithinAt.comp (g := ph) (f := fun r => A.run (μ r)) (t := closure half) k1 ?_ fun s hs => hAh.2.2 ⟨_, Ioo_subset_Icc_self (h.maps hs), rfl⟩
    exact (N17_2Window.continuous_run A).continuousAt.comp_continuousWithinAt (h.cont r hr)
  have hd : ∀ q ∈ secantDomain (Icc v c), (μ q.1, μ q.2) ∈ secantDomain (Ico (0 : ℝ) 1) := fun q hq =>
    ⟨Ioo_subset_Ico_self (h.maps hq.1), Ioo_subset_Ico_self (h.maps hq.2.1), h.mono hq.1 hq.2.1 hq.2.2⟩
  have hd0 : secantDomain (Icc v c) ⊆ secantDomain (Ico (0 : ℝ) 1) := fun q hq =>
    ⟨⟨h.pos.trans hq.1.1, hq.1.2.trans_lt h.one⟩, ⟨h.pos.trans hq.2.1.1, hq.2.1.2.trans_lt h.one⟩, hq.2.2⟩
  have hcc : ContinuousOn (fun q : ℝ × ℝ => (μ q.1, μ q.2)) (secantDomain (Icc v c)) :=
    (h.cont.comp continuousOn_fst fun q hq => hq.1).prodMk (h.cont.comp continuousOn_snd fun q hq => hq.2.1)
  have e1 : ∀ q ∈ secantDomain (Icc v c), ArgOf (β q.1 q.2) (value (B.run q.2) - value (B.run q.1)) := fun q hq => hβ.1.2 q (hd0 hq)
  have e2 : ∀ q ∈ secantDomain (Icc v c), ArgOf (α (μ q.1) (μ q.2) + ph (A.run (μ q.1)) + ph (A.run (μ q.2))) (value (B.run q.2) - value (B.run q.1)) := fun q hq => by
    have k1 := hα.1.2 _ (hd q hq)
    obtain ⟨w₁, w₁', a1, -, a3, a4, a5⟩ := hP q.1 hq.1
    obtain ⟨w₂, w₂', b1, -, b3, b4, b5⟩ := hP q.2 hq.2.1
    obtain ⟨c1, c2⟩ := up_val a3 a4
    obtain ⟨c3, c4⟩ := up_val b3 b4
    have k2 := N27_3Fin.argOf_mul (N27_3Fin.argOf_mul k1 (ph_of a3 a4).2) (ph_of b3 b4).2
    rw [a1, b1, a5, b5]
    simp only [a1, b1] at k2
    convert k2 using 1
    show w₂' - w₁' = (w₂ - w₁) * (w₁' / w₁) * (w₂' / w₂)
    have g1 : w₁' / w₁ = (1 - 2 * π * w₁)⁻¹ := by rw [c2, div_right_comm, div_self a3, one_div]
    have g2 : w₂' / w₂ = (1 - 2 * π * w₂)⁻¹ := by rw [c4, div_right_comm, div_self b3, one_div]
    rw [g1, g2, c2, c4, div_sub_div _ _ c3 c1, show w₂ * (1 - 2 * (π : ℂ) * w₁) - (1 - 2 * π * w₂) * w₁ = w₂ - w₁ by ring, div_eq_mul_inv, mul_inv]
    ring
  have hdom : (v, c) ∈ secantDomain (Icc v c) := ⟨hvI, hcI, h.lt⟩
  -- the base pair
  have hbase : β v c = α (μ v) (μ c) + ph (A.run (μ v)) + ph (A.run (μ c)) := by
    obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff (e1 _ hdom) (e2 _ hdom)
    have k1 := (sec_before hBs hBh hβ ⟨hc0, h.one⟩ hB).2 h0 v ⟨h.pos, h.lt⟩
    have k2 := (sec_before hAs hAh hα (h.maps hcI) hA).1 h1 (μ v) ⟨(h.maps hvI).1.le, h.mono hvI hcI h.lt⟩
    obtain ⟨w, w', a1, a2, a3, a4, a5⟩ := hP v hvI
    have k3 : 0 ≤ ph (A.run (μ v)) := by rw [a1]; exact ph_nonneg a2 a3 a4
    have k4 : ph (A.run (μ c)) = π := by
      have h5 : up (pt (t₁ : ℂ)) = pt (t₀ : ℂ) := (congrArg up hA).symm.trans ((h.run c hcI).symm.trans hB)
      rw [hA]
      show ph (pt (t₁ : ℂ)) = π
      rw [ph_val h5, Complex.arg_ofReal_of_neg h0, Complex.arg_ofReal_of_nonneg h1.le, sub_zero]
    have k5 : ph (A.run (μ v)) ≤ π := by
      rw [a1, ph_val a4]; linarith [Complex.arg_le_pi w', Complex.arg_nonneg_iff.2 a2]
    simp only at hn
    unfold fullTurn at hn
    have h6 : (n : ℝ) < 2 := by nlinarith [k1.2, k2.1]
    have h7 : (-1 : ℝ) < n := by nlinarith [k1.1, k2.2]
    have h8 : n < 2 := by exact_mod_cast h6
    have h9 : -1 < n := by exact_mod_cast h7
    have h10 : n = 0 ∨ n = 1 := by omega
    rcases h10 with rfl | rfl
    · rw [Int.cast_zero, zero_mul] at hn; linarith
    · exfalso
      rw [Int.cast_one, one_mul] at hn
      have m1 : β v c = 2 * π := by linarith [k1.2, k2.1]
      have m2 : α (μ v) (μ c) = -π := by linarith [k1.2, k2.1]
      have m3 : ph (A.run (μ v)) = 0 := by linarith [k1.2, k2.1]
      have n1 := e1 _ hdom
      have n2 := hα.1.2 _ (hd _ hdom)
      simp only [m1, a5, hB] at n1
      simp only [m2, a1, hA] at n2
      have q1 : 0 < ((t₀ : ℂ) - w').re := by
        rw [show ((t₀ : ℂ) - w') = value (realPt t₀) - value (pt w') from rfl, arg_re n1, Real.cos_two_pi, mul_one]; exact norm_pos_iff.2 n1.1
      have q2 : ((t₀ : ℂ) - w').im = 0 := by
        rw [show ((t₀ : ℂ) - w') = value (realPt t₀) - value (pt w') from rfl, arg_im n1, Real.sin_two_pi, mul_zero]
      have q3 : ((t₁ : ℂ) - w).re < 0 := by
        rw [show ((t₁ : ℂ) - w) = value (realPt t₁) - value (pt w) from rfl, arg_re n2, Real.cos_neg, Real.cos_pi]
        have := norm_pos_iff.2 n2.1; linarith
      rw [Complex.sub_re, Complex.ofReal_re] at q1 q3
      rw [Complex.sub_im, Complex.ofReal_im] at q2
      have q4 : w'.arg = π := Complex.arg_eq_pi_iff.2 ⟨by linarith, by linarith⟩
      rw [a1, ph_val a4, q4] at m3
      have q5 := (Complex.arg_eq_pi_iff.1 (by linarith : w.arg = π)).1
      linarith
  intro u u' hu huu hu1
  exact N27_1Fin.lift_unique (X := ℝ × ℝ) (S := secantDomain (Icc v c)) (a := fun q => β q.1 q.2)
    (b := fun q => α (μ q.1) (μ q.2) + ph (A.run (μ q.1)) + ph (A.run (μ q.2))) (icc_conv v c).isPreconnected (hβ.1.1.mono hd0)
    (((hα.1.1.comp hcc hd).add (hph.comp continuousOn_fst fun q hq => hq.1)).add (hph.comp continuousOn_snd fun q hq => hq.2.1)) e1 e2 hdom hbase (u, u')
    ⟨⟨hu, huu.le.trans hu1⟩, ⟨hu.trans huu.le, hu1⟩, huu⟩

end IGBlueprint.Lib.N72_8Fin.Dck
