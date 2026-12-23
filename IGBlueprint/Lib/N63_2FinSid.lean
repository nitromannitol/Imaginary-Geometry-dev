import IGBlueprint.Lib.N63_2FinDefs
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N62_8FinDetHgt

/-!
# Node 63.2: the side of a shore

A flattening of the wall is read in the half disc at the record. `shore_flat`: its turn is one integer. `shore_out`: the branch of the
outgoing arm of the wall. `arrivals`: the arriving arm is, near the visit, the image of the end of the record passage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_2Fin
open IGBlueprint IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N28_2Fin (IsPath arc arc_start arc_finish)
open IGBlueprint.Lib.N27_3Fin (pairLift_mono pairLift_comp pairLift_add)

variable {a b Y : Passage} {e s : Side} {f : SphereMap} {L : ℂ → ℂ → ℝ} {x c r r₀ t v k : ℝ} {ω : ℝ → ℝ} {fl : Flattening}

theorem im_base {z : ℂ} (hz : z ∈ base r) : 0 ≤ z.im := hz.1

theorem shift_mem {z : ℂ} (hz : z ∈ base r) : (x : ℂ) + z ∈ closure H :=
  N29_7Fin.mem_clH.2 (by have := im_base hz; simpa using this)

theorem Shore.zero_mem (hS : Shore a e f L x c r ω) : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith [hS.pos], hS.pos⟩

theorem Shore.at_zero (hS : Shore a e f L x c r ω) : localCoord f (x : ℂ) = a.pos (ω 0) := by
  have := hS.mem 0 hS.zero_mem
  rwa [Complex.ofReal_zero, add_zero] at this

/-- The flattened chart in the half disc. -/
def flatAt (fl : Flattening) (f : SphereMap) (e : Side) (x : ℝ) (z : ℂ) : ℂ := (e.opp.sign : ℂ) * fl.F (localCoord f (x + z))

theorem flatAt_im (z : ℂ) : (flatAt fl f e x z).im = e.opp.sign * (fl.F (localCoord f (x + z))).im := Complex.im_ofReal_mul _ _

theorem flatAt_re (z : ℂ) : (flatAt fl f e x z).re = e.opp.sign * (fl.F (localCoord f (x + z))).re := Complex.re_ofReal_mul _ _

/-- **The number of turns of a flattening at a shore.** -/
theorem shore_flat (hS : Shore a e f L x c r ω) (hL : PairLift (closure H) (localCoord f) L) (hf : fl.straight a (ω 0)) :
    ∃ r' ∈ Ioc 0 r, ∃ m : ℤ,
      (∀ y ∈ Ioo (-r') r', y ≠ 0 → L x (x + (y : ℝ)) + fl.L (a.pos (ω 0)) (a.pos (ω y)) + e.opp.select π 0 = m * fullTurn) ∧
      ∀ z ∈ base r', (0 < z.im → 0 < (flatAt fl f e x z).im) ∧ 0 ≤ (flatAt fl f e x z).im ∧
        (z ≠ 0 → L x (x + z) + fl.L (a.pos (ω 0)) (localCoord f (x + z)) + e.opp.select π 0 + z.arg =
          (flatAt fl f e x z).arg + m * fullTurn) := by
  obtain ⟨h1, h2, N, hN, h3, h4⟩ := hf
  have h0I := hS.zero_mem
  have hs0 := hS.at_zero
  obtain ⟨r₁, hr, hr1, hrN⟩ : ∃ r₁ > 0, r₁ ≤ r ∧ ∀ y ∈ Ioo (-r₁) r₁, ω y ∈ N := by
    have h5 := hS.time.continuousAt (Ioo_mem_nhds h0I.1 h0I.2)
    obtain ⟨ε, he, h6⟩ := Metric.eventually_nhds_iff.1 (h5.eventually hN)
    refine ⟨min ε r, lt_min he hS.pos, min_le_right _ _, fun y hy => h6 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hy.1, min_le_left ε r], hy.2.trans_le (min_le_left _ _)⟩
  have hsub : Ioo (-r₁) r₁ ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith) hr1
  have hP0 : PairLift (base r) (fun z : ℂ => localCoord f (x + z)) fun z w => L (x + z) (x + w) := by
    refine ⟨hL.1.comp (f := fun p : ℂ × ℂ => ((x : ℂ) + p.1, (x : ℂ) + p.2)) (by fun_prop) fun p hp =>
      ⟨shift_mem hp.1, shift_mem hp.2.1, fun h => hp.2.2 (add_left_cancel h)⟩, fun z hz w hw hzw => ?_⟩
    have := hL.2 _ (shift_mem (x := x) hz) _ (shift_mem (x := x) hw) fun h => hzw (add_left_cancel h)
    rwa [add_sub_add_left_eq_sub] at this
  have hP := pairLift_sign (pairLift_mono (pairLift_comp hP0 hS.cont h1 (mapsTo_univ _ _)) (base_mono hr1)) e.opp
  have hre : ∀ y ∈ Ioo (-r₁) r₁, (flatAt fl f e x (y : ℝ)).im = 0 := fun y hy => by
    rw [flatAt_im, hS.mem y (hsub hy), h4 _ (hrN y hy), mul_zero]
  have hc : ContinuousOn (flatAt fl f e x) (base r₁) :=
    continuousOn_const.mul (fl.F.continuous.comp_continuousOn (hS.cont.mono (base_mono hr1)))
  have hm : StrictMonoOn (fun y : ℝ => (flatAt fl f e x y).re) (Ioo (-r₁) r₁) := fun y hy y' hy' hyy => by
    have h5 := hS.mono (hsub hy) (hsub hy') hyy
    simp only [flatAt_re, hS.mem y (hsub hy), hS.mem y' (hsub hy')]
    cases e <;> simp only [Side.opp, Side.sign] at h5 ⊢
    · have := h3 (hrN y hy) (hrN y' hy') (by linarith)
      simp only at this; linarith
    · have := h3 (hrN y' hy') (hrN y hy) (by linarith)
      simp only at this; linarith
  have hG0 : flatAt fl f e x 0 = 0 := by unfold flatAt; rw [add_zero, hs0, h2, mul_zero]
  obtain ⟨m, hm1, r', hr', hm2⟩ := half_turn hr hP hc hG0 hre hm
  refine ⟨r', ⟨hr'.1, hr'.2.trans hr1⟩, m, fun y hy hy0 => ?_, fun z hz => ⟨(hm2 z hz).1, ?_, fun hz0 => ?_⟩⟩
  · have hy' := Ioo_subset_Ioo (neg_le_neg hr'.2) hr'.2 hy
    have h5 := hm1 0 ⟨by linarith, hr⟩ y hy' (Ne.symm hy0)
    simp only [Complex.ofReal_zero, add_zero] at h5
    rwa [hs0, hS.mem y (hsub hy')] at h5
  · rcases (im_base hz).eq_or_lt with h5 | h5
    · have e1 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h5.symm
      have h6 : z.re ∈ Ioo (-r₁) r₁ := by
        have h7 : ‖z‖ < r₁ := hz.2.trans_le hr'.2
        rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h7
        exact h7
      rw [e1, hre _ h6]
    · exact ((hm2 z hz).1 h5).le
  · have h5 := (hm2 z hz).2 hz0
    simp only [add_zero] at h5
    rwa [hs0] at h5

/-- Times near the visit are read at points near the record. -/
theorem shore_onto (hS : Shore a e f L x c r ω) {r' : ℝ} (hr' : r' ∈ Ioc 0 r) :
    ∀ᶠ u in 𝓝 (ω 0), ∃ y ∈ Ioo (-r') r', ω y = u := by
  have hsub : Icc (-(r' / 2)) (r' / 2) ⊆ Ioo (-r) r := fun y hy =>
    ⟨by linarith [hy.1, hr'.1, hr'.2], by linarith [hy.2, hr'.1, hr'.2]⟩
  have h0 : -(r' / 2) ≤ r' / 2 := by linarith [hr'.1]
  have m1 : -(r' / 2) ∈ Ioo (-r) r := hsub ⟨le_rfl, h0⟩
  have m2 : r' / 2 ∈ Ioo (-r) r := hsub ⟨h0, le_rfl⟩
  have a1 := hS.mono m1 hS.zero_mem (by linarith [hr'.1])
  have a2 := hS.mono hS.zero_mem m2 (by linarith [hr'.1])
  have hin : ∀ y ∈ Icc (-(r' / 2)) (r' / 2), y ∈ Ioo (-r') r' := fun y hy =>
    ⟨by linarith [hy.1, hr'.1], by linarith [hy.2, hr'.1]⟩
  cases e <;> simp only [Side.opp, Side.sign] at a1 a2
  · filter_upwards [Ioo_mem_nhds (a := ω (-(r' / 2))) (b := ω (r' / 2)) (by linarith) (by linarith)] with u hu
    obtain ⟨y, hy, h⟩ := intermediate_value_Icc h0 (hS.time.mono hsub) (Ioo_subset_Icc_self hu)
    exact ⟨y, hin y hy, h⟩
  · filter_upwards [Ioo_mem_nhds (a := ω (r' / 2)) (b := ω (-(r' / 2))) (by linarith) (by linarith)] with u hu
    obtain ⟨y, hy, h⟩ := intermediate_value_Icc' h0 (hS.time.mono hsub) (Ioo_subset_Icc_self hu)
    exact ⟨y, hin y hy, h⟩

/-- **The branch of the outgoing arm of the wall.** -/
theorem shore_out (hS : Shore a e f L x c r ω) (hL : PairLift (closure H) (localCoord f) L) {r' : ℝ} (hr' : r' ∈ Ioc 0 r) {m : ℤ}
    (hm : ∀ y ∈ Ioo (-r') r', y ≠ 0 →
      L x (x + (y : ℝ)) + fl.L (a.pos (ω 0)) (a.pos (ω y)) + e.opp.select π 0 = m * fullTurn) :
    ∀ᶠ u in 𝓝[>] (ω 0), fl.angle a (ω 0) u = m * fullTurn - e.opp.select π 0 + c := by
  filter_upwards [(shore_onto hS hr').filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u ⟨y, hy, hyu⟩ hu
  have hu : ω 0 < u := hu
  have hsub : Ioo (-r') r' ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith [hr'.2]) hr'.2
  have hy0 : y ≠ 0 := fun h => by rw [h] at hyu; exact hu.ne hyu
  subst hyu
  have h1 : a.arg (ω 0) (ω y) = L x (x + (y : ℝ)) + c := by
    rcases lt_or_gt_of_ne hy0 with h | h
    · have := hS.arg y (hsub hy) 0 hS.zero_mem h
      rw [min_eq_right hu.le, max_eq_left hu.le, Complex.ofReal_zero, add_zero] at this
      rw [this, (hL.2 _ (N29_7Fin.mem_clH.2 (by simp)) _ (N29_7Fin.ofReal_clH x) (by simpa using hy0)).2]
    · have := hS.arg 0 hS.zero_mem y (hsub hy) h
      rwa [min_eq_left hu.le, max_eq_right hu.le, Complex.ofReal_zero, add_zero] at this
  unfold Flattening.angle
  rw [h1]
  linear_combination hm y hy hy0

/-- The end of the record passage in the chart. -/
theorem arc_image {u : ℝ} (hut : u < t) (hb : ContinuousOn b.pos (Icc u t))
    (hr : ∀ q ∈ Icc u t, b.pos q - x ∈ base r) (hS : Shore a e f L x c r ω) :
    ContinuousOn (fun q => localCoord f (b.pos q)) (Icc u t) ∧
      (b.piece u t).map f = arc (fun q => localCoord f (b.pos q)) u t := by
  have hadd : ∀ z : ℂ, (x : ℂ) + (z - x) = z := fun z => by ring
  have h1 : ContinuousOn (fun q => localCoord f (b.pos q)) (Icc u t) :=
    (hS.cont.comp (hb.sub continuousOn_const) hr).congr fun q _ => (congrArg (localCoord f) (hadd _)).symm
  have hm : MapsTo (fun p : ℝ => u + (t - u) * p) (Icc 0 1) (Icc u t) := fun p hp =>
    ⟨by nlinarith [hp.1], by nlinarith [hp.2]⟩
  have hw : Continuous fun p : ℝ => u + (t - u) * p := by fun_prop
  have hfin : ∀ q ∈ Icc u t, f (pt (b.pos q)) = pt (localCoord f (b.pos q)) := fun q hq => by
    have := hS.fin _ (hr q hq); rwa [hadd] at this
  refine ⟨h1, ?_⟩
  show (Curve.ofFun fun p => pt (b.pos (u + (t - u) * p))).map f = Curve.ofFun fun p => pt (localCoord f (b.pos (u + (t - u) * p)))
  have c1 : ContinuousOn (fun p => pt (b.pos (u + (t - u) * p))) (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn (hb.comp hw.continuousOn hm)
  have c2 : ContinuousOn (fun p => pt (localCoord f (b.pos (u + (t - u) * p)))) (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn (h1.comp hw.continuousOn hm)
  rw [N62_7Fin.map_ofFun c1 (c2.congr fun p hp => hfin _ (hm hp))]
  exact N62_7Fin.ofFun_congr c2 fun p hp => (hfin _ (hm hp)).symm

theorem arc_points {α β : ℝ → ℂ} {p q : ℝ} {u v : ℝ} (h1 : p < q) (h2 : u < v) (ha : ContinuousOn α (Icc p q))
    (hb : ContinuousOn β (Icc u v)) (h : arc α p q = arc β u v) : α '' Icc p q = β '' Icc u v := by
  have e1 := N27_4Fin.trace_piece (a := ⟨univ, α, fun _ _ => 0, 0⟩) h1 ha
  have e2 := N27_4Fin.trace_piece (a := ⟨univ, β, fun _ _ => 0, 0⟩) h2 hb
  have e3 : pt '' (α '' Icc p q) = pt '' (β '' Icc u v) := by
    rw [← e1, ← e2]; exact congrArg Curve.trace h
  exact OnePoint.coe_injective.image_injective e3

/-- **The arriving arm near the visit.** -/
theorem arrivals {R : ℝ → ℝ → Prop} (hS : Shore a e f L x c r ω) (hY : IsPath Y) (hrec : b.directedRecord r₀ t x e)
    (hv : Y.localArc v) (hpt : pt (Y.pos v) = f (pt (b.pos t)))
    (hev : ∀ᶠ u in 𝓝[<] t, ∃ p ∈ Y.I, p < v ∧ (b.piece u t).map f = Y.piece p v ∧ R u p) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : ρ ∈ Ioc 0 r) :
    ∀ᶠ u in 𝓝[<] t, u ∈ Ico r₀ t ∧ ∃ p, v - δ < p ∧ p < v ∧ R u p ∧ Y.pos p = localCoord f (b.pos u) ∧ b.pos u - x ∈ base ρ ∧
      ∀ q ∈ Icc p v, ∃ z ∈ base ρ, Y.pos q = localCoord f (x + z) := by
  obtain ⟨hrt, hbc, -, -, hbt, hbm, -, -⟩ := hrec
  have hadd : ∀ z : ℂ, (x : ℂ) + (z - x) = z := fun z => by ring
  have hvI : v ∈ Y.I := by obtain ⟨d, hd, hI, -⟩ := hv; exact hI ⟨by linarith, by linarith⟩
  obtain ⟨d, hd, hdI, hdc, hdi, -⟩ := hv
  set v₁ := v - min d (δ / 2) with hv₁
  have hmin : 0 < min d (δ / 2) := lt_min hd (half_pos hδ)
  have hv1 : v₁ < v := by linarith
  have hv1d : v₁ ∈ Icc (v - d) (v + d) := ⟨by linarith [min_le_left d (δ / 2)], by linarith⟩
  have hne : Y.pos v₁ ≠ Y.pos v := fun h => hv1.ne (hdi hv1d ⟨by linarith, by linarith⟩ h)
  have hYv : Y.pos v = localCoord f (x + ((0 : ℝ) : ℂ)) := by
    have := congrArg value hpt
    rw [hbt] at this
    rw [Complex.ofReal_zero, add_zero]; exact this
  have hx0 : b.pos t - x = 0 := by rw [hbt, sub_self]
  have hcb : Tendsto (fun q => b.pos q - (x : ℂ)) (𝓝[Icc r₀ t] t) (𝓝 0) := by
    have h1 : Tendsto (fun q => b.pos q - (x : ℂ)) (𝓝[Icc r₀ t] t) (𝓝 (b.pos t - x)) :=
      (hbc t ⟨hrt.le, le_rfl⟩).tendsto.sub_const (x : ℂ)
    rwa [hx0] at h1
  have h0b : (0 : ℂ) ∈ base r := ⟨by simp, by simpa using hS.pos⟩
  have e1 : ∀ᶠ q in 𝓝[Icc r₀ t] t, b.pos q - x ∈ base ρ := by
    have h1 : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < ρ := by
      have := (continuous_norm (E := ℂ)).tendsto 0
      rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds hρ.1)
    filter_upwards [hcb.eventually h1, self_mem_nhdsWithin] with q h2 h3
    exact ⟨by have := im_nonneg (hbm h3); simpa using this, h2⟩
  have e2 : ∀ᶠ q in 𝓝[Icc r₀ t] t, localCoord f (b.pos q) ≠ Y.pos v₁ := by
    have h1 : Tendsto (fun q => b.pos q - (x : ℂ)) (𝓝[Icc r₀ t] t) (𝓝[base r] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hcb, e1.mono fun q h => base_mono hρ.2 h⟩
    have h2 : Tendsto (fun q => localCoord f (x + (b.pos q - x))) (𝓝[Icc r₀ t] t) (𝓝 (localCoord f (x + 0))) :=
      (hS.cont 0 h0b).tendsto.comp h1
    simp only [hadd] at h2
    refine h2.eventually_ne ?_
    rw [Complex.ofReal_zero] at hYv
    rw [← hYv]; exact hne.symm
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 (e1.and e2)
  have hlast : max r₀ (t - ε) < t := max_lt hrt (by linarith)
  filter_upwards [hev, Ioo_mem_nhdsLT hlast] with u ⟨p, hpI, hpv, hpc, hR⟩ hu
  have hur : r₀ < u := (le_max_left _ _).trans_lt hu.1
  have hue : t - ε < u := (le_max_right _ _).trans_lt hu.1
  have hq : ∀ q ∈ Icc u t, b.pos q - x ∈ base ρ ∧ localCoord f (b.pos q) ≠ Y.pos v₁ := fun q hq =>
    h3 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2], hur.le.trans hq.1, hq.2⟩
  obtain ⟨c1, c2⟩ := arc_image hu.2 (hbc.mono (Icc_subset_Icc_left hur.le)) (fun q h => base_mono hρ.2 (hq q h).1) hS
  have cY : ContinuousOn Y.pos (Icc p v) := hY.contIcc hpI hvI
  rw [c2] at hpc
  have himg := arc_points hu.2 hpv c1 cY hpc
  refine ⟨⟨hur.le, hu.2⟩, p, ?_, hpv, hR, (arc_start hu.2.le hpv.le c1 cY hpc).symm, (hq u ⟨le_rfl, hu.2.le⟩).1, fun q hq' => ?_⟩
  · by_contra hcon
    have h4 : v₁ ∈ Icc p v := ⟨by linarith [not_lt.1 hcon, min_le_right d (δ / 2)], hv1.le⟩
    obtain ⟨q, h5, h6⟩ := himg.symm ▸ mem_image_of_mem Y.pos h4
    exact (hq q h5).2 h6
  · obtain ⟨q₁, h5, h6⟩ := himg.symm ▸ mem_image_of_mem Y.pos hq'
    exact ⟨_, (hq q₁ h5).1, by rw [hadd]; exact h6.symm⟩

end IGBlueprint.Lib.N63_2Fin
