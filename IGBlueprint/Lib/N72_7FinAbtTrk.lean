import IGBlueprint.Lib.N72_7FinAbtAng

/-!
# Node 72.7, `AbvTurn`: the secants along an access path

`track`: if a curve from `0` is `-1/F (ω u)` for a path `ω` in the closed half-plane which comes from `i ∞` to the real point `s`, then its secant to the point at `s`
is `kap F J s (ω u)` at every time where `ω u` is in the open half-plane. No extra turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N4_2 (dd)
open IGBlueprint.Lib.N72_6Fin (dd_ne up_sub)
open IGBlueprint.Lib.N47_2FinLaw (near ar0 ar0_argOf ar0_mem ar0_cont argMul argDiv argInv)
open QuantumZipper (Hbar)

variable {F : ℂ → ℂ} {θ : ℂ → ℝ} {J : ℂ → ℂ → ℝ}

theorem ne_of_H {v : ℂ} (hv : v ∈ H) : v ≠ 0 := fun e => by rw [e] at hv; exact lt_irrefl (0:ℝ) hv

theorem ar_F_cont (h : Plate F θ) : ContinuousOn (fun w => ar0 (F w)) H := fun w hw =>
  (ar0_cont (le_of_lt (show 0 < (F w).im from h.up hw)) (ne_of_H (h.up hw))).comp_continuousWithinAt ((h.cont w (up_sub hw)).mono fun _ => up_sub)

theorem kap_cont (h : Plate F θ) (j1 : ContinuousOn (Function.uncurry J) (Hbar ×ˢ H)) {s : ℂ} (hs : s.im = 0) : ContinuousOn (kap F J s) H := by
  have c1 : ContinuousOn (fun w => J s w) H := j1.comp (f := fun w : ℂ => (s, w)) (by fun_prop) fun w hw => ⟨hs.ge, hw⟩
  have c2 : ContinuousOn (fun w => ar0 (w - s)) H := fun w hw => by
    have h1 : w - s ∈ H := by show 0 < (w - s).im; rw [Complex.sub_im, hs, sub_zero]; exact hw
    exact ContinuousAt.comp_continuousWithinAt (g := ar0) (f := fun w => w - s) (ar0_cont (le_of_lt (show 0 < (w - s).im from h1)) (ne_of_H h1)) (by fun_prop)
  exact (((c1.sub continuousOn_const).sub (ar_F_cont h)).add c2).add continuousOn_const

theorem up_add {w : ℂ} (hw : w ∈ Hbar) {ε : ℝ} (hε : 0 < ε) : w + ε * Complex.I ∈ H := by
  show 0 < (w + ε * Complex.I).im
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  exact add_pos_of_nonneg_of_pos hw hε

/-- **The secants along the access path.** -/
theorem track (h : Cov F θ) (j1 : ContinuousOn (Function.uncurry J) (Hbar ×ˢ H)) (j2 : ∀ z ∈ Hbar, ∀ w ∈ H, ArgOf (J z w) (dd F z w))
    (j3 : ∀ w ∈ H, J w w = θ w) {b : ℝ → ℂ} {α : ℝ → ℝ → ℝ} (hα : liftedSecants (Ico 0 1) b α) (h0 : b 0 = 0) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hα0 : α 0 t ∈ Icc 0 π) {ω : ℝ → ℂ} (w1 : ContinuousOn ω (Ioc 0 t)) (w2 : ∀ u ∈ Ioc 0 t, ω u ∈ Hbar)
    (w3 : ∀ u ∈ Ioc 0 t, F (ω u) ≠ 0 ∧ b u = -(F (ω u))⁻¹) (w4 : ∀ R : ℝ, ∃ δ > 0, ∀ u ∈ Ioo 0 δ, R < (ω u).im) (hs : (ω t).im = 0) (hF : F (ω t) ∈ H) :
    ∀ u ∈ Ioo 0 t, ω u ∈ H → α u t = kap F J (ω t) (ω u) := by
  intro u₁ hu₁ hwu
  have hpi := Real.pi_gt_three
  set s := ω t with hsd
  have htm : t ∈ Ioc 0 t := ⟨ht.1, le_rfl⟩
  have hsH : s ∈ Hbar := hs.ge
  have hbt : b t = -(F s)⁻¹ := (w3 t htm).2
  have hdom : ∀ u ∈ Ico 0 t, (u, t) ∈ secantDomain (Ico (0:ℝ) 1) := fun u hu => ⟨⟨hu.1, hu.2.trans ht.2⟩, ⟨ht.1.le, ht.2⟩, hu.2⟩
  have cα : ContinuousOn (fun u => α u t) (Ico 0 t) := hα.1.comp (f := fun u : ℝ => (u, t)) (by fun_prop) hdom
  have aα : ∀ u ∈ Ico 0 t, ArgOf (α u t) (b t - b u) := fun u hu => hα.2 _ (hdom u hu)
  -- the start
  have e0 : α 0 t = π - ar0 (F s) := by
    have h1 := aα 0 ⟨le_rfl, ht.1⟩
    rw [h0, sub_zero, hbt] at h1
    refine N29_1.arg_close_eq h1 (inv_arg hF) ?_
    have h2 := ar0_mem (le_of_lt (show 0 < (F s).im from hF))
    have h3 : 0 < ar0 (F s) := by
      rw [show ar0 (F s) = (F s).arg from N47_2FinLaw.ar0_eq_arg (le_of_lt (show 0 < (F s).im from hF)) (ne_of_H hF)]
      exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (le_of_lt (show 0 < (F s).im from hF))) fun e =>
        absurd (Complex.arg_eq_zero_iff.1 e.symm).2 (ne_of_gt (show 0 < (F s).im from hF))
    unfold fullTurn
    rw [abs_lt]; constructor <;> linarith [h2.1, h2.2, hα0.1, hα0.2]
  obtain ⟨R, hR0, hR⟩ := kap_far h j1 j2 j3 hsH (show (0:ℝ) < 1 by norm_num)
  obtain ⟨δ₁, hδ₁, hw4⟩ := w4 R
  obtain ⟨δ₂, hδ₂, hc0⟩ := Metric.continuousWithinAt_iff.1 (cα 0 ⟨le_rfl, ht.1⟩) 1 one_pos
  set δ := min (min δ₁ δ₂) u₁ / 2 with hδd
  have hm : 0 < min (min δ₁ δ₂) u₁ := lt_min (lt_min hδ₁ hδ₂) hu₁.1
  have hδ : 0 < δ := half_pos hm
  have d1 : δ < δ₁ := (half_lt_self hm).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : δ < δ₂ := (half_lt_self hm).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : δ < u₁ := (half_lt_self hm).trans_le (min_le_right _ _)
  set K := Icc δ u₁ with hK
  have hKt : ∀ u ∈ K, u ∈ Ioo 0 t := fun u hu => ⟨hδ.trans_le hu.1, hu.2.trans_lt hu₁.2⟩
  have cω : ContinuousOn ω K := w1.mono fun u hu => ⟨(hKt u hu).1, (hKt u hu).2.le⟩
  have hω : ∀ u ∈ K, ω u ∈ Hbar := fun u hu => w2 u ⟨(hKt u hu).1, (hKt u hu).2.le⟩
  -- the quotient
  set w : ℝ × ℝ → ℂ := fun p => ω p.2 + p.1 * Complex.I with hw
  set q : ℝ × ℝ → ℂ := fun p => (-(F s)⁻¹ - -(F (w p))⁻¹) / (b t - b p.2) with hq
  have hS : IsCompact (Icc (0:ℝ) 1 ×ˢ K) := isCompact_Icc.prod isCompact_Icc
  have cw : ContinuousOn w (Icc (0:ℝ) 1 ×ˢ K) := (cω.comp continuousOn_snd fun p hp => hp.2).add (by fun_prop)
  have hwH : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, w p ∈ Hbar := fun p hp => by
    show 0 ≤ (ω p.2 + p.1 * Complex.I).im
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    exact add_nonneg (hω _ hp.2) hp.1.1
  have hFw : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, F (w p) ≠ 0 := fun p hp => by
    rcases hp.1.1.eq_or_lt with e | e
    · have : w p = ω p.2 := by rw [hw]; simp only [← e]; simp
      rw [this]; exact (w3 _ ⟨(hKt _ hp.2).1, (hKt _ hp.2).2.le⟩).1
    · exact ne_of_H (h.plate.up (up_add (hω _ hp.2) e))
  have hbu : ∀ u ∈ K, b t - b u ≠ 0 := fun u hu => (aα u ⟨(hKt u hu).1.le, (hKt u hu).2⟩).1
  have cF : ContinuousOn (fun u => F (ω u)) K := h.plate.cont.comp cω hω
  have cb : ContinuousOn b K := (cF.inv₀ fun u hu => (w3 u ⟨(hKt u hu).1, (hKt u hu).2.le⟩).1).neg.congr fun u hu =>
    (w3 u ⟨(hKt u hu).1, (hKt u hu).2.le⟩).2
  have cq : ContinuousOn q (Icc (0:ℝ) 1 ×ˢ K) :=
    (continuousOn_const.sub ((h.plate.cont.comp cw hwH).inv₀ hFw).neg).div (continuousOn_const.sub (cb.comp continuousOn_snd fun p hp => hp.2)) fun p hp => hbu _ hp.2
  have q0 : ∀ u ∈ K, q (0, u) = 1 := fun u hu => by
    have e1 : w (0, u) = ω u := by simp [hw]
    simp only [hq]
    rw [e1, ← hbt, ← (w3 u ⟨(hKt u hu).1, (hKt u hu).2.le⟩).2, div_self (hbu u hu)]
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 (hS.uniformContinuousOn_of_continuous cq) 1 one_pos
  have qre : ∀ ε ∈ Ioo 0 (min η 1), ∀ u ∈ K, 0 < (q (ε, u)).re := fun ε hε u hu' => by
    have h1 := hu (ε, u) ⟨⟨hε.1.le, hε.2.le.trans (min_le_right _ _)⟩, hu'⟩ (0, u) ⟨⟨le_rfl, zero_le_one⟩, hu'⟩ (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hε.1, max_eq_left hε.1.le]
      exact hε.2.trans_le (min_le_left _ _))
    rw [q0 u hu', dist_eq_norm] at h1
    exact re_pos h1
  have hsw : ∀ {ε u : ℝ}, 0 < ε → u ∈ K → s ≠ ω u + ε * Complex.I := fun {ε u} hε hu e => by
    have h1 : 0 < (ω u + ε * Complex.I).im := up_add (hω u hu) hε
    rw [← e, hs] at h1; exact lt_irrefl _ h1
  have key : ∀ ε ∈ Ioo 0 (min η 1), kap F J s (ω u₁ + ε * Complex.I) - α u₁ t = (q (ε, u₁)).arg := fun ε hε => by
    have hin : ∀ u ∈ K, (ε, u) ∈ Icc (0:ℝ) 1 ×ˢ K := fun u hu => ⟨⟨hε.1.le, hε.2.le.trans (min_le_right _ _)⟩, hu⟩
    refine near (S := K) isPreconnected_Icc (D := fun u => kap F J s (ω u + ε * Complex.I) - α u t) (q := fun u => q (ε, u)) ?_ ?_ ?_ (qre ε hε)
      (x₀ := δ) ⟨le_rfl, d3.le⟩ ?_ u₁ ⟨d3.le, le_rfl⟩
    · exact ((kap_cont h.plate j1 hs).comp (cω.add continuousOn_const) fun u hu => up_add (hω u hu) hε.1).sub
        (cα.mono fun u hu => ⟨(hKt u hu).1.le, (hKt u hu).2⟩)
    · exact cq.comp (f := fun u : ℝ => (ε, u)) (by fun_prop) hin
    · intro u hu
      exact argDiv (kap_lift j2 hsH (up_add (hω u hu) hε.1) (hsw hε.1 hu) (ne_of_H hF) (hFw _ (hin u hu))) (aα u ⟨(hKt u hu).1.le, (hKt u hu).2⟩)
    · have a1 := hR (ω δ + ε * Complex.I) (by
        rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]; linarith [hw4 δ ⟨hδ, d1⟩, hε.1])
      have a2 := hc0 (x := δ) ⟨hδ.le, d3.trans hu₁.2⟩ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; exact d2)
      rw [Real.dist_eq, e0] at a2
      show |kap F J s (ω δ + ε * Complex.I) - α δ t| < _
      rw [abs_lt] at a1 a2 ⊢
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  -- the limit
  have hu1K : u₁ ∈ K := ⟨d3.le, le_rfl⟩
  have hne : (𝓝[>] (0:ℝ)).NeBot := inferInstance
  have t0 : Tendsto (fun ε : ℝ => ω u₁ + ε * Complex.I) (𝓝[>] 0) (𝓝 (ω u₁)) := by
    have : Continuous fun ε : ℝ => ω u₁ + ε * Complex.I := by fun_prop
    have h1 := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (fun ε : ℝ => kap F J s (ω u₁ + ε * Complex.I) - α u₁ t) (𝓝[>] 0) (𝓝 (kap F J s (ω u₁) - α u₁ t)) :=
    (((kap_cont h.plate j1 hs).continuousAt (N59_2Fin.isOpen_uh.mem_nhds hwu)).tendsto.comp t0).sub_const _
  have t2 : Tendsto (fun ε : ℝ => (q (ε, u₁)).arg) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousWithinAt (fun ε : ℝ => q (ε, u₁)) (Icc 0 1) 0 :=
      (cq.comp (f := fun ε : ℝ => (ε, u₁)) (by fun_prop) fun ε hε => ⟨hε, hu1K⟩) 0 ⟨le_rfl, zero_le_one⟩
    have h2 : Tendsto (fun ε : ℝ => q (ε, u₁)) (𝓝[>] 0) (𝓝 1) := by
      rw [← q0 u₁ hu1K]
      exact h1.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self))
    have h3 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h2
    rwa [Complex.arg_one] at h3
  have t3 := t2.congr' (f₂ := fun ε : ℝ => kap F J s (ω u₁ + ε * Complex.I) - α u₁ t) (by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min η 1 from lt_min hη one_pos)] with ε hε using (key ε hε).symm)
  have := tendsto_nhds_unique t1 t3
  linarith

end IGBlueprint.Lib.N72_7Fin.Abt
