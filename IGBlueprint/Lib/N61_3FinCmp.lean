import IGBlueprint.Lib.N61_3FinCap
import IGBlueprint.Lib.N37_3Cut
import IGBlueprint.Lib.N4_1MeanExpansion
import IGBlueprint.Lib.N30_2FinReflect
import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N29_12FinFlow
import IGBlueprint.Lib.N37_3AwayU
import IGBlueprint.Lib.N25_2Plane

/-!
# Node 61.3, `ShiftStep`: the comparison field in the half-plane

`Bw g m M w`: the word `w` has no marks in the interval `Bk g m M` except `0`. For two such words the difference of the means vanishes on the
interval (`diff_lim`), and the heights agree there (`match_words`). `psi p`: the cut-off function of the cap `p`. `cmp_law`: the field minus the
difference of the means, cut off outside the cap, has a law equivalent to the law of the second word (Cameron and Martin).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_2Fin (pos ang)
open IGBlueprint.Lib.N37_3Mu
open IGBlueprint.Lib.N37_3 (oddExt realDom equivalent_cap_shift contDiffAt_oddExt oddExt_real oddExt_of_pos)

variable {g m M K : ℝ} {p : Prm} {w w' : Word}

/-- A word without marks in the interval. -/
structure Bw (g m M : ℝ) (w : Word) : Prop where
  ord : w.ordered
  L : ∀ i, w.xL i ≤ pos (up g) (M - g)
  R : ∀ i, pos (up g) (m + 2 * π - g) ≤ w.xR i

theorem arg_lim {t x : ℝ} (h : t ≠ x) : Tendsto (fun z : ℂ => (z - x).arg) (𝓝[H] (t : ℂ)) (𝓝 (if t < x then π else 0)) := by
  have h1 : Tendsto (fun z : ℂ => z - x) (𝓝[H] (t : ℂ)) (𝓝[{z : ℂ | 0 ≤ z.im}] ((t - x : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩
    · have : Tendsto (fun z : ℂ => z - x) (𝓝 (t : ℂ)) (𝓝 ((t : ℂ) - x)) := tendsto_id.sub_const _
      rw [Complex.ofReal_sub]
      exact this.mono_left nhdsWithin_le_nhds
    · show 0 ≤ (z - x).im
      have : 0 < z.im := hz
      simpa using this.le
  split_ifs with h2
  · have h3 := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := ((t - x : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; linarith) (Complex.ofReal_im _)
    exact h3.comp h1
  · have h3 : 0 < t - x := sub_pos.2 (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h))
    have h4 : ContinuousAt Complex.arg ((t - x : ℝ) : ℂ) := Complex.continuousAt_arg (Or.inl (by rw [Complex.ofReal_re]; exact h3))
    have h5 : ((t - x : ℝ) : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg h3.le
    have h6 := h4.tendsto.comp (h1.mono_right nhdsWithin_le_nhds)
    rwa [h5] at h6

/-- **The mean near the interval** is the mean of the word without marks. -/
theorem mean_lim (hw : Bw g m M w) (K : ℝ) {t : ℝ} (ht : t ∈ Bk g m M) :
    Tendsto (fun z => w.mean K z - lam K * (1 - 2 * (z.arg / π))) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hpi := Real.pi_ne_zero
  have h1 : Tendsto (fun z : ℂ => lam K * (-(∑ i, w.ρL i * ((z - w.xL i).arg / π)) + ∑ i, w.ρR i * (1 - (z - w.xR i).arg / π)))
      (𝓝[H] (t : ℂ)) (𝓝 (lam K * (-(∑ i, w.ρL i * (0 / π)) + ∑ i, w.ρR i * (1 - π / π)))) := by
    refine Tendsto.const_mul _ (Tendsto.add (Tendsto.neg ?_) ?_)
    · refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ (Tendsto.div_const ?_ _)
      have h2 : w.xL i < t := (hw.L i).trans_lt ht.1
      have := arg_lim h2.ne'
      rwa [ite_eq_right (not_lt.2 h2.le)] at this
    · refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ (Tendsto.const_sub _ (Tendsto.div_const ?_ _))
      have h2 : t < w.xR i := ht.2.trans_le (hw.R i)
      have := arg_lim h2.ne
      rwa [ite_eq_left h2] at this
  simp only [zero_div, mul_zero, Finset.sum_const_zero, neg_zero, div_self hpi, sub_self, add_zero] at h1
  refine h1.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
  show _ = w.mean K z - lam K * (1 - 2 * (z.arg / π))
  rw [N4_1.mean_expansion w K hw.ord hz]
  ring

/-- **The difference of the means vanishes on the interval.** -/
theorem diff_refl (hw : Bw g m M w) (hw' : Bw g m M w') (K : ℝ) : reflectsOn (Bk g m M) (fun z => w.mean K z - w'.mean K z) := by
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo : IsOpen (Bk g m M)) x hx
  have hh : Harmonic H (fun z => w.mean K z - w'.mean K z) := (N37_3A.harmonic_mean w K).sub (N37_3A.harmonic_mean w' K)
  have hmap : MapsTo (fun z : ℂ => z + x) (halfDisk δ) H := fun z hz => by
    have : 0 < z.im := hz.1
    show 0 < (z + x).im
    simpa using this
  have h1 : Harmonic (halfDisk δ) (fun z => w.mean K (z + x) - w'.mean K (z + x)) := by
    intro z hz
    exact N25_2.harmonicAt_comp_add (hh (z + x) (hmap hz))
  obtain ⟨s, hs, -, h2⟩ := N30_2Fin.exists_oddAcross hδ h1 fun t ht => by
    have h3 : t + x ∈ Bk g m M := hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right, abs_lt]; exact ht)
    have h4 := (mean_lim hw K h3).sub (mean_lim hw' K h3)
    rw [sub_zero] at h4
    have h5 : Tendsto (fun z : ℂ => z + x) (𝓝[H] (t : ℂ)) (𝓝[H] ((t + x : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩
      · rw [Complex.ofReal_add]
        exact (tendsto_id.add_const _ : Tendsto (fun z : ℂ => z + x) (𝓝 (t : ℂ)) _).mono_left nhdsWithin_le_nhds
      · have : 0 < z.im := hz
        show 0 < (z + x).im
        simpa using this
    refine (h4.comp h5).congr fun z => ?_
    simp only [Function.comp_apply]; ring
  exact ⟨s, hs, h2⟩

/-- **The data of the two words agree on the interval.** -/
theorem match_words (hw : Bw g m M w) (hw' : Bw g m M w') (K : ℝ) (N : Nest) (hN : Ioo N.outer.l N.outer.r ⊆ Bk g m M) :
    (N37_3.idLaunch w).matchesOn N K (N37_3.idLaunch w') := by
  have hmarks : ∀ {w : Word}, Bw g m M w → ∀ x ∈ Bk g m M, (x ∈ w.marks ↔ x = 0) := fun {w} h x hx => by
    rw [N7_1H.mem_marks]
    constructor
    · rintro (h1 | ⟨q, hq, h1⟩ | ⟨q, hq, h1⟩)
      · exact h1
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hq
        exact absurd (hx.1.trans_le' (h.L i)) (by rw [← h1]; exact lt_irrefl _)
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hq
        exact absurd (hx.2.trans_le (h.R i)) (by rw [← h1]; exact lt_irrefl _)
    · exact fun h => Or.inl h
  have hcl : ∀ {w : Word}, Bw g m M w → ∀ x ∈ Bk g m M, x < 0 → w.cum .left |x| = 0 := fun {w} h x hx h0 =>
    Finset.sum_eq_zero fun i _ => ite_eq_right fun h1 => by
      have h2 : w.xL i < x := (h.L i).trans_lt hx.1
      have h3 : |w.xL i| ≤ |x| := h1
      rw [abs_of_neg h0, abs_of_neg (h2.trans h0)] at h3
      linarith
  have hcr : ∀ {w : Word}, Bw g m M w → ∀ x ∈ Bk g m M, 0 < x → w.cum .right |x| = 0 := fun {w} h x hx h0 =>
    Finset.sum_eq_zero fun i _ => ite_eq_right fun h1 => by
      have h2 : x < w.xR i := hx.2.trans_le (h.R i)
      have h3 : |w.xR i| ≤ |x| := h1
      rw [abs_of_pos h0, abs_of_pos (h0.trans h2)] at h3
      linarith
  have hh : ∀ {w : Word}, Bw g m M w → ∀ x ∈ Bk g m M, x ≠ 0 → w.heights K x = if x < 0 then -lam K else lam K := fun {w} h x hx h0 => by
    rw [N14_1.heights_of_unmarked_cum h.ord K fun h1 => h0 ((hmarks h x hx).1 h1)]
    rcases lt_or_gt_of_ne h0 with h2 | h2
    · rw [ite_eq_left h2, ite_eq_left h2, hcl h x hx h2]; ring
    · rw [ite_eq_right (not_lt.2 h2.le), ite_eq_right (not_lt.2 h2.le), hcr h x hx h2]; ring
  intro x hx
  have hx' := hN hx
  refine ⟨(hmarks hw x hx').trans (hmarks hw' x hx').symm, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun h => ?_⟩
  have h0 : x ≠ 0 := fun h1 => h ((hmarks hw x hx').2 h1)
  exact (hh hw x hx' h0).trans (hh hw' x hx' h0).symm

/-! ### The cut-off function -/

/-- The cut-off function: `1` for the radius `R + 1` and `0` from the radius `R + 2` on. -/
def psi (p : Prm) (w : ℂ) : ℝ := Real.smoothTransition (((p.2.2.1 : ℝ) + 2) ^ 2 - ‖gG p w‖ ^ 2)

theorem psi_one {w : ℂ} (h : ‖gG p w‖ ≤ p.2.2.1 + 1) : psi p w = 1 := by
  have h0 : (0 : ℝ) ≤ p.2.2.1 := Nat.cast_nonneg _
  exact Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg (gG p w)])

theorem psi_zero {w : ℂ} (h : p.2.2.1 + 2 ≤ ‖gG p w‖) : psi p w = 0 := by
  have h0 : (0 : ℝ) ≤ p.2.2.1 := Nat.cast_nonneg _
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem gG_smooth (hp : Ok g m M p) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gG p) := by
  unfold gG shG
  have hre : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => z.im := Complex.imCLM.contDiff
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => (z.re - (p.1 : ℝ)) / (eps p * Real.exp ((p.2.2.2 : ℝ) * z.im)) :=
    (hre.sub contDiff_const).div (contDiff_const.mul ((contDiff_const.mul him).exp)) fun z =>
      mul_ne_zero (eps_pos hp).ne' (Real.exp_pos _).ne'
  exact (Complex.ofRealCLM.contDiff.comp h1).add ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)

theorem psi_smooth (hp : Ok g m M p) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (psi p) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((gG_smooth hp).norm_sq ℝ))

/-- A real point which is not far from the cap lies in the interval. -/
theorem near_real (hp : Ok g m M p) {x : ℝ} (h : ‖gG p x‖ ≤ p.2.2.1 + 2) : x ∈ Bk g m M := by
  have hR : (0 : ℝ) < p.2.2.1 := Nat.cast_pos.2 hp.2.1
  refine hp.2.2.2 ?_
  have h1 : |(gG p x).re| ≤ p.2.2.1 + 2 := (Complex.abs_re_le_norm _).trans h
  unfold gG at h1
  rw [shG_re, Complex.ofReal_im, mul_zero, Real.exp_zero, mul_one, Complex.ofReal_re, abs_div, abs_of_pos (eps_pos hp), div_le_iff₀ (eps_pos hp)] at h1
  have h2 : ((p.2.2.1 : ℝ) + 2) * eps p = p.2.1 * (p.2.2.1 + 2) / p.2.2.1 := by unfold eps; field_simp
  rw [h2, abs_le] at h1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- **The law of the comparison field in the half-plane.** -/
theorem cmp_law (hw : Bw g m M w) (hw' : Bw g m M w') (hp : Ok g m M p) (K : ℝ) :
    Equivalent ((w.field K).map fun T => T - regular hWin (fun z => (1 - psi p z) * (w.mean K z - w'.mean K z))) (w'.field K) := by
  set δ : ℂ → ℝ := fun z => w.mean K z - w'.mean K z with hδ
  have hh : Harmonic H δ := (N37_3A.harmonic_mean w K).sub (N37_3A.harmonic_mean w' K)
  have hgc : Continuous (gG p) := (gG_smooth hp).continuous
  set G : ℂ → ℝ := fun z => psi p z * oddExt δ z with hG
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ realDom (Bk g m M)
    · exact (psi_smooth hp).contDiffAt.mul (contDiffAt_oddExt hh (diff_refl hw hw' K) hz)
    · have hz' : z.im = 0 ∧ z.re ∉ Bk g m M := by
        by_contra h; exact hz fun h0 => by_contra fun h1 => h ⟨h0, h1⟩
      have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simpa using hz'.1.symm)
      have h2 : (p.2.2.1 : ℝ) + 2 < ‖gG p z‖ := by
        by_contra h; exact hz'.2 (near_real hp (by rw [e]; exact not_lt.1 h))
      have h3 : G =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const hgc.norm).mem_nhds h2] with y hy
        show psi p y * _ = 0
        rw [psi_zero (le_of_lt hy), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h3
  have h2 : HasCompactSupport G := by
    have hK : IsCompact (gF p '' Metric.closedBall 0 ((p.2.2.1 : ℝ) + 2)) := (isCompact_closedBall _ _).image gF_cont
    refine HasCompactSupport.intro hK fun z hz => ?_
    show psi p z * _ = 0
    rw [psi_zero, zero_mul]
    by_contra h
    exact hz ⟨gG p z, mem_closedBall_zero_iff.2 (not_le.1 h).le, gF_gG hp z⟩
  have h3 := equivalent_cap_shift (N37_3.locInt_mean K w) (N37_3.locInt_mean K w') h1 h2 fun x => by show psi p x * _ = 0; rw [oddExt_real, mul_zero]
  have e : regular hWin (w.mean K - w'.mean K - G) = regular hWin (fun z => (1 - psi p z) * δ z) :=
    N29_12Fin.regular_congr fun z hz => by
      show w.mean K z - w'.mean K z - psi p z * oddExt δ z = _
      rw [oddExt_of_pos (show 0 < z.im from hz)]
      show δ z - _ = _
      ring
  rw [e] at h3
  exact h3

end IGBlueprint.Lib.N61_3Fin
