import QuantumZipper.Proofs.Complex.TopoEilenberg
import QuantumZipper.Proofs.Zipper.FLTopSepBasic
import IGBlueprint.Lib.N49_3FinTop

/-!
# Node 51.3: a power of a linear factor has no logarithm around a bounded component

`no_log`: if `V` is a bounded component of the complement of `J`, `a ∈ V` and `q` is continuous without zeros on the closure of `V`, then
`(z - a)^k q(z)`, `k ≥ 1`, has no continuous logarithm on `J`. For `k = 1` and `q = 1/(z - b)` this is Eilenberg's criterion; the proof is
the proof of `QuantumZipper.CA.Topo.false_of_hasLogOn_of_isBounded`, with the degree `k` in place of `1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N51_3Fin

open QuantumZipper.CA.Topo

theorem deg_pow {r : ℝ} (hr : r ≠ 0) {c : ℂ} (hc : c ≠ 0) (k : ℕ) (δ : C(unitInterval, ℂ)) (hδ : ∀ t, δ t = circleLoop r t ^ k * c) (h0 : ∀ t, δ t ≠ 0) :
    loopDeg δ h0 = k := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hcl : circleLoop r 0 = circleLoop r 1 := by
    simp only [circleLoop, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one]
    rw [← (periodic_circleMap 0 r) 0, zero_add]
  refine loopDeg_unique _ _ (by rw [hδ, hδ, hcl]) (L := fun t => k * (Complex.log r + (2 * π * (t : ℝ) : ℝ) * I) + Complex.log c) (by fun_prop) (fun t => ?_) ?_
  · rw [hδ, Complex.exp_add, Complex.exp_log hc, Complex.exp_nat_mul]
    congr 2
    simp [circleLoop, circleMap, Complex.exp_add, Complex.exp_log hr']
  · simp; ring

theorem no_log {J : Set ℂ} {a : ℂ} {q : ℂ → ℂ} {k : ℕ} (hk : k ≠ 0) (hJ : IsClosed J) (ha : a ∉ J)
    (hV : Bornology.IsBounded (connectedComponentIn Jᶜ a)) (hq : ContinuousOn q (closure (connectedComponentIn Jᶜ a)))
    (hq0 : ∀ z ∈ closure (connectedComponentIn Jᶜ a), q z ≠ 0) (h : HasLogOn (fun z => (z - a) ^ k * q z) J) : False := by
  classical
  set V := connectedComponentIn Jᶜ a with hVdef
  have hVo : IsOpen V := hJ.isOpen_compl.connectedComponentIn
  have haV : a ∈ V := mem_connectedComponentIn ha
  have hfr : frontier V ⊆ J := frontier_connectedComponentIn_compl_subset hJ a
  obtain ⟨L, hLc, hL⟩ := h
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hJ
    (⟨J.domRestrict L, continuousOn_iff_continuous_domRestrict.1 hLc⟩ : C(J, ℂ))
  have hGL : ∀ z ∈ J, G z = L z := fun z hz => (DFunLike.congr_fun hG ⟨z, hz⟩).trans rfl
  let c : ℂ → ℂ := fun z => Complex.exp (-G z) * q z
  have hcC : ContinuousOn c (closure V) := (G.continuous.neg.cexp).continuousOn.mul hq
  have hc0 : ∀ z ∈ closure V, c z ≠ 0 := fun z hz => mul_ne_zero (Complex.exp_ne_zero _) (hq0 z hz)
  let Φ : ℂ → ℂ := fun z => if z ∈ V then (z - a) ^ k * c z else 1
  have hΦc : Continuous Φ := by
    refine continuous_if (fun z hz => ?_) ?_ continuousOn_const
    · have hzJ : z ∈ J := hfr hz
      have h1 := hL z hzJ
      simp only at h1
      show (z - a) ^ k * (Complex.exp (-G z) * q z) = 1
      rw [hGL z hzJ, Complex.exp_neg]
      have h2 : Complex.exp (L z) ≠ 0 := Complex.exp_ne_zero _
      field_simp
      exact h1.symm
    · exact ((continuousOn_id.sub continuousOn_const).pow k).mul hcC
  have hΦ0 : ∀ z, z ≠ a → Φ z ≠ 0 := by
    intro z hz
    by_cases hzV : z ∈ V
    · simp only [Φ, hzV, ↓reduceIte]
      exact mul_ne_zero (pow_ne_zero k (sub_ne_zero.2 hz)) (hc0 z (subset_closure hzV))
    · simp [Φ, hzV, ↓reduceIte]
  have hca : c a ≠ 0 := hc0 a (subset_closure haV)
  have hcc : ContinuousAt c a := hcC.continuousAt (mem_of_superset (hVo.mem_nhds haV) subset_closure)
  obtain ⟨ε, hε, hεc⟩ := Metric.continuousAt_iff.1 hcc ‖c a‖ (norm_pos_iff.2 hca)
  obtain ⟨ε', hε', hε'V⟩ := Metric.isOpen_iff.1 hVo a haV
  set r := min ε ε' / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by rw [hr]; linarith [min_le_left ε ε']
  have hrε' : r < ε' := by rw [hr]; linarith [min_le_right ε ε']
  obtain ⟨M, hM⟩ := hV.subset_closedBall 0
  set R := |M| + ‖a‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  have hRout : ∀ θ : ℝ, circleMap a R θ ∉ V := fun θ hθ => by
    have h1 := hM hθ
    rw [mem_closedBall_zero_iff] at h1
    have h2 : ‖circleMap a R θ - a‖ ≤ ‖circleMap a R θ‖ + ‖a‖ := norm_sub_le _ _
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR0] at h2
    linarith [le_abs_self M]
  let ρ : unitInterval → ℝ := fun s => (1 - (s : ℝ)) * r + (s : ℝ) * R
  have hρ : ∀ s, ρ s ≠ 0 := fun s => by
    apply ne_of_gt
    simp only [ρ]
    rcases (s.2.1 : (0:ℝ) ≤ s).eq_or_lt with h0 | h0
    · rw [← h0]; simpa using hr0
    · have := mul_pos h0 hR0
      have := mul_nonneg (sub_nonneg.2 (s.2.2 : (s:ℝ) ≤ 1)) hr0.le
      linarith
  let H : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun p => Φ (circleMap a (ρ p.2) (2 * π * (p.1 : ℝ))), by
      refine hΦc.comp ?_
      simp only [circleMap, ρ]
      fun_prop⟩
  have hH0 : ∀ p, H p ≠ 0 := fun p => hΦ0 _ (circleMap_ne_center (hρ p.2))
  have hHc : ∀ s, H (0, s) = H (1, s) := fun s => by
    simp only [H, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one]
    rw [← (periodic_circleMap a (ρ s)) 0, zero_add]
  have hdeg := loopDeg_homotopy H hH0 hHc
  have hdeg1 : loopDeg (slice H 1) (fun _ => hH0 _) = 0 := by
    refine loopDeg_unique _ _ (by simpa [slice] using hHc 1) (L := fun _ => 0) continuous_const
      (fun t => ?_) (by simp)
    have : ρ 1 = R := by simp [ρ]
    simp [slice, H, Φ, this, hRout]
  let δ : C(unitInterval, ℂ) := circleLoop r ^ k * ContinuousMap.const unitInterval (c a)
  have hδe : ∀ t, δ t = circleLoop r t ^ k * c a := fun t => rfl
  have hδ0 : ∀ t, δ t ≠ 0 := fun t => by rw [hδe]; exact mul_ne_zero (pow_ne_zero k (circleLoop_ne_zero hr0.ne' t)) hca
  have hdegδ : loopDeg δ hδ0 = k := deg_pow hr0.ne' hca k δ hδe hδ0
  have hcl : circleLoop r 0 = circleLoop r 1 := by
    simp only [circleLoop, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one]
    rw [← (periodic_circleMap 0 r) 0, zero_add]
  have hdeg0 : loopDeg (slice H 0) (fun _ => hH0 _) = k := by
    rw [← hdegδ]
    refine loopDeg_eq_of_norm_sub_lt _ _ _ _ (by simpa [slice] using hHc 0) (by rw [hδe, hδe, hcl]) fun t => ?_
    have hρ0 : ρ 0 = r := by simp [ρ]
    set z := circleMap a r (2 * π * (t : ℝ)) with hz
    have hza : z - a = circleMap 0 r (2 * π * (t : ℝ)) := circleMap_sub_center _ _ _
    have hzn : ‖z - a‖ = r := by rw [hza, norm_circleMap_zero, abs_of_pos hr0]
    have hzV : z ∈ V := hε'V (by rw [mem_ball, dist_eq_norm, hzn]; exact hrε')
    have hcz : ‖c z - c a‖ < ‖c a‖ := by
      have := hεc (x := z) (by rw [dist_eq_norm, hzn]; exact hrε)
      rwa [dist_eq_norm] at this
    have e1 : slice H 0 t = (z - a) ^ k * c z := by
      show Φ (circleMap a (ρ 0) (2 * π * (t : ℝ))) = _
      rw [hρ0, ← hz]
      simp only [Φ, hzV, ↓reduceIte]
    have e2 : δ t = (z - a) ^ k * c a := by
      show circleMap 0 r (2 * π * (t : ℝ)) ^ k * c a = _
      rw [hza]
    rw [e1, e2, ← mul_sub, norm_mul, norm_mul, norm_pow, hzn]
    exact mul_lt_mul_of_pos_left hcz (pow_pos hr0 k)
  rw [hdeg0, hdeg1] at hdeg
  exact hk (by exact_mod_cast hdeg)

/-- The factor `z - w` has a logarithm in a disc which does not contain `w`. -/
theorem log_ball {a w : ℂ} {r : ℝ} (h : r ≤ ‖w - a‖) : HasLogOn (fun z => z - w) (ball a r) := by
  obtain ⟨L, hL, hL'⟩ := N49_3Fin.log_far (Q := ball 0 r) (b := w - a) fun z hz => (mem_ball_zero_iff.1 hz).trans_le h
  refine ⟨fun z => L (z - a), hL.comp (by fun_prop) fun z hz => ?_, fun z hz => ?_⟩
  · rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hz
  · have := hL' (z - a) (by rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hz)
    simp only at this ⊢
    rw [this]; ring

/-- The quotient `(z - v)/(z - a)` has a logarithm outside a disc around `a` which contains `v`. -/
theorem log_out {a v : ℂ} {r : ℝ} (h : ‖v - a‖ < r) : HasLogOn (fun z => (z - v) / (z - a)) {z | r ≤ ‖z - a‖} := by
  have hs : ∀ z ∈ {z : ℂ | r ≤ ‖z - a‖}, 1 - (v - a) / (z - a) ∈ slitPlane := fun z hz => by
    have h0 : 0 < ‖z - a‖ := (norm_nonneg _).trans_lt (h.trans_le hz)
    left
    have h1 : ‖(v - a) / (z - a)‖ < 1 := by rw [norm_div]; exact (div_lt_one h0).2 (h.trans_le hz)
    have h2 := (Complex.abs_re_le_norm ((v - a) / (z - a))).trans_lt h1
    rw [Complex.sub_re, Complex.one_re]
    linarith [(abs_lt.1 h2).2]
  have hne : ∀ z ∈ {z : ℂ | r ≤ ‖z - a‖}, z - a ≠ 0 := fun z hz e => by
    have h3 : r ≤ ‖z - a‖ := hz
    rw [e, norm_zero] at h3
    linarith [norm_nonneg (v - a)]
  refine ⟨fun z => Complex.log (1 - (v - a) / (z - a)), ?_, fun z hz => ?_⟩
  · exact (continuousOn_const.sub (continuousOn_const.div (by fun_prop) hne)).clog hs
  · rw [Complex.exp_log (slitPlane_ne_zero (hs z hz))]
    have := hne z hz
    field_simp; ring

end IGBlueprint.Lib.N51_3Fin
