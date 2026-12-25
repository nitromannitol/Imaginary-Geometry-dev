import QuantumZipper.Proofs.Complex.TopoEilenberg

/-!
# 31.Top, part A: independence of the logarithm classes of the complementary components

A product `∏ (z - xᵢ) ^ eᵢ` with the `xᵢ` in different components of `Kᶜ` has no continuous logarithm on the closed set `K`
if the exponent of a point in a bounded component is not zero. This is Eilenberg's criterion with multiplicities.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Topology Complex QuantumZipper.CA.Topo

namespace MoT.S31T

/-- A continuous zero-free function on the plane is not `(z - a) ^ m`, `m ≠ 0`, on a circle around `a`. -/
theorem circle_false {Φ : ℂ → ℂ} (hc : Continuous Φ) (h0 : ∀ z, Φ z ≠ 0) {a : ℂ} {m : ℤ} (hm : m ≠ 0) {R : ℝ}
    (hR : 0 < R) (h : ∀ θ, Φ (circleMap a R θ) = (circleMap a R θ - a) ^ m) : False := by
  let F : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun p => Φ (circleMap a ((p.2 : ℝ) * R) (2 * Real.pi * (p.1 : ℝ))), by
      refine hc.comp ?_
      simp only [circleMap]
      fun_prop⟩
  have hF0 : ∀ p, F p ≠ 0 := fun p => h0 _
  have hFc : ∀ s, F (0, s) = F (1, s) := fun s => by
    simp only [F, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one]
    rw [← (periodic_circleMap a ((s : ℝ) * R)) 0, zero_add]
  have hdeg := loopDeg_homotopy F hF0 hFc
  have e0 : loopDeg (slice F 0) (fun _ => hF0 _) = 0 := by
    refine loopDeg_unique _ _ (by simpa [slice] using hFc 0) (L := fun _ => Complex.log (Φ a)) continuous_const
      (fun t => ?_) (by simp)
    simp [slice, F, Complex.exp_log (h0 a)]
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have e1 : loopDeg (slice F 1) (fun _ => hF0 _) = m := by
    refine loopDeg_unique _ _ (by simpa [slice] using hFc 1)
      (L := fun t => m * (Complex.log R + (2 * Real.pi * (t : ℝ) : ℝ) * I)) (by fun_prop) (fun t => ?_) ?_
    · have : slice F 1 t = Φ (circleMap a R (2 * Real.pi * (t : ℝ))) := by simp [slice, F]
      rw [this, h, circleMap_sub_center, Complex.exp_int_mul, Complex.exp_add, Complex.exp_log hR', circleMap_zero]
    · simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
      push_cast
      ring
  exact hm (by rw [← e1, ← hdeg, e0])

/-- `(z - a) ^ m * q z` has no continuous logarithm on `K`, if `a` lies in a bounded component `V` of `Kᶜ`, `m ≠ 0`, and `q` is
continuous and zero-free on the closure of `V`. -/
theorem no_log {K : Set ℂ} {a : ℂ} (hK : IsClosed K) (ha : a ∉ K)
    (hV : Bornology.IsBounded (connectedComponentIn Kᶜ a)) {m : ℤ} (hm : m ≠ 0) {q : ℂ → ℂ}
    (hq : ContinuousOn q (closure (connectedComponentIn Kᶜ a))) (hq0 : ∀ z ∈ closure (connectedComponentIn Kᶜ a), q z ≠ 0)
    (h : HasLogOn (fun z => (z - a) ^ m * q z) K) : False := by
  classical
  set V := connectedComponentIn Kᶜ a with hVdef
  have hVo : IsOpen V := hK.isOpen_compl.connectedComponentIn
  have haV : a ∈ V := mem_connectedComponentIn ha
  have hfr : frontier V ⊆ K := frontier_connectedComponentIn_compl_subset hK a
  obtain ⟨L, hLc, hL⟩ := h
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hK
    (⟨K.domRestrict L, continuousOn_iff_continuous_domRestrict.1 hLc⟩ : C(K, ℂ))
  have hGL : ∀ z ∈ K, G z = L z := fun z hz => (DFunLike.congr_fun hG ⟨z, hz⟩).trans rfl
  let Φ : ℂ → ℂ := fun z => if z ∈ V then Complex.exp (G z) / q z else (z - a) ^ m
  have hne : ∀ z ∉ V, z - a ≠ 0 := fun z hz h => hz (sub_eq_zero.1 h ▸ haV)
  have hΦc : Continuous Φ := by
    refine continuous_if (fun z hz => ?_) ?_ ?_
    · have hzK : z ∈ K := hfr hz
      have := hL z hzK
      simp only at this
      rw [hGL z hzK, this, mul_div_assoc, div_self (hq0 z (frontier_subset_closure hz)), mul_one]
    · exact G.continuous.cexp.continuousOn.div hq hq0
    · have : closure {z | z ∉ V} = Vᶜ := hVo.isClosed_compl.closure_eq
      rw [this]
      exact (continuousOn_id.sub continuousOn_const).zpow₀ m fun z hz => Or.inl (hne z hz)
  have hΦ0 : ∀ z, Φ z ≠ 0 := by
    intro z
    by_cases hz : z ∈ V
    · simp only [Φ, hz, ↓reduceIte]
      exact div_ne_zero (Complex.exp_ne_zero _) (hq0 z (subset_closure hz))
    · simp only [Φ, hz, ↓reduceIte]
      exact zpow_ne_zero _ (hne z hz)
  obtain ⟨M, hM⟩ := hV.subset_closedBall a
  refine circle_false hΦc hΦ0 (a := a) hm (R := |M| + 1) (by positivity) fun θ => ?_
  have : circleMap a (|M| + 1) θ ∉ V := fun hθ => by
    have h1 := hM hθ
    rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by positivity)] at h1
    linarith [le_abs_self M]
  simp only [Φ, this, ↓reduceIte]

/-- **Independence.** Points `x i` off the closed set `K`, one of them, `x n`, in a bounded component which contains no other
`x j`: if `∏ (z - x i) ^ e i` has a continuous logarithm on `K`, then `e n = 0`. -/
theorem exponent_eq_zero {K : Set ℂ} (hK : IsClosed K) {ι : Type*} [Fintype ι] {x : ι → ℂ} (hx : ∀ i, x i ∉ K) (n : ι)
    (hn : ∀ j ≠ n, x j ∉ connectedComponentIn Kᶜ (x n)) (hb : Bornology.IsBounded (connectedComponentIn Kᶜ (x n)))
    (e : ι → ℤ) (h : HasLogOn (fun z => ∏ i, (z - x i) ^ e i) K) : e n = 0 := by
  classical
  by_contra hen
  have hfr := frontier_connectedComponentIn_compl_subset hK (x n)
  have hVo : IsOpen (connectedComponentIn Kᶜ (x n)) := hK.isOpen_compl.connectedComponentIn
  have hne : ∀ j ∈ Finset.univ.erase n, ∀ z ∈ closure (connectedComponentIn Kᶜ (x n)), z - x j ≠ 0 := by
    intro j hj z hz h0
    have hjn := hn j (Finset.ne_of_mem_erase hj)
    rw [sub_eq_zero.1 h0] at hz
    exact hx j (hfr (by rw [hVo.frontier_eq]; exact ⟨hz, hjn⟩))
  refine no_log hK (hx n) hb hen (q := fun z => ∏ i ∈ Finset.univ.erase n, (z - x i) ^ e i) ?_ ?_ ?_
  · exact continuousOn_finsetProd _ fun j hj =>
      (continuousOn_id.sub continuousOn_const).zpow₀ _ fun z hz => Or.inl (hne j hj z hz)
  · exact fun z hz => Finset.prod_ne_zero_iff.2 fun j hj => zpow_ne_zero _ (hne j hj z hz)
  · have he : (fun z => ∏ i, (z - x i) ^ e i) = fun z => (z - x n) ^ e n * ∏ i ∈ Finset.univ.erase n, (z - x i) ^ e i :=
      funext fun z => (Finset.mul_prod_erase Finset.univ (fun i => (z - x i) ^ e i) (Finset.mem_univ n)).symm
    rwa [he] at h

end MoT.S31T
