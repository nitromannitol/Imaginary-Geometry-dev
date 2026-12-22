import IGBlueprint.Lib.N39_4FinOne
import IGBlueprint.Lib.N39_4FinGsp

/-!
# Node 39.4: the total energy of the harmonic part over disjoint rings

`tail_rings`: the coefficients of the harmonic parts in `N` disjoint rings have a sum of squares above `N l₀ / 2` with probability at most `exp (-N)`.
`count_good` and `prod_good`: then at least half of the trials are good, and all fail with exponentially small probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N39_3Fin

variable {U W : Window}

theorem count_good {N : ℕ} {Q : Fin N → ℝ≥0∞} {l : ℝ} (hl : 0 < l) (h : ∑ j, Q j ≤ ENNReal.ofReal (N * (l / 2))) :
    ∃ G : Finset (Fin N), N ≤ 2 * G.card ∧ ∀ j ∈ G, Q j ≤ ENNReal.ofReal l := by
  classical
  refine ⟨Finset.univ.filter fun j => Q j ≤ ENNReal.ofReal l, ?_, fun j hj => (Finset.mem_filter.1 hj).2⟩
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) fun j => Q j ≤ ENNReal.ofReal l
  rw [Finset.card_univ, Fintype.card_fin] at h1
  set B := Finset.univ.filter fun j => ¬ Q j ≤ ENNReal.ofReal l with hB
  have h2 : ENNReal.ofReal (B.card * l) ≤ ENNReal.ofReal (N * (l / 2)) := by
    refine le_trans ?_ ((Finset.sum_le_sum_of_subset (Finset.subset_univ B)).trans h)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun j hj => (not_le.1 (Finset.mem_filter.1 hj).2).le
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have h4 : 2 * (B.card : ℝ) ≤ N := by
    have : (2 * (B.card : ℝ)) * l ≤ N * l := by linarith
    exact le_of_mul_le_mul_right this hl
  have h5 : 2 * B.card ≤ N := by exact_mod_cast h4
  omega

theorem prod_good {N : ℕ} {a : Fin N → ℝ≥0∞} (ha : ∀ j, a j ≤ 1) {G : Finset (Fin N)} (hG : N ≤ 2 * G.card) {p q : ℝ} (hp : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : 1 - p ≤ q ^ 2) (hGa : ∀ j ∈ G, a j ≤ ENNReal.ofReal (1 - p)) : ∏ j, a j ≤ ENNReal.ofReal (q ^ N) := by
  have h1 : ∏ j, a j ≤ ∏ j ∈ G, a j := Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ G) fun j _ _ => ha j
  refine h1.trans ((Finset.prod_le_prod fun j hj => hGa j hj).trans ?_)
  rw [Finset.prod_const, ← ENNReal.ofReal_pow (by linarith)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by linarith) hpq _).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_of_le_one hq0 hq1 hG

namespace Cut

variable {V A : RingDomain} (C : Cut V A)

/-- The level of a good ring. -/
def l₀ : ℝ := 4 * (C.c₄ + C.c₂) + 8 * (C.c₂ + 1)

theorem l₀_pos : 0 < C.l₀ := by have := C.c₂_nonneg; have := C.c₄_nonneg; unfold l₀; positivity

theorem tail_rings (hU : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) (hW : W ≤ U) {N : ℕ} {x : ℂ} {r : Fin N → ℝ} (hr : ∀ j, 0 < r j)
    (hd : Pairwise fun i j => Disjoint (points (A.atScale x (r i))) (points (A.atScale x (r j))))
    (hO : ∀ j, points (A.atScale x (r j)) ∩ points U ⊆ points W)
    {T : ∀ j, EH U →L[ℝ] EH (A.atScale x (r j))} (hT : ∀ j, C.IsDev (hr j) (T j)) {ι : Fin N → Type} [∀ j, Countable (ι j)]
    (b : ∀ j, HilbertBasis (ι j) ℝ (EH (A.atScale x (r j)))) :
    gffLaw U 0 {h | ENNReal.ofReal (N * (C.l₀ / 2)) < ∑ j, ∑' i, ENNReal.ofReal (Iso (adm_bdd hU) hne (Sop hW (T j) (b j i)) h ^ 2)} ≤
      ENNReal.ofReal (Real.exp (-N)) := by
  have hc2 := C.c₂_nonneg
  have h1 := tail_tot (adm_bdd hU) hne (fun j i => Sop hW (T j) (b j i)) (C₀ := C.c₂) (S := N * (C.c₄ + C.c₂)) (t := 1 / (4 * (C.c₂ + 1))) (by positivity)
    (fun s c => ?_) (fun s => ?_) ?_ (N * (C.l₀ / 2))
  · refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_)))
    unfold l₀; field_simp; ring
  · have e1 : ∑ j, ∑ i ∈ s j, c j i • Sop hW (T j) (b j i) = (sub hW)ᗮ.starProjection (∑ j, ContinuousLinearMap.adjoint (T j) (∑ i ∈ s j, c j i • b j i)) := by
      simp only [map_sum, map_smul]; rfl
    rw [e1]
    have h2 := (sub hW)ᗮ.norm_starProjection_apply_le (∑ j, ContinuousLinearMap.adjoint (T j) (∑ i ∈ s j, c j i • b j i))
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ((C.adj_total hr hd hT _).trans (le_of_eq ?_))
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← real_inner_self_eq_norm_sq, (b j).orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [sq]
  · have h2 : ∀ j ∈ (Finset.univ : Finset (Fin N)), ∑ i ∈ s j, ‖Sop hW (T j) (b j i)‖ ^ 2 ≤ C.c₄ + C.c₂ := fun j _ => by
      let e := (s j).equivFin.symm
      have h3 := C.trc hU hne hW (hr j) (hO j) (hT j) (b := fun k => b j (e k)) ((b j).orthonormal.comp _ (Subtype.val_injective.comp e.injective))
      refine le_trans (le_of_eq ?_) h3
      rw [← Finset.sum_coe_sort, ← e.sum_comp]
      rfl
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [one_div_mul_eq_div, ← mul_div_assoc, div_le_one (by positivity)]; linarith

end Cut

end IGBlueprint.Lib.N39_4Fin
