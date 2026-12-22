import IGBlueprint.Lib.N11_1FinCut

/-! # Node 11.1: the uniform trace bound for a finite row of rectangles -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function
open LQGMetric QuantumZipper QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open scoped ENNReal

namespace IGBlueprint.Lib.N11_1FinCov

/-- The horizontal positions within `a` of the centres `10 i`, `i < n`. -/
def cells (n : ℕ) (a : ℝ) : Set ℝ := ⋃ i : Fin n, Ioo (10 * (i : ℝ) - a) (10 * i + a)

def ccells (n : ℕ) (a : ℝ) : Set ℝ := ⋃ i : Fin n, Icc (10 * (i : ℝ) - a) (10 * i + a)

theorem mem_cells {n : ℕ} {a x : ℝ} : x ∈ cells n a ↔ ∃ i : Fin n, |x - 10 * i| < a := by
  simp only [cells, mem_iUnion, mem_Ioo, abs_lt]
  exact exists_congr fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem mem_ccells {n : ℕ} {a x : ℝ} : x ∈ ccells n a ↔ ∃ i : Fin n, |x - 10 * i| ≤ a := by
  simp only [ccells, mem_iUnion, mem_Icc, abs_le]
  exact exists_congr fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem isOpen_cells (n : ℕ) (a : ℝ) : IsOpen (cells n a) := isOpen_iUnion fun _ => isOpen_Ioo

theorem isCompact_ccells (n : ℕ) (a : ℝ) : IsCompact (ccells n a) :=
  isCompact_iUnion fun _ => isCompact_Icc

theorem cells_mono (n : ℕ) {a b : ℝ} (h : a ≤ b) : cells n a ⊆ cells n b := fun x hx => by
  rw [mem_cells] at hx ⊢
  exact hx.imp fun i hi => hi.trans_le h

theorem ccells_sub (n : ℕ) {a b : ℝ} (h : a < b) : ccells n a ⊆ cells n b := fun x hx => by
  rw [mem_ccells] at hx
  rw [mem_cells]
  exact hx.imp fun i hi => hi.trans_lt h

theorem cells_sub (n : ℕ) (a : ℝ) : cells n a ⊆ ccells n a := fun x hx => by
  rw [mem_cells] at hx
  rw [mem_ccells]
  exact hx.imp fun i hi => hi.le

theorem cell_unique {n : ℕ} {i j : Fin n} {x : ℝ} (hi : |x - 10 * i| < 5) (hj : |x - 10 * j| < 5) :
    i = j := by
  have h1 : |(10 : ℝ) * i - 10 * j| < 10 := by
    calc |(10 : ℝ) * i - 10 * j| = |(x - 10 * j) - (x - 10 * i)| := by ring_nf
      _ ≤ |x - 10 * j| + |x - 10 * i| := abs_sub _ _
      _ < 10 := by linarith
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h1
  have h2 : |((i : ℤ) : ℝ) - ((j : ℤ) : ℝ)| < 1 := by push_cast; linarith
  rw [← Int.cast_sub, ← Int.cast_abs] at h2
  have h3 : |(i : ℤ) - j| < 1 := by exact_mod_cast h2
  rw [Int.abs_lt_one_iff, sub_eq_zero] at h3
  exact Fin.ext (by exact_mod_cast h3)

/-- Zero off radius `4`, summed over the row. -/
def row (n : ℕ) (b : ℝ → ℝ) (x : ℝ) : ℝ := ∑ i : Fin n, b (x - 10 * i)

theorem row_eq {n : ℕ} {b : ℝ → ℝ} (hb : ∀ x, 4 ≤ |x| → b x = 0) {i : Fin n} {x : ℝ}
    (hx : |x - 10 * i| < 5) : row n b x = b (x - 10 * i) := by
  refine Finset.sum_eq_single i (fun j _ hj => hb _ ?_) (by simp)
  by_contra hcon
  exact hj (cell_unique (by linarith) hx)

theorem row_zero {n : ℕ} {b : ℝ → ℝ} (hb : ∀ x, 4 ≤ |x| → b x = 0) {x : ℝ}
    (hx : ∀ i : Fin n, 5 ≤ |x - 10 * i|) : row n b x = 0 :=
  Finset.sum_eq_zero fun i _ => hb _ (by linarith [hx i])

theorem row_abs {n : ℕ} {b : ℝ → ℝ} (hb : ∀ x, 4 ≤ |x| → b x = 0) {C : ℝ} (hC : 0 ≤ C)
    (hbC : ∀ x, |b x| ≤ C) (x : ℝ) : |row n b x| ≤ C := by
  by_cases hx : ∃ i : Fin n, |x - 10 * i| < 5
  · obtain ⟨i, hi⟩ := hx
    rw [row_eq hb hi]
    exact hbC _
  · push Not at hx
    rw [row_zero hb hx]
    simpa using hC

/-- One horizontal cutoff, for all rows. -/
theorem exists_hcut : ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, ∃ θ : ℝ → ℝ,
    HCut (cells n (7 / 2)) (ccells n (33 / 10)) θ L ∧ ∀ x ∈ cells n (31 / 10), θ x = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨31 / 10, 33 / 10, by norm_num, by norm_num⟩
  have hf0 : ∀ x, 33 / 10 ≤ |x| → f x = 0 := fun x hx =>
    f.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx)
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := f.contDiff
  have hd0 : ∀ x, 4 ≤ |x| → deriv f x = 0 := fun x hx => by
    have h1 : (f : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
      have h2 : ∀ᶠ y in 𝓝 x, 33 / 10 < |y| :=
        continuous_abs.continuousAt.eventually (lt_mem_nhds (by linarith))
      exact h2.mono fun y hy => hf0 y hy.le
    rw [h1.deriv_eq]
    simp
  have hcd : Continuous (deriv f) := hfd.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (f.hasCompactSupport.deriv).exists_bound_of_continuous hcd
  refine ⟨max C 1, by positivity, fun n => ⟨row n f, ⟨isCompact_ccells _ _,
    ccells_sub n (by norm_num), ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · exact ContDiff.sum fun i _ => hfd.comp (contDiff_id.sub contDiff_const)
  · exact row_abs (fun x hx => hf0 x (by linarith)) zero_le_one fun x => by
      rw [abs_of_nonneg f.nonneg]
      exact f.le_one
  · intro x hx
    refine Finset.sum_eq_zero fun i _ => hf0 _ ?_
    by_contra hcon
    exact hx (mem_ccells.2 ⟨i, by linarith⟩)
  · intro x
    have h1 : deriv (row n f) x = row n (deriv f) x := by
      have h2 : HasDerivAt (row n f) (row n (deriv f) x) x := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have h3 : HasDerivAt f (deriv f (x - 10 * i)) (x - 10 * i) :=
          (hfd.differentiable (by simp) _).hasDerivAt
        exact h3.comp_sub_const x (10 * (i : ℝ))
      exact h2.deriv
    rw [h1]
    exact row_abs hd0 (by positivity) (fun y => (hC y).trans (le_max_left _ _)) x
  · intro x hx
    obtain ⟨i, hi⟩ := mem_cells.1 hx
    rw [row_eq (fun x hx => hf0 x (by linarith)) (hi.trans (by norm_num))]
    exact f.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact hi.le)

theorem volume_box_ccells (n : ℕ) {a : ℝ} (_ha : 0 ≤ a) :
    volume (box (ccells n a) 0 1) ≤ ENNReal.ofReal (n * (2 * a)) := by
  have h1 : box (ccells n a) 0 1 ⊆ ⋃ i : Fin n, box (Icc (10 * (i : ℝ) - a) (10 * i + a)) 0 1 := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz.1
    exact mem_iUnion.2 ⟨i, hi, hz.2⟩
  refine (measure_mono h1).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  have h2 : ∀ i : Fin n, volume (box (Icc (10 * (i : ℝ) - a) (10 * i + a)) 0 1) =
      ENNReal.ofReal (2 * a) := fun i => by
    have h3 := lintegral_box (measurableSet_Icc (a := 10 * (i : ℝ) - a) (b := 10 * i + a)) 0 1
      (F := fun _ => 1) measurable_const
    rw [setLIntegral_one] at h3
    rw [h3]
    simp only [setLIntegral_one, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, Real.volume_Icc]
    congr 1
    ring
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

/-- The integral of the squared slope times a bounded weight. -/
theorem slope_int {n : ℕ} {θ : ℝ → ℝ} {L B : ℝ} {A : Set ℝ} (hc : HCut A (ccells n (33 / 10)) θ L)
    {μ : ℂ → ℝ} (hμ0 : ∀ z, 0 ≤ μ z) (hμB : ∀ z, μ z ≤ B) :
    ∫ z in box (ccells n (33 / 10)) 0 1, deriv θ z.re ^ 2 * μ z ≤ L ^ 2 * B * (n * (33 / 5)) := by
  have hv := volume_box_ccells n (a := 33 / 10) (by norm_num)
  have hfin : volume (box (ccells n (33 / 10)) 0 1) < ⊤ := hv.trans_lt ENNReal.ofReal_lt_top
  have hB0 : 0 ≤ B := (hμ0 0).trans (hμB 0)
  have h1 : ∀ z ∈ box (ccells n (33 / 10)) 0 1, ‖deriv θ z.re ^ 2 * μ z‖ ≤ L ^ 2 * B := fun z _ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hμ0 z))]
    refine mul_le_mul ?_ (hμB z) (hμ0 z) (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc.slope _) 2
  refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const hfin h1).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

theorem near_cells {n : ℕ} {x : ℝ} (hx : x ∈ ccells n (33 / 10)) :
    Icc (x - 1 / 10) (x + 1 / 10) ⊆ cells n (7 / 2) := fun y hy => by
  obtain ⟨i, hi⟩ := mem_ccells.1 hx
  refine mem_cells.2 ⟨i, ?_⟩
  rw [abs_le] at hi
  rw [abs_lt]
  exact ⟨by linarith [hi.1, hy.1], by linarith [hi.2, hy.2]⟩

/-- **The uniform trace bound.** -/
theorem exists_uniform (n : ℕ) : ∃ τ : ℝ, 0 ≤ τ ∧ ∀ (F : ℂ → ℂ) (D V : Set ℂ),
    Gated (cells n 4) 1 F D → IsOpen D → D ⊆ QuantumZipper.H → IsOpen V → V ⊆ D →
    F '' box (cells n (7 / 2)) 0 1 ⊆ V → ∀ (r : ℕ) (Φ : Fin r → TestOn upperHalfPlaneOpens),
    (∀ i z, Φ i z ≠ 0 → z ∈ F '' box (cells n (31 / 10)) 0 1) →
    (∀ i j, zeroGFFTestCov V (Φ i) (Φ j) = if i = j then 1 else 0) →
    ∑ i, (zeroGFFTestCov D (Φ i) (Φ i) - zeroGFFTestCov V (Φ i) (Φ i)) ≤ τ := by
  obtain ⟨K₁, hK₁, hK⟩ := exists_unif
  obtain ⟨L, hL, hcut⟩ := exists_hcut
  obtain ⟨θ, hθ, hθ1⟩ := hcut n
  refine ⟨(2 * Real.pi)⁻¹ * (L ^ 2 * K₁ * (n * (33 / 5))), by positivity,
    fun F D V H hD hDH hV hVD hFV r Φ hs ho => ?_⟩
  have H' : Gated (cells n (7 / 2)) 1 F D := H.mono (isOpen_cells _ _) (cells_mono n (by norm_num))
  have h1 := gate_trace H' hD hDH hθ hV hVD
    ((image_mono (box_mono (ccells_sub n (by norm_num)) 0 1)).trans hFV) (μ := fun _ => K₁)
    (fun _ => hK₁.le) measurable_const (B := K₁) (fun _ => le_rfl)
    (fun e he g hg z hz => hK _ F D V H' hD hDH hV hVD (mapsTo_iff_image_subset.2 hFV) e he g hg z
      (box_mono (ccells_sub n (by norm_num)) 0 1 hz) (near_cells hz.1))
    (cells_mono n (by norm_num)) hθ1 Φ hs ho
  exact h1.trans (mul_le_mul_of_nonneg_left
    (slope_int hθ (fun _ => hK₁.le) fun _ => le_rfl) (by positivity))

end IGBlueprint.Lib.N11_1FinCov
