import MoT.S03A2
import MoT.S03A6AG
import MoT.S03A6AD

/-!
# 3.A6a. Fractional moments of the area up to a free edge (text §3.3, Lemma 3.1 and its proof, 05-field 211-215, 299-309)

The proof. (1) One box of diameter `O(r)` at height comparable to `r`: `E mass^p ≤ C r^{f(p)}`, `f(p) = (2 - k/2) p + k p (1 - p)`
(`box_lim`; Hölder with the value of the field at the scale `r`, in place of Kahane's comparison; a measurable majorant by Fatou).
(2) `O(1/r)` boxes for each `r = δ 2^{-j}`, and `f(p) > 1` for `1/2 < p < min(1, 2/k)` (`edge_boxes`, `sum_boxes`, `near_edge`).
(3) Points of `U` off the real line: one box (`near_inner`). `U` has no real points (`no_real`): the kernel would make the field symmetric there.
(4) Compactness, then a smaller exponent.

3.A5a is not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A6A

open MoT.Anc MoT.S03A1B MoT.S03F1

/-- **3.A6a**, given that the limit exists for almost every field. -/
theorem moment_of_lim {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {q : ℝ} (hq : 0 < q) (hq' : q < min 1 (2 / γ ^ 2)) (U : Window) (J : Set ℝ)
    (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)) (hJ : FlatEdge U J) (hg : Cont2 g (points U ∪ onLine J))
    (hμ : IsGaussField U (edgeKer g) μ) (hl : LocGFF U μ)
    (hlim : ∀ᵐ h ∂μ, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h))
    (K : Set ℂ) (hK : K ⊆ points U ∪ onLine J) (hK' : IsCompact K) : ∫⁻ h, qArea γ h K ^ q ∂μ < ⊤ := by
  have hP := hμ.1
  have hG : IsGauss U (lk 1 g) μ id := by rw [lk_one]; exact ⟨hμ.1, aemeasurable_id, hμ.2⟩
  have hgU : Cts U g := hg.mono (prod_mono subset_union_left subset_union_left)
  have hk0 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hk4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have h2k : 1 / 2 < 2 / γ ^ 2 := by rw [div_lt_div_iff₀ two_pos hk0]; linarith
  obtain ⟨p, p1, p2⟩ := exists_between (show max q (1 / 2) < min 1 (2 / γ ^ 2) from max_lt hq' (lt_min (by norm_num) h2k))
  have hqp : q < p := (le_max_left _ _).trans_lt p1
  have hp2 : 1 / 2 < p := (le_max_right _ _).trans_lt p1
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := p2.trans_le (min_le_left _ _)
  have hf : 1 < fexp γ p := fexp_gt rfl hk0 hp2 (p2.trans_le (min_le_right _ _))
  obtain ⟨b, hb, F, f1, f2, f3⟩ : ∃ b < ⊤, Maj γ p μ K b := by
    refine hK'.induction_on (p := fun S => ∃ b < ⊤, Maj γ p μ S b) ⟨0, ENNReal.zero_lt_top, Maj.empty hp0⟩
      (fun S T hST ⟨b, hb, H⟩ => ⟨b, hb, H.mono hp0 hST⟩)
      (fun S T ⟨b, hb, H⟩ ⟨c, hc, H'⟩ => ⟨b + c, ENNReal.add_lt_top.2 ⟨hb, hc⟩, H.union hp0 hp1.le H'⟩) fun z hz => ?_
    have : ∃ t ∈ 𝓝 z, ∃ b < ⊤, Maj γ p μ t b := by
      rcases hK hz with h | ⟨x, hx, rfl⟩
      · refine near_inner hgU hG hlim hp0 hp1 h fun him => ?_
        have e : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
        exact no_real hgU hG hl z.re (e ▸ h)
      · exact near_edge hgU hG hlim hp0 hp1 hf hJ hg hx
    obtain ⟨t, ht, H⟩ := this
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, H⟩
  calc ∫⁻ h, qArea γ h K ^ q ∂μ ≤ ∫⁻ h, (1 + F h) ∂μ := by
        refine lintegral_mono_ae (f3.mono fun h hh => ?_)
        rcases le_total (qArea γ h K) 1 with h1 | h1
        · exact (ENNReal.rpow_le_one h1 hq.le).trans le_self_add
        · exact ((ENNReal.rpow_le_rpow_of_exponent_le h1 hqp.le).trans hh).trans le_add_self
    _ = 1 + ∫⁻ h, F h ∂μ := by rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, f2.trans_lt hb⟩

/-- **3.A6a**: for the covariance `-log|z-w| - log|z-w̄| + g`, the area of a compact set which may reach the free edge `J` has finite
moments of every order `0 < q < min(1, 2/k)`. -/
theorem moment_edge : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {q : ℝ} (hq : 0 < q) (hq' : q < Min.min 1 (2 / γ ^ 2)) (U : Window) (J : Set ℝ)
    (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)) (hJ : FlatEdge U J) (hg : Cont2 g (points U ∪ onLine J))
    (hμ : IsGaussField U (edgeKer g) μ) (hl : LocGFF U μ) (K : Set ℂ) (hK : K ⊆ points U ∪ onLine J) (hK' : IsCompact K),
    ∫⁻ h, qArea γ h K ^ q ∂μ < ⊤ := by
  intro γ hγ q hq hq' U J g μ hJ hg hμ hl K hK hK'
  exact moment_of_lim hγ hq hq' U J g μ hJ hg hμ hl ((S03A2.area_class hγ U μ hl).mono fun h H => H.self.lim) K hK hK'

end MoT.S03A6A
