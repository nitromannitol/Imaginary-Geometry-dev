import IGBlueprint.Lib.ExtMillerWuCh
import IGBlueprint.Lib.ExtYuFlipLaw
import IGBlueprint.Lib.N6_5FinRev

/-!
# Miller–Wu, intersection dimension: small families on the negative axis
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtYu IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N5_4

/-- A word with constant left weight is the mirror image of a word with one right mark. -/
theorem wl_swap {k ρ : ℝ} (hk : 0 < k) {v : Word} (hv : v.legal) (hρ : ∀ r, 0 ≤ r → v.cum .left r = ρ) :
    ∃ m : Marks, (wl m ρ).legal ∧ chordal k (wl m ρ) = (chordal k v).map mc := by
  have hs := N6_5Fin.legal_swap hv
  have hc : ∀ s r, 0 ≤ r → (wl v.swap.left ρ).cum s r = v.swap.cum s r := fun s r hr => by
    cases s with
    | left => rfl
    | right =>
      rw [N15_3.cum_swap_right, hρ r hr]
      show ∑ i : Fin 1, (if |([((0:ℝ), ρ)].get i).1| ≤ r then ([((0:ℝ), ρ)].get i).2 else 0) = ρ
      rw [Fin.sum_univ_one]
      show (if |(0:ℝ)| ≤ r then ρ else 0) = ρ
      rw [abs_zero, ite_eq_left hr]
  have ho : (wl v.swap.left ρ).ordered := by
    obtain ⟨h1, h2, h3, h4⟩ := hs.1
    refine ⟨h1, h2, fun i j _ => ?_, fun i => ?_⟩ <;> simp [Word.xR]
  refine ⟨v.swap.left, ⟨ho, fun s r hr => by rw [hc s r hr]; exact hs.2 s r hr⟩, ?_⟩
  rw [N14_1.chordal_eq_of_cum hk ho hs.1 hc, N15_3.chordal_swap hk hv.1]

theorem mem_mc_real {c : Curve} {x : ℝ} : x ∈ (mc c).realTrace ↔ -x ∈ c.realTrace := by
  show realPt x ∈ (mc c).trace ↔ realPt (-x) ∈ c.trace
  rw [mem_mc_trace]
  have : mirror (realPt x) = realPt (-x) := by
    show mirror (pt (x : ℂ)) = pt ((-x : ℝ) : ℂ)
    rw [← pt_nu, nu_real]
  rw [this]

theorem Small.neg {ι : Type*} {l r : ι → ℝ} {d : ι → ℝ≥0∞} {K : Set ℝ}
    (h : Small (fun i => -r i) (fun i => -l i) d K) : Small l r d (Neg.neg ⁻¹' K) := by
  obtain ⟨C, A, δ, hC, hK, hA⟩ := h
  refine ⟨Neg.neg ⁻¹' C, fun j => Neg.neg ⁻¹' A j, δ, hC.preimage neg_injective, fun x hx => ?_, fun j => ⟨(hA j).1, ?_⟩⟩
  · rcases hK hx with h | h
    · exact Or.inl h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨j, hj⟩)
  · refine ne_top_of_le_ne_top (hA j).2 (ENNReal.tsum_le_tsum fun i => ?_)
    refine indicator_le_indicator_of_subset ?_ (fun _ => zero_le) i
    rintro i ⟨h1, x, h2, h3⟩
    exact ⟨by linarith, -x, h2, neg_le_neg h3.2, neg_le_neg h3.1⟩

theorem Small.mono {ι : Type*} {l r : ι → ℝ} {d : ι → ℝ≥0∞} {K K' : Set ℝ} (h : Small l r d K) (hK : K' ⊆ K) :
    Small l r d K' := by
  obtain ⟨C, A, δ, hC, hK', hA⟩ := h
  exact ⟨C, A, δ, hC, hK.trans hK', hA⟩

/-- **Small families on the negative axis.** -/
theorem chordal_small_neg {k ρ : ℝ} (hk : 0 < k) (hk4 : k ≤ 4) (hρ : -2 < ρ) (hρ₂ : k / 2 - 4 < ρ)
    (hρ₃ : ρ < k / 2 - 2) {v : Word} (hv : v.legal) (hvρ : ∀ r, 0 ≤ r → v.cum .left r = ρ) {ι : Type*} [Countable ι]
    {l r : ι → ℝ} (hlr : ∀ i, l i < r i) (d : ι → ℝ≥0∞)
    (hd : ∑' i, d i * ENNReal.ofReal ((r i - l i) ^ al k ρ) ≠ ∞) :
    ∀ᵐ c ∂chordal k v, Small l r d (c.realTrace ∩ Iio 0) := by
  obtain ⟨m, hm, hlaw⟩ := wl_swap hk hv hvρ
  have h := chordal_small hk hk4 hρ hρ₂ hρ₃ hm (l := fun i => -r i) (r := fun i => -l i) (fun i => neg_lt_neg (hlr i)) d
    (by refine (tsum_congr fun i => ?_).trans_ne hd
        rw [show -l i - -r i = r i - l i by ring])
  rw [hlaw] at h
  refine (ae_of_ae_map (mcEquiv.measurable.aemeasurable) h).mono fun c hc => ?_
  refine hc.neg.mono fun x hx => ?_
  exact ⟨mem_mc_real.2 (by rw [neg_neg]; exact hx.1), neg_pos.2 (show x < 0 from hx.2)⟩

end IGBlueprint.Lib.ExtMillerWu
