import IGBlueprint.Lib.N46_1NoiLoc
import IGBlueprint.Lib.N25_5BankTests
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Node 46.1, `arc_noise`: from boundary values near each point to the bank tests

`vanish_of_bv`: the boundary value zero in a small half disk makes the bank tests of a small bump vanish. `vanish_of_local`: if this holds near each
point of the interval, it holds for every smooth function with compact support in the interval, by a partition of unity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ContDiff Manifold

namespace IGBlueprint.Lib.N46_1Noise

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N26_6 (bb gb)

/-- The smooth functions with compact support in `S`. -/
structure Sm (S : Set ℝ) (χ : ℝ → ℝ) : Prop where
  sm : ContDiff ℝ ∞ χ
  cs : HasCompactSupport χ
  sub : tsupport χ ⊆ S

theorem Sm.mono {S T : Set ℝ} {χ : ℝ → ℝ} (h : Sm S χ) (hST : S ⊆ T) : Sm T χ := ⟨h.sm, h.cs, h.sub.trans hST⟩

/-- The bank tests of `χ` vanish on the field `k`. -/
def Vanish {r : ℝ} (k : Fld (hCap r)) (χ : ℝ → ℝ) : Prop := Tendsto (fun n => k (bankTest (hCap r) χ n)) atTop (𝓝 0)

theorem coe_test {r : ℝ} (hr : 0 < r) {χ : ℝ → ℝ} (h : Sm (Ioo (-r) r) χ) :
    ∀ᶠ n in atTop, (bankTest (hCap r) χ n : ℂ → ℝ) = gb bb χ (2 ^ n) := by
  obtain ⟨ρ, h0, hρ, hS⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < r ∧ tsupport χ ⊆ Ioo (-ρ) ρ := by
    rcases (tsupport χ).eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, hr, by rw [he]; exact empty_subset _⟩
    · obtain ⟨y, hy, hmax⟩ := h.cs.isCompact.exists_isMaxOn hne continuous_abs.continuousOn
      have h1 : |y| < r := abs_lt.2 (h.sub hy)
      refine ⟨(|y| + r) / 2, by positivity, by linarith, fun z hz => abs_lt.1 ?_⟩
      have h2 : |z| ≤ |y| := hmax hz
      linarith
  have h1 : Tendsto (fun n : ℕ => ρ + ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (ρ + 0)) :=
    N59_2Fin.tendsto_tn.const_add ρ
  rw [add_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hρ)] with n hn
  exact N25_5BankTests.bankTest_exact h0 h.sm hS hn

theorem Vanish.congr_add {r : ℝ} (hr : 0 < r) {k : Fld (hCap r)} {χ χ₁ χ₂ : ℝ → ℝ} (h : Sm (Ioo (-r) r) χ) (h₁ : Sm (Ioo (-r) r) χ₁)
    (h₂ : Sm (Ioo (-r) r) χ₂) (he : ∀ x, χ x = χ₁ x + χ₂ x) (v₁ : Vanish k χ₁) (v₂ : Vanish k χ₂) : Vanish k χ := by
  have h3 := v₁.add v₂
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [coe_test hr h, coe_test hr h₁, coe_test hr h₂] with n e e₁ e₂
  rw [← map_add]
  congr 1
  refine DFunLike.ext _ _ fun z => ?_
  show (bankTest (hCap r) χ₁ n : ℂ → ℝ) z + (bankTest (hCap r) χ₂ n : ℂ → ℝ) z = (bankTest (hCap r) χ n : ℂ → ℝ) z
  rw [e, e₁, e₂]
  unfold gb
  rw [he]; ring

/-- **A boundary value in a small half disk makes the bank tests of the small bumps vanish.** -/
theorem vanish_of_bv {r : ℝ} {k : Fld (hCap r)} {U : Window} (hU : U ≤ hCap r) {I : Set ℝ} (hb : boundaryValue (restrictField U k) I 0)
    {χ : ℝ → ℝ} (h : Sm I χ) : Vanish k χ := by
  have hbs := N26_6.bumpIn_spec
  let F : ℂ → ℝ := fun z => χ z.re * bb z.im
  have hF : ContDiff ℝ ∞ F := (h.sm.comp Complex.reCLM.contDiff).mul (hbs.1.comp Complex.imCLM.contDiff)
  let K : Set ℂ := Complex.equivRealProdCLM ⁻¹' (tsupport χ ×ˢ tsupport bb)
  have hK : IsCompact K := Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2 (h.cs.prod hbs.2.1)
  have hFK : tsupport F ⊆ K := by
    refine closure_minimal (fun z hz => ?_) hK.isClosed
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz), subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  let Φ : PlaneTest := ⟨F, hF, hK.of_isClosed_subset (isClosed_tsupport _) hFK, subset_univ _⟩
  have hKH : K ⊆ H := fun z hz => by
    have h1 : z.im ∈ Ioo (1 / 2 : ℝ) 1 := hbs.2.2.1 hz.2
    show 0 < z.im
    linarith [h1.1]
  obtain ⟨h1, h2⟩ := hb K hK hKH (by rintro _ ⟨z, hz, rfl⟩; exact h.sub hz.1) (fun _ => Φ) (fun _ => hFK) ⟨_, fun _ => le_rfl⟩
  simp only [zero_mul, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [h1] with n hn
  rw [N2_3R.restrictField_apply hU]
  congr 1
  have h3 : (asTest U (thinTest Φ n) : ℂ → ℝ) = thinTest Φ n := funext (N59_2Fin.asTest_thin hn)
  show asTest (hCap r) (asTest U (thinTest Φ n) : ℂ → ℝ) = asTest (hCap r) _
  rw [h3]
  congr 1
  funext z
  show (2 : ℝ) ^ n * (χ _ * bb _) = _
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
  simp only [mul_zero, mul_one, sub_zero, add_zero, zero_add]
  show _ = χ z.re * (2 : ℝ) ^ n * bb ((2 : ℝ) ^ n * z.im)
  ring

/-- A smooth function with support in two open sets is a sum of two such functions. -/
theorem split {S O₁ O₂ : Set ℝ} (h1 : IsOpen O₁) (h2 : IsOpen O₂) {χ : ℝ → ℝ} (h : Sm S χ) (hO : tsupport χ ⊆ O₁ ∪ O₂) :
    ∃ χ₁ χ₂ : ℝ → ℝ, Sm (S ∩ O₁) χ₁ ∧ Sm (S ∩ O₂) χ₂ ∧ ∀ x, χ x = χ₁ x + χ₂ x := by
  have hA : IsClosed (tsupport χ \ O₂) := (isClosed_tsupport χ).sdiff h2
  have hA1 : tsupport χ \ O₂ ⊆ O₁ := fun x hx => (hO hx.1).resolve_right hx.2
  obtain ⟨T, hT, hAT, hTO⟩ := normal_exists_closure_subset hA h1 hA1
  obtain ⟨a, ha1, ha0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ) hA (t := T) (by rwa [hT.interior_eq])
  have has : ContDiff ℝ ∞ a := a.contMDiff.contDiff
  have hsa : tsupport (a : ℝ → ℝ) ⊆ O₁ := (closure_mono fun x hx => by
    by_contra h0; exact hx (ha0 x h0)).trans hTO
  refine ⟨fun x => a x * χ x, fun x => (1 - a x) * χ x, ⟨has.mul h.sm, h.cs.mul_left, fun x hx => ?_⟩,
    ⟨(contDiff_const.sub has).mul h.sm, h.cs.mul_left, fun x hx => ?_⟩, fun x => by ring⟩
  · exact ⟨h.sub (tsupport_mul_subset_right hx), hsa (tsupport_mul_subset_left hx)⟩
  · have h3 : x ∈ tsupport χ := tsupport_mul_subset_right (f := fun x => 1 - a x) hx
    refine ⟨h.sub h3, ?_⟩
    by_contra hx2
    have h4 : ∀ᶠ y in 𝓝 x, a y = 1 := ha1.filter_mono (nhds_le_nhdsSet (show x ∈ tsupport χ \ O₂ from ⟨h3, hx2⟩))
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    filter_upwards [h4] with y hy
    show (1 - a y) * χ y = 0
    rw [hy, sub_self, zero_mul]

/-- **From small bumps to all bumps.** -/
theorem vanish_of_local {r : ℝ} (hr : 0 < r) {k : Fld (hCap r)}
    (hl : ∀ x ∈ Ioo (-r) r, ∃ O : Set ℝ, IsOpen O ∧ x ∈ O ∧ ∀ χ, Sm (Ioo (-r) r ∩ O) χ → Vanish k χ) {χ : ℝ → ℝ} (h : Sm (Ioo (-r) r) χ) :
    Vanish k χ := by
  have key : ∃ O : Set ℝ, IsOpen O ∧ tsupport χ ⊆ O ∧ ∀ χ', Sm (Ioo (-r) r ∩ O) χ' → Vanish k χ' := by
    refine h.cs.isCompact.induction_on (p := fun K => ∃ O : Set ℝ, IsOpen O ∧ K ⊆ O ∧ ∀ χ', Sm (Ioo (-r) r ∩ O) χ' → Vanish k χ') ?_ ?_ ?_ ?_
    · refine ⟨∅, isOpen_empty, Subset.rfl, fun χ' h' => ?_⟩
      have h1 : tsupport χ' = ∅ := subset_empty_iff.1 (h'.sub.trans inter_subset_right)
      have h2 : χ' = fun _ => 0 := tsupport_eq_empty_iff.1 h1
      have h3 : Sm (Ioo (-r) r) χ' := h'.mono inter_subset_left
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [coe_test hr h3] with n hn
      have h4 : bankTest (hCap r) χ' n = 0 := DFunLike.ext _ _ fun z => by
        show (bankTest (hCap r) χ' n : ℂ → ℝ) z = 0
        rw [hn, h2]; simp [gb]
      rw [h4, map_zero]
    · rintro s t hst ⟨O, h1, h2, h3⟩; exact ⟨O, h1, hst.trans h2, h3⟩
    · rintro s t ⟨O₁, a1, a2, a3⟩ ⟨O₂, b1, b2, b3⟩
      refine ⟨O₁ ∪ O₂, a1.union b1, union_subset_union a2 b2, fun χ' h' => ?_⟩
      obtain ⟨χ₁, χ₂, c1, c2, c3⟩ := split a1 b1 (h'.mono inter_subset_left) (h'.sub.trans inter_subset_right)
      exact Vanish.congr_add hr (h'.mono inter_subset_left) (c1.mono inter_subset_left) (c2.mono inter_subset_left) c3 (a3 _ c1) (b3 _ c2)
    · intro x hx
      obtain ⟨O, h1, h2, h3⟩ := hl x (h.sub hx)
      exact ⟨O, mem_nhdsWithin_of_mem_nhds (h1.mem_nhds h2), O, h1, Subset.rfl, h3⟩
  obtain ⟨O, -, h2, h3⟩ := key
  exact h3 χ ⟨h.sm, h.cs, fun x hx => ⟨h.sub hx, h2 hx⟩⟩

end IGBlueprint.Lib.N46_1Noise
