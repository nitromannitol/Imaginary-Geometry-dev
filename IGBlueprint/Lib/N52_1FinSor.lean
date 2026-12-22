import IGBlueprint.Lib.N52_1FinDefs
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N28_4FinRkA
import IGBlueprint.Lib.N29_12Fin

/-!
# Node 52.1: the lifted lines of a conic pair are ordered by height

`sorted`: step 3, `Sorted p`. Both rays are read from the field. After an integer number of angular periods the angles are
less than one period apart, and node 29.2 gives the order; for equal angles a third ray of an intermediate angle is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : ℝ} {h : Ω → PlaneField}

/-- Two samples of one angle over one plane field agree. -/
theorem sample_unique (hp : p.good) {Φ : WPField p.r → PlaneRay} (hΦ : PlaneVersion p Φ) (hh : HasLawOn P h (plaw p))
    {γ γ' : Ω → Ray} (h1 : RaySample (.plane p.r) p P 0 θ h γ) (h2 : RaySample (.plane p.r) p P 0 θ h γ') :
    ∀ᵐ x ∂P, γ x = γ' x := by
  obtain ⟨S, -, -, h3⟩ := exists_sample hp hΦ 0 θ
  filter_upwards [sample_eq hΦ h3 hh h1, sample_eq hΦ h3 hh h2] with x a b
  rw [a, b]

/-- The lifts of two rays over one field, whose angles differ by less than a period, are ordered. -/
theorem ae_ordered (hp : p.good) (hk : p.q < 4) {Φ : WPField p.r → PlaneRay} (hΦ : PlaneVersion p Φ)
    (h29 : N29_11Fin.Frozen29_2) {S : ℝ → PlaneField → Ray} (hS : ∀ α, Smp p Φ α (S α)) (α β : ℝ) :
    ∀ᵐ h ∂plaw p, ∀ i j : ℤ, α * p.σ + i * p.r < β * p.σ + j * p.r →
      downSet (lf p S h α i) ⊆ downSet (lf p S h β j) := by
  have hr := r_pos hp
  have hσ := σ_pos hp hk
  have hrσ : 0 < p.r / p.σ := div_pos hr hσ
  have := isProb_plaw hp
  have hid : HasLawOn (plaw p) id (plaw p) := ⟨aemeasurable_id, Measure.map_id⟩
  have hgen : ∀ᵐ y ∂entrance p, y.1.generated :=
    N28_4Fin.Rk.ae_entrance_fst hp ((N24_5.planeLaw_rayLaw hp).2.1.mono fun e he => he.1)
  set m : ℤ := ⌊(β - α) * p.σ / p.r⌋ with hm
  set α' : ℝ := α + (m : ℝ) * (p.r / p.σ) with hα'
  have e1 : α' * p.σ = α * p.σ + m * p.r := by rw [hα']; field_simp
  have m1 : (m : ℝ) * p.r ≤ (β - α) * p.σ := (le_div_iff₀ hr).1 (Int.floor_le _)
  have m2 : (β - α) * p.σ < (m + 1) * p.r := (div_lt_iff₀ hr).1 (Int.lt_floor_add_one _)
  have hre : ∀ᵐ h ∂plaw p, ∀ i : ℤ, lf p S h α' i = lf p S h α (m + i) := by
    filter_upwards [sample_unique hp hΦ hid (hS α').sample (N29_2.raySample_reindex hp hσ.ne' (hS α).sample hgen m)]
      with h hh i
    unfold lf
    rw [hh, hα', N29_2.logLine_reindex hσ.ne']
  have key : ∀ᵐ h ∂plaw p, ∀ i j : ℤ, α' * p.σ + i * p.r < β * p.σ + j * p.r →
      downSet (lf p S h α' i) ⊆ downSet (lf p S h β j) := by
    have chain : ∀ f : ℤ → Set ℂ, (∀ n, f n ⊆ f (n + 1)) → ∀ i j, i ≤ j → f i ⊆ f j := fun f hf i j hij =>
      monotone_int_of_le_succ hf hij
    rcases (show 0 ≤ β - α' by
      have : 0 ≤ (β - α') * p.σ := by nlinarith
      exact nonneg_of_mul_nonneg_left this hσ).eq_or_lt with h0 | h0
    · have h0' : β = α' := by linarith
      have hp2 : (β + p.r / p.σ / 2) - β ∈ Ioo 0 (p.r / p.σ) := ⟨by linarith, by linarith⟩
      filter_upwards [ae_pair h29 hp hk hΦ hS hp2] with h hh i j hij
      rw [← h0'] at hij ⊢
      have : (i : ℝ) < j := lt_of_mul_lt_mul_right (by linarith : (i : ℝ) * p.r < j * p.r) hr.le
      exact chain (fun n => downSet (lf p S h β n)) (fun n => (hh n).1.trans (hh n).2) i j (Int.cast_lt.1 this).le
    · have hp2 : β - α' ∈ Ioo 0 (p.r / p.σ) := ⟨h0, by
        rw [lt_div_iff₀ hσ]
        nlinarith⟩
      filter_upwards [ae_pair h29 hp hk hΦ hS hp2] with h hh i j hij
      have h3 : (i : ℝ) * p.r < (j + 1) * p.r := by nlinarith
      have h4 : (i : ℝ) < ((j + 1 : ℤ) : ℝ) := by push_cast; exact lt_of_mul_lt_mul_right h3 hr.le
      have h5 : i ≤ j := Int.lt_add_one_iff.1 (Int.cast_lt.1 h4)
      exact (hh i).1.trans (chain (fun n => downSet (lf p S h β n)) (fun n => (hh n).2.trans (hh (n + 1)).1) i j h5)
  filter_upwards [hre, key] with h h1 h2 i j hij
  have h3 := h2 (i - m) j (by rw [e1]; push_cast; linarith)
  rwa [h1, add_sub_cancel] at h3

/-- **Step 3.** -/
theorem sorted (hp : p.good) (hk : p.q < 4) : Sorted p := by
  intro Ω _ P θ h γ hg
  have hg' : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ := hg
  have h28 : N28_4Fin.Frozen28_2 := N28_2Proof.n28_2
  have h27 : N28_4Fin.Frozen27_5 := frozen27_5
  have h29 : N29_11Fin.Frozen29_2 := N29_2Closed.n29_2_of @h27 h28
  obtain ⟨Φ, hΦ⟩ := N29_2Closed.exists_planeVersion_of_good h27 h28 hp hk
  choose S hS using exists_smp hp hk hΦ
  have hh : HasLawOn P h (plaw p) := hg'.2.2.1
  have hs : ∀ k : Fin 2, ∀ᵐ x ∂P, γ x k = S (θ k) (h x) := fun k => by
    obtain ⟨S', -, h2, h3⟩ := exists_sample hp hΦ 0 (θ k)
    have := isProb_plaw hp
    have h4 := sample_eq hΦ h3 ⟨aemeasurable_id, Measure.map_id⟩ (hS (θ k)).sample
    rw [← hh.2] at h4
    filter_upwards [sample_eq hΦ h3 hh (hg'.2.2.2.1 k), ae_of_ae_map hh.1 h4] with x a b
    rw [a, b]; rfl
  have ho := ae_ordered hp hk hΦ h29 hS (θ 0) (θ 1)
  rw [← hh.2] at ho
  filter_upwards [hs 0, hs 1, ae_of_ae_map hh.1 ho, N28_4Fin.Rk.ae_isLine' hp hk hg'] with x h0 h1 h2 hL i j hij
  have la := hL 0 (θ 0) i
  have lb := hL 1 (θ 1) j
  have hd : downSet (sheets p (θ 0) (γ x 0) i).pos ⊆ downSet (sheets p (θ 1) (γ x 1) j).pos := by
    rw [h0, h1]; exact h2 i j hij
  exact ⟨la, lb, hd, N29_11Fin.up_sub (N29_1.properLine_of_isLine la) (N29_1.properLine_of_isLine lb) hd⟩

end IGBlueprint.Lib.N52_1Fin
