import IGBlueprint.Lib.N39_3FinTail
import IGBlueprint.Lib.N39_3FinVec
import IGBlueprint.Lib.N39_3FinMix
import IGBlueprint.Lib.N39_3FinPyt

/-!
# Node 39.3: the residual field

`residual`: finitely many orthonormal vectors `e l` orthogonal to the tests off `E`, vectors `y l` of the energy space off `E`, and a
random vector `R` of small norm, so that the field in `U` is a mixture (`mix_law`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric

variable {D W U : Window}

/-- The cut to the complement of the obstacle. -/
theorem exists_T (hD : Bornology.IsBounded (points D)) (hn : (points W).Nonempty) (hWD : W ≤ D) (hUW : closure (points U) ⊆ points W)
    (hUc : IsCompact (closure (points U))) {J' : Set ℂ} (hWJ : points W = points D \ J') :
    ∃ T : EH D →L[ℝ] EH W, (∃ B : ℝ, ∀ (n : ℕ) (e : Fin n → EH D), Orthonormal ℝ e → (∀ l, e l ∈ (sub hWD)ᗮ) → ∑ l, ‖T (e l)‖ ^ 2 ≤ B) ∧
      ∀ (φ : Test U) (v : EH D), ⟪rz (asTest W φ), T v⟫ = ⟪rz (asTest D φ), v⟫ := by
  have hA := adm_bdd hD
  have hnD : (points D).Nonempty := hn.mono hWD
  have hU : U ≤ W := subset_closure.trans hUW
  obtain ⟨χ, hχ, hχc, hχW, V, -, hUV, hχV⟩ := N26_1Fin.exists_plateau (U := W) hUc hUW
  have hχJ : Disjoint (tsupport χ) J' := disjoint_left.2 fun x hx hxJ => by
    have := hχW hx
    rw [hWJ] at this
    exact this.2 hxJ
  have hz := fun u hu => mul_zs' (D := D) (U := W) (u := u) hχ hu hχJ hWJ
  obtain ⟨T, hT⟩ := exists_cut hD hχ hχc hz
  refine ⟨T, tail hD hnD hWD hWJ hχ hχc hχW (h := hz) hT, fun φ v => ?_⟩
  refine cut_pair hA (InteractingSLE.GFF.zbAdmissible_mono hWD hA) hnD hn (h := hz) hT (fun z => ?_) v
  rw [up_val (hU.trans hWD), up_val hU]
  by_cases hz : z ∈ points U
  · rw [hχV (hUV (subset_closure hz)), one_mul]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero]

theorem sum_fin {ι A : Type} [AddCommMonoid A] (s : Finset ι) (f : ι → A) : ∑ l : Fin s.card, f (s.equivFin.symm l) = ∑ i ∈ s, f i := by
  rw [← Finset.sum_coe_sort s f]
  exact s.equivFin.symm.sum_comp fun i : s => f i

theorem inj_fin {ι : Type} (s : Finset ι) : Function.Injective fun l : Fin s.card => ((s.equivFin.symm l : s) : ι) :=
  Subtype.val_injective.comp s.equivFin.symm.injective

/-- The norms of the three parts. -/
theorem res_norm (hD : Bornology.IsBounded (points D)) (hn : (points W).Nonempty) (hWD : W ≤ D) (hU : U ≤ W) {T : EH D →L[ℝ] EH W}
    (hpair : ∀ (φ : Test U) (v : EH D), ⟪rz (asTest W φ), T v⟫ = ⟪rz (asTest D φ), v⟫) {ι : Type} {e : ι → EH D}
    (he : Orthonormal ℝ e) (heM : ∀ i, e i ∈ (sub hWD)ᗮ) (s : Finset ι) (φ : Test U) (t : Fin s.card → ℝ) :
    ‖rz (asTest D φ) + ∑ l, t l • e (s.equivFin.symm l)‖ ^ 2 = ‖rz (asTest W φ)‖ ^ 2 +
      ‖(sub hWD)ᗮ.starProjection (rz (asTest D φ)) - ∑ i ∈ s, ⟪rz (asTest W φ), T (e i)⟫ • e i‖ ^ 2 +
        ∑ l, (t l + ⟪rz (asTest W φ), T (e (s.equivFin.symm l))⟫) ^ 2 := by
  obtain ⟨j, -, hj⟩ := exists_inc hWD (adm_bdd hD) hn
  have h1 : (sub hWD).starProjection (rz (asTest D φ)) = j (rz (asTest W φ)) :=
    (hj _ _ fun z => by rw [up_val (hU.trans hWD), up_val hU]).symm
  have h2 := pyth (sub hWD) (e := fun l : Fin s.card => e (s.equivFin.symm l)) (he.comp _ (inj_fin s)) (fun l => heM _) (rz (asTest D φ)) t
  have h3 := sum_fin s fun i => ⟪rz (asTest D φ), e i⟫ • e i
  rw [h1, j.norm_map, h3] at h2
  simp only [hpair]
  exact h2

/-- The residual vector for a given basis. -/
theorem res_vec (hD : Bornology.IsBounded (points D)) (hn : (points W).Nonempty) (hWD : W ≤ D) {T : EH D →L[ℝ] EH W} {B : ℝ}
    (hB : ∀ (n : ℕ) (e : Fin n → EH D), Orthonormal ℝ e → (∀ l, e l ∈ (sub hWD)ᗮ) → ∑ l, ‖T (e l)‖ ^ 2 ≤ B)
    (hpair : ∀ (φ : Test U) (v : EH D), ⟪rz (asTest W φ), T v⟫ = ⟪rz (asTest D φ), v⟫) {ι : Type} {e : ι → EH D}
    (he : Orthonormal ℝ e) (heM : ∀ i, e i ∈ (sub hWD)ᗮ)
    (hex : ∀ x, HasSum (fun i => ⟪x, e i⟫ • e i) ((sub hWD)ᗮ.starProjection x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ι) (R : Lp (EH W) 2 (gffLaw D 0)), ‖R‖ < ε ∧ ∀ φ : Test U, ∀ᵐ h ∂gffLaw D 0, ⟪rz (asTest W φ), R h⟫ =
      Iso (adm_bdd hD) (hn.mono hWD) ((sub hWD)ᗮ.starProjection (rz (asTest D φ)) - ∑ i ∈ s, ⟪rz (asTest W φ), T (e i)⟫ • e i) h := by
  have hA := adm_bdd hD
  have hsum : Summable fun i => ‖T (e i)‖ ^ 2 := by
    refine summable_of_sum_le (c := B) (fun i => sq_nonneg _) fun s => ?_
    rw [← sum_fin s fun i => ‖T (e i)‖ ^ 2]
    exact hB s.card (fun l => e (s.equivFin.symm l)) (he.comp _ (inj_fin s)) fun l => heM _
  obtain ⟨s, R, hR, h1⟩ := vec_res hA (hn.mono hWD) he hsum hε
  refine ⟨s, R, hR, fun φ => h1 _ _ ?_⟩
  have h2 : (fun i => ⟪rz (asTest W φ), T (e i)⟫ • e i) = fun i => ⟪rz (asTest D φ), e i⟫ • e i := funext fun i => by rw [hpair]
  rw [h2]
  exact hex _

theorem residual (hD : Bornology.IsBounded (points D)) (hn : (points W).Nonempty) (hWD : W ≤ D) (hUW : closure (points U) ⊆ points W)
    (hUc : IsCompact (closure (points U))) {J' : Set ℂ} (hWJ : points W = points D \ J') {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (e : Fin m → EH D) (y : Fin m → EH W) (R : Lp (EH W) 2 (gffLaw D 0)) (q : Test U → EH D),
      Orthonormal ℝ e ∧ (∀ l, e l ∈ (sub hWD)ᗮ) ∧ ‖R‖ < ε ∧
      (∀ φ : Test U, ∀ᵐ h ∂gffLaw D 0, ⟪rz (asTest W φ), R h⟫ = Iso (adm_bdd hD) (hn.mono hWD) (q φ) h) ∧
      ∀ (φ : Test U) (t : Fin m → ℝ), ‖rz (asTest D φ) + ∑ l, t l • e l‖ ^ 2 =
        ‖rz (asTest W φ)‖ ^ 2 + ‖q φ‖ ^ 2 + ∑ l, (t l + ⟪rz (asTest W φ), y l⟫) ^ 2 := by
  obtain ⟨T, ⟨B, hB⟩, hpair⟩ := exists_T hD hn hWD hUW hUc hWJ
  have hMc : CompleteSpace (sub hWD)ᗮ := (Submodule.isClosed_orthogonal _).completeSpace_coe
  obtain ⟨ι, e, he, heM, hex⟩ := basis_fam (sub hWD)ᗮ
  obtain ⟨s, R, hR, hRq⟩ := res_vec hD hn hWD hB hpair he heM hex hε
  exact ⟨s.card, fun l => e (s.equivFin.symm l), fun l => T (e (s.equivFin.symm l)), R, _, he.comp _ (inj_fin s), fun l => heM _, hR, hRq,
    res_norm hD hn hWD (subset_closure.trans hUW) hpair he heM s⟩

end IGBlueprint.Lib.N39_3Fin
