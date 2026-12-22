import IGBlueprint.Lib.N36_2FinDefs
import IGBlueprint.Lib.N19_1CorArc
import IGBlueprint.Lib.N32_3Fin

/-!
# Node 36.2, assembly: samples

`flw`: the variance of the rays. `two_eq`: two samples of the rays from one point agree. `exists_two`, `exists_list`: samples exist, also with
a given sample at one point of the list. `geo_ae`: `Geo` holds for the rays from the points of a list. `exists_trees`: the trees of a
general sample are functions of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law ae_pull)
open IGBlueprint.Lib.N34_5Fin

variable {K : ℝ}

theorem flw (hK : 4 < K) : flowing (dual K) := N19_1Cor.dual_flow hK

theorem dd (hK : 4 < K) : dual (dual K) = K := by
  have : K ≠ 0 := by linarith
  unfold dual; field_simp

theorem per {k : ℝ} (hk : flowing k) : period k = (sd k).r := (sd_r hk).symm

theorem exists_version {k : ℝ} (hk : flowing k) : ∃ F, PlaneVersion (sd k) F := (graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk).2.1

/-- Two samples of the ray from one point agree. -/
theorem smp_eq {k : ℝ} (hk : flowing k) {z : ℂ} {θ : ℝ} {A B : PlaneField → Ray} (hA : Smp k z θ A) (hB : Smp k z θ B) :
    ∀ᵐ h ∂plaw (sd k), A h = B h := by
  obtain ⟨F, hF⟩ := exists_version hk
  obtain ⟨S, -, -, hS⟩ := exists_sample (good hk) hF z θ
  filter_upwards [sample_eq hF hS (id_law k) (hA.ray hk), sample_eq hF hS (id_law k) (hB.ray hk)] with h h1 h2
  rw [h1, h2]

theorem exists_smp {k : ℝ} (hk : flowing k) (z : ℂ) (θ : ℝ) : ∃ A, Smp k z θ A := by
  obtain ⟨F, hF⟩ := exists_version hk
  obtain ⟨S, -, hS, -⟩ := exists_sample (good hk) hF z θ
  exact ⟨S, smp_of hk hS⟩

theorem exists_two {k : ℝ} (hk : flowing k) (z : ℂ) : ∃ L R, Two k z L R := by
  obtain ⟨L, hL⟩ := exists_smp hk z (π/2)
  obtain ⟨R, hR⟩ := exists_smp hk z (-π/2)
  exact ⟨L, R, hL, hR⟩

/-- **A list of points with the given point and target**, and the samples. -/
theorem exists_list {k : ℝ} (hk : flowing k) {z : ℂ} {L R : PlaneField → Ray} (h : Two k z L R) :
    ∃ (q : ℕ → ℂ) (L' R' : ℕ → PlaneField → Ray) (i : ℕ), Sites q z ∧ (∀ i, Two k (q i) (L' i) (R' i)) ∧ q i = z ∧
      L' i = L ∧ R' i = R := by
  obtain ⟨q, hq, -⟩ := exists_sites (fun _ => z) z
  obtain ⟨i, hi⟩ := hq.mem
  choose A B hAB using fun j => exists_two hk (q j)
  refine ⟨q, fun j => if j = i then L else A j, fun j => if j = i then R else B j, i, hq, fun j => ?_, hi, ite_eq_left rfl,
    ite_eq_left rfl⟩
  by_cases hj : j = i
  · subst hj
    simp only [ite_true, hi]
    exact h
  · simp only [hj, ite_false]
    exact hAB j

/-- **The contour and the rays from the points of the list.** -/
theorem geo_ae (h3 : Open34_3) (h4 : Open34_4) {k : ℝ} (hk : flowing k) {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}
    (hq : Sites q u) (h : ∀ i, Two k (q i) (L i) (R i)) : ∀ᵐ x ∂plaw (sd k), Geo k q (L · x) (R · x) (ctr k x) := by
  obtain ⟨F, hF⟩ := exists_version hk
  obtain ⟨L₀, R₀, B, -, -⟩ := exists_base IGBlueprint.Lib.N32_3Fin.n32_3 h3 h4 hk hF hq
  filter_upwards [B.geo, ae_all_iff.2 fun i => smp_eq hk (h i).1 (B.left i).2, ae_all_iff.2 fun i => smp_eq hk (h i).2 (B.right i).2]
    with x h1 h2 h3
  rw [show (L · x) = (L₀ · x) from funext h2, show (R · x) = (R₀ · x) from funext h3]
  exact h1

/-- **The trees of a sample are functions of the field.** -/
theorem exists_trees {k : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : SeedList} {h : Ω → PlaneField} {L R : Ω → Tree}
    (H : WholeTrees k P z h L R) : ∃ L₀ R₀ : PlaneField → Tree, WholeTrees k (plaw (sd k)) z id L₀ R₀ ∧
      HasLawOn P h (plaw (sd k)) ∧ ∀ᵐ x ∂P, L x = L₀ (h x) ∧ R x = R₀ (h x) := by
  obtain ⟨hz, ⟨hk, hf, hP, hh, hL⟩, ⟨-, -, -, -, hR⟩⟩ := H
  have hh' : HasLawOn P h (plaw (sd k)) := by rw [per hk] at hh; exact hh
  obtain ⟨F, hF⟩ := exists_version hk
  choose A _ hA hA' using fun i => exists_sample (good hk) hF (z i) (π/2)
  choose B _ hB hB' using fun i => exists_sample (good hk) hF (z i) (-π/2)
  have e : ∀ {θ : ℝ} {S : ℕ → PlaneField → Ray}, (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (z i) θ id (S i)) →
      planeSamples k θ (plaw (sd k)) z id fun x i => S i x := fun {θ S} hS =>
    ⟨hk, hf, isProb_plaw (good hk), by rw [per hk]; exact id_law k, fun i => (smp_of hk (hS i)).2.2⟩
  refine ⟨fun x i => A i x, fun x i => B i x, ⟨hz, e hA, e hB⟩, hh', ?_⟩
  have hL' : ∀ i, RaySample (.plane (sd k).r) (sd k) P (z i) (π/2) h (fun x => L x i) := fun i => by have := hL i; rw [per hk] at this; exact this
  have hR' : ∀ i, RaySample (.plane (sd k).r) (sd k) P (z i) (-π/2) h (fun x => R x i) := fun i => by have := hR i; rw [per hk] at this; exact this
  filter_upwards [ae_all_iff.2 fun i => sample_eq hF (hA' i) hh' (hL' i), ae_all_iff.2 fun i => sample_eq hF (hB' i) hh' (hR' i)]
    with x h1 h2 using ⟨funext h1, funext h2⟩

theorem two_of_trees {k : ℝ} {z : SeedList} {L R : PlaneField → Tree} (H : WholeTrees k (plaw (sd k)) z id L R) (i : ℕ) :
    Two k (z i) (L · i) (R · i) :=
  ⟨⟨H.2.1.2.1, H.2.1.2.2.2.1, H.2.1.2.2.2.2 i⟩, ⟨H.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2 i⟩⟩

end IGBlueprint.Lib.N36_2Fin
