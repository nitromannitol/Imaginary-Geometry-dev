import IGBlueprint.Lib.N48_1FinBranch
import IGBlueprint.Lib.N29_9FinClosed
import IGBlueprint.Lib.N5_2FinH

/-!
# Node 48.1: the middle ray of a sample, given the outer rays

`mid_of`: for a sample of three rays on a standard space the conditional laws of the middle ray are `Mid`, and almost sure
statements about the three rays pass to the conditional laws and back.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N29_9Fin (Smp3 nu3 codes aem_nu3 exists_middle)
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath StdAe ae_map_of_ae' measurable_rayDecode measurable_rayCode Good rayDecode_rayCode measurableSet_good)

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 3 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 3 → Ray} {e : Ω → Fin 3 → PlaneRay} {j : Ω → Fin 3 → ℤ}

theorem pair3 (S : Smp3 P p θ h γ e j) {k : Fin 3} (hk : (0 : Fin 3) ≠ k) (hd : θ k - θ 0 ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ x ∂P, Pair p (θ 0) (θ k) (e x 0) (nu3 e j k x) := by
  have hs : Function.Injective ![(0 : Fin 3), k] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have S2 := S.pair hs
  filter_upwards [N29_8Geo.ae_pair (N29_2Closed.n29_1_of @N27_5Closed.n27_5 @N28_2Proof.n28_2)
    (N29_2Closed.n29_2_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) S.good S.lt S2.fam hd, S2.frozen, S.nice, S2.nu_fine]
    with x a1 a2 a3 a4
  exact a1 _ _ (a3 0).2 a4 a2.1 a2.2.1

/-- The codes of the first and the third ray, and of the middle ray. -/
def outs (e : Ω → Fin 3 → PlaneRay) (j : Ω → Fin 3 → ℤ) (x : Ω) : RayPath × RayPath := (rayCode (e x 0), rayCode (nu3 e j 2 x))

theorem read3 (S : Smp3 P p θ h γ e j) : ∀ᵐ x ∂P, rayDecode (rayCode (e x 0)) = e x 0 ∧
    rayDecode (rayCode (nu3 e j 2 x)) = nu3 e j 2 x ∧ rayDecode (rayCode (nu3 e j 1 x)) = nu3 e j 1 x := by
  filter_upwards [S.nice] with x h2
  exact ⟨rayDecode_rayCode (h2 0).1.full.st.1, rayDecode_rayCode (N26_1Fin.good_addIndex (h2 2).1.full.st.1 _),
      rayDecode_rayCode (N26_1Fin.good_addIndex (h2 1).1.full.st.1 _)⟩

theorem mid_of (S : Smp3 P p θ h γ e j) (hP : StdAe P)
    (hl : 0 ≤ θ 0) (h₁ : θ 0 < θ 1) (h₂ : θ 1 < θ 2) (hr : θ 2 < p.r / p.σ) :
    ∃ κ : Ω → Measure (RayPath × PlaneField),
      (∀ᵐ x ∂P, Mid (κ x) p θ (e x 0) (nu3 e j 2 x) (fun y => rayDecode y.1)) ∧
      (∀ B : Set ((RayPath × RayPath) × RayPath), (∀ᵐ x ∂P, (outs e j x, rayCode (nu3 e j 1 x)) ∈ B) →
        ∀ᵐ x ∂P, ∀ᵐ y ∂κ x, (outs e j x, y.1) ∈ B) ∧
      ∀ B : Set ((RayPath × RayPath) × RayPath), MeasurableSet B → ∀ A : PlaneRay → PlaneRay → Prop,
        (∀ᵐ x ∂P, A (e x 0) (nu3 e j 2 x) → ∀ᵐ y ∂κ x, (outs e j x, y.1) ∈ B) →
        ∀ᵐ x ∂P, A (e x 0) (nu3 e j 2 x) → (outs e j x, rayCode (nu3 e j 1 x)) ∈ B := by
  have hPp : IsProbabilityMeasure P := S.fam.2.1
  have hσ : 0 < p.σ := N29_2.seed_sigma_pos S.good S.lt
  obtain ⟨Z, K, hK, hZm, hZe, hgiv, hmid⟩ := exists_middle
    (N29_2Closed.n29_1_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) (N29_2Closed.n29_2_of @N27_5Closed.n27_5 @N28_2Proof.n28_2)
    (N29_5Closed.n29_5_of @N27_5Closed.n27_5 @N28_2Proof.n28_2)
    (N29_8Plane.plane_graphs_all @N27_5Closed.n27_5 @N28_2Proof.n28_2) S hP hl h₁ h₂ hr
  have hZ1 : Measurable fun x => (Z x).1 := measurable_fst.comp hZm
  have : Nonempty (RayPath × PlaneField) := ⟨(default, 0)⟩
  -- a Borel version of the sequences
  obtain ⟨T, hT, hTg, hTe⟩ := exists_sq (μ := P.map (nu3 e j 1)) (by
    refine (ae_map_iff (aem_nu3 S 1) measurableSet_good).2 ?_
    exact S.nice.mono fun x h1 => N26_1Fin.good_addIndex (h1 1).1.full.st.1 _)
  obtain ⟨G, hGm, hG, hGa⟩ := N29_9Fin.exists_good hTe
  set s : RayPath → Ray := fun c => T (rayDecode c) with hs
  have hsm : Measurable s := hT.comp measurable_rayDecode
  have hmid' := hmid s hsm (fun c n => hTg _ _) (by
    filter_upwards [hZe, read3 S, ae_of_ae_map (aem_nu3 S 1) hTe] with x a1 a2 a3
    rw [a1]
    show T (rayDecode (rayCode _)) = _
    rw [a2.2.2, a3])
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hgiv
  have down : ∀ B : Set ((RayPath × RayPath) × RayPath),
      (∀ᵐ x ∂P, (outs e j x, rayCode (nu3 e j 1 x)) ∈ B) → ∀ᵐ x ∂P, ∀ᵐ y ∂K (Z x).1, (outs e j x, y.1) ∈ B := by
    intro B h1
    have h2 : ∀ᵐ z ∂P.map Z, (z.1, z.2.1) ∈ B := ae_map_of_ae' hZm hP (N24_2Fin.stdAe_std _) (by
      filter_upwards [hZe, h1] with x a1 a2
      rw [a1]; exact a2)
    change ∀ᵐ z ∂P.map (fun x => ((Z x).1, (Z x).2)), (z.1, z.2.1) ∈ B at h2
    rw [hlaw] at h2
    filter_upwards [ae_of_ae_map hZ1.aemeasurable (Measure.ae_ae_of_ae_compProd h2), ae_of_ae_map hZ1.aemeasurable hκK, hZe]
      with x a1 a2 a3
    have a4 : (Z x).1 = outs e j x := by rw [a3]; rfl
    rw [a2, a4] at a1
    rw [a4]; exact a1
  refine ⟨fun x => K (Z x).1, ?_, down, fun B hB A h1 => ?_⟩
  · have b1 : ∀ᵐ x ∂P, ∀ᵐ y ∂K (Z x).1, rayDecode y.1 ∈ G := by
      refine down {q | rayDecode q.2 ∈ G} ?_
      filter_upwards [read3 S, ae_of_ae_map (aem_nu3 S 1) hGa] with x a1 a2
      show rayDecode (rayCode _) ∈ G
      rw [a1.2.2]; exact a2
    have b2 : ∀ᵐ x ∂P, ∀ᵐ y ∂K (Z x).1, Pair p (θ 0) (θ 1) (e x 0) (rayDecode y.1) := by
      have b3 := down {q | Pair p (θ 0) (θ 1) (rayDecode q.1.1) (rayDecode q.2)} (by
        filter_upwards [read3 S, pair3 S (k := 1) (by decide) ⟨by linarith, by linarith⟩] with x a1 a2
        show Pair p (θ 0) (θ 1) (rayDecode (rayCode _)) (rayDecode (rayCode _))
        rw [a1.1, a1.2.2]; exact a2)
      filter_upwards [b3, read3 S] with x a1 a2
      filter_upwards [a1] with y a3
      change Pair p (θ 0) (θ 1) (rayDecode (rayCode _)) (rayDecode y.1) at a3
      rwa [a2.1] at a3
    filter_upwards [b1, b2, hmid', pair3 S (k := 2) (by decide) ⟨by linarith, by linarith⟩] with x a1 a2 a3 a4
    have a5 : (fun y : RayPath × PlaneField => s y.1) =ᵐ[K (Z x).1] fun y => (rayDecode y.1).sequence :=
      a1.mono fun y hy => hG _ hy
    exact ⟨inferInstance, (hsm.comp measurable_fst).aemeasurable.congr a5, a4, a2, by rwa [Measure.map_congr a5] at a3⟩
  · have h2 : ∀ᵐ z ∂P.map (fun x => (Z x).1), A (rayDecode z.1) (rayDecode z.2) →
        ∀ᵐ y ∂K z, (z, y) ∈ (fun q : (RayPath × RayPath) × (RayPath × PlaneField) => (q.1, q.2.1)) ⁻¹' B := by
      refine ae_map_of_ae' hZ1 hP (N24_2Fin.stdAe_std _) ?_
      filter_upwards [h1, hZe, read3 S] with x a1 a2 a3 a4
      have a5 : (Z x).1 = outs e j x := by rw [a2]; rfl
      rw [a5] at a4 ⊢
      rw [a5] at a1
      refine a1 ?_
      change A (rayDecode (rayCode _)) (rayDecode (rayCode _)) at a4
      rwa [a3.1, a3.2.1] at a4
    filter_upwards [N5_2Fin.ae_of_given_on hgiv (hB.preimage (by fun_prop)) h2, hZe, read3 S] with x a1 a2 a3 a4
    have a6 := a1 (by
      rw [a2]
      show A (rayDecode (rayCode _)) (rayDecode (rayCode _))
      rw [a3.1, a3.2.1]; exact a4)
    rw [a2] at a6
    exact a6

end IGBlueprint.Lib.N48_1Fin
