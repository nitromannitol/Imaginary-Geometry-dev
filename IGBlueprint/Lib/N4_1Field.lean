import IGBlueprint.Lib.N4_1FieldTail
import InteractingSLE.Spec.Supplement.Aux10FullAux

/-! # Node 4.1, fact 7: the two conditional field laws on the middle cap

`main : FieldAC`. On the part `E` of the middle cap which is not swallowed, the two laws are zero-boundary
fields on the complements of the hulls, read in the two charts, and the second one is shifted by the gap of
the active means. The gap is harmonic and vanishes at the boundary points near `E`, so the laws are
comparable there (`ac_active`). The conditional laws are the limits of the fields on `E` against cut
tests, plus one common independent noise with the covariance of the sealed part (`ac_of_active_noise`);
the trace carries no covariance. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open LQGMetric QuantumZipper
open SupercriticalConformalCovariance.GM24 (smoothDist)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Field

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Gap

/-- The complement of the hull is a simply connected domain. -/
theorem SideAt.domain {N : Nest} {A : Launch} {l r : ℝ} {a : Stage} {S : ℝ≥0} (H : SideAt N A l r a S) :
    IsConnected (QuantumZipper.H \ a.toDrive.hull S) ∧
      IsSimplyConnected (QuantumZipper.H \ a.toDrive.hull S) ∧
        QuantumZipper.H \ a.toDrive.hull S ≠ univ := by
  have hW0 : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using H.tr.zero
  refine ⟨InteractingSLE.Aux10.isConnected_compl_fwdHull H.cont hW0 S.coe_nonneg,
    (InteractingSLE.isHPHull_fwdHull H.cont S.coe_nonneg).2.2.2, fun h => ?_⟩
  have h1 : (0 : ℂ) ∈ QuantumZipper.H \ a.toDrive.hull S := h ▸ mem_univ _
  exact absurd h1.1 (lt_irrefl (0 : ℝ))

theorem main : IGBlueprint.Lib.N4_1Parts.FieldAC := by
  intro q N A B l r K hq hN hA hB hO a b S s f ha hb hI hG Γ Γ' M M' hΓ hΓ' hmean
  obtain ⟨C, hC⟩ := hG
  have HA : SideAt N A l r a S := sideA hN hA hO ha hI
  have HB : SideAt N B l r b (s S) := sideB hN hB hO hb hI
  have T : Two q N A B l r a b S (s S) C := ⟨HA, HB, hI.hull S le_rfl, fun z hz h => by
    have h1 := hC S le_rfl z hz h
    rwa [meanGap, ite_eq_right h] at h1⟩
  have hPΓ := hΓ.1
  have hPΓ' := hΓ'.1
  -- the windows
  let W : Opens ℂ := ⟨act N A a S, HA.isOpen_act⟩
  let E : Opens ℂ := N.middle.inside ⊓ W
  let D₁ : Opens ℂ := ⟨QuantumZipper.H \ a.toDrive.hull S, HA.isOpen_hullc⟩
  let D₂ : Opens ℂ := ⟨QuantumZipper.H \ b.toDrive.hull (s S), HB.isOpen_hullc⟩
  let R : Opens ℂ := ⟨closedIn N A a S, HA.isOpen_closedIn⟩
  have hEW : E ≤ W := inf_le_right
  have hEm : E ≤ N.middle.inside := inf_le_left
  have hWO : (W : Set ℂ) ⊆ points N.outer.inside := fun z hz => hz.1
  have hd₁ : DifferentiableOn ℂ (localCoord A.embed) W := hA.2.2.2.2.2.2.1.mono hWO
  have hi₁ : InjOn (localCoord A.embed) W := (injOn_localCoord hA).mono hWO
  have hm₁ : MapsTo (localCoord A.embed) W D₁ := fun z hz => ⟨(embed_pt hA hz.1).2, hz.2⟩
  have hd₂ : DifferentiableOn ℂ (localCoord B.embed) W := hB.2.2.2.2.2.2.1.mono hWO
  have hi₂ : InjOn (localCoord B.embed) W := (injOn_localCoord hB).mono hWO
  have hm₂ : MapsTo (localCoord B.embed) W D₂ := fun z hz =>
    ⟨(embed_pt hB hz.1).2, fun h => hz.2 ((T.hull z hz.1).2 h)⟩
  have hD₁ : (D₁ : Set ℂ) ⊆ QuantumZipper.H := sdiff_subset
  have hD₂ : (D₂ : Set ℂ) ⊆ QuantumZipper.H := sdiff_subset
  have hmb : Bornology.IsBounded (points N.middle.inside) :=
    (isCompact_closure_cap hN.2.1).isBounded.subset subset_closure
  -- the two fields on the active domains
  obtain ⟨Ω₁, _, P₁, h₁, hP₁, hh₁⟩ := N25_2.exists_zb (zbAdmissible_of_subset_H hD₁)
  obtain ⟨Ω₂, _, P₂, h₂, hP₂, hh₂⟩ := N25_2.exists_zb (zbAdmissible_of_subset_H hD₂)
  obtain ⟨U, hUo, hUm, hUg⟩ := T.exists_nhd
  obtain ⟨c₁, s₁, n₁⟩ := HA.domain
  obtain ⟨c₂, s₂, n₂⟩ := HB.domain
  have hac := ac_active (g := gapFn q A B a b S (s S)) hd₁ hi₁ hm₁ hd₂ hi₂ hm₂ hEW
    (hmb.subset hEm) (zbAdmissible_of_subset_H HA.act_sub) c₁ s₁ n₁ c₂ s₂ n₂ hUo
    ((closure_mono hEm).trans hUm) (fun z hz => T.good_regA (hUg z hz))
    (fun z hz => T.good_regB (hUg z hz)) T.harmonic (fun z hz => T.good_gap (hUg z hz)) hh₁ hh₂
  have hgE : ContinuousOn (gapFn q A B a b S (s S)) E := T.cont_gap.mono hEW
  -- cutoffs and the common noise
  obtain ⟨ρ, r1, r2, r3, r4⟩ := exists_cutoffs E
  obtain ⟨P, hP, hnoise⟩ := exists_noise (m := N.middle.inside) (R := R)
    (fun z hz => inside_le_hWin hN.2.1 hz.1)
    (inside_le_hWin hN.2.1) (A.localField N q M)
  have hvA := fun χ => cov_limits (mid_diff hN hA) (mid_inj hN hA) (mid_maps hN hA) hEm HA.isOpen_hullc hD₁
    (fun z hz hv => ⟨hz, middle_subset_outer hN hz, hv.2⟩) r1 r2 r3 r4 χ
  have hvB := fun χ => cov_limits (mid_diff hN hB) (mid_inj hN hB) (mid_maps hN hB) hEm HB.isOpen_hullc hD₂
    (fun z hz hv => ⟨hz, middle_subset_outer hN hz, fun h =>
      hv.2 ((T.hull z (middle_subset_outer hN hz)).1 h)⟩) r1 r2 r3 r4 χ
  have hgt := fun χ => T.gap_tests (E := E) rfl r1 r2 r3 r4 χ
  -- the mean identity for the finite combinations
  have hfin : ∀ (J : Finset CoordJ) (u : CoordJ → ℝ), B.localField N q M' (fin N.middle.inside J u) =
      (∫ z, meanGap q A B a b S (s S) z * fin N.middle.inside J u z) +
        A.localField N q M (fin N.middle.inside J u) := by
    intro J u
    have e : ∀ z, meanGap q A B a b S (s S) z * fin N.middle.inside J u z =
        ∑ j ∈ J, u j * (meanGap q A B a b S (s S) z * comb N.middle.inside j z) := by
      intro z
      have h1 : fin N.middle.inside J u z = ∑ j ∈ J, u j * comb N.middle.inside j z := by
        classical
        rw [fin]
        induction J using Finset.induction_on with
        | empty => rfl
        | insert i J hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
          rfl
      rw [h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun j _ => (hgt _).1.const_mul _, apply_fin, apply_fin,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, ← hmean j]
    ring
  refine ac_of_active_noise (E := E) (P := P) hac
    (R := fun n => cut (ρ n) (r1 n) (r2 n))
    (a := fun φ => ∫ z, gapFn q A B a b S (s S) z * φ z)
    (a₀ := fun χ => ∫ z, meanGap q A B a b S (s S) z * χ z)
    (M := fun χ => A.localField N q M χ) (w := fun χ => greenCov R χ χ)
    (fun φ => active_cf (hd₂.mono hEW) (hi₂.mono hEW) (hm₂.mono_left hEW) hD₂ hh₂ hgE φ)
    (fun φ => (active_zero (hd₁.mono hEW) (hi₁.mono hEW) (hm₁.mono_left hEW) hD₁ hh₁ φ).1)
    (fun φ => (active_zero (hd₁.mono hEW) (hi₁.mono hEW) (hm₁.mono_left hEW) hD₁ hh₁ φ).2)
    hnoise (fun χ => (hvA χ).2) (fun χ => (hgt χ).2) (fun χ => (hvB χ).1) (fun χ => (hvA χ).1) ?_ ?_
  · intro J u
    have h1 := HB.local_cf q hΓ' (fin N.middle.inside J u)
    rw [hfin, closedIn_eq hN hA hB hI] at h1
    exact h1
  · intro J u
    exact HA.local_cf q hΓ (fin N.middle.inside J u)

end IGBlueprint.Lib.N4_1Field
