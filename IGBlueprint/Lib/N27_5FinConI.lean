import IGBlueprint.Lib.N27_5FinConH

/-!
# Node 27.5, the conic side: the relation for almost every plane pair

`exitHits`: `ExitHits k`, that is `CRel` for almost every plane pair. The rational times and countably many open sets
suffice in `law_hits`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint
open IGBlueprint.Lib.N28_2Fin (arc)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N27_3K8 (lower_Q)

/-- Finite unions of members of a countable basis. -/
def unB (F : Finset (TopologicalSpace.countableBasis ℂ)) : Set ℂ := ⋃ i ∈ F, i.1

theorem isOpen_unB (F : Finset (TopologicalSpace.countableBasis ℂ)) : IsOpen (unB F) :=
  isOpen_biUnion fun i _ => TopologicalSpace.isOpen_of_mem_countableBasis i.2

theorem exists_unB {K D : Set ℂ} (hK : IsCompact K) (hD : IsOpen D) (hKD : K ⊆ D) :
    ∃ F, K ⊆ unB F ∧ unB F ⊆ D := by
  classical
  let I := {i : TopologicalSpace.countableBasis ℂ // i.1 ⊆ D}
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : I => i.1.1)
    (fun i => TopologicalSpace.isOpen_of_mem_countableBasis i.1.2) fun x hx => by
      obtain ⟨b, hb, hxb, hbD⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open (hKD hx) hD
      exact mem_iUnion.2 ⟨⟨⟨b, hb⟩, hbD⟩, hxb⟩
  refine ⟨t.image Subtype.val, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion₂.2 ⟨i.1, Finset.mem_image_of_mem _ hi, hx'⟩
  · obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.1 hx
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hi
    exact i'.2 hx'

/-- **The relation for almost every plane pair.** -/
theorem exitHits {k : ℝ} (hk : flowing k) (hS : ShortHelpers k) : ExitHits k := by
  intro p hp hpk V O N l hV0 hVc hVO hO q ι _ w hq hw m s c ρ hcN hcl h0 hl
  subst hpk
  obtain ⟨R, hR⟩ := hO.isBounded.subset_ball (0 : ℂ)
  have hVO' : points V ⊆ points (around O l.z) := subset_closure.trans hVO.2
  have hR0 : 0 < R := pos_of_mem_ball (hR (subset_closure (hVO' hV0)))
  obtain ⟨g1, g2, g3⟩ := N28_2Fin.disc_facts (q := 0) hR0
  have hpt : points (ballWin 0 R) = ball 0 R := Metric.isOpen_ball.interior_eq
  have hU : properData (ballWin 0 R) 0 := ⟨g1, g3, by rw [hpt]; exact mem_ball_self hR0, g2, fun _ _ =>
    InnerProductSpace.harmonicAt_const 0⟩
  have hOU : insideCompactly (around O l.z) (ballWin 0 R) := ⟨hO, by rw [hpt]; exact hR⟩
  have hV : exitWindow V (ballWin 0 R) := ⟨hV0, hVc, hVO.1, (hVO.2.trans subset_closure).trans hOU.2⟩
  obtain ⟨T, M₁, S⟩ := N22_1Fin.exists_setup hp hU hV0 hOU hVO
  have hJ : ExitPrescription p 0 V (exitJoint p 0 V (ballWin 0 R)) :=
    N22_1Fin.exitJoint_spec ⟨_, S.prescription⟩
  have : IsProbabilityMeasure (exitJoint p 0 V (ballWin 0 R)) := hJ.1.1
  have hlaw : ∀ᵐ x ∂exitJoint p 0 V (ballWin 0 R), ∀ r v : ℚ, ∀ F F' : Finset (TopologicalSpace.countableBasis ℂ),
      (s : ℝ) < r → (r : ℝ) < v → unB F' ⊆ ball c ρ →
      (s : ℝ) ≤ x.1.exitTime V → (∀ u < (s : ℝ), x.1.η u ≠ x.1.η s) → x.1.η s ∈ ball (c - l.z) ρ →
      l.log (x.1.η s + l.z) = deck m (x.1.tipLog s) → (v : ℝ) ≤ x.1.exitTime V →
      (∀ y ∈ Ioc (s : ℝ) v, x.1.η y ∈ ball (c - l.z) ρ ∧ x.1.η y ∉ x.1.trace s) → x.1.η r + l.z ∈ unB F →
      (∀ y ∈ Icc (r : ℝ) v, x.1.η y + l.z ∈ unB F') →
        HitsK (.flow p.q 0 0) 0 q w (sheetF p l m (ballWin c ρ) x.2) (unB F) (unB F')
          (arc (fun y => x.1.η y + l.z) r v) := by
    refine ae_all_iff.2 fun r => ae_all_iff.2 fun v => ae_all_iff.2 fun F => ae_all_iff.2 fun F' => ?_
    by_cases h : (s : ℝ) < r ∧ (r : ℝ) < v ∧ unB F' ⊆ ball c ρ
    · filter_upwards [law_hits (l := l) hp hk hS hU hV hq hw m s hcN hcl h0 hl h.1 h.2.1 (isOpen_unB F)
        (isOpen_unB F') h.2.2] with x hx _ _ _
      exact hx
    · exact .of_forall fun x h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  refine lower_Q S (S.of_law (R := fun y => CRel p.q p V l m q w s c ρ (restrictField (around O l.z) y.2) y.1) ?_)
  rw [N22_1Fin.eq_exitJoint (N22_1Fin.uniqueExit p hp _ _ hU V hV) S.prescription]
  filter_upwards [hlaw, N22_1Fin.ae_adm hJ] with x hx hadm h1 h2 h3 h4 r v hsr hrv hv hst O' D hO' hD hr hrD hDc
  have hsh : ∀ y, y ∈ ball c ρ → y - l.z ∈ ball (c - l.z) ρ := fun y hy => by
    rw [mem_ball_iff_norm] at hy ⊢
    rwa [sub_sub_sub_cancel_right]
  rw [sheetF_restrict hl (subset_closure.trans hOU.2) fun y hy =>
    hVO' (hcl (subset_closure (hsh y hy)))]
  obtain ⟨F, f1, f2⟩ := exists_unB (isCompact_singleton (x := x.1.η r + l.z)) hO' (singleton_subset_iff.2 hr)
  have hK : IsCompact ((fun y => x.1.η y + l.z) '' Icc (r : ℝ) v) :=
    isCompact_Icc.image (hadm.continuous_η.add continuous_const)
  obtain ⟨F', f3, f4⟩ := exists_unB hK hD (by rintro _ ⟨y, hy, rfl⟩; exact hrD y hy)
  exact (hx r v F F' hsr hrv (f4.trans hDc) h1 h2 h3 h4 hv hst (singleton_subset_iff.1 f1)
    fun y hy => f3 ⟨y, hy, rfl⟩).mono f2 f4

end IGBlueprint.Lib.N27_5Fin
