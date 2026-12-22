import IGBlueprint.Lib.N25_6FinPla
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N22_1FinExistsExit

/-!
# Node 25.6, first clause: the interior tests

`interiorTests`: the disk half and the proper-domain half of `InteriorTests`, from the frozen 22.1.
Only the uniqueness of the law of the exit pair is used (`interiorTests_of_unique`): it identifies
the selected law with the constructed one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N22_1Fin (Setup StdAe ray lvl rcd dec isEntrance exists_setup exists_outer)
open IGBlueprint.Lib.N21_2Fin (GivenL)

variable {p : Seed} {ν : Measure (PlanePair p)} {m : ℂ → ℝ} {V O U : Window} {T : ℝ}
  {M₀ : PlanePair p → PlaneField}

/-- **Almost every record has a comparison fibre.** -/
theorem ae_fibre (S : Setup p ν m V O U T M₀) {τ : PlaneRay → ℝ} (hτ : exitStop V S.law τ)
    {κ : Kernel (ℝ × PlaneRay) (PlanePair p × Fld U)} [IsMarkovKernel κ]
    (hκ : GivenL S.Q (fun x => rcd τ (ray V T M₀ x)) id κ) {L : CircleWord → Measure DiskPair}
    (hL : ∀ σ : PlaneRay → ℝ, RecordStop (ν.map Prod.fst) PlaneRay.past σ →
      Given ν (fun x => x.1.record p.ρ (σ x.1)) (fun x => rdg p (σ x.1) x)
        (fun z => (L z.2.2).map (diskReduction p.r))) :
    ∀ᵐ y ∂S.Q.map fun x => rcd τ (ray V T M₀ x),
      Fibre p V O U m y.1 y.2 (κ y) (lvl T M₀) S.pairMap L := by
  have := S.prob
  have h1 : ∀ᵐ x ∂S.Q, ∀ y, rcd τ (ray V T M₀ x) = y → Pt p V O U y.1 y.2 (lvl T M₀ x) x := by
    filter_upwards [S.ae_of_plane S.ae_good_plane, S.ae_of_plane S.hJ.2.2.1, S.ae_of_plane S.hleave,
      S.ae_le_exit hτ, N22_1Fin.exists_gap S.hp S.hJ S.hsnd S.hU S.hOU S.hO] with x a1 a2 a3 a4 a5
    rintro y rfl
    exact ⟨a1, a2, a3.1, a4, rfl, a5⟩
  filter_upwards [ae_record S hτ hκ, fibre' hκ h1, fibre' hκ S.pairMap_eq, ae_gauss S hτ hκ,
    ae_compare S hτ hκ hL] with y b1 b2 b3 b4 b5
  obtain ⟨M, hM, -, hc⟩ := b4
  have hdec : (dec p y).2.2 = y.2.initial p.ρ y.1 := by
    show (N20_0.planeContinuous y.2).initial p.ρ y.1 = _
    rw [show N20_0.planeContinuous y.2 = y.2 from ite_eq_left ⟨⟨b1.1.1, b1.1.2.1⟩, b1.1.2.2⟩]
  rw [hdec] at b5
  exact ⟨inferInstance, b1.1, (b1.2.and b2).mono fun x hx => hx.2 y hx.1, S.measurable_pairMap, b3,
    ⟨M, hM, hc⟩, b5⟩

/-- **The first clause of node 25.6, from the uniqueness of the exit law only.** -/
theorem interiorTests_of_unique (hQ : ∀ p : Seed, p.good → ∀ (U : Window) (m : ℂ → ℝ),
    properData U m → ∀ V, exitWindow V U → N22_1Fin.UniqueExit p U m V) {k : ℝ} (hk : 0 < k) :
    InteriorTests k := by
  refine ⟨diskTests hk, ?_⟩
  rintro U V m hU hV p hp rfl
  intro J τ hτ
  obtain ⟨O, hO, hVO⟩ := exists_outer hU hV
  obtain ⟨T, M₀, S⟩ := exists_setup hp hU hV.1 hO.2.2 hVO
  have hent := isEntrance hp
  have := S.prob
  have := S.prob_law
  have hJ : S.law = J := N22_1Fin.eq_exitJoint (hQ p hp U m hU V hV) S.prescription
  rw [← hJ] at hτ ⊢
  have hne : Nonempty (PlanePair p × Fld U) := nonempty_of_isProbabilityMeasure S.Q
  obtain ⟨κ, hκm, hκ⟩ := exists_kernel S.std (S.aem_rcd hτ)
  obtain ⟨L, hL, hres⟩ := hent.2.2.2
  -- the record on the exit pair
  set F : ExitPair U → ℝ × PlaneRay := fun x => (τ x.1, x.1.absolute (τ x.1)) with hF
  have hFm : AEMeasurable F S.law := N22_1Fin.aemeasurable_record S.ae_good_law hτ.1.1
  have hFe : (fun x => F (S.pairMap x)) =ᵐ[S.Q] fun x => rcd τ (ray V T M₀ x) := by
    filter_upwards [S.pairMap_eq] with x hx
    show (τ (S.pairMap x).1, (S.pairMap x).1.absolute (τ (S.pairMap x).1)) = _
    rw [hx]; rfl
  have hFmap : S.law.map F = S.Q.map fun x => rcd τ (ray V T M₀ x) := by
    show (S.Q.map S.pairMap).map F = _
    rw [AEMeasurable.map_map_of_aemeasurable hFm S.measurable_pairMap.aemeasurable]
    exact Measure.map_congr hFe
  let K : Kernel (ℝ × PlaneRay) (ExitPair U) := κ.map S.pairMap
  have hKm : IsMarkovKernel K := Kernel.IsMarkovKernel.map κ S.measurable_pairMap
  have hK : ∀ y, K y = (κ y).map S.pairMap := fun y => Kernel.map_apply _ S.measurable_pairMap _
  have g1 : GivenL S.Q (fun x => F (S.pairMap x)) S.pairMap K :=
    (hκ.output (T := fun z => S.pairMap z.2) (S.measurable_pairMap.comp measurable_snd)
      (ae_of_all _ fun x => (hK _).symm)).congr hFe.symm (ae_eq_refl _)
  have g2 : GivenL S.law F id K := by
    refine ⟨hFm, aemeasurable_id, fun f hf => ?_⟩
    have a1 : AEMeasurable (fun z : ExitPair U => f (F z, id z)) (S.Q.map S.pairMap) :=
      hf.comp_aemeasurable (hFm.prodMk aemeasurable_id)
    have a2 : AEMeasurable (fun z : ExitPair U => ∫⁻ c, f (F z, c) ∂K (F z)) (S.Q.map S.pairMap) :=
      (Measurable.lintegral_kernel_prod_right' (κ := K) hf).comp_aemeasurable hFm
    show ∫⁻ z, f (F z, id z) ∂S.Q.map S.pairMap = ∫⁻ z, ∫⁻ c, f (F z, c) ∂K (F z) ∂S.Q.map S.pairMap
    rw [lintegral_map' a1 S.measurable_pairMap.aemeasurable,
      lintegral_map' a2 S.measurable_pairMap.aemeasurable]
    exact g1.test f hf
  refine ⟨K, g2.given, ?_⟩
  rw [hFmap]
  filter_upwards [ae_fibre S hτ hκ hres] with y hy
  intro o N ha hu hun hmaps
  rw [hK]
  exact hy.tested hp hL hU.1.2 hU.2.2.2.2 hV.1 hVO hO.2.2 ha hu hun hmaps

/-- **The first clause of node 25.6, from the frozen 22.1.** -/
theorem interiorTests (h22 : Frozen22_1) {k : ℝ} (hk : 0 < k) : InteriorTests k :=
  interiorTests_of_unique (fun p hp U m hU V hV J J' hJ hJ' => by
    obtain ⟨_, -, huq⟩ := ((h22 p U m hp hU).1 V hV).1
    exact (huq _ hJ).trans (huq _ hJ').symm) hk

end IGBlueprint.Lib.N25_6Fin
