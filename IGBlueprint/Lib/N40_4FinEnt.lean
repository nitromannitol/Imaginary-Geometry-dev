import IGBlueprint.Lib.N40_4FinCnd
import IGBlueprint.Lib.N40_4FinBme
import IGBlueprint.Lib.N40_4FinEqu
import IGBlueprint.Lib.N43_3FinField

/-!
# Node 40.4: the field in a gap, given the walls and the switched ray up to the entry; `EntryStep`

`entry_indep`: given the walls, the data at the entry of a gap are independent of the field of the gap, since they do not change
under the slides over the gap (`inv_ae`). `entryStep`: `EntryStep` from the shared statement of node 40.3.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt LQGMetric.MarkovHarm QuantumZipper
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N40_3Fin (Repaired40_3)
open IGBlueprint.Lib.N22_1Fin (lapT)

variable {p : Seed} {K : ℝ} {u : StrictPlan} {l : Lens} {a c : Passage}

/-- The map of a gap into the plane. -/
theorem project_conf (hl : l.incident a c) (hi : InjOn Complex.exp (a.gapRegion c)) :
    DifferentiableOn ℂ l.project (points hWin) ∧ InjOn l.project (points hWin) ∧
      l.project '' points hWin = Complex.exp '' points l.dom := by
  obtain ⟨hd, hb⟩ := (N34_5FinDsk.coord_conf (S := H) (V := points l.dom) hl.1.1).2
  have hUG : points l.dom ⊆ a.gapRegion c := by
    obtain ⟨z, hz, hU⟩ := hl.2.1
    rw [hU]; exact connectedComponentIn_subset _ _
  refine ⟨Complex.differentiable_exp.comp_differentiableOn hd, (hi.mono hUG).comp hb.injOn hb.mapsTo, ?_⟩
  show (Complex.exp ∘ l.liftMap) '' H = _
  rw [image_comp]; exact congrArg _ hb.image_eq

theorem corr_cont' (hv : l.valid) : ContinuousOn (fun z => 0*p.σ - (p.A+p.σ)*(l.liftMap z).im -
      p.b*(l.liftMap z).re - p.σ*l.argument z) H := by
  have h1 := (N34_5FinDsk.lift_conf hv).1.continuousOn
  have h2 := (N34_5FinDsk.arg_lens hv).1
  exact ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1))).sub
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub (continuousOn_const.mul h2)

/-- The field of a gap is read by tests of the plane. -/
theorem field_rule (hl : l.incident a c) (hi : InjOn Complex.exp (a.gapRegion c)) :
    ∃ (P : HTest → Test ⊤) (C : HTest → ℝ), (∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ l.project '' points hWin) ∧
      (∀ (h : PlaneField) φ, l.field p 0 h φ = h (P φ) + C φ) ∧
      ∀ φ, ∀ z ∈ points hWin, P φ (l.project z) * ‖deriv l.project z‖ ^ 2 = φ z := by
  obtain ⟨hd, hj, -⟩ := project_conf hl hi
  obtain ⟨P, h1, h2, -, h4⟩ := N4_6FieldCompose.pullAdd_rule (U := ⊤) hd hj (fun _ _ => trivial) (corr_cont' (p := p) hl.1)
  exact ⟨P, _, h1, h2, h4⟩

theorem measurable_gap (hl : l.incident a c) (hi : InjOn Complex.exp (a.gapRegion c)) :
    Measurable (l.field p 0 : PlaneField → HField) := by
  obtain ⟨P, C, -, h2, -⟩ := field_rule (p := p) hl hi
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [h2]
  exact (measurable_distOn_apply _).add_const _

/-- **The data at the entry are independent of the field of the gap.** -/
theorem entry_indep {J : Measure PlaneField} [IsProbabilityMeasure J] {F : ℕ → Sl}
    (hF : ∀ (A : Opens ℂ), A ≤ ⊤ → ∀ (f : zsSub (A : Set ℂ)) (ε : ℝ), 0 < ε →
      ∃ᶠ j in atTop, ∃ h : (F j).1 ∈ zeroSpace (A : Set ℂ), ‖gradLin A f - gradLin A ⟨(F j).1, h⟩‖ < ε)
    (hl : l.incident a c) (hi : InjOn Complex.exp (a.gapRegion c)) {b : Steps} (hb : b.valid)
    (hlaw : HasLawOn J (l.field p 0) b.law) {X : Type} [MeasurableSpace X] {N : PlaneField → X} (hN : AEMeasurable N J)
    (hT : ∀ (q : ℚ) j, tsupport (F j).1 ⊆ Complex.exp '' points l.dom →
      J.map (fun h => h + regular ⊤ ((q:ℝ) • F j).1) = J.withDensity (dens ((q:ℝ) • F j)) ∧
        ∀ᵐ h ∂J, N (h + regular ⊤ ((q:ℝ) • F j).1) = N h) : IndepFun N (l.field p 0) J := by
  obtain ⟨hd, hj, him⟩ := project_conf hl hi
  obtain ⟨P, C, h1, h2, h4⟩ := field_rule (p := p) hl hi
  refine indep_of_split hlaw.1 hN fun A hA φ => ?_
  have hNm : AEStronglyMeasurable ((N ⁻¹' A).indicator fun _ => (1:ℂ)) J :=
    (aestronglyMeasurable_const (b := (1:ℂ))).indicator₀ (hN.nullMeasurableSet_preimage hA)
  have hC : ∀ h, ‖(N ⁻¹' A).indicator (fun _ => (1:ℂ)) h‖ ≤ 1 := fun h => by
    by_cases hh : h ∈ N ⁻¹' A
    · rw [indicator_of_mem hh, norm_one]
    · rw [indicator_of_notMem hh, norm_zero]; exact zero_le_one
  refine split_all N7_1F.hWin_adm ⟨Complex.I, by show 0 < Complex.I.im; simp⟩ (N43_3Fin.mean_loc hb) hlaw.1 hlaw.2 hNm hC
    (fun g₀ ε hε => ?_) φ
  obtain ⟨j, g, hg, hlt⟩ := dense_pull hF hd hj g₀ hε
  refine ⟨g, hlt, ?_⟩
  have hsub : tsupport (F j).1 ⊆ Complex.exp '' points l.dom := him ▸ hg.sub
  have e : P (cmTestOn g) = lapT (F j) := hg.push hd hj (h1 _) (h4 _)
  have s1 := split_tilt (J := J) (f := F j) (fun q => (hT q j hsub).1) hNm hC fun q => by
    filter_upwards [(hT q j hsub).2] with h hh
    have : (h + regular ⊤ ((q:ℝ) • F j).1 ∈ N ⁻¹' A) ↔ h ∈ N ⁻¹' A := by
      show N _ ∈ A ↔ N h ∈ A; rw [hh]
    by_cases hx : h ∈ N ⁻¹' A
    · rw [indicator_of_mem hx, indicator_of_mem (this.2 hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h' => hx (this.1 h')]
  have s2 := split_tilt (J := J) (f := F j) (fun q => (hT q j hsub).1) (N := fun _ => 1) aestronglyMeasurable_const (C := 1)
    (fun _ => by simp) fun q => ae_of_all _ fun _ => rfl
  have s3 : Splits J ((N ⁻¹' A).indicator fun _ => (1:ℂ)) fun h => h (lapT (F j)) := by
    unfold Splits
    rw [s1]
    simp only [one_mul, integral_const, probReal_univ, one_smul] at s2
    rw [s2]
  exact s3.congr (c := C (cmTestOn g)) (ae_of_all _ fun h => by show l.field p 0 h _ = _; rw [h2, e])

/-- **The field in a gap, given the walls and the switched ray up to the entry.** -/
theorem entryStep (h403 : Repaired40_3) : EntryStep := by
  intro K p u hp hu
  obtain ⟨J, hJ, hfld⟩ := fieldStep K p hp
  obtain ⟨F, hF⟩ := N22_1Fin.exists_dense_family ⊤
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hfld, before_meas h403 hp hu hJ, inv_ae h403 hp hu hJ (fun x : ℚ × ℕ => (x.1 : ℝ) • F x.2), hJ.2.2.2.1]
    with d a1 a2 a3 a4 l hl
  obtain ⟨h₀, B⟩ := a3.1.exists
  have hlaw := a1.2 l hl
  have hm := measurable_gap (p := p) hl.1 B.inj
  have hind := entry_indep hF hl.1 B.inj (heights_valid p.q) hlaw (a2 l hl) fun q j hj =>
    a3.2 l hl (q, j) (subset_trans (closure_mono (Function.support_const_smul_subset _ _)) hj)
  have h1 := cond_indep (a2 l hl) hm hind
  rwa [hlaw.2] at h1

end IGBlueprint.Lib.N40_4Fin
