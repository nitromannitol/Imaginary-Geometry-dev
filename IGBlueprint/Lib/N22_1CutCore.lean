import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.CompactExits
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Node 25.2, (R4): cutting off the harmonic part, and the proper side of clause one

"Cutting off `H` gives equivalence" (IG.tex 10385-10386), for the proper field:

* `exists_cutoff` (R4): a harmonic function on `W` agrees on `V` (with `closure V` compact in `W`)
  with a smooth function of compact support in `W` (a smooth bump equal to `1` on `closure V`).
* `equivalent_add_indep`: an independent shift that almost surely keeps the law equivalent keeps
  it equivalent.
* `proper_equiv_ref`: for `W ≤ U` and `closure V` compact in `W`, the restriction to `V` of the
  proper field on `U` is equivalent to that of the Dirichlet field on `W` (R1 + R3 + R4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N25_2

open LQGMetric InteractingSLE.GFF

/-- **(R4)** A harmonic function on `W` agrees on `V` with a function in `C_c^∞(W)`. -/
theorem exists_cutoff {V W : Window} (hVc : IsCompact (closure (points V)))
    (hVW : closure (points V) ⊆ points W) {g : ℂ → ℝ} (hg : Harmonic (points W) g) :
    ∃ f : ℂ → ℝ, f ∈ QuantumZipper.zeroSpace (points W) ∧ ∀ z ∈ points V, f z = g z := by
  obtain ⟨O, hO, hVO, hOW, hOc⟩ :=
    exists_open_between_and_isCompact_closure hVc W.isOpen hVW
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hO isClosed_closure hVO
  have hcs : HasCompactSupport χ := by
    rw [HasCompactSupport, tsupport, hχs]
    exact hOc
  refine ⟨fun z => χ z * g z, ⟨?_, hcs.mul_right, ?_⟩, fun z hz => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ points W
    · exact hχ.contDiffAt.mul (HarmonicAt.analyticAt (hg x hx)).contDiffAt
    · have hxO : x ∉ closure O := fun h => hx (hOW h)
      have hev : (fun z => χ z * g z) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxO] with z hz
        have hz0 : χ z = 0 := by
          by_contra h
          have hzO : z ∈ O := hχs ▸ Function.mem_support.2 h
          exact hz (subset_closure hzO)
        rw [hz0, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · refine (tsupport_mul_subset_left (f := χ) (g := g)).trans ?_
    rw [tsupport, hχs]
    exact hOW
  · have h1 : χ z = 1 := (hχ1 z).1 (subset_closure hz)
    simp only [h1, one_mul]

variable {U V W : Window}

theorem restrictDist_add (S T : Fld W) :
    restrictDist V (S + T) = restrictDist V S + restrictDist V T :=
  fld_ext fun _ => rfl

theorem restrictDist_restrictDist (hVW : V ≤ W) (hWU : W ≤ U) (T : Fld U) :
    restrictDist V (restrictDist W T) = restrictDist V T :=
  fld_ext fun φ => by
    rw [restrictDist_apply, restrictDist_apply, restrictDist_apply]
    congr 1
    ext z
    rw [coe_testIncl hWU, coe_testIncl hVW, coe_testIncl (hVW.trans hWU)]

/-- An independent shift that almost surely keeps the law equivalent keeps it equivalent. -/
theorem equivalent_add_indep {E : Type} [MeasurableSpace E] [Add E] [MeasurableAdd₂ E]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    (h : ∀ᵐ ω ∂P, Equivalent ((P.map X).map (· + Y ω)) (P.map X)) :
    Equivalent (P.map fun ω => X ω + Y ω) (P.map X) := by
  set ν := P.map X
  have hlaw : P.map (fun ω => X ω + Y ω) = addLaw ν (P.map Y) := by
    rw [addLaw, ← (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hXY,
      Measure.map_map measurable_add (hX.prodMk hY)]
    rfl
  have hshift : ∀ y {A : Set E}, MeasurableSet A → ν ((· + y) ⁻¹' A) = (ν.map (· + y)) A :=
    fun y A hA => (Measure.map_apply (measurable_add_const y) hA).symm
  have hint : ∀ {A : Set E}, MeasurableSet A →
      addLaw ν (P.map Y) A = ∫⁻ ω, ν ((· + Y ω) ⁻¹' A) ∂P := by
    intro A hA
    rw [addLaw_apply ν _ hA, lintegral_map (f := fun y => ν ((· + y) ⁻¹' A))
      (measurable_measure_prodMk_right (measurable_add hA)) hY]
  rw [hlaw]
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
    rw [hint hA]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h] with ω hω
    rw [hshift _ hA]
    exact hω.1 hA0
  · refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
    rw [hint hA] at hA0
    have hm : Measurable fun ω => ν ((· + Y ω) ⁻¹' A) :=
      (measurable_measure_prodMk_right (measurable_add hA)).comp hY
    have hae := (lintegral_eq_zero_iff hm).1 hA0
    obtain ⟨ω, hω0, hωe⟩ := (hae.and h).exists
    have h0 : (ν.map (· + Y ω)) A = 0 := by
      rw [← hshift _ hA]
      exact hω0
    exact hωe.2 h0

/-- **Clause one, proper side**: the proper field on `U`, seen in `V`, is equivalent to the
Dirichlet field on `W`, seen in `V`. -/
theorem proper_equiv_ref (hU : ZBAdmissible U) {m : ℂ → ℝ} (hm : Harmonic (points U) m)
    (hWU : W ≤ U) (hVc : IsCompact (closure (points V)))
    (hVW : closure (points V) ⊆ points W) (hWne : (points W).Nonempty) :
    Equivalent ((gffLaw U m).map (restrictField (U := U) V))
      ((gffLaw W fun _ => 0).map (restrictField (U := W) V)) := by
  have hVW' : V ≤ W := fun z hz => hVW (subset_closure hz)
  have hW : ZBAdmissible W := zbAdmissible_mono hWU hU
  have hml : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  haveI := isProbabilityMeasure_gffLaw hU hml
  have := isProbabilityMeasure_gffLaw hW (m := fun _ => 0) locallyIntegrableOn_zero
  have : MeasurableAdd₂ (Fld V) := measurableAdd₂_fld
  obtain ⟨Z, K, hZ, hK, hZgff, hind, hharm, hsplit⟩ := proper_markov hU hm hWU
  set R : Fld W → Fld V := restrictDist V
  have hR : Measurable R := measurable_restrictDist V
  have e1 : (gffLaw U m).map (restrictField V) =
      (gffLaw U m).map (fun T => R (Z T) + R (K T)) := by
    congr 1
    funext T
    rw [restrictField_eq (hVW'.trans hWU), ← restrictDist_restrictDist hVW' hWU,
      ← restrictField_eq hWU, hsplit, restrictDist_add]
  have e3 : (gffLaw U m).map (fun T => R (Z T)) = (gffLaw W fun _ => 0).map R := by
    show (gffLaw U m).map (R ∘ Z) = _
    rw [← Measure.map_map hR hZ, map_eq_gffLaw_zero hW hZgff]
  have e2 : (gffLaw W fun _ => 0).map (restrictField V) = (gffLaw U m).map (fun T => R (Z T)) := by
    rw [e3]
    congr 1
    funext T
    exact restrictField_eq hVW' T
  rw [e1, e2]
  refine equivalent_add_indep (hR.comp hZ) (hR.comp hK) (hind.comp hR hR) ?_
  filter_upwards [hharm] with T hT
  obtain ⟨g, hg, hgT⟩ := hT
  obtain ⟨f, hf, hfg⟩ := exists_cutoff hVc hVW hg
  have hfloc : LocallyIntegrableOn f (points W) :=
    hf.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hKf : R (K T) = R (regular W f) := fld_ext fun φ => by
    show K T (testIncl V W φ) = regular W f (testIncl V W φ)
    rw [hgT _ (testIncl V W φ).tsupport_subset, regular_apply hfloc]
    congr 1
    funext z
    rw [coe_testIncl hVW']
    by_cases hz : z ∈ points V
    · rw [hfg z hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h)), mul_zero,
        mul_zero]
  rw [hKf, e3, Measure.map_map (measurable_add_fld _) hR]
  have e4 : (fun x => x + R (regular W f)) ∘ R = R ∘ (· + regular W f) := by
    funext x
    simp only [Function.comp_apply, R, restrictDist_add]
  rw [e4, ← Measure.map_map hR (measurable_add_fld _)]
  have hcm := equivalent_shift_zb hW hWne (isZeroBoundaryGFF_gffLaw_zero hW) ⟨f, hf⟩
  rw [Measure.map_id] at hcm
  exact equivalent_map hR hcm

end IGBlueprint.Lib.N25_2
