import IGBlueprint.Lib.N27_1FinRdF

/-!
# Node 27.1, piece Q12: a Borel set of landing rays which carries the wall trial

`exists_landing`: some rays which are fine and make the landing of the wall trial have an analytic (even
Borel) set of codes, and the maximal law with the matching boundary value charges them; up to a null set they
are all the fine landing rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q12

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Nice Lands lands_null lands_not_null rec_law exists_level₀ stdAe_nice)
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR Fine measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N22_1Fin (StdAe Good rayCode rayDecode)

local notation "V₀" => around hWin Complex.I

theorem polish_rayStd : PolishSpace RayStd := by
  have h1 : PolishSpace C(ℝ, ℝ) := LQGMetric.polishSpace_continuousMap _ _
  have h2 : PolishSpace C(ℝ, ℂ) := LQGMetric.polishSpace_continuousMap _ _
  infer_instance

theorem encR_decR (c : RayStd) : encR (decR c) = c := by
  funext n
  show rayCode (rayDecode (c n)) = c n
  unfold rayCode
  rw [dite_eq_left (N22_1Fin.rayDecode_good (c n))]
  rfl

theorem measurableSet_good : MeasurableSet {g : Ray | ∀ n, g n ∈ Good} := by
  rw [show {g : Ray | ∀ n, g n ∈ Good} = ⋂ n, (fun g : Ray => g n) ⁻¹' Good by ext; simp]
  exact MeasurableSet.iInter fun n => (measurable_pi_apply n) N22_1Fin.measurableSet_good

/-- The codes of a Borel set of rays with continuous coordinates are a Borel set. -/
theorem measurableSet_codes {S : Set Ray} (hS : MeasurableSet S) (hg : ∀ g ∈ S, ∀ n, g n ∈ Good) :
    MeasurableSet (encR '' S) := by
  have h1 : encR '' S = decR ⁻¹' S := by
    ext c; constructor
    · rintro ⟨g, h, rfl⟩
      show decR (encR g) ∈ S
      rwa [decR_encR (hg g h)]
    · exact fun h => ⟨decR c, h, encR_decR c⟩
  rw [h1]; exact measurable_decR hS

/-- For a finite law on rays which charges only fine rays with continuous coordinates, almost all landing rays
are in a Borel set of fine landing rays. -/
theorem exists_codes {Q : Measure Ray} [IsFiniteMeasure Q] (hn : ∀ᵐ g ∂Q, Nice V₀ g) (k : ℝ) (d : Side) :
    ∃ S : Set Ray, MeasurableSet S ∧ MeasurableSet (encR '' S) ∧
      (∀ g ∈ S, Fine V₀ g ∧ Lands k d univ g) ∧ (∀ g ∈ S, ∀ n, g n ∈ Good) ∧
      Q ({g | Fine V₀ g ∧ Lands k d univ g} \ S) = 0 := by
  have hstd : StdAe Q := stdAe_nice (hn.mono fun g h => h.good)
  have hN : NullMeasurableSet {g | Nice V₀ g} Q :=
    (MeasurableSet.univ.nullMeasurableSet).congr (hn.mono fun g h => propext ⟨fun _ => h, fun _ => trivial⟩)
  obtain ⟨S, hS, hSm, hSe⟩ := (hN.inter (lands_null hstd hn k d MeasurableSet.univ)).exists_measurable_subset_ae_eq
  refine ⟨S, hSm, measurableSet_codes hSm fun g hg => (hS hg).1.good, fun g hg => ⟨(hS hg).1.fine, (hS hg).2⟩,
    fun g hg => (hS hg).1.good, ?_⟩
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hn, hSe] with g h1 h2 h3
  have h4 : S g = ({g | Nice V₀ g} ∩ {g | Lands k d univ g}) g := h2
  exact h3.2 (h4.mpr ⟨h1, h3.1.2⟩)

/-- **A set of landing rays for the wall trial**: fine landing rays with an analytic set of codes, which has
positive probability for the maximal law with the matching boundary value. -/
theorem exists_landing {k : ℝ} (hk : flowing k) (d : Side) :
    ∃ S : Set Ray, AnalyticSet (encR '' S) ∧ (∀ g ∈ S, Fine V₀ g ∧ Lands k d univ g) ∧
      0 < maximal (.flow k 0 0) V₀ (fun _ => d.sign * lam k) {x | x.1 ∈ S} := by
  have := polish_rayStd
  obtain ⟨n₀, hn₀⟩ := exists_level₀
  obtain ⟨hprob, -, hfine, -⟩ := rec_law (μ := d.sign * lam k) hk hn₀
  set P := maximal (.flow k 0 0) V₀ (fun _ => d.sign * lam k) with hP
  have hfst : Measurable (Prod.fst : MaxPair V₀ → Ray) := measurable_fst
  have hstd : StdAe (P.map Prod.fst) :=
    stdAe_nice ((ae_map_iff hfst.aemeasurable measurableSet_good).2 (hfine.mono fun x hx => hx.2))
  have hn : ∀ᵐ g ∂P.map Prod.fst, Nice V₀ g :=
    N22_1Fin.ae_map_of_ae' hfst (N26_1Fin.stdAe_max (hfine.mono fun x hx => hx.2)) hstd
      (hfine.mono fun x hx => ⟨hx.1, hx.2⟩)
  obtain ⟨S, hSm, hSc, hSl, -, hS0⟩ := exists_codes hn k d
  refine ⟨S, hSc.analyticSet, hSl, pos_iff_ne_zero.2 fun h0 => ?_⟩
  refine lands_not_null hk d isOpen_univ (mem_univ 0) (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [hfine, ae_of_ae_map hfst.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hS0),
    measure_eq_zero_iff_ae_notMem.1 h0] with x h1 h2 h3 h4
  exact h2 ⟨⟨h1.1, h4⟩, h3⟩

end IGBlueprint.Lib.N27_1Q12
