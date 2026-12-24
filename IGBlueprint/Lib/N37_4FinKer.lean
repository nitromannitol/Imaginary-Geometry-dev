import IGBlueprint.Lib.N37_4FinCan
import IGBlueprint.Lib.N24_2FinKer
import IGBlueprint.Lib.N26_3FinProper

/-!
# Node 37.4: the conditional laws of the statement

`exists_kernels`: the law `L` of the first ray given its geometry, the law `K` of the second ray and the field given the first ray,
and their mixture, which is the law of the second ray and the field given the geometry of the first ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib.N21_2Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N24_2Fin

variable {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω] {d : ConeSample p U Ω} {m : ℂ → ℝ} {P : Measure Ω}

/-- A Borel version of the geometry. -/
def geo (U : Window) (γ : Ray) : OpenPath := fun i => (exitCurve (exhauster (around U 0) i) (γ i)).map (translate 0)

theorem measurable_geo (U : Window) : Measurable (geo U) :=
  measurable_pi_iff.2 fun i => (N26_3Fin.measurable_mapCurve (N30_2Trace.continuous_translate 0)).comp
    ((measurable_exitCurve _).comp (measurable_pi_apply i))

theorem geo_eq {γ : Ray} (h : N25_1Fin.Rg p U γ) : geo U γ = Ray.geometry U 0 γ := by
  funext i
  show (exitCurve _ (γ i)).map _ = (Ray.code (around U 0) γ i).map _
  rw [exitCurve_eq _ (N26_3Fin.starts_of_adm (h.adm i))]; rfl

theorem ae_geo (hd : d.valid P m) (i : Fin 2) : ∀ᵐ x ∂P, geo U (d.γ x i) = Ray.geometry U 0 (d.γ x i) :=
  (N37_2Fin.ae_rg hd).2.mono fun _ hx => geo_eq (hx i)

theorem ae_code (hd : d.valid P m) (i : Fin 2) : ∀ᵐ x ∂P, N28_2Fin.decR (N28_2Fin.encR (d.γ x i)) = d.γ x i :=
  (N37_2Fin.ae_rg hd).2.mono fun _ hx => N28_2Fin.decR_encR fun n => ((hx i).adm n).good

/-- **The conditional laws.** -/
theorem exists_kernels (hd : d.valid P m) : ∃ (L : OpenPath → Measure Ray) (K : Ray → Measure (MaxPair U)),
    Given P d.seen d.first L ∧ Given P d.first (fun x => (d.second x, d.h x)) K ∧
      Given P d.seen (fun x => (d.second x, d.h x)) (fun z => (L z).bind K) := by
  have hP := isProb hd
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have : Nonempty (Fld U) := ⟨0⟩
  have h1 := aem_first hd
  have h2 := aem_pair hd
  -- the pair given the first ray
  obtain ⟨κ, hκ, hK⟩ := exists_givenL_code (P := P) (S := N28_2Fin.RayStd × Fld U) h1.measurable_mk h2.measurable_mk
    (c := fun z => (N28_2Fin.encR z.1, z.2)) (d := fun z => (N28_2Fin.decR z.1, z.2))
    ((N28_2Fin.measurable_encR.comp measurable_fst).prodMk measurable_snd)
    ((N28_2Fin.measurable_decR.comp measurable_fst).prodMk measurable_snd) (by
      filter_upwards [h2.ae_eq_mk, ae_code hd 1] with x hx hy
      rw [← hx]; exact Prod.ext hy rfl)
  replace hK := hK.congr h1.ae_eq_mk.symm h2.ae_eq_mk.symm
  -- the first ray given its geometry
  have hg := measurable_geo U
  obtain ⟨η, hη, hL⟩ := exists_givenL_code (P := P) (S := N28_2Fin.RayStd) (hg.comp h1.measurable_mk) h1.measurable_mk
    N28_2Fin.measurable_encR N28_2Fin.measurable_decR (by
      filter_upwards [h1.ae_eq_mk, ae_code hd 0] with x hx hy
      rw [← hx]; exact hy)
  have hs : (geo U ∘ h1.mk) =ᵐ[P] d.seen := by
    filter_upwards [h1.ae_eq_mk, ae_geo hd 0] with x hx hy
    show geo U (h1.mk _ x) = _
    rw [← hx]; exact hy
  replace hL := hL.congr hs h1.ae_eq_mk.symm
  refine ⟨η, κ, hL.given, hK.given, ?_⟩
  -- the mixture
  have : IsMarkovKernel (κ ∘ₖ η) := inferInstance
  have hmix : GivenL P d.seen (fun x => (d.second x, d.h x)) (κ ∘ₖ η) := by
    refine ⟨hL.mF, h2, fun f hf => ?_⟩
    have e1 : ∫⁻ x, f (d.seen x, (d.second x, d.h x)) ∂P = ∫⁻ x, ∫⁻ y, f (geo U (d.first x), y) ∂κ (d.first x) ∂P := by
      rw [← hK.test (fun z => f (geo U z.1, z.2)) (hf.comp ((hg.comp measurable_fst).prodMk measurable_snd))]
      exact lintegral_congr_ae ((ae_geo hd 0).mono fun x hx => by
        show f (d.seen x, _) = f (geo U (d.first x), _)
        rw [show geo U (d.first x) = d.seen x from hx])
    have e2 : ∫⁻ x, ∫⁻ y, f (geo U (d.first x), y) ∂κ (d.first x) ∂P =
        ∫⁻ x, ∫⁻ y, f (d.seen x, y) ∂κ (d.first x) ∂P :=
      lintegral_congr_ae ((ae_geo hd 0).mono fun x hx => by
        show ∫⁻ y, f (geo U (d.first x), y) ∂κ (d.first x) = ∫⁻ y, f (d.seen x, y) ∂κ (d.first x)
        rw [show geo U (d.first x) = d.seen x from hx])
    have hm : Measurable fun z : OpenPath × Ray => ∫⁻ y, f (z.1, y) ∂κ z.2 :=
      Measurable.lintegral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd)
        (f := fun q : (OpenPath × Ray) × MaxPair U => f (q.1.1, q.2))
        (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    rw [e1, e2, hL.test (fun z => ∫⁻ y, f (z.1, y) ∂κ z.2) hm]
    refine lintegral_congr fun x => ?_
    exact (Kernel.lintegral_comp κ η (d.seen x) (g := fun y => f (d.seen x, y)) (hf.comp measurable_prodMk_left)).symm
  have h3 := hmix.given
  have e : (fun z => (η z).bind κ) = ⇑(κ ∘ₖ η) := funext fun z => (Kernel.comp_apply κ η z).symm
  rw [e]; exact h3

end IGBlueprint.Lib.N37_4Fin
