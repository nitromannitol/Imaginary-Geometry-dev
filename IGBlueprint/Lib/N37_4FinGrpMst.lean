import IGBlueprint.Lib.N37_4FinGrpMeb
import IGBlueprint.Lib.N37_4FinRay
import IGBlueprint.Lib.N37_4FinFld

/-!
# Node 37.4: the step `MeasStep`

`measStep`: the part of the second ray in a fixed face of the first ray is measurable under the conditional law. `fibre_can`: an almost sure
property of the canonical sample holds almost surely in almost every fibre. `ae_gau`: the field has Gaussian characters in each fibre.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N28_2Fin (Fine)
open IGBlueprint.Lib.N30_4FinCod (cη measurable_cη cη_apply)

/-- Both rays are regular. -/
theorem ae_both : AeSample fun p U _ a q _ => Rays U a ∧ N25_1Fin.Rg p U q ∧ Fine U q := by
  intro p U Ω _ d m P hd
  filter_upwards [ae_rays d m P hd, ae_pairs d m P hd] with x h1 h2 using ⟨h1, (h2.1 1).1, (h2.1 1).2.1⟩

/-- The part is measurable for each law of good rays. -/
theorem meas_fibre {p : Seed} {U : Window} {J : Measure (MaxPair U)} (h : ∀ᵐ y ∂J, N25_1Fin.Rg p U y.1 ∧ Fine U y.1) (C : Window) :
    AEMeasurable (fun y : MaxPair U => resp U y.1 C) J ∧ NullMeasurableSet {y : MaxPair U | Enters U y.1 C} J := by
  refine aem_resp (w := fun y n => cη (y.1 n)) ?_ (h.mono fun y hy => ⟨hy.2, fun n => funext fun t => (cη_apply (hy.1.adm n).good t).symm⟩) C
  exact (measurable_pi_iff.2 fun n => measurable_cη.comp ((measurable_pi_apply n).comp measurable_fst)).aemeasurable

/-- **`MeasStep`.** -/
theorem measStep : MeasStep := by
  intro p U Ω _ d m P hd K hK
  exact (ae_both.fibre hd hK).mono fun a ha C _ => meas_fibre (ha.mono fun y hy => hy.2) C

section Can

variable {p : Seed} {U : Window} {θ : Fin 2 → ℝ} {m : ℂ → ℝ} {Q : Measure (Spc U)} {K : Ray → Measure (MaxPair U)}

/-- **An almost sure property holds almost surely in almost every fibre.** -/
theorem fibre_can [IsProbabilityMeasure Q] (hK : Given Q Prod.fst Prod.snd K) {R : Spc U → Prop} (hR : ∀ᵐ z ∂Q, R z) :
    ∀ᵐ z ∂Q, ∀ᵐ y ∂K z.1, R (z.1, y) := by
  have : Nonempty (MaxPair U) := ⟨(default, 0)⟩
  obtain ⟨κ, hκ, hκK, he⟩ := N1_1.map_pair_eq_compProd hK
  have hf : IsProbabilityMeasure (Q.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have e : Q = (Q.map Prod.fst) ⊗ₘ κ := Eq.trans Measure.map_id.symm he
  have h2 : ∀ᵐ z ∂(Q.map Prod.fst) ⊗ₘ κ, R z := by rw [← e]; exact hR
  refine ae_of_ae_map measurable_fst.aemeasurable (p := fun a : Ray => ∀ᵐ y ∂K a, R (a, y)) ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd h2, hκK] with a h3 h4
  rw [← h4]; exact h3

/-- The fibres have codes. -/
theorem fibre_std [IsProbabilityMeasure Q] (hK : Given Q Prod.fst Prod.snd K) (hd : (can U p θ).valid Q m) : ∀ᵐ z ∂Q, StdAe (K z.1) := by
  have h1 := fibre_can hK ((N37_2Fin.ae_rg hd).2)
  filter_upwards [h1] with z hz
  refine ⟨N28_2Fin.RayStd × Fld U, inferInstance, inferInstance, fun y => (N28_2Fin.encR y.1, y.2), fun y => (N28_2Fin.decR y.1, y.2), ?_, ?_, ?_⟩
  · exact (N28_2Fin.measurable_encR.comp measurable_fst).prodMk measurable_snd
  · exact (N28_2Fin.measurable_decR.comp measurable_fst).prodMk measurable_snd
  · exact hz.mono fun y hy => Prod.ext (N28_2Fin.decR_encR fun n => ((hy 1).adm n).good) rfl

/-- **The field in the fibres** has the Green form of the complement of the first ray. -/
theorem ae_gau (hd : (can U p θ).valid Q m) (hK : Given Q Prod.fst Prod.snd K) :
    ∀ᵐ z ∂Q, IsProbabilityMeasure (K z.1) ∧ ∃ (A : Window) (M : Fld U), A ≤ U ∧ points A = points U \ Ray.rangeAt U 0 z.1 ∧
      HarmonicDist M (points A) ∧ Gau A (K z.1) (Prod.snd : MaxPair U → Fld U) M := by
  have hQ := isProb hd
  have hU : LQGMetric.ZBAdmissible U := hd.2.2.1.1.2
  have hs := stop_seed (can U p θ) Q
  obtain ⟨M, -, hG, hM⟩ := N37_2Fin.kernel_zc hd hs
  have hsig : readSigma Q (N37_2Fin.ZC (can U p θ) fun _ => .seed) = readSigma Q (Prod.fst : Spc U → Ray) :=
    N24_3Fin.readSigma_eq (G := fun z : RayCut × Ray × Ray => z.2.1) (G' := fun a : Ray => (RayCut.seed, a, default))
      (measurable_fst.comp measurable_snd) (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      (ae_of_all _ fun x => by rw [N37_2Fin.zc_seed rfl]; rfl) (ae_of_all _ fun x => by rw [N37_2Fin.zc_seed rfl]; rfl)
  rw [hsig] at hG
  have hA : ∀ᵐ z ∂Q, points ((can U p θ).remains (fun _ => .seed) z) = points U \ Ray.rangeAt U 0 z.1 := by
    filter_upwards [N37_2Fin.ae_compl hd hs, (N37_2Fin.ae_rg hd).2] with z h1 h2
    refine h1.2.2.trans (congrArg (fun s => points U \ s) ?_)
    exact union_eq_self_of_subset_right (singleton_subset_iff.2 (zero_mem_range (h2 0)))
  have hKs : Given Q Prod.fst (fun z : Spc U => z.2.2) fun a => (K a).map Prod.snd := N73_1Fin.given_map_right hK measurable_snd
  have hchar := N27_3K1.fib_char hU hKs (hA.mono fun z hz => ⟨TopologicalSpace.Opens.isOpen _, by
    show points ((can U p θ).remains (fun _ => .seed) z) ⊆ _
    rw [hz]; exact sdiff_subset⟩) hG
  filter_upwards [hchar, hA, ae_of_ae_map hK.1 hK.2.2.2.1, hM] with z h1 h2 h3 h4
  refine ⟨h3, (can U p θ).remains (fun _ => .seed) z, M z, fun w hw => ?_, h2, h4, fun φ => ?_⟩
  · have : w ∈ points ((can U p θ).remains (fun _ => .seed) z) := hw
    rw [h2] at this; exact this.1
  · have h5 := h1 φ
    rw [integral_map measurable_snd.aemeasurable (N25_6Fin.measurable_cis_apply φ).aestronglyMeasurable] at h5
    exact h5

/-- A face in the complement of the first ray. -/
theorem face_open {A C : Window} {a : Ray} (hA : points A = points U \ Ray.rangeAt U 0 a) (hC : Face U a C) : C ≤ A ∧ IsOpen (points A \ points C) := by
  refine ⟨fun w hw => ?_, N4_5J.isOpen_diff_comp A.isOpen (by rw [hA]; exact hC)⟩
  obtain ⟨v, hv, h5⟩ := hC
  have h6 : w ∈ points C := hw
  rw [h5, ← hA] at h6
  exact connectedComponentIn_subset _ _ h6

end Can

end IGBlueprint.Lib.N37_4Fin
