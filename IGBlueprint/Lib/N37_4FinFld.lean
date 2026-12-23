import IGBlueprint.Lib.N37_4FinGau
import IGBlueprint.Lib.N37_4FinKer
import IGBlueprint.Lib.N37_4FinOrd
import IGBlueprint.Lib.N37_2Fin
import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N24_2FinPath
import IGBlueprint.Lib.N30_5FinMkCovB

/-!
# Node 37.4: the fields in the faces

`AeLaw.of_can`: a property of the conditional law may be checked almost surely for the canonical sample. `fieldStep`: given the first ray,
the fields in its faces are independent free fields with harmonic means. The kernel is the one of node 37.2 at the seed, in its
corrected and proved form.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

/-! ### Properties of the conditional law -/

section Can

variable {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω] {d : ConeSample p U Ω} {m : ℂ → ℝ} {P : Measure Ω}

/-- The conditional law for the canonical sample. -/
theorem given_can (hd : d.valid P m) {K : Ray → Measure (MaxPair U)} (hK : Given P d.first (fun x => (d.second x, d.h x)) K) :
    Given (P.map fun x => (d.first x, d.second x, d.h x)) Prod.fst Prod.snd K := by
  have hP := isProb hd
  have : Nonempty (MaxPair U) := ⟨(default, 0)⟩
  obtain ⟨κ, hκ, hκK, he⟩ := N1_1.map_pair_eq_compProd hK
  have hf : IsProbabilityMeasure (P.map d.first) := (Measure.isProbabilityMeasure_map_iff (aem_first hd)).2 hP
  have h1 := N14_4.given_compProd (P.map d.first) κ
  rw [show (P.map fun x => (d.first x, d.second x, d.h x)) = (P.map d.first) ⊗ₘ κ from he]
  have e : ((P.map d.first) ⊗ₘ κ).map Prod.fst = P.map d.first := Measure.fst_compProd _ _
  have hκK' : ∀ᵐ z ∂(P.map d.first) ⊗ₘ κ, κ z.1 = K z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [e]; exact hκK)
  refine ⟨h1.1, h1.2.1, ?_, by rw [e]; exact hK.2.2.2.1, fun A B hA hB => (h1.2.2.2.2 A B hA hB).trans ?_⟩
  · rw [e]; exact hK.2.2.1
  · exact lintegral_congr_ae (ae_restrict_of_ae (hκK'.mono fun z hz => by show κ z.1 B = K z.1 B; rw [hz]))

/-- The canonical sample has codes. -/
theorem stdAe_can (hd : d.valid P m) : StdAe (P.map fun x => (d.first x, d.second x, d.h x)) := by
  have hv := valid_can hd
  have h1 := ae_code hv 0
  have h2 := ae_code hv 1
  refine ⟨N28_2Fin.RayStd × N28_2Fin.RayStd × Fld U, inferInstance, inferInstance,
    fun z => (N28_2Fin.encR z.1, N28_2Fin.encR z.2.1, z.2.2), fun z => (N28_2Fin.decR z.1, N28_2Fin.decR z.2.1, z.2.2), ?_, ?_, ?_⟩
  · exact (N28_2Fin.measurable_encR.comp measurable_fst).prodMk
      ((N28_2Fin.measurable_encR.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  · exact (N28_2Fin.measurable_decR.comp measurable_fst).prodMk
      ((N28_2Fin.measurable_decR.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  · filter_upwards [h1, h2] with z h3 h4 using Prod.ext h3 (Prod.ext h4 rfl)

/-- **It suffices to check a property of the conditional law almost surely, for the canonical sample.** -/
theorem AeLaw.of_can {R : (p : Seed) → (U : Window) → (Fin 2 → ℝ) → Ray → Measure (MaxPair U) → Prop}
    (H : ∀ {p : Seed} {U : Window} (θ : Fin 2 → ℝ) (m : ℂ → ℝ) (Q : Measure (Spc U)), StdAe Q → (can U p θ).valid Q m →
      ∀ K : Ray → Measure (MaxPair U), Given Q Prod.fst Prod.snd K → ∀ᵐ z ∂Q, R p U θ z.1 (K z.1)) : AeLaw R := by
  intro p U Ω _ d m P hd K hK
  have hP := isProb hd
  have hQ : IsProbabilityMeasure (P.map fun x => (d.first x, d.second x, d.h x)) :=
    (Measure.isProbabilityMeasure_map_iff (aem_all hd)).2 hP
  have h1 := H d.θ m _ (stdAe_can hd) (valid_can hd) K (given_can hd hK)
  have e : (P.map fun x => (d.first x, d.second x, d.h x)).map Prod.fst = P.map d.first :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (aem_all hd)
  rw [← e]
  refine ae_map_of_ae' measurable_fst (stdAe_can hd) (N27_1Fin.stdAe_nice ?_) (p := fun a => R p U d.θ a (K a)) h1
  have hms : MeasurableSet {a : Ray | ∀ n, a n ∈ Good} := by
    have : {a : Ray | ∀ n, a n ∈ Good} = ⋂ n, (fun a : Ray => a n) ⁻¹' Good := by ext a; simp
    rw [this]
    exact MeasurableSet.iInter fun n => (measurable_pi_apply n) measurableSet_good
  refine (ae_map_iff measurable_fst.aemeasurable hms).2 ?_
  exact (N37_2Fin.ae_rg (valid_can hd)).2.mono fun z hz n => ((hz 0).adm n).good

end Can

/-! ### The kernel of the field -/

section Seed

variable {p : Seed} {U : Window}

theorem stop_seed {Ω : Type} [MeasurableSpace Ω] (d : ConeSample p U Ω) (P : Measure Ω) : d.stop P fun _ => .seed :=
  ⟨aemeasurable_const, ae_of_all _ fun _ => trivial, ⟨univ, @MeasurableSet.univ _ _, ae_of_all _ fun _ => by simp⟩,
    fun _ => ⟨univ, @MeasurableSet.univ _ _, ae_of_all _ fun _ => ⟨fun _ => trivial, fun _ => trivial⟩⟩⟩

theorem zero_mem_range {a : Ray} (h : N25_1Fin.Rg p U a) : (0 : ℂ) ∈ Ray.rangeAt U 0 a := by
  have h0 : N25_1Fin.Rg p (around U 0) a := by rw [N25_6Fin.around_zero]; exact h
  rw [N30_5FinMkCov.range_eq h0]
  exact mem_iUnion.2 ⟨0, mem_insert _ _⟩

theorem harm_part {M : Fld U} {A C : Window} (hM : HarmonicDist M (points A)) (hCA : C ≤ A) (hCU : C ≤ U) :
    HarmonicDist (restrictField C M) (points C) := by
  obtain ⟨g, h1, h2⟩ := hM
  refine ⟨g, fun z hz => h1 z (hCA hz), fun φ _ => ?_⟩
  have e := InteractingSLE.GFF.coe_testIncl hCU φ
  rw [part_apply hCU, h2 _ (by rw [e]; exact φ.tsupport_subset.trans hCA), e]

end Seed

/-- **The fields in the faces**: independent free fields with harmonic means. -/
theorem fieldStep : FieldStep := by
  refine @AeLaw.of_can _ ?_
  intro p U θ m Q hstd hd K hK
  have hQ := isProb hd
  have hU : LQGMetric.ZBAdmissible U := hd.2.2.1.1.2
  have hs := stop_seed (can U p θ) Q
  obtain ⟨M, -, hG, hM⟩ := N37_2Fin.kernel_zc hd hs
  have hsig : readSigma Q (N37_2Fin.ZC (can U p θ) fun _ => .seed) = readSigma Q (Prod.fst : Spc U → Ray) :=
    N24_3Fin.readSigma_eq (G := fun z : RayCut × Ray × Ray => z.2.1) (G' := fun a : Ray => (RayCut.seed, a, default))
      (measurable_fst.comp measurable_snd) (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      (ae_of_all _ fun x => by rw [N37_2Fin.zc_seed rfl]; rfl) (ae_of_all _ fun x => by rw [N37_2Fin.zc_seed rfl]; rfl)
  rw [hsig] at hG
  have hcomp := N37_2Fin.ae_compl hd hs
  have hA : ∀ᵐ z ∂Q, points ((can U p θ).remains (fun _ => .seed) z) = points U \ Ray.rangeAt U 0 z.1 := by
    filter_upwards [hcomp, (N37_2Fin.ae_rg hd).2] with z h1 h2
    refine h1.2.2.trans (congrArg (fun s => points U \ s) ?_)
    exact union_eq_self_of_subset_right (singleton_subset_iff.2 (zero_mem_range (h2 0)))
  have hKs : Given Q Prod.fst (fun z : Spc U => z.2.2) fun a => (K a).map Prod.snd := N73_1Fin.given_map_right hK measurable_snd
  have hchar := N27_3K1.fib_char hU hKs (hA.mono fun z hz => ⟨TopologicalSpace.Opens.isOpen _, by
    show points ((can U p θ).remains (fun _ => .seed) z) ⊆ _
    rw [hz]; exact sdiff_subset⟩) hG
  have hprob : ∀ᵐ z ∂Q, IsProbabilityMeasure (K z.1) := ae_of_ae_map hK.1 hK.2.2.2.1
  filter_upwards [hchar, hA, hprob, hM] with z h1 h2 h3 h4
  set A : Window := (can U p θ).remains (fun _ => .seed) z with hAdef
  have hAU : A ≤ U := fun w hw => by
    have : w ∈ points A := hw
    rw [h2] at this; exact this.1
  have hGau : Gau A (K z.1) (Prod.snd : MaxPair U → Fld U) (M z) := fun φ => by
    have h5 := h1 φ
    rw [integral_map measurable_snd.aemeasurable (N25_6Fin.measurable_cis_apply φ).aestronglyMeasurable] at h5
    exact h5
  have hCA : ∀ C, Face U z.1 C → C ≤ A := fun C hC w hw => by
    obtain ⟨v, hv, h5⟩ := hC
    have h6 : w ∈ points C := hw
    rw [h5, ← h2] at h6
    exact connectedComponentIn_subset _ _ h6
  have hsp : ∀ C, Face U z.1 C → IsOpen (points A \ points C) := fun C hC =>
    N4_5J.isOpen_diff_comp A.isOpen (by rw [h2]; exact hC)
  refine ⟨fun C hC => ⟨restrictField C (M z), harm_part h4 (hCA C hC) hC.le, ?_⟩, fun n C hinj hC => ?_⟩
  · exact law_part hU hAU measurable_snd hGau (hCA C hC) (hsp C hC) (harm_part h4 (hCA C hC) hC.le)
  · exact indep_parts hU hAU measurable_snd hGau C (fun i => hCA _ (hC i)) (fun i => hsp _ (hC i))
      fun i j hij => Face.disjoint (hC i) (hC j) (hinj.ne hij)

end IGBlueprint.Lib.N37_4Fin
