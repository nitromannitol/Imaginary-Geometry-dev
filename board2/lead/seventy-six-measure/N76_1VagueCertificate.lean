import IGBlueprint.Lib.N76_1VagueLocal
import QuantumZipper.Proofs.LQG.Measurability
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! A countable certificate for the existence of the exact local dyadic
measure. The local finite-mass and test convergence conditions are Borel
for any family of measurable approximating measures. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N76_1VagueCertificate

open N76_1VagueLocal

variable {X : Type*} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

def LocalTest (U : Set X) (f : X → ℝ) : Prop :=
  Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ U

/-- For each `n`, a countable family of test functions supported in `K_n`, uniformly dense
among the test functions supported in `K_n`. -/
theorem exists_dense_compact {U K : Set X} (hK : IsCompact K) :
    ∃ D : Set (X → ℝ), D.Countable ∧ (∀ g ∈ D, LocalTest U g ∧ tsupport g ⊆ K) ∧
      ∀ f, LocalTest U f → tsupport f ⊆ K → ∀ η > 0, ∃ g ∈ D, ∀ z, |f z - g z| ≤ η := by
  classical
  have : CompactSpace (K) := isCompact_iff_compactSpace.mp hK
  let T : Set C(K, ℝ) :=
    {F | ∃ f : X → ℝ, (LocalTest U f ∧ tsupport f ⊆ K) ∧ ∀ x : K, F x = f x}
  obtain ⟨c, hcT, hcc, hTc⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace T).exists_countable_dense_subset
  let w : C(K, ℝ) → (X → ℝ) := fun F => if h : F ∈ T then h.choose else 0
  have hw : ∀ F ∈ T, (LocalTest U (w F) ∧ tsupport (w F) ⊆ K) ∧ ∀ x : K, F x = w F x := by
    intro F hF
    simp only [w, hF, ↓reduceDIte]
    exact hF.choose_spec
  refine ⟨w '' c, hcc.image w, ?_, ?_⟩
  · rintro g ⟨F, hF, rfl⟩
    exact (hw F (hcT hF)).1
  · intro f hf hfK η hη
    let F : C(K, ℝ) := ⟨fun x => f x, hf.1.comp continuous_subtype_val⟩
    have hFT : F ∈ T := ⟨f, ⟨hf, hfK⟩, fun x => rfl⟩
    obtain ⟨G, hGc, hFG⟩ := Metric.mem_closure_iff.1 (hTc hFT) η hη
    obtain ⟨⟨hgt, hgK⟩, hGw⟩ := hw G (hcT hGc)
    refine ⟨w G, ⟨G, hGc, rfl⟩, fun z => ?_⟩
    by_cases hz : z ∈ K
    · have h1 := ContinuousMap.dist_apply_le_dist (f := F) (g := G) ⟨z, hz⟩
      rw [Real.dist_eq] at h1
      have e1 : F ⟨z, hz⟩ = f z := rfl
      rw [e1, hGw ⟨z, hz⟩] at h1
      exact h1.trans hFG.le
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hfK h)),
        image_eq_zero_of_notMem_tsupport (fun h => hz (hgK h)), sub_zero, abs_zero]
      exact hη.le

/-- An exhausting sequence of compact subsets of an open domain,
with strictly larger open interiors and eventually containing every
compact subset of the domain. -/
theorem exists_compact_cover {U : Set X} (hU : IsOpen U) :
    ∃ K : ℕ → Set X, (∀ n,IsCompact (K n)) ∧ (∀ n,K n⊆U) ∧ Monotone K ∧
      (∀ n,K n⊆interior (K (n+1))) ∧ (⋃ n,interior (K n))=U ∧
      ∀ A⊆U, IsCompact A → ∃ n,A⊆K n := by
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K (n : ℕ) : Set X := Subtype.val '' E n
  have hK (n : ℕ) : IsCompact (K n) := (E.isCompact n).image continuous_subtype_val
  have hKU (n : ℕ) : K n⊆U := by rintro _ ⟨z,hz,rfl⟩; exact z.2
  have hKm : Monotone K := fun n m hnm => image_mono (E.subset hnm)
  have hi (n : ℕ) : K n⊆interior (K (n+1)) := by
    exact (image_mono (E.subset_interior_succ n)).trans
      (hU.isOpenMap_subtype_val.image_interior_subset _)
  refine ⟨K,hK,hKU,hKm,hi,?_,?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨n,hn⟩ := mem_iUnion.1 hz
      exact hKU n (interior_subset hn)
    · intro hz
      obtain ⟨n,hn⟩ := E.exists_mem (⟨z,hz⟩:U)
      exact mem_iUnion.2 ⟨n+1,hi n ⟨⟨z,hz⟩,hn,rfl⟩⟩
  · intro A hAU hA
    have hsub : IsCompact (Subtype.val ⁻¹' A : Set U) := by
      rw [Subtype.isCompact_iff,Subtype.image_preimage_coe,inter_eq_right.2 hAU]
      exact hA
    obtain ⟨n,hn⟩ := E.exists_superset_of_isCompact hsub
    exact ⟨n,fun z hz => ⟨⟨z,hAU hz⟩,hn hz,rfl⟩⟩

/-- Existence of a local dyadic limit is a Borel event. Eventual rather
than global compact finiteness is allowed exactly as in the frozen
encoding. -/
theorem measurableSet_exists_localVague {A : Type*} [MeasurableSpace A]
    {U : Set X} (hU : IsOpen U) {m : ℕ → A → Measure X}
    (hm : ∀ n,Measurable (m n))
    (hI : ∀ f : X → ℝ,Continuous f → HasCompactSupport f → tsupport f⊆U →
      ∀ n,Measurable fun a => ∫ z,f z∂m n a) :
    MeasurableSet {a | ∃ μ,LocalVague U (fun n=>m n a) μ} := by
  obtain ⟨K,hK,hKU,hKm,hi,hUnion,hCover⟩ := exists_compact_cover hU
  choose D hDc hDt hDa using fun n => exists_dense_compact (U:=U) (hK n)
  have hB (n : ℕ) := exists_continuousMap_one_of_isCompact_subset_isOpen (hK n) hU (hKU n)
  choose φ hφ1 hφc hφU hφr using hB
  let E : Set A := {a | (∀ n, ∀ᶠ j : ℕ in atTop, m j a (K n)<⊤) ∧
      (∀ n, ∀ f∈D n,∃ l,Tendsto (fun j => ∫ z,f z∂m j a) atTop (𝓝 l)) ∧
      ∀ n,∃ l,Tendsto (fun j => ∫ z,φ n z∂m j a) atTop (𝓝 l)}
  have he : {a | ∃ μ,LocalVague U (fun n=>m n a) μ}=E := by
    ext a
    constructor
    · rintro ⟨μ,hμ⟩
      exact ⟨fun n => hμ.2.2.1 _ (hKU n) (hK n),
        fun n f hf => ⟨_,hμ.2.2.2 _ (hDt n f hf).1.1 (hDt n f hf).1.2.1 (hDt n f hf).1.2.2⟩,
        fun n => ⟨_,hμ.2.2.2 _ (φ n).continuous (hφc n) (hφU n)⟩⟩
    · intro ha
      have hfin (B : Set X) (hBc : IsCompact B) (hBU : B⊆U) : ∀ᶠ j : ℕ in atTop,m j a B<⊤ := by
        obtain ⟨n,hn⟩ := hCover B hBU hBc
        exact (ha.1 n).mono fun j hj => (measure_mono hn).trans_lt hj
      apply exists_localVague_of_tendsto hU hfin
      intro f hf hfc hfU
      obtain ⟨n,hn⟩ := hCover (tsupport f) hfU hfc
      exact tendsto_of_approx (hK n) (ha.1 n) hf hfc hn (φ n).continuous (hφc n)
        (hfin _ (hφc n) (hφU n)) (fun z => (hφr n z).1)
        (fun z hz => by rw [hφ1 n hz];change (1:ℝ)≤1;exact le_rfl) (ha.2.2 n)
        (fun η hη => by
          obtain ⟨g,hg,hfg⟩ := hDa n f ⟨hf,hfc,hfU⟩ hn η hη
          exact ⟨g,(hDt n g hg).1.1,(hDt n g hg).1.2.1,(hDt n g hg).2,hfg,ha.2.1 n g hg⟩)
  rw [he]
  have hEq : E =
      (⋂ n : ℕ, ⋃ N : ℕ, ⋂ j : ℕ, {a | N≤j → m j a (K n)<⊤}) ∩
      ((⋂ n : ℕ, ⋂ f : D n, {a | ∃ l,Tendsto (fun j => ∫ z,f.1 z∂m j a) atTop (𝓝 l)}) ∩
      ⋂ n : ℕ, {a | ∃ l,Tendsto (fun j => ∫ z,φ n z∂m j a) atTop (𝓝 l)}) := by
    ext a
    simp only [E,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_iUnion,eventually_atTop]
    constructor
    · rintro ⟨hf,hc,hb⟩
      exact ⟨hf,fun n f=>hc n f f.2,hb⟩
    · rintro ⟨hf,hc,hb⟩
      exact ⟨hf,fun n f hf=>hc n ⟨f,hf⟩,hb⟩
  rw [hEq]
  refine (MeasurableSet.iInter fun n=>MeasurableSet.iUnion fun N=>MeasurableSet.iInter fun j=>?_).inter ?_
  · by_cases h : N≤j
    · simpa [h] using measurableSet_lt ((Measure.measurable_coe (hK n).measurableSet).comp (hm j)) measurable_const
    · simp [h]
  · refine (MeasurableSet.iInter fun n=>?_).inter (MeasurableSet.iInter fun n=>?_)
    · letI : Countable (D n) := Set.countable_coe_iff.2 (hDc n)
      apply MeasurableSet.iInter
      intro f
      exact StronglyMeasurable.measurableSet_exists_tendsto fun j=>
        (hI f (hDt n f f.2).1.1 (hDt n f f.2).1.2.1 (hDt n f f.2).1.2.2 j).stronglyMeasurable
    · exact StronglyMeasurable.measurableSet_exists_tendsto fun j=>
        (hI (φ n) (φ n).continuous (hφc n) (hφU n) j).stronglyMeasurable

end IGBlueprint.Lib.N76_1VagueCertificate

#print axioms IGBlueprint.Lib.N76_1VagueCertificate.exists_dense_compact
#print axioms IGBlueprint.Lib.N76_1VagueCertificate.exists_compact_cover
#print axioms IGBlueprint.Lib.N76_1VagueCertificate.measurableSet_exists_localVague
