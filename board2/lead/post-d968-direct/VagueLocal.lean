import QuantumZipper.Proofs.LQG.VagueOpenExist
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import QuantumZipper.Proofs.LQG.Measurability


/-! Generalize QuantumZipper.VagueOpen's Riesz–Markov construction and
approximation lemma from the plane to a proper second-countable metric
space. This covers both the planar area and real length readings. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped CompactlySupported ENNReal Classical

namespace IGBlueprint.Lib.N76_1VagueLocal

variable {X : Type*} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The exact local sequential limit and eventual compact finiteness
conditions of the approved dyadic quantum measure encoding. -/
def LocalVague (U : Set X) (μs : ℕ → Measure X) (μ : Measure X) : Prop :=
  μ Uᶜ=0 ∧ (∀ K⊆U,IsCompact K → μ K<⊤) ∧
    (∀ K⊆U,IsCompact K → ∀ᶠ n : ℕ in atTop, μs n K<⊤) ∧
    ∀ f : X → ℝ,Continuous f → HasCompactSupport f → tsupport f⊆U →
      Tendsto (fun n=>∫ z,f z∂μs n) atTop (𝓝 (∫ z,f z∂μ))

/-- A continuous compactly supported function is integrable when its support has finite mass. -/
theorem integrable_of_testFun {μ : Measure X} {f : X → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hμ : μ (tsupport f) < ∞) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  have hs : MeasurableSet (tsupport f) := (isClosed_tsupport f).measurableSet
  have hi : Integrable ((tsupport f).indicator (fun _ => C)) μ :=
    (integrable_indicator_iff hs).2 (integrableOn_const hμ.ne)
  refine hi.mono' hf.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ tsupport f
  · rw [indicator_of_mem hz]; exact hC z
  · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, norm_zero]

/-- **Existence of the vague limit** from convergence against every test function. -/
theorem exists_localVague_of_tendsto {U : Set X} (hUo : IsOpen U) {μs : ℕ → Measure X}
    (hfin : ∀ K, IsCompact K → K ⊆ U → ∀ᶠ k in atTop, μs k K < ∞)
    (hconv : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U → ∃ l, Tendsto (fun k => ∫ z, f z ∂(μs k)) atTop (𝓝 l)) :
    ∃ μ, LocalVague U μs μ := by
  classical
  have : LocallyCompactSpace U := hUo.locallyCompactSpace
  let E : C_c(U, ℝ) → X → ℝ := fun g => Subtype.val.extend g 0
  have hE : ∀ g, Continuous (E g) ∧ HasCompactSupport (E g) ∧ tsupport (E g) ⊆ U := fun g =>
    ⟨HasCompactSupport.continuous_extend_zero hUo (map_continuous g) g.hasCompactSupport,
      g.hasCompactSupport.extend_zero continuous_subtype_val,
      (g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val).trans
        (Subtype.coe_image_subset _ _)⟩
  have hEval : ∀ g (z : U), E g z = g z := fun g z =>
    Subtype.val_injective.extend_apply _ _ _
  have hEout : ∀ g (z : X), z ∉ U → E g z = 0 := fun g z hz => by
    simp only [E]
    rw [Function.extend_apply' _ _ _ (by rintro ⟨w, rfl⟩; exact hz w.2)]
    rfl
  have hEadd : ∀ g h, E (g + h) = fun z => E g z + E h z := by
    intro g h; funext z
    by_cases hz : z ∈ U
    · rw [hEval (g + h) ⟨z, hz⟩, hEval g ⟨z, hz⟩, hEval h ⟨z, hz⟩]; rfl
    · rw [hEout _ _ hz, hEout _ _ hz, hEout _ _ hz, add_zero]
  have hEsmul : ∀ (c : ℝ) g, E (c • g) = fun z => c * E g z := by
    intro c g; funext z
    by_cases hz : z ∈ U
    · rw [hEval (c • g) ⟨z, hz⟩, hEval g ⟨z, hz⟩]; rfl
    · rw [hEout _ _ hz, hEout _ _ hz, mul_zero]
  let Λ₀ : C_c(U, ℝ) → ℝ := fun g => limUnder atTop (fun k => ∫ z, E g z ∂(μs k))
  have hΛ : ∀ g, Tendsto (fun k => ∫ z, E g z ∂(μs k)) atTop (𝓝 (Λ₀ g)) := fun g =>
    tendsto_nhds_limUnder (hconv _ (hE g).1 (hE g).2.1 (hE g).2.2)
  have hint : ∀ f : X → ℝ, Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ U →
      ∀ᶠ k in atTop, Integrable f (μs k) := fun f hf =>
    (hfin _ hf.2.1 hf.2.2).mono fun k hk => integrable_of_testFun hf.1 hf.2.1 hk
  have hadd : ∀ g h, Λ₀ (g + h) = Λ₀ g + Λ₀ h := by
    intro g h
    refine tendsto_nhds_unique (hΛ (g + h)) ?_
    refine ((hΛ g).add (hΛ h)).congr' ?_
    filter_upwards [hint _ (hE g), hint _ (hE h)] with k h1 h2
    rw [hEadd, integral_add h1 h2]
  have hsmul : ∀ (c : ℝ) g, Λ₀ (c • g) = c • Λ₀ g := by
    intro c g
    refine tendsto_nhds_unique (hΛ (c • g)) ?_
    refine ((hΛ g).const_mul c).congr' (Eventually.of_forall fun k => ?_)
    rw [hEsmul]
    exact (integral_const_mul c _).symm
  have hpos : ∀ g, 0 ≤ g → 0 ≤ Λ₀ g := by
    intro g hg
    refine ge_of_tendsto' (hΛ g) fun k => integral_nonneg fun z => ?_
    by_cases hz : z ∈ U
    · rw [hEval g ⟨z, hz⟩]; exact hg ⟨z, hz⟩
    · rw [hEout g z hz]; exact le_rfl
  let Λ : C_c(U, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ { toFun := Λ₀, map_add' := hadd, map_smul' := hsmul } hpos
  refine ⟨(RealRMK.rieszMeasure Λ).map Subtype.val, ?_, ?_, (fun K hKU hK => hfin K hK hKU), ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe hUo.measurableSet.compl]
    have : (Subtype.val ⁻¹' Uᶜ : Set U) = ∅ := by
      ext z; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact z.2
    rw [this, measure_empty]
  · intro K hKU hK
    rw [Measure.map_apply measurable_subtype_coe hK.measurableSet]
    have hK' : IsCompact (Subtype.val ⁻¹' K : Set U) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKU]
      exact hK
    exact hK'.measure_lt_top
  · intro f hf hfc hfU
    have hg : HasCompactSupport (fun z : U => f z) := by
      refine HasCompactSupport.intro (K := (Subtype.val ⁻¹' tsupport f : Set U)) ?_ ?_
      · rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hfU]
        exact hfc
      · intro z hz
        exact image_eq_zero_of_notMem_tsupport hz
    let g : C_c(U, ℝ) := ⟨⟨fun z => f z, hf.comp continuous_subtype_val⟩, hg⟩
    have hEg : E g = f := by
      funext z
      by_cases hz : z ∈ U
      · exact hEval g ⟨z, hz⟩
      · rw [hEout g z hz, image_eq_zero_of_notMem_tsupport (fun h => hz (hfU h))]
    have h1 : ∫ z, f z ∂((RealRMK.rieszMeasure Λ).map Subtype.val) = Λ g := by
      rw [integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]
      exact RealRMK.integral_rieszMeasure Λ g
    rw [h1]
    have := hΛ g
    rw [hEg] at this
    exact this

/-- **Convergence of a test integral from convergent approximants** (the Cauchy argument of
`VagueH.tendsto_of_denseTestFamily`, with the approximating family given abstractly). -/
theorem tendsto_of_approx {μs : ℕ → Measure X} {K : Set X} (hK : IsCompact K)
    (hfinK : ∀ᶠ k in atTop, μs k K < ∞) {f : X → ℝ} (hf : Continuous f)
    (hfs : HasCompactSupport f) (hfK : tsupport f ⊆ K) {φ : X → ℝ} (hφc : Continuous φ)
    (hφs : HasCompactSupport φ) (hφfin : ∀ᶠ k in atTop, μs k (tsupport φ) < ∞)
    (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∀ z ∈ K, 1 ≤ φ z)
    (hφconv : ∃ l, Tendsto (fun k => ∫ z, φ z ∂(μs k)) atTop (𝓝 l))
    (happrox : ∀ η > 0, ∃ g : X → ℝ, Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ K ∧
      (∀ z, |f z - g z| ≤ η) ∧ ∃ l, Tendsto (fun k => ∫ z, g z ∂(μs k)) atTop (𝓝 l)) :
    ∃ l, Tendsto (fun k => ∫ z, f z ∂(μs k)) atTop (𝓝 l) := by
  obtain ⟨lφ, hlφ⟩ := hφconv
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  set B := |lφ| + 1 with hB
  have hB0 : 0 < B := by positivity
  set η := ε / (4 * B) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨g, hgc, hgs, hgK, hfg, lg, hlg⟩ := happrox η hη0
  obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.1 hlg.cauchySeq (ε / 2) (by positivity)
  have hev : ∀ᶠ k in atTop, |∫ z, f z ∂(μs k) - ∫ z, g z ∂(μs k)| ≤ ε / 4 := by
    have hbφ : ∀ᶠ k in atTop, ∫ z, φ z ∂(μs k) < B :=
      hlφ.eventually (gt_mem_nhds (by rw [hB]; linarith [le_abs_self lφ]))
    filter_upwards [hfinK, hφfin, hbφ] with k hkK hkφ hkb
    have hif : Integrable f (μs k) := integrable_of_testFun hf hfs ((measure_mono hfK).trans_lt hkK)
    have hig : Integrable g (μs k) := integrable_of_testFun hgc hgs ((measure_mono hgK).trans_lt hkK)
    have hiφ : Integrable φ (μs k) := integrable_of_testFun hφc hφs hkφ
    have hpt : ∀ z, |f z - g z| ≤ η * φ z := by
      intro z
      by_cases hz : z ∈ K
      · calc |f z - g z| ≤ η := hfg z
          _ = η * 1 := (mul_one η).symm
          _ ≤ η * φ z := mul_le_mul_of_nonneg_left (hφ1 z hz) hη0.le
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hfK h)),
          image_eq_zero_of_notMem_tsupport (fun h => hz (hgK h)), sub_zero, abs_zero]
        exact mul_nonneg hη0.le (hφ0 z)
    calc |∫ z, f z ∂(μs k) - ∫ z, g z ∂(μs k)| = |∫ z, (f z - g z) ∂(μs k)| := by
          rw [integral_sub hif hig]
      _ ≤ ∫ z, |f z - g z| ∂(μs k) := abs_integral_le_integral_abs
      _ ≤ ∫ z, η * φ z ∂(μs k) :=
          integral_mono (hif.sub hig).abs (hiφ.const_mul η) hpt
      _ = η * ∫ z, φ z ∂(μs k) := integral_const_mul _ _
      _ ≤ η * B := mul_le_mul_of_nonneg_left hkb.le hη0.le
      _ = ε / 4 := by rw [hη]; field_simp
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hev
  refine ⟨max N1 N2, fun m hm n hn => ?_⟩
  have h1 := hN2 m (le_of_max_le_right hm)
  have h2 := hN2 n (le_of_max_le_right hn)
  have h3 := hN1 m (le_of_max_le_left hm) n (le_of_max_le_left hn)
  rw [Real.dist_eq] at h3 ⊢
  calc |∫ z, f z ∂(μs m) - ∫ z, f z ∂(μs n)|
      ≤ |∫ z, f z ∂(μs m) - ∫ z, g z ∂(μs m)| + |∫ z, g z ∂(μs m) - ∫ z, g z ∂(μs n)| +
        |∫ z, g z ∂(μs n) - ∫ z, f z ∂(μs n)| := by
        have := abs_sub_le (∫ z, f z ∂(μs m)) (∫ z, g z ∂(μs m)) (∫ z, f z ∂(μs n))
        have := abs_sub_le (∫ z, g z ∂(μs m)) (∫ z, g z ∂(μs n)) (∫ z, f z ∂(μs n))
        linarith
    _ < ε / 4 + ε / 2 + ε / 4 := by
        rw [abs_sub_comm (∫ z, g z ∂(μs n))]
        linarith
    _ = ε := by ring


end IGBlueprint.Lib.N76_1VagueLocal

#print axioms IGBlueprint.Lib.N76_1VagueLocal.exists_localVague_of_tendsto
#print axioms IGBlueprint.Lib.N76_1VagueLocal.tendsto_of_approx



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
        (fun z hz => by rw [hφ1 n hz,ContinuousMap.one_apply]) (ha.2.2 n)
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



/-! The selected local vague measure is jointly measurable on the
existence certificate and with zero default elsewhere. This uses actual
measure evaluations on arbitrary Borel sets. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N76_1VagueReader

open N76_1VagueLocal N76_1VagueCertificate QuantumZipper.LQGMeas

variable {X : Type*} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [NoncompactSpace X]

/-- On a local vague limit the real integral is the measurable scalar
limit of the actual approximating integrals. -/
theorem measurable_local_integral {A : Type*} [MeasurableSpace A]
    {U : Set X} {m : ℕ → A → Measure X} {μ : A → Measure X}
    (hμ : ∀ a, LocalVague U (fun n=>m n a) (μ a))
    {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfU : tsupport f⊆U)
    (hm : ∀ n,Measurable fun a => ∫ z,f z∂m n a) :
    Measurable fun a => ∫ z,f z∂μ a := by
  have he : (fun a => ∫ z,f z∂μ a) = fun a => limUnder atTop (fun n => ∫ z,f z∂m n a) :=
    funext fun a => ((hμ a).2.2.2 f hf hfc hfU).limUnder_eq.symm
  rw [he]
  exact (StronglyMeasurable.limUnder fun n=>(hm n).stronglyMeasurable).measurable

/-- Giry measurability on the existence event. Exhaustion by open
relatively compact sets gives measurable mass of every Borel set. -/
theorem measurable_local_reader {A : Type*} [MeasurableSpace A]
    {U : Set X} (hU : IsOpen U) {m : ℕ → A → Measure X} {μ : A → Measure X}
    (hμ : ∀ a, LocalVague U (fun n=>m n a) (μ a))
    (hI : ∀ f : X → ℝ,Continuous f → HasCompactSupport f → tsupport f⊆U →
      ∀ n,Measurable fun a => ∫ z,f z∂m n a) : Measurable μ := by
  obtain ⟨K,hK,hKU,hKm,hi,hUnion,hCover⟩ := exists_compact_cover hU
  let V (n : ℕ) := interior (K n)
  refine measurable_measure_of_open μ V (fun _=>isOpen_interior.measurableSet)
    (fun n j hnj=>interior_mono (hKm hnj)) (fun a=>by rw [show (⋃ n,V n)=U from hUnion]; exact (hμ a).1)
    (fun a n=>ne_top_of_le_ne_top ((hμ a).2.1 (K n) (hKU n) (hK n)).ne (measure_mono interior_subset)) ?_
  intro O n hO
  let B := O∩V n
  have hBo : IsOpen B := hO.inter isOpen_interior
  have hBK : B⊆K n := inter_subset_right.trans interior_subset
  have hBU : B⊆U := hBK.trans (hKU n)
  have hBc : Bᶜ.Nonempty := by
    by_contra hn
    have he : B=univ := by
      apply Set.eq_univ_of_forall
      intro x
      by_contra hx
      exact hn ⟨x,hx⟩
    have hKe : K n=univ := eq_univ_iff_forall.2 fun z=>hBK (by rw [he]; exact mem_univ z)
    exact noncompact_univ X (hKe ▸ hK n)
  have hBb : Bornology.IsBounded B := (hK n).isBounded.subset hBK
  have he : (fun a=>μ a B) = fun a=> ⨆ j : ℕ,ENNReal.ofReal (∫ z,openBump B j z∂μ a) := by
    funext a
    rw [measure_open_eq_iSup _ hBo hBc]
    congr 1
    funext j
    rw [ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun z=>openBump_nonneg B j z)]
    have hc := hasCompactSupport_openBump hBb j
    exact integrable_of_testFun (continuous_openBump B j) hc
      ((hμ a).2.1 _ ((tsupport_openBump_subset B j).trans hBU) hc)
  change Measurable fun a=>μ a B
  rw [he]
  exact Measurable.iSup fun j=>ENNReal.measurable_ofReal.comp
    (measurable_local_integral hμ (continuous_openBump B j) (hasCompactSupport_openBump hBb j)
      ((tsupport_openBump_subset B j).trans hBU)
      (hI _ (continuous_openBump B j) (hasCompactSupport_openBump hBb j) ((tsupport_openBump_subset B j).trans hBU)))

/-- The exact epsilon-selected local dyadic measure is Borel, with its
specified zero value on samples without a local limit. -/
theorem measurable_measure_choice {A : Type*} [MeasurableSpace A]
    {U : Set X} (hU : IsOpen U) {m : ℕ → A → Measure X}
    (hm : ∀ n,Measurable (m n))
    (hI : ∀ f : X → ℝ,Continuous f → HasCompactSupport f → tsupport f⊆U →
      ∀ n,Measurable fun a => ∫ z,f z∂m n a) :
    Measurable fun a => if h : ∃ μ,LocalVague U (fun n=>m n a) μ then h.choose else 0 := by
  let E : Set A := {a | ∃ μ,LocalVague U (fun n=>m n a) μ}
  have hE : MeasurableSet E := measurableSet_exists_localVague hU hm hI
  let μ (a : E) : Measure X := a.2.choose
  have hμ (a : E) : LocalVague U (fun n=>m n a.1) (μ a) := a.2.choose_spec
  have hM : Measurable μ := measurable_local_reader hU hμ
    (fun f hf hfc hfU n=>(hI f hf hfc hfU n).comp measurable_subtype_coe)
  exact Measurable.dite hE hM measurable_const

end IGBlueprint.Lib.N76_1VagueReader

#print axioms IGBlueprint.Lib.N76_1VagueReader.measurable_local_integral
#print axioms IGBlueprint.Lib.N76_1VagueReader.measurable_local_reader
#print axioms IGBlueprint.Lib.N76_1VagueReader.measurable_measure_choice
