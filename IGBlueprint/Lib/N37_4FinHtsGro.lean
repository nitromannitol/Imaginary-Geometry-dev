import IGBlueprint.Lib.N37_4FinHtsCnd
import IGBlueprint.Lib.N37_4FinTipChr
import IGBlueprint.Lib.N37_4FinTipRun

/-!
# Node 37.4, heights at a tip: the growth of the mean given the stopped part

`tip_grow`: for almost every stopped part, the mean of the field given the part grows at most logarithmically at the part, on each compact
set in the face.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N22_1Fin LQGMetric

variable {p : Seed} {U C : Window} {a : Ray} {S : PrefixStop} {J : Measure (MaxPair U)} {D₀ : Window → SlitFace}
  {G : (C : Window) → Fld C → Response}

/-- The mean of a Gaussian field is unique. -/
theorem gau_unique {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Window} (hC : ZBAdmissible C) (hA : A ≤ C)
    {X : Ω → Fld C} (hX : Measurable X) {M M' : Fld C} (h : Gau A P X M) (h' : Gau A P X M') : M = M' := by
  have key : ∀ {M : Fld C}, Gau A P X M → ∀ φ : Test C, ∫ y, X y φ ∂P = M φ := fun {M} h φ => by
    refine (mean_of_char ((measurable_distOn_apply φ).comp hX).aemeasurable (N26_1Fin.greenCov_nonneg hC hA φ) fun t => ?_).2
    have := h (t • φ)
    rw [map_smul, smul_eq_mul] at this
    rw [show greenCov (points A) (t • φ : Test C) (t • φ : Test C) = t ^ 2 * greenCov (points A) φ φ by
      rw [N26_1Fin.greenCov_smul_left hC hA, N26_1Fin.greenCov_comm hC hA, N26_1Fin.greenCov_smul_left hC hA]; ring] at this
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun T => by simp only [map_smul, smul_eq_mul]; rfl)
  exact N25_2.fld_ext fun φ => (key h φ).symm.trans (key h' φ)

/-- The characters of the mean. -/
theorem MeanAt.gau {c : Curve} {P : Measure (Reply C)} [IsProbabilityMeasure P] {M : Fld C} (hM : MeanAt C c P M) :
    Gau (Rm C c) P (Prod.snd : Reply C → Fld C) M := fun φ => by
  have h1 := hM.1.2.2 φ
  rw [condExp_bot] at h1
  exact h1.exists.choose_spec

theorem harm_empty {M : Fld C} {A : Set ℂ} (hA : A = ∅) : HarmonicDist M A := by
  subst hA
  refine ⟨fun _ => 0, fun z hz => absurd hz (notMem_empty z), fun φ hφ => ?_⟩
  have : φ = 0 := by
    ext z
    exact image_eq_zero_of_notMem_tsupport fun h => hφ h
  rw [this]
  exact (ContinuousLinearMap.map_zero M).trans (by simp)

/-- The logarithmic bound, for some record. -/
theorem log_cond {Ω : Type} [mΩ : MeasurableSpace Ω] {U : Window} {P : Measure Ω} {h M : Ω → Fld U} {K : Ω → Set ℂ} {m : ℂ → ℝ} (hU : Greenian U)
    (hm : Harmonic (points U) m) (hP : GFF P h m) (hC : ∃ G : MeasurableSpace Ω, @N26_2.ConditionalField Ω G mΩ U P h M)
    (hK : ∀ᵐ x ∂P, IsClosed (K x) ∧ HarmonicDist (M x) (points U \ K x)) :
    ∀ᵐ x ∂P, ∀ L ⊆ points U, IsCompact L → logBound (hvalue (M x)) L (K x) :=
  hC.elim fun G hG => @log_closed Ω G mΩ U P h M K m hU hm hP hG hK

/-- **The growth of the mean given the stopped part.** -/
theorem tip_grow (h : Fib p U a J) (F : Fibre p U a D₀ J G) (hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h) (hC : Face U a C)
    (h0 : J {y | Enters U y.1 C} ≠ 0) (hS : S.Valid) {M₀ : Fld C} (hM₀ : MeanIn C J M₀) {K : Curve → Measure (Reply C)}
    (hK : Given (tipLaw S (arrival C J)) (tipPart S) id K) :
    ∀ᵐ c ∂(tipLaw S (arrival C J)).map (tipPart S), ∀ M : Fld C, MeanAt C c (K c) M → ∀ L ⊆ points C, IsCompact L →
      logBound (hvalue M) L c.finiteTrace := by
  have hadm : ZBAdmissible C := InteractingSLE.GFF.zbAdmissible_mono hC.le h.adm
  have hprob := F.prob_arrival hr hC h0
  have hlaw : arrival C J = J.map (zOf G C) := F.law hr hC h0
  have hτ := measurable_tipPart (C := C) hS
  have hRs := measurable_rs (C := C) hS
  have hmean := tip_mean h F hr hC h0 hS hM₀ hK
  have e0 : tipLaw S (arrival C J) = (arrival C J).restrict (Rs S C) := rfl
  -- the field
  obtain ⟨hm, -⟩ := harm_rep C.isOpen subset_rfl hM₀.1
  have hloc : LocallyIntegrableOn (hvalue M₀) (points C) := (N30_4Fin.HD.cont hm).locallyIntegrableOn C.isOpen.measurableSet
  have hgff : GFF (arrival C J) (Prod.snd : Reply C → Fld C) (hvalue M₀) := by
    refine N22_1Fin.gff_map hloc (N25_2.gff_gffLaw hadm hloc) hprob measurable_snd ?_
    rw [Measure.map_id, hlaw, Measure.map_map measurable_snd (measurable_zOf F hr hC)]
    exact hM₀.2
  have hU : Greenian C := by
    obtain ⟨v, hv, h5⟩ := id hC
    refine ⟨⟨v, ?_⟩, hadm⟩
    rw [h5]; exact mem_connectedComponentIn hv
  have : Nonempty Curve := ⟨default⟩
  rw [e0] at hK hmean ⊢
  obtain ⟨M', h1, h2'⟩ := cond_ext hadm (X := (Prod.snd : Reply C → Fld C)) measurable_snd hRs hτ hK (V := fun c => Rm C c) (rm_le C)
    (hmean.mono fun c hc => ⟨hc.choose, hc.choose_spec.1⟩) fun φ => N26_1Fin.gff_integrable hgff φ
  have huniq : ∀ᵐ c ∂((arrival C J).restrict (Rs S C)).map (tipPart S), HarmonicDist (M' c) (points C \ c.finiteTrace) ∧
      ∀ M : Fld C, MeanAt C c (K c) M → M = M' c := by
    filter_upwards [h1, hmean, hK.2.2.2.1] with c k1 ⟨M, k2, k3⟩ k4
    refine ⟨?_, fun M₂ hM₂ => gau_unique hadm (rm_le C c) measurable_snd hM₂.gau k1⟩
    rw [gau_unique hadm (rm_le C c) measurable_snd k1 k2, ← points_rm]; exact k3
  have hu' : ∀ᵐ x ∂arrival C J, x ∈ Rs S C → _ := (ae_restrict_iff' hRs).1 (ae_of_ae_map hτ.aemeasurable huniq)
  have hcl : ∀ᵐ x ∂arrival C J, IsClosed (if x ∈ Rs S C then (tipPart S x).finiteTrace else univ) ∧
      HarmonicDist (if x ∈ Rs S C then M' (tipPart S x) else x.2) (points C \ if x ∈ Rs S C then (tipPart S x).finiteTrace else univ) := by
    filter_upwards [hu'] with x hx
    by_cases hR : x ∈ Rs S C
    · simp only [ite_eq_left hR]
      exact ⟨N14_1.isClosed_finiteTrace _, (hx hR).1⟩
    · simp only [ite_eq_right hR]
      exact ⟨isClosed_univ, harm_empty (by simp)⟩
  have h3 : ∀ᵐ x ∂arrival C J, ∀ L ⊆ points C, IsCompact L → logBound (hvalue (if x ∈ Rs S C then M' (tipPart S x) else x.2)) L
      (if x ∈ Rs S C then (tipPart S x).finiteTrace else univ) :=
    log_cond hU hm hgff h2' hcl
  refine ae_map_of_ae' hτ (stdAe_std _) (stdAe_std _) ((ae_restrict_iff' hRs).2 ?_)
  filter_upwards [h3, hu'] with x k1 k2 hR M hM L hL hLc
  have k3 := k1 L hL hLc
  simp only [ite_eq_left hR] at k3
  rw [(k2 hR).2 M hM]; exact k3

end IGBlueprint.Lib.N37_4Fin
