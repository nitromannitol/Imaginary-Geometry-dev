import IGBlueprint.Lib.N21_2FinRec
import IGBlueprint.Lib.N21_2FinGreen
import IGBlueprint.Lib.N21_1SealedTest
import IGBlueprint.Lib.N21_3Clopen

/-! # Node 21.2: the Green covariance outside the ray is read from the record -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open QuantumZipper N20_0

/-! ## The dual norm on a random open set -/

theorem dualNormSq_domain_mono {V U : Set ℂ} (h : V ⊆ U) (μ : Measure ℂ) :
    dualNormSq V (zeroSpace V) μ ≤ dualNormSq U (zeroSpace U) μ := by
  refine iSup₂_le fun f hf => ?_
  have hE : dirichletEnergyOn V f = dirichletEnergyOn U f :=
    (N21_3.dirichletEnergyOn_eq_energyC hf.1.2.2).trans
      (N21_3.dirichletEnergyOn_eq_energyC (hf.1.2.2.trans h)).symm
  have hf' : f ∈ {f ∈ zeroSpace U | 0 < dirichletEnergyOn U f} :=
    ⟨⟨hf.1.1, hf.1.2.1, hf.1.2.2.trans h⟩, hE ▸ hf.2⟩
  rw [hE]
  exact le_iSup₂ (f := fun g (_ : g ∈ {f ∈ zeroSpace U | 0 < dirichletEnergyOn U f}) =>
    ENNReal.ofReal ((∫ x, g x ∂μ) ^ 2 / dirichletEnergyOn U g)) f hf'

/-- The windows of the countable family which are bounded. -/
def goodWin : Set (Finset ℕ) := {S | IsCompact (closure (points (N21_1Sealed.stdWin S)))}

theorem dualNormSq_eq_iSup_win {U : Set ℂ} (hU : IsOpen U) (μ : Measure ℂ) :
    dualNormSq U (zeroSpace U) μ = ⨆ S : goodWin,
      if closure (points (N21_1Sealed.stdWin S)) ⊆ U then
        dualNormSq (points (N21_1Sealed.stdWin S)) (zeroSpace (points (N21_1Sealed.stdWin S))) μ
      else 0 := by
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup_le fun S => ?_)
  · obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hf.1.2.1 hU hf.1.2.2
    obtain ⟨S, hKS, hSV⟩ := Classical.choose_spec N21_1Sealed.exists_windows (tsupport f) ⟨V, hV⟩ hf.1.2.1 hKV
    have hSV' : points (N21_1Sealed.stdWin S) ⊆ V := hSV
    have hc : closure (points (N21_1Sealed.stdWin S)) ⊆ closure V := closure_mono hSV'
    have hgood : S ∈ goodWin := hVc.of_isClosed_subset isClosed_closure hc
    refine le_trans ?_ (le_iSup _ (⟨S, hgood⟩ : goodWin))
    rw [ite_eq_left (hc.trans hVU)]
    have hKS' : tsupport f ⊆ points (N21_1Sealed.stdWin S) := hKS
    have hE : dirichletEnergyOn (points (N21_1Sealed.stdWin S)) f = dirichletEnergyOn U f :=
      (N21_3.dirichletEnergyOn_eq_energyC hKS').trans (N21_3.dirichletEnergyOn_eq_energyC hf.1.2.2).symm
    have hf' : f ∈ {f ∈ zeroSpace (points (N21_1Sealed.stdWin S)) |
        0 < dirichletEnergyOn (points (N21_1Sealed.stdWin S)) f} :=
      ⟨⟨hf.1.1, hf.1.2.1, hKS'⟩, hE ▸ hf.2⟩
    rw [← hE]
    exact le_iSup₂ (f := fun g (_ : g ∈ {f ∈ zeroSpace (points (N21_1Sealed.stdWin S)) |
        0 < dirichletEnergyOn (points (N21_1Sealed.stdWin S)) f}) =>
      ENNReal.ofReal ((∫ x, g x ∂μ) ^ 2 / dirichletEnergyOn (points (N21_1Sealed.stdWin S)) g)) f hf'
  · split_ifs with h
    · exact dualNormSq_domain_mono (subset_closure.trans h) μ
    · exact zero_le

theorem measurable_dualNormSq_open {Ω : Type} [MeasurableSpace Ω] {U : Ω → Set ℂ} (hU : ∀ ω, IsOpen (U ω))
    (hK : ∀ K : Set ℂ, IsCompact K → MeasurableSet {ω | K ⊆ U ω}) (μ : Measure ℂ) :
    Measurable fun ω => dualNormSq (U ω) (zeroSpace (U ω)) μ := by
  simp only [fun ω => dualNormSq_eq_iSup_win (hU ω) μ]
  exact Measurable.iSup fun S => Measurable.ite (hK _ S.2) measurable_const measurable_const

theorem measurable_greenCov_open {Ω : Type} [MeasurableSpace Ω] {U : Ω → Set ℂ} (hU : ∀ ω, IsOpen (U ω))
    (hK : ∀ K : Set ℂ, IsCompact K → MeasurableSet {ω | K ⊆ U ω}) (f g : ℂ → ℝ) :
    Measurable fun ω => greenCov (U ω) f g := by
  have h : ∀ μ ν : Measure ℂ, Measurable fun ω => dualCov (U ω) (zeroSpace (U ω)) μ ν := fun μ ν =>
    (((measurable_dualNormSq_open hU hK (μ + ν)).ennreal_toReal.sub
      (measurable_dualNormSq_open hU hK μ).ennreal_toReal).sub
      (measurable_dualNormSq_open hU hK ν).ennreal_toReal).div_const 2
  exact (((h _ _).sub (h _ _)).sub (h _ _)).add (h _ _)

/-! ## The outside of the ray, read from the record -/

/-- The complement of the trace, read from the record at the rational times. -/
def outR (z : PlaneRecord) : Set ℂ := (closure (range fun q : ℚ => (z.2.1 q).2.2))ᶜ

theorem isOpen_outR (z : PlaneRecord) : IsOpen (outR z) := isClosed_closure.isOpen_compl

theorem measurableSet_subset_outR {K : Set ℂ} (hK : IsCompact K) : MeasurableSet {z | K ⊆ outR z} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have h : {z : PlaneRecord | K ⊆ outR z} =
      ⋃ n : ℕ, ⋂ q : ℚ, {z : PlaneRecord | 1 / ((n : ℝ) + 1) ≤ infDist (z.2.1 q).2.2 K} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open (isOpen_outR z) h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine ⟨n, fun q => le_of_not_gt fun hq => ?_⟩
      have : (z.2.1 q).2.2 ∈ outR z := hδK (mem_thickening_iff_infDist_lt hne |>.2 (hq.trans hn))
      exact this (subset_closure ⟨q, rfl⟩)
    · rintro ⟨n, hn⟩ x hx hxc
      obtain ⟨y, ⟨q, rfl⟩, hq⟩ := Metric.mem_closure_iff.1 hxc _ (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
      have h1 := infDist_le_dist_of_mem (x := (z.2.1 q).2.2) hx
      rw [dist_comm] at h1
      exact absurd (hn q) (not_le.2 (h1.trans_lt hq))
  rw [h]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => measurableSet_le measurable_const ?_
  exact (continuous_infDist_pt K).measurable.comp
    ((measurable_pi_apply (q : ℝ)).comp measurable_snd.fst).snd.snd

theorem measurable_greenCov_outR (f g : ℂ → ℝ) : Measurable fun z => greenCov (outR z) f g :=
  measurable_greenCov_open isOpen_outR (fun _ hK => measurableSet_subset_outR hK) f g

theorem outR_record {e : PlaneRay} (he : e.generated) (ρ t : ℝ) : outR (e.record ρ t) = e.outside t := by
  have hη : Continuous e.η := (continuous_of_generated he).2
  have h0 : Tendsto e.η atBot (𝓝 0) := (he 0).1
  unfold outR PlaneRay.outside
  congr 1
  refine Subset.antisymm (closure_minimal ?_ (trace_closed he t)) ?_
  · rintro _ ⟨q, rfl⟩
    exact Or.inr ⟨min (q : ℝ) t, mem_Iic.2 (min_le_right (q : ℝ) t), rfl⟩
  · have hmem : ∀ u : ℝ, e.η (min u t) ∈ closure (range fun q : ℚ => ((e.record ρ t).2.1 q).2.2) := fun u => by
      have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
      have hc : Continuous fun u : ℝ => e.η (min u t) := hη.comp (continuous_id.min continuous_const)
      have := hc.range_subset_closure_image_dense hd ⟨u, rfl⟩
      rw [← range_comp] at this
      exact this
    rintro x (rfl | ⟨u, hu, rfl⟩)
    · refine isClosed_closure.mem_of_tendsto h0 ?_
      filter_upwards [eventually_le_atBot t] with u hu
      have := hmem u
      rwa [min_eq_left hu] at this
    · have := hmem u
      rwa [min_eq_left hu] at this

end IGBlueprint.Lib.N21_2Fin
