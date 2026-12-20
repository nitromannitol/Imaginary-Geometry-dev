import IGBlueprint.Lib.N21_1DiskRangeBound
import IGBlueprint.Lib.N21_2Descend

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Real Classical Distributions
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair

/-- A real Gaussian whose mean lies outside a centered interval
assigns at most half its probability to that interval. -/
theorem gaussian_abs_interval_le_half {m c : ℝ} {v : ℝ≥0} (h : c < |m|) :
    (gaussianReal m v) {x | |x| ≤ c}≤(1/2:ℝ≥0∞) := by
  let P := gaussianReal m v
  let A : Set ℝ := {x | |x| ≤ c}
  let R (x : ℝ) := 2*m-x
  have hR : Measurable R := measurable_const.sub measurable_id
  have hA : MeasurableSet A := measurableSet_le measurable_id.abs measurable_const
  have hmap : P.map R=P := by
    change (gaussianReal m v).map (fun x=>2*m-x)=gaussianReal m v
    rw [gaussianReal_map_const_sub,show 2*m-m=m by ring]
  have he : P (R ⁻¹' A)=P A := by rw [← Measure.map_apply hR hA,hmap]
  have hd : Disjoint A (R ⁻¹' A) := by
    rw [Set.disjoint_left]
    intro x hx hy
    change |x| ≤ c at hx
    change |2*m-x| ≤ c at hy
    have hsum := abs_add_le x (2*m-x)
    rw [show x+(2*m-x)=2*m by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hsum
    linarith
  have hle := measure_mono (subset_univ (A ∪ R ⁻¹' A)) (μ:=P)
  rw [measure_union hd (hR hA),he,measure_univ,← two_mul] at hle
  exact ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num) |>.2 (by simpa [mul_comm] using hle)

/-- A probability law of distributions with Gaussian coordinate tests
has a genuine distribution-valued mean. Its countable coordinates are
the ordinary scalar integrals. -/
theorem gaussian_distribution_mean (U : Window) (ν : Measure (Fld U)) [IsProbabilityMeasure ν]
    (hG : ∀ c : CoordJ,∃ m : ℝ,∃ v : ℝ≥0,
      ν.map (fun h=>h (comb U c))=gaussianReal m v) :
    ∃ M : Fld U,∀ c : CoordJ,M (comb U c)=∫ h,h (comb U c) ∂ν := by
  let m (c : CoordJ) := ∫ h,h (comb U c) ∂ν
  have hInt (c : CoordJ) : Integrable (fun h : Fld U=>h (comb U c)) ν := by
    obtain ⟨a,v,hv⟩ := hG c
    have h : Integrable id (gaussianReal a v) := (memLp_id_gaussianReal (μ:=a) (v:=v) 1).integrable (by norm_num)
    rw [← hv] at h
    exact (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable (measurable_distOn_apply _).aemeasurable).1 h
  have hm (c : CoordJ) (a : ℝ) (v : ℝ≥0) (h : ν.map (fun h=>h (comb U c))=gaussianReal a v) : m c=a := by
    rw [← integral_id_gaussianReal (μ:=a) (v:=v),← h]
    exact (integral_map (measurable_distOn_apply (comb U c)).aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm
  have hRange : m∈rangeSet U := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro c d
      change (∫ h,h (comb U (c+d)) ∂ν)=_
      simp only [map_add]
      exact integral_add (hInt c) (hInt d)
    · intro c d h
      simp only [m,h]
    · apply mem_iInter.2
      intro n
      let S (k : ℕ) : Set (Fld U) := {h | ∀ c : CoordJ,∀ hc : tsupport (comb U c : ℂ→ℝ)⊆exhaustK U n,
        |h (comb U c)| ≤ (k:ℝ)*ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK U n) k (mkT U _ hc)}
      have hSm (k : ℕ) : MeasurableSet (S k) := by
        rw [show S k=⋂ c : CoordJ,⋂ hc : tsupport (comb U c : ℂ→ℝ)⊆exhaustK U n,
          {h : Fld U | |h (comb U c)| ≤ (k:ℝ)*ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK U n) k (mkT U _ hc)} by ext h;simp [S]]
        exact MeasurableSet.iInter fun c=>MeasurableSet.iInter fun hc=>measurableSet_le (measurable_distOn_apply _).abs measurable_const
      have hSmono : Monotone S := by
        intro k l hkl h hh c hc
        have h1 := hh c hc
        have hsemi := supSeminorm_mono (exhaustK U n) hkl (mkT U (comb U c) hc)
        exact h1.trans (mul_le_mul (by exact_mod_cast hkl) hsemi (apply_nonneg _ _) (by positivity))
      have hSunion : ⋃ k,S k=univ := by
        ext h
        simp only [mem_iUnion,mem_univ,iff_true]
        have h := mem_iInter.1 (range_pairJ_subset U ⟨h,rfl⟩).2 n
        simp only [mem_iUnion] at h
        obtain ⟨C,N,hCN⟩ := h
        let k := max C N
        refine ⟨k,fun c hc=>?_⟩
        exact (hCN c hc).trans (mul_le_mul (by exact_mod_cast le_max_left C N)
          (supSeminorm_mono _ (le_max_right C N) _) (apply_nonneg _ _) (by positivity))
      have hSup : ⨆ k,ν (S k)=1 := by
        rw [← hSmono.measure_iUnion, hSunion,measure_univ]
      obtain ⟨k,hk⟩ : ∃ k,(1/2:ℝ≥0∞)<ν (S k) := by
        by_contra! h
        have he : (⨆ k,ν (S k)) ≤ (1/2:ℝ≥0∞) := iSup_le h
        rw [hSup] at he
        norm_num at he
      refine mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨k,fun c hc=>?_⟩⟩
      obtain ⟨a,v,hv⟩ := hG c
      rw [hm c a v hv]
      let b := (k:ℝ)*ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK U n) k (mkT U _ hc)
      by_contra! hb
      have hsub : S k⊆(fun h : Fld U=>h (comb U c)) ⁻¹' {x | |x| ≤ b} := fun h hh=>hh c hc
      have hle := measure_mono (μ:=ν) hsub
      have hB : MeasurableSet {x : ℝ | |x| ≤ b} := measurableSet_le measurable_id.abs measurable_const
      rw [← Measure.map_apply (measurable_distOn_apply (comb U c)) hB,hv] at hle
      exact not_lt_of_ge (hle.trans (gaussian_abs_interval_le_half hb)) hk
  obtain ⟨M,hM⟩ := rangeSet_subset_range U hRange
  exact ⟨M,fun c=>congrFun hM c⟩

end IGBlueprint.Lib.N21_2
