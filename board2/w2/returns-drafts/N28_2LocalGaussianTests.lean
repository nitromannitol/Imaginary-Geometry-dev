import IGBlueprint.Lib.N21_2ConditionalGaussianAll
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N21_3Var
import IGBlueprint.Lib.N22_1TraceAdmissible
import IGBlueprint.Lib.N21_2FieldSequence

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped Real NNReal ENNReal Distributions
open LQGMetric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_2 N21_3

/-- One countable family of fixed finite-disk windows covers every
compact support in any open surviving physical region. -/
def gaussianTestWindow (F : Finset (ℕ×ℚ)) : Window :=
  win (⋃ i∈F,ball (denseSeq ℂ i.1) (i.2:ℝ))

theorem exists_gaussian_test_window {A K : Set ℂ} (hA : IsOpen A) (hK : IsCompact K) (hKA : K⊆A) :
    ∃ F : Finset (ℕ×ℚ),K⊆points (gaussianTestWindow F) ∧ points (gaussianTestWindow F)⊆A := by
  classical
  let I := {i : ℕ×ℚ // ball (denseSeq ℂ i.1) (i.2:ℝ)⊆A}
  let B := fun i : I=>ball (denseSeq ℂ i.1.1) (i.1.2:ℝ)
  have hcover : K⊆⋃ i : I,B i := by
    intro x hx
    obtain ⟨δ,hδ,hδA⟩ := Metric.mem_nhds_iff.1 (hA.mem_nhds (hKA hx))
    obtain ⟨i,hi⟩ := (denseRange_denseSeq ℂ).exists_mem_open (isOpen_ball : IsOpen (ball x (δ/4)))
      ⟨x,mem_ball_self (by positivity)⟩
    obtain ⟨q,hql,hqh⟩ := exists_rat_btwn (show δ/4<δ/2 by linarith)
    have hq : ball (denseSeq ℂ i) (q:ℝ)⊆A := by
      intro y hy
      apply hδA
      rw [mem_ball]
      exact (dist_triangle y (denseSeq ℂ i) x).trans_lt (by linarith [mem_ball.1 hy,mem_ball.1 hi])
    exact mem_iUnion.2 ⟨⟨(i,q),hq⟩,by change dist x (denseSeq ℂ i)<(q:ℝ);rw [dist_comm];exact (mem_ball.1 hi).trans hql⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover B (fun _=>isOpen_ball) hcover
  let F := S.image Subtype.val
  have hF : points (gaussianTestWindow F)=⋃ i∈F,ball (denseSeq ℂ i.1) (i.2:ℝ) :=
    (isOpen_biUnion fun _ _=>isOpen_ball).interior_eq
  refine ⟨F,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.1 (hS hx)
    rw [hF]
    exact mem_iUnion₂.2 ⟨i.1,Finset.mem_image.2 ⟨i,hi,rfl⟩,hm⟩
  · rw [hF]
    refine iUnion₂_subset fun i hi=>?_ 
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hi
    exact j.2

/-- Countably many deterministic smooth-test coordinates suffice for
all tests supported on the actual surviving physical open set,
including tests selected from the complete marked history. The
approximation remains in a common compact subset of that open set. -/
theorem gaussian_all_local_tests (ν : Measure PlaneField) [IsProbabilityMeasure ν]
    (M : PlaneField) {V : Window} (hV : ZBAdmissible V)
    (hG : ∀ F : Finset (ℕ×ℚ),∀ c : CoordJ,
      (ν.map (fun g=>g (asTest ⊤ (comb (gaussianTestWindow F) c))))=
      gaussianReal (M (asTest ⊤ (comb (gaussianTestWindow F) c)))
        (greenCov (points V) (asTest ⊤ (comb (gaussianTestWindow F) c))
          (asTest ⊤ (comb (gaussianTestWindow F) c))).toNNReal) :
    ∀ φ : PlaneTest,tsupport φ⊆points V →
      ν.map (fun g=>g φ)=gaussianReal (M φ) (greenCov (points V) φ φ).toNNReal := by
  intro φ hφ
  obtain ⟨F,hFW,hWV⟩ := exists_gaussian_test_window V.isOpen φ.hasCompactSupport.isCompact hφ
  let W := gaussianTestWindow F
  let ψ : Test W := ⟨φ,φ.contDiff,φ.hasCompactSupport,hFW⟩
  obtain ⟨n,hn⟩ := exists_exhaustK_superset W ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  let u := mkT W ψ hn
  obtain ⟨a,ha,halim⟩ := mem_closure_iff_seq_limit.1 (show u∈closure (combSub W n : Set _) by
    rw [(dense_combSub W n).closure_eq];trivial)
  choose c hc using ha
  let L := TestFunction.ofSupportedInCLM ℝ ((exhaustK_subset W n).trans (le_top : W≤⊤))
  have hL (v : 𝓓^{⊤}_{exhaustK W n}(ℂ,ℝ)) : (L v:ℂ→ℝ)=v := rfl
  have hLφ : L u=φ := DFunLike.ext _ _ fun _=>rfl
  have hLc (m : ℕ) : L (a m)=asTest ⊤ (comb W (c m)) := by
    apply DFunLike.ext
    intro z
    rw [asTest_apply_of_le (le_top : W≤⊤)]
    exact congrArg (fun f : Test W=>f z) (hc m).symm
  have hlim : Tendsto (fun m=>L (a m)) atTop (𝓝 φ) := by rw [←hLφ];exact (L.continuous.tendsto u).comp halim
  have hK : IsCompact (exhaustK W n : Set ℂ) := (exhaustK W n).isCompact
  have hKV : (exhaustK W n : Set ℂ)⊆points V := (exhaustK_subset W n).trans hWV
  have hSupp (v : 𝓓^{⊤}_{exhaustK W n}(ℂ,ℝ)) : tsupport (L v)⊆(exhaustK W n:Set ℂ) := by
    rw [hL]
    exact v.tsupport_subset
  have hCov := ((continuous_greenCov_param hV hK hKV L.continuous hSupp).tendsto u).comp halim
  change Tendsto (fun m=>greenCov (points V) (L (a m)) (L (a m))) atTop
    (𝓝 (greenCov (points V) (L u) (L u))) at hCov
  rw [hLφ] at hCov
  have hnonneg (v : PlaneTest) (hs : tsupport v⊆points V) : 0≤greenCov (points V) v v := by
    exact zeroGFFTestCov_self_nonneg hV (onV v hs)
  apply gaussian_of_rational_chars (measurable_distOn_apply φ) _ _ (hnonneg φ hφ)
  intro t
  have hL' : Tendsto (fun n=>∫ g : PlaneField,cis ((t:ℝ)*g (L (a n)))∂ν) atTop
      (𝓝 (∫ g : PlaneField,cis ((t:ℝ)*g φ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _=>1) (fun n=>?_) (integrable_const _)
      (fun n=>ae_of_all _ fun _=>(norm_cis _).le) (ae_of_all _ fun g=>?_ )
    · exact (continuous_cis.measurable.comp ((measurable_distOn_apply _).const_mul _)).aestronglyMeasurable
    · exact (continuous_cis.tendsto _).comp (((g.continuous.tendsto φ).comp hlim).const_mul _)
  have hR : Tendsto (fun n=>charGaussian ((t:ℝ)*M (L (a n)))
        ((t:ℝ)^2*greenCov (points V) (L (a n)) (L (a n)))) atTop
      (𝓝 (charGaussian ((t:ℝ)*M φ) ((t:ℝ)^2*greenCov (points V) φ φ))) := by
    have hcont : Continuous (fun z : ℝ×ℝ=>charGaussian z.1 z.2) := by unfold charGaussian;fun_prop
    exact (hcont.tendsto _).comp ((((M.continuous.tendsto φ).comp hlim).const_mul _).prodMk_nhds (hCov.const_mul _))
  exact tendsto_nhds_unique hL' (hR.congr fun n=>
    (gaussian_eval_char (hnonneg (L (a n)) ((hSupp _).trans hKV)) (by rw [hLc];exact hG F (c n)) t).symm)

end IGBlueprint.Lib.N28_2
