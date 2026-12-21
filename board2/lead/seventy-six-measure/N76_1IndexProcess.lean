import IGBlueprint.Lib.N76_1IndexMesh
import IGBlueprint.Lib.N76_1IndexContinuity
import IGBlueprint.Lib.N76_1IndexVariance
import IGBlueprint.Lib.N76_1IndexEdges

/-! The actual bounded-domain distribution has a single common event
for continuous image-circle readings at all dyadic scales in one fixed
analytic class, with a uniform shrinking-scale error modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory QuantumZipper LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_1IndexProcess

open N76_1CircleIndex N76_1IndexMesh N76_1IndexContinuity N76_1IndexVariance N76_1IndexEdges
  N76_1ScaleExtension N76_1GaussianVariance

/-- The metric closure is equipped with the continuous extension of the
actual smooth readings at every positive-width index. -/
theorem ae_index_readings {U : Window} (hU : ZBAdmissible U) {R : ℝ≥0} (hR : 1<(R:ℝ)) (B : ℕ)
    {a m K : ℝ} (ha : 0<a) (haB : a≤B) (hm : 0 < m) (hK : 4≤K) (hmK : 2*K*m≤1) :
    ∀ᵐ g ∂gffLaw U (fun _=>0),∃ M : ℝ,0<M ∧ ∀ n : ℕ,
      ∃ G : closure (good U R B a m n)→ℝ, UniformContinuous G ∧
        (∀ x : good U R B a m n,G ⟨x.val,subset_closure x.property⟩=g (test ha x)) ∧
        (∀ x y,dist x y≤(K-2)*(1/2:ℝ)^(2*n)→
          dist (G x) (G y)≤2*(M*(15/16:ℝ)^n/(1-15/16))+M*(15/16:ℝ)^n) := by
  classical
  have hKpos : 0<K := lt_of_lt_of_le (by norm_num) hK
  let P := gffLaw U (fun _=>0)
  letI : IsProbabilityMeasure P := N25_2.isProbabilityMeasure_gffLaw hU locallyIntegrableOn_zero
  let X (n : ℕ) := closure (good U R B a m n)
  let A (n : ℕ) : Set (X n) := {x | x.val∈good U R B a m n}
  let δ (n j : ℕ) : ℝ := (1/2:ℝ)^(2*n+j)
  obtain ⟨C,hC,hmesh⟩ := exists_index_mesh U hR B ha haB (m:=m)
  choose E hcard hE hcov using hmesh
  have hcover (n j : ℕ) (x : X n) : ∃ e : E n j,dist e.val x≤δ n j := by
    obtain ⟨y,hy,hxy⟩ := hcov n j x
    exact ⟨⟨y,hy⟩,hxy⟩
  have hE' (n j : ℕ) : ↑(E n j)⊆A n := hE n j
  let F (n : ℕ) (g : Fld U) (x : X n) := if hx : x.val∈good U R B a m n then g (test ha ⟨x.val,hx⟩) else 0
  have hF (n : ℕ) (g : Fld U) : ContinuousOn (F n g) (A n) := by
    rw [continuousOn_iff_continuous_restrict]
    let M (x : A n) : good U R B a m n := ⟨x.val.val,x.property⟩
    have hM : Continuous M := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    apply ((continuous_reading ha g).comp hM).congr
    intro x
    change g (test ha (M x))=F n g x.val
    simp [F,M,x.property]
  let left (n j : ℕ) (i : Edge E δ K n j) : good U R B a m n :=
    ⟨i.val.1.val.val,hE n j _ i.val.1.property⟩
  let right (n j : ℕ) (i : Edge E δ K n j) : good U R B a m n :=
    ⟨(rightPoint E i.val.2).val,rightPoint_mem E hE' i.val.2⟩
  have hEval (n j : ℕ) (i : Edge E δ K n j) (g : Fld U) :
      F n g i.val.1.val-F n g (rightPoint E i.val.2)=g (test ha (left n j i))-g (test ha (right n j i)) := by
    dsimp [F,left,right]
    rw [dif_pos (hE n j _ i.val.1.property),dif_pos (rightPoint_mem E hE' i.val.2)]
  let V (n j : ℕ) (i : Edge E δ K n j) :=
    (zeroGFFTestCov U (test ha (left n j i)-test ha (right n j i)) (test ha (left n j i)-test ha (right n j i))).toNNReal
  have hMeas (n j : ℕ) (i : Edge E δ K n j) : Measurable fun g=>F n g i.val.1.val-F n g (rightPoint E i.val.2) := by
    rw [funext (hEval n j i)]
    exact (measurable_distOn_apply _).sub (measurable_distOn_apply _)
  have hLaw (n j : ℕ) (i : Edge E δ K n j) :
      P.map (fun g=>F n g i.val.1.val-F n g (rightPoint E i.val.2))=gaussianReal 0 (V n j i) := by
    rw [funext (hEval n j i)]
    exact difference_law hU _ _
  let V0 := 14*Real.sqrt (2*K/m)
  have hV0 : 0<V0 := by dsimp [V0];positivity
  have hVar (n j : ℕ) (i : Edge E δ K n j) : (V n j i:ℝ)≤V0*((15/16:ℝ)^4)^(n+j) := by
    let D := 2*K*δ n j
    have hD : 0<D := by dsimp [D,δ];positivity
    have hδle : δ n j≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hmn : m*(1/2:ℝ)^n ≤ m := mul_le_of_le_one_right hm.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hsmall : D*(m*(1/2:ℝ)^n)≤1 := by
      calc
        _ ≤ (2*K)*m := mul_le_mul (mul_le_of_le_one_right (by positivity) hδle) hmn (by positivity) (by positivity)
        _ ≤ 1 := hmK
    have hd : 2*dist (left n j i) (right n j i)≤D := mul_le_mul_of_nonneg_left i.property (by norm_num)
    have hb := N76_1IndexVariance.variance_le hU ha hm (left n j i) (right n j i) hD hsmall hd
    have hn : 0≤zeroGFFTestCov U (test ha (left n j i)-test ha (right n j i)) (test ha (left n j i)-test ha (right n j i)) :=
      LQGMetric.zeroGFFTestCov_self_nonneg hU _
    change ((zeroGFFTestCov U (test ha (left n j i)-test ha (right n j i)) (test ha (left n j i)-test ha (right n j i))).toNNReal:ℝ)≤_
    rw [Real.coe_toNNReal _ hn]
    refine hb.trans ?_
    have he : D/(m*(1/2:ℝ)^n)=(2*K/m)*(1/2:ℝ)^(n+j) := by
      dsimp [D,δ]
      rw [show 2*n+j=n+(n+j) by omega,pow_add]
      field_simp [hm.ne']
    rw [he,Real.sqrt_mul (by positivity)]
    have hq : Real.sqrt ((1/2:ℝ)^(n+j))≤((15/16:ℝ)^4)^(n+j) := by
      apply Real.sqrt_le_iff.2
      refine ⟨by positivity,?_⟩
      rw [←pow_mul,show (n+j)*2=2*(n+j) by omega,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    dsimp [V0]
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)) (by norm_num)
  have hδ0 (n : ℕ) : Tendsto (δ n) atTop (𝓝 0) := by
    simpa [δ,pow_add] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).const_mul ((1/2:ℝ)^(2*n))
  have hδm (n j : ℕ) : δ n (j+1)≤δ n j := by dsimp [δ];rw [show 2*n+(j+1)=2*n+j+1 by omega,pow_succ];exact mul_le_of_le_one_right (by positivity) (by norm_num)
  have hAE := ae_extensions E A δ K hK (fun _ _=>by dsimp [δ];positivity) hδ0 hδm hE' hcover F hF V
    hV0 (by norm_num : 0<(15/16:ℝ)) (by norm_num : (15/16:ℝ)<1) hMeas hLaw hVar
    (fun n j=>edge_card_bound E hC hcard δ K n j)
  filter_upwards [hAE] with g ⟨M,hM,hG⟩
  refine ⟨M,hM,fun n=>?_⟩
  obtain ⟨G,hGc,hGe,_,hmod⟩ := hG n
  refine ⟨G,hGc,fun x=>?_,fun x y hxy=>?_⟩
  · have h := hGe (show (⟨x.val,subset_closure x.property⟩ : X n)∈A n from x.property)
    simpa [F,x.property] using h
  · exact hmod x y (by simpa [δ] using hxy)

end IGBlueprint.Lib.N76_1IndexProcess

#print axioms IGBlueprint.Lib.N76_1IndexProcess.ae_index_readings
