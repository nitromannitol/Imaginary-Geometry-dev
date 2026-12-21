import IGBlueprint.Lib.N76_1DoubleEdges
import IGBlueprint.Lib.N76_1ChainExtension

/-! Extend the actual positive-width Gaussian test readings from the
countable comparison nets, on one event for all dyadic scales. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_1ScaleExtension

open N76_1DoubleEdges N76_1ChainExtension

variable {X : ℕ→Type*} [∀ n,MetricSpace (X n)] (E : ∀ n j : ℕ,Finset (X n))

/-- The second endpoint belongs to the same or next refinement net. -/
def rightPoint {n j : ℕ} : ((E n j) ⊕ (E n (j+1)))→X n := Sum.elim Subtype.val Subtype.val

/-- The finite collection of sufficiently close within- and next-level
pairs. All endpoints are actual positive-width tests. -/
abbrev Edge (δ : ℕ→ℕ→ℝ) (K : ℝ) (n j : ℕ) :=
  {p : (E n j) × ((E n j) ⊕ (E n (j+1))) // dist p.1.val (rightPoint E p.2)≤K*δ n j}

/-- A common almost-sure extension at every dyadic scale, with the
level-zero modulus needed for the uniform comparison of shrinking
conformal circles. -/
theorem ae_extensions {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : ∀ n,Set (X n)) (δ : ℕ→ℕ→ℝ) (K : ℝ) (hK : 4≤K)
    (hδ : ∀ n j,0<δ n j) (hδ0 : ∀ n,Tendsto (δ n) atTop (𝓝 0))
    (hδm : ∀ n j,δ n (j+1)≤δ n j)
    (hE : ∀ n j,↑(E n j)⊆A n)
    (hcover : ∀ n j (x : X n),∃ e : E n j,dist e.val x≤δ n j)
    (F : ∀ n,Ω→X n→ℝ) (hF : ∀ n ω,ContinuousOn (F n ω) (A n))
    (V : ∀ n j,Edge E δ K n j→ℝ≥0) {C q B : ℝ} (hC : 0<C) (hq : 0<q) (hq1 : q<1)
    (hMeas : ∀ n j (i : Edge E δ K n j),Measurable (fun ω=>F n ω i.val.1.val-F n ω (rightPoint E i.val.2)))
    (hLaw : ∀ n j (i : Edge E δ K n j),P.map (fun ω=>F n ω i.val.1.val-F n ω (rightPoint E i.val.2))=gaussianReal 0 (V n j i))
    (hVar : ∀ n j i,(V n j i:ℝ)≤C*(q^4)^(n+j))
    (hcard : ∀ n j,(Fintype.card (Edge E δ K n j):ℝ)≤Real.exp (B*((n:ℝ)+j+1)^2)) :
    ∀ᵐ ω ∂P,∃ M : ℝ,0<M ∧ ∀ n,∃ G : X n→ℝ,
      UniformContinuous G ∧ EqOn G (F n ω) (A n) ∧
      (∀ j x y,dist x y≤δ n j→dist (G x) (G y)≤2*(M*q^(n+j)/(1-q))+M*q^(n+j)) ∧
      (∀ x y,dist x y≤(K-2)*δ n 0→dist (G x) (G y)≤2*(M*q^n/(1-q))+M*q^n) := by
  classical
  let I n j := Edge E δ K n j
  let D (n j : ℕ) (i : I n j) (ω : Ω) := F n ω i.val.1.val-F n ω (rightPoint E i.val.2)
  have hAE := ae_double_gaussian_edges (P:=P) (I:=I) D hMeas V hLaw hC hq hq1 hVar hcard
  choose e he using hcover
  filter_upwards [hAE] with ω ⟨M,hM,hb⟩
  refine ⟨M,hM,fun n=>?_⟩
  let a (j : ℕ) (x : X n) := (e n j x).val
  have ha (j : ℕ) (x : X n) : a j x∈A n := hE n j (e n j x).property
  have hd (j : ℕ) (x : X n) : dist (a j x) x≤δ n j := he n j x
  have hnext (j : ℕ) (x : X n) : dist (F n ω (a j x)) (F n ω (a (j+1) x))≤(M*q^n)*q^j := by
    have hc : dist (a j x) (a (j+1) x)≤K*δ n j := by
      have ht := dist_triangle (a j x) x (a (j+1) x)
      rw [dist_comm x] at ht
      nlinarith [hd j x,hd (j+1) x,hδm n j,hδ n j,mul_le_mul_of_nonneg_right hK (hδ n j).le]
    let i : I n j := ⟨(e n j x,Sum.inr (e n (j+1) x)),hc⟩
    simpa [D,i,a,rightPoint,Real.dist_eq,pow_add,mul_assoc] using hb n j i
  have hpair (j : ℕ) (x y : X n) (hxy : dist x y≤(K-2)*δ n j) :
      dist (F n ω (a j x)) (F n ω (a j y))≤(M*q^n)*q^j := by
    have hc : dist (a j x) (a j y)≤K*δ n j := by
      have h1 := dist_triangle (a j x) x (a j y)
      have h2 := dist_triangle x y (a j y)
      rw [dist_comm y] at h2
      linarith [hd j x,hd j y]
    let i : I n j := ⟨(e n j x,Sum.inl (e n j y)),hc⟩
    simpa [D,i,a,rightPoint,Real.dist_eq,pow_add,mul_assoc] using hb n j i
  have hK' : 1≤K-2 := by linarith
  obtain ⟨G,hG,hEq,hbound,hmod⟩ := exists_extension (hF n ω) (hδ n) (hδ0 n) ha hd
    (show 0≤M*q^n by positivity) hq.le hq1 hnext
    (fun j x y hxy=>hpair j x y (hxy.trans (by simpa using mul_le_mul_of_nonneg_right hK' (hδ n j).le)))
  refine ⟨G,hG,hEq,fun j x y hxy=>?_,fun x y hxy=>?_⟩
  · simpa only [pow_add,mul_assoc] using hmod j x y hxy
  · have h1 := dist_triangle (G x) (F n ω (a 0 x)) (G y)
    have h2 := dist_triangle (F n ω (a 0 x)) (F n ω (a 0 y)) (G y)
    rw [dist_comm (G x) (F n ω (a 0 x))] at h1
    have hv := hpair 0 x y hxy
    have hx := hbound x 0
    have hy := hbound y 0
    simp only [pow_zero,mul_one] at hv hx hy
    linarith

end IGBlueprint.Lib.N76_1ScaleExtension

#print axioms IGBlueprint.Lib.N76_1ScaleExtension.rightPoint
#print axioms IGBlueprint.Lib.N76_1ScaleExtension.Edge
#print axioms IGBlueprint.Lib.N76_1ScaleExtension.ae_extensions
