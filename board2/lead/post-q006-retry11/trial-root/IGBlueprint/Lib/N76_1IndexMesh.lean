import IGBlueprint.Lib.N76_1CircleIndex
import IGBlueprint.Lib.N76_1AnalyticEntropy
import IGBlueprint.Lib.N76_1ClosureMesh

/-! Analytic extensions give a single quadratic entropy bound for all
actual positive-width image circle indices and their closures. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology
open scoped NNReal Classical

namespace IGBlueprint.Lib.N76_1IndexMesh

open N76_1CircleIndex N76_1ClosureMesh N76_1AnalyticEntropy

/-- The positive-width indices at each circle scale have genuine finite
nets with the required entropy, using the analytic-extension witnesses
only for choosing representatives. -/
theorem exists_index_mesh (U : Window) {R : ℝ≥0} (hR : 1<(R:ℝ)) (B : ℕ)
    {a m : ℝ} (ha : 0<a) (haB : a≤B) :
    ∃ C : ℝ,0<C ∧ ∀ n j : ℕ,∃ E : Finset (closure (good U R B a m n)),
      (E.card:ℝ)≤Real.exp (C*((n:ℝ)+j+1)^2) ∧
      (∀ x∈E,x.val∈good U R B a m n) ∧
      ∀ x : closure (good U R B a m n),∃ y ∈ E,dist y x≤(1/2:ℝ)^(2*n+j) := by
  classical
  let A (n : ℕ) := good U R B a m n
  choose F hF hBound hEq using fun (n : ℕ) (x : A n)=>x.property.2.2.2
  have hwidth (n : ℕ) (x : A n) : |x.val.2|≤B := by
    rw [abs_of_pos x.property.1.1]
    exact x.property.1.2.trans haB
  obtain ⟨C,hC,hmesh⟩ := dyadic_mesh F (fun n (x : A n)=>x.val.2) B hR hF hBound hwidth
  refine ⟨4*C,by positivity,fun n j=>?_⟩
  let l := 2*n+j
  obtain ⟨E,hE,hrep⟩ := hmesh n l
  let E₀ : Finset CircleIndex := E.image Subtype.val
  have hE₀ : ↑E₀⊆A n := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hx
    exact y.property
  have hcover : ∀ x∈A n,∃ y∈E₀,dist y x≤(1/2:ℝ)^l := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hrep ⟨x,hx⟩
    refine ⟨y.val,Finset.mem_image.2 ⟨y,hy,rfl⟩,?_⟩
    have hbound (u : UnitCircle) : ‖x.1 u-y.val.1 u‖+|x.2-y.val.2|≤(1/2:ℝ)^l := by
      have hu : ‖u.val‖≤1 := (show ‖u.val‖=1 by simpa [mem_sphere,dist_zero_right] using u.property).le
      have he := hxy u.val hu
      rw [hEq n ⟨x,hx⟩ u,hEq n y u] at he
      exact he
    rw [dist_comm,Prod.dist_eq,max_le_iff]
    refine ⟨(BoundedContinuousFunction.dist_le (by positivity)).2 fun u=>?_,?_⟩
    · rw [dist_eq_norm];linarith [hbound u,abs_nonneg (x.2-y.val.2)]
    · let u : UnitCircle := ⟨1,by simp [mem_sphere,dist_zero_right]⟩
      rw [Real.dist_eq];linarith [hbound u,norm_nonneg (x.1 u-y.val.1 u)]
  obtain ⟨E',hE',hsub,hcov⟩ := closure_mesh E₀ hE₀ hcover
  refine ⟨E',?_,hsub,hcov⟩
  rw [hE']
  have hcard₀ : (E₀.card:ℝ)≤E.card := Nat.cast_le.2 Finset.card_image_le
  refine hcard₀.trans (hE.trans ?_)
  apply Real.exp_le_exp.2
  have hl : (l:ℝ)+1≤2*((n:ℝ)+j+1) := by dsimp [l];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hsq : ((l:ℝ)+1)^2≤(2*((n:ℝ)+j+1))^2 := by
    exact pow_le_pow_left₀ (by positivity) hl 2
  have hm := mul_le_mul_of_nonneg_left hsq hC.le
  nlinarith

end IGBlueprint.Lib.N76_1IndexMesh

#print axioms IGBlueprint.Lib.N76_1IndexMesh.exists_index_mesh
