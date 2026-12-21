import IGBlueprint.Lib.N76_1AnalyticMesh
import Mathlib.Analysis.SpecificLimits.Basic

/-! The analytic mesh has logarithmic cardinality bounded by a quadratic
in the dyadic refinement level. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology
open scoped NNReal Classical

namespace IGBlueprint.Lib.N76_1AnalyticEntropy

open N76_1AnalyticMesh

/-- The explicit grid size is at most an exponential of a quadratic in
the refinement level. -/
theorem grid_card_bound (B K : ℕ) : ∃ A : ℝ,0<A ∧ ∀ l : ℕ,
    (((2*B*((2*(K*(l+1))+1)*2^(l+2))+1)^(2*(K*(l+1))+1):ℕ):ℝ)≤
      Real.exp (A*((l:ℝ)+1)^2) := by
  let D : ℝ := 32*(B+1:ℝ)*(2*K+1)
  let A : ℝ := (D+4)*(2*K+1)
  have hD : 0<D := by dsimp [D]; positivity
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨A,hA,fun l=>?_⟩
  let N := K*(l+1)
  have hN : (2*N+1:ℝ)≤(2*K+1:ℝ)*((l:ℝ)+1) := by dsimp [N]; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) l]
  have hl : (l:ℝ)+1≤(2:ℝ)^l := by
    exact_mod_cast (Nat.succ_le_of_lt l.lt_two_pow_self)
  have hbase : (2*B*((2*N+1)*2^(l+2))+1:ℝ)≤D*4^l := by
    have h1 := mul_le_mul_of_nonneg_left hl (show 0≤(2*K+1:ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (hN.trans h1) (show 0≤(2:ℝ)^(l+2) by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0≤(2*B:ℝ) by positivity)
    rw [pow_add,show (2:ℝ)^2=4 by norm_num] at h3
    have hp : (2:ℝ)^l*(2:ℝ)^l=4^l := by rw [←mul_pow]; norm_num
    have h4 : (1:ℝ)≤4^l := one_le_pow₀ (by norm_num)
    dsimp [D]
    calc
      _ ≤ (2*B:ℝ)*((2*K+1)*(2:ℝ)^l*((2:ℝ)^l*4))+1 := by
        rw [pow_add,show (2:ℝ)^2=4 by norm_num]
        exact add_le_add h3 le_rfl
      _ = (8*B*(2*K+1):ℝ)*4^l+1 := by rw [←hp]; ring
      _ ≤ _ := by nlinarith [Nat.cast_nonneg (α:=ℝ) B,Nat.cast_nonneg (α:=ℝ) K,mul_nonneg (show 0≤(B:ℝ)*(K:ℝ) by positivity) (show 0≤(4:ℝ)^l by positivity)]
  have hE : D*4^l≤Real.exp ((D+4)*((l:ℝ)+1)) := by
    have hDe : D≤Real.exp D := (by linarith [Real.add_one_le_exp D])
    have h4e : (4:ℝ)≤Real.exp 4 := by linarith [Real.add_one_le_exp 4]
    calc
      _ ≤ Real.exp D*(Real.exp 4)^l := mul_le_mul hDe (pow_le_pow_left₀ (by norm_num) h4e _) (by positivity) (by positivity)
      _ = Real.exp (D+(l:ℝ)*4) := by rw [←Real.exp_nat_mul,←Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [Nat.cast_nonneg (α:=ℝ) l])
  change (((2*B*((2*N+1)*2^(l+2))+1)^(2*N+1):ℕ):ℝ)≤_
  push_cast
  calc
    _ ≤ (Real.exp ((D+4)*((l:ℝ)+1)))^(2*N+1) := pow_le_pow_left₀ (by positivity) (hbase.trans hE) _
    _ = Real.exp ((2*N+1:ℝ)*((D+4)*((l:ℝ)+1))) := by rw [←Real.exp_nat_mul]; push_cast; rfl
    _ ≤ _ := Real.exp_le_exp.2 (by
      dsimp [A]
      have h := mul_le_mul_of_nonneg_right hN (show 0≤(D+4)*((l:ℝ)+1) by positivity)
      nlinarith)

/-- For every dyadic mesh scale, a finite net of actual members exists
with the required common quadratic entropy bound. -/
theorem dyadic_mesh {A : ℕ→Type*} (F : ∀ n,A n→ℂ→ℂ) (s : ∀ n,A n→ℝ) (B : ℕ)
    {R : ℝ≥0} (hR : 1<(R:ℝ))
    (hd : ∀ n x,DifferentiableOn ℂ (F n x) (closedBall 0 (R:ℝ)))
    (hb : ∀ n x z,z∈closedBall 0 (R:ℝ)→‖F n x z‖≤B) (hs : ∀ n x,|s n x|≤B) :
    ∃ C : ℝ,0<C ∧ ∀ n l : ℕ,∃ E : Finset (A n),
      (E.card:ℝ)≤Real.exp (C*((l:ℝ)+1)^2) ∧
      ∀ x : A n,∃ y∈E,∀ z : ℂ,‖z‖≤1→‖F n x z-F n y z‖+|s n x-s n y|≤(1/2:ℝ)^l := by
  let q := (R:ℝ)⁻¹
  have hq0 : 0<q := inv_pos.2 (lt_trans zero_lt_one hR)
  have hq1 : q<1 := (inv_lt_one₀ (lt_trans zero_lt_one hR)).2 hR
  have hB : 0≤(B:ℝ) := Nat.cast_nonneg _
  let δ := min (1/2:ℝ) ((1-q)/(4*(B+1)))
  have hδ : 0<δ := lt_min (by norm_num) (div_pos (sub_pos.2 hq1) (by positivity))
  obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one hδ hq1
  have hK1 : q^K≤1/2 := hK.le.trans (min_le_left _ _)
  have hK2 : 2*(B:ℝ)*q^K/(1-q)≤1/2 := by
    apply (div_le_iff₀ (sub_pos.2 hq1)).2
    have h := (le_div_iff₀ (show 0<4*(B+1:ℝ) by positivity)).1 (hK.le.trans (min_le_right _ _))
    nlinarith [pow_nonneg hq0.le K]
  obtain ⟨C,hC,hcard⟩ := grid_card_bound B K
  refine ⟨C,hC,fun n l=>?_⟩
  let N := K*(l+1)
  let L := (2*N+1)*2^(l+2)
  have hL : 0<L := by dsimp [L]; positivity
  obtain ⟨E,hE,hrep⟩ := analytic_mesh (F n) (s n) B L N hL hR (hd n) (hb n) (hs n)
  refine ⟨E,(Nat.cast_le.2 hE).trans (hcard l),fun x=>?_⟩
  obtain ⟨y,hy,hxy⟩ := hrep x
  refine ⟨y,hy,fun z hz=>(hxy z hz).trans ?_⟩
  change 2*(B:ℝ)*q^N/(1-q)+(2*N+1)/(L:ℝ)≤(1/2:ℝ)^l
  have htail : 2*(B:ℝ)*q^N/(1-q)≤(1/2:ℝ)*(1/2:ℝ)^l := by
    dsimp [N]
    rw [pow_mul,pow_succ]
    have h : 2*(B:ℝ)*((q^K)^l*q^K)/(1-q)=(2*(B:ℝ)*q^K/(1-q))*(q^K)^l := by ring
    rw [h]
    exact mul_le_mul hK2 (pow_le_pow_left₀ (pow_nonneg hq0.le K) hK1 _) (by positivity) (by norm_num)
  have hmesh : (2*N+1:ℝ)/(L:ℝ)=(1/2:ℝ)^l/4 := by
    dsimp [L]
    push_cast
    rw [pow_add,show (2:ℝ)^2=4 by norm_num,div_pow,one_pow]
    have hne : (2*N+1:ℝ)≠0 := by positivity
    field_simp
  linarith [pow_nonneg (by norm_num : 0≤(1/2:ℝ)) l]

end IGBlueprint.Lib.N76_1AnalyticEntropy

#print axioms IGBlueprint.Lib.N76_1AnalyticEntropy.grid_card_bound
#print axioms IGBlueprint.Lib.N76_1AnalyticEntropy.dyadic_mesh
