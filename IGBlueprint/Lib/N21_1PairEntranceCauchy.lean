import IGBlueprint.Lib.N21_1PairEntranceTests

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- The finite coordinate tests separate the entrance approximations.
The bound used to undo the cutoffs may depend on the driving sample. -/
theorem entrance_state_cauchy {Ω : Type} {ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    {R : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRp : ∀ x > 0, 1/x ≤ 2/x+R x)
    {z : ℝ × (ι → ℝ)} (U : ∀ n : ℕ, IterPaths F (fun _ => entranceStart z n))
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω=0)
    {T t : ℝ≥0} (ht : t ≤ T)
    (hU : ∀ n, ∀ᵐ ω ∂P, MarkedPairPath q μ l r R dr (B · ω) ((U n).1 · ω) T) :
    ∀ᵐ ω ∂P, CauchySeq (fun n => (U n).1 t ω) := by
  let A₀ := max 1 ‖z‖
  have hA₀ : 0 ≤ A₀ := (norm_nonneg z).trans (le_max_right _ _)
  have hnorm (n : ℕ) : ‖entranceStart z n‖ ≤ A₀ := by
    have hn : 0 ≤ (1/2:ℝ)^n := by positivity
    have hn' : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    change max ‖(1/2:ℝ)^n‖ (max ‖(1/2:ℝ)^n‖ ‖z‖) ≤ A₀
    simp only [Real.norm_eq_abs,max_le_iff,abs_of_nonneg hn]
    exact ⟨hn'.trans (le_max_left _ _),hn'.trans (le_max_left _ _),le_max_right _ _⟩
  have hbounded : ∀ᵐ ω ∂P, ∃ A : ℝ, ∀ n, ‖(U n).1 t ω‖ ≤ A := by
    filter_upwards [ae_all_iff.2 hU] with ω hw
    obtain ⟨A,_,hA⟩ := marked_path_common_bound hq hl hr hA₀ dr hR.continuous hRb (hBc ω) T
    refine ⟨A,fun n => hA ((U n).2.2.1 ω) (hw n) ?_ t ht⟩
    rw [(U n).2.2.2]
    exact hnorm n
  have hcoord (p : MarkedPairState ι → ℝ) (hp : LipschitzWith 1 p)
      (hpb : ∀ v, |p v| ≤ ‖v‖) :
      ∀ᵐ ω ∂P, CauchySeq (fun n => p ((U n).1 t ω)) := by
    have hex (m : ℕ) := exists_bounded_width_test (A₀ := (m:ℝ)) (Nat.cast_nonneg m) hp hpb
    choose ψ L hψ hb hs he using hex
    have hC (m : ℕ) : ∀ᵐ ω ∂P, CauchySeq (fun n => ψ m ((U n).1 t ω)) :=
      entrance_test_cauchy hq hl hr dr hR hRb hRp (hψ m) (Nat.cast_nonneg m)
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) (hb m) (hs m) U hnull hB hBc hB₀ ht hU
    filter_upwards [ae_all_iff.2 hC,hbounded] with ω hh ⟨A,hA⟩
    obtain ⟨m,hm⟩ := exists_nat_gt A
    have heq : (fun n => ψ m ((U n).1 t ω))=fun n => p ((U n).1 t ω) :=
      funext fun n => he m _ ((hA n).trans hm.le)
    rw [← heq]
    exact hh m
  have hfst : LipschitzWith 1 (fun v : MarkedPairState ι => v.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [Real.dist_eq,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Real.norm_eq_abs,NNReal.coe_one,one_mul]
    exact le_max_left _ _
  have hsnd : LipschitzWith 1 (fun v : MarkedPairState ι => v.2.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [Real.dist_eq,dist_eq_norm,Prod.norm_def,Prod.snd_sub,Prod.fst_sub,Real.norm_eq_abs,NNReal.coe_one,one_mul]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hW : LipschitzWith 1 (fun v : MarkedPairState ι => v.2.2.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
    exact (norm_prod_le_iff.1 (norm_prod_le_iff.1 (norm_prod_le_iff.1 (le_refl ‖v-w‖)).2).2).1
  have hmark (i : ι) : LipschitzWith 1 (fun v : MarkedPairState ι => v.2.2.2 i) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
    have h : |v.2.2.2 i-w.2.2.2 i| ≤ ‖v.2.2.2-w.2.2.2‖ := by
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (v.2.2.2-w.2.2.2) i
    exact h.trans (norm_prod_le_iff.1 (norm_prod_le_iff.1 (norm_prod_le_iff.1 (le_refl ‖v-w‖)).2).2).2
  have hb₁ (v : MarkedPairState ι) : |v.1| ≤ ‖v‖ := (norm_prod_le_iff.1 (le_refl ‖v‖)).1
  have hb₂ (v : MarkedPairState ι) : |v.2.1| ≤ ‖v‖ := (norm_prod_le_iff.1 (norm_prod_le_iff.1 (le_refl ‖v‖)).2).1
  have hb₃ (v : MarkedPairState ι) : |v.2.2.1| ≤ ‖v‖ := (norm_prod_le_iff.1 (norm_prod_le_iff.1 (norm_prod_le_iff.1 (le_refl ‖v‖)).2).2).1
  have hb₄ (i : ι) (v : MarkedPairState ι) : |v.2.2.2 i| ≤ ‖v‖ := by
    have h : |v.2.2.2 i| ≤ ‖v.2.2.2‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v.2.2.2 i
    exact h.trans (norm_prod_le_iff.1 (norm_prod_le_iff.1 (norm_prod_le_iff.1 (le_refl ‖v‖)).2).2).2
  have hall := ae_all_iff.2 (fun i => hcoord _ (hmark i) (hb₄ i))
  filter_upwards [hcoord _ hfst hb₁,hcoord _ hsnd hb₂,hcoord _ hW hb₃,hall] with ω h₁ h₂ h₃ h₄
  choose L hL using fun i => cauchySeq_tendsto_of_complete (h₄ i)
  have hlast : CauchySeq (fun n => ((U n).1 t ω).2.2.2) :=
    (tendsto_pi_nhds.2 hL : Tendsto (fun n => ((U n).1 t ω).2.2.2) atTop (𝓝 L)).cauchySeq
  exact h₁.prodMk (h₂.prodMk (h₃.prodMk hlast))

end IGBlueprint.Lib.N21_1Pair
