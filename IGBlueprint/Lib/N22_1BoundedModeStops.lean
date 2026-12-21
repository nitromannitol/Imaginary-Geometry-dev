import IGBlueprint.Lib.N21_3HitBound
import IGBlueprint.Lib.N22_1StoppedItoData

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 Semimart

/-- A finite stopping time and its truncation are Borel, and its
truncation is observed in the current filtration. -/
theorem stopped_clock_of_stopping_time {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {τ : Ω→ℝ≥0}
    (hτ : IsStoppingTime F (fun x=>(τ x:WithTop ℝ≥0))) :
    Measurable τ ∧ ∀ t,Measurable[F t] (fun x=>min t (τ x)) := by
  refine ⟨?_,?_⟩
  · refine measurable_of_Iic fun t=>?_
    have h := F.le t _ (hτ t)
    change MeasurableSet {x | τ x≤t}
    simpa only [WithTop.coe_le_coe] using h
  · intro t
    refine measurable_of_Iic (mδ:=F t) fun u=>?_
    by_cases htu:t≤u
    · have he : (fun x=>min t (τ x)) ⁻¹' Iic u=univ := by
        ext x; simp [htu,min_le_iff]
      rw [he]
      exact @MeasurableSet.univ _ (F t)
    · have hut := le_of_lt (lt_of_not_ge htu)
      have he : (fun x=>min t (τ x)) ⁻¹' Iic u={x|(τ x:WithTop ℝ≥0)≤u} := by
        ext x; simp only [mem_preimage,mem_Iic,min_le_iff,htu,false_or,mem_setOf_eq,WithTop.coe_le_coe]
      rw [he]
      exact F.mono hut _ (hτ u)

/-- Simultaneous bounded localization of all three exterior martingales
and the initial conformal chart. The stops exhaust every actual exit
within the deterministic capacity horizon. -/
theorem bounded_mode_stops {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {T : Ω→ℝ≥0}
    (hT : IsStoppingTime F (fun x=>(T x:WithTop ℝ≥0))) (H : ℝ≥0)
    {M : Fin 3→ℝ≥0→Ω→ℝ} (hM : ∀ i,StronglyAdapted F (M i))
    (hMc : ∀ i x,Continuous (M i · x))
    {K : Ω→ℂ} (hK : Measurable[F 0] K)
    {E : Set Ω} (hE : MeasurableSet[F 0] E) :
    ∃ S : ℕ→Set Ω,∃ τ : ℕ→Ω→ℝ≥0,
      (∀ n, S n⊆E ∧ MeasurableSet[F 0] (S n) ∧
        IsStoppingTime F (fun x=>(τ n x:WithTop ℝ≥0)) ∧
        (∀ x,τ n x≤T x ∧ τ n x≤H) ∧
        (∀ x∈S n,‖K x‖≤n) ∧
        ∀ i t x,x∈S n→|M i (min t (τ n x)) x|≤2*(n+1:ℝ)) ∧
      ∀ x∈E,∃ N : ℕ,∀ n≥N,x∈S n ∧ τ n x=min H (T x) := by
  let X (t : ℝ≥0) (x : Ω) : Fin 3→ℝ := fun i=>M i t x
  let D (t : ℝ≥0) (x : Ω) := ‖X t x-X 0 x‖
  have hXm (t : ℝ≥0) : Measurable[F t] (X t) := by
    letI := F t
    exact measurable_pi_iff.2 fun i=>(hM i t).measurable
  have hDm (t : ℝ≥0) : Measurable[F t] (D t) := by
    letI : MeasurableSpace Ω := F t
    exact ((hXm t).sub ((hXm 0).mono (F.mono bot_le) le_rfl)).norm
  have hDc (x : Ω) : Continuous (D · x) :=
    ((continuous_pi fun i=>hMc i x).sub continuous_const).norm
  have hD0 (x : Ω) : D 0 x=0 := by simp [D]
  let S (n : ℕ) := E∩{x | ‖K x‖≤(n:ℝ) ∧ ‖X 0 x‖≤(n:ℝ)}
  let τ (n : ℕ) (x : Ω) := min (T x) (hitTime (fun t x=>D t x/(n+1:ℝ)) H x)
  refine ⟨S,τ,?_,?_⟩
  · intro n
    have hn : (0:ℝ)<n+1 := by positivity
    have hSmeas : MeasurableSet[F 0] (S n) := by
      letI : MeasurableSpace Ω := F 0
      exact hE.inter ((measurableSet_le hK.norm measurable_const).inter
        (measurableSet_le (hXm 0).norm measurable_const))
    refine ⟨inter_subset_left,hSmeas,?_,?_,fun x hx=>hx.2.1,?_⟩
    · simp only [τ,WithTop.coe_min]
      exact hT.min (isStoppingTime_hitTime (fun t=>(hDm t).div_const _) (fun x=>(hDc x).div_const _) H)
    · exact fun x=>⟨min_le_left _ _,(min_le_right _ _).trans (hitTime_le _ _ _)⟩
    · intro i t x hx
      have hB := abs_at_capped_hit hDc hD0 hn H (min t (T x)) x
      have hB' : D (min t (τ n x)) x≤(n+1:ℝ) := by
        simpa only [τ,min_assoc,abs_of_nonneg (show 0≤D _ x from norm_nonneg _)] using hB
      have hnorm := norm_le_pi_norm (X (min t (τ n x)) x-X 0 x) i
      change |M i (min t (τ n x)) x-M i 0 x|≤D (min t (τ n x)) x at hnorm
      have hinit := (norm_le_pi_norm (X 0 x) i).trans hx.2.2
      change |M i 0 x|≤(n:ℝ) at hinit
      linarith [abs_sub_abs_le_abs_sub (M i (min t (τ n x)) x) (M i 0 x)]
  · intro x hx
    obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s:=Icc (0:ℝ≥0) H) (hDc x).continuousOn
    obtain ⟨N,hN⟩ := exists_nat_gt (max A (max ‖K x‖ ‖X 0 x‖))
    refine ⟨N,fun n hn=>?_⟩
    have hn' := hN.trans_le (Nat.cast_le.2 hn)
    have hS : x∈S n := ⟨hx,(le_max_left _ _).trans ((le_max_right _ _).trans hn'.le),
      (le_max_right _ _).trans ((le_max_right _ _).trans hn'.le)⟩
    refine ⟨hS,?_⟩
    have hh := hitTime_eq_cap_of_bound hDc (show (0:ℝ)<n+1 by positivity) H x
      (fun t ht=>(hA t ⟨zero_le,ht⟩).trans_lt (by linarith [le_max_left A (max ‖K x‖ ‖X 0 x‖)]))
    rw [show τ n x=min (T x) (hitTime (fun t x=>D t x/(n+1:ℝ)) H x) from rfl,hh,min_comm]

end IGBlueprint.Lib.N22_1
