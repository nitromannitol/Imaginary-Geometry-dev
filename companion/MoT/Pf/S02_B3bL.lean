import Mathlib

/-!
# Helpers for 2.B3: two facts on processes with independent increments started at zero

* `identDistrib_of_increments`: the laws of the single increments fix the law of the process.
* `indep_past`: the path up to time `a` is independent of the increments after `a`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace MoT.Pf.S02_B3bL

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}

/-- A monotone sequence of times starting at `0` which visits every time of `I`. -/
theorem exists_times (I : Finset ℝ≥0) (h0 : (0 : ℝ≥0) ∈ I) :
    ∃ (n : ℕ) (t : ℕ → ℝ≥0), Monotone t ∧ t 0 = 0 ∧ ∀ v ∈ I, ∃ k < n, t k = v := by
  have hc : 0 < I.card := Finset.card_pos.2 ⟨0, h0⟩
  set e := I.orderEmbOfFin rfl with he
  set t : ℕ → ℝ≥0 := fun i => e ⟨min i (I.card - 1), by omega⟩ with ht
  have hv : ∀ v ∈ I, ∃ k < I.card, t k = v := by
    intro v hv
    have : v ∈ Set.range e := by
      rw [he, Finset.range_orderEmbOfFin]
      exact hv
    obtain ⟨k, hk⟩ := this
    refine ⟨k, k.2, ?_⟩
    have : (⟨min (k : ℕ) (I.card - 1), by omega⟩ : Fin I.card) = k := by
      apply Fin.ext
      show min (k : ℕ) (I.card - 1) = k
      have := k.2
      omega
    simp only [ht, this, hk]
  have hmono : Monotone t := fun i j hij =>
    e.monotone (show min i (I.card - 1) ≤ min j (I.card - 1) by omega)
  refine ⟨I.card, t, hmono, ?_, hv⟩
  obtain ⟨k, _, hk⟩ := hv 0 h0
  exact le_antisymm (hk ▸ hmono (Nat.zero_le k)) zero_le

theorem sum_inc {X : ℝ≥0 → Ω → ℝ} {t : ℕ → ℝ≥0} (ht : t 0 = 0) {ω : Ω} (h0 : X 0 ω = 0) (k : ℕ) :
    ∑ i ∈ Finset.range k, (X (t (i + 1)) ω - X (t i) ω) = X (t k) ω := by
  rw [Finset.sum_range_sub (fun i => X (t i) ω), ht, h0, sub_zero]

theorem sum_fin_lt {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (if (i : ℕ) < k then f i else 0) = ∑ i ∈ Finset.range k, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f i else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Processes with independent increments, zero at zero, with the same laws of the increments, have the same law. -/
theorem identDistrib_of_increments [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : ℝ≥0 → Ω → ℝ}
    {Y : ℝ≥0 → Ω' → ℝ} (mX : ∀ v, Measurable (X v)) (mY : ∀ v, Measurable (Y v))
    (hX : HasIndepIncrements X P) (hY : HasIndepIncrements Y P') (X0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (Y0 : ∀ᵐ ω ∂P', Y 0 ω = 0)
    (h : ∀ a b, a ≤ b → IdentDistrib (fun ω => X b ω - X a ω) (fun ω => Y b ω - Y a ω) P P') :
    IdentDistrib (fun ω v => X v ω) (fun ω v => Y v ω) P P' := by
  have aX : AEMeasurable (fun ω v => X v ω) P := (Measurable.of_eval mX).aemeasurable
  have aY : AEMeasurable (fun ω v => Y v ω) P' := (Measurable.of_eval mY).aemeasurable
  have key : ∀ I : Finset ℝ≥0, P.map (fun ω => I.restrict (fun v => X v ω)) = P'.map (fun ω => I.restrict (fun v => Y v ω)) := by
    intro I
    obtain ⟨n, t, hmono, ht0, hv⟩ := exists_times (insert 0 I) (Finset.mem_insert_self _ _)
    have hv' : ∀ v : I, ∃ k < n, t k = v := fun v => hv v (Finset.mem_insert_of_mem v.2)
    choose k hkn hk using hv'
    have hD : IdentDistrib (fun ω (i : Fin n) => X (t ((i : ℕ) + 1)) ω - X (t i) ω)
        (fun ω (i : Fin n) => Y (t ((i : ℕ) + 1)) ω - Y (t i) ω) P P' :=
      IdentDistrib.pi (fun i => h _ _ (hmono (Nat.le_succ _)))
        ((hasIndepIncrements_iff_nat.1 hX t hmono).precomp Fin.val_injective)
        ((hasIndepIncrements_iff_nat.1 hY t hmono).precomp Fin.val_injective)
    set F : (Fin n → ℝ) → (I → ℝ) := fun x v => ∑ i : Fin n, if (i : ℕ) < k v then x i else 0 with hF
    have mF : Measurable F := by
      refine Measurable.of_eval fun v => Finset.measurable_sum _ fun i _ => ?_
      split_ifs
      · exact measurable_pi_apply i
      · exact measurable_const
    have eX : (fun ω => F (fun i => X (t ((i : ℕ) + 1)) ω - X (t i) ω)) =ᵐ[P] fun ω => I.restrict (fun v => X v ω) := by
      filter_upwards [X0] with ω h0
      funext v
      simp only [hF, Finset.restrict]
      rw [sum_fin_lt (hkn v).le (fun i => X (t (i + 1)) ω - X (t i) ω), sum_inc ht0 h0, hk]
    have eY : (fun ω => F (fun i => Y (t ((i : ℕ) + 1)) ω - Y (t i) ω)) =ᵐ[P'] fun ω => I.restrict (fun v => Y v ω) := by
      filter_upwards [Y0] with ω h0
      funext v
      simp only [hF, Finset.restrict]
      rw [sum_fin_lt (hkn v).le (fun i => Y (t (i + 1)) ω - Y (t i) ω), sum_inc ht0 h0, hk]
    rw [← Measure.map_congr eX, ← Measure.map_congr eY]
    exact (hD.comp mF).map_eq
  refine ⟨aX, aY, ?_⟩
  have hX' := isProjectiveLimit_map aX
  simp_rw [key] at hX'
  have : ∀ I : Finset ℝ≥0, IsFiniteMeasure (P'.map (fun ω => I.restrict (fun v => Y v ω))) := fun _ => inferInstance
  exact hX'.unique (isProjectiveLimit_map aY)

/-- The path up to `a` is independent of the increments after `a`. -/
theorem indep_past [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (mX : ∀ v, AEMeasurable (X v) P)
    (hX : HasIndepIncrements X P) (X0 : ∀ᵐ ω ∂P, X 0 ω = 0) (a : ℝ≥0) :
    IndepFun (fun ω (r : Iic a) => X r ω) (fun ω w => X (a + w) ω - X a ω) P := by
  refine IndepFun.process_indepFun_process₀ (X := fun (r : Iic a) ω => X r ω)
    (Y := fun w ω => X (a + w) ω - X a ω) (fun r => mX _) (fun w => (mX _).sub (mX _)) fun I J => ?_
  set K : Finset ℝ≥0 := insert 0 (insert a (I.image Subtype.val ∪ J.image (a + ·))) with hK
  obtain ⟨n, t, hmono, ht0, hv⟩ := exists_times K (Finset.mem_insert_self _ _)
  obtain ⟨m, hmn, hm⟩ := hv a (by rw [hK]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hI : ∀ r : I, ∃ k ≤ m, t k = ((r : Iic a) : ℝ≥0) := by
    intro r
    obtain ⟨k, _, hk⟩ := hv ((r : Iic a) : ℝ≥0) (by
      rw [hK]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ r.2))))
    rcases le_or_gt k m with h | h
    · exact ⟨k, h, hk⟩
    · refine ⟨m, le_rfl, le_antisymm ?_ ?_⟩
      · rw [← hk]; exact hmono h.le
      · rw [hm]; exact (r : Iic a).2
  have hJ : ∀ w : J, ∃ k, m ≤ k ∧ k ≤ n ∧ t k = a + (w : ℝ≥0) := by
    intro w
    obtain ⟨k, hkn, hk⟩ := hv (a + (w : ℝ≥0)) (by
      rw [hK]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ w.2))))
    rcases le_or_gt m k with h | h
    · exact ⟨k, h, hkn.le, hk⟩
    · refine ⟨m, le_rfl, hmn.le, le_antisymm ?_ ?_⟩
      · rw [hm]; exact le_self_add
      · rw [← hk]; exact hmono h.le
  choose k hkm hk using hI
  choose l hml hln hl using hJ
  set d : ℕ → Ω → ℝ := fun i ω => X (t (i + 1)) ω - X (t i) ω with hd
  have hdi : iIndepFun d P := hasIndepIncrements_iff_nat.1 hX t hmono
  have h2 := hdi.indepFun_finset₀ (Finset.range m) (Finset.Ico m n)
    (by rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 m n) (fun i => (mX _).sub (mX _))
  set F : (Finset.range m → ℝ) → (I → ℝ) := fun x r => ∑ i : Finset.range m, if (i : ℕ) < k r then x i else 0 with hF
  set G : (Finset.Ico m n → ℝ) → (J → ℝ) := fun y w => ∑ i : Finset.Ico m n, if (i : ℕ) < l w then y i else 0 with hG
  have mF : Measurable F := by
    refine Measurable.of_eval fun r => Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_pi_apply i
    · exact measurable_const
  have mG : Measurable G := by
    refine Measurable.of_eval fun w => Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_pi_apply i
    · exact measurable_const
  refine (h2.comp mF mG).congr ?_ ?_
  · filter_upwards [X0] with ω h0
    funext r
    show ∑ i : Finset.range m, (if (i : ℕ) < k r then d i ω else 0) = X (r : Iic a) ω
    rw [Finset.sum_coe_sort (Finset.range m) (fun i => if i < k r then d i ω else 0), ← Finset.sum_filter]
    have : (Finset.range m).filter (fun i => i < k r) = Finset.range (k r) := by
      ext i
      have := hkm r
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, hd]
    exact (sum_inc ht0 h0 (k r)).trans (by rw [hk])
  · refine ae_of_all _ fun ω => ?_
    funext w
    show ∑ i : Finset.Ico m n, (if (i : ℕ) < l w then d i ω else 0) = X (a + (w : ℝ≥0)) ω - X a ω
    rw [Finset.sum_coe_sort (Finset.Ico m n) (fun i => if i < l w then d i ω else 0), ← Finset.sum_filter]
    have : (Finset.Ico m n).filter (fun i => i < l w) = Finset.Ico m (l w) := by
      ext i
      have := hln w
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [this, Finset.sum_Ico_eq_sub _ (hml w), hd]
    simp only [Finset.sum_range_sub (fun i => X (t i) ω)]
    rw [hl, hm, sub_sub_sub_cancel_right]

end MoT.Pf.S02_B3bL
