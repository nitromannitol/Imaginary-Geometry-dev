import IGBlueprint.Lib.N81_3FinLim

/-! # Node 81.3: the tail is trivial

The recent circles generate an increasing family of sigma fields (`recent_mono`), and every tail is read from them (`tails_sup`). A variable read from every
late tail is independent of each of them, hence of itself, hence constant (`tail_trivial`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 QuantumZipper.RS RadTransfer

variable {v m₀ m₁ : ℝ}

/-- A smaller recent circle, read from a larger one. -/
def cutDown (S : ℝ) (y : (ℝ → ℂ) × ℝ) : (ℝ → ℂ) × ℝ := (fun t => y.1 (max (-S) (min t S)), N21_2Fin.liftInc y.1 (-S) S)

theorem cutDown_measurable (S : ℝ) : Measurable (cutDown S) :=
  (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk ((N21_2Fin.measurable_liftInc _ _).comp measurable_fst)

theorem clip_eq {S S' : ℝ} (h : S ≤ S') {t : ℝ} (h1 : -S ≤ t) (h2 : t ≤ S) : max (-S') (min t S') = t := by
  rw [min_eq_left (h2.trans h), max_eq_right (by linarith)]

theorem cutDown_recent {S S' : ℝ} (h0 : 0 ≤ S) (h : S ≤ S') {X : ℝ → ℝ} (hX : Continuous X) : cutDown S (recentCircle S' X) = recentCircle S X := by
  unfold cutDown recentCircle midDisplacement
  refine Prod.ext (funext fun t => ?_) ?_
  · show cis (X (max (-S') (min (max (-S) (min t S)) S'))) = _
    rw [clip_eq h (le_max_left _ _) (max_le (by linarith) (min_le_right _ _))]
  · show N21_2Fin.liftInc (fun t => cis (X (max (-S') (min t S')))) (-S) S = X S - X (-S)
    rw [N21_2Fin.liftInc_cis (u := fun t => X (max (-S') (min t S'))) (by fun_prop), clip_eq h (by linarith) le_rfl, clip_eq h le_rfl (by linarith)]

/-- The sigma field of the recent circle at level `i+1`. -/
@[instance_reducible] def rf (v m₀ m₁ : ℝ) (i : ℕ) : MeasurableSpace EntranceSample :=
  MeasurableSpace.comap (fun x => recentCircle ((i : ℝ)+1) (pr v m₀ m₁ x)) inferInstance

theorem rf_le (i : ℕ) : rf v m₀ m₁ i ≤ (inferInstance : MeasurableSpace EntranceSample) :=
  ((recent_measurable _).comp pr_measurable).comap_le

theorem recent_mono : Monotone (rf v m₀ m₁) := by
  intro i j hij
  have h : (i : ℝ) + 1 ≤ j + 1 := by have : (i : ℝ) ≤ j := Nat.cast_le.2 hij; linarith
  have e : (fun x => recentCircle ((i : ℝ)+1) (pr v m₀ m₁ x)) = cutDown ((i : ℝ)+1) ∘ fun x => recentCircle ((j : ℝ)+1) (pr v m₀ m₁ x) :=
    funext fun x => (cutDown_recent (by positivity) h (pr_continuous x)).symm
  show MeasurableSpace.comap _ _ ≤ MeasurableSpace.comap _ _
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (cutDown_measurable _).comap_le

/-- One phase of the process is read from the recent circles. -/
theorem phase_sup (t : ℝ) : Measurable[⨆ i, rf v m₀ m₁ i] fun x => cis (pr v m₀ m₁ x t) := by
  obtain ⟨i, hi⟩ := exists_nat_ge |t|
  have h1 : Measurable[rf v m₀ m₁ i] fun x => recentCircle ((i : ℝ)+1) (pr v m₀ m₁ x) := comap_measurable _
  have h2 : Measurable fun y : (ℝ → ℂ) × ℝ => y.1 t := (measurable_pi_apply t).comp measurable_fst
  have e : (fun x => cis (pr v m₀ m₁ x t)) = (fun y : (ℝ → ℂ) × ℝ => y.1 t) ∘ fun x => recentCircle ((i : ℝ)+1) (pr v m₀ m₁ x) := funext fun x => by
    have h := abs_le.1 hi
    show _ = cis (pr v m₀ m₁ x (max (-((i : ℝ)+1)) (min t ((i : ℝ)+1))))
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  rw [e]
  exact (h2.comp h1).mono (le_iSup (rf v m₀ m₁) i) le_rfl

/-- Every tail is read from the recent circles. -/
theorem tails_sup (n : ℕ) : Measurable[⨆ i, rf v m₀ m₁ i] fun x => circleTails n (pr v m₀ m₁ x) := by
  have h1 : Measurable[⨆ i, rf v m₀ m₁ i] fun x => fun t : ℝ => cis (pr v m₀ m₁ x (min t (-(n : ℝ)))) :=
    @measurable_pi_iff _ _ _ (⨆ i, rf v m₀ m₁ i) _ _ |>.2 fun t => phase_sup _
  have h2 : Measurable[⨆ i, rf v m₀ m₁ i] fun x => fun t : ℝ => cis (-(pr v m₀ m₁ x (max (-t) (n : ℝ)))) := by
    refine @measurable_pi_iff _ _ _ (⨆ i, rf v m₀ m₁ i) _ _ |>.2 fun t => ?_
    simp only [cis_neg]
    exact (continuous_star.measurable (α := ℂ)).comp (phase_sup _)
  have h3 : Measurable[⨆ i, rf v m₀ m₁ i] fun x => pr v m₀ m₁ x n - pr v m₀ m₁ x (-(n : ℝ)) := by
    have h4 : Measurable[⨆ i, rf v m₀ m₁ i] fun x => fun t : ℝ => cis (pr v m₀ m₁ x t) :=
      @measurable_pi_iff _ _ _ (⨆ i, rf v m₀ m₁ i) _ _ |>.2 fun t => phase_sup _
    have e : (fun x => pr v m₀ m₁ x n - pr v m₀ m₁ x (-(n : ℝ))) = fun x => N21_2Fin.liftInc (fun t => cis (pr v m₀ m₁ x t)) (-(n : ℝ)) n :=
      funext fun x => (N21_2Fin.liftInc_cis (pr_continuous x) _ _).symm
    rw [e]
    exact (N21_2Fin.measurable_liftInc _ _).comp h4
  exact h1.prodMk (h2.prodMk h3)

/-- **The tail is trivial**: a variable read from every late tail is constant. -/
theorem tail_trivial (hv : 0 < v) {G : EntranceSample → ℝ} (N : ℕ) {g : ℕ → Tl → ℝ} (hg : ∀ n ≥ N, Measurable (g n))
    (h : ∀ n ≥ N, ∀ᵐ x ∂Q0, g n (circleTails n (pr v m₀ m₁ x)) = G x) : ∃ c, ∀ᵐ x ∂Q0, G x = c := by
  let G' : EntranceSample → ℝ := fun x => g N (circleTails N (pr v m₀ m₁ x))
  have hG's : Measurable[⨆ i, rf v m₀ m₁ i] G' := (hg N le_rfl).comp (tails_sup N)
  have hle : (⨆ i, rf v m₀ m₁ i) ≤ (inferInstance : MeasurableSpace EntranceSample) := iSup_le rf_le
  have hG' : Measurable G' := hG's.mono hle le_rfl
  have hind : Indep (⨆ i, rf v m₀ m₁ i) (MeasurableSpace.comap G' inferInstance) Q0 := by
    refine indep_iSup_of_monotone (fun i => ?_) rf_le hG'.comap_le recent_mono
    refine (Indep_iff _ _ _).2 ?_
    rintro _ _ ⟨D, hD, rfl⟩ ⟨B, hB, rfl⟩
    have hS : (0 : ℝ≥0) < (i : ℝ≥0) + 1 := by positivity
    have h1 := tail_indep (m₀ := m₀) (m₁ := m₁) hv hS (E := G' ⁻¹' B) (N := N) (A := fun n => g n ⁻¹' B) (fun n hn => hg n hn hB) (fun n hn => by
      filter_upwards [h n hn, h N le_rfl] with x h2 h3
      show g N _ ∈ B ↔ g n _ ∈ B
      rw [h2, h3]) hD
    rw [inter_comm, mul_comm]
    exact h1
  have h01 : ∀ B, MeasurableSet B → Q0 (G' ⁻¹' B) = 0 ∨ Q0 (G' ⁻¹' B) = 1 := fun B hB => by
    refine measure_eq_zero_or_one_of_indepSet_self ?_
    exact hind.indepSet_of_measurableSet (hG's hB) ⟨B, hB, rfl⟩
  have hc : ∃ c, G' =ᵐ[Q0] fun _ => c := by
    refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun B hB => ?_
    rcases h01 B hB with h1 | h1
    · refine Or.inr ?_
      exact measure_eq_zero_iff_ae_notMem.1 h1
    · refine Or.inl ?_
      exact (prob_compl_eq_zero_iff (hG' hB)).2 h1
  obtain ⟨c, hc⟩ := hc
  exact ⟨c, by filter_upwards [hc, h N le_rfl] with x h1 h2 using h2.symm.trans h1⟩

end IGBlueprint.Lib.N81_3Fin
