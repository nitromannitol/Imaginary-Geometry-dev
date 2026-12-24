import IGBlueprint.Lib.N56_5FinDefs
import IGBlueprint.Lib.N55_1Fin
import IGBlueprint.Lib.N56_1Fin
import IGBlueprint.Lib.N56_4Fin

/-!
# Node 56.5: the change of the seed, the spectrum for one source, and the assembly

`n56_5_of_steps`: the node from its steps and the two open clauses `High` and `Low`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N55_1Fin (lam_pos period_dual dual_pos par_r par_low par_sector par_dim par_ceil Pj)

/-- **Step 1.** -/
theorem sourceStep : SourceStep := by
  intro K α β hK ha p
  have hl := lam_pos hK
  have hd : 0 < lam (dual K) := div_pos Real.pi_pos (Real.sqrt_pos.2 (dual_pos hK))
  have hc : π * chi (dual K) = (K/2-2) * lam K := by
    have := period_dual hK
    unfold period at this; linarith
  have hρ : p.ρ = 2-K-fullTurn*α/lam K := rfl
  have hr : p.r = -fullTurn*(chi (dual K)+α) := by
    show (2-K-fullTurn*α/lam K+2)*lam K = _
    have : fullTurn*α/lam K*lam K = fullTurn*α := div_mul_cancel₀ _ hl.ne'
    have e : fullTurn = 2*π := rfl
    rw [e] at this ⊢
    linear_combination -this + 2*hc
  have hlow : (K/2-2) * lam K ≤ p.r := by
    have h1 := mul_le_mul_of_nonneg_left ha Real.pi_pos.le
    have e : fullTurn = 2*π := rfl
    rw [hr, e]
    linarith
  have hcr : crit K ≤ p.ρ := by
    have h1 : K/2-2 ≤ p.ρ+2 := le_of_mul_le_mul_right hlow hl
    unfold crit; linarith
  have hg : p.good := ⟨by show 0 < K; linarith, by unfold crit at hcr; linarith⟩
  have hsr : (source K α β).r = p.r := by
    show (p.r / lam (dual K) - 2 + 2) * lam (dual K) = _
    rw [sub_add_cancel, div_mul_cancel₀ _ hd.ne']
  have hpos : 0 < p.r := mul_pos (by linarith [hg.2]) hl
  refine ⟨hg, hr, hcr, ?_, ⟨hK, rfl, ⟨dual_pos hK, ?_⟩, ?_⟩, ?_⟩
  · show -(-β)/Real.sqrt K = _
    rw [neg_neg]
  · show -2 < p.r / lam (dual K) - 2
    linarith [div_pos hpos hd]
  · rw [hsr]
    show period (dual K) / 2 ≤ _
    rw [period_dual hK]; exact hlow
  · show inwardSeed K (source K α β).r (-β) = p
    rw [hsr]
    show (⟨K, (p.ρ+2)*lam K/lam K-2, -β⟩ : Seed) = p
    rw [mul_div_cancel_right₀ _ hl.ne', add_sub_cancel_right]
    rfl

/-- **Step 2.** -/
theorem graphStep : GraphStep := by
  intro K p G ⟨_, _, _, _, h1, h2, _, _, _, h3⟩
  exact ⟨h2, ⟨_, h1⟩, h3⟩

/-- **Step 3.** The assembly of 55.1 for one source. -/
theorem spectrumStep : SpectrumStep := by
  intro K ρ μ hK hr hT
  set p := counterSource K ρ μ with hpd
  have hp : p.sector K := par_sector hK hr
  have hpr : p.r = (ρ + 2) * lam K := par_r hK
  have hl := lam_pos hK
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hlow : period p.q / 2 < p.r := by rw [hpr]; exact par_low hK hr
  have eρ : p.r / lam K - 2 = ρ := by rw [hpr, mul_div_cancel_right₀ _ hl.ne']; ring
  have eμ : -p.b / Real.sqrt K = μ := by
    show -(-μ * Real.sqrt K) / Real.sqrt K = μ
    rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hs.ne']
  have hall : ∀ᵐ x ∂wpField p.r, bankLevels K ρ p x.rep ∧ (Pj K p x.rep).maxVisits (({pt 0, pole} : Region)ᶜ) (counterMax K ρ) := by
    filter_upwards [N55_1Fin.viewStep K p hp, N55_1Fin.contactStep K p hp hlow, N55_1Fin.missStep K p hp hlow hT] with x a1 a2 a3
    obtain ⟨⟨b1, b2, b3⟩, b4⟩ := N55_1Fin.countStep K ρ p _ _ _ hK hr rfl hpr a1.1 a2 a3
    refine ⟨⟨fun j h1 h2 => ⟨(b1 j h1 h2).1, (b1 j h1 h2).2, ?_⟩, b2, b3⟩, b4⟩
    rw [hpr]; exact par_dim hK ρ j
  have hplane : ∀ᵐ a ∂wpLaw K ρ μ, planeMultiplicity a (counterMax K ρ) := by
    have := N55_1Fin.moveStep K p (counterMax K ρ) hp hT (hall.mono fun x hx => hx.2)
    rwa [eρ, eμ] at this
  refine ⟨hp, eρ, eμ, ?_, hall.mono fun x hx => hx.1, hplane, (N38_6Fin.n38_6 K ρ μ _ hK hr hplane).1⟩
  show bankJ K ρ = ⌈(2 * lam K + period p.q / 2) / p.r⌉₊
  rw [hpr]; exact par_ceil hK hr

theorem sided_mem {v : ℝ} (hv : sidedStart v) : v ∈ Icc (0 : ℝ) fullTurn := by
  have h : (0 : ℝ) ≤ fullTurn := by unfold fullTurn; positivity
  rcases hv with rfl | rfl
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, h⟩

/-- **Step 5.** -/
theorem singleStep : SingleStep := by
  intro K ρ μ hK hK8 hr ⟨_, _, _, _, _, _, h⟩ w v hv
  have h0 : 2 ≤ ρ+2 := le_of_mul_le_mul_right hr (lam_pos hK)
  have hJ : bankJ K ρ ≤ 2 := by
    unfold bankJ
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ (by linarith)]
    push_cast; linarith
  have hm : counterMax K ρ = 2 := by
    unfold counterMax intrinsicMax
    rw [ite_eq_left hK8]; exact max_eq_right hJ
  rw [hm] at h
  filter_upwards [h w v (sided_mem hv)] with a ha z hz
  exact ha.2 _ ⟨z, hz.1, rfl⟩ fun h => hz.2 (OnePoint.coe_injective h)

/-- The law of the trace for a source with `ρ > crit K`, from the two clauses. -/
theorem trace_of (h46 : High) (h53 : Low) {K ρ : ℝ} (μ : ℝ) (hK : 4 < K) (hr : crit K < ρ) :
    conicalTraceLaw K (counterSource K ρ μ) (conicalPath K (counterSource K ρ μ)) := by
  have hp : (counterSource K ρ μ).sector K := par_sector hK hr
  rcases lt_or_ge K 8 with h | h
  · have hlow : period (counterSource K ρ μ).q / 2 < (counterSource K ρ μ).r := by rw [par_r hK]; exact par_low hK hr
    rw [N56_4Fin.conical_low ⟨hK, h⟩]
    exact N56_4Fin.low_law ((N56_2Fin.dataStep K _ ⟨hK, h⟩ hp hlow).mono fun _ H => H.ends) (h53 K _ ⟨hK, h⟩ hp)
  · have e : conicalPath K (counterSource K ρ μ) = highStrip K (counterSource K ρ μ) := funext fun _ => ite_eq_right (not_lt.2 h)
    rw [e]; exact N53_5Fin.traceStep K _ h hp (h46 K _ h hp)

/-- **The assembly.** -/
theorem n56_5_of_steps (s1 : SourceStep) (s2 : GraphStep) (s3 : SpectrumStep) (s4 : FirstStep) (s5 : SingleStep) (h46 : High) (h53 : Low) :
    Shared56_5 := by
  intro K α β hK ha p
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := s1 K α β hK ha
  have hG : Graphs p := by
    rw [← show (source K α β).exteriorSeed K = p from h6]
    rcases lt_or_ge K 8 with h | h
    · exact s2 K _ _ (h53 K _ ⟨hK, h⟩ h5)
    · exact s2 K _ _ (h46 K _ h h5)
  refine ⟨h1, h2, h3, h4, hG.1, hG.2.1, hG.2.2, fun hr => ?_⟩
  have hS := s3 K p.ρ p.μ hK hr (trace_of h46 h53 p.μ hK hr)
  have hl := lam_pos hK
  refine ⟨hS, fun w v hv => ?_, fun h => N56_1Fin.n56_1_of h46 K p.ρ (-p.μ) h hr, fun h hr2 => ?_⟩
  · have hb : ∀ᵐ a ∂OneRadial K p.ρ (-p.μ) w v, K < 8 → 2*lam K ≤ (p.ρ+2)*lam K → a.circleBound 1 := by
      by_cases hc : K < 8 ∧ 2*lam K ≤ (p.ρ+2)*lam K
      · exact (s5 K p.ρ p.μ hK hc.1 hc.2 hS w v hv).mono fun a h _ _ => h
      · exact Eventually.of_forall fun a h h' => absurd ⟨h, h'⟩ hc
    filter_upwards [s4 K p.ρ (-p.μ) w v hK hr hv, hb] with a a1 a2
    exact ⟨a1.1, a1.2.1, a1.2.2, a2⟩
  · have h := N56_4Fin.n56_4_of h53 K ((p.ρ+2)*lam K) (-p.μ) ⟨hK, h⟩ ⟨par_low hK hr, hr2⟩
    rwa [mul_div_cancel_right₀ _ hl.ne', add_sub_cancel_right] at h

end IGBlueprint.Lib.N56_5Fin
