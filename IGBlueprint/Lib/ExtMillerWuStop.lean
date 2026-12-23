import IGBlueprint.Lib.ExtMillerWuSamp
import IGBlueprint.Lib.ExtMillerWuJoin

/-!
# Miller–Wu, interior dimension: the two stopping times of the pair
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
open IGBlueprint.Lib.ExtBeffara
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {κ : ℝ}

omit mΩ in
/-- A function measurable on a set, extended by zero. -/
theorem ind_le_meas {m : MeasurableSpace Ω} {S : Set Ω} (hS : MeasurableSet S) {f g : Ω → ℝ}
    (h : ∀ x, MeasurableSet (f ⁻¹' Iic x ∩ S)) (hg : Measurable g) :
    MeasurableSet {ω | S.indicator f ω ≤ g ω} := by
  refine measurableSet_le (measurable_of_Iic fun x => ?_) hg
  have e : S.indicator f ⁻¹' Iic x = ((f ⁻¹' Iic x) ∩ S) ∪ (Sᶜ ∩ {_ω | 0 ≤ x}) := by
    ext ω
    by_cases hω : ω ∈ S <;> simp [hω]
  rw [e]
  exact (h x).union (hS.compl.inter (MeasurableSet.const _))

omit mΩ in
/-- What a capped hitting time of a closed set does. -/
theorem hit_spec {β : Type*} [PseudoMetricSpace β] {u : ℝ≥0 → Ω → β} {S : Set β} (hS : IsClosed S)
    {ω : Ω} (hu : Continuous fun t => u t ω) (N : ℝ≥0) :
    hittingBtwn u S 0 N ω ≤ N ∧ (∀ s < hittingBtwn u S 0 N ω, u s ω ∉ S) ∧
      (u (hittingBtwn u S 0 N ω) ω ∈ S ∨ hittingBtwn u S 0 N ω = N) := by
  refine ⟨hittingBtwn_le ω, fun s hs => notMem_of_lt_hittingBtwn hs zero_le, ?_⟩
  by_cases h : ∃ j ∈ Set.Icc 0 N, u j ω ∈ S
  · left
    rw [hittingBtwn_def]
    simp only [h, ↓reduceIte]
    have hcl : IsClosed (Set.Icc 0 N ∩ {i : ℝ≥0 | u i ω ∈ S}) := isClosed_Icc.inter (hS.preimage hu)
    obtain ⟨j, hj, hj'⟩ := h
    exact (hcl.csInf_mem ⟨j, hj, hj'⟩ ⟨0, fun _ hx => hx.1.1⟩).2
  · right
    rw [hittingBtwn_def]
    simp only [h, ↓reduceIte]

/-- The set where the pair is stopped first. -/
def CC (K c : ℝ) : Set St := {p | p.1.1.re ≤ K * p.1.1.im} ∪
  {p | c * ‖p.2.1 - p.1.1‖ ≤ max p.1.1.im p.2.1.im}

theorem isClosed_CC (K c : ℝ) : IsClosed (CC K c) := by
  have c1 : Continuous fun p : St => p.1.1 := continuous_fst.comp continuous_fst
  have c2 : Continuous fun p : St => p.2.1 := continuous_fst.comp continuous_snd
  exact (isClosed_le (Complex.continuous_re.comp c1)
    (continuous_const.mul (Complex.continuous_im.comp c1))).union
    (isClosed_le (continuous_const.mul (c2.sub c1).norm)
      ((Complex.continuous_im.comp c1).max (Complex.continuous_im.comp c2)))

/-- The first stopping time. -/
def rho1 (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (D K c : ℝ) (N : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  hittingBtwn (twoProc κ B z (z + D)) (CC K c) 0 N ω

variable {z : ℂ} {D K c : ℝ} {N : ℝ≥0}

theorem Gb.rho1_st (h : Gb P B) (hz : 0 < z.im) :
    IsStoppingTime h.fl fun ω => (rho1 κ B z D K c N ω : WithTop ℝ≥0) :=
  (h.dyn_two κ hz (by simp)).hit_st (isClosed_CC K c) N

theorem Gb.rho1_first (h : Gb P B) (hz : 0 < z.im) (ω : Ω) :
    First K c (drive κ B ω) z D N (rho1 κ B z D K c N ω) := by
  have hc := (h.dyn_two κ hz (w := z + D) (by simp)).cont ω
  obtain ⟨h1, h2, h3⟩ := hit_spec (isClosed_CC K c) hc N
  refine ⟨⟨NNReal.coe_nonneg _, by exact_mod_cast h1⟩, fun s hs => ?_, ?_⟩
  · have := h2 ⟨s, hs.1⟩ (by exact_mod_cast hs.2)
    simp only [CC, mem_union, not_or] at this
    exact ⟨not_le.1 this.1, not_le.1 this.2⟩
  · rcases h3 with (h3 | h3) | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (by exact_mod_cast h3))

/-- The state function giving the position of the second point. -/
def psiA (c : ℝ) (p : St) : ℝ := if c * ‖p.2.1 - p.1.1‖ ≤ p.1.1.im then 0 else p.2.1.re

theorem measurable_psiA (c : ℝ) : Measurable (psiA c) := by
  unfold psiA
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const (by fun_prop)

/-- The position at the first stopping time. -/
def aA (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (D K c : ℝ) (N : ℝ≥0) (ω : Ω) : ℝ :=
  psiA c (twoProc κ B z (z + D) (rho1 κ B z D K c N ω) ω)

/-- The set of times after which the height has caught up. -/
def catchSet (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (D K c δ Cg : ℝ) (N : ℝ≥0) (ω : Ω) : Set ℝ≥0 :=
  {s | rho1 κ B z D K c N ω ≤ s ∧
    aA κ B z D K c N ω ≤ Cg * (revMap (drive κ B ω) s z).im ^ (1 - δ)} ∪ Ici N

/-- The second stopping time. -/
def rho2 (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (D K c δ Cg : ℝ) (N : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sInf (catchSet κ B z D K c δ Cg N ω)

variable {δ Cg : ℝ}

theorem Gb.cont_im (h : Gb P B) (hz : 0 < z.im) (ω : Ω) :
    Continuous fun s : ℝ≥0 => (revMap (drive κ B ω) s z).im :=
  Complex.continuous_im.comp (continuous_fst.comp ((h.dyn_one κ hz).cont ω))

theorem Gb.im_mono (h : Gb P B) (hz : 0 < z.im) (ω : Ω) :
    Monotone fun s : ℝ≥0 => (revMap (drive κ B ω) s z).im := fun s t hst => by
  have hd := fun q (hq : q ∈ Icc (0 : ℝ) t) =>
    (hasDeriv_im (h.dc κ ω) (show z ∈ H from hz) t.coe_nonneg hq).fun_neg
  have := FwdClock.antitoneOn_Icc_of_hasDerivWithinAt hd (fun q hq => by
    have := im_pos' (h.dc κ ω) (show z ∈ H from hz) hq.1.le
    have : 0 ≤ 2 * (revMap (drive κ B ω) q z).im / ‖revMap (drive κ B ω) q z‖ ^ 2 := by positivity
    linarith) ⟨s.coe_nonneg, by exact_mod_cast hst⟩ ⟨t.coe_nonneg, le_rfl⟩ (by exact_mod_cast hst)
  simp only at this
  simp only
  linarith

theorem Gb.rho2_mem (h : Gb P B) (hz : 0 < z.im) (hδ1 : δ < 1) (ω : Ω) :
    rho2 κ B z D K c δ Cg N ω ∈ catchSet κ B z D K c δ Cg N ω := by
  refine IsClosed.csInf_mem ?_ ⟨N, Or.inr (mem_Ici.2 le_rfl)⟩ (OrderBot.bddBelow _)
  refine (IsClosed.inter isClosed_Ici (isClosed_le continuous_const (continuous_const.mul
    ((h.cont_im hz ω).rpow_const fun s => Or.inr (by linarith))))).union isClosed_Ici

theorem Gb.rho2_catch (h : Gb P B) (hz : 0 < z.im) (hδ1 : δ < 1) (ω : Ω) :
    Catch (drive κ B ω) z δ Cg (posA c (drive κ B ω) z D (rho1 κ B z D K c N ω)) N
      (rho1 κ B z D K c N ω) (rho2 κ B z D K c δ Cg N ω) := by
  have h1 := h.rho2_mem (κ := κ) (D := D) (K := K) (c := c) (N := N) (Cg := Cg) hz hδ1 ω
  have hN : rho2 κ B z D K c δ Cg N ω ≤ N := csInf_le (OrderBot.bddBelow _) (Or.inr (mem_Ici.2 le_rfl))
  have h12 : rho1 κ B z D K c N ω ≤ N := by
    exact_mod_cast (h.rho1_first (κ := κ) (D := D) (K := K) (c := c) (N := N) hz ω).mem.2
  have hle : rho1 κ B z D K c N ω ≤ rho2 κ B z D K c δ Cg N ω := by
    rcases h1 with h1 | h1
    · exact h1.1
    · exact h12.trans h1
  refine ⟨⟨by exact_mod_cast hle, by exact_mod_cast hN⟩, ?_, ?_⟩
  · rcases h1 with h1 | h1
    · exact Or.inl h1.2
    · exact Or.inr (by exact_mod_cast le_antisymm hN h1)
  · rcases hle.eq_or_lt with h2 | h2
    · exact Or.inl (by rw [h2])
    · right
      have h3 : (𝓝[<] (rho2 κ B z D K c δ Cg N ω)).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, h2⟩
      have hc : Continuous fun s : ℝ≥0 => Cg * (revMap (drive κ B ω) s z).im ^ (1 - δ) :=
        continuous_const.mul ((h.cont_im hz ω).rpow_const fun s => Or.inr (by linarith))
      refine le_of_tendsto (x := 𝓝[<] (rho2 κ B z D K c δ Cg N ω)) (hc.continuousWithinAt) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h2)] with s hs hs2
      by_contra h4
      exact absurd (csInf_le (OrderBot.bddBelow _) (show s ∈ catchSet κ B z D K c δ Cg N ω from
        Or.inl ⟨le_of_lt hs2, (not_le.1 h4).le⟩))
        (not_le.2 hs)

theorem Gb.rho2_st (h : Gb P B) (hz : 0 < z.im) (hδ1 : δ < 1) (hCg : 0 ≤ Cg) :
    IsStoppingTime h.fl fun ω => (rho2 κ B z D K c δ Cg N ω : WithTop ℝ≥0) := by
  intro t
  have hσ := h.rho1_st (κ := κ) (D := D) (K := K) (c := c) (N := N) hz
  have hA : Measurable[hσ.measurableSpace] (aA κ B z D K c N) :=
    (measurable_psiA c).comp ((h.dyn_two κ hz (w := z + D) (by simp)).stop_meas hσ)
  by_cases ht : N ≤ t
  · have : {ω | (rho2 κ B z D K c δ Cg N ω : WithTop ℝ≥0) ≤ t} = univ := by
      refine eq_univ_of_forall fun ω => ?_
      exact WithTop.coe_le_coe.2 ((csInf_le (OrderBot.bddBelow _)
        (show N ∈ catchSet κ B z D K c δ Cg N ω from Or.inr (mem_Ici.2 le_rfl))).trans ht)
    rw [this]; exact MeasurableSet.univ
  · have hY : Measurable[h.fl t] fun ω => Cg * (revMap (drive κ B ω) t z).im ^ (1 - δ) := by
      have h1 : Measurable[h.fl t] fun ω => (revMap (drive κ B ω) t z).im :=
        Complex.measurable_im.comp (measurable_fst.comp ((h.dyn_one κ hz).meas t))
      exact (h1.pow_const _).const_mul _
    set S : Set Ω := {ω | (rho1 κ B z D K c N ω : WithTop ℝ≥0) ≤ t} with hS
    have hSm : MeasurableSet[h.fl t] S := hσ t
    have e : {ω | (rho2 κ B z D K c δ Cg N ω : WithTop ℝ≥0) ≤ t} =
        S ∩ {ω | S.indicator (aA κ B z D K c N) ω ≤
          Cg * (revMap (drive κ B ω) t z).im ^ (1 - δ)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, WithTop.coe_le_coe]
      constructor
      · intro h1
        rcases h.rho2_mem (κ := κ) (D := D) (K := K) (c := c) (N := N) (Cg := Cg) hz hδ1 ω with h2 | h2
        · have h3 : ω ∈ S := WithTop.coe_le_coe.2 (h2.1.trans h1)
          refine ⟨h3, ?_⟩
          rw [indicator_of_mem h3]
          refine h2.2.trans (mul_le_mul_of_nonneg_left ?_ hCg)
          exact Real.rpow_le_rpow (im_pos' (h.dc κ ω) hz (NNReal.coe_nonneg _)).le
            (h.im_mono hz ω h1) (by linarith)
        · exact absurd ((mem_Ici.1 h2).trans h1) ht
      · rintro ⟨h1, h2⟩
        rw [indicator_of_mem h1] at h2
        exact csInf_le (OrderBot.bddBelow _)
          (show t ∈ catchSet κ B z D K c δ Cg N ω from Or.inl ⟨WithTop.coe_le_coe.1 h1, h2⟩)
    rw [e]
    exact hSm.inter (ind_le_meas hSm (fun x => (hA measurableSet_Iic).2 t) hY)

end IGBlueprint.Lib.ExtMillerWu
