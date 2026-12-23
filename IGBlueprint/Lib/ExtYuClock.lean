import InteractingSLE.Spec.Restart.DomainMarkovAux79
import InteractingSLE.Spec.Exist.StagedLawKernel

/-!
# The conditional law at capacity times from the laws on dyadic physical lines

`hasSafeLaw_of_dyadic`: a curve is read with a physical clock whose capacity value at physical time `t`
is `Cl t` (possibly infinite). If at every dyadic physical time the field has, given the physical past,
the Gaussian characteristic functional of the coupling at the capacity time `Cl t`, then the same holds at
every deterministic capacity time `q` on all events `D` whose cuts `D ∩ {q < Cl t}` belong to the physical
past at `t`. For `q = 0` these are the events decided before the clock starts.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (H fwdHull)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart.DomainMarkov
open InteractingSLE.Restart.DomainMarkov.K2 InteractingSLE.Restart.DomainMarkov.Aux79

/-- The first level-`n` index at which a clock exceeds `q`. -/
def firstIdx (c : ℝ≥0 → ℝ≥0∞) (q : ℝ≥0) (n : ℕ) : ℕ := sInf {k | (q : ℝ≥0∞) < c (dyT n k)}

section Path

variable {c : ℝ≥0 → ℝ≥0∞} {q : ℝ≥0}

theorem exists_dyT_gt (hm : Monotone c) (hr : ∃ t, (q : ℝ≥0∞) < c t) (n : ℕ) :
    ∃ k, (q : ℝ≥0∞) < c (dyT n k) := by
  obtain ⟨t, ht⟩ := hr
  exact ⟨⌈2 ^ n * t⌉₊, ht.trans_le (hm (le_dyT_iff.2 le_rfl))⟩

theorem lt_firstIdx (hm : Monotone c) (hr : ∃ t, (q : ℝ≥0∞) < c t) (n : ℕ) :
    (q : ℝ≥0∞) < c (dyT n (firstIdx c q n)) :=
  Nat.sInf_mem (s := {k | (q : ℝ≥0∞) < c (dyT n k)}) (exists_dyT_gt hm hr n)

/-- Along the first dyadic times after the clock exceeds `q`, the clock tends to `q`. -/
theorem tendsto_firstIdx (hc : Continuous c) (hm : Monotone c) (h0 : c 0 = 0)
    (hr : ∃ t, (q : ℝ≥0∞) < c t) :
    Tendsto (fun n => c (dyT n (firstIdx c q n))) atTop (𝓝 q) := by
  obtain ⟨t₁, ht₁⟩ := hr
  set S : Set ℝ≥0 := {t | c t ≤ q}
  have hne : S.Nonempty := ⟨0, by simp [S, h0]⟩
  have hbd : BddAbove S := ⟨t₁, fun t ht => le_of_not_gt fun h => absurd (hm h.le) (not_le.2 (ht.trans_lt ht₁))⟩
  have hcl : IsClosed S := isClosed_le hc continuous_const
  set σ := sSup S
  have hσ : c σ ≤ q := hcl.csSup_mem hne hbd
  have hlow : ∀ n, σ ≤ dyT n (firstIdx c q n) := fun n => le_of_not_gt fun h =>
    absurd ((hm h.le).trans hσ) (not_le.2 (lt_firstIdx hm ⟨t₁, ht₁⟩ n))
  have hup : ∀ n, dyT n (firstIdx c q n) ≤ σ + 1 / 2 ^ n := fun n => by
    rcases Nat.eq_zero_or_pos (firstIdx c q n) with h | h
    · rw [h]; simp [dyT]
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      have hjS : dyT n j ∈ S := by
        by_contra hn
        have : firstIdx c q n ≤ j :=
          Nat.sInf_le (show (q : ℝ≥0∞) < c (dyT n j) from not_le.1 hn)
        omega
      rw [hj]
      calc dyT n (j + 1) = dyT n j + 1 / 2 ^ n := by simp [dyT, add_div]
        _ ≤ _ := by gcongr; exact le_csSup hbd hjS
  have hlim : Tendsto (fun n => dyT n (firstIdx c q n)) atTop (𝓝 σ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlow hup
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ≥0) / 2 ^ n) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0)) zero_le
        (NNReal.half_lt_self one_ne_zero)
      simpa [one_div, inv_pow] using this
    simpa using tendsto_const_nhds.add h2
  have h1 := (hc.tendsto σ).comp hlim
  have h2 : (q : ℝ≥0∞) ≤ c σ := ge_of_tendsto' h1 fun n => (lt_firstIdx hm ⟨t₁, ht₁⟩ n).le
  rwa [le_antisymm hσ h2] at h1

end Path

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {nL nR : ℕ} {κ : ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {Cl : ℝ≥0 → Ω → ℝ≥0∞}

/-- The safe event of the physical line `t` for a compact set `C`. -/
def lineOK (Cl : ℝ≥0 → Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (C : Set ℂ) (t : ℝ≥0) : Set Ω :=
  {ω | Cl t ω < ζ ω ∧ Disjoint C (fwdHull (fun s : ℝ => W s.toNNReal ω) (Cl t ω).toNNReal)}

/-- The piece of `D` on which `k` is the first level-`n` index past `q`, inside the safe event. -/
def piece (Cl : ℝ≥0 → Ω → ℝ≥0∞) (q : ℝ≥0) (D : Set Ω) (S : ℝ≥0 → Set Ω) (n k : ℕ) : Set Ω :=
  (D ∩ {ω | (q : ℝ≥0∞) < Cl (dyT n k) ω}) ∩ (⋂ j : Fin k, {ω | (q : ℝ≥0∞) < Cl (dyT n j) ω}ᶜ) ∩
    S (dyT n k)

omit mΩ in
theorem firstIdx_of_mem_piece {q : ℝ≥0} {D : Set Ω} {S : ℝ≥0 → Set Ω} {n k : ℕ} {ω : Ω}
    (h : ω ∈ piece Cl q D S n k) : firstIdx (fun t => Cl t ω) q n = k := by
  obtain ⟨⟨⟨-, h1⟩, h2⟩, -⟩ := h
  refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨k, h1⟩ fun j hj => not_lt.1 fun hjk => ?_)
  exact mem_iInter.1 h2 ⟨j, hjk⟩ hj

/-- **The law at capacity times from the laws on dyadic physical lines.** -/
theorem hasSafeLaw_of_dyadic [IsProbabilityMeasure P] {𝓖 𝓗 : Filtration ℝ≥0 mΩ}
    {X : Ω → DistOn upperHalfPlaneOpens} (hX : ∀ ψ : TestOn upperHalfPlaneOpens, Measurable fun ω => X ω ψ)
    (hreg : ∀ᵐ ω ∂P, Continuous (fun t => Cl t ω) ∧ Monotone (fun t => Cl t ω) ∧ Cl 0 ω = 0 ∧
      (∀ q : ℝ≥0, (q : ℝ≥0∞) < ζ ω → ∃ t, (q : ℝ≥0∞) < Cl t ω) ∧ IsForceReg W VL VR ζ ω)
    (h𝓗 : ∀ q D, MeasurableSet[𝓗 q] D → ∀ t, MeasurableSet[𝓖 t] (D ∩ {ω | (q : ℝ≥0∞) < Cl t ω}))
    (hS : ∀ (ψ : TestOn upperHalfPlaneOpens) t, MeasurableSet[𝓖 t] (lineOK Cl W ζ (tsupport ψ) t))
    (hline : ∀ (ψ : TestOn upperHalfPlaneOpens) (n k : ℕ), ∃ Φ : Ω → ℂ, AEStronglyMeasurable Φ P ∧
      (∀ A, MeasurableSet[𝓖 (dyT n k)] A →
        ∫ ω in A, Complex.exp (Complex.I * (X ω ψ : ℂ)) ∂P = ∫ ω in A, Φ ω ∂P) ∧
      ∀ᵐ ω ∂P, ω ∈ lineOK Cl W ζ (tsupport ψ) (dyT n k) →
        Φ ω = cfAt κ W (bheProc κ ρL ρR W VL VR) ψ 1 (fun ω => (Cl (dyT n k) ω).toNNReal) ω) :
    HasSafeLaw κ ρL ρR P 𝓗 univ ζ W VL VR X := by
  intro ψ q D hD hDs
  set f : Ω → ℂ := fun ω => Complex.exp (Complex.I * (X ω ψ : ℂ)) with hf
  have hfm : Measurable f :=
    (by fun_prop : Measurable fun x : ℝ => Complex.exp (Complex.I * x)).comp (hX ψ)
  have hfn : ∀ ω, ‖f ω‖ ≤ 1 := fun ω => by
    simp only [hf, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, Real.exp_zero, le_refl]
  have hfi : Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable 1 (Eventually.of_forall hfn)
  set u := bheProc κ ρL ρR W VL VR
  set S : ℝ≥0 → Set Ω := lineOK Cl W ζ (tsupport ψ)
  set E : ℕ → ℕ → Set Ω := piece Cl q D S
  set T : ℕ → Ω → ℝ≥0 := fun n ω => (Cl (dyT n (firstIdx (fun t => Cl t ω) q n)) ω).toNNReal
  set g : ℕ → Ω → ℂ := fun n => cfAt κ W u ψ 1 (T n)
  have hDm : MeasurableSet D := 𝓗.le q _ hD
  have hQm : ∀ t, MeasurableSet[𝓖 t] {ω | (q : ℝ≥0∞) < Cl t ω} := fun t => by
    have := h𝓗 q univ MeasurableSet.univ t
    rwa [univ_inter] at this
  have hEm : ∀ n k, MeasurableSet[𝓖 (dyT n k)] (E n k) := fun n k => by
    refine MeasurableSet.inter (MeasurableSet.inter (h𝓗 q D hD (dyT n k)) ?_) (hS ψ (dyT n k))
    exact MeasurableSet.iInter fun j => (𝓖.mono (dyT_mono n j.2.le) _ (hQm (dyT n j))).compl
  have hEm' : ∀ n k, MeasurableSet (E n k) := fun n k => 𝓖.le _ _ (hEm n k)
  have hdisj : ∀ n, Pairwise (Function.onFun Disjoint (E n)) := fun n i j hij => by
    refine Set.disjoint_left.2 fun ω h1 h2 => hij ?_
    rw [← firstIdx_of_mem_piece h1, firstIdx_of_mem_piece h2]
  have hES : ∀ n k, E n k ⊆ S (dyT n k) := fun n k ω h => h.2
  have hED : ∀ n k, E n k ⊆ D := fun n k ω h => h.1.1.1
  have hgE : ∀ n k, ∀ ω ∈ E n k, g n ω = cfAt κ W u ψ 1 (fun ω => (Cl (dyT n k) ω).toNNReal) ω := by
    intro n k ω hω
    have h1 : T n ω = (Cl (dyT n k) ω).toNNReal := by
      change (Cl (dyT n (firstIdx (fun t => Cl t ω) q n)) ω).toNNReal = _
      rw [firstIdx_of_mem_piece hω]
    simp only [g, cfAt, h1]
  have hgb : ∀ᵐ ω ∂P, ∀ n k, ω ∈ E n k → ‖g n ω‖ ≤ 1 := by
    filter_upwards [hreg] with ω hω n k hωE
    rw [hgE n k ω hωE]
    have hs : ω ∈ S (dyT n k) := hES n k hωE
    refine norm_cfAt_le_one_of_isForceReg (r := fun ω => (Cl (dyT n k) ω).toNNReal) u ψ hω.2.2.2.2 ?_ hs.2
    rw [ENNReal.coe_toNNReal (hs.1.trans_le le_top).ne]
    exact hs.1
  -- the identity on each piece
  choose Φ hΦm hΦi hΦe using hline ψ
  have hae : ∀ n k, g n =ᵐ[P.restrict (E n k)] Φ n k := fun n k => by
    refine (ae_restrict_iff' (hEm' n k)).2 ?_
    filter_upwards [hΦe n k] with ω hω hωE
    rw [hgE n k ω hωE]
    exact (hω (hES n k hωE)).symm
  have hpiece : ∀ n k, ∫ ω in E n k, f ω ∂P = ∫ ω in E n k, g n ω ∂P := fun n k => by
    rw [integral_congr_ae (hae n k)]
    exact hΦi n k _ (hEm n k)
  have hUm : ∀ n, MeasurableSet (⋃ k, E n k) := fun n => MeasurableSet.iUnion (hEm' n)
  have hgm : ∀ n, AEStronglyMeasurable (g n) (P.restrict (⋃ k, E n k)) := fun n => by
    refine aestronglyMeasurable_iUnion_iff.2 fun k => ?_
    exact ((hΦm n k).mono_measure Measure.restrict_le_self).congr (hae n k).symm
  have hgi : ∀ n, IntegrableOn (g n) (⋃ k, E n k) P := fun n => by
    refine Integrable.of_bound (hgm n) 1 ?_
    refine (ae_restrict_iff' (hUm n)).2 ?_
    filter_upwards [hgb] with ω hω hωU
    obtain ⟨k, hk⟩ := mem_iUnion.1 hωU
    exact hω n k hk
  have hsum : ∀ n, ∫ ω in ⋃ k, E n k, f ω ∂P = ∫ ω in ⋃ k, E n k, g n ω ∂P := fun n => by
    rw [integral_iUnion (hEm' n) (hdisj n) hfi.integrableOn, integral_iUnion (hEm' n) (hdisj n) (hgi n)]
    exact tsum_congr fun k => hpiece n k
  -- the limits
  have hgood : ∀ᵐ ω ∂P, ω ∈ D → (∀ᶠ n in atTop, ω ∈ ⋃ k, E n k) ∧
      Tendsto (fun n => g n ω) atTop (𝓝 (cfAt κ W u ψ 1 (fun _ => q) ω)) := by
    filter_upwards [hreg, hDs] with ω hω hω' hωD
    obtain ⟨hc, hm, h0, hr, hp⟩ := hω
    have hav := (hω' hωD).2
    have hr' := hr q hav.1
    have ht := tendsto_firstIdx hc hm h0 hr'
    have hT : Tendsto (fun n => T n ω) atTop (𝓝 q) := by
      have := (ENNReal.tendsto_toNNReal (ENNReal.coe_ne_top (r := q))).comp ht
      rw [ENNReal.toNNReal_coe] at this
      exact this
    obtain ⟨h1, h2⟩ := tendsto_cfAt_of_isForceReg
      (isBoundedHarmonicExtension_bheProc (κ := κ) (ρL := ρL) (ρR := ρR)) ψ hp hav.1 hav.2 hT
    refine ⟨?_, ?_⟩
    · have hfin : ∀ᶠ n in atTop, Cl (dyT n (firstIdx (fun t => Cl t ω) q n)) ω < ⊤ :=
        ht.eventually_lt_const ENNReal.coe_lt_top
      filter_upwards [h1, hfin] with n hn hf
      refine mem_iUnion.2 ⟨firstIdx (fun t => Cl t ω) q n, ⟨⟨hωD, lt_firstIdx hm hr' n⟩, ?_⟩, ?_, hn.2⟩
      · refine mem_iInter.2 fun j hj => ?_
        exact absurd (Nat.sInf_le hj) (not_le.2 j.2)
      · have := hn.1
        rwa [ENNReal.coe_toNNReal hf.ne] at this
    · exact h2
  have hlim : ∀ (a : ℕ → Ω → ℂ) (b : Ω → ℂ),
      (∀ n, AEStronglyMeasurable (a n) (P.restrict (⋃ k, E n k))) →
      (∀ᵐ ω ∂P, ∀ n k, ω ∈ E n k → ‖a n ω‖ ≤ 1) →
      (∀ᵐ ω ∂P, ω ∈ D → Tendsto (fun n => a n ω) atTop (𝓝 (b ω))) →
      Tendsto (fun n => ∫ ω in ⋃ k, E n k, a n ω ∂P) atTop (𝓝 (∫ ω in D, b ω ∂P)) := by
    intro a b ham hab hl
    simp only [← integral_indicator (hUm _)]
    rw [← integral_indicator hDm]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (aestronglyMeasurable_indicator_iff (hUm n)).2 (ham n)) (integrable_const 1)
      (fun n => ?_) ?_
    · filter_upwards [hab] with ω hω
      by_cases hωU : ω ∈ ⋃ k, E n k
      · rw [indicator_of_mem hωU]
        obtain ⟨k, hk⟩ := mem_iUnion.1 hωU
        exact hω n k hk
      · rw [indicator_of_notMem hωU, norm_zero]; exact zero_le_one
    · filter_upwards [hgood, hl] with ω h1 h2
      by_cases hωD : ω ∈ D
      · rw [indicator_of_mem hωD]
        refine (h2 hωD).congr' ?_
        filter_upwards [(h1 hωD).1] with n hn
        rw [indicator_of_mem hn]
      · rw [indicator_of_notMem hωD]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [indicator_of_notMem fun h => hωD ?_]
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact hED n k hk
  have hTf := hlim (fun _ => f) f (fun n => hfm.aestronglyMeasurable)
    (Eventually.of_forall fun ω _ _ _ => hfn ω) (Eventually.of_forall fun ω _ => tendsto_const_nhds)
  have hTg := hlim g _ hgm hgb (hgood.mono fun ω h hD => (h hD).2)
  exact tendsto_nhds_unique (hTf.congr fun n => hsum n) hTg

end IGBlueprint.Lib.ExtYu
