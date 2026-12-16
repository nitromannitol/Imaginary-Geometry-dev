import IGBlueprint.Lib.ChartItoA
import InteractingSLE.Spec.Ito.Localize
import QuantumZipper.Proofs.ItoLite.OptionalStopping

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # Itô's formula for the chart observable

An abstract form: a Brownian motion `Bt`, a chart state `Λ = (Θ, A, K, U)` with density `lam`
on a time-`0` event `G` up to a stopping time `S`, along which the generator of `chartΦ`
vanishes and `Θ - √q Bt` stays in `[ε₁, 2π - ε₁]`. With the state frozen at `(π, 0, 0, 0)` off
`G` (`stateG`) and the localizing times `sig n` (`S`, the level `n` of `|Λ|`, `|Bt|` and of a
running integral `I` bounding the density), `chartΦ(Λ, Bt)` stopped at `sig n` is a martingale
(`martingale_chartΦ_stopped`). -/

namespace IGBlueprint.Lib.ChartIto

open IGBlueprint.Lib.ChartGen InteractingSLE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ}

/-- Stopped values of a continuous adapted process are adapted. -/
theorem measurable_stopped {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : ℝ≥0 → Ω → E} (hX : ∀ t, Measurable[𝓗 t] (X t))
    (hc : ∀ ω, Continuous (X · ω)) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓗 fun ω => (σ ω : WithTop ℝ≥0)) (t : ℝ≥0) :
    Measurable[𝓗 t] fun ω => X (min t (σ ω)) ω := by
  have hp : IsStronglyProgressive 𝓗 X :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hX t).stronglyMeasurable) hc
  have h := (hp.stronglyAdapted_stoppedProcess hσ t).measurable
  convert h using 1
  funext ω
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]

/-- Before the hitting time of `[0, ∞)`, a continuous path starting at or below `0` stays at or
below `0`. -/
theorem le_zero_of_le_hitting {f : ℝ≥0 → Ω → ℝ} {ω : Ω} (hf : Continuous (f · ω)) (h0 : f 0 ω ≤ 0)
    {N t : ℝ≥0} (ht : t ≤ hittingBtwn f (Ici 0) 0 N ω) : f t ω ≤ 0 := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · have := notMem_of_lt_hittingBtwn hlt (bot_le : (0 : ℝ≥0) ≤ t)
    simp only [mem_Ici, not_le] at this
    exact this.le
  · rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with h0t | hpos
    · rw [← h0t]; exact h0
    · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      refine le_of_tendsto ((hf.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s < hittingBtwn f (Ici 0) 0 N ω := heq ▸ hs
      have := notMem_of_lt_hittingBtwn hs' (bot_le : (0 : ℝ≥0) ≤ s)
      simp only [mem_Ici, not_le] at this
      exact this.le

open scoped Classical

variable (q : ℝ) (Θ A K U Bt I : ℝ≥0 → Ω → ℝ) (G : Set Ω) (S : Ω → ℝ≥0)

/-- The localizing level process: the size of the state, the Brownian motion and `I`, minus `n`
(on `G`; `-1` off `G`). -/
def phi (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then
    max (max (max |Θ t ω| |A t ω|) (max |K t ω| |U t ω|)) (max |Bt t ω| (I t ω)) - n
  else -1

/-- The localizing times. -/
def sig (n : ℕ) (ω : Ω) : ℝ≥0 :=
  if ω ∈ G then min (S ω) (hittingBtwn (phi Θ A K U Bt I G n) (Ici 0) 0 n ω) else 0

/-- The state, frozen at `(π, 0, 0, 0)` off `G`. -/
def stateG (t : ℝ≥0) (ω : Ω) : St :=
  if ω ∈ G then (Θ t ω, A t ω, K t ω, U t ω) else (π, 0, 0, 0)

/-- The compact set of the localization. -/
def Kc (ε₁ : ℝ) (n : ℕ) : Set (St × ℝ) :=
  {p | |p.1.1| ≤ n + 4 ∧ |p.1.2.1| ≤ n + 4 ∧ |p.1.2.2.1| ≤ n + 4 ∧ |p.1.2.2.2| ≤ n + 4 ∧
    |p.2| ≤ n + 4 ∧ p.1.1 - Real.sqrt q * p.2 ∈ Icc ε₁ (2 * π - ε₁)}

variable {q Θ A K U Bt I G S}

theorem isCompact_Kc (ε₁ : ℝ) (n : ℕ) : IsCompact (Kc q ε₁ n) := by
  have hcl : IsClosed (Kc q ε₁ n) := by
    have c1 : IsClosed {p : St × ℝ | |p.1.1| ≤ n + 4} := isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {p : St × ℝ | |p.1.2.1| ≤ n + 4} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c3 : IsClosed {p : St × ℝ | |p.1.2.2.1| ≤ n + 4} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c4 : IsClosed {p : St × ℝ | |p.1.2.2.2| ≤ n + 4} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c5 : IsClosed {p : St × ℝ | |p.2| ≤ n + 4} := isClosed_le (by fun_prop) (by fun_prop)
    have c6 : IsClosed {p : St × ℝ | p.1.1 - Real.sqrt q * p.2 ∈ Icc ε₁ (2 * π - ε₁)} :=
      isClosed_Icc.preimage (by fun_prop)
    exact c1.inter (c2.inter (c3.inter (c4.inter (c5.inter c6))))
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (Metric.isBounded_closedBall (x := (0 : St × ℝ)) (r := n + 4)).subset fun p hp => ?_
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hp
  have hn : (0 : ℝ) ≤ n + 4 := by positivity
  rw [Metric.mem_closedBall, dist_zero_right]
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_,
    norm_prod_le_iff.2 ⟨?_, ?_⟩⟩⟩, ?_⟩ <;> rwa [Real.norm_eq_abs]

theorem Kc_subset (ε₁ : ℝ) (hε₁ : 0 < ε₁) (n : ℕ) : Kc q ε₁ n ⊆ region q := fun p hp => by
  have h := hp.2.2.2.2.2
  have h1 : 0 < (p.1.1 - Real.sqrt q * p.2) / 2 := by linarith [h.1]
  have h2 : (p.1.1 - Real.sqrt q * p.2) / 2 < π := by linarith [h.2]
  exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'

theorem continuous_phi (hΘc : ∀ ω ∈ G, Continuous (Θ · ω)) (hAc : ∀ ω ∈ G, Continuous (A · ω))
    (hKc : ∀ ω ∈ G, Continuous (K · ω)) (hUc : ∀ ω ∈ G, Continuous (U · ω))
    (hBc : ∀ ω, Continuous (Bt · ω)) (hIc : ∀ ω ∈ G, Continuous (I · ω)) (n : ℕ) (ω : Ω) :
    Continuous (phi Θ A K U Bt I G n · ω) := by
  by_cases h : ω ∈ G
  · simp only [phi, if_pos h]
    exact ((((hΘc ω h).abs.max (hAc ω h).abs).max ((hKc ω h).abs.max (hUc ω h).abs)).max
      ((hBc ω).abs.max (hIc ω h))).sub continuous_const
  · simp only [phi, if_neg h]
    exact continuous_const

theorem measurable_abs' {m : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Measurable[m] f) :
    Measurable[m] fun ω => |f ω| :=
  continuous_abs.measurable.comp hf

theorem measurable_phi (hG : MeasurableSet[𝓗 0] G) (hΘm : ∀ t, Measurable[𝓗 t] (Θ t))
    (hAm : ∀ t, Measurable[𝓗 t] (A t)) (hKm : ∀ t, Measurable[𝓗 t] (K t))
    (hUm : ∀ t, Measurable[𝓗 t] (U t)) (hBm : ∀ t, Measurable[𝓗 t] (Bt t))
    (hIm : ∀ t, Measurable[𝓗 t] (I t)) (n : ℕ) (t : ℝ≥0) :
    Measurable[𝓗 t] (phi Θ A K U Bt I G n t) := by
  have hGt : MeasurableSet[𝓗 t] G := 𝓗.mono (bot_le : (0 : ℝ≥0) ≤ t) _ hG
  refine Measurable.ite hGt ?_ measurable_const
  exact (((((measurable_abs' (hΘm t)).max (measurable_abs' (hAm t))).max
    ((measurable_abs' (hKm t)).max (measurable_abs' (hUm t)))).max
      ((measurable_abs' (hBm t)).max (hIm t))).sub measurable_const)

theorem isStoppingTime_sig (hG : MeasurableSet[𝓗 0] G)
    (hS : IsStoppingTime 𝓗 fun ω => (S ω : WithTop ℝ≥0)) (n : ℕ)
    (hm : ∀ t, Measurable[𝓗 t] (phi Θ A K U Bt I G n t))
    (hc : ∀ ω, Continuous (phi Θ A K U Bt I G n · ω)) :
    IsStoppingTime 𝓗 fun ω => (sig Θ A K U Bt I G S n ω : WithTop ℝ≥0) := by
  have hH := QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed (𝓕 := 𝓗)
    (U := phi Θ A K U Bt I G n) hm hc (isClosed_Ici (a := (0 : ℝ))) (n : ℝ≥0)
  intro t
  have hGt : MeasurableSet[𝓗 t] G := 𝓗.mono (bot_le : (0 : ℝ≥0) ≤ t) _ hG
  have e : {ω | (sig Θ A K U Bt I G S n ω : WithTop ℝ≥0) ≤ t} =
      (G ∩ ({ω | (S ω : WithTop ℝ≥0) ≤ t} ∪
        {ω | ((hittingBtwn (phi Θ A K U Bt I G n) (Ici 0) 0 (n : ℝ≥0) ω : ℝ≥0) : WithTop ℝ≥0) ≤
          t})) ∪ Gᶜ := by
    ext ω
    by_cases h : ω ∈ G
    · simp only [sig, h, if_true, mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff,
        not_true, or_false, true_and, WithTop.coe_le_coe, NNReal.coe_le_coe]
      exact min_le_iff
    · simp only [sig, h, if_false, mem_setOf_eq, mem_union, mem_compl_iff, not_false_eq_true,
        or_true, mem_inter_iff, false_and, iff_true]
      exact WithTop.coe_le_coe.2 bot_le
  rw [e]
  exact (hGt.inter ((hS t).union (hH t))).union hGt.compl

theorem phi_bounds {n : ℕ} {t : ℝ≥0} {ω : Ω} (h : ω ∈ G) (hp : phi Θ A K U Bt I G n t ω ≤ 0) :
    |Θ t ω| ≤ n ∧ |A t ω| ≤ n ∧ |K t ω| ≤ n ∧ |U t ω| ≤ n ∧ |Bt t ω| ≤ n ∧ I t ω ≤ n := by
  simp only [phi, if_pos h, sub_nonpos, max_le_iff] at hp
  obtain ⟨⟨⟨a, b⟩, c, d⟩, e, f⟩ := hp
  exact ⟨a, b, c, d, e, f⟩

/-- **Itô's formula for the chart observable, stopped at `sig n`.** -/
theorem martingale_chartΦ_stopped {P : Measure Ω} (ν : ℝ) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hε₁π : ε₁ ≤ π) (hB : IsFilteredBrownianReal 𝓗 Bt P) (hBc : ∀ ω, Continuous (Bt · ω))
    (hB0 : ∀ ω, Bt 0 ω = 0) (hG : MeasurableSet[𝓗 0] G)
    (hΘm : ∀ t, Measurable[𝓗 t] (Θ t)) (hAm : ∀ t, Measurable[𝓗 t] (A t))
    (hKm : ∀ t, Measurable[𝓗 t] (K t)) (hUm : ∀ t, Measurable[𝓗 t] (U t))
    (hIm : ∀ t, Measurable[𝓗 t] (I t))
    (hΘc : ∀ ω ∈ G, Continuous (Θ · ω)) (hAc : ∀ ω ∈ G, Continuous (A · ω))
    (hKc : ∀ ω ∈ G, Continuous (K · ω)) (hUc : ∀ ω ∈ G, Continuous (U · ω))
    (hIc : ∀ ω ∈ G, Continuous (I · ω))
    (hS : IsStoppingTime 𝓗 fun ω => (S ω : WithTop ℝ≥0)) {lam : ℝ → Ω → St}
    (hli : ∀ ω ∈ G, ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (lam · ω) volume 0 t)
    (hΛ : ∀ ω ∈ G, ∀ t : ℝ≥0, t ≤ S ω → ((Θ t ω, A t ω, K t ω, U t ω) : St) =
      (Θ 0 ω, A 0 ω, K 0 ω, U 0 ω) + ∫ s in (0 : ℝ)..t, lam s ω)
    (hI : ∀ ω ∈ G, ∀ t : ℝ≥0, t ≤ S ω → I t ω = ∫ s in (0 : ℝ)..t, ‖lam s ω‖)
    (hgen : ∀ ω ∈ G, ∀ s : ℝ, 0 ≤ s → s ≤ S ω →
      Ito.itoGen (chartΦ q ν) ((Θ s.toNNReal ω, A s.toNNReal ω, K s.toNNReal ω, U s.toNNReal ω),
        Bt s.toNNReal ω) (lam s ω) = 0)
    (hcl : ∀ ω ∈ G, ∀ t : ℝ≥0, t ≤ S ω → Θ t ω - Real.sqrt q * Bt t ω ∈ Icc ε₁ (2 * π - ε₁))
    (n : ℕ) (h0 : ∀ ω ∈ G, phi Θ A K U Bt I G n 0 ω ≤ 0) :
    Martingale (fun t ω => chartΦ q ν (stateG Θ A K U G (min t (sig Θ A K U Bt I G S n ω)) ω,
      Bt (min t (sig Θ A K U Bt I G S n ω)) ω)) 𝓗 P := by
  have hpc := continuous_phi hΘc hAc hKc hUc hBc hIc n
  have hσ := isStoppingTime_sig hG hS n
    (measurable_phi hG hΘm hAm hKm hUm (fun t => (hB.2.1 t)) hIm n) hpc
  set σ := sig Θ A K U Bt I G S n with hσdef
  have hσH : ∀ ω ∈ G, σ ω ≤ hittingBtwn (phi Θ A K U Bt I G n) (Ici 0) 0 (n : ℝ≥0) ω :=
    fun ω h => by simp only [hσdef, sig, if_pos h]; exact min_le_right _ _
  have hσS : ∀ ω ∈ G, σ ω ≤ S ω := fun ω h => by
    simp only [hσdef, sig, if_pos h]; exact min_le_left _ _
  have hσ0 : ∀ ω, ω ∉ G → σ ω = 0 := fun ω h => by simp only [hσdef, sig, if_neg h]
  have hphi : ∀ ω ∈ G, ∀ t : ℝ≥0, t ≤ σ ω → phi Θ A K U Bt I G n t ω ≤ 0 := fun ω h t ht =>
    le_zero_of_le_hitting (hpc ω) (h0 ω h) (ht.trans (hσH ω h))
  set lamG : ℝ → Ω → St := fun s ω => if ω ∈ G then lam s ω else 0 with hlamG
  have hstm : ∀ t, Measurable[𝓗 t] (stateG Θ A K U G t) := fun t =>
    Measurable.ite (𝓗.mono (bot_le : (0 : ℝ≥0) ≤ t) _ hG)
      ((hΘm t).prodMk ((hAm t).prodMk ((hKm t).prodMk (hUm t)))) measurable_const
  have hstc : ∀ ω, Continuous (stateG Θ A K U G · ω) := fun ω => by
    by_cases h : ω ∈ G
    · simp only [stateG, if_pos h]
      exact (hΘc ω h).prodMk ((hAc ω h).prodMk ((hKc ω h).prodMk (hUc ω h)))
    · simp only [stateG, if_neg h]
      exact continuous_const
  have h := Ito.martingale_itoLocalized (E := St) hB hBc (isOpen_region q)
    (contDiffOn_chartΦ q ν) (isCompact_Kc (q := q) ε₁ n) (Kc_subset ε₁ hε₁ n) hσ
    (Λ := stateG Θ A K U G) (lam := lamG) (Kb := n)
    (fun t => measurable_stopped hstm hstc hσ t) ?_ ?_ ?_ ?_
  rotate_left
  · intro ω
    by_cases h : ω ∈ G
    · simp only [hlamG, if_pos h]
      exact hli ω h _ (σ ω).coe_nonneg
    · simp only [hlamG, if_neg h]
      exact intervalIntegrable_const
  · intro ω t ht
    by_cases h : ω ∈ G
    · simp only [stateG, hlamG, if_pos h]
      exact hΛ ω h t (ht.trans (hσS ω h))
    · simp [stateG, hlamG, h]
  · intro ω
    by_cases h : ω ∈ G
    · simp only [hlamG, if_pos h]
      rw [← hI ω h _ (hσS ω h)]
      exact (phi_bounds h (hphi ω h (σ ω) le_rfl)).2.2.2.2.2
    · simp [hlamG, h]
  · intro ω t ht
    by_cases h : ω ∈ G
    · obtain ⟨a, b, c, d, e, -⟩ := phi_bounds h (hphi ω h t ht)
      have hc := hcl ω h t (ht.trans (hσS ω h))
      simp only [stateG, if_pos h, Kc, mem_setOf_eq]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, hc⟩
    · have ht0 : t = 0 := le_antisymm (ht.trans (hσ0 ω h).le) bot_le
      subst ht0
      simp only [stateG, if_neg h, Kc, mem_setOf_eq, hB0, mul_zero, sub_zero, abs_zero]
      have hπ : |π| ≤ (n : ℝ) + 4 := by
        rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_lt_four, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      refine ⟨hπ, by positivity, by positivity, by positivity, by positivity, ?_, ?_⟩ <;>
        linarith [Real.pi_pos]
  have hz : ∀ t ω, ∫ s in (0 : ℝ)..(min t (σ ω) : ℝ≥0),
      Ito.itoGen (chartΦ q ν) (stateG Θ A K U G s.toNNReal ω, Bt s.toNNReal ω) (lamG s ω) = 0 := by
    intro t ω
    by_cases h : ω ∈ G
    · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans
        (by simp)
      rw [uIcc_of_le (min t (σ ω)).coe_nonneg] at hs
      have hsS : s ≤ S ω := hs.2.trans (NNReal.coe_le_coe.2 ((min_le_right _ _).trans (hσS ω h)))
      simp only [stateG, hlamG, if_pos h]
      exact hgen ω h s hs.1 hsS
    · have : min t (σ ω) = 0 := by rw [hσ0 ω h]; exact min_eq_right bot_le
      rw [this]
      simp
  convert h using 1
  funext t ω
  rw [hz t ω, sub_zero]

end IGBlueprint.Lib.ChartIto
