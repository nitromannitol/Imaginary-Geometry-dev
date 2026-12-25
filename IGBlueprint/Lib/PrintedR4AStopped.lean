import IGBlueprint.Lib.PrintedR4APatch
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# The weighted laws as laws of continuous stopped paths

The law on path space obtained by weighting up to a sequence of stopping times is rewritten so
that for each horizon the stopped path is a measurable continuous path, whose law is that of the
stopped path under the weighted measure.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology InteractingSLE InteractingSLE.StoppedPath
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

variable {E : Type*} [MetricSpace E]

/-- The dyadic time of level `j` strictly below a positive time. -/
def dyStrict (j : ℕ) (s : ℝ≥0) : ℕ × ℕ := (j, ⌈s * 2 ^ j⌉₊ - 1)

theorem dyStrict_lt (j : ℕ) {s : ℝ≥0} (hs : 0 < s) : dyTime (dyStrict j s) < s := by
  have h2 : (0 : ℝ≥0) < 2 ^ j := pow_pos two_pos j
  have ha : 0 < s * 2 ^ j := mul_pos hs h2
  have h1 : 1 ≤ ⌈s * 2 ^ j⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ha).ne'
  rw [dyTime, dyStrict, div_lt_iff₀ h2]
  have h3 := Nat.ceil_lt_add_one (R := ℝ≥0) (a := s * 2 ^ j) zero_le
  have h4 : ((⌈s * 2 ^ j⌉₊ - 1 : ℕ) : ℝ≥0) + 1 = (⌈s * 2 ^ j⌉₊ : ℝ≥0) := by
    exact_mod_cast Nat.sub_add_cancel h1
  rw [← h4] at h3
  exact lt_of_add_lt_add_right h3

theorem dyStrict_zero (j : ℕ) : dyTime (dyStrict j 0) = 0 := by
  simp [dyTime, dyStrict]

theorem dyStrict_le (j : ℕ) (s : ℝ≥0) : dyTime (dyStrict j s) ≤ s := by
  rcases eq_zero_or_pos s with h | h
  · rw [h, dyStrict_zero]
  · exact (dyStrict_lt j h).le

theorem dyStrict_lt_of_le (j : ℕ) {s c : ℝ≥0} (hs : s ≤ c) (hc : 0 < c) :
    dyTime (dyStrict j s) < c := by
  rcases eq_zero_or_pos s with h | h
  · rw [h, dyStrict_zero]
    exact hc
  · exact (dyStrict_lt j h).trans_le hs

theorem tendsto_dyStrict (s : ℝ≥0) : Tendsto (fun j => dyTime (dyStrict j s)) atTop (𝓝 s) := by
  rw [← NNReal.tendsto_coe]
  have h1 : Tendsto (fun j : ℕ => (s : ℝ) - 1 / 2 ^ j) atTop (𝓝 (s : ℝ)) := by
    have : Tendsto (fun j : ℕ => (1 : ℝ) / 2 ^ j) atTop (𝓝 0) := by
      simp only [one_div, ← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun j => ?_)
    (fun j => by exact_mod_cast dyStrict_le j s)
  have h2 : (0 : ℝ) < 2 ^ j := pow_pos two_pos j
  have h3 : (s : ℝ) * 2 ^ j ≤ (⌈s * 2 ^ j⌉₊ : ℝ) := by
    exact_mod_cast Nat.le_ceil (s * 2 ^ j)
  have h4 : (⌈s * 2 ^ j⌉₊ : ℝ) - 1 ≤ ((⌈s * 2 ^ j⌉₊ - 1 : ℕ) : ℝ) := by
    have : ⌈s * 2 ^ j⌉₊ ≤ (⌈s * 2 ^ j⌉₊ - 1) + 1 := by omega
    have : (⌈s * 2 ^ j⌉₊ : ℝ) ≤ ((⌈s * 2 ^ j⌉₊ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  show (s : ℝ) - 1 / 2 ^ j ≤ (dyTime (dyStrict j s) : ℝ)
  rw [dyTime, dyStrict, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat,
    le_div_iff₀ h2, sub_mul, one_div, inv_mul_cancel₀ h2.ne']
  linarith

/-- The dyadic values are uniformly continuous before the time `c`. -/
def DyUC (c : ℝ≥0) (y : ℕ × ℕ → E) : Prop :=
  ∀ m : ℕ, ∃ k : ℕ, ∀ p q : ℕ × ℕ, dyTime p < c → dyTime q < c →
    dist (dyTime p) (dyTime q) < 1 / ((k : ℝ) + 1) → dist (y p) (y q) ≤ 1 / ((m : ℝ) + 1)

/-- The path read from the dyadic values, stopped at `c`; the value `x₀` if `c = 0`. -/
def dyPath [Nonempty E] (x₀ : E) (c : ℝ≥0) (y : ℕ × ℕ → E) (t : ℝ≥0) : E :=
  if c = 0 then x₀ else limUnder atTop fun j => y (dyStrict j (min t c))

theorem tendsto_dyPath [Nonempty E] [CompleteSpace E] {x₀ : E} {c : ℝ≥0} {y : ℕ × ℕ → E}
    (h : DyUC c y) (hc : 0 < c) (t : ℝ≥0) :
    Tendsto (fun j => y (dyStrict j (min t c))) atTop (𝓝 (dyPath x₀ c y t)) := by
  have hcauchy : CauchySeq fun j => y (dyStrict j (min t c)) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk⟩ := h m
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (tendsto_dyStrict (min t c)).cauchySeq _ hk0
    refine ⟨N, fun i hi j hj => (hk _ _ ?_ ?_ (hN i hi j hj)).trans_lt hm⟩
    · exact dyStrict_lt_of_le i (min_le_right _ _) hc
    · exact dyStrict_lt_of_le j (min_le_right _ _) hc
  rw [dyPath, if_neg hc.ne']
  exact hcauchy.tendsto_limUnder

theorem continuous_dyPath [Nonempty E] [CompleteSpace E] {x₀ : E} {c : ℝ≥0} {y : ℕ × ℕ → E}
    (h : DyUC c y) : Continuous (dyPath x₀ c y) := by
  rcases eq_zero_or_pos c with hc | hc
  · have : dyPath x₀ c y = fun _ => x₀ := funext fun t => if_pos hc
    rw [this]
    exact continuous_const
  refine Metric.continuous_iff.2 fun s ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk⟩ := h m
  have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  refine ⟨_, hk0, fun t ht => lt_of_le_of_lt ?_ hm⟩
  have hmin : dist (min t c) (min s c) < 1 / ((k : ℝ) + 1) := by
    refine lt_of_le_of_lt ?_ ht
    rw [NNReal.dist_eq, NNReal.dist_eq, NNReal.coe_min, NNReal.coe_min]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp
  have hd : Tendsto (fun j => dist (dyTime (dyStrict j (min t c))) (dyTime (dyStrict j (min s c))))
      atTop (𝓝 (dist (min t c) (min s c))) :=
    (tendsto_dyStrict _).dist (tendsto_dyStrict _)
  refine le_of_tendsto ((tendsto_dyPath (x₀ := x₀) h hc t).dist (tendsto_dyPath h hc s)) ?_
  refine (hd.eventually_lt_const hmin).mono fun j hj => hk _ _ ?_ ?_ hj
  · exact dyStrict_lt_of_le j (min_le_right _ _) hc
  · exact dyStrict_lt_of_le j (min_le_right _ _) hc

section Meas

variable [Zero E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- The observations whose dyadic values are uniformly continuous before the horizon `n`. -/
def goodObs (n : ℕ) : Set (PathObs E) :=
  {x | DyUC (x.2 n).toNNReal fun p => x.1 (dyTime p)}

omit [CompleteSpace E] in
theorem measurableSet_goodObs (n : ℕ) : MeasurableSet (goodObs (E := E) n) := by
  have hc : Measurable fun x : PathObs E => (x.2 n).toNNReal :=
    ((measurable_pi_apply n).comp measurable_snd).ennreal_toNNReal
  have hy : ∀ p : ℕ × ℕ, Measurable fun x : PathObs E => x.1 (dyTime p) := fun p =>
    (measurable_pi_apply _).comp measurable_fst
  have e : goodObs (E := E) n = ⋂ m : ℕ, ⋃ k : ℕ, ⋂ p : ℕ × ℕ, ⋂ q : ℕ × ℕ,
      {x | dyTime p < (x.2 n).toNNReal → dyTime q < (x.2 n).toNNReal →
        dist (dyTime p) (dyTime q) < 1 / ((k : ℝ) + 1) →
        dist (x.1 (dyTime p)) (x.1 (dyTime q)) ≤ 1 / ((m : ℝ) + 1)} := by
    ext x
    simp only [goodObs, DyUC, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [e]
  refine .iInter fun m => .iUnion fun k => .iInter fun p => .iInter fun q => ?_
  refine MeasurableSet.imp (measurableSet_lt measurable_const hc) ?_
  refine MeasurableSet.imp (measurableSet_lt measurable_const hc) ?_
  exact MeasurableSet.imp (MeasurableSet.const _)
    (measurableSet_le ((hy p).dist (hy q)) measurable_const)

open Classical in
/-- The continuous stopped path at horizon `n` of an observation. -/
def stopPath [Nonempty E] (x₀ : E) (n : ℕ) (x : PathObs E) : C(ℝ≥0, E) :=
  if h : x ∈ goodObs n then
    ⟨dyPath x₀ (x.2 n).toNNReal fun p => x.1 (dyTime p), continuous_dyPath h⟩
  else .const _ x₀

theorem measurable_stopPath [Nonempty E] (x₀ : E) (n : ℕ) :
    Measurable (stopPath (E := E) x₀ n) := by
  classical
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have hc : Measurable fun x : PathObs E => (x.2 n).toNNReal :=
    ((measurable_pi_apply n).comp measurable_snd).ennreal_toNNReal
  have he : ∀ j, Measurable fun x : PathObs E =>
      x.1 (dyTime (dyStrict j (min t (x.2 n).toNNReal))) := by
    intro j
    have h1 : Measurable fun q : (ℕ × ℕ) × PathObs E => q.2.1 (dyTime q.1) :=
      measurable_from_prod_countable_right fun p => (measurable_pi_apply (dyTime p)).comp measurable_fst
    have h2 : Measurable fun x : PathObs E => dyStrict j (min t (x.2 n).toNNReal) := by
      refine measurable_const.prodMk ?_
      exact (measurable_of_countable fun k : ℕ => k - 1).comp
        (Nat.measurable_ceil.comp ((measurable_const.min hc).mul_const _))
    exact h1.comp (h2.prodMk measurable_id)
  have e : (fun x : PathObs E => stopPath x₀ n x t) = fun x =>
      if x ∈ goodObs n then
        (if (x.2 n).toNNReal = 0 then x₀ else
          limUnder atTop fun j => x.1 (dyTime (dyStrict j (min t (x.2 n).toNNReal))))
      else x₀ := by
    funext x
    by_cases h : x ∈ goodObs n
    · rw [stopPath, dif_pos h, if_pos h]
      rfl
    · rw [stopPath, dif_neg h, if_neg h]
      rfl
  rw [e]
  refine Measurable.ite (measurableSet_goodObs n) ?_ measurable_const
  exact Measurable.ite (hc (measurableSet_singleton 0)) measurable_const
    (measurable_limUnder_atTop he)

/-- On an observation of a path which is continuous up to the horizon, the stopped path is the
path stopped at the horizon. -/
theorem stopPath_observe {Ω : Type*} {X : ℝ≥0 → Ω → E} {σ : ℕ → Ω → ℝ≥0} {n : ℕ}
    {o : Ω} {x₀ : E} (hc : ContinuousOn (fun t => X t o) (Iic (σ n o))) (h0 : X 0 o = x₀) :
    observe X (fun k o => (σ k o : ℝ≥0∞)) n o ∈ goodObs n ∧
      ∀ t, stopPath x₀ n (observe X (fun k o => (σ k o : ℝ≥0∞)) n o) t
        = X (min t (σ n o)) o := by
  set x := observe X (fun k o => (σ k o : ℝ≥0∞)) n o with hx
  have hb : (x.2 n).toNNReal = σ n o := by simp [hx, observe]
  have hv : ∀ p, dyTime p < σ n o → x.1 (dyTime p) = X (dyTime p) o := by
    intro p hp
    exact if_pos (ENNReal.coe_lt_coe.2 hp)
  have hg : x ∈ goodObs n := by
    intro m
    have hu : UniformContinuousOn (fun t => X t o) (Icc 0 (σ n o)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hc.mono Icc_subset_Iic_self)
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu _ hm
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun p q hp hq hpq => ?_⟩
    rw [hb] at hp hq
    show dist (x.1 (dyTime p)) (x.1 (dyTime q)) ≤ _
    rw [hv p hp, hv q hq]
    exact (h _ ⟨zero_le, hp.le⟩ _ ⟨zero_le, hq.le⟩ (hpq.trans hk)).le
  refine ⟨hg, fun t => ?_⟩
  rw [stopPath, dif_pos hg]
  show dyPath x₀ (x.2 n).toNNReal (fun p => x.1 (dyTime p)) t = _
  rcases eq_zero_or_pos (σ n o) with h | h
  · rw [dyPath, if_pos (hb.trans h), h, min_eq_right zero_le, h0]
  have hg' : DyUC (σ n o) fun p => x.1 (dyTime p) := hb ▸ (show DyUC (x.2 n).toNNReal _ from hg)
  rw [hb]
  refine tendsto_nhds_unique (tendsto_dyPath hg' h t) ?_
  have hmem : ∀ j, dyTime (dyStrict j (min t (σ n o))) ∈ Iic (σ n o) := fun j =>
    (dyStrict_lt_of_le j (min_le_right _ _) h).le
  have ht : Tendsto (fun j => X (dyTime (dyStrict j (min t (σ n o)))) o) atTop
      (𝓝 (X (min t (σ n o)) o)) :=
    (hc _ (min_le_right t (σ n o))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_dyStrict _, .of_forall hmem⟩)
  exact ht.congr fun j => (hv _ (dyStrict_lt_of_le j (min_le_right _ _) h)).symm

end Meas

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
  {M : ℝ≥0 → Ω → ℝ} {σ : ℕ → Ω → ℝ≥0}
  [Zero E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {X : ℝ≥0 → Ω → E}

/-- The weighted laws as laws of continuous stopped paths on one probability space. -/
theorem exists_stopped_law [IsProbabilityMeasure P] (hX : ∀ t, Measurable (X t))
    (h0 : ∀ᵐ o ∂P, M 0 o = 1) (hnn : ∀ t o, 0 ≤ M t o) (hσ : ∀ n, IsST 𝓖 (σ n))
    (hmono : ∀ o, Monotone fun n => σ n o) (hO : ∀ n, Opt P 𝓖 M (σ n))
    (had : ∀ n (t : ℝ≥0) (A : Set E), MeasurableSet A →
      MeasurableSet[𝓖 t] {o | t < σ n o ∧ X t o ∈ A})
    {x₀ : E} (hX0 : ∀ᵐ o ∂P, X 0 o = x₀)
    (hcont : ∀ n, ∀ᵐ o ∂P, ContinuousOn (fun t => X t o) (Iic (σ n o))) :
    ∃ (Q : Measure (SkelObs E)) (Z : ℕ → SkelObs E → C(ℝ≥0, E)) (c : ℕ → SkelObs E → ℝ≥0)
      (Y : ℕ → Ω → C(ℝ≥0, E)), IsProbabilityMeasure Q ∧ (∀ n, Measurable (Z n)) ∧
      (∀ n, Measurable (c n)) ∧ (∀ n, Measurable (Y n)) ∧
      (∀ n, ∀ᵐ o ∂P, ∀ t, Y n o t = X (min t (σ n o)) o) ∧
      (∀ n, Q.map (fun y => (Z n y, fun k => c (min k n) y))
        = (doleans P M (σ n)).map (fun o => (Y n o, fun k => σ (min k n) o))) ∧
      ∀ᵐ y ∂Q, Monotone (fun n => c n y) ∧ (∀ n, Z n y 0 = x₀) ∧
        ∀ n m, n ≤ m → ∀ t, Z n y t = Z m y (min t (c n y)) := by
  have : Nonempty E := ⟨x₀⟩
  obtain ⟨Q, hQ, hlaw, hz⟩ := exists_doleans_law (M := M) hX h0 hnn hσ hmono hO had
    (fun n => (hcont n).mono fun o h => h.mono fun t ht => (show t < σ n o from ht).le)
  have hτ : ∀ n, Measurable fun o => (σ n o : ℝ≥0∞) := by
    intro n
    have h1 : Measurable fun o => ((σ n o : ℝ≥0) : WithTop ℝ≥0) :=
      (hσ n).measurable.mono (hσ n).measurableSpace_le le_rfl
    exact (@measurable_coe_nnreal_ennreal).comp ((WithTop.measurable_untopD (0 : ℝ≥0)).comp h1)
  have hσm : ∀ n, Measurable (σ n) := fun n => (hτ n).ennreal_toNNReal
  set ob : ℕ → Ω → PathObs E := fun n => observe X (fun k o => (σ k o : ℝ≥0∞)) n with hob
  set obc : ℕ → SkelObs E → PathObs E := fun n => observe canonX canonT n with hobc
  have hobm : ∀ n, Measurable (ob n) := fun n => measurable_observe (E := E) hX hτ n
  have hobcm : ∀ n, Measurable (obc n) := fun n =>
    measurable_observe (E := E) (fun t => measurable_canonX t) (fun k => measurable_canonT k) n
  set F : ℕ → PathObs E → C(ℝ≥0, E) × (ℕ → ℝ≥0) := fun n x =>
    (stopPath x₀ n x, fun k => (x.2 (min k n)).toNNReal) with hF
  have hFm : ∀ n, Measurable (F n) := fun n =>
    (measurable_stopPath x₀ n).prodMk (measurable_pi_iff.2 fun k =>
      ((measurable_pi_apply _).comp measurable_snd).ennreal_toNNReal)
  set Z : ℕ → SkelObs E → C(ℝ≥0, E) := fun n y => stopPath x₀ n (obc n y) with hZ
  set c : ℕ → SkelObs E → ℝ≥0 := fun n y => (y.2 n).toNNReal with hc
  set Y : ℕ → Ω → C(ℝ≥0, E) := fun n o => stopPath x₀ n (ob n o) with hY
  have hgood : ∀ n, ∀ᵐ o ∂P, ob n o ∈ goodObs n ∧ ∀ t, Y n o t = X (min t (σ n o)) o := by
    intro n
    filter_upwards [hcont n, hX0] with o h h'
    exact stopPath_observe h h'
  -- the time coordinate of an observation
  have htime : ∀ (n k : ℕ) (y : SkelObs E), (obc n y).2 k = min (y.2 k) (y.2 n) := fun _ _ _ => rfl
  have hFc : ∀ n y, y ∈ {y : SkelObs E | Monotone y.2} →
      F n (obc n y) = (Z n y, fun k => c (min k n) y) := by
    intro n y hy
    refine Prod.ext rfl (funext fun k => ?_)
    show ((obc n y).2 (min k n)).toNNReal = (y.2 (min k n)).toNNReal
    rw [htime, min_eq_left (hy (min_le_right k n))]
  have hFo : ∀ n o, F n (ob n o) = (Y n o, fun k => σ (min k n) o) := by
    intro n o
    refine Prod.ext rfl (funext fun k => ?_)
    show (min (σ (min k n) o : ℝ≥0∞) (σ n o)).toNNReal = σ (min k n) o
    rw [min_eq_left (ENNReal.coe_le_coe.2 (hmono o (min_le_right k n))), ENNReal.toNNReal_coe]
  have hmonoQ : ∀ᵐ y ∂Q, y ∈ {y : SkelObs E | Monotone y.2} := hz.mono fun y h => h.1
  have hlawF : ∀ n, Q.map (fun y => F n (obc n y))
      = (doleans P M (σ n)).map (fun o => F n (ob n o)) := by
    intro n
    have h1 := Measure.map_map (μ := Q) (hFm n) (hobcm n)
    have h2 := Measure.map_map (μ := doleans P M (σ n)) (hFm n) (hobm n)
    exact (h1.symm.trans (congrArg (Measure.map (F n)) (hlaw n))).trans h2
  -- properties of the observations which hold under the weighted laws
  have htr : ∀ (n : ℕ) (S : Set (PathObs E)), MeasurableSet S → (∀ᵐ o ∂P, ob n o ∈ S) →
      ∀ᵐ y ∂Q, obc n y ∈ S := by
    intro n S hS h
    have h1 : ∀ᵐ x ∂(doleans P M (σ n)).map (ob n), x ∈ S :=
      (ae_map_iff (hobm n).aemeasurable hS).2 ((doleans_absolutelyContinuous (σ n)).ae_le h)
    have h2 : ∀ᵐ x ∂Q.map (obc n), x ∈ S := by rw [hlaw n]; exact h1
    exact (ae_map_iff (hobcm n).aemeasurable hS).1 h2
  have hQg : ∀ n, ∀ᵐ y ∂Q, obc n y ∈ goodObs n := fun n =>
    htr n _ (measurableSet_goodObs n) ((hgood n).mono fun o h => h.1)
  have hQfin : ∀ n, ∀ᵐ y ∂Q, y.2 n ≠ ⊤ := by
    intro n
    have h := htr n {x | x.2 n ≠ ⊤}
      (((measurable_pi_apply n).comp measurable_snd) (measurableSet_singleton _).compl)
      (.of_forall fun o => by
        show min (σ n o : ℝ≥0∞) (σ n o) ≠ ⊤
        simp)
    refine h.mono fun y hy => ?_
    have : min (y.2 n) (y.2 n) ≠ ⊤ := hy
    rwa [min_self] at this
  have hQ0 : ∀ n, ∀ᵐ y ∂Q, (obc n y).2 n = 0 ∨ (obc n y).1 0 = x₀ := by
    intro n
    have hS : MeasurableSet {x : PathObs E | x.2 n = 0 ∨ x.1 0 = x₀} :=
      (((measurable_pi_apply n).comp measurable_snd) (measurableSet_singleton _)).union
        (((measurable_pi_apply 0).comp measurable_fst) (measurableSet_singleton _))
    refine htr n _ hS (hX0.mono fun o h => ?_)
    rcases eq_zero_or_pos (σ n o) with h' | h'
    · left
      show min (σ n o : ℝ≥0∞) (σ n o) = 0
      simp [h']
    · right
      show (if ((0 : ℝ≥0) : ℝ≥0∞) < (σ n o : ℝ≥0∞) then X 0 o else 0) = x₀
      rw [if_pos (ENNReal.coe_lt_coe.2 h'), h]
  have hcm : ∀ n, Measurable (c n) := fun n =>
    ((measurable_pi_apply n).comp measurable_snd).ennreal_toNNReal
  refine ⟨Q, Z, c, Y, hQ, fun n => (measurable_stopPath x₀ n).comp (hobcm n), hcm,
    fun n => (measurable_stopPath x₀ n).comp (hobm n),
    fun n => (hgood n).mono fun o h => h.2, fun n => ?_, ?_⟩
  · rw [← funext (hFo n), ← hlawF n]
    exact Measure.map_congr (hmonoQ.mono fun y hy => (hFc n y hy).symm)
  · filter_upwards [hmonoQ, ae_all_iff.2 hQg, ae_all_iff.2 hQfin, ae_all_iff.2 hQ0]
      with y hmo hg hfin h00
    have hcmono : Monotone fun n => c n y := fun i j hij =>
      ENNReal.toNNReal_mono (hfin j) (hmo hij)
    have hb : ∀ n, ((obc n y).2 n).toNNReal = c n y := by
      intro n
      rw [htime, min_self]
    have hval : ∀ n p, dyTime p < c n y → (obc n y).1 (dyTime p) = canonX (dyTime p) y := by
      intro n p hp
      refine if_pos ?_
      show (dyTime p : ℝ≥0∞) < y.2 n
      rw [← ENNReal.coe_toNNReal (hfin n)]
      exact ENNReal.coe_lt_coe.2 hp
    have hZ0 : ∀ n, Z n y 0 = x₀ := by
      intro n
      show stopPath x₀ n (obc n y) 0 = x₀
      rw [stopPath, dif_pos (hg n)]
      show dyPath x₀ ((obc n y).2 n).toNNReal (fun p => (obc n y).1 (dyTime p)) 0 = x₀
      rcases eq_zero_or_pos (c n y) with h | h
      · rw [dyPath, if_pos ((hb n).trans h)]
      have hg' : DyUC (c n y) fun p => (obc n y).1 (dyTime p) := hb n ▸ hg n
      rw [hb n]
      refine tendsto_nhds_unique (tendsto_dyPath hg' h 0) ?_
      have h1 : (obc n y).1 0 = x₀ := by
        refine (h00 n).resolve_left fun h2 => h.ne' ?_
        rw [← hb n, h2]
        rfl
      refine Tendsto.congr (fun j => ?_) tendsto_const_nhds
      rw [min_eq_left zero_le, show dyTime (dyStrict j 0) = 0 from dyStrict_zero j]
      exact h1.symm
    refine ⟨hcmono, hZ0, fun n m hnm t => ?_⟩
    rcases eq_zero_or_pos (c n y) with h | h
    · rw [h, min_eq_right zero_le, hZ0 m]
      show stopPath x₀ n (obc n y) t = x₀
      rw [stopPath, dif_pos (hg n)]
      exact if_pos ((hb n).trans h)
    have hle : c n y ≤ c m y := hcmono hnm
    have hm0 : 0 < c m y := h.trans_le hle
    have hgn : DyUC (c n y) fun p => (obc n y).1 (dyTime p) := hb n ▸ hg n
    have hgm : DyUC (c m y) fun p => (obc m y).1 (dyTime p) := hb m ▸ hg m
    have e1 : Z n y t = dyPath x₀ (c n y) (fun p => (obc n y).1 (dyTime p)) t := by
      show stopPath x₀ n (obc n y) t = _
      rw [stopPath, dif_pos (hg n), ← hb n]
      rfl
    have e2 : ∀ s, Z m y s = dyPath x₀ (c m y) (fun p => (obc m y).1 (dyTime p)) s := by
      intro s
      show stopPath x₀ m (obc m y) s = _
      rw [stopPath, dif_pos (hg m), ← hb m]
      rfl
    rw [e1, e2]
    refine tendsto_nhds_unique (tendsto_dyPath hgn h t) ?_
    refine (tendsto_dyPath (x₀ := x₀) hgm hm0 (min t (c n y))).congr fun j => ?_
    rw [min_eq_left ((min_le_right t (c n y)).trans hle)]
    have hlt : dyTime (dyStrict j (min t (c n y))) < c n y :=
      dyStrict_lt_of_le j (min_le_right _ _) h
    rw [hval m _ (hlt.trans_le hle), hval n _ hlt]

end IGBlueprint.PrintedIV.R4A
