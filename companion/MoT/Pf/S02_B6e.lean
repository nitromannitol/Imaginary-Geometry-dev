import MoT.Pf.S02_B6a

/-!
# 2.B6, helper e: the inverse of a clock, and the pair `(T_v, X_{T_v})` is a Lévy process

`S_v = inf {t : ℓ_t ≥ v}` is a stopping time, equal almost surely to `T_v = inf {t : ℓ_t > v}`; the regeneration
property at `S_v` gives that `(T_v, X_{T_v})` has independent stationary increments.
-/

set_option autoImplicit false
noncomputable section

namespace MoT.Pf.S02_B6

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_B3b
open scoped NNReal ENNReal Classical

/-! ## Inverses of a clock -/

/-- A continuous non-decreasing function from zero to infinity. -/
structure Clk (f : ℝ≥0 → ℝ≥0) : Prop where
  cont : Continuous f
  mono : Monotone f
  zero : f 0 = 0
  top : Tendsto f atTop atTop

lemma Clk.of_isClock {F : Set ℝ≥0} {f : ℝ≥0 → ℝ≥0} (h : IsClock F f) : Clk f := ⟨h.cont, h.mono, h.zero, h.top⟩

section Inverse

variable {f : ℝ≥0 → ℝ≥0} (hf : Clk f)

include hf

lemma Clk.ne_lt (v : ℝ≥0) : {t | v < f t}.Nonempty := (hf.top.eventually_gt_atTop v).exists

lemma Clk.ne_le (v : ℝ≥0) : {t | v ≤ f t}.Nonempty := (hf.top.eventually_ge_atTop v).exists

lemma Clk.le_invL_iff {v t : ℝ≥0} : invL f v ≤ t ↔ v ≤ f t := by
  have hcl : IsClosed {t | v ≤ f t} := isClosed_le continuous_const hf.cont
  constructor
  · intro h
    exact le_trans (hcl.csInf_mem (hf.ne_le v) (OrderBot.bddBelow _)) (hf.mono h)
  · exact fun h => csInf_le (OrderBot.bddBelow _) h

lemma Clk.apply_invL (v : ℝ≥0) : f (invL f v) = v := by
  refine le_antisymm ?_ (hf.le_invL_iff.1 le_rfl)
  obtain ⟨t, ht⟩ := hf.ne_le v
  have h1 : v ∈ Icc (f 0) (f t) := ⟨hf.zero.symm ▸ zero_le, ht⟩
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ t from zero_le) hf.cont.continuousOn h1
  exact (hf.mono (hf.le_invL_iff.2 hu.ge)).trans_eq hu

lemma Clk.le_invR {v t : ℝ≥0} (h : f t ≤ v) : t ≤ invR f v := by
  refine le_csInf (hf.ne_lt v) fun u hu => ?_
  by_contra hc
  exact not_lt.2 ((hf.mono (not_le.1 hc).le).trans h) hu

lemma Clk.apply_invR (v : ℝ≥0) : f (invR f v) = v := by
  obtain ⟨t, ht⟩ := hf.ne_lt v
  have h1 : v ∈ Icc (f 0) (f t) := ⟨hf.zero.symm ▸ zero_le, le_of_lt ht⟩
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ t from zero_le) hf.cont.continuousOn h1
  refine le_antisymm ?_ (hu.ge.trans (hf.mono (hf.le_invR hu.le)))
  have h2 : invR f v ∈ closure {t | v < f t} := csInf_mem_closure (hf.ne_lt v) (OrderBot.bddBelow _)
  have hcl : IsClosed {t | v ≤ f t} := isClosed_le continuous_const hf.cont
  by_contra hc
  -- the values just below the infimum are at most `v`
  have h3 : ∀ u < invR f v, f u ≤ v := fun u hu => not_lt.1 fun h => not_le.2 hu (csInf_le (OrderBot.bddBelow _) h)
  have h4 : 0 < invR f v := by
    refine pos_iff_ne_zero.2 fun e => hc ?_
    rw [e, hf.zero]
    exact zero_le
  have : (𝓝[<] (invR f v)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h4⟩
  refine hc (le_of_tendsto (hf.cont.continuousWithinAt (s := Iio (invR f v)) (x := invR f v)) ?_)
  exact eventually_nhdsWithin_of_forall h3

lemma Clk.strictMono_invR : StrictMono (invR f) := by
  intro v w hvw
  have h1 : invR f v ≤ invR f w := csInf_le_csInf (OrderBot.bddBelow _) (hf.ne_lt w) fun t ht => hvw.trans ht
  refine lt_of_le_of_ne h1 fun e => ?_
  have h2 := congrArg f e
  rw [hf.apply_invR, hf.apply_invR] at h2
  exact hvw.ne h2

lemma Clk.continuousWithinAt_invR (v : ℝ≥0) : ContinuousWithinAt (invR f) (Ici v) v := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · exact eventually_nhdsWithin_of_forall fun w hw => ha.trans_le (hf.strictMono_invR.monotone hw)
  · obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt (hf.ne_lt v) hb
    have h1 : ∀ᶠ w in 𝓝 v, w < f t := Iio_mem_nhds ht
    filter_upwards [nhdsWithin_le_nhds h1] with w hw
    exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) (show t ∈ {u | w < f u} from hw)) htb

/-- The inverse of a clock, read at the dyadic times. -/
lemma Clk.invR_dd (v : ℝ≥0) : (invR f v : ℝ≥0∞) = ⨅ p : ℕ × ℕ, if v < f (dd p) then (dd p : ℝ≥0∞) else ⊤ := by
  refine le_antisymm (le_iInf fun p => ?_) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  · split_ifs with h
    · exact_mod_cast csInf_le (OrderBot.bddBelow _) (show dd p ∈ {u | v < f u} from h)
    · exact le_top
  · obtain ⟨y, hy1, hy2⟩ := exists_between hc
    have hy : y ≠ ⊤ := (hy2.trans_le le_top).ne
    rw [← ENNReal.coe_toNNReal hy, ENNReal.coe_lt_coe] at hy1
    obtain ⟨t, ht, hty⟩ := exists_lt_of_csInf_lt (hf.ne_lt v) hy1
    obtain ⟨p, hp1, hp2⟩ := exists_dd hty
    refine iInf_le_of_le p ?_
    rw [if_pos (lt_of_lt_of_le ht (hf.mono hp1.le))]
    refine le_trans ?_ hy2.le
    rw [← ENNReal.coe_toNNReal hy]
    exact_mod_cast hp2.le

/-- The closed range of the inverse of a clock is the closed set. -/
lemma Clk.closure_range_invR {F : Set ℝ≥0} (h : IsClock F f) (hF : IsClosed F) : closure (range (invR f)) = F := by
  refine subset_antisymm (closure_minimal ?_ hF) fun t ht => ?_
  · rintro _ ⟨v, rfl⟩
    refine (h.supp _).2 fun ε hε => ?_
    have h1 : f (invR f v - ε) ≤ v := (hf.mono tsub_le_self).trans_eq (hf.apply_invR v)
    obtain ⟨u, hu, hue⟩ := exists_lt_of_csInf_lt (hf.ne_lt v) (show invR f v < invR f v + ε from
      lt_add_of_pos_right _ hε)
    exact h1.trans_lt (lt_of_lt_of_le hu (hf.mono hue.le))
  · refine Metric.mem_closure_range_iff.2 fun e he => ?_
    set ε : ℝ≥0 := ⟨e / 2, by positivity⟩ with hε
    have hε0 : 0 < ε := by
      rw [← NNReal.coe_pos]
      exact half_pos he
    have h1 := (h.supp t).1 ht ε hε0
    set v := f (t - ε) with hv
    refine ⟨v, ?_⟩
    have h2 : t - ε ≤ invR f v := hf.le_invR le_rfl
    have h3 : invR f v ≤ t + ε := csInf_le (OrderBot.bddBelow _) h1
    have h4 : (t : ℝ) - e / 2 ≤ invR f v := by
      have h5 : t ≤ invR f v + ε := tsub_le_iff_right.1 h2
      have h6 := NNReal.coe_le_coe.2 h5
      rw [NNReal.coe_add] at h6
      change (t : ℝ) ≤ invR f v + e / 2 at h6
      linarith
    have h7 : (invR f v : ℝ) ≤ t + e / 2 := by
      have := NNReal.coe_le_coe.2 h3
      rwa [NNReal.coe_add] at this
    rw [NNReal.dist_eq, abs_lt]
    constructor <;> linarith

end Inverse

/-! ## Evaluation of a path at a random time -/

section Eval

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The value of a path at `s`, taken as a limit from the right along the dyadic times. -/
def ev (z : ℝ≥0 → E) (s : ℝ≥0) : E := limUnder atTop fun n => z (up n s)

lemma up_dd (n : ℕ) (s : ℝ≥0) : up n s = dd (⌊s * 2 ^ n⌋₊ + 1, n) := up_eq n s

lemma tendsto_up (s : ℝ≥0) : Tendsto (fun n => up n s) atTop (𝓝[≥] s) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_of_between (fun n => (lt_up n s).le) fun n => up_le n s,
    .of_forall fun n => (lt_up n s).le⟩

lemma ev_eq {z : ℝ≥0 → E} {s : ℝ≥0} (h : ContinuousWithinAt z (Ici s) s) : ev z s = z s :=
  (h.tendsto.comp (tendsto_up s)).limUnder_eq

lemma measurable_ev_up (n : ℕ) : Measurable fun p : (ℝ≥0 → E) × ℝ≥0 => p.1 (up n p.2) := by
  have h1 : Measurable fun q : ℕ × (ℝ≥0 → E) => q.2 (dd (q.1 + 1, n)) :=
    measurable_from_prod_countable_right fun k => by exact measurable_pi_apply (dd (k + 1, n))
  have h2 : Measurable fun p : (ℝ≥0 → E) × ℝ≥0 => (⌊p.2 * 2 ^ n⌋₊, p.1) :=
    ((measurable_snd.mul_const _).nat_floor).prodMk measurable_fst
  convert h1.comp h2 using 1
  funext p
  simp only [Function.comp_apply, up_dd]

lemma measurable_ev : Measurable fun p : (ℝ≥0 → E) × ℝ≥0 => ev p.1 p.2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : SecondCountableTopology E := by
    have := FiniteDimensional.proper ℝ E
    infer_instance
  exact (StronglyMeasurable.limUnder (l := atTop)
    (f := fun n (p : (ℝ≥0 → E) × ℝ≥0) => p.1 (up n p.2))
    fun n => (measurable_ev_up n).stronglyMeasurable).measurable

/-- A right continuous process at a random time bounded by `t` sees only the variables before `t`. -/
lemma measurable_at {Ω : Type*} [MeasurableSpace Ω] (Y : ℝ≥0 → Ω → E) (t : ℝ≥0) (hY : ∀ s ≤ t, Measurable (Y s))
    (hrc : ∀ ω s, ContinuousWithinAt (fun u => Y u ω) (Ici s) s) (σ : Ω → ℝ≥0) (hσ : Measurable σ)
    (hσt : ∀ ω, σ ω ≤ t) : Measurable fun ω => Y (σ ω) ω := by
  have : SecondCountableTopology E := by
    have := FiniteDimensional.proper ℝ E
    infer_instance
  refine measurable_of_tendsto_metrizable (f := fun n ω => Y (min (up n (σ ω)) t) ω) (fun n => ?_) ?_
  · have h1 : Measurable fun q : ℕ × Ω => Y (min (dd (q.1 + 1, n)) t) q.2 :=
      measurable_from_prod_countable_right fun k => by
        exact hY (min (dd (k + 1, n)) t) (min_le_right _ _)
    have h2 : Measurable fun ω => (⌊σ ω * 2 ^ n⌋₊, ω) := ((hσ.mul_const _).nat_floor).prodMk measurable_id
    convert h1.comp h2 using 1
    funext ω
    simp only [Function.comp_apply, up_dd]
  · refine tendsto_pi_nhds.2 fun ω => ?_
    refine (hrc ω (σ ω)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩)
    · have h1 := ((tendsto_up (σ ω)).mono_right nhdsWithin_le_nhds).min (tendsto_const_nhds (x := t))
      rwa [min_eq_left (hσt ω)] at h1
    · exact le_min (lt_up n _).le (hσt ω)

end Eval

/-! ## The Lévy property -/

section Levy

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} {ℓ : ℝ≥0 → Ω → ℝ≥0}

lemma isStop (had : ∀ t, Measurable[𝓕 t] (ℓ t)) (hℓ : ∀ ω, Clk (path ℓ ω)) (v : ℝ≥0) :
    IsStoppingTime 𝓕 fun ω => ((invL (path ℓ ω) v : ℝ≥0) : WithTop ℝ≥0) := by
  intro t
  have e : {ω | ((invL (path ℓ ω) v : ℝ≥0) : WithTop ℝ≥0) ≤ t} = ℓ t ⁻¹' Ici v := by
    ext ω
    change ((invL (path ℓ ω) v : ℝ≥0) : WithTop ℝ≥0) ≤ t ↔ v ≤ path ℓ ω t
    rw [WithTop.coe_le_coe, (hℓ ω).le_invL_iff]
  change MeasurableSet[𝓕 t] _
  rw [e]
  exact had t measurableSet_Ici

theorem levy_of (h : IsRegen 𝓕 F X P) (had : ∀ t, Measurable[𝓕 t] (ℓ t)) (hℓ : ∀ ω, Clk (path ℓ ω))
    (hF : ∀ᵐ ω ∂P, IsClock (F ω) (path ℓ ω)) {Λ : (ℝ≥0 → ℝ≥0) → ℝ≥0 → ℝ≥0} (hΛm : ∀ t, Measurable fun D => Λ D t)
    (hΛ : ∀ᵐ ω ∂P, Λ (next (F ω)) = path ℓ ω)
    (hR : ∀ᵐ ω ∂P, ∀ s ∈ F ω, Λ (next (shiftSet (F ω) s)) = fun t => path ℓ ω (s + t) - path ℓ ω s)
    (h0 : ∀ᵐ ω ∂P, invR (path ℓ ω) 0 = 0) :
    IsLevy (fun v ω => ((invR (path ℓ ω) v : ℝ), X (invR (path ℓ ω) v) ω)) P := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : SecondCountableTopology E := by
    have := FiniteDimensional.proper ℝ E
    infer_instance
  set S : ℝ≥0 → Ω → ℝ≥0 := fun v ω => invL (path ℓ ω) v with hS
  set T : ℝ≥0 → Ω → ℝ≥0 := fun v ω => invR (path ℓ ω) v with hT
  -- the measurable inverse
  set Θ : (ℝ≥0 → ℝ≥0) → ℝ≥0 → ℝ≥0 := fun D v => (⨅ p : ℕ × ℕ, if v < Λ D (dd p) then (dd p : ℝ≥0∞) else ⊤).toNNReal
    with hΘ
  have hΘm : ∀ v, Measurable fun D => Θ D v := fun v =>
    Measurable.ennreal_toNNReal (Measurable.iInf fun p =>
      Measurable.ite (measurableSet_lt measurable_const (hΛm _)) measurable_const measurable_const)
  have hΘe : ∀ {D f}, Clk f → Λ D = f → ∀ v, Θ D v = invR f v := by
    intro D f hf e v
    simp only [hΘ, e]
    rw [← hf.invR_dd, ENNReal.toNNReal_coe]
  -- the pair after `S v`
  set Z : ℝ≥0 → Ω → (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) := fun v ω =>
    (next (shiftSet (F ω) (S v ω)), fun t => X (S v ω + t) ω - X (S v ω) ω) with hZ
  set Z0 : Ω → (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) := fun ω => (next (F ω), path X ω) with hZ0
  set Y : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) → ℝ≥0 → ℝ × E := fun q w => ((Θ q.1 w : ℝ), ev q.2 (Θ q.1 w)) with hY
  have hYm : ∀ w, Measurable fun q => Y q w := fun w => by
    have h1 : Measurable fun q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) => Θ q.1 w := (hΘm w).comp measurable_fst
    exact h1.coe_nnreal_real.prodMk (measurable_ev.comp (measurable_snd.prodMk h1))
  -- the points of the clock
  have hSF : ∀ v, ∀ᵐ ω ∂P, S v ω ∈ F ω := by
    intro v
    filter_upwards [hF, h.zero_mem] with ω hω hz
    have hf := hℓ ω
    rcases eq_zero_or_pos (S v ω) with h1 | h1
    · rw [h1]
      exact hz
    refine (hω.supp _).2 fun ε hε => ?_
    have h2 : path ℓ ω (S v ω - ε) < v := by
      refine not_le.1 fun h3 => ?_
      exact not_le.2 (tsub_lt_self h1 hε) (hf.le_invL_iff.2 h3)
    exact h2.trans_le ((hf.apply_invL v).symm.trans_le (hf.mono le_self_add))
  have hrs := fun v => h.restart (S v) (isStop had hℓ v) (hSF v)
  have hid : ∀ v, IdentDistrib (Z v) Z0 P P := fun v => (hrs v).1
  -- the clock after `S v`
  have hshift : ∀ v, ∀ᵐ ω ∂P, ∀ w, Θ (Z v ω).1 w = invR (path ℓ ω) (v + w) - S v ω := by
    intro v
    filter_upwards [hR, hSF v] with ω hω hs w
    have hf := hℓ ω
    set s := S v ω with hsv
    have hfs : path ℓ ω s = v := hf.apply_invL v
    set g : ℝ≥0 → ℝ≥0 := fun t => path ℓ ω (s + t) - path ℓ ω s with hg
    have hgc : Clk g := by
      refine ⟨(hf.cont.comp (continuous_const.add continuous_id)).sub continuous_const,
        fun a b hab => tsub_le_tsub_right (hf.mono (add_le_add le_rfl hab)) _, by simp [hg], ?_⟩
      refine tendsto_atTop_atTop.2 fun M => ?_
      obtain ⟨t, ht⟩ := hf.ne_le (M + v)
      refine ⟨t, fun u hu => ?_⟩
      have h1 : M + v ≤ path ℓ ω (s + u) := le_trans ht (hf.mono (hu.trans le_add_self))
      rw [hg]
      exact le_tsub_of_add_le_right (by rw [hfs]; exact h1)
    rw [hΘe hgc (hω s hs)]
    have hmem : ∀ t, w < g t ↔ v + w < path ℓ ω (s + t) := fun t => by
      rw [hg]
      simp only [hfs]
      exact lt_tsub_iff_left
    have h1 : s ≤ invR (path ℓ ω) (v + w) := hf.le_invR (hfs.trans_le le_self_add)
    refine le_antisymm ?_ ?_
    · refine le_tsub_of_add_le_left (le_csInf (hf.ne_lt _) fun u hu => ?_)
      have h2 : s ≤ u := (hf.le_invR (hfs.trans_le le_self_add)).trans (csInf_le (OrderBot.bddBelow _) hu)
      refine add_le_of_le_tsub_left_of_le h2 (csInf_le (OrderBot.bddBelow _) ?_)
      show w < g (u - s)
      rw [hmem, add_tsub_cancel_of_le h2]
      exact hu
    · refine le_csInf (hgc.ne_lt w) fun t ht => ?_
      refine tsub_le_iff_left.2 (csInf_le (OrderBot.bddBelow _) ?_)
      exact (hmem t).1 ht
  -- `T v = S v`
  have hZ0m : AEMeasurable Z0 P := (hid 0).aemeasurable_snd
  have hZ00 : ∀ᵐ ω ∂P, Θ (Z0 ω).1 0 = 0 := by
    filter_upwards [hΛ, h0] with ω h1 h2
    rw [hΘe (hℓ ω) h1, h2]
  have hTS : ∀ v, ∀ᵐ ω ∂P, T v ω = S v ω := by
    intro v
    have h1 : ∀ᵐ ω ∂P, Θ (Z v ω).1 0 = 0 := by
      have h2 : MeasurableSet {q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) | Θ q.1 0 = 0} :=
        ((hΘm 0).comp measurable_fst) (measurableSet_singleton 0)
      exact (hid v).symm.ae_snd h2 hZ00
    filter_upwards [h1, hshift v] with ω h2 h3
    have h4 := h3 0
    rw [h2, add_zero] at h4
    refine le_antisymm (tsub_eq_zero_iff_le.1 h4.symm) ((hℓ ω).le_invR ?_)
    exact ((hℓ ω).apply_invL v).le
  -- the path, right continuous everywhere
  obtain ⟨X', had', hrc', hX'⟩ : ∃ X' : ℝ≥0 → Ω → E, (∀ t, Measurable[𝓕 t] (X' t)) ∧
      (∀ ω s, ContinuousWithinAt (fun u => X' u ω) (Ici s) s) ∧ ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω := by
    set bad := {ω | ¬ IsCadlag (path X ω)} with hbad
    set B := toMeasurable P bad with hB
    have hB0 : P B = 0 := by
      rw [hB, measure_toMeasurable]
      exact ae_iff.1 h.cadlag
    have hBm : MeasurableSet[𝓕 0] B := h.null B (measurableSet_toMeasurable _ _) hB0
    refine ⟨fun t ω => if ω ∈ B then 0 else X t ω, fun t => ?_, fun ω s => ?_, ?_⟩
    · exact Measurable.ite (𝓕.mono zero_le _ hBm) measurable_const (h.adapted t)
    · by_cases hω : ω ∈ B
      · simp only [if_pos hω]
        exact continuousWithinAt_const
      · have h1 : IsCadlag (path X ω) := by
          by_contra hc
          exact hω (subset_toMeasurable P bad hc)
        simp only [if_neg hω]
        exact continuousWithinAt_Ioi_iff_Ici.1 (h1.isRightContinuous s)
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0] with ω hω t
      exact if_neg hω
  -- the increments
  set M : ℝ≥0 → Ω → ℝ × E := fun v ω => ((T v ω : ℝ), X (T v ω) ω) with hM
  have hinc : ∀ v w, ∀ᵐ ω ∂P, M (v + w) ω - M v ω = Y (Z v ω) w := by
    intro v w
    filter_upwards [hshift v, hTS v, hX'] with ω h1 h2 h3
    have hΘw := h1 w
    have hle : S v ω ≤ T (v + w) ω := (hℓ ω).le_invR (((hℓ ω).apply_invL v).trans_le le_self_add)
    have e : S v ω + Θ (Z v ω).1 w = T (v + w) ω := by
      rw [hΘw]
      exact add_tsub_cancel_of_le hle
    have hrc : ContinuousWithinAt (Z v ω).2 (Ici (Θ (Z v ω).1 w)) (Θ (Z v ω).1 w) := by
      have e2 : (Z v ω).2 = fun t => X' (S v ω + t) ω - X' (S v ω) ω := by
        funext t
        rw [h3, h3]
      rw [e2]
      refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
      refine ContinuousWithinAt.comp (g := fun u => X' u ω) (t := Ici (S v ω + Θ (Z v ω).1 w)) (hrc' ω _)
        (continuous_const.add continuous_id).continuousWithinAt fun t ht => mem_Ici.2 (add_le_add le_rfl (mem_Ici.1 ht))
    have e3 : ev (Z v ω).2 (Θ (Z v ω).1 w) = X (T (v + w) ω) ω - X (S v ω) ω := by
      rw [ev_eq hrc]
      show X (S v ω + Θ (Z v ω).1 w) ω - X (S v ω) ω = _
      rw [e]
    have e4 : ((Θ (Z v ω).1 w : ℝ≥0) : ℝ) = (T (v + w) ω : ℝ) - T v ω := by
      rw [h2, ← e, NNReal.coe_add]
      ring
    refine Prod.ext e4.symm ?_
    show X (T (v + w) ω) ω - X (T v ω) ω = ev (Z v ω).2 (Θ (Z v ω).1 w)
    rw [e3, h2]
  have hT0 : ∀ᵐ ω ∂P, M 0 ω = 0 := by
    filter_upwards [h0, h.zero] with ω h1 h2
    have e : T 0 ω = 0 := h1
    simp only [hM, e, NNReal.coe_zero, h2, Prod.mk_zero_zero]
  have hbase : ∀ w, ∀ᵐ ω ∂P, M w ω = Y (Z0 ω) w := by
    intro w
    filter_upwards [hΛ, h.cadlag] with ω h1 h2
    have e : Θ (Z0 ω).1 w = T w ω := hΘe (hℓ ω) h1 w
    have hrc : ContinuousWithinAt (Z0 ω).2 (Ici (T w ω)) (T w ω) :=
      continuousWithinAt_Ioi_iff_Ici.1 (h2.isRightContinuous _)
    simp only [hY, hM, e, ev_eq hrc]
    rfl
  have hMm : ∀ v, AEMeasurable (M v) P := fun v =>
    ((hYm v).comp_aemeasurable hZ0m).congr ((hbase v).mono fun ω h => h.symm)
  have hstat : ∀ s t, s ≤ t → IdentDistrib (fun ω => M t ω - M s ω) (M (t - s)) P P := by
    intro s t hst
    have h1 := (hid s).comp (hYm (t - s))
    have e1 : (fun ω => Y (Z s ω) (t - s)) =ᵐ[P] fun ω => M t ω - M s ω := by
      filter_upwards [hinc s (t - s)] with ω h2
      rw [← h2, add_tsub_cancel_of_le hst]
    have e2 : (fun ω => Y (Z0 ω) (t - s)) =ᵐ[P] M (t - s) := (hbase _).mono fun ω h => h.symm
    refine (IdentDistrib.of_ae_eq (h1.aemeasurable_fst) e1).symm.trans (h1.trans ?_)
    exact IdentDistrib.of_ae_eq h1.aemeasurable_snd e2
  refine ⟨hMm, hT0, ?_, hstat, ?_⟩
  swap
  · filter_upwards [h.cadlag] with ω hω
    have hf := hℓ ω
    have hTm := hf.strictMono_invR
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have h1 : Tendsto (invR (path ℓ ω)) (𝓝[>] a) (𝓝[>] (invR (path ℓ ω) a)) :=
        tendsto_nhdsWithin_iff.2 ⟨(continuousWithinAt_Ioi_iff_Ici.2 (hf.continuousWithinAt_invR a)).tendsto,
          eventually_nhdsWithin_of_forall fun w hw => hTm hw⟩
      exact ((NNReal.continuous_coe.tendsto _).comp (h1.mono_right nhdsWithin_le_nhds)).prodMk_nhds
        ((hω.isRightContinuous _).tendsto.comp h1)
    · rcases eq_zero_or_pos a with rfl | ha
      · exact ⟨0, by
          have e : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
            have : Iio (0 : ℝ≥0) = ∅ := by
              ext
              simp
            rw [this, nhdsWithin_empty]
          rw [e]
          exact tendsto_bot⟩
      have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ha⟩
      obtain ⟨b, hb⟩ : ∃ b, Tendsto (invR (path ℓ ω)) (𝓝[<] a) (𝓝 b) :=
        ⟨_, hTm.monotone.tendsto_nhdsLT a⟩
      have hlt : ∀ᶠ w in 𝓝[<] a, invR (path ℓ ω) w < b := by
        refine eventually_nhdsWithin_of_forall fun w hw => ?_
        obtain ⟨w', hw1, hw2⟩ := exists_between (show w < a from hw)
        refine (hTm hw1).trans_le (ge_of_tendsto hb ?_)
        filter_upwards [Ioo_mem_nhdsLT hw2] with u hu
        exact hTm.monotone hu.1.le
      have h1 : Tendsto (invR (path ℓ ω)) (𝓝[<] a) (𝓝[<] b) := tendsto_nhdsWithin_iff.2 ⟨hb, hlt⟩
      obtain ⟨c, hc⟩ := hω.tendsto_nhdsLT b
      exact ⟨((b : ℝ), c), ((NNReal.continuous_coe.tendsto _).comp hb).prodMk_nhds (hc.comp h1)⟩
  -- independent increments
  have hMS : ∀ u, ∀ᵐ ω ∂P, M u ω = ((S u ω : ℝ), X' (S u ω) ω) := by
    intro u
    filter_upwards [hTS u, hX'] with ω h1 h2
    simp only [hM, h1, h2]
  -- the pair at `S u` is known at `S v`
  have hmeasS : ∀ u v, u ≤ v → ∀ B : Set (ℝ × E), MeasurableSet B → ∀ t,
      MeasurableSet[𝓕 t] ({ω | ((S u ω : ℝ), X' (S u ω) ω) ∈ B} ∩ {ω | S v ω ≤ t}) := by
    intro u v huv B hB t
    set σ : Ω → ℝ≥0 := fun ω => min (S u ω) t with hσ
    have hσm : Measurable[𝓕 t] σ := by
      have key : ∀ r, MeasurableSet[𝓕 t] (σ ⁻¹' Iic r) := fun r => ?_
      · letI : MeasurableSpace Ω := 𝓕 t
        exact measurable_of_Iic key
      rcases le_or_gt t r with hr | hr
      · have e : σ ⁻¹' Iic r = univ := eq_univ_of_forall fun ω => (min_le_right _ _).trans hr
        rw [e]
        exact @MeasurableSet.univ Ω (𝓕 t)
      · have e : σ ⁻¹' Iic r = ℓ r ⁻¹' Ici u := by
          ext ω
          change min (S u ω) t ≤ r ↔ u ≤ path ℓ ω r
          rw [min_le_iff, or_iff_left (not_le.2 hr)]
          exact (hℓ ω).le_invL_iff
        rw [e]
        exact 𝓕.mono hr.le _ (had r measurableSet_Ici)
    have hXσ : Measurable[𝓕 t] fun ω => X' (σ ω) ω :=
      @measurable_at E _ _ _ _ _ Ω (𝓕 t) X' t (fun s hs => (had' s).mono (𝓕.mono hs) le_rfl) hrc' σ hσm
        fun ω => min_le_right _ _
    have h1 : MeasurableSet[𝓕 t] ((fun ω => ((σ ω : ℝ), X' (σ ω) ω)) ⁻¹' B) :=
      (hσm.coe_nnreal_real.prodMk hXσ) hB
    have h2 : MeasurableSet[𝓕 t] {ω | S v ω ≤ t} := by
      have e : {ω | S v ω ≤ t} = ℓ t ⁻¹' Ici v := by
        ext ω
        exact (hℓ ω).le_invL_iff
      rw [e]
      exact had t measurableSet_Ici
    have e : {ω | ((S u ω : ℝ), X' (S u ω) ω) ∈ B} ∩ {ω | S v ω ≤ t}
        = (fun ω => ((σ ω : ℝ), X' (σ ω) ω)) ⁻¹' B ∩ {ω | S v ω ≤ t} := by
      ext ω
      refine and_congr_left fun hv => ?_
      have h3 : S u ω ≤ t := by
        refine le_trans ((hℓ ω).le_invL_iff.2 (huv.trans ?_)) hv
        exact ((hℓ ω).apply_invL v).ge
      have h4 : σ ω = S u ω := min_eq_left h3
      simp only [mem_preimage, mem_ofPred_eq, h4]
    rw [e]
    exact h1.inter h2
  have hprod : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t → ∀ A : Fin n → Set (ℝ × E), (∀ i, MeasurableSet (A i)) →
      P (⋂ i, (fun ω => M (t i.succ) ω - M (t i.castSucc) ω) ⁻¹' A i)
        = ∏ i, P ((fun ω => M (t i.succ) ω - M (t i.castSucc) ω) ⁻¹' A i) := by
    intro n
    induction n with
    | zero =>
      intro t _ A _
      simp
    | succ n ih =>
      intro t ht A hA
      set v := t (Fin.last n).castSucc with hv
      set w := t (Fin.last (n + 1)) - v with hw
      have hvw : v + w = t (Fin.last (n + 1)) :=
        add_tsub_cancel_of_le (ht (Fin.le_last _))
      set t' : Fin (n + 1) → ℝ≥0 := fun i => t i.castSucc with ht'
      have ht'm : Monotone t' := fun a b hab => ht (Fin.castSucc_le_castSucc_iff.2 hab)
      set G : Set Ω := ⋂ i : Fin n,
        {ω | ((S (t' i.succ) ω : ℝ), X' (S (t' i.succ) ω) ω) - ((S (t' i.castSucc) ω : ℝ), X' (S (t' i.castSucc) ω) ω)
          ∈ A i.castSucc} with hG
      have hle : ∀ i : Fin (n + 1), t' i ≤ v := fun i => ht'm (Fin.le_last i)
      have hGt : ∀ t0, MeasurableSet[𝓕 t0] (G ∩ {ω | S v ω ≤ t0}) := by
        intro t0
        set W : Ω → Fin (n + 1) → ℝ × E := fun ω i =>
          if S v ω ≤ t0 then ((S (t' i) ω : ℝ), X' (S (t' i) ω) ω) else 0 with hW
        have h2 : MeasurableSet[𝓕 t0] {ω | S v ω ≤ t0} := by
          have e : {ω | S v ω ≤ t0} = ℓ t0 ⁻¹' Ici v := by
            ext ω
            exact (hℓ ω).le_invL_iff
          rw [e]
          exact had t0 measurableSet_Ici
        have hWm : ∀ i, Measurable[𝓕 t0] fun ω => W ω i := by
          intro i B hB
          have e : (fun ω => W ω i) ⁻¹' B = ({ω | ((S (t' i) ω : ℝ), X' (S (t' i) ω) ω) ∈ B} ∩ {ω | S v ω ≤ t0})
              ∪ ({ω | S v ω ≤ t0}ᶜ ∩ {_ω | (0 : ℝ × E) ∈ B}) := by
            ext ω
            by_cases hω : S v ω ≤ t0
            · simp [hW, hω]
            · simp [hW, hω]
          rw [e]
          exact (hmeasS (t' i) v (hle i) B hB t0).union (h2.compl.inter (MeasurableSet.const _))
        have e : G ∩ {ω | S v ω ≤ t0}
            = (⋂ i : Fin n, {ω | W ω i.succ - W ω i.castSucc ∈ A i.castSucc}) ∩ {ω | S v ω ≤ t0} := by
          ext ω
          refine and_congr_left fun hω => ?_
          replace hω : S v ω ≤ t0 := hω
          simp only [hG, hW, if_pos hω, mem_iInter, mem_ofPred_eq]
        rw [e]
        refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_) h2
        exact ((hWm i.succ).sub (hWm i.castSucc)) (hA i.castSucc)
      have hGm : MeasurableSet[(isStop had hℓ v).measurableSpace] G := by
        rw [IsStoppingTime.measurableSet]
        have hGe : ∀ t0, MeasurableSet[𝓕 t0]
            (G ∩ {ω | ((invL (path ℓ ω) v : ℝ≥0) : WithTop ℝ≥0) ≤ t0}) := by
          intro t0
          simp only [WithTop.coe_le_coe]
          exact hGt t0
        refine ⟨?_, hGe⟩
        have e : G = ⋃ k : ℕ, G ∩ {ω | S v ω ≤ (k : ℝ≥0)} := by
          rw [← inter_iUnion]
          refine (inter_eq_left.2 fun ω _ => ?_).symm
          obtain ⟨k, hk⟩ := exists_nat_ge (S v ω)
          exact mem_iUnion.2 ⟨k, hk⟩
        rw [e]
        exact MeasurableSet.iUnion fun k => le_iSup (fun t => 𝓕 t) (k : ℝ≥0) _ (hGt _)
      -- `G` is the event of the first `n` increments
      have hGae : G =ᵐ[P] ⋂ i : Fin n, (fun ω => M (t' i.succ) ω - M (t' i.castSucc) ω) ⁻¹' A i.castSucc := by
        refine eventuallyEq_set.2 ?_
        filter_upwards [ae_all_iff.2 fun i : Fin (n + 1) => hMS (t' i)] with ω hω
        simp only [hG, mem_iInter, mem_ofPred_eq, mem_preimage, hω]
      set B : Set ((ℝ≥0 → ℝ≥0) × (ℝ≥0 → E)) := (fun q => Y q w) ⁻¹' A (Fin.last n) with hB
      have hBm : MeasurableSet B := hYm w (hA _)
      have hlast : (fun ω => M (t (Fin.last n).succ) ω - M (t (Fin.last n).castSucc) ω) ⁻¹' A (Fin.last n)
          =ᵐ[P] {ω | Z v ω ∈ B} := by
        refine eventuallyEq_set.2 ?_
        filter_upwards [hinc v w] with ω hω
        rw [mem_preimage, Fin.succ_last, ← hv, ← hvw, hω]
        rfl
      have hsplit : (⋂ i, (fun ω => M (t i.succ) ω - M (t i.castSucc) ω) ⁻¹' A i)
          = (⋂ i : Fin n, (fun ω => M (t' i.succ) ω - M (t' i.castSucc) ω) ⁻¹' A i.castSucc)
            ∩ (fun ω => M (t (Fin.last n).succ) ω - M (t (Fin.last n).castSucc) ω) ⁻¹' A (Fin.last n) := by
        ext ω
        simp only [mem_iInter, mem_inter_iff, Fin.forall_fin_succ', ht', Fin.succ_castSucc]
      have h1 := (hrs v).2 G hGm B hBm
      rw [hsplit, ← measure_congr (hGae.inter hlast.symm), h1, measure_congr hGae, ← measure_congr hlast,
        ih t' ht'm (fun i => A i.castSucc) (fun i => hA _), Fin.prod_univ_castSucc]
      simp only [ht', Fin.succ_castSucc]
  intro n t ht
  refine (iIndepFun_iff_measure_inter_preimage_eq_mul).2 fun s A hA => ?_
  set A' : Fin n → Set (ℝ × E) := fun i => if i ∈ s then A i else univ with hA'
  have hA'm : ∀ i, MeasurableSet (A' i) := fun i => by
    simp only [hA']
    split_ifs with hi
    exacts [hA i hi, .univ]
  have h1 := hprod n t ht A' hA'm
  have e1 : (⋂ i, (fun ω => M (t i.succ) ω - M (t i.castSucc) ω) ⁻¹' A' i)
      = ⋂ i ∈ s, (fun ω => M (t i.succ) ω - M (t i.castSucc) ω) ⁻¹' A i := by
    ext ω
    simp only [mem_iInter]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ s
    · simp [hA', hi]
    · simp [hA', hi]
  have e2 : ∏ i, P ((fun ω => M (t i.succ) ω - M (t i.castSucc) ω) ⁻¹' A' i)
      = ∏ i ∈ s, P ((fun ω => M (t i.succ) ω - M (t i.castSucc) ω) ⁻¹' A i) := by
    rw [← Finset.prod_subset (Finset.subset_univ s) fun i _ hi => by
      rw [hA']
      simp only [if_neg hi, preimage_univ, measure_univ]]
    exact Finset.prod_congr rfl fun i hi => by simp only [hA', if_pos hi]
  rwa [e1, e2] at h1

end Levy

end MoT.Pf.S02_B6
