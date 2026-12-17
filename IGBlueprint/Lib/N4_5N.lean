import IGBlueprint.Lib.N4_5M
import IGBlueprint.Lib.N2_2Trace
import IGBlueprint.Lib.N2_2FieldB
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 4.5, (CF): the chord is known at the end of an announcing sequence

For increasing stopping times `Sₙ` of the driving filtration with `Sₙ < ζ` and `Sₙ → ζ`, the chord is
measurable for `⨆ₙ 𝓕_{Sₙ}` up to a null set (`exists_path_measurable`). This is the first clause of
`LimitData3`.

* `ldy m σ`: the largest dyadic time of level `m` strictly below `σ`.
* `measurable_dyadicStep`: for a family `Y v` known at time `v`, the value `Y (min t (ldy m S))` read
  at the dyadic time below a stopping time `S` is known at `S`.
* The trace at time `t` is the limit of the measurable traces `LP.traceAt` at the times
  `min t (ldy m Sₘ)` (`tendsto_step`): these are `t` eventually when `t < ζ`, and tend to `ζ` from below
  when `ζ ≤ t`, where the trace is frozen.
* The usual augmentation contains the null sets, so a measurable function equal almost surely to a
  function known at the end is itself known at the end (`measurable_of_ae_eq`). With the measurable
  path map of `PathMeasurable` this gives the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5N

/-! ### Dyadic times below a stopping time -/

/-- The dyadic time `k / 2^m`. -/
def dy (m k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ m

/-- The largest dyadic time of level `m` strictly below `σ` (and `0` at `σ = 0`). -/
def ldy (m : ℕ) (σ : ℝ≥0) : ℝ≥0 := dy m (⌈(σ : ℝ) * 2 ^ m⌉₊ - 1)

theorem dy_lt_iff (m k : ℕ) (σ : ℝ≥0) : dy m k < σ ↔ (k : ℝ) < (σ : ℝ) * 2 ^ m := by
  rw [← NNReal.coe_lt_coe, dy, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
    NNReal.coe_ofNat, div_lt_iff₀ (by positivity)]

theorem le_dy_iff (m k : ℕ) (σ : ℝ≥0) : σ ≤ dy m k ↔ (σ : ℝ) * 2 ^ m ≤ k := by
  rw [← NNReal.coe_le_coe, dy, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
    NNReal.coe_ofNat, le_div_iff₀ (by positivity)]

theorem ldy_eq {m k : ℕ} {σ : ℝ≥0} (h1 : dy m k < σ) (h2 : σ ≤ dy m (k + 1)) :
    ldy m σ = dy m k := by
  rw [dy_lt_iff] at h1
  rw [le_dy_iff] at h2
  have hc : ⌈(σ : ℝ) * 2 ^ m⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
    refine ⟨?_, ?_⟩
    · simpa using h1
    · exact_mod_cast h2
  unfold ldy
  rw [hc, Nat.add_sub_cancel]

theorem mem_ldy {m : ℕ} {σ : ℝ≥0} (hσ : 0 < σ) :
    dy m (⌈(σ : ℝ) * 2 ^ m⌉₊ - 1) < σ ∧ σ ≤ dy m (⌈(σ : ℝ) * 2 ^ m⌉₊ - 1 + 1) := by
  have hx : 0 < (σ : ℝ) * 2 ^ m := by positivity
  have hc1 : 1 ≤ ⌈(σ : ℝ) * 2 ^ m⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hx).ne'
  rw [Nat.sub_add_cancel hc1, dy_lt_iff, le_dy_iff]
  refine ⟨?_, Nat.le_ceil _⟩
  rw [Nat.cast_sub hc1, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one hx.le]

theorem ldy_lt {m : ℕ} {σ : ℝ≥0} (hσ : 0 < σ) : ldy m σ < σ := (mem_ldy hσ).1

theorem le_ldy_add {m : ℕ} {σ : ℝ≥0} (hσ : 0 < σ) : σ ≤ ldy m σ + 1 / 2 ^ m := by
  obtain ⟨-, h2⟩ := mem_ldy (m := m) hσ
  unfold ldy
  have e : dy m (⌈(σ : ℝ) * 2 ^ m⌉₊ - 1 + 1) = dy m (⌈(σ : ℝ) * 2 ^ m⌉₊ - 1) + 1 / 2 ^ m := by
    unfold dy
    rw [Nat.cast_add, Nat.cast_one, add_div]
  rw [← e]
  exact h2

/-- **The dyadic step is known at the stopping time.** -/
theorem measurable_dyadicStep {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓓 : Filtration ℝ≥0 mΩ}
    {S : Ω → ℝ≥0∞} (hS : IsStoppingTime 𝓓 S) {Y : ℝ≥0 → Ω → ℂ}
    (hY : ∀ v, Measurable[𝓓 v] (Y v)) (m : ℕ) (t : ℝ≥0) :
    Measurable[hS.measurableSpace] fun ω =>
      if 0 < S ω ∧ S ω < ⊤ then Y (min t (ldy m (S ω).toNNReal)) ω else 0 := by
  intro B hB
  set A : ℕ → Set Ω := fun k => {ω | ((dy m k : ℝ≥0) : WithTop ℝ≥0) < S ω} ∩
    {ω | S ω ≤ ((dy m (k + 1) : ℝ≥0) : WithTop ℝ≥0)} with hA
  have e : (fun ω => if 0 < S ω ∧ S ω < ⊤ then Y (min t (ldy m (S ω).toNNReal)) ω else 0) ⁻¹' B =
      (⋃ k, A k ∩ ({ω | ((dy m k : ℝ≥0) : WithTop ℝ≥0) < S ω} ∩ Y (min t (dy m k)) ⁻¹' B)) ∪
        ({ω | ¬ (0 < S ω ∧ S ω < ⊤)} ∩ {_ω | (0 : ℂ) ∈ B}) := by
    ext ω
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq, hA]
    by_cases hω : 0 < S ω ∧ S ω < ⊤
    · simp only [hω, and_self, ↓reduceIte]
      have hne : S ω ≠ ⊤ := hω.2.ne
      have hσ : 0 < (S ω).toNNReal := ENNReal.toNNReal_pos hω.1.ne' hne
      have hco : ((S ω).toNNReal : ℝ≥0∞) = S ω := ENNReal.coe_toNNReal hne
      obtain ⟨h1, h2⟩ := mem_ldy (m := m) hσ
      constructor
      · intro hB'
        left
        refine ⟨⌈((S ω).toNNReal : ℝ) * 2 ^ m⌉₊ - 1, ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [← hco]; exact WithTop.coe_lt_coe.2 h1
        · rw [← hco]; exact WithTop.coe_le_coe.2 h2
        · rw [← hco]; exact WithTop.coe_lt_coe.2 h1
        · exact hB'
      · rintro (⟨k, ⟨hk1, hk2⟩, -, hk3⟩ | ⟨h, -⟩)
        · have hk1' : dy m k < (S ω).toNNReal := by
            rw [← hco] at hk1; exact WithTop.coe_lt_coe.1 hk1
          have hk2' : (S ω).toNNReal ≤ dy m (k + 1) := by
            rw [← hco] at hk2; exact WithTop.coe_le_coe.1 hk2
          rw [ldy_eq hk1' hk2']
          exact hk3
        · exact (h trivial).elim
    · simp only [hω, ↓reduceIte]
      constructor
      · intro h0
        exact Or.inr ⟨id, h0⟩
      · rintro (⟨k, ⟨hk1, hk2⟩, -⟩ | ⟨-, h0⟩)
        · refine absurd ⟨lt_of_le_of_lt zero_le hk1, lt_of_le_of_lt hk2 ?_⟩ hω
          exact WithTop.coe_lt_top _
        · exact h0
  rw [e]
  refine MeasurableSet.union (MeasurableSet.iUnion fun k => ?_) ?_
  · refine ((hS.measurableSet_gt' _).inter (hS.measurableSet_le' _)).inter ?_
    exact IGBlueprint.Lib.N2_2Integrand.measurableSet_lt_inter hS
      (𝓓.mono (min_le_right t (dy m k)) _ (hY _ hB))
  · refine MeasurableSet.inter ?_ (MeasurableSet.const _)
    have h0 : MeasurableSet[hS.measurableSpace] {ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < S ω} :=
      hS.measurableSet_gt' 0
    have htop : MeasurableSet[hS.measurableSpace] {ω | S ω < ⊤} := by
      have e2 : {ω | S ω < ⊤} = ⋃ j : ℕ, {ω | S ω ≤ ((j : ℝ≥0) : WithTop ℝ≥0)} := by
        ext ω
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro h
          obtain ⟨j, hj⟩ := exists_nat_gt (S ω).toNNReal
          refine ⟨j, ?_⟩
          rw [← ENNReal.coe_toNNReal h.ne]
          exact WithTop.coe_le_coe.2 hj.le
        · rintro ⟨j, hj⟩
          exact lt_of_le_of_lt hj (WithTop.coe_lt_top _)
      rw [e2]
      exact MeasurableSet.iUnion fun j => hS.measurableSet_le' _
    have e3 : {ω | ¬ (0 < S ω ∧ S ω < ⊤)} =
        ({ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < S ω} ∩ {ω | S ω < ⊤})ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff]
      rfl
    rw [e3]
    exact (h0.inter htop).compl

/-! ### The trace at a time as a limit of dyadic steps -/

open IGBlueprint.Lib.N2_2Integrand in
/-- The dyadic step of the trace at time `t` along the stopping times `S`. -/
def step {Ω : Type} (X : Ω → Stage) (S : ℕ → Ω → ℝ≥0∞) (t : ℝ≥0) (m : ℕ) (ω : Ω) : ℂ :=
  if 0 < S m ω ∧ S m ω < ⊤ then
    InteractingSLE.LP.traceAt (min t (ldy m (S m ω).toNNReal))
      (kpath X (min t (ldy m (S m ω).toNNReal)) ω)
  else 0

theorem tendsto_inv_two_pow : Tendsto (fun m : ℕ => (1 / 2 ^ m : ℝ)) atTop (𝓝 0) := by
  simp only [one_div, ← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

open IGBlueprint.Lib.N2_2Integrand in
/-- **The dyadic steps converge to the trace** on a sample with a generating trace frozen after the
lifetime, a continuous driver from `0`, and times below and tending to the lifetime. -/
theorem tendsto_step {Ω : Type} [MeasurableSpace Ω] {X : Ω → Stage} {S : ℕ → Ω → ℝ≥0∞} {ω : Ω}
    (hgen : InteractingSLE.IsGeneratingTrace (X ω).W (X ω).life (X ω).η)
    (hw : ContinuousOn (X ω).W {s | (s : ℝ≥0∞) < (X ω).life}) (hw0 : (X ω).W 0 = 0)
    (hfr : ∀ t : ℝ≥0, (X ω).life ≤ (t : ℝ≥0∞) → (X ω).η t = (X ω).η (X ω).life.toNNReal)
    (hlt : ∀ m, S m ω < (X ω).life) (hlim : Tendsto (fun m => S m ω) atTop (𝓝 (X ω).life))
    (t : ℝ≥0) : Tendsto (fun m => step X S t m ω) atTop (𝓝 ((X ω).η t)) := by
  set T := (X ω).life with hT
  have hpos : 0 < T := lt_of_le_of_lt zero_le (hlt 0)
  have hev : ∀ᶠ m in atTop, 0 < S m ω := hlim.eventually (lt_mem_nhds hpos)
  set σ : ℕ → ℝ≥0 := fun m => (S m ω).toNNReal with hσ
  have hσS : ∀ m, ((σ m : ℝ≥0) : ℝ≥0∞) = S m ω := fun m => ENNReal.coe_toNNReal (hlt m).ne_top
  set v : ℕ → ℝ≥0 := fun m => min t (ldy m (σ m)) with hv
  -- eventually the step is the trace at `v m`
  have hstep : ∀ᶠ m in atTop, step X S t m ω = (X ω).η (v m) := by
    filter_upwards [hev] with m hm
    have hpos' : 0 < σ m := ENNReal.toNNReal_pos hm.ne' (hlt m).ne_top
    have hvT : ((v m : ℝ≥0) : ℝ≥0∞) < T := by
      have h1 : v m < σ m := lt_of_le_of_lt (min_le_right _ _) (ldy_lt hpos')
      exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 h1) ((hσS m).le.trans (hlt m).le)
    have hc : 0 < S m ω ∧ S m ω < ⊤ := ⟨hm, (hlt m).trans_le le_top⟩
    simp only [step, hc, and_self, ↓reduceIte]
    exact traceAt_kpath hgen hw hw0 hvT
  refine Tendsto.congr' (EventuallyEq.symm hstep) ?_
  have hsq : ∀ᶠ m in atTop, ((σ m : ℝ) - 1 / 2 ^ m ≤ ldy m (σ m)) ∧ ldy m (σ m) < σ m := by
    filter_upwards [hev] with m hm
    have hpos' : 0 < σ m := ENNReal.toNNReal_pos hm.ne' (hlt m).ne_top
    have h1 := le_ldy_add (m := m) hpos'
    have h1' : (σ m : ℝ) ≤ (ldy m (σ m) : ℝ) + 1 / 2 ^ m := by
      have := NNReal.coe_le_coe.2 h1
      simpa using this
    exact ⟨by linarith, ldy_lt hpos'⟩
  by_cases htT : (t : ℝ≥0∞) < T
  · -- eventually `v m = t`
    obtain ⟨t', ht', ht'T⟩ := exists_between htT
    have ht'top : t' ≠ ⊤ := (ht'T.trans_le le_top).ne
    set t'' := t'.toNNReal
    have ht'' : t < t'' := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal ht'top]; exact ht'
    have h1 : ∀ᶠ m in atTop, t'' < σ m := by
      filter_upwards [hlim.eventually (lt_mem_nhds ht'T)] with m hm
      rw [← ENNReal.coe_lt_coe, hσS m, ENNReal.coe_toNNReal ht'top]; exact hm
    have hgap : (0 : ℝ) < (t'' : ℝ) - t := by
      have := NNReal.coe_lt_coe.2 ht''; linarith
    have h2 : ∀ᶠ m in atTop, (1 / 2 ^ m : ℝ) < (t'' : ℝ) - t :=
      tendsto_inv_two_pow.eventually (gt_mem_nhds hgap)
    have hvt : ∀ᶠ m in atTop, (X ω).η (v m) = (X ω).η t := by
      filter_upwards [h1, h2, hsq] with m hm1 hm2 hm3
      have hm1' : (t'' : ℝ) < σ m := NNReal.coe_lt_coe.2 hm1
      have hle : t ≤ ldy m (σ m) := by
        have : (t : ℝ) ≤ ldy m (σ m) := by linarith [hm3.1]
        exact_mod_cast this
      simp only [hv, min_eq_left hle]
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hvt)
  · -- the lifetime is finite and the trace is frozen after it
    rw [not_lt] at htT
    have hTtop : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top htT
    set L := T.toNNReal with hL
    have hLT : ((L : ℝ≥0) : ℝ≥0∞) = T := ENNReal.coe_toNNReal hTtop
    have hσL : Tendsto σ atTop (𝓝 L) := (ENNReal.tendsto_toNNReal hTtop).comp hlim
    have hvl : ∀ᶠ m in atTop, v m = ldy m (σ m) := by
      filter_upwards [hsq] with m hm
      have h1 : ldy m (σ m) ≤ t := by
        have h2 : ((ldy m (σ m) : ℝ≥0) : ℝ≥0∞) < T :=
          lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hm.2) ((hσS m).le.trans (hlt m).le)
        exact_mod_cast (h2.trans_le htT).le
      simp only [hv, min_eq_right h1]
    have hvL : Tendsto v atTop (𝓝 L) := by
      refine Tendsto.congr' (EventuallyEq.symm hvl) ?_
      rw [← NNReal.tendsto_coe]
      have hσL' : Tendsto (fun m => (σ m : ℝ)) atTop (𝓝 (L : ℝ)) := NNReal.tendsto_coe.2 hσL
      have hlow : Tendsto (fun m => (σ m : ℝ) - 1 / 2 ^ m) atTop (𝓝 (L : ℝ)) := by
        simpa using hσL'.sub tendsto_inv_two_pow
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hσL' ?_ ?_
      · filter_upwards [hsq] with m hm using hm.1
      · filter_upwards [hsq] with m hm using (NNReal.coe_lt_coe.2 hm.2).le
    have hmem : ∀ᶠ m in atTop, v m ∈ {s : ℝ≥0 | (s : ℝ≥0∞) ≤ T} := by
      filter_upwards [hsq, hvl] with m hm hm'
      show ((v m : ℝ≥0) : ℝ≥0∞) ≤ T
      rw [hm']
      exact (lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hm.2) ((hσS m).le.trans (hlt m).le)).le
    have hc : ContinuousWithinAt (X ω).η {s : ℝ≥0 | (s : ℝ≥0∞) ≤ T} L :=
      hgen.2.1 L (show ((L : ℝ≥0) : ℝ≥0∞) ≤ T from hLT.le)
    have hη := hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hvL, hmem⟩)
    rw [hfr t htT]
    exact hη

/-! ### Null sets and almost sure versions -/

/-- **A measurable function almost surely equal to one known for `G` is known for `G`**, when `G`
contains the null sets. -/
theorem measurable_of_ae_eq {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} (hG : G ≤ mΩ)
    (hnull : ∀ N : Set Ω, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[G] N)
    {β : Type*} [MeasurableSpace β] {f g : Ω → β} (hf : Measurable[mΩ] f) (hg : Measurable[G] g)
    (hfg : f =ᵐ[P] g) : Measurable[G] f := by
  intro B hB
  have hs : MeasurableSet[mΩ] (f ⁻¹' B) := hf hB
  have hs' : MeasurableSet[G] (g ⁻¹' B) := hg hB
  have hd : P {ω | f ω ≠ g ω} = 0 := ae_iff.1 hfg
  have hN1 : MeasurableSet[G] (f ⁻¹' B \ g ⁻¹' B) :=
    hnull _ (hs.diff (hG _ hs')) (measure_mono_null
      (fun ω (hω : ω ∈ f ⁻¹' B \ g ⁻¹' B) (h : f ω = g ω) => hω.2 (show g ω ∈ B from h ▸ hω.1)) hd)
  have hN2 : MeasurableSet[G] (g ⁻¹' B \ f ⁻¹' B) :=
    hnull _ ((hG _ hs').diff hs) (measure_mono_null
      (fun ω (hω : ω ∈ g ⁻¹' B \ f ⁻¹' B) (h : f ω = g ω) => hω.2 (show f ω ∈ B from h ▸ hω.1)) hd)
  have e : f ⁻¹' B = (g ⁻¹' B \ (g ⁻¹' B \ f ⁻¹' B)) ∪ (f ⁻¹' B \ g ⁻¹' B) := by
    ext ω
    by_cases h1 : f ω ∈ B <;> by_cases h2 : g ω ∈ B <;> simp [h1, h2]
  rw [e]
  exact (hs'.diff hN2).union hN1

/-- The usual augmentation of the driving filtration gives null sets to every stopped σ-algebra. -/
theorem null_stop {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {w : Word} {X : Ω → Stage}
    (r : RecordedDrive w X) {S : Ω → ℝ≥0∞} (hS : IsStoppingTime (driveInfo P w X r) S)
    {N : Set Ω} (hN : MeasurableSet N) (h0 : P N = 0) : MeasurableSet[hS.measurableSpace] N := by
  have hnull : ∀ (M : Set Ω), MeasurableSet M → P M = 0 → ∀ t,
      MeasurableSet[driveInfo P w X r t] M := fun M hM hM0 t =>
    InteractingSLE.Ito.measurableSet_usualAugmentation_of_null hM hM0 t
  refine ⟨(le_iSup (fun i => driveInfo P w X r i) 0) _ (hnull N hN h0 0), fun i => ?_⟩
  exact hnull _ (hN.inter ((driveInfo P w X r).le i _ (hS i)))
    (measure_mono_null inter_subset_left h0) i

theorem measurable_stop {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓓 : Filtration ℝ≥0 mΩ}
    {S : Ω → ℝ≥0∞} (hS : IsStoppingTime 𝓓 S) : Measurable[hS.measurableSpace] S := by
  refine measurable_of_Iic fun x => ?_
  induction x using ENNReal.recTopCoe with
  | top =>
    have e : S ⁻¹' Iic ⊤ = univ := by ext ω; simp
    rw [e]
    exact MeasurableSet.univ
  | coe y => exact hS.measurableSet_le' y

/-! ### The chord at the end -/

/-- The stage with the same lifetime and trace and a zero drive. -/
def bare {Ω : Type} (X : Ω → Stage) (ω : Ω) : Stage :=
  { toDrive := { W := fun _ => 0, V := fun _ _ _ => 0, life := (X ω).life }, η := (X ω).η }

attribute [local instance] IGBlueprint.Lib.PathMeasurable.sph_borel

open scoped Classical in
/-- **The chord from a σ-algebra knowing the trace and the lifetime up to null sets.** -/
theorem path_of_known {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (hG : G ≤ mΩ) (hnull : ∀ N : Set Ω, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[G] N)
    {X : Ω → Stage} (hXm : Measurable[mΩ] X) (hgen : ∀ᵐ ω ∂P, (X ω).generated)
    (hη : ∀ t : ℝ≥0, Measurable[G] fun ω => (X ω).η t)
    (hlife : Measurable[G] fun ω => (X ω).life) :
    ∃ Z : Ω → Curve, Measurable[G] Z ∧ ∀ᵐ ω ∂P, Z ω = (X ω).path := by
  have hcont : Measurable[G] fun ω => decide (Continuous (X ω).η) := by
    have hf : Measurable[mΩ] fun ω => decide (Continuous (X ω).η) :=
      (measurable_snd.comp (measurable_snd.comp IGBlueprint.Lib.PathMeasurable.measurable_obs)).comp
        hXm
    have hc : Measurable[G] fun _ : Ω => true := @measurable_const _ _ _ G true
    refine measurable_of_ae_eq hG hnull hf hc ?_
    filter_upwards [hgen] with ω hω
    simp [IGBlueprint.Lib.N4_3Start.eta_continuous hω]
  have hdrive : Measurable[G] fun ω => (bare X ω).toDrive := by
    have hobs : Measurable[G] fun ω => ((bare X ω).W, (bare X ω).V, (bare X ω).life,
        decide (Continuous (bare X ω).W ∧ ∀ s i, Continuous ((bare X ω).V s i))) := by
      have hd : Measurable[G] fun ω =>
          decide (Continuous (bare X ω).W ∧ ∀ s i, Continuous ((bare X ω).V s i)) := by
        have e : (fun ω => decide (Continuous (bare X ω).W ∧ ∀ s i, Continuous ((bare X ω).V s i))) =
            fun _ => decide (Continuous (fun _ : ℝ≥0 => (0 : ℝ)) ∧
              ∀ (s : Side) (i : ℕ), Continuous (fun _ : ℝ≥0 => (0 : ℝ))) := rfl
        rw [e]
        exact @measurable_const _ _ _ G _
      exact (@measurable_const _ _ _ G _).prodMk ((@measurable_const _ _ _ G _).prodMk
        (hlife.prodMk hd))
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    exact hobs ht
  have hetaf : Measurable[G] fun ω => (bare X ω).η := @measurable_pi_iff _ _ _ G _ _ |>.2 hη
  have hbare : Measurable[G] (bare X) := by
    have hobs : Measurable[G] fun ω => ((bare X ω).toDrive, (bare X ω).η,
        decide (Continuous (bare X ω).η)) := hdrive.prodMk (hetaf.prodMk hcont)
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    exact hobs ht
  refine ⟨fun ω => Curve.ofRaw (IGBlueprint.Lib.PathMeasurable.raw (bare X ω)), ?_, ?_⟩
  · exact IGBlueprint.Lib.PathMeasurable.measurable_path'.comp hbare
  · filter_upwards [hgen] with ω hω
    rw [IGBlueprint.Lib.PathMeasurable.path_eq_raw
      (IGBlueprint.Lib.PathMeasurable.good_of_generated hω)]
    rfl

/-- The trace at time `t` and the lifetime are known for a σ-algebra above the stopped σ-algebras. -/
theorem known_trace {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word}
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
    (hC : SignedCoupling q w P F X B h) (hXm : Measurable[mΩ] X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    (S : ℕ → Ω → ℝ≥0∞) (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life))
    (hG : G ≤ mΩ) (hnull : ∀ N : Set Ω, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[G] N)
    (hle : ∀ n, (hS n).measurableSpace ≤ G) :
    (∀ t : ℝ≥0, Measurable[G] fun ω => (X ω).η t) ∧ Measurable[G] fun ω => (X ω).life := by
  have hgood : ∀ᵐ ω ∂P, ((X ω).toDrive.frozen w ∧ (X ω).generated) ∧
      (InteractingSLE.IsGeneratingTrace (X ω).W (X ω).life (X ω).η ∧
        ContinuousOn (X ω).W {s | (s : ℝ≥0∞) < (X ω).life} ∧ (X ω).W 0 = 0) ∧
      (∀ n, S n ω < (X ω).life) ∧ Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life) := by
    filter_upwards [hfg, IGBlueprint.Lib.N2_2FieldB.ae_path hC, ae_all_iff.2 hSl, hSt]
      with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨fun t => ?_, ?_⟩
  · have hst : ∀ m, Measurable[G] fun ω => step X S t m ω := fun m =>
      (measurable_dyadicStep (hS m)
        (Y := fun v ω => InteractingSLE.LP.traceAt v (IGBlueprint.Lib.N2_2Integrand.kpath X v ω))
        (fun v => (InteractingSLE.LP.measurable_traceAt v).comp
          (IGBlueprint.Lib.N2_2Integrand.measurable_kpath r v)) m t).mono (hle m) le_rfl
    have hlim : Measurable[G] fun ω => limUnder atTop fun m => step X S t m ω := by
      let _ : MeasurableSpace Ω := G
      exact (StronglyMeasurable.limUnder fun m => (hst m).stronglyMeasurable).measurable
    refine measurable_of_ae_eq hG hnull
      ((IGBlueprint.Lib.PathMeasurable.measurable_eta_at t).comp hXm) hlim ?_
    filter_upwards [hgood] with ω hω
    obtain ⟨⟨-, hgen⟩, ⟨hg, hw, hw0⟩, hlt, hlim'⟩ := hω
    exact ((tendsto_step hg hw hw0 hgen.2.2.1 hlt hlim' t).limUnder_eq).symm
  · have hm : ∀ n, Measurable[G] (S n) := fun n => (measurable_stop (hS n)).mono (hle n) le_rfl
    have hsup : Measurable[G] fun ω => ⨆ n, S n ω := by
      let _ : MeasurableSpace Ω := G
      exact Measurable.iSup hm
    refine measurable_of_ae_eq hG hnull
      ((IGBlueprint.Lib.PathMeasurable.measurable_life).comp hXm) hsup ?_
    filter_upwards [hSt] with ω hω
    exact tendsto_nhds_unique hω (tendsto_atTop_iSup (monotone_nat_of_le_succ fun n => hmono n ω))

/-- **The chord is known at the end of an announcing sequence**, up to a null set. -/
theorem exists_path_measurable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word}
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
    (hC : SignedCoupling q w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    (S : ℕ → Ω → ℝ≥0∞) (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life)) :
    ∃ Z : Ω → Curve, Measurable[⨆ n, (hS n).measurableSpace] Z ∧ ∀ᵐ ω ∂P, Z ω = (X ω).path := by
  have hGle : (⨆ n, (hS n).measurableSpace) ≤ mΩ := iSup_le fun n => (hS n).measurableSpace_le
  have hle : ∀ n, (hS n).measurableSpace ≤ ⨆ n, (hS n).measurableSpace := fun n =>
    le_iSup (fun n => (hS n).measurableSpace) n
  have hnull : ∀ N : Set Ω, MeasurableSet[mΩ] N → P N = 0 →
      MeasurableSet[⨆ n, (hS n).measurableSpace] N := fun N hN h0 =>
    hle 0 _ (null_stop r (hS 0) hN h0)
  obtain ⟨hη, hlife⟩ := known_trace hC hXm hfg r S hS hmono hSl hSt hGle hnull hle
  exact path_of_known hGle hnull hXm (hfg.mono fun ω h => h.2) hη hlife

/-! ### The remaining limit data: the conditional mean at the end -/

open IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5M

/-- **The conditional mean at the end**: along every announcing sequence of a signed coupling, the
conditional mean of the field given the σ-algebra at the end is the pairing with `M(chord)`. -/
def MeanAtEnd (k : ℝ) (w : Word) (M : Curve → ℂ → ℝ) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Stage)
    (B : ℝ≥0 → Ω → ℝ) (h : Ω → HField), SignedCoupling k w P F X B h → Measurable X →
    (∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) →
    ∀ (r : RecordedDrive w X) (S : ℕ → Ω → ℝ≥0∞)
    (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n)), (∀ n, S n ≤ S (n + 1)) →
    (∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life) →
    (∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life)) →
    ∀ Φ : HTest, P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] =ᵐ[P]
      fun ω => ∫ z, M (X ω).path z * Φ z

theorem limitData3_of_mean {k : ℝ} {w : Word} {M : Curve → ℂ → ℝ} (hM : MeanAtEnd k w M) :
    LimitData3 k w M := by
  intro Ω mΩ P F X B h hC hXm hfg r S hS hmono hSl hSt
  exact ⟨exists_path_measurable hC hXm hfg r S hS hmono hSl hSt,
    hM P F X B h hC hXm hfg r S hS hmono hSl hSt⟩

/-- **(C2) of node 4.5** from a measurable mean pairing, `TraceCov`, `MeanAtEnd` and the pocket
means. -/
theorem C2_of_mean {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) (hT : TraceCov)
    (h : ∃ M : Curve → ℂ → ℝ,
      (∀ Φ : HTest, Measurable fun c => ∫ z, M c z * Φ z) ∧ MeanAtEnd k w M ∧
      ∀ᵐ c ∂(paired k w).map Prod.fst, LocallyIntegrableOn (M c) (points hWin) ∧
        ∀ p : Pocket, p.eligible w c → PointMean k w p (M c)) :
    Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w) := by
  obtain ⟨M, hmeas, hL, hM⟩ := h
  exact C2_of_limit3 hk hw hT ⟨M, hmeas, limitData3_of_mean hL, hM⟩

end IGBlueprint.Lib.N4_5N
