import IGBlueprint.Lib.N27_1RecWitness
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N27_1HitMeas
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N20_1R
import IGBlueprint.Lib.N20_0RecordMeas

/-! Node 27.1 (board draft, igc-c2): **radial-clock stops.**

After a stop `σ`, the next stop runs the radial clock of the inward path at `σ` until the radial
tip meets a target. The target is given by a distance function `G (σ, frozen ray at σ)` in disc
coordinates. The clock is truncated at `L (σ, frozen ray at σ)`, and runs only on an event `A`
of the frozen state:

  `next σ A G L b = σ b + (if (σ b, b.absolute (σ b)) ∈ A then sInf (clockSet …) else 0)`.

`clockSet` reads the tip only at rational radial times, through Lib's measurable tip
`N20_1T.tipM`, and only approximately (`G < 1/(m+1)`). So:

* `measurable_next`: on `Good`, `next` is measurable whenever `σ`, `A`, `G` and `L` are;
* `mem_clockSet_congr`: the membership of `c` reads only the inward driver on `[0, c]`
  (`DiskCongr.tipM_congr`). No regularity of a frozen chain beyond its freezing time is used;
* `clockSet_eq_Ici`: when the inward path is generated and the target is first met at `κ ≤ L`,
  continuously in the radial time, the set is exactly `Ici κ`. Hence the clock is `κ`;
* `ChainStop`, `chainStop_next`: measurable on `Good`, read through freezing, and with a frozen
  witness at every time. These three properties pass from `σ` to `next σ`, given `clockSet = Ici κ`
  on `A` almost surely. `ChainStop.recordStop` gives the record stop; `chainStop_of_galm` starts the
  induction from a Galmarino stop such as a plane hitting stop (`HitMeas`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace RadStop

/-- The frozen state at a stop. -/
def frz (σ : PlaneRay → ℝ) (b : PlaneRay) : ℝ × PlaneRay := (σ b, b.absolute (σ b))

/-- The admissible radial clocks: past the truncation, or past approximate hits of the target at
rational radial times. -/
def clockSet (σ : PlaneRay → ℝ) (G : ℝ × PlaneRay → ℂ → ℝ) (L : ℝ × PlaneRay → ℝ)
    (b : PlaneRay) : Set ℝ :=
  {c | 0 ≤ c ∧ (L (frz σ b) ≤ c ∨ ∀ m : ℕ, ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ c ∧
    G (frz σ b) (N20_1T.tipM (q : ℝ).toNNReal (b.inward (σ b)).W) < 1 / ((m : ℝ) + 1))}

open Classical in
/-- The radial clock, on the event `A` of the frozen state. -/
def clock (σ : PlaneRay → ℝ) (A : Set (ℝ × PlaneRay)) (G : ℝ × PlaneRay → ℂ → ℝ)
    (L : ℝ × PlaneRay → ℝ) (b : PlaneRay) : ℝ :=
  if frz σ b ∈ A then sInf (clockSet σ G L b) else 0

/-- The next stop. -/
def next (σ : PlaneRay → ℝ) (A : Set (ℝ × PlaneRay)) (G : ℝ × PlaneRay → ℂ → ℝ)
    (L : ℝ × PlaneRay → ℝ) (b : PlaneRay) : ℝ :=
  σ b + clock σ A G L b

variable {σ : PlaneRay → ℝ} {A : Set (ℝ × PlaneRay)} {G : ℝ × PlaneRay → ℂ → ℝ}
  {L : ℝ × PlaneRay → ℝ}

/-! ### The clock set -/

theorem clockSet_mono {b : PlaneRay} {c c' : ℝ} (hc : c ∈ clockSet σ G L b) (hcc : c ≤ c') :
    c' ∈ clockSet σ G L b := by
  obtain ⟨h0, h | h⟩ := hc
  · exact ⟨h0.trans hcc, Or.inl (h.trans hcc)⟩
  · refine ⟨h0.trans hcc, Or.inr fun m => ?_⟩
    obtain ⟨q, hq0, hqc, hq⟩ := h m
    exact ⟨q, hq0, hqc.trans hcc, hq⟩

theorem max_mem_clockSet (b : PlaneRay) : max 0 (L (frz σ b)) ∈ clockSet σ G L b :=
  ⟨le_max_left _ _, Or.inl (le_max_right _ _)⟩

theorem clockSet_nonempty (b : PlaneRay) : (clockSet σ G L b).Nonempty :=
  ⟨_, max_mem_clockSet b⟩

theorem clockSet_bddBelow (b : PlaneRay) : BddBelow (clockSet σ G L b) :=
  ⟨0, fun _ h => h.1⟩

theorem sInf_clockSet_nonneg (b : PlaneRay) : 0 ≤ sInf (clockSet σ G L b) :=
  le_csInf (clockSet_nonempty b) fun _ h => h.1

theorem clock_nonneg (b : PlaneRay) : 0 ≤ clock σ A G L b := by
  unfold clock
  split_ifs
  · exact sInf_clockSet_nonneg b
  · exact le_rfl

theorem le_next (b : PlaneRay) : σ b ≤ next σ A G L b :=
  le_add_of_nonneg_right (clock_nonneg b)

theorem sInf_clockSet_le_iff (b : PlaneRay) (c : ℝ) :
    sInf (clockSet σ G L b) ≤ c ↔ ∀ k : ℕ, c + 1 / ((k : ℝ) + 1) ∈ clockSet σ G L b := by
  constructor
  · intro h k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨x, hx, hxlt⟩ := exists_lt_of_csInf_lt (clockSet_nonempty b)
      (lt_of_le_of_lt h (lt_add_of_pos_right c hk))
    exact clockSet_mono hx hxlt.le
  · intro h
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have h1 := csInf_le (clockSet_bddBelow b) (h k)
    linarith

/-! ### Measurability on `Good` -/

theorem good_cont {a : PlaneRay} (ha : a ∈ N24_5.Good) : a ∈ N20_0.planeCont :=
  ⟨⟨ha.1, ha.2.1⟩, ha.2.2⟩

theorem measurable_frz (hσ : Measurable fun e : N24_5.Good => σ e.1) :
    Measurable fun e : N24_5.Good => frz σ e.1 :=
  hσ.prodMk (N22_1.measurable_absolute_cont measurable_subtype_coe (fun e => good_cont e.2) hσ)

theorem measurable_inward_W (hσ : Measurable fun e : N24_5.Good => σ e.1) :
    Measurable fun e : N24_5.Good => (e.1.inward (σ e.1)).W :=
  N20_1R.measurable_W.comp
    (N20_0.measurable_inward_of_cont measurable_subtype_coe (fun e => good_cont e.2) hσ)

theorem measurableSet_mem_clockSet (hσ : Measurable fun e : N24_5.Good => σ e.1)
    (hG : Measurable fun z : (ℝ × PlaneRay) × ℂ => G z.1 z.2) (hL : Measurable L)
    {c : N24_5.Good → ℝ} (hc : Measurable c) :
    MeasurableSet {e : N24_5.Good | c e ∈ clockSet σ G L e.1} := by
  have hT (q : ℚ) : Measurable fun e : N24_5.Good =>
      G (frz σ e.1) (N20_1T.tipM (q : ℝ).toNNReal (e.1.inward (σ e.1)).W) :=
    hG.comp ((measurable_frz hσ).prodMk
      ((N20_1T.measurable_tipM _).comp (measurable_inward_W hσ)))
  have hset : {e : N24_5.Good | c e ∈ clockSet σ G L e.1} =
      {e : N24_5.Good | 0 ≤ c e} ∩ ({e : N24_5.Good | L (frz σ e.1) ≤ c e} ∪
        ⋂ m : ℕ, ⋃ q : ℚ, {e : N24_5.Good | 0 ≤ (q : ℝ)} ∩ ({e : N24_5.Good | (q : ℝ) ≤ c e} ∩
          {e : N24_5.Good | G (frz σ e.1) (N20_1T.tipM (q : ℝ).toNNReal (e.1.inward (σ e.1)).W) <
            1 / ((m : ℝ) + 1)})) := by
    ext e
    simp only [clockSet, mem_setOf_eq, mem_inter_iff, mem_union, mem_iInter, mem_iUnion]
  rw [hset]
  refine (measurableSet_le measurable_const hc).inter
    ((measurableSet_le (hL.comp (measurable_frz hσ)) hc).union
      (MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q =>
        (MeasurableSet.const _).inter ((measurableSet_le measurable_const hc).inter
          (measurableSet_lt (hT q) measurable_const))))

theorem measurable_sInf_clockSet (hσ : Measurable fun e : N24_5.Good => σ e.1)
    (hG : Measurable fun z : (ℝ × PlaneRay) × ℂ => G z.1 z.2) (hL : Measurable L) :
    Measurable fun e : N24_5.Good => sInf (clockSet σ G L e.1) := by
  refine measurable_of_Iic fun c => ?_
  have hset : (fun e : N24_5.Good => sInf (clockSet σ G L e.1)) ⁻¹' Iic c =
      ⋂ k : ℕ, {e : N24_5.Good | c + 1 / ((k : ℝ) + 1) ∈ clockSet σ G L e.1} := by
    ext e
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_setOf_eq]
    exact sInf_clockSet_le_iff e.1 c
  rw [hset]
  exact MeasurableSet.iInter fun k => measurableSet_mem_clockSet hσ hG hL measurable_const

theorem measurable_clock (hσ : Measurable fun e : N24_5.Good => σ e.1) (hA : MeasurableSet A)
    (hG : Measurable fun z : (ℝ × PlaneRay) × ℂ => G z.1 z.2) (hL : Measurable L) :
    Measurable fun e : N24_5.Good => clock σ A G L e.1 := by
  classical
  unfold clock
  exact Measurable.ite (measurable_frz hσ hA) (measurable_sInf_clockSet hσ hG hL) measurable_const

theorem measurable_next (hσ : Measurable fun e : N24_5.Good => σ e.1) (hA : MeasurableSet A)
    (hG : Measurable fun z : (ℝ × PlaneRay) × ℂ => G z.1 z.2) (hL : Measurable L) :
    Measurable fun e : N24_5.Good => next σ A G L e.1 :=
  hσ.add (measurable_clock hσ hA hG hL)

/-! ### Reading through freezing -/

theorem continuous_inward_W {a : PlaneRay} (hU : Continuous a.U) (s : ℝ) :
    Continuous (a.inward s).W := by
  show Continuous fun u : ℝ≥0 => a.w s - (a.U (s + u) - a.U s)
  exact continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub
    continuous_const)

/-- **Membership of `c` reads only the inward driver on `[0, c]`.** -/
theorem mem_clockSet_congr {a b : PlaneRay} (hab : frz σ b = frz σ a) {c0 : ℝ}
    (hW : ∀ u : ℝ≥0, (u : ℝ) ≤ c0 → (b.inward (σ b)).W u = (a.inward (σ a)).W u)
    (hWb : Continuous (b.inward (σ b)).W) (hWa : Continuous (a.inward (σ a)).W)
    (hga : ∀ u : ℝ≥0, (u : ℝ) ≤ c0 → diskGenerated (a.inward (σ a)).W u) {c : ℝ} (hc : c ≤ c0) :
    c ∈ clockSet σ G L b ↔ c ∈ clockSet σ G L a := by
  have htip : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ c →
      N20_1T.tipM (q : ℝ).toNNReal (b.inward (σ b)).W =
        N20_1T.tipM (q : ℝ).toNNReal (a.inward (σ a)).W := by
    intro q hq0 hqc
    have heq : EqOn (a.inward (σ a)).W (b.inward (σ b)).W (Iic (q : ℝ).toNNReal) := by
      intro u hu
      refine (hW u ?_).symm
      have hu' : (u : ℝ) ≤ ((q : ℝ).toNNReal : ℝ) := NNReal.coe_le_coe.2 hu
      rw [Real.coe_toNNReal _ hq0] at hu'
      linarith
    have hqc0 : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) ≤ c0 := by
      rw [Real.coe_toNNReal _ hq0]
      linarith
    rw [DiskCongr.tipM_congr hWb heq (hga _ hqc0), N20_1T.tipM_eq hWa (hga _ hqc0)]
  simp only [clockSet, mem_setOf_eq, hab]
  refine and_congr Iff.rfl (or_congr Iff.rfl (forall_congr' fun m => ?_))
  constructor
  · rintro ⟨q, hq0, hqc, hq⟩
    exact ⟨q, hq0, hqc, by rwa [← htip q hq0 hqc]⟩
  · rintro ⟨q, hq0, hqc, hq⟩
    exact ⟨q, hq0, hqc, by rwa [htip q hq0 hqc]⟩

/-- **The clock set is the half-line from the first meeting time**, for a path generated up to a
horizon past that time. -/
theorem clockSet_eq_Ici {a : PlaneRay} (hWa : Continuous (a.inward (σ a)).W) {h : ℝ}
    (hga : ∀ u : ℝ≥0, (u : ℝ) ≤ h → diskGenerated (a.inward (σ a)).W u) {κ : ℝ≥0}
    (hκh : (κ : ℝ) ≤ h)
    (hg0 : ∀ w, 0 ≤ G (frz σ a) w)
    (hκ : G (frz σ a) ((a.inward (σ a)).tip κ) = 0)
    (hbefore : ∀ u < κ, G (frz σ a) ((a.inward (σ a)).tip u) ≠ 0)
    (hcont : ContinuousOn (fun u : ℝ≥0 => G (frz σ a) ((a.inward (σ a)).tip u)) (Iic κ))
    (hL : (κ : ℝ) ≤ L (frz σ a)) :
    clockSet σ G L a = Ici (κ : ℝ) := by
  set φ : ℝ≥0 → ℝ := fun u => G (frz σ a) ((a.inward (σ a)).tip u) with hφ
  have htipM : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ h →
      N20_1T.tipM (q : ℝ).toNNReal (a.inward (σ a)).W = (a.inward (σ a)).tip (q : ℝ).toNNReal := by
    intro q hq0 hqh
    refine N20_1T.tipM_eq hWa (hga _ ?_)
    rw [Real.coe_toNNReal _ hq0]
    exact hqh
  ext c
  simp only [clockSet, mem_setOf_eq, mem_Ici]
  constructor
  · rintro ⟨h0, hLc | hall⟩
    · exact hL.trans hLc
    · by_contra hlt
      push_neg at hlt
      have hcκ : c.toNNReal < κ := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0]
        exact hlt
      have hsub : Icc (0 : ℝ≥0) c.toNNReal ⊆ Iic κ := fun u hu => hu.2.trans hcκ.le
      obtain ⟨u0, hu0, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := c.toNNReal)).exists_isMinOn
        ⟨0, le_rfl, zero_le⟩ (hcont.mono hsub)
      have hpos : 0 < φ u0 :=
        lt_of_le_of_ne (hg0 _) (Ne.symm (hbefore u0 (lt_of_le_of_lt hu0.2 hcκ)))
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      obtain ⟨q, hq0, hqc, hq⟩ := hall m
      rw [htipM q hq0 (by linarith)] at hq
      have hqI : (q : ℝ).toNNReal ∈ Icc (0 : ℝ≥0) c.toNNReal :=
        ⟨zero_le, Real.toNNReal_le_toNNReal hqc⟩
      have h1 : φ u0 ≤ φ (q : ℝ).toNNReal := isMinOn_iff.1 hmin _ hqI
      have h2 : φ (q : ℝ).toNNReal < 1 / ((m : ℝ) + 1) := hq
      linarith
  · intro hκc
    refine ⟨le_trans κ.2 hκc, Or.inr fun m => ?_⟩
    have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
    have hψ : ContinuousWithinAt (fun r : ℝ => φ r.toNNReal) (Icc 0 (κ : ℝ)) (κ : ℝ) := by
      have hc1 : ContinuousWithinAt φ (Iic κ) ((κ : ℝ).toNNReal) := by
        rw [Real.toNNReal_coe]
        exact hcont κ (mem_Iic.2 le_rfl)
      refine hc1.comp continuous_real_toNNReal.continuousWithinAt ?_
      intro r hr
      show r.toNNReal ≤ κ
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]
      exact hr.2
    obtain ⟨δ, hδ, hδε⟩ := Metric.continuousWithinAt_iff.1 hψ _ hε
    have hφκ : φ ((κ : ℝ).toNNReal) = 0 := by
      rw [Real.toNNReal_coe]
      exact hκ
    obtain ⟨q, hq0, hqκ, hqd⟩ : ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ κ ∧ dist (q : ℝ) κ < δ := by
      rcases eq_or_lt_of_le (NNReal.coe_nonneg κ) with h0 | h0
      · refine ⟨0, by simp, by rw [← h0]; simp, ?_⟩
        rw [← h0]
        simpa using hδ
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (sub_lt_self (κ : ℝ) hδ) h0)
        refine ⟨q, le_trans (le_max_right _ _) hq1.le, hq2.le, ?_⟩
        rw [Real.dist_eq, abs_sub_lt_iff]
        constructor
        · linarith
        · linarith [le_max_left ((κ : ℝ) - δ) 0]
    have hd : dist (φ (q : ℝ).toNNReal) (φ (κ : ℝ).toNNReal) < 1 / ((m : ℝ) + 1) :=
      hδε ⟨hq0, hqκ⟩ hqd
    rw [hφκ, Real.dist_eq, sub_zero] at hd
    refine ⟨q, hq0, hqκ.trans hκc, ?_⟩
    rw [htipM q hq0 (hqκ.trans hκh)]
    exact lt_of_abs_lt hd

theorem sInf_clockSet_of_eq {a : PlaneRay} {κ : ℝ≥0} (h : clockSet σ G L a = Ici (κ : ℝ)) :
    sInf (clockSet σ G L a) = κ := by
  rw [h, csInf_Ici]

theorem frz_absolute {a : PlaneRay} {t : ℝ} (hσt : σ a ≤ t) (hσabs : σ (a.absolute t) = σ a) :
    frz σ (a.absolute t) = frz σ a := by
  unfold frz
  rw [hσabs, Galmarino.absolute_absolute_of_le hσt]

/-- **Membership read through freezing**, for a ray frozen at `T` whose inward path at the stop is
generated up to `T`. -/
theorem mem_clockSet_absolute {a : PlaneRay} {t T : ℝ} (ha : a ∈ N24_5.Good) (hσt : σ a ≤ t)
    (hσabs : σ (a.absolute t) = σ a) (hfr : ∀ s, T ≤ s → a.absolute s = a)
    (hgen : ∀ u : ℝ≥0, σ a + u ≤ T → diskGenerated (a.inward (σ a)).W u) {c : ℝ}
    (hc : c ≤ t - σ a) :
    c ∈ clockSet σ G L (a.absolute t) ↔ c ∈ clockSet σ G L a := by
  by_cases hTt : T ≤ t
  · rw [hfr t hTt]
  · push_neg at hTt
    have hW : ∀ u : ℝ≥0, (u : ℝ) ≤ t - σ a →
        ((a.absolute t).inward (σ (a.absolute t))).W u = (a.inward (σ a)).W u := by
      intro u hu
      rw [hσabs]
      exact StopAgree.inward_W_absolute (by linarith)
    exact mem_clockSet_congr (frz_absolute hσt hσabs) hW
      (continuous_inward_W (HitMeas.absolute_mem_good ha t).1 _) (continuous_inward_W ha.1 _)
      (fun u hu => hgen u (by linarith)) hc

/-- **`next` is read through freezing.** -/
theorem next_absolute {a : PlaneRay} {t T : ℝ} (ha : a ∈ N24_5.Good)
    (hσt : σ a ≤ t) (hσabs : σ (a.absolute t) = σ a) (hfr : ∀ s, T ≤ s → a.absolute s = a)
    (hgen : ∀ u : ℝ≥0, σ a + u ≤ T → diskGenerated (a.inward (σ a)).W u)
    (hS : frz σ a ∈ A → ∃ κ : ℝ≥0, clockSet σ G L a = Ici (κ : ℝ))
    (hnt : next σ A G L a ≤ t) : next σ A G L (a.absolute t) = next σ A G L a := by
  classical
  have hfrz := frz_absolute hσt hσabs
  unfold next clock
  rw [hfrz, hσabs]
  split_ifs with hA
  · obtain ⟨κ, hκ⟩ := hS hA
    have hnt' : σ a + κ ≤ t := by
      have := hnt
      unfold next clock at this
      rw [if_pos hA, sInf_clockSet_of_eq hκ] at this
      exact this
    rw [sInf_clockSet_of_eq hκ]
    congr 1
    have hmem : ∀ c ≤ t - σ a, (c ∈ clockSet σ G L (a.absolute t) ↔ (κ : ℝ) ≤ c) := by
      intro c hc
      rw [mem_clockSet_absolute ha hσt hσabs hfr hgen hc, hκ, mem_Ici]
    refine le_antisymm (csInf_le (clockSet_bddBelow _) ((hmem κ (by linarith)).2 le_rfl)) ?_
    refine le_csInf (clockSet_nonempty _) fun c hc => ?_
    by_cases hct : c ≤ t - σ a
    · exact (hmem c hct).1 hc
    · linarith
  · rfl

/-- The almost sure regularity used of a ray: continuous, frozen at some `T`, with inward path at
the stop generated up to `T`. -/
def Frozen (σ : PlaneRay → ℝ) (a : PlaneRay) : Prop :=
  a ∈ N24_5.Good ∧ ∃ T : ℝ, (∀ s, T ≤ s → a.absolute s = a) ∧
    ∀ u : ℝ≥0, σ a + u ≤ T → diskGenerated (a.inward (σ a)).W u

/-- **A frozen witness for `next`.** -/
theorem witness_next {P : Measure PlaneRay} (hσ : Measurable fun e : N24_5.Good => σ e.1)
    (hA : MeasurableSet A) (hG : Measurable fun z : (ℝ × PlaneRay) × ℂ => G z.1 z.2)
    (hL : Measurable L)
    (hpast : ∀ᵐ a ∂P, ∀ t, σ a ≤ t → σ (a.absolute t) = σ a)
    (hgood : ∀ᵐ a ∂P, Frozen σ a)
    (hS : ∀ᵐ a ∂P, frz σ a ∈ A → ∃ κ : ℝ≥0, clockSet σ G L a = Ici (κ : ℝ)) {t : ℝ}
    (hw : RecWitness.Witness P σ t) : RecWitness.Witness P (next σ A G L) t := by
  classical
  obtain ⟨B, hB, hiff⟩ := hw
  let E : Set N24_5.Good := {e | frz σ e.1 ∈ A → t - σ e.1 ∈ clockSet σ G L e.1}
  have hE : MeasurableSet E := by
    have h1 : E = (fun e : N24_5.Good => frz σ e.1) ⁻¹' Aᶜ ∪
        {e : N24_5.Good | t - σ e.1 ∈ clockSet σ G L e.1} := by
      ext e
      simp only [E, mem_setOf_eq, mem_union, mem_preimage, mem_compl_iff]
      tauto
    rw [h1]
    exact (measurable_frz hσ hA.compl).union
      (measurableSet_mem_clockSet hσ hG hL (measurable_const.sub hσ))
  refine ⟨B ∩ Subtype.val '' E, hB.inter (MeasurableSet.subtype_image N24_5.measurableSet_good hE),
    ?_⟩
  filter_upwards [hiff, hpast, hgood, hS] with a hia hpa hga hSa
  obtain ⟨hgA, T, hfr, hgen⟩ := hga
  have hb := HitMeas.absolute_mem_good hgA t
  have hmemE : a.absolute t ∈ Subtype.val '' E ↔ (⟨a.absolute t, hb⟩ : N24_5.Good) ∈ E := by
    constructor
    · rintro ⟨e, he, hea⟩
      have : e = ⟨a.absolute t, hb⟩ := Subtype.ext hea
      rw [← this]
      exact he
    · intro h
      exact ⟨_, h, rfl⟩
  rw [mem_inter_iff, hmemE, ← hia]
  constructor
  · intro hnt
    have hσt : σ a ≤ t := (le_next a).trans hnt
    refine ⟨hσt, show frz σ (a.absolute t) ∈ A → t - σ (a.absolute t) ∈
      clockSet σ G L (a.absolute t) from fun hA' => ?_⟩
    have hσabs := hpa t hσt
    rw [frz_absolute hσt hσabs] at hA'
    obtain ⟨κ, hκ⟩ := hSa hA'
    rw [hσabs, mem_clockSet_absolute hgA hσt hσabs hfr hgen le_rfl, hκ, mem_Ici]
    unfold next clock at hnt
    rw [if_pos hA', sInf_clockSet_of_eq hκ] at hnt
    linarith
  · rintro ⟨hσt, hE'⟩
    have hσabs := hpa t hσt
    have hfrz := frz_absolute hσt hσabs
    unfold next clock
    split_ifs with hA'
    · obtain ⟨κ, hκ⟩ := hSa hA'
      have h1 : t - σ (a.absolute t) ∈ clockSet σ G L (a.absolute t) :=
        (show frz σ (a.absolute t) ∈ A → t - σ (a.absolute t) ∈ clockSet σ G L (a.absolute t)
          from hE') (by rw [hfrz]; exact hA')
      rw [hσabs, mem_clockSet_absolute hgA hσt hσabs hfr hgen le_rfl, hκ, mem_Ici] at h1
      rw [sInf_clockSet_of_eq hκ]
      linarith
    · linarith

/-! ### Chain stops -/

/-- A stop of the chain: measurable on `Good`, read through freezing, with frozen witnesses. -/
structure ChainStop (P : Measure PlaneRay) (τ : PlaneRay → ℝ) : Prop where
  meas : Measurable fun e : N24_5.Good => τ e.1
  past : ∀ᵐ a ∂P, ∀ t, τ a ≤ t → τ (a.absolute t) = τ a
  wit : ∀ t, RecWitness.Witness P τ t

theorem ChainStop.recordStop {P : Measure PlaneRay} (h : ChainStop P σ)
    (hc : ∀ᵐ a ∂P, a ∈ N24_5.Good) : RecordStop P PlaneRay.absolute σ :=
  RecWitness.recordStop_of_witness (hc.mono fun _ ha => good_cont ha) h.wit

theorem chainStop_of_galm {P : Measure PlaneRay} (hm : Measurable fun e : N24_5.Good => σ e.1)
    (hG : ∀ᵐ a ∂P, a ∈ N24_5.Good ∧ Galmarino.Galm σ a) : ChainStop P σ := by
  refine ⟨hm, hG.mono fun a ha t ht => (ha.2 t).1 ht, fun t => ?_⟩
  refine ⟨Subtype.val '' {e : N24_5.Good | σ e.1 ≤ t},
    MeasurableSet.subtype_image N24_5.measurableSet_good (measurableSet_le hm measurable_const), ?_⟩
  filter_upwards [hG] with a ha
  have hb := HitMeas.absolute_mem_good ha.1 t
  constructor
  · intro hat
    exact ⟨⟨a.absolute t, hb⟩, (show σ (a.absolute t) ≤ t by rw [(ha.2 t).1 hat]; exact hat), rfl⟩
  · rintro ⟨e, he, hea⟩
    by_contra hlt
    push_neg at hlt
    have h1 := (ha.2 t).2 hlt
    have h2 : σ e.1 ≤ t := he
    rw [hea] at h2
    linarith

/-- **The next stop of a chain stop is a chain stop.** -/
theorem chainStop_next {P : Measure PlaneRay} (h : ChainStop P σ) (hA : MeasurableSet A)
    (hG : Measurable fun z : (ℝ × PlaneRay) × ℂ => G z.1 z.2) (hL : Measurable L)
    (hgood : ∀ᵐ a ∂P, Frozen σ a)
    (hS : ∀ᵐ a ∂P, frz σ a ∈ A → ∃ κ : ℝ≥0, clockSet σ G L a = Ici (κ : ℝ)) :
    ChainStop P (next σ A G L) := by
  refine ⟨measurable_next h.meas hA hG hL, ?_,
    fun t => witness_next h.meas hA hG hL h.past hgood hS (h.wit t)⟩
  filter_upwards [h.past, hgood, hS] with a hpa hga hSa
  intro t hnt
  have hσt : σ a ≤ t := (le_next a).trans hnt
  obtain ⟨hgA, T, hfr, hgen⟩ := hga
  exact next_absolute hgA hσt (hpa t hσt) hfr hgen hSa hnt

end RadStop

end IGBlueprint.Lib.N27_1
