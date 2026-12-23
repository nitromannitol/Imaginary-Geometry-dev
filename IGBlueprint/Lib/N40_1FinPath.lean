import IGBlueprint.Lib.N40_1FinEv
import IGBlueprint.Lib.N40_1FinOk

/-!
# Node 40.1: almost sure convergence of the drivers and of the tips
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin

/-! ### The modulus -/

/-- One difference in the modulus. -/
def dif (m : ℕ) (f : ℝ≥0 → ℝ) (p : ℚ × ℚ) : ℝ :=
  if |(p.1 : ℝ) - p.2| ≤ 1 / ((m : ℝ) + 1) then |f (p.1 : ℝ).toNNReal - f (p.2 : ℝ).toNNReal| else 0

/-- The modulus over rational pairs. -/
def mdl (m : ℕ) (f : ℝ≥0 → ℝ) : ℝ := ⨆ p : ℚ × ℚ, dif m f p

theorem dif_bdd {f : ℝ≥0 → ℝ} {C : ℝ} (hC : ∀ s, |f s| ≤ C) (m : ℕ) : BddAbove (range (dif m f)) := by
  refine ⟨C + C, ?_⟩
  rintro _ ⟨p, rfl⟩
  have h0 := (abs_nonneg _).trans (hC 0)
  unfold dif
  split_ifs
  · exact (abs_sub _ _).trans (add_le_add (hC _) (hC _))
  · linarith

theorem le_mdl {f : ℝ≥0 → ℝ} {C : ℝ} (hC : ∀ s, |f s| ≤ C) {m : ℕ} {p q : ℚ}
    (h : |(p : ℝ) - q| ≤ 1 / ((m : ℝ) + 1)) : |f (p : ℝ).toNNReal - f (q : ℝ).toNNReal| ≤ mdl m f := by
  have h1 := le_ciSup (dif_bdd hC m) (p, q)
  rwa [dif, ite_eq_left h] at h1

theorem dist_toNNReal_le (a b : ℝ) : dist a.toNNReal b.toNNReal ≤ |a - b| := by
  rw [NNReal.dist_eq, Real.coe_toNNReal', Real.coe_toNNReal']
  exact abs_max_sub_max_le_abs _ _ _

theorem mdl_small {f : ℝ≥0 → ℝ} (hf : UniformContinuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, mdl m f ≤ ε := by
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuous_iff.1 hf ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd
  refine ⟨m, ciSup_le fun p => ?_⟩
  unfold dif
  split_ifs with h1
  · exact (h ((dist_toNNReal_le _ _).trans_lt (h1.trans_lt hm))).le
  · exact hε.le

/-- Pointwise convergence at rational times and convergence of the moduli give uniform convergence. -/
theorem unif_of_mdl {t : ℝ≥0} {f : ℝ≥0 → ℝ} {fn : ℕ → ℝ≥0 → ℝ} (hf : Continuous f)
    (hfn : ∀ n, Continuous (fn n))
    (h1 : ∀ s : ℚ, Tendsto (fun n => fn n (min t (s : ℝ).toNNReal)) atTop (𝓝 (f (min t (s : ℝ).toNNReal))))
    (h2 : ∀ m, Tendsto (fun n => mdl m fun s => fn n (min t s)) atTop (𝓝 (mdl m fun s => f (min t s))))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ s ≤ t, |fn n s - f s| ≤ ε := by
  have hb : ∀ {u : ℝ≥0 → ℝ}, Continuous u → ∃ C, ∀ s, |u (min t s)| ≤ C := fun {u} hu => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hu.continuousOn
    exact ⟨C, fun s => hC _ ⟨bot_le, min_le_left _ _⟩⟩
  have huc : UniformContinuous fun s => f (min t s) := by
    have h3 : UniformContinuousOn f (Icc 0 t) := isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
    refine Metric.uniformContinuous_iff.2 fun e he => ?_
    obtain ⟨d, hd, h4⟩ := Metric.uniformContinuousOn_iff.1 h3 e he
    refine ⟨d, hd, fun {a b} hab => h4 _ ⟨bot_le, min_le_left _ _⟩ _ ⟨bot_le, min_le_left _ _⟩ ?_⟩
    refine lt_of_le_of_lt ?_ hab
    rw [NNReal.dist_eq, NNReal.dist_eq, NNReal.coe_min, NNReal.coe_min]
    exact abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
  have he : 0 < ε / 4 := by positivity
  obtain ⟨m, hm⟩ := mdl_small huc he
  obtain ⟨N, hN⟩ := exists_nat_gt (((t : ℝ) + 1) * ((m : ℝ) + 1))
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let gr : ℕ → ℚ := fun j => (j : ℚ) / ((m : ℚ) + 1)
  have e1 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (N + 1),
      |fn n (min t (gr j : ℝ).toNNReal) - f (min t (gr j : ℝ).toNNReal)| < ε / 4 :=
    (Finset.eventually_all _).2 fun j _ => by
      have := (Metric.tendsto_nhds.1 (h1 (gr j))) _ he
      simpa only [Real.dist_eq] using this
  have e2 : ∀ᶠ n in atTop, (mdl m fun s => fn n (min t s)) < ε / 2 :=
    (h2 m).eventually (gt_mem_nhds (by linarith))
  filter_upwards [e1, e2] with n h3 h4
  obtain ⟨C, hC⟩ := hb hf
  obtain ⟨C', hC'⟩ := hb (hfn n)
  -- rational times
  have key : ∀ s : ℚ, 0 ≤ s → (s : ℝ) ≤ t + 1 →
      |fn n (min t (s : ℝ).toNNReal) - f (min t (s : ℝ).toNNReal)| ≤ ε := fun s hs hst => by
    have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
    set j := ⌊(s : ℝ) * ((m : ℝ) + 1)⌋₊ with hj
    have hj1 : (j : ℝ) ≤ s * ((m : ℝ) + 1) := Nat.floor_le (by positivity)
    have hj2 : (s : ℝ) * ((m : ℝ) + 1) < j + 1 := Nat.lt_floor_add_one _
    have hjN : j ∈ Finset.range (N + 1) := by
      refine Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
      have : (j : ℝ) < N := hj1.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hst hm1.le) hN)
      exact_mod_cast this.le
    have hg : (gr j : ℝ) = (j : ℝ) / ((m : ℝ) + 1) := by simp [gr]
    have hd : |(s : ℝ) - gr j| ≤ 1 / ((m : ℝ) + 1) := by
      rw [hg, abs_le]
      have h5 : (j : ℝ) / ((m : ℝ) + 1) ≤ s := (div_le_iff₀ hm1).2 hj1
      have h6 : (s : ℝ) < ((j : ℝ) + 1) / ((m : ℝ) + 1) := (lt_div_iff₀ hm1).2 hj2
      rw [add_div] at h6
      have h7 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      constructor <;> linarith
    have a1 := (le_mdl hC' hd).trans h4.le
    have a2 := (le_mdl hC hd).trans hm
    have a3 := (h3 j hjN).le
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have hcl : IsClosed {r : ℝ≥0 | |fn n (min t r) - f (min t r)| ≤ ε} :=
    isClosed_le (((hfn n).comp (continuous_const.min continuous_id)).sub
      (hf.comp (continuous_const.min continuous_id))).abs continuous_const
  have h5 : closure (range fun s : {s : ℚ // 0 ≤ s} => ((s.1 : ℝ)).toNNReal) ⊆
      {r : ℝ≥0 | |fn n (min t r) - f (min t r)| ≤ ε} := by
    refine closure_minimal ?_ hcl
    rintro _ ⟨s, rfl⟩
    rcases le_total (s.1 : ℝ) (t + 1) with h6 | h6
    · exact key s.1 s.2 h6
    · obtain ⟨r, h7, h8⟩ := exists_rat_btwn (lt_add_one (t : ℝ))
      have h9 := key r (by exact_mod_cast (t.coe_nonneg.trans h7.le)) h8.le
      have e3 : ∀ {u : ℝ}, (t : ℝ) ≤ u → min t u.toNNReal = t := fun hu =>
        min_eq_left (by rw [← Real.toNNReal_coe (r := t)]; exact Real.toNNReal_le_toNNReal hu)
      rw [e3 h7.le] at h9
      show |fn n (min t (s.1 : ℝ).toNNReal) - f (min t (s.1 : ℝ).toNNReal)| ≤ ε
      rw [e3 (by linarith)]
      exact h9
  intro s hs
  have h6 := h5 (dense_ratNN s)
  simpa only [mem_ofPred_eq, min_eq_right hs] using h6

/-! ### The functions of a history -/

/-- The countable family: the driver at rational times, its moduli, and the tip. -/
def Fam (t : ℝ≥0) : ℚ ⊕ ℕ ⊕ Bool → Hst → ℝ
  | .inl s, f => f.1 (s : ℝ).toNNReal
  | .inr (.inl m), f => mdl m f.1
  | .inr (.inr true), f => (f.2 t).re
  | .inr (.inr false), f => (f.2 t).im

theorem measurable_mdl (m : ℕ) : Measurable (mdl m) := by
  refine Measurable.iSup fun p => ?_
  unfold dif
  split_ifs
  · have h : Measurable fun f : ℝ≥0 → ℝ => f (p.1 : ℝ).toNNReal - f (p.2 : ℝ).toNNReal :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact continuous_abs.measurable.comp h
  · exact measurable_const

theorem measurable_Fam (t : ℝ≥0) (i : ℚ ⊕ ℕ ⊕ Bool) : Measurable (Fam t i) := by
  match i with
  | .inl s => exact (measurable_pi_apply _).comp measurable_fst
  | .inr (.inl m) => exact (measurable_mdl m).comp measurable_fst
  | .inr (.inr true) => exact Complex.measurable_re.comp ((measurable_pi_apply t).comp measurable_snd)
  | .inr (.inr false) => exact Complex.measurable_im.comp ((measurable_pi_apply t).comp measurable_snd)

/-- The histories which avoid `U` and end in the open half-plane. -/
def Avh (U : Set ℂ) (t : ℝ≥0) : Set Hst := Avd U ∩ {f | 0 < (f.2 t).im}

theorem measurableSet_Avh {U : Set ℂ} (hU : IsOpen U) (t : ℝ≥0) : MeasurableSet (Avh U t) :=
  (measurableSet_Avd hU).inter ((measurable_Fam t (.inr (.inr false))) measurableSet_Ioi)

theorem mem_Alv_Avh {U : Set ℂ} (hU : IsOpen U) {a : Stage} (hη : Continuous a.η) {t : ℝ≥0} :
    a ∈ Alv t (Avh U t) ↔ (t : ℝ≥0∞) < a.life ∧ (∀ s ≤ t, a.η s ∉ U) ∧ 0 < (a.η t).im := by
  refine and_congr Iff.rfl (and_congr (mem_Avd hU hη) ?_)
  show 0 < (a.η (min t t)).im ↔ _
  rw [min_self]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {k δ : ℝ} {ρ : Side → List ℝ} {κ : Ω → ℝ} {x : Ω → Mks} {g : Ω → HField}
  {κn : ℕ → Ω → ℝ} {xn : ℕ → Ω → Mks} {gn : ℕ → Ω → HField} {U : Set ℂ}

/-- The strand is regular and avoids the marks where the weight is positive. -/
theorem Inp.ae_ok (h : Inp P k δ ρ κ x g) (hk : flowing k) (hδ : |δ| < 2) :
    ∀ᵐ ω ∂P, 0 < κ ω → Ok (wd δ ρ (x ω)) (str k δ ρ (x ω, g ω)) := by
  have : StandardBorelSpace (ℕ → ℝ) := StandardBorelSpace.pi_countable
  have : StandardBorelSpace Mks := StandardBorelSpace.pi_countable
  have : StandardBorelSpace (ℝ × Mks) := StandardBorelSpace.prod
  have hs : NullMeasurableSet {ω | 0 < κ ω} P := h.mκ.nullMeasurable measurableSet_Ioi
  refine (ae_restrict_iff'₀ hs).1 (h.fr.ae_ok hk ((ae_restrict_iff'₀ hs).2 ?_))
  filter_upwards [h.ord] with ω hω hpos
  exact ready_wd hδ (hω hpos).1 (hω hpos).2

theorem Inp.ae_reg (h : Inp P k δ ρ κ x g) (hk : flowing k) (hδ : |δ| < 2) :
    ∀ᵐ ω ∂P, 0 < κ ω → Reg (wd δ ρ (x ω)) (str k δ ρ (x ω, g ω)) ∧ 0 < (str k δ ρ (x ω, g ω)).life :=
  (h.ae_ok hk hδ).mono fun _ hω hpos => ⟨(hω hpos).reg, (hω hpos).pos⟩

/-- **Convergence of the strands**, on the event that the localized weight of the limit is positive. -/
theorem Dat.paths (h : Dat P k δ ρ κ x g κn xn gn) (hk : flowing k) (hδ : |δ| < 2)
    (hU : IsOpen U) (hne : Uᶜ.Nonempty) (t : ℝ≥0) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ (∀ᵐ ω ∂P, Tendsto (fun n =>
      κn (ns n) ω * loc k δ ρ U t (Avh U t) (xn (ns n) ω, gn (ns n) ω)) atTop
        (𝓝 (κ ω * loc k δ ρ U t (Avh U t) (x ω, g ω)))) ∧
      ∀ᵐ ω ∂P, 0 < κ ω * loc k δ ρ U t (Avh U t) (x ω, g ω) →
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ s ≤ t, |(str k δ ρ (xn (ns n) ω, gn (ns n) ω)).W s -
          (str k δ ρ (x ω, g ω)).W s| ≤ ε) ∧
        Tendsto (fun n => (str k δ ρ (xn (ns n) ω, gn (ns n) ω)).η t) atTop
          (𝓝 ((str k δ ρ (x ω, g ω)).η t)) := by
  obtain ⟨ns, h1, h2, h3⟩ := h.funcs hk hδ hU hne t (measurableSet_Avh hU t) inter_subset_left
    (measurable_Fam t)
  refine ⟨ns, h1, h2, ?_⟩
  filter_upwards [h2, h3, h.h0.ae_reg hk hδ, ae_all_iff.2 fun n => (h.hn n).ae_reg hk hδ] with ω c2 c3 c4 c5 hpos
  have hκ : 0 < κ ω := pos_of_mul_pos_left hpos (loc_mem _ _ _).1
  have hev : ∀ᶠ n in atTop, 0 < κn (ns n) ω := (c2.eventually (lt_mem_nhds hpos)).mono fun n hn =>
    pos_of_mul_pos_left hn (loc_mem _ _ _).1
  have c3 := c3 hpos
  set a := str k δ ρ (x ω, g ω) with ha
  set an : ℕ → Stage := fun n => str k δ ρ (xn (ns n) ω, gn (ns n) ω) with han
  constructor
  · intro ε hε
    set fn : ℕ → ℝ≥0 → ℝ := fun n => if 0 < κn (ns n) ω then (an n).W else a.W with hfn
    have hfe : ∀ᶠ n in atTop, (an n).W = fn n := hev.mono fun n hn => by simp only [hfn, hn, ↓reduceIte]
    have hfc : ∀ n, Continuous (fn n) := fun n => by
      by_cases hn : 0 < κn (ns n) ω
      · simp only [hfn, hn, ↓reduceIte]; exact (c5 _ hn).1.fr.1
      · simp only [hfn, hn, ↓reduceIte]; exact (c4 hκ).1.fr.1
    have h4 := unif_of_mdl (t := t) (c4 hκ).1.fr.1 hfc
      (fun s => (c3 (.inl s)).congr' (hfe.mono fun n hn => congrFun hn _))
      (fun m => (c3 (.inr (.inl m))).congr' (hfe.mono fun n hn =>
        congrArg (fun u : ℝ≥0 → ℝ => mdl m fun s => u (min t s)) hn)) hε
    filter_upwards [h4, hfe] with n h5 h6
    rw [← h6] at h5
    exact h5
  · have h5 := c3 (.inr (.inr true))
    have h6 := c3 (.inr (.inr false))
    simp only [Fam, hist, min_self] at h5 h6
    have h7 := ((Complex.continuous_ofReal.tendsto _).comp h5).add
      (((Complex.continuous_ofReal.tendsto _).comp h6).mul_const Complex.I)
    simpa only [Function.comp_apply, Complex.re_add_im] using h7

end IGBlueprint.Lib.N40_1Fin
