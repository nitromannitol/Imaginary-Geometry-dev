import IGBlueprint.Lib.PrintedP4FullStart
import IGBlueprint.Lib.N27_1StoppedRead

/-! A lifted logarithm of an interior line, read at the rational times, is recovered measurably from
its exponential and one integer. The exponential gives the positions; the integer says which branch
is taken at one time and how the record ends. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib

/-! ### The lift -/

/-- From `q` on the exponential is `1`: either the record has stopped or the time is past the life. -/
def liftTail (g : ℚ → ℂ) (q : ℚ) : Prop := ∀ r, q ≤ r → g r = 1

/-- Some earlier time is already in the tail. -/
def liftStrict (g : ℚ → ℂ) (q : ℚ) : Prop := ∃ r, r < q ∧ liftTail g r

def ratEnum (n : ℕ) : ℚ := (Denumerable.eqv ℚ).symm n

theorem liftBase_exists (g : ℚ → ℂ) :
    ∃ n, g (ratEnum n) ≠ 1 ∨ ∀ m, g (ratEnum m) = 1 := by
  by_cases h : ∀ m, g (ratEnum m) = 1
  · exact ⟨0, Or.inr h⟩
  · obtain ⟨n, hn⟩ := not_forall.1 h
    exact ⟨n, Or.inl hn⟩

def liftBaseIdx (g : ℚ → ℂ) : ℕ := Nat.find (liftBase_exists g)

/-- The first rational time at which the exponential is not `1`. -/
def liftBase (g : ℚ → ℂ) : ℚ := ratEnum (liftBaseIdx g)

theorem liftBase_spec {g : ℚ → ℂ} (h : ∃ q, g q ≠ 1) : g (liftBase g) ≠ 1 := by
  obtain ⟨q, hq⟩ := h
  refine (Nat.find_spec (liftBase_exists g)).resolve_right fun hall => hq ?_
  have := hall (Denumerable.eqv ℚ q)
  rwa [ratEnum, Equiv.symm_apply_apply] at this

/-- The sum of the principal logarithms of the ratios along `2 ^ m` steps from `a` to `q`. -/
def liftSum (g : ℚ → ℂ) (a q : ℚ) (m : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (2 ^ m), Complex.log
    (g (a + ((i + 1 : ℕ) : ℚ) * ((q - a) / 2 ^ m)) / g (a + (i : ℚ) * ((q - a) / 2 ^ m)))

/-- The lift with branch `k` at the base time. -/
def liftAt (g : ℚ → ℂ) (k : ℤ) (q : ℚ) : ℂ :=
  Complex.log (g (liftBase g)) + k * (2 * π * Complex.I) +
    limUnder atTop (liftSum g (liftBase g) q)

private theorem mem_uIcc_of_ratio {a b c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    a + c * (b - a) ∈ uIcc a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith

theorem liftSum_eventually (F : ℝ → ℂ) (g : ℚ → ℂ) (a q : ℚ) (hF : ContinuousOn F (uIcc (a : ℝ) q))
    (hg : ∀ r : ℚ, (r : ℝ) ∈ uIcc (a : ℝ) q → g r = Complex.exp (F r)) :
    ∀ᶠ m in atTop, liftSum g a q m = F q - F a := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_uIcc.uniformContinuousOn_of_continuous hF) 1 one_pos
  have hsmall : ∀ᶠ m : ℕ in atTop, |(q : ℝ) - a| * (1 / 2) ^ m < δ := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul |(q : ℝ) - a|
    rw [mul_zero] at h1
    exact h1.eventually_lt_const hδ
  filter_upwards [hsmall] with m hm
  let t : ℕ → ℚ := fun i => a + (i : ℚ) * ((q - a) / 2 ^ m)
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hcast : ∀ i, (t i : ℝ) = a + ((i : ℝ) / 2 ^ m) * ((q : ℝ) - a) := fun i => by
    simp only [t]
    push_cast
    ring
  have hmem : ∀ i, i ≤ 2 ^ m → (t i : ℝ) ∈ uIcc (a : ℝ) q := fun i hi => by
    rw [hcast]
    refine mem_uIcc_of_ratio (by positivity) ((div_le_one h2).2 ?_)
    exact_mod_cast hi
  have hstep : ∀ i ∈ Finset.range (2 ^ m),
      Complex.log (g (t (i + 1)) / g (t i)) = F (t (i + 1)) - F (t i) := fun i hi => by
    have hi' : i < 2 ^ m := Finset.mem_range.1 hi
    have h3 := hmem i hi'.le
    have h4 := hmem (i + 1) hi'
    have hd : dist (t (i + 1) : ℝ) (t i) < δ := by
      have h5 : (t (i + 1) : ℝ) - t i = ((q : ℝ) - a) * (1 / 2) ^ m := by
        rw [hcast, hcast, one_div_pow]
        push_cast
        ring
      rw [Real.dist_eq, h5, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ m)]
      exact hm
    have h6 := hu _ h4 _ h3 hd
    rw [dist_eq_norm] at h6
    have h7 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h6)
    have h8 := Real.pi_gt_three
    rw [hg _ h4, hg _ h3, ← Complex.exp_sub, Complex.log_exp (by linarith [h7.1])
      (by linarith [h7.2])]
  have hsum : liftSum g a q m = ∑ i ∈ Finset.range (2 ^ m), (F (t (i + 1)) - F (t i)) :=
    Finset.sum_congr rfl hstep
  rw [hsum, Finset.sum_range_sub (fun i => F (t i))]
  have e1 : t (2 ^ m) = q := by
    simp only [t]
    push_cast
    field_simp
    ring
  have e0 : t 0 = a := by simp [t]
  rw [e1, e0]

theorem liftAt_eq (F : ℝ → ℂ) (g : ℚ → ℂ) (n : ℤ) (q : ℚ)
    (hF : ContinuousOn F (uIcc (liftBase g : ℝ) q))
    (hg : ∀ r : ℚ, (r : ℝ) ∈ uIcc (liftBase g : ℝ) q → g r = Complex.exp (F r))
    (hn : F (liftBase g) = Complex.log (g (liftBase g)) + n * (2 * π * Complex.I)) :
    liftAt g n q = F q := by
  have h : limUnder atTop (liftSum g (liftBase g) q) = F q - F (liftBase g) :=
    (tendsto_nhds_of_eventually_eq (liftSum_eventually F g _ q hF hg)).limUnder_eq
  rw [liftAt, h, ← hn]
  ring

/-! ### The integer which goes with a record -/

/-- The branch at the base time, and whether the record vanishes inside its tail or at the first
point of its tail. -/
def liftCode (f : ℚ → ℂ) : ℤ :=
  let g : ℚ → ℂ := fun q => Complex.exp (f q)
  4 * round (((f (liftBase g) - Complex.log (g (liftBase g))) / (2 * π * Complex.I)).re)
    + (if ∃ q, liftStrict g q ∧ f q = 0 then 2 else 0)
    + (if ∃ q, liftTail g q ∧ ¬ liftStrict g q ∧ f q = 0 then 1 else 0)

/-- The record with exponential `g` and integer `m`. -/
def liftOf (g : ℚ → ℂ) (m : ℤ) (q : ℚ) : ℂ :=
  if (liftStrict g q ∧ 2 ≤ m % 4) ∨ (liftTail g q ∧ ¬ liftStrict g q ∧ m % 2 = 1) then 0
  else liftAt g (m / 4) q

/-- **The records which are recovered**: a continuous function on an initial set of times, `0` after
it, with one value inside the tail, and not everywhere with exponential `1`. -/
def Liftable (f : ℚ → ℂ) : Prop :=
  ∃ (J : Set ℝ) (F : ℝ → ℂ), (∀ s t, s ≤ t → t ∈ J → s ∈ J) ∧ ContinuousOn F J ∧
    (∀ q : ℚ, (q : ℝ) ∈ J → f q = F q) ∧ (∀ q : ℚ, (q : ℝ) ∉ J → f q = 0) ∧
    (∀ q q', liftStrict (fun q => Complex.exp (f q)) q →
      liftStrict (fun q => Complex.exp (f q)) q' → f q = f q') ∧
    ∃ q, Complex.exp (f q) ≠ 1

theorem liftOf_code {f : ℚ → ℂ} (hf : Liftable f) :
    liftOf (fun q => Complex.exp (f q)) (liftCode f) = f := by
  obtain ⟨J, F, hJ, hF, hfF, hf0, hcon, hne⟩ := hf
  set g : ℚ → ℂ := fun q => Complex.exp (f q) with hg
  have hb : g (liftBase g) ≠ 1 := liftBase_spec hne
  have hbJ : (liftBase g : ℝ) ∈ J := by
    by_contra h
    exact hb (by simp only [hg] at h ⊢; rw [hf0 _ h, Complex.exp_zero])
  obtain ⟨n, hn⟩ : ∃ n : ℤ, f (liftBase g) = Complex.log (g (liftBase g)) + n * (2 * π * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log (Complex.exp_ne_zero _)).symm
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hr : round (((f (liftBase g) - Complex.log (g (liftBase g))) / (2 * π * Complex.I)).re)
      = n := by
    rw [hn, add_sub_cancel_left, mul_div_cancel_right₀ _ h2, Complex.intCast_re, round_intCast]
  have hcode : liftCode f / 4 = n ∧ (2 ≤ liftCode f % 4 ↔ ∃ q, liftStrict g q ∧ f q = 0) ∧
      (liftCode f % 2 = 1 ↔ ∃ q, liftTail g q ∧ ¬ liftStrict g q ∧ f q = 0) := by
    have e : liftCode f = 4 * n + (if ∃ q, liftStrict g q ∧ f q = 0 then 2 else 0)
        + (if ∃ q, liftTail g q ∧ ¬ liftStrict g q ∧ f q = 0 then 1 else 0) := by
      rw [← hr]
      rfl
    rw [e]
    split_ifs with h1 h3 h3 <;> simp only [h1, h3, iff_true, iff_false] <;> omega
  funext q
  rw [liftOf, hcode.1]
  split_ifs with h
  · rcases h with ⟨hs, h4⟩ | ⟨ht, hs, h4⟩
    · obtain ⟨q', hs', h0⟩ := hcode.2.1.1 h4
      rw [hcon q q' hs hs', h0]
    · obtain ⟨q', ht', hs', h0⟩ := hcode.2.2.1 h4
      rcases lt_trichotomy q q' with h5 | rfl | h5
      · exact absurd ⟨q, h5, ht⟩ hs'
      · exact h0.symm
      · exact absurd ⟨q', h5, ht'⟩ hs
  · have hqJ : (q : ℝ) ∈ J := by
      by_contra hq
      have ht : liftTail g q := fun r hqr => by
        have : (r : ℝ) ∉ J := fun hr => hq (hJ _ _ (by exact_mod_cast hqr) hr)
        simp only [hg]
        rw [hf0 _ this, Complex.exp_zero]
      apply h
      by_cases hs : liftStrict g q
      · exact Or.inl ⟨hs, hcode.2.1.2 ⟨q, hs, hf0 _ hq⟩⟩
      · exact Or.inr ⟨ht, hs, hcode.2.2.2 ⟨q, ht, hs, hf0 _ hq⟩⟩
    have hsub : uIcc (liftBase g : ℝ) q ⊆ J := fun x hx =>
      hJ x (max (liftBase g : ℝ) q) hx.2 (by
        rcases max_choice (liftBase g : ℝ) q with e | e <;> rw [e] <;> assumption)
    rw [liftAt_eq F g n q (hF.mono hsub) (fun r hr => by simp only [hg]; rw [hfF r (hsub hr)])
      (by rw [← hfF _ hbJ]; exact hn), hfF q hqJ]

/-! ### Measurability -/

theorem measurableSet_liftTail (q : ℚ) : MeasurableSet {g : ℚ → ℂ | liftTail g q} := by
  simp only [liftTail, ofPred_forall]
  exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (measurable_pi_apply r) measurable_const

theorem measurableSet_liftStrict (q : ℚ) : MeasurableSet {g : ℚ → ℂ | liftStrict g q} := by
  have e : {g : ℚ → ℂ | liftStrict g q} = ⋃ r, ⋃ (_ : r < q), {g | liftTail g r} := by
    ext g
    simp [liftStrict]
  rw [e]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => measurableSet_liftTail r

theorem measurable_liftBaseIdx : Measurable liftBaseIdx := by
  refine measurable_find liftBase_exists fun n => ?_
  refine (measurableSet_eq_fun (measurable_pi_apply (ratEnum n))
    (measurable_const (a := (1 : ℂ)))).compl.union ?_
  change MeasurableSet {g : ℚ → ℂ | ∀ m, g (ratEnum m) = 1}
  have e : {g : ℚ → ℂ | ∀ m, g (ratEnum m) = 1} = ⋂ m, {g | g (ratEnum m) = 1} := by
    ext g
    simp
  rw [e]
  exact MeasurableSet.iInter fun m =>
    measurableSet_eq_fun (measurable_pi_apply (ratEnum m)) measurable_const

private theorem measurable_of_base {X : Type} [MeasurableSpace X] (H : (ℚ → ℂ) → ℕ → X)
    (hH : ∀ n, Measurable fun g => H g n) : Measurable fun g => H g (liftBaseIdx g) :=
  (measurable_from_prod_countable_left (f := fun p : (ℚ → ℂ) × ℕ => H p.1 p.2) hH).comp
    (measurable_id.prodMk measurable_liftBaseIdx)

theorem measurable_liftAt (k : ℤ) (q : ℚ) : Measurable fun g => liftAt g k q := by
  refine (Measurable.add ?_ ?_)
  · exact (measurable_of_base (fun g n => Complex.log (g (ratEnum n)))
      fun n => Complex.measurable_log.comp (measurable_pi_apply _)).add_const _
  · have h : ∀ m, Measurable fun g => liftSum g (liftBase g) q m := fun m =>
      measurable_of_base (fun g n => liftSum g (ratEnum n) q m) fun n =>
        Finset.measurable_sum _ fun i _ => Complex.measurable_log.comp
          ((measurable_pi_apply _).div (measurable_pi_apply _))
    exact (StronglyMeasurable.limUnder fun m => (h m).stronglyMeasurable).measurable

theorem measurable_liftOf_int (m : ℤ) : Measurable fun g => liftOf g m := by
  refine measurable_pi_iff.2 fun q => ?_
  change Measurable fun g => if (liftStrict g q ∧ 2 ≤ m % 4) ∨
    (liftTail g q ∧ ¬ liftStrict g q ∧ m % 2 = 1) then (0 : ℂ) else liftAt g (m / 4) q
  refine Measurable.ite ?_ measurable_const (measurable_liftAt _ _)
  change MeasurableSet (({g | liftStrict g q} ∩ {_g : ℚ → ℂ | 2 ≤ m % 4}) ∪
    ({g | liftTail g q} ∩ ({g | liftStrict g q}ᶜ ∩ {_g : ℚ → ℂ | m % 2 = 1})))
  have h1 := measurableSet_liftStrict q
  have h2 := measurableSet_liftTail q
  exact (h1.inter (MeasurableSet.const _)).union
    (h2.inter (h1.compl.inter (MeasurableSet.const _)))

theorem measurable_liftOf : Measurable fun p : (ℚ → ℂ) × ℤ => liftOf p.1 p.2 :=
  measurable_from_prod_countable_left (f := fun p : (ℚ → ℂ) × ℤ => liftOf p.1 p.2)
    measurable_liftOf_int

theorem measurable_liftCode : Measurable liftCode := by
  have hg : Measurable fun (f : ℚ → ℂ) (q : ℚ) => Complex.exp (f q) :=
    measurable_pi_iff.2 fun q => Complex.measurable_exp.comp (measurable_pi_apply q)
  have h0 : ∀ q : ℚ, MeasurableSet {f : ℚ → ℂ | f q = 0} := fun q =>
    measurableSet_eq_fun (measurable_pi_apply q) measurable_const
  refine (Measurable.add (Measurable.add ?_ ?_) ?_)
  · have hr : Measurable fun x : ℝ => round x := by
      simp only [round_eq]
      exact (measurable_id.add_const _).floor
    have hb : Measurable fun f : ℚ → ℂ => f (liftBase fun q => Complex.exp (f q)) :=
      (measurable_from_prod_countable_left (f := fun p : (ℚ → ℂ) × ℕ => p.1 (ratEnum p.2))
        fun n => measurable_pi_apply (ratEnum n)).comp
        (measurable_id.prodMk (measurable_liftBaseIdx.comp hg))
    exact (hr.comp (Complex.measurable_re.comp
      ((hb.sub (Complex.measurable_log.comp (Complex.measurable_exp.comp hb))).div_const _))
      ).const_mul 4
  · refine Measurable.ite ?_ measurable_const measurable_const
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun q => (hg (measurableSet_liftStrict q)).inter (h0 q)
  · refine Measurable.ite ?_ measurable_const measurable_const
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun q => (hg (measurableSet_liftTail q)).inter
      ((hg (measurableSet_liftStrict q)).compl.inter (h0 q))

/-! ### The records of a sampled interior line -/

/-- **A record of a sampled interior line is recovered, and its trace is read from its
exponential.** `K` is the set of times which are recorded and `m` stops the clock at the end of it:
`K` is everything for a full line, and `Iic ρ` for a line stopped at `ρ`. -/
theorem liftable_of_ray (z : ℂ) (γ : Ray) (k θ : ℝ) (hfine : N28_2Fin.Fine (around hWin z) γ)
    (K : Set ℝ) (m : ℝ → ℝ) (hm : Continuous m) (hmono : Monotone m) (hmem : ∀ t, m t ∈ K)
    (hid : ∀ t ∈ K, m t = t) (hstop : ∀ t ∉ K, ∀ s, t ≤ s → m s = m t)
    (hK : ∀ s t, s ≤ t → t ∈ K → s ∈ K) (f : ℚ → ℂ)
    (hf : ∀ q : ℚ, f q = if m q ∈ (Passage.ray hWin z γ k θ).I
      then Ray.logPath (around hWin z) γ (m q) else 0) :
    Liftable f ∧ closure ((Passage.ray hWin z γ k θ).pos '' ((Passage.ray hWin z γ k θ).I ∩ K))
      = closure ((fun q : ℚ => z + Complex.exp (f q)) ''
          {q | ¬ liftTail (fun q => Complex.exp (f q)) q}) := by
  set A := Passage.ray hWin z γ k θ with hA
  set g : ℚ → ℂ := fun q => Complex.exp (f q) with hg
  have hdown : ∀ s t : ℝ, s ≤ t → t ∈ A.I → s ∈ A.I := fun s t hst ⟨n, hn⟩ => ⟨n, hst.trans hn⟩
  have hpos : ∀ t, A.pos t = Complex.exp (Ray.logPath (around hWin z) γ t) + z := fun t => by
    change Complex.exp (deck 0 (Ray.logPath (around hWin z) γ t)) + z = _
    simp [deck]
  have hη : ∀ n t, t ≤ Ray.endTime (around hWin z) γ n → (γ n).η t ≠ 0 ∧ A.pos t = (γ n).η t + z := by
    intro n t ht
    have hr := hfine.walks.read ht
    have hne : (γ n).η t ≠ 0 := ((hfine.ord n).2.2 t ht).1
    have he := hfine.walks.exp_logPath ⟨n, ht⟩ (by rw [hr.2]; exact hne)
    rw [hr.2] at he
    exact ⟨hne, by rw [hpos, he]⟩
  have hlog : ContinuousOn (Ray.logPath (around hWin z) γ) A.I := fun t ht => by
    obtain ⟨n, hn⟩ := ht
    refine (hfine.walks.continuousAt_logPath ⟨n, hn⟩ ?_).continuousWithinAt
    rw [(hfine.walks.read hn).2]
    exact (hη n t hn).1
  have hcont : ContinuousOn A.pos A.I :=
    ((Complex.continuous_exp.comp_continuousOn hlog).add_const z).congr fun t _ => hpos t
  have hexp : ∀ q : ℚ, m q ∈ A.I → g q = A.pos (m q) - z := fun q hq => by
    simp only [hg]
    rw [hf, ite_eq_left hq, hpos, add_sub_cancel_right]
  -- the line is not constant on an interval of live times
  have hconst : ∀ a b : ℝ, a < b → b ∈ A.I → (∀ u : ℚ, (u : ℝ) ∈ Ioo a b → A.pos u = z + 1) →
      False := by
    intro a b hab hb h
    have hsub : Icc a b ⊆ A.I := fun t ht => hdown t b ht.2 hb
    have heq : EqOn A.pos (fun _ => z + 1) (Icc a b) := by
      refine EqOn.of_subset_closure (s := Ioo a b ∩ range ((↑) : ℚ → ℝ)) ?_ (hcont.mono hsub)
        continuousOn_const (inter_subset_left.trans Ioo_subset_Icc_self) ?_
      · rintro _ ⟨hu, u, rfl⟩
        exact h u hu
      · rw [← closure_Ioo hab.ne]
        exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
          isClosed_closure
    obtain ⟨n, hn⟩ := hb
    refine N27_1.StoppedRead.not_const_eta_to (hfine.walks.geo n) hab hn fun t ht => ?_
    have h1 := (hη n t (ht.2.trans hn)).2
    have h2 := (hη n a (hab.le.trans hn)).2
    exact add_right_cancel (h1.symm.trans ((heq ht).trans
      ((heq (left_mem_Icc.2 hab.le)).symm.trans h2)))
  have hdead : ∀ q : ℚ, m q ∉ A.I → liftTail g q := fun q hq r hqr => by
    have : m r ∉ A.I := fun h => hq (hdown _ _ (hmono (by exact_mod_cast hqr)) h)
    simp only [hg]
    rw [hf, ite_eq_right this, Complex.exp_zero]
  -- after a tail time which is live the clock does not move among live times
  have hfix : ∀ r s : ℚ, liftTail g r → r ≤ s → m s ∈ A.I → m s = m r := by
    intro r s hr hrs hs
    have hle : m r ≤ m s := hmono (by exact_mod_cast hrs)
    refine (hle.eq_or_lt.resolve_right fun hlt => ?_).symm
    have hrK : (r : ℝ) ∈ K := by
      by_contra h
      exact hlt.ne (hstop _ h _ (by exact_mod_cast hrs)).symm
    rw [hid _ hrK] at hlt
    refine hconst r (m s) hlt hs fun u hu => ?_
    have huK : (u : ℝ) ∈ K := hK _ _ hu.2.le (hmem _)
    have huI : m u ∈ A.I := by
      rw [hid _ huK]
      exact hdown _ _ hu.2.le hs
    have h1 := hexp u huI
    rw [hr u (by exact_mod_cast hu.1.le), hid _ huK] at h1
    rw [h1]
    ring
  have hstrict : ∀ q : ℚ, liftStrict g q → m q ∈ A.I → (q : ℝ) ∉ K := by
    rintro q ⟨r, hrq, hr⟩ hq hqK
    have h1 := hfix r q hr hrq.le hq
    have h2 : (r : ℝ) < q := by exact_mod_cast hrq
    have hrK : (r : ℝ) ∈ K := hK _ _ h2.le hqK
    rw [hid _ hqK, hid _ hrK] at h1
    exact h2.ne' h1
  have hcon : ∀ q q' : ℚ, q ≤ q' → liftStrict g q → liftStrict g q' → f q = f q' := by
    intro q q' hqq hs hs'
    have hle : m q ≤ m q' := hmono (by exact_mod_cast hqq)
    by_cases hq : m q ∈ A.I
    · have e : m q' = m q := hstop _ (hstrict q hs hq) _ (by exact_mod_cast hqq)
      rw [hf q, hf q', e]
    · have hq' : m q' ∉ A.I := fun h => hq (hdown _ _ hle h)
      rw [hf q, hf q', ite_eq_right hq, ite_eq_right hq']
  have hstart := interior_line_start z γ k θ hfine
  have hex : ∃ q, g q ≠ 1 := by
    have hev : ∀ᶠ t in atBot, t ∈ A.I ∧ dist (A.pos t) z < 1 / 2 :=
      hstart.1.and (Metric.tendsto_nhds.1 hstart.2 _ (by norm_num))
    obtain ⟨T, hT⟩ := eventually_atBot.1 hev
    obtain ⟨q, hq⟩ := exists_rat_lt (min T (m 0))
    have hqK : (q : ℝ) ∈ K := hK _ _ (hq.le.trans (min_le_right _ _)) (hmem 0)
    have h1 := hT q (hq.le.trans (min_le_left _ _))
    refine ⟨q, fun h => ?_⟩
    have h2 := hexp q (by rw [hid _ hqK]; exact h1.1)
    rw [h, hid _ hqK] at h2
    have h3 := h1.2
    rw [dist_eq_norm, ← h2, norm_one] at h3
    norm_num at h3
  refine ⟨⟨{t | m t ∈ A.I}, fun t => Ray.logPath (around hWin z) γ (m t),
    fun s t hst ht => hdown _ _ (hmono hst) ht, hlog.comp hm.continuousOn fun _ h => h,
    fun q hq => by rw [hf, ite_eq_left (show m q ∈ A.I from hq)],
    fun q hq => by rw [hf, ite_eq_right (show m q ∉ A.I from hq)], fun q q' hs hs' => ?_, hex⟩, ?_⟩
  · rcases le_total q q' with h | h
    · exact hcon q q' h hs hs'
    · exact (hcon q' q h hs' hs).symm
  apply Subset.antisymm
  · refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨t, ⟨htI, htK⟩, rfl⟩
    have hlive : ∀ q : ℚ, (q : ℝ) < t →
        A.pos q ∈ (fun q : ℚ => z + g q) '' {q | ¬ liftTail g q} := by
      intro q hq
      have hqK : (q : ℝ) ∈ K := hK _ _ hq.le htK
      have hqI : (q : ℝ) ∈ A.I := hdown _ _ hq.le htI
      have h1 := hexp q (by rw [hid _ hqK]; exact hqI)
      rw [hid _ hqK] at h1
      refine ⟨q, fun htail => hconst q t hq htI fun u hu => ?_, by change z + g q = A.pos q; rw [h1]; ring⟩
      have huK : (u : ℝ) ∈ K := hK _ _ hu.2.le htK
      have h2 := hexp u (by rw [hid _ huK]; exact hdown _ _ hu.2.le htI)
      rw [htail u (by exact_mod_cast hu.1.le), hid _ huK] at h2
      rw [h2]
      ring
    have hdense : t ∈ closure (Iio t ∩ range ((↑) : ℚ → ℝ)) := by
      have h1 : closure (Iio t) ⊆ closure (Iio t ∩ range ((↑) : ℚ → ℝ)) :=
        closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio) isClosed_closure
      exact h1 (by rw [closure_Iio]; exact le_refl t)
    have hw : ContinuousWithinAt A.pos (Iio t ∩ range ((↑) : ℚ → ℝ)) t :=
      (hcont t htI).mono fun x hx => hdown _ _ (le_of_lt hx.1) htI
    refine closure_mono ?_ (hw.mem_closure_image hdense)
    rintro _ ⟨x, ⟨hx, q, rfl⟩, rfl⟩
    exact hlive q hx
  · refine closure_mono ?_
    rintro _ ⟨q, hq, rfl⟩
    have hqI : m q ∈ A.I := by
      by_contra h
      exact hq (hdead q h)
    refine ⟨m q, ⟨hqI, hmem _⟩, ?_⟩
    have h1 := hexp q hqI
    change A.pos (m q) = z + g q
    rw [h1]
    ring

end IGBlueprint.PrintedIV
