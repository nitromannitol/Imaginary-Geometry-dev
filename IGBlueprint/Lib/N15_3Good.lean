import IGBlueprint.Lib.N15_3Tip

/-!
# Node 15.3: a measurable good event inside the tip event

The tip event `TipEvent x` quantifies over components, and its measurability is not available.
It contains a measurable event `GoodTip x` that holds along every run:

* the stopped trace `T` lies in `pt '' closedBall 0 R` for some `R : ℕ`, and
* for every `n` some finite family of closed rational balls in `ℍ`, each off `T`, has a
  connected union containing `(R+1) i` and a point within `1/(n+1)` of `x`.

`GoodTip x` is a countable union of closed conditions on the stopped curve
(`measurableSet_goodTip`). Deterministically, `GoodTip x ⊆ TipEvent x` (`goodTip_sub`): a
component reaching `pole` contains the far region `{0 < im, R < ‖z‖}`, hence `(R+1) i`, hence
the connected unions, hence points tending to `x`. Along a run (`tip_good`), the unbounded
component `ℍ \ K` of the hull is open and connected, has `x` in its closure, and joins any two
of its points by such a chain of balls (`chain_of_open`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_3P

open IGBlueprint

/-! ### Rational balls -/

/-- The closed rational ball. -/
def rball (b : ℚ × ℚ × ℚ) : Set ℂ := closedBall ⟨(b.1 : ℝ), (b.2.1 : ℝ)⟩ (b.2.2 : ℝ)

/-- The union of a finite family of rational balls. -/
def rUnion (s : Finset (ℚ × ℚ × ℚ)) : Set ℂ := ⋃ b ∈ s, rball b

/-- The far point `(R+1) i`. -/
def farPt (R : ℕ) : ℂ := ⟨0, (R : ℝ) + 1⟩

/-- Admissible families at level `n`: a connected union in `ℍ`, containing the far point and a
point within `1/(n+1)` of `x`. -/
def Adm (x : ℝ) (n R : ℕ) : Set (Finset (ℚ × ℚ × ℚ)) :=
  {s | IsPreconnected (rUnion s) ∧ rUnion s ⊆ QuantumZipper.H ∧ farPt R ∈ rUnion s ∧
    ∃ q ∈ rUnion s, ‖q - x‖ < 1 / ((n : ℝ) + 1)}

/-- The stopped trace at `x`. -/
abbrev stopT (x : ℝ) (c : Curve) : Set Sph := (c.through {realPt x}).trace

/-- The good tip event. -/
def GoodTip (x : ℝ) : Set Curve :=
  ⋃ R : ℕ, ({c | stopT x c ⊆ pt '' closedBall (0 : ℂ) R} ∩
    ⋂ n : ℕ, ⋃ s ∈ Adm x n R, {c | ∀ b ∈ s, Disjoint (stopT x c) (pt '' rball b)})

theorem rUnion_singleton (b : ℚ × ℚ × ℚ) : rUnion {b} = rball b := by
  simp [rUnion]

theorem rUnion_union (s t : Finset (ℚ × ℚ × ℚ)) : rUnion (s ∪ t) = rUnion s ∪ rUnion t := by
  simp only [rUnion, Finset.set_biUnion_union]

/-! ### Measurability -/

theorem isClosed_far (S : Set Sph) (n : ℕ) :
    IsClosed {y : Sph | ∀ z ∈ S, 1 / ((n : ℝ) + 1) ≤ sdist y z} := by
  have : {y : Sph | ∀ z ∈ S, 1 / ((n : ℝ) + 1) ≤ sdist y z} =
      ⋂ z ∈ S, {y : Sph | 1 / ((n : ℝ) + 1) ≤ sdist y z} := by ext; simp
  rw [this]
  exact isClosed_biInter fun z _ => isClosed_le continuous_const
    (CurveRepMeasurable.continuous_sdist.comp (continuous_id.prodMk continuous_const))

/-- **Missing a compact set is a measurable property of the trace.** -/
theorem measurableSet_disjoint {S : Set Sph} (hS : IsCompact S) :
    MeasurableSet {c : Curve | Disjoint c.trace S} := by
  have e : {c : Curve | Disjoint c.trace S} =
      ⋃ n : ℕ, {c : Curve | c.trace ⊆ {y : Sph | ∀ z ∈ S, 1 / ((n : ℝ) + 1) ≤ sdist y z}} := by
    ext c
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hd
      rcases (c.trace ×ˢ S).eq_empty_or_nonempty with he | hne
      · refine ⟨0, fun y hy z hz => ?_⟩
        exact absurd (show (y, z) ∈ c.trace ×ˢ S from ⟨hy, hz⟩) (by rw [he]; exact id)
      obtain ⟨p₀, hp₀, hmin⟩ := ((N37_3.isCompact_trace c).prod hS).exists_isMinOn hne
        CurveRepMeasurable.continuous_sdist.continuousOn
      have hpos : 0 < sdist p₀.1 p₀.2 := by
        rcases (IGBlueprint.Lib.sdist_nonneg p₀.1 p₀.2).lt_or_eq with h | h
        · exact h
        · exact absurd (N1_2.eq_of_sdist_eq_zero h.symm ▸ hp₀.1)
            (Set.disjoint_left.1 hd |> fun f h' => f h' hp₀.2)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨n, fun y hy z hz => (le_of_lt hn).trans
        (isMinOn_iff.1 hmin (y, z) ⟨hy, hz⟩)⟩
    · rintro ⟨n, hn⟩
      refine Set.disjoint_left.2 fun y hy hyS => ?_
      have h := hn hy y hyS
      rw [CurveBorel.sdist_self] at h
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [e]
  exact MeasurableSet.iUnion fun n => (N17_2Chart.isClosed_traceIn (isClosed_far S n)).measurableSet

theorem measurable_stop (x : ℝ) : Measurable fun c : Curve => c.through {realPt x} :=
  N37_3.measurable_through isClosed_singleton

theorem isCompact_rball (b : ℚ × ℚ × ℚ) : IsCompact (pt '' rball b) :=
  (isCompact_closedBall _ _).image OnePoint.continuous_coe

/-- **The good tip event is measurable.** -/
theorem measurableSet_goodTip (x : ℝ) : MeasurableSet (GoodTip x) := by
  refine MeasurableSet.iUnion fun R => MeasurableSet.inter ?_ ?_
  · exact (N17_2Chart.isClosed_traceIn ((isCompact_closedBall (0 : ℂ) R).image
      OnePoint.continuous_coe).isClosed).measurableSet.preimage (measurable_stop x)
  · refine MeasurableSet.iInter fun n => MeasurableSet.biUnion (Set.to_countable _) fun s _ => ?_
    have e : {c : Curve | ∀ b ∈ s, Disjoint (stopT x c) (pt '' rball b)} =
        ⋂ b ∈ s, (fun c : Curve => c.through {realPt x}) ⁻¹'
          {c' : Curve | Disjoint c'.trace (pt '' rball b)} := by ext; simp
    rw [e]
    exact Finset.measurableSet_biInter s fun b _ =>
      (measurableSet_disjoint (isCompact_rball b)).preimage (measurable_stop x)

/-! ### The good event lies in the tip event -/

/-- The far region of `ℍ`. -/
def farReg (R : ℝ) : Set ℂ := {z | 0 < z.im ∧ R < ‖z‖}

theorem isPreconnected_farReg {R : ℝ} (hR : 0 ≤ R) : IsPreconnected (farReg R) := by
  have hc : IsPreconnected (Ioi R ×ˢ Ioo (0 : ℝ) Real.pi) :=
    isPreconnected_Ioi.prod isPreconnected_Ioo
  have himg := hc.image (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I))
    ((Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
        continuous_const))).continuousOn
  convert himg using 1
  ext z
  simp only [farReg, mem_setOf_eq, mem_image, mem_prod, mem_Ioi, mem_Ioo, Prod.exists]
  constructor
  · rintro ⟨him, hz⟩
    have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_im] at him; exact lt_irrefl 0 him
    refine ⟨‖z‖, z.arg, ⟨hz, ?_, ?_⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rcases (Complex.arg_nonneg_iff.2 him.le).lt_or_eq with h | h
      · exact h
      · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).2 him.ne'
    · exact Complex.arg_lt_pi_iff.2 (Or.inr him.ne')
  · rintro ⟨r, θ, ⟨hr, hθ0, hθπ⟩, rfl⟩
    have hr0 : 0 < r := lt_of_le_of_lt hR hr
    refine ⟨?_, ?_⟩
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr0]
      exact hr

theorem norm_farPt (R : ℕ) : ‖farPt R‖ = (R : ℝ) + 1 := by
  rw [farPt, Complex.norm_def, Complex.normSq_mk, mul_zero, zero_add,
    Real.sqrt_mul_self (by positivity)]

theorem farPt_mem (R : ℕ) : farPt R ∈ farReg R :=
  ⟨show (0 : ℝ) < (R : ℝ) + 1 by positivity, by rw [norm_farPt]; linarith⟩

/-- A connected set inside `half \ T` meeting a component lies in it. -/
theorem sub_comp {D U C : Set Sph} {u : Sph} (hU : U = connectedComponentIn D u)
    (hC : IsPreconnected C) (hCD : C ⊆ D) {q : Sph} (hqC : q ∈ C) (hqU : q ∈ U) : C ⊆ U := by
  rw [hU, connectedComponentIn_eq (hU ▸ hqU)]
  exact hC.subset_connectedComponentIn hqC hCD

/-- **The good tip event lies in the tip event.** -/
theorem goodTip_sub (x : ℝ) : GoodTip x ⊆ TipEvent x := by
  intro c hc
  simp only [GoodTip, mem_iUnion, mem_inter_iff, mem_iInter, mem_setOf_eq] at hc
  obtain ⟨R, hR, hn⟩ := hc
  set T := stopT x c with hT
  rintro U ⟨u, -, hU⟩ hpU
  -- points of `ℍ` off the closed ball are off `T`
  have hoff : ∀ z : ℂ, R < ‖z‖ → pt z ∉ T := fun z hz hzT => by
    obtain ⟨y, hy, e⟩ := hR hzT
    have : y = z := OnePoint.coe_injective e
    rw [this, mem_closedBall, dist_zero_right] at hy
    linarith
  -- the far region lies in `U`
  have hfarD : pt '' farReg R ⊆ half \ T := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz.1, rfl⟩, hoff z hz.2⟩
  have hN : IsOpen ((pt '' closedBall (0 : ℂ) R)ᶜ : Set Sph) :=
    OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall 0 R⟩
  have hpN : pole ∈ ((pt '' closedBall (0 : ℂ) R)ᶜ : Set Sph) := by
    rintro ⟨y, -, hy⟩
    exact OnePoint.coe_ne_infty y hy
  obtain ⟨q, hqN, hqU⟩ := mem_closure_iff.1 hpU _ hN hpN
  have hqA : q ∈ half \ T := by rw [hU] at hqU; exact connectedComponentIn_subset _ _ hqU
  obtain ⟨y, hyH, rfl⟩ := hqA.1
  have hyR : (R : ℝ) < ‖y‖ := by
    by_contra h
    exact hqN ⟨y, by rw [mem_closedBall, dist_zero_right]; exact not_lt.1 h, rfl⟩
  have hfarU : pt '' farReg R ⊆ U :=
    sub_comp hU ((isPreconnected_farReg (Nat.cast_nonneg R)).image _
      OnePoint.continuous_coe.continuousOn) hfarD ⟨y, ⟨hyH, hyR⟩, rfl⟩ hqU
  have hfU : pt (farPt R) ∈ U := hfarU ⟨_, farPt_mem R, rfl⟩
  -- points near `x` in `U`
  have hnear : ∀ n : ℕ, ∃ q : ℂ, pt q ∈ U ∧ ‖q - x‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨s, ⟨hsc, hsH, hsf, q, hqs, hqx⟩, hsd⟩ := hn n
    have hCD : pt '' rUnion s ⊆ half \ T := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨⟨z, hsH hz, rfl⟩, fun hzT => ?_⟩
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 hz
      exact Set.disjoint_left.1 (hsd b hb) hzT ⟨z, hzb, rfl⟩
    have hCU := sub_comp hU (hsc.image _ OnePoint.continuous_coe.continuousOn) hCD
      ⟨_, hsf, rfl⟩ hfU
    exact ⟨q, hCU ⟨q, hqs, rfl⟩, hqx⟩
  choose qn hqU hqx using hnear
  have hlim : Tendsto qn atTop (𝓝 (x : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hqx n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact mem_closure_of_tendsto ((OnePoint.continuous_coe.tendsto _).comp hlim)
    (Eventually.of_forall hqU)

/-! ### Chains of rational balls in an open connected set -/

/-- Two points joined by a connected union of rational balls inside `D`. -/
def Joined (D : Set ℂ) (a b : ℂ) : Prop :=
  ∃ s : Finset (ℚ × ℚ × ℚ), IsPreconnected (rUnion s) ∧ rUnion s ⊆ D ∧ a ∈ rUnion s ∧
    b ∈ rUnion s

theorem joined_near {D : Set ℂ} (hD : IsOpen D) {a : ℂ} (ha : a ∈ D) :
    ∀ᶠ y in 𝓝 a, Joined D a y ∧ Joined D y a := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hD a ha
  filter_upwards [ball_mem_nhds a (show 0 < ε / 4 by positivity)] with y hy
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show a.re - ε / 8 < a.re + ε / 8 by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a.im - ε / 8 < a.im + ε / 8 by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 2 < 3 * ε / 4 by linarith)
  set c : ℂ := ⟨(p : ℝ), (q : ℝ)⟩ with hc
  have hca : ‖a - c‖ < ε / 4 := by
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |(a - c).re| < ε / 8 := by
      rw [Complex.sub_re]
      exact abs_lt.2 ⟨by simp only [hc]; linarith, by simp only [hc]; linarith⟩
    have h2 : |(a - c).im| < ε / 8 := by
      rw [Complex.sub_im]
      exact abs_lt.2 ⟨by simp only [hc]; linarith, by simp only [hc]; linarith⟩
    linarith
  have hya : ‖y - a‖ < ε / 4 := by rw [← dist_eq_norm]; exact hy
  have hsub : rball (p, q, r) ⊆ D := by
    intro z hz
    apply hball
    rw [rball, mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm]
    have h1 := norm_add_le (z - c) (c - a)
    rw [sub_add_sub_cancel, norm_sub_rev c a] at h1
    have h2 : ‖z - c‖ ≤ (r : ℝ) := hz
    linarith
  have hamem : a ∈ rball (p, q, r) := by
    rw [rball, mem_closedBall, dist_eq_norm]
    show ‖a - c‖ ≤ (r : ℝ)
    linarith
  have hymem : y ∈ rball (p, q, r) := by
    rw [rball, mem_closedBall, dist_eq_norm]
    show ‖y - c‖ ≤ (r : ℝ)
    have : ‖y - c‖ ≤ ‖y - a‖ + ‖a - c‖ := by
      have := norm_add_le (y - a) (a - c)
      rwa [sub_add_sub_cancel] at this
    linarith
  have hJ : Joined D a y := ⟨{(p, q, r)}, by rw [rUnion_singleton]; exact
    (convex_closedBall _ _).isPreconnected, by rw [rUnion_singleton]; exact hsub,
    by rw [rUnion_singleton]; exact hamem, by rw [rUnion_singleton]; exact hymem⟩
  obtain ⟨s, h1, h2, h3, h4⟩ := hJ
  exact ⟨⟨s, h1, h2, h3, h4⟩, ⟨s, h1, h2, h4, h3⟩⟩

theorem joined_trans {D : Set ℂ} {a b c : ℂ} (h1 : Joined D a b) (h2 : Joined D b c) :
    Joined D a c := by
  obtain ⟨s, hs, hsD, has, hbs⟩ := h1
  obtain ⟨t, ht, htD, hbt, hct⟩ := h2
  refine ⟨s ∪ t, ?_, ?_, ?_, ?_⟩ <;> rw [rUnion_union]
  · exact hs.union b hbs hbt ht
  · exact union_subset hsD htD
  · exact Or.inl has
  · exact Or.inr hct

/-- **Any two points of an open connected set are joined by a chain of rational balls.** -/
theorem chain_of_open {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) {a b : ℂ}
    (ha : a ∈ D) (hb : b ∈ D) : Joined D a b :=
  hc.induction₂' (Joined D) (fun z hz => nhdsWithin_le_nhds (joined_near hD hz))
    (fun _ _ _ _ _ _ h1 h2 => joined_trans h1 h2) ha hb

/-! ### Runs are good -/

/-- **The good event from a bounded filling.** -/
theorem good_of_fill {x : ℝ} {T : Set Sph} {S K : Set ℂ} (hTS : T ⊆ pt '' S)
    (hfill : InteractingSLE.IsFilling K S) (hSc : IsCompact S) (hKb : Bornology.IsBounded K)
    (hx : (x : ℂ) ∈ closure (QuantumZipper.H \ K)) :
    ∃ R : ℕ, T ⊆ pt '' closedBall (0 : ℂ) R ∧
      ∀ n : ℕ, ∃ s ∈ Adm x n R, ∀ b ∈ s, Disjoint T (pt '' rball b) := by
  obtain ⟨⟨z0, -, hcc⟩, -⟩ := hfill
  obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hKb
  obtain ⟨R₂, hR₂⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hSc.isBounded
  set R : ℕ := ⌈max R₁ R₂⌉₊ with hRdef
  have hR1 : R₁ ≤ R := (le_max_left _ _).trans (Nat.le_ceil _)
  have hR2 : R₂ ≤ R := (le_max_right _ _).trans (Nat.le_ceil _)
  set D := QuantumZipper.H \ K with hD
  have hDo : IsOpen D := by
    rw [← hcc]
    exact (QuantumZipper.isOpen_H.sdiff hSc.isClosed).connectedComponentIn
  have hDc : IsPreconnected D := by rw [← hcc]; exact isPreconnected_connectedComponentIn
  have hDS : D ⊆ QuantumZipper.H \ S := by rw [← hcc]; exact connectedComponentIn_subset _ _
  have hfar : farPt R ∈ D := by
    refine ⟨show (0 : ℝ) < (R : ℝ) + 1 by positivity, fun hK => ?_⟩
    have h := hR₁ hK
    rw [mem_closedBall, dist_zero_right, norm_farPt] at h
    linarith
  refine ⟨R, fun y hy => ?_, fun n => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hTS hy
    exact ⟨z, closedBall_subset_closedBall hR2 (hR₂ hz), rfl⟩
  obtain ⟨q, hqD, hqx⟩ := Metric.mem_closure_iff.1 hx (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨s, hsc, hsD, hqs, hfs⟩ := chain_of_open hDo hDc hqD hfar
  refine ⟨s, ⟨hsc, fun z hz => (hsD hz).1, hfs, q, hqs, ?_⟩, fun b hb => ?_⟩
  · rw [← dist_eq_norm, dist_comm]; exact hqx
  · refine Set.disjoint_left.2 fun y hyT hyb => ?_
    obtain ⟨z, hz, rfl⟩ := hTS hyT
    obtain ⟨z', hz', e⟩ := hyb
    have : z' = z := OnePoint.coe_injective e
    exact (hDS (hsD (mem_iUnion₂.2 ⟨b, hb, this ▸ hz'⟩))).2 hz

/-- **Along every run the path is in the good tip event.** -/
theorem tip_good {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hg : a.generated)
    {x : ℝ} (hx0 : x ≠ 0) (hf : (Curve.ofRaw (PathMeasurable.raw a)).finish = pole)
    (hvis : ∃ t ∈ unitInterval, (Curve.ofRaw (PathMeasurable.raw a)).run t = realPt x) :
    Curve.ofRaw (PathMeasurable.raw a) ∈ GoodTip x := by
  set p := PathMeasurable.raw a with hp
  have hgood := PathMeasurable.good_of_generated hg
  have hpu : ∀ u : unitInterval, (u : ℝ) < 1 →
      p u = pt (a.η ((u : ℝ) / (1 - u)).toNNReal) := fun u hu => by
    rw [hp, PathMeasurable.raw_apply, if_pos hgood, N6_2.fromTime_of_lt hu]
  have hp1 : p 1 = pole := by rwa [N4_3Rep.finish_ofRaw] at hf
  have hp0 : p 0 = pt 0 := by
    rw [hpu 0 (by norm_num)]
    simp [hg.1.1]
  have hl : a.life = ⊤ := by
    by_contra hne
    rw [hp, PathMeasurable.raw_apply, if_pos hgood, Set.Icc.coe_one, N6_2.fromTime_one,
      Stage.endPoint, if_neg hne] at hp1
    exact OnePoint.coe_ne_infty _ hp1
  have h10 : p 1 ≠ p 0 := by rw [hp1, hp0]; exact fun h => OnePoint.coe_ne_infty _ h.symm
  have hz1 : realPt x ≠ p 1 := by rw [hp1]; exact OnePoint.coe_ne_infty _
  obtain ⟨s₀, hps₀, hs₀1, hsub⟩ := through_sub_raw h10 hz1 (firstTime_lt_one hf hvis)
  set σ : ℝ≥0 := ((s₀ : ℝ) / (1 - s₀)).toNNReal with hσ
  have hησ : a.η σ = x := by
    have h := hps₀
    rw [hpu s₀ hs₀1] at h
    exact OnePoint.coe_injective h
  have hσ0 : 0 < σ := by
    refine lt_of_le_of_ne bot_le fun h => hx0 ?_
    have : (x : ℂ) = 0 := by rw [← hησ, ← h]; exact hg.1.1
    exact_mod_cast this
  have hTS : stopT x (Curve.ofRaw p) ⊆ pt '' (a.η '' Icc 0 σ) := by
    refine hsub.trans ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_lt hu.2 hs₀1
    refine ⟨a.η ((u : ℝ) / (1 - u)).toNNReal, ⟨_, ⟨bot_le, ?_⟩, rfl⟩, (hpu u hu1).symm⟩
    refine Real.toNNReal_le_toNNReal ?_
    have hus : (u : ℝ) ≤ s₀ := hu.2
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hSc : IsCompact (a.η '' Icc 0 σ) :=
    isCompact_Icc.image_of_continuousOn (hg.1.2.1.mono fun t _ =>
      show (t : ℝ≥0∞) ≤ a.life by rw [hl]; exact le_top)
  obtain ⟨hfill, hcl⟩ := tip_stage hW hW0 hg hl σ
  rw [hησ] at hcl
  obtain ⟨R, hR, hn⟩ := good_of_fill hTS hfill hSc (hull_bounded hW hσ0) hcl
  exact mem_iUnion.2 ⟨R, hR, mem_iInter.2 fun n => by
    obtain ⟨s, hs, hd⟩ := hn n
    exact mem_iUnion₂.2 ⟨s, hs, hd⟩⟩

/-! ### Clause `h3` almost surely -/

/-- **Clause `h3` almost surely**, with no measurability assumption. -/
theorem ae_tip' {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {x : ℝ} (hx0 : x ≠ 0)
    (hv : ∀ᵐ c ∂chordal K w, x ∈ c.realTrace) : ∀ᵐ c ∂chordal K w, c ∈ TipEvent x := by
  obtain ⟨e, X, hR, -, -⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have hch := N6_3.chordal_eq_raw hK hw hR
  obtain ⟨hXm, ⟨F, B, hEv⟩, hae⟩ := hR
  have hmeas : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  have hgood : ∀ᵐ c ∂chordal K w, c ∈ GoodTip x := by
    rw [hch] at hc hv ⊢
    have hc' := (ae_map_iff hmeas.aemeasurable N15_3.measurableSet_finish_pole).1 hc
    have hv' := ae_of_ae_map hmeas.aemeasurable hv
    refine (ae_map_iff hmeas.aemeasurable (measurableSet_goodTip x)).2 ?_
    filter_upwards [hEv.2.2.2.2.2, hae, hc', hv'] with ω hp hfg hf hxv
    obtain ⟨t, ht, e⟩ := hxv
    exact tip_good hfg.1.1 hp.1 hfg.2 hx0 hf ⟨t, ht, e⟩
  exact hgood.mono fun c h => goodTip_sub x h

/-- **Node 15.3 from the single visit.** -/
theorem n15_3_of_visit (K : ℝ) (hK : narrow K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hs : J ⊆ s.ray) (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace)
    (h4 : ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) → ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w,
        c.visits (realPt x) = 1 ∧ N15_3Acc.SoleAt (c.through {realPt x}).trace (realPt x) :=
  n15_3_of K hK w hw hc s J hs hf
    (fun I hIJ _ _ _ x hx _ => ae_tip' (by linarith [hK.1]) hw.1 hc
      (ne_zero_of_ray (hs (hIJ hx))) (hf.mono fun c h => h (hIJ hx))) h4

end IGBlueprint.Lib.N15_3P
