import IGBlueprint.Lib.N6_5FinHit

/-!
# Node 6.5: late contacts

* `Far σ y`: the curve `y` has contacts with the shore of `σ` at arbitrarily late times;
* `near_pole`: the late real points of a chord are large;
* `tail_hit`: a curve with late contacts visits every neighbourhood of the end on the shore;
* `late_disk`: see `N6_5FinHit`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N15_4Fin (ft_mem)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

def Far (σ : Side) (y : Curve) : Prop :=
  ∀ s : ℝ, s < 1 → ∃ t ∈ Ioo s 1, y.run t ∈ σ.physicalRay

/-- The end of the shore beyond `B`. -/
def farBar (σ : Side) (B : ℝ) : Set Sph :=
  insert pole ((fun r : ℝ => realPt (σ.sign * r)) '' Ici B)

theorem sign_sq (σ : Side) (r : ℝ) : σ.sign * (σ.sign * r) = r := by
  rw [← mul_assoc, N6_6.sign_mul_self, one_mul]

theorem isClosed_farBar (σ : Side) (B : ℝ) : IsClosed (farBar σ B) := by
  have hcl : IsClosed ((fun r : ℝ => ((σ.sign * r : ℝ) : ℂ)) '' Ici B) := by
    have h1 : IsClosed ((fun r : ℝ => σ.sign * r) '' Ici B) := by
      have e : (fun r : ℝ => σ.sign * r) '' Ici B = (fun r : ℝ => σ.sign * r) ⁻¹' Ici B := by
        ext x
        constructor
        · rintro ⟨r, hr, rfl⟩
          show B ≤ σ.sign * (σ.sign * r)
          rw [sign_sq]; exact hr
        · intro hx
          exact ⟨σ.sign * x, hx, sign_sq σ x⟩
      rw [e]
      exact isClosed_Ici.preimage (continuous_const.mul continuous_id)
    have h2 := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ h1
    rwa [image_image] at h2
  have e : (farBar σ B)ᶜ = pt '' ((fun r : ℝ => ((σ.sign * r : ℝ) : ℂ)) '' Ici B)ᶜ := by
    ext z
    induction z using OnePoint.rec with
    | infty =>
      constructor
      · intro h; exact absurd (mem_insert _ _) h
      · rintro ⟨u, -, h⟩; exact absurd h (OnePoint.coe_ne_infty _)
    | coe u =>
      constructor
      · intro h
        refine ⟨u, fun hu => h (Or.inr ?_), rfl⟩
        obtain ⟨r, hr, he⟩ := hu
        exact ⟨r, hr, congrArg pt he⟩
      · rintro ⟨v, hv, he⟩ hu
        have hvu : v = u := OnePoint.coe_injective he
        subst hvu
        rcases hu with h | ⟨r, hr, h⟩
        · exact OnePoint.coe_ne_infty _ h
        · exact hv ⟨r, hr, OnePoint.coe_injective h⟩
  rw [← isOpen_compl_iff, e]
  exact OnePoint.isOpenMap_coe _ hcl.isOpen_compl

theorem farBar_shore {σ : Side} {B : ℝ} (hB : 0 < B) : farBar σ B ⊆ shore σ := by
  rintro z (rfl | ⟨r, hr, rfl⟩)
  · -- the pole is a limit of real points
    refine mem_closure_of_tendsto (N15_4Fin.tendsto_realPt.comp
      (f := fun n : ℕ => σ.sign * ((n : ℝ) + 1)) ?_) (Eventually.of_forall fun n => ?_) (b := atTop)
    · rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
      have e : ∀ n : ℕ, ‖σ.sign * ((n : ℝ) + 1)‖ = (n : ℝ) + 1 := fun n => by
        have h0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
        cases σ <;> simp [Side.sign]
      simp only [Function.comp_def, e]
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    · refine ⟨_, ?_, rfl⟩
      show 0 < σ.sign * (σ.sign * ((n : ℝ) + 1))
      rw [sign_sq]; positivity
  · refine subset_closure ⟨_, ?_, rfl⟩
    show 0 < σ.sign * (σ.sign * r)
    rw [sign_sq]; exact hB.trans_le hr

/-- The late real points of a chord are large. -/
theorem near_pole {y : Curve} (hy : Good y) (B : ℝ) :
    ∃ s < 1, 0 ≤ s ∧ ∀ t ∈ Ioo s 1, ∀ x : ℝ, y.run t = realPt x → B < |x| := by
  have hcl : IsClosed (pt '' Metric.closedBall (0 : ℂ) B) :=
    ((isCompact_closedBall (0 : ℂ) B).image OnePoint.continuous_coe).isClosed
  have h1 : y.run 1 ∈ (pt '' Metric.closedBall (0 : ℂ) B)ᶜ := by
    rw [show y.run 1 = pole from hy.2.2.1]
    rintro ⟨u, -, h⟩
    exact OnePoint.coe_ne_infty _ h
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1
    (hcl.isOpen_compl.preimage (N17_2Window.continuous_run y)) 1 h1
  refine ⟨max 0 (1 - ε), max_lt one_pos (by linarith), le_max_left _ _, fun t ht x he => ?_⟩
  have hb : t ∈ Metric.ball (1 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [(max_lt_iff.1 ht.1).2, ht.2]
  have hm := hεs hb
  by_contra hn
  refine hm ⟨x, ?_, he.symm⟩
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  exact not_lt.1 hn

theorem sign_abs {σ : Side} {x : ℝ} (hx : 0 < σ.sign * x) : |x| = σ.sign * x := by
  rw [← abs_of_pos hx, abs_mul]
  cases σ <;> simp [Side.sign]

/-- **Late contacts enter every end of the shore.** -/
theorem tail_hit {σ : Side} {y : Curve} (hy : Good y) (h : Far σ y) (B : ℝ) :
    y.firstTime (farBar σ B) < 1 := by
  obtain ⟨s, hs, hs0, hsB⟩ := near_pole hy B
  obtain ⟨t, ht, x, hx, he⟩ := h s hs
  have hB := hsB t ht x he.symm
  refine (first_le ⟨hs0.trans ht.1.le, ht.2.le⟩ (Or.inr ⟨σ.sign * x, ?_, ?_⟩)).trans_lt ht.2
  · show B ≤ σ.sign * x
    rw [← sign_abs hx]; exact hB.le
  · show realPt (σ.sign * (σ.sign * x)) = _
    rw [sign_sq]; exact he

variable {τ : Side} {c : Curve} (hc : Good c) {k b : ℝ} {w : Word}

/-- The conditions on a late disk and on an interval `J` of the opposite shore. -/
def LateOk (c : Curve) (τ : Side) (s B : ℝ) (i : Disks τ c) (R₁ R₂ : ℚ) : Prop :=
  s < (representative i).first ∧ (representative i).last < 1 ∧ B < R₁ ∧ (0 : ℝ) < R₁ ∧
    ∀ t ∈ I, c.run t ∈ bar τ.opp R₁ R₂ →
      t ∈ Ioo (representative i).first (representative i).last

/-- The deterministic choice. -/
theorem late_choice (hcon : ∀ s : ℝ, s < 1 → ∃ t ∈ Ioo s 1, t ∈ contacts τ c)
    {Y : Disks τ c → Curve} (hY : ∀ i, Piece c i (Y i)) (hfar : Far τ.opp (pastedPath hc hY))
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) (B : ℝ) :
    ∃ (i : Disks τ c) (R₁ R₂ : ℚ), LateOk c τ s B i R₁ R₂ ∧
      (pastedPath hc hY).firstTime (bar τ.opp R₁ R₂) < 1 := by
  obtain ⟨s', hs', -, hsB⟩ := near_pole hc (max B 0)
  obtain ⟨ζ, hζ, hζc⟩ := hcon (max s s') (max_lt hs hs')
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hu0 : clock hc (pastedPath hc hY) Y ζ < 1 := by
    have := clock_lt hc hY hζc.1 h1I hζ.2
    rwa [clock_one] at this
  obtain ⟨u, hu, hur⟩ := hfar _ hu0
  have huI : u ∈ I := ⟨(clock_run hc hY hζc.1).1.1.trans hu.1.le, hu.2.le⟩
  obtain ⟨t, ht, rfl⟩ := clock_surj hc hY huI
  have hζt : ζ < t := by
    by_contra hn
    exact absurd (clock_le hc hY ht hζc.1 (not_lt.1 hn)) (not_le.2 hu.1)
  have ht1 : t < 1 := by
    refine lt_of_le_of_ne ht.2 fun he => ?_
    have := hu.2
    rw [he, clock_one] at this
    exact lt_irrefl _ this
  have hζ0 : 0 < ζ := hs0.trans_lt ((le_max_left _ _).trans_lt hζ.1)
  rw [(clock_run hc hY ht).2] at hur
  have hsh : pasteRun hc Y t ∈ shore τ.opp := subset_closure hur
  rcases time_cases (σ := τ) hc ht with hct | ⟨i, hi⟩
  · rw [paste_contact hc hct] at hsh
    exact absurd hsh (contact_far hc hct (hζ0.trans hζt) ht1)
  have hf : ζ ≤ (representative i).first :=
    (contact_side hc i hζc).resolve_right fun h => absurd (hi.2.trans_le h) (not_lt.2 hζt.le)
  obtain ⟨ζ₂, hζ₂, hζ₂c⟩ := hcon t ht1
  have hl : (representative i).last < 1 := by
    rcases contact_side hc i hζ₂c with h | h
    · exact absurd (hi.1.trans hζ₂.1) (not_lt.2 h)
    · exact h.trans_lt hζ₂.2
  obtain ⟨t₁, ht₁, he⟩ := opp_visit hc hY (Ioo_subset_Icc_self hi) hsh (hζ0.trans_le hf) hl
  obtain ⟨x, hx, hxe⟩ := hur
  have hrun : c.run t₁ = realPt x := he.trans hxe.symm
  have hxB : max B 0 < |x| := hsB t₁
    ⟨((le_max_right _ _).trans_lt hζ.1).trans_le (hf.trans ht₁.1.le), ht₁.2.trans hl⟩ x hrun
  have hx' : 0 < τ.opp.sign * x := hx
  rw [sign_abs hx'] at hxB
  set r := τ.opp.sign * x with hr
  have hrx : realPt (τ.opp.sign * r) = c.run t₁ := by rw [hr, sign_sq, hrun]
  -- the rest of the holder is a closed set without this point
  have hSc : IsClosed (c.run '' (I \ Ioo (representative i).first (representative i).last)) :=
    ((isCompact_Icc.diff isOpen_Ioo).image (N17_2Window.continuous_run c)).isClosed
  have ht₁I : t₁ ∈ I := ⟨(rep_mem i).1.1.trans ht₁.1.le, ht₁.2.le.trans (rep_mem i).2.1.2⟩
  have hO : IsOpen {q : ℝ | realPt (τ.opp.sign * q) ∉
      c.run '' (I \ Ioo (representative i).first (representative i).last)} :=
    hSc.isOpen_compl.preimage (continuous_real.comp (continuous_const.mul continuous_id))
  have hrO : r ∈ {q : ℝ | realPt (τ.opp.sign * q) ∉
      c.run '' (I \ Ioo (representative i).first (representative i).last)} ∩ Ioi (max B 0) := by
    refine ⟨?_, hxB⟩
    rintro ⟨q, hq, hqe⟩
    rw [hrx] at hqe
    exact hq.2 (hc.1 hq.1 ht₁I hqe ▸ ht₁)
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 (hO.inter isOpen_Ioi) r hrO
  obtain ⟨R₁, h1, h2⟩ := exists_rat_btwn (show r - ε < r by linarith)
  obtain ⟨R₂, h3, h4⟩ := exists_rat_btwn (show r < r + ε by linarith)
  have hball : ∀ q ∈ Icc (R₁ : ℝ) R₂, q ∈ Metric.ball r ε := fun q hq => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hq.1, hq.2]
  have hR := (hεs (hball R₁ ⟨le_rfl, (h2.trans h3).le⟩)).2
  refine ⟨i, R₁, R₂, ⟨((le_max_left _ _).trans_lt hζ.1).trans_le hf, hl,
    (le_max_left _ _).trans_lt hR, (le_max_right _ _).trans_lt hR, fun t htI htJ => ?_⟩, ?_⟩
  · obtain ⟨q, hq, hqe⟩ := htJ
    by_contra hn
    exact (hεs (hball q hq)).1 ⟨t, ⟨htI, hn⟩, hqe.symm⟩
  · refine (first_le (clock_run hc hY ht).1 ?_).trans_lt hu.2
    rw [(clock_run hc hY ht).2, ← he, ← hrx]
    exact ⟨r, ⟨h2.le, h3.le⟩, rfl⟩

/-- **A late disk with a visit of the opposite shore of positive probability.** -/
theorem late_disk (hk : ordinary k) (hw : w.legal) (hb : -2 < b)
    (hcon : ∀ s : ℝ, s < 1 → ∃ t ∈ Ioo s 1, t ∈ contacts τ c)
    (hfar : ∀ᵐ y ∂N5_3Fin.resample k w b τ hc, Far τ.opp y)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) (B : ℝ) :
    ∃ (i : Disks τ c) (R₁ R₂ : ℚ), LateOk c τ s B i R₁ R₂ ∧
      0 < armLaw k w b i {ζ | ¬Disjoint ζ.trace (bar τ.opp R₁ R₂)} := by
  have := countable_disks (σ := τ) hc
  have : ∀ i : Disks τ c, IsProbabilityMeasure (armLaw k w b i) := prob_arm hk.1 hw hb
  have hP : IsProbabilityMeasure (armProd k w b τ c) := by unfold armProd; infer_instance
  by_contra! hno
  have hnull : ∀ q : {q : Disks τ c × ℚ × ℚ // LateOk c τ s B q.1 q.2.1 q.2.2},
      armProd k w b τ c {Y | (glue hc Y).firstTime (bar τ.opp q.1.2.1 q.1.2.2) < 1} = 0 := by
    rintro ⟨⟨i, R₁, R₂⟩, hq⟩
    by_contra hn
    refine (hno i R₁ R₂ hq).not_gt (hit_le hc hk hw hb (isClosed_bar _ _ _) (pole_bar _ _ _)
      (bar_shore hq.2.2.2.1) hq.2.2.2.2 ?_)
    rw [N5_3Fin.resample, Measure.map_apply (measurable_glue hc)
      (measurableSet_hits (isClosed_bar _ _ _))]
    exact pos_iff_ne_zero.2 hn
  have hfar' : ∀ᵐ Y ∂armProd k w b τ c, Far τ.opp (glue hc Y) :=
    ae_of_ae_map (measurable_glue hc).aemeasurable hfar
  have hall : ∀ᵐ Y ∂armProd k w b τ c, False := by
    filter_upwards [ae_pieces hk hc hw hb, hfar',
      measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hnull)] with Y hY h1 h2
    rw [glue_eq hc hY] at h1
    obtain ⟨i, R₁, R₂, hok, hhit⟩ := late_choice hc hcon hY h1 hs0 hs B
    refine h2 (mem_iUnion.2 ⟨⟨⟨i, R₁, R₂⟩, hok⟩, ?_⟩)
    show (glue hc Y).firstTime _ < 1
    rw [glue_eq hc hY]
    exact hhit
  rw [ae_iff] at hall
  simp at hall

end IGBlueprint.Lib.N6_5Fin
