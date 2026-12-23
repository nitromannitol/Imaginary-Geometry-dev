import IGBlueprint.Lib.N46_3FinSep

/-!
# Node 46.3: the test of the separator at a bounded end is a Borel condition

`Tst`: the test with rational points only. `tst_iff`: at a bounded end it is the test. `Mf.tst_meas`: it is Borel in the path, the time and the
two marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib InwardLift
open IGBlueprint.Lib.N45_1Fin (drives_pre chart lg bd zero_D fin_cl impression_cont ft mem_cl_D Chart)

/-! ### The copies of the prefix -/

variable {e : InwardLift} {s : ℝ}

/-- Near a point only a compact part of the past is seen. -/
theorem copy_near (hv : e.valid) (c : ℂ) : ∃ N ∈ 𝓝 c, ∃ A : ℝ, ∀ (i : ℤ) (r : ℝ), deck i (e.L r) ∈ N → A ≤ r := by
  have h1 : (pt '' closedBall 0 (‖Complex.exp c‖ + 1))ᶜ ∈ 𝓝 pole :=
    (((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl).mem_nhds
      (by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty _ hz)
  obtain ⟨A, h2⟩ := eventually_atBot.1 (hv.2.1 h1)
  refine ⟨Complex.exp ⁻¹' closedBall (Complex.exp c) 1, Complex.continuous_exp.continuousAt (closedBall_mem_nhds _ one_pos), A, fun i r h => ?_⟩
  by_contra h4
  refine h2 r (not_le.1 h4).le (mem_image_of_mem pt (mem_closedBall_zero_iff.2 ?_))
  have hX : Complex.exp (deck i (e.L r)) = e.X r := by
    rw [deck, Complex.exp_add, show (fullTurn : ℂ) * i * Complex.I = i * (2 * π * Complex.I) by rw [ft]; push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, (hv.2.2.2.2.1 _).1]
  have h5 := mem_closedBall_iff_norm.1 h
  rw [hX] at h5
  linarith [norm_le_norm_add_norm_sub' (e.X r) (Complex.exp c)]

theorem deck_cts (i : ℤ) : Continuous (deck i) := by unfold deck; fun_prop

theorem copy_closed (hv : e.valid) (s : ℝ) (i : ℤ) : IsClosed (e.prefixCopy s i) := by
  rw [← closure_subset_iff_isClosed]
  intro c hc
  obtain ⟨N, hN, A, hA⟩ := copy_near hv c
  have hK : IsCompact (deck i '' (e.L '' Icc A (e.phys s))) := (isCompact_Icc.image hv.2.2.2.1).image (deck_cts i)
  have h1 : c ∈ closure (deck i '' (e.L '' Icc A (e.phys s))) := by
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨y, ⟨y1, y2⟩, _, ⟨r, hr, rfl⟩, rfl⟩ := mem_closure_iff_nhds.1 hc _ (inter_mem hV hN)
    exact ⟨_, y1, _, ⟨r, ⟨hA i r y2, hr⟩, rfl⟩, rfl⟩
  rw [hK.isClosed.closure_eq] at h1
  exact image_mono (image_mono Icc_subset_Iic_self) h1

theorem copies_closed (hv : e.valid) (s : ℝ) (j : ℤ) : IsClosed (⋃ i : {i : ℤ // i ≠ j}, e.prefixCopy s i) := by
  refine LocallyFinite.isClosed_iUnion (fun c => ?_) fun i => copy_closed hv s i
  obtain ⟨N, hN, A, hA⟩ := copy_near hv c
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := A) (b := e.phys s)).exists_bound_of_continuousOn hv.2.2.2.1.continuousOn
  refine ⟨N ∩ closedBall c 1, inter_mem hN (closedBall_mem_nhds _ one_pos), ?_⟩
  have h1 : {i : ℤ | |(i : ℝ)| ≤ B + ‖c‖ + 1}.Finite := by
    refine (finite_Icc (-⌈B + ‖c‖ + 1⌉) ⌈B + ‖c‖ + 1⌉).subset fun i hi => ?_
    have h2 := abs_le.1 (show |(i : ℝ)| ≤ _ from hi)
    have h3 := Int.le_ceil (B + ‖c‖ + 1)
    exact ⟨by exact_mod_cast (show (-(⌈B + ‖c‖ + 1⌉ : ℝ)) ≤ i by linarith), by exact_mod_cast h2.2.trans h3⟩
  refine (h1.preimage (f := (Subtype.val : {i : ℤ // i ≠ j} → ℤ)) Subtype.val_injective.injOn).subset ?_
  rintro ⟨i, hi⟩ ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, h2, h3⟩
  show |(i : ℝ)| ≤ _
  have h4 := hB r ⟨hA i r h2, hr⟩
  have h5 := mem_closedBall_iff_norm.1 h3
  have h6 : ‖((fullTurn : ℂ) * i * Complex.I)‖ = 2 * π * |(i : ℝ)| := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_intCast, ft, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
  have h7 : ‖((fullTurn : ℂ) * i * Complex.I)‖ ≤ 1 + ‖c‖ + B := by
    have h8 : ((fullTurn : ℂ) * i * Complex.I) = (deck i (e.L r) - c) + c - e.L r := by unfold deck; ring
    rw [h8]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h5 le_rfl)) h4)
  rw [h6] at h7
  nlinarith [Real.pi_gt_three, abs_nonneg (i : ℝ)]

/-! ### The test with rational points -/

/-- The interval of the angles of the copy `j`. -/
def lo (a : ℝ) (j : ℤ) : ℝ := a + fullTurn * j
def hi (a : ℝ) (j : ℤ) : ℝ := a + fullTurn * (j + 1)

/-- The test. `J` is the impression. -/
def Tst (e : InwardLift) (J : ℝ → ℂ) (s u a : ℝ) : Prop :=
  (0 ≤ u - a ∧ u - a ≤ fullTurn) ∧ ∀ j : ℤ, (∀ q : ℚ, (lo a j < q ∧ (q : ℝ) < hi a j) → J q ∈ e.prefixCopy s j) ∧
    ∀ q₁ q₂ : ℚ, max (q₁ : ℝ) (lo a j) < min (q₂ : ℝ) (hi a j) →
      ∃ q : ℚ, (max (q₁ : ℝ) (lo a j) < q ∧ (q : ℝ) < min (q₂ : ℝ) (hi a j)) ∧ ∀ i : ℤ, i ≠ j → J q ∉ e.prefixCopy s i

theorem lo_hi (a : ℝ) (j : ℤ) : lo a j < hi a j := by
  unfold lo hi; rw [ft]; nlinarith [Real.pi_pos]

theorem tst_iff (hv : e.valid) (hc : e.clock) (hb : ∀ s, Bornology.IsBounded (e.regionAt s)) {u a : ℝ} :
    Tst e (e.impression s) s u a ↔ e.test s u a := by
  have hJ := impression_cont hv hc hb s
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  show _ ↔ MapsTo (e.impression s) (Icc (lo a j) (hi a j)) (e.prefixCopy s j) ∧
    Icc (lo a j) (hi a j) ⊆ closure {x ∈ Icc (lo a j) (hi a j) | ∀ i : ℤ, i ≠ j → e.impression s x ∉ e.prefixCopy s i}
  have hlt := lo_hi a j
  have hrat : ∀ {x y : ℝ}, x < y → Icc x y ⊆ closure (Ioo x y ∩ range ((↑) : ℚ → ℝ)) := fun {x y} hxy => by
    rw [← closure_Ioo hxy.ne]
    exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo) isClosed_closure
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h3 : IsClosed (e.impression s ⁻¹' e.prefixCopy s j) := (copy_closed hv s j).preimage hJ
      exact (hrat hlt).trans (closure_minimal (by rintro _ ⟨hq, q, rfl⟩; exact h1 q hq) h3)
    · intro x hx
      refine mem_closure_iff_nhds.2 fun V hV => ?_
      obtain ⟨V', hV', hVo, hxV⟩ := _root_.mem_nhds_iff.1 hV
      obtain ⟨q, hqV, hq⟩ : ∃ q : ℚ, (q : ℝ) ∈ V' ∧ (q : ℝ) ∈ Ioo (lo a j) (hi a j) := by
        obtain ⟨_, h3, h4, q, rfl⟩ := mem_closure_iff.1 (hrat hlt hx) V' hVo hxV
        exact ⟨q, h3, h4⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVo _ hqV
      rw [Real.ball_eq_Ioo] at hball
      obtain ⟨q₁, a1, a2⟩ := exists_rat_btwn (show (q : ℝ) - ε < q by linarith)
      obtain ⟨q₂, b1, b2⟩ := exists_rat_btwn (show (q : ℝ) < q + ε by linarith)
      obtain ⟨r, ⟨c1, c2⟩, c3⟩ := h2 q₁ q₂ ((max_lt a2 hq.1).trans (lt_min b1 hq.2))
      rw [max_lt_iff] at c1
      rw [lt_min_iff] at c2
      exact ⟨r, hV' (hball ⟨a1.trans c1.1, c2.1.trans b2⟩), ⟨c1.2.le, c2.2.le⟩, c3⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq => h1 ⟨hq.1.le, hq.2.le⟩, fun q₁ q₂ hq => ?_⟩
    obtain ⟨m, hm1, hm2⟩ := exists_between hq
    have hO : IsOpen (Ioo (max (q₁ : ℝ) (lo a j)) (min (q₂ : ℝ) (hi a j))) := isOpen_Ioo
    have hmI : m ∈ Icc (lo a j) (hi a j) := ⟨((le_max_right _ _).trans_lt hm1).le, (hm2.trans_le (min_le_right _ _)).le⟩
    obtain ⟨y, hy1, hy2, hy3⟩ := mem_closure_iff.1 (h2 hmI) _ hO ⟨hm1, hm2⟩
    have hO2 : IsOpen (e.impression s ⁻¹' (⋃ i : {i : ℤ // i ≠ j}, e.prefixCopy s i)ᶜ) := (copies_closed hv s j).isOpen_compl.preimage hJ
    have hy4 : y ∈ e.impression s ⁻¹' (⋃ i : {i : ℤ // i ≠ j}, e.prefixCopy s i)ᶜ := fun h => by
      obtain ⟨⟨i, hi⟩, h3⟩ := mem_iUnion.1 h; exact hy3 i hi h3
    obtain ⟨_, ⟨h5, h6⟩, q, rfl⟩ := mem_closure_iff.1 (Rat.denseRange_cast (𝕜 := ℝ) y) _ (hO.inter hO2) ⟨hy1, hy4⟩
    exact ⟨q, h5, fun i hi h => h6 (mem_iUnion.2 ⟨⟨i, hi⟩, h⟩)⟩

/-! ### Measurability -/

/-- The impression, as a limit along the radius. -/
def imr (e : InwardLift) (s α : ℝ) : ℂ :=
  α * Complex.I + limUnder atTop fun n : ℕ => lg (e.f s) s ((1 - (inc n / 2 : ℝ) : ℝ) * cis α)

theorem rad_mem (n : ℕ) (α : ℝ) : ((1 - (inc n / 2 : ℝ) : ℝ) : ℂ) * cis α ∈ D := by
  refine mem_ball_zero_iff.2 ?_
  have h3 := inc_pos n
  have h4 : (inc n : ℝ) ≤ 1 := by
    unfold inc; push_cast; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith

theorem imr_eq (hv : e.valid) (hc : e.clock) (hb : ∀ s, Bornology.IsBounded (e.regionAt s)) (s : ℝ) : imr e s = e.impression s := by
  funext α
  have hC := chart hc s
  have hcl : cis α ∈ closure D := mem_cl_D.2 (norm_cis _).le
  have h3 : Tendsto (fun n : ℕ => (((1 - (inc n / 2 : ℝ) : ℝ) : ℂ)) * cis α) atTop (𝓝 (cis α)) := by
    have h3 : Tendsto (fun n : ℕ => (((1 - (inc n / 2 : ℝ) : ℝ) : ℂ)) * cis α) atTop (𝓝 (((1 - 0 / 2 : ℝ) : ℂ) * cis α)) :=
      ((Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub (inc_lim.div_const 2))).mul_const _
    simpa using h3
  have h4 := ((hC.bd_spec hcl (fin_cl hv hc hb s hcl)).1).comp (tendsto_nhdsWithin_iff.2 ⟨h3, Eventually.of_forall fun n => rad_mem n α⟩)
  show _ = (α : ℂ) * Complex.I + bd (e.f s) s (cis α)
  unfold imr
  congr 1
  exact h4.limUnder_eq

variable {T : Type} [MeasurableSpace T] {d : T → InwardLift} {w : T → ℝ → ℝ} {σ : T → ℝ}

namespace Mf

variable (M : Mf d w)
include M

theorem comp {T' : Type} [MeasurableSpace T'] {φ : T' → T} (h : Measurable φ) : Mf (d ∘ φ) (w ∘ φ) :=
  ⟨fun t => (M.L t).comp h, fun _ => M.val _, fun _ => M.drv _⟩

theorem imr_meas (hσ : Measurable σ) (α : ℝ) : Measurable fun x => imr (d x) (σ x) α :=
  measurable_const.add (StronglyMeasurable.limUnder fun n => (M.lg_meas hσ measurable_const fun _ => rad_mem n α).stronglyMeasurable).measurable

theorem tst_meas (hσ : Measurable σ) {a : T → ℝ} (ha : Measurable a) :
    MeasurableSet {x | Tst (d x) (imr (d x) (σ x)) (σ x) (w x (σ x)) (a x)} := by
  have hl : ∀ j, Measurable fun x => lo (a x) j := fun j => ha.add_const _
  have hh : ∀ j, Measurable fun x => hi (a x) j := fun j => ha.add_const _
  have hc : ∀ (q : ℚ) (i : ℤ), MeasurableSet {x | imr (d x) (σ x) q ∈ (d x).prefixCopy (σ x) i} := fun q i => M.copy_meas hσ (M.imr_meas hσ q) i
  have hw := (M.drv_meas hσ).sub ha
  unfold Tst
  refine measurableSet_setOfPred.2 (.and (.and ?_ ?_) (.forall fun j => .and (.forall fun q => .imp (.and ?_ ?_) ?_)
    (.forall fun q₁ => .forall fun q₂ => .imp ?_ (.exists fun q => .and (.and ?_ ?_) (.forall fun i => .imp measurable_const (.not ?_))))))
  · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const hw)
  · exact measurableSet_setOfPred.1 (measurableSet_le hw measurable_const)
  · exact measurableSet_setOfPred.1 (measurableSet_lt (hl j) measurable_const)
  · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hh j))
  · exact measurableSet_setOfPred.1 (hc q j)
  · exact measurableSet_setOfPred.1 (measurableSet_lt (measurable_const.max (hl j)) (measurable_const.min (hh j)))
  · exact measurableSet_setOfPred.1 (measurableSet_lt (measurable_const.max (hl j)) measurable_const)
  · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const (measurable_const.min (hh j)))
  · exact measurableSet_setOfPred.1 (hc q i)

theorem bdd_meas : MeasurableSet {x | Bornology.IsBounded ((d x).regionAt 0)} := by
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq ℂ
  have e : {x | Bornology.IsBounded ((d x).regionAt 0)} = ⋃ n : ℕ, ⋂ k : {k // (n : ℝ) < ‖q k‖}, {x | {q k.1} ⊆ points (win ((d x).regionAt 0))}ᶜ := by
    ext x
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, mem_compl_iff, singleton_subset_iff]
    have hpr := N45_1Fin.points_region (M.val x) 0
    constructor
    · intro h
      obtain ⟨R, hR⟩ := h.exists_norm_le
      obtain ⟨n, hn⟩ := exists_nat_ge R
      exact ⟨n, fun k hk => not_le.2 k.2 ((hR _ (hpr.le hk)).trans hn)⟩
    · rintro ⟨n, hn⟩
      refine (isBounded_closedBall (x := (0:ℂ)) (r := n)).subset fun y hy => mem_closedBall_zero_iff.2 (not_lt.1 fun hlt => ?_)
      obtain ⟨_, ⟨h1, h2⟩, k, rfl⟩ := mem_closure_iff.1 (hq y) _ ((win ((d x).regionAt 0)).isOpen.inter
        (isOpen_lt continuous_const continuous_norm)) ⟨hpr.ge hy, hlt⟩
      exact hn ⟨k, h2⟩ h1
  rw [e]
  exact .iUnion fun n => .iInter fun k => ((M.reg_meas measurable_const) (N2_3.measurableSet_subset_window isCompact_singleton)).compl

end Mf

end IGBlueprint.Lib.N46_3Fin
