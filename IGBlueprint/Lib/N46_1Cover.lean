import IGBlueprint.Lib.N46_1Walls
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N29_1Dyadic
import IGBlueprint.Lib.N29_2TipLogRead
import IGBlueprint.Lib.N29_8NameRay
import IGBlueprint.Lib.N34_4_SampleWalls
import IGBlueprint.Lib.N31_6Fin

/-! 46.1, the measure part of the covering step of the joining. Turning the field by a height `c` that tends to
infinity moves the deck index of a fixed wall of the turned field to minus infinity. The turned field has the law of
the field, and a proper line meets no far half strip below a given slab. Hence some turn puts a given point below
the wall (and, for `c` tending to minus infinity, some turn puts it above). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-! ### Far half strips -/

/-- A proper line stays above some height in a given slab. -/
theorem properLine_slab_lower {f : ℝ → ℂ} (hf : ProperLine f) (A : ℝ) :
    ∃ N : ℕ, ∀ t, |(f t).re| < A → -(N : ℝ) ≤ (f t).im := by
  have h1 : ∀ᶠ t in atTop, A ≤ (f t).re := hf.hi.eventually (eventually_ge_atTop A)
  have h2 : ∀ᶠ t in atBot, (f t).re ≤ -A := hf.lo.eventually (eventually_le_atBot (-A))
  obtain ⟨b, hb⟩ := eventually_atTop.1 h1
  obtain ⟨a, ha⟩ := eventually_atBot.1 h2
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := a) (b := b)).bddBelow_image
    (Complex.continuous_im.comp hf.cont).continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge (-m)
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨h3, h4⟩ := abs_lt.1 ht
  have hta : a ≤ t := by
    by_contra h
    exact absurd (ha t (not_le.1 h).le) (not_le.2 h3)
  have htb : t ≤ b := by
    by_contra h
    exact absurd (hb t (not_le.1 h).le) (not_le.2 h4)
  have := hm ⟨t, ⟨hta, htb⟩, rfl⟩
  simp only [Function.comp_apply] at this
  linarith

/-- A proper line stays below some height in a given slab. -/
theorem properLine_slab_upper {f : ℝ → ℂ} (hf : ProperLine f) (A : ℝ) :
    ∃ N : ℕ, ∀ t, |(f t).re| < A → (f t).im ≤ N := by
  have h1 : ∀ᶠ t in atTop, A ≤ (f t).re := hf.hi.eventually (eventually_ge_atTop A)
  have h2 : ∀ᶠ t in atBot, (f t).re ≤ -A := hf.lo.eventually (eventually_le_atBot (-A))
  obtain ⟨b, hb⟩ := eventually_atTop.1 h1
  obtain ⟨a, ha⟩ := eventually_atBot.1 h2
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image
    (Complex.continuous_im.comp hf.cont).continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge m
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨h3, h4⟩ := abs_lt.1 ht
  have hta : a ≤ t := by
    by_contra h
    exact absurd (ha t (not_le.1 h).le) (not_le.2 h3)
  have htb : t ≤ b := by
    by_contra h
    exact absurd (hb t (not_le.1 h).le) (not_le.2 h4)
  have := hm ⟨t, ⟨hta, htb⟩, rfl⟩
  simp only [Function.comp_apply] at this
  linarith

/-- A point under a half strip which the line does not meet is on the lower side. -/
theorem mem_downSet_of_strip {f : ℝ → ℂ} {A M : ℝ} (h : ∀ t, |(f t).re| < A → M ≤ (f t).im)
    {z : ℂ} (hz : |z.re| < A) (hzM : z.im < M) : z ∈ downSet f := by
  have hA : 0 < A := (abs_nonneg _).trans_lt hz
  set T : Set ℂ := {w | -A < w.re} ∩ {w | w.re < A} ∩ {w | w.im < M} with hT
  have hTc : Convex ℝ T :=
    ((convex_halfSpace_re_gt (-A)).inter (convex_halfSpace_re_lt A)).inter (convex_halfSpace_im_lt M)
  have hTs : T ⊆ (range f)ᶜ := by
    rintro w ⟨⟨h1, h2⟩, h3⟩ ⟨t, rfl⟩
    exact absurd (h t (abs_lt.2 ⟨h1, h2⟩)) (not_le.2 h3)
  have hzT : z ∈ T := ⟨⟨(abs_lt.1 hz).1, (abs_lt.1 hz).2⟩, hzM⟩
  show ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range f)ᶜ (y * Complex.I)
  filter_upwards [eventually_lt_atBot M] with y hy
  have hyT : (y : ℂ) * Complex.I ∈ T := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [hA, hy]
  exact hTc.isPreconnected.subset_connectedComponentIn hyT hTs hzT

/-- A point over a half strip which the line does not meet is on the upper side. -/
theorem mem_upSet_of_strip {f : ℝ → ℂ} {A M : ℝ} (h : ∀ t, |(f t).re| < A → (f t).im ≤ M)
    {z : ℂ} (hz : |z.re| < A) (hzM : M < z.im) : z ∈ upSet f := by
  have hA : 0 < A := (abs_nonneg _).trans_lt hz
  set T : Set ℂ := {w | -A < w.re} ∩ {w | w.re < A} ∩ {w | M < w.im} with hT
  have hTc : Convex ℝ T :=
    ((convex_halfSpace_re_gt (-A)).inter (convex_halfSpace_re_lt A)).inter (convex_halfSpace_im_gt M)
  have hTs : T ⊆ (range f)ᶜ := by
    rintro w ⟨⟨h1, h2⟩, h3⟩ ⟨t, rfl⟩
    exact absurd (h t (abs_lt.2 ⟨h1, h2⟩)) (not_le.2 h3)
  have hzT : z ∈ T := ⟨⟨(abs_lt.1 hz).1, (abs_lt.1 hz).2⟩, hzM⟩
  show ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range f)ᶜ (y * Complex.I)
  filter_upwards [eventually_gt_atTop M] with y hy
  have hyT : (y : ℂ) * Complex.I ∈ T := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [hA, hy]
  exact hTc.isPreconnected.subset_connectedComponentIn hyT hTs hzT

/-! ### Moving a bad event by maps which keep the law -/

/-- If the bad events `B N` decrease to a null set, and for each `N` some law preserving map `T k` sends the
failure of `E k` into `B N`, then almost every point is in some `E k`. -/
theorem ae_exists_of_moved {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (T : ℕ → α → α) (hT : ∀ k, MeasurePreserving (T k) μ μ) (B : ℕ → Set α)
    (hB : ∀ N, NullMeasurableSet (B N) μ) (hanti : Antitone B) (h0 : ∀ᵐ y ∂μ, ∃ N, y ∉ B N)
    (E : ℕ → Set α) (hE : ∀ N, ∃ k, ∀ᵐ x ∂μ, T k x ∉ B N → x ∈ E k) :
    ∀ᵐ x ∂μ, ∃ k, x ∈ E k := by
  have h1 : μ (⋂ N, B N) = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h0)
    simp only [mem_setOf_eq, not_exists, not_not]
    exact fun N => mem_iInter.1 hy N
  have h2 : Tendsto (fun N => μ (B N)) atTop (𝓝 0) := by
    rw [← h1]
    exact tendsto_measure_iInter_atTop hB hanti ⟨0, measure_ne_top μ _⟩
  have h3 : ∀ N, μ {x | ¬∃ k, x ∈ E k} ≤ μ (B N) := by
    intro N
    obtain ⟨k, hk⟩ := hE N
    rw [← (hT k).measure_preimage (hB N)]
    refine measure_mono_ae ?_
    filter_upwards [hk] with x hx hne
    by_contra hnot
    exact hne ⟨k, hx hnot⟩
  rw [ae_iff]
  exact le_antisymm (ge_of_tendsto' h2 h3) bot_le

/-! ### The wall of one angle -/

variable {K : ℝ} {p : Seed}

/-- The wall of angle `α` is a proper line whose values at rational times are read by measurable functions. -/
theorem exists_wall_reader (hp : p.good) (hk : p.q < 4) (α : ℝ) :
    ∃ V : ℚ → WPField p.r → ℂ, (∀ q, AEMeasurable (V q) (wpField p.r)) ∧
      ∀ᵐ x ∂wpField p.r, ProperLine (N40_3Fin.wl p α x.rep) ∧ ∀ q : ℚ, V q x = N40_3Fin.wl p α x.rep q := by
  have hΦ := N40_2Rep.planeVersion_spec hp hk
  obtain ⟨S, hS, hSo⟩ := N40_3Fin.exists_wall hp hk α
  choose M hM hMe using fun q : ℚ => N29_2.exists_measurable_tipLog_at (q : ℝ)
  have hr := N21_2.seed_r_pos hp
  refine ⟨fun q x => M q (N29_8.rayLimit (S x.rep)), fun q => ?_, ?_⟩
  · exact ((hM q).comp (N29_8.measurable_rayLimit.comp (hS.meas.comp (N21_2.measurable_rep hr)))).aemeasurable
  have hmX : ∀ᵐ y ∂entrance p, Continuous y.1.X := by
    have h : ∀ᵐ e ∂p.rayLaw, Continuous e.X := (N21_3.rayLaw_planeLaw _ hp).2.1.mono fun _ h => h.2.1
    rw [← N24_5.Closed.map_fst_entrance hp] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hX' : ∀ᵐ h ∂plaw p, Continuous (con (planeVersion p) α h).X :=
    ae_read hp hΦ 0 _ (Q := fun y => Continuous y.1.X) hmX
  filter_upwards [hSo, N40_3Fin.of_plaw hp hS.seq, N40_3Fin.of_plaw hp (ae_con hp hk hΦ α),
    N40_3Fin.of_plaw hp hX'] with x h1 h2 h3 hXc
  obtain ⟨j, h2⟩ := h2
  have e : N40_3Fin.wl p α x.rep = line (con (planeVersion p) α x.rep) j := by
    show (sheets p α (originRay p α x.rep).sequence 0).pos = _
    rw [← h1, h2, N31_6Fin.sheets_pos h3, add_zero]
  refine ⟨e ▸ properLine h3 j, fun q => ?_⟩
  have hn := logProps h3
  have hs : N34_4.SampleRay (con (planeVersion p) α x.rep).sequence :=
    ⟨_, rfl, gen_of_nice h3, hn.toTipProps, (N20_0.continuous_of_generated (gen_of_nice h3)).1,
      hXc, hn.ne⟩
  have hs' : N34_4.SampleRay (S x.rep) := by
    rw [h2, ← Lib.PlaneTurn.sequence_addIndex]
    exact N34_4.sampleRay_addIndex hs j
  obtain ⟨b, hb, hg, ht, hU, hX, hne⟩ := hs'
  show M q (N29_8.rayLimit (S x.rep)) = N40_3Fin.wl p α x.rep q
  have hw : N40_3Fin.wl p α x.rep q = deck 0 (Ray.logPath ⊤ (S x.rep) q) := by
    show (sheets p α (originRay p α x.rep).sequence 0).pos q = _
    rw [← h1]
    rfl
  rw [hw, hb, N29_8.rayLimit_sequence ht hU hX, hMe q b hg (hne _)]
  have h := N29_1.logPath_sequence ht 0 (q : ℝ)
  rw [← Lib.PlaneTurn.sequence_addIndex, N25_1.addIndex_zero] at h
  rw [h]
  simp [deck]

/-- A continuous path meets an open set at a rational time if it meets it at all. -/
theorem forall_of_rat {f : ℝ → ℂ} (hf : Continuous f) {O : Set ℂ} (hO : IsOpen O) (h : ∀ q : ℚ, f q ∉ O) :
    ∀ t, f t ∉ O := by
  intro t ht
  obtain ⟨_, hy, q, rfl⟩ := Rat.denseRange_cast.inter_open_nonempty (f ⁻¹' O) (hO.preimage hf) ⟨t, ht⟩
  exact h q hy

/-- The turn of the field by `c` keeps the law. -/
theorem measurePreserving_raise (hp : p.good) (c : ℝ) :
    MeasurePreserving (fun x : WPField p.r => x.raise c) (wpField p.r) (wpField p.r) :=
  ⟨N29_1.measurable_modField_raise (N21_2.seed_r_pos hp) c, N29_1.wpField_map_raise hp c⟩

/-- The representative of the turned field: the turn, then a multiple of `r`, which goes to minus infinity with
the turn. -/
theorem raise_rep (hp : p.good) (c : ℝ) (x : WPField p.r) :
    ∃ j : ℤ, (x.raise c).rep = shift x.rep (c + j * p.r) ∧ -⌊c / p.r⌋ - 1 ≤ j ∧ j ≤ -⌊c / p.r⌋ := by
  have hr := N21_2.seed_r_pos hp
  refine ⟨-⌊(shift x.rep c) (unitTest ⊤) / p.r⌋, ?_, ?_⟩
  · show (reduceField p.r (shift x.rep c)).rep = _
    rw [N21_2.rep_reduce hr, N21_2.canon, N25_2Pin.shift_shift]
  have h0 : x.rep (unitTest ⊤) ∈ Ico 0 p.r := by
    obtain ⟨g, hg⟩ := Quot.exists_rep x
    have : (reduceField p.r g).rep (unitTest ⊤) ∈ Ico 0 p.r := by
      rw [N21_2.rep_reduce hr]
      exact N21_2.canon_mem hr g
    rwa [show reduceField p.r g = x from hg] at this
  have h1 : (shift x.rep c) (unitTest ⊤) = x.rep (unitTest ⊤) + c := by
    rw [N25_2Pin.shift_apply, N21_2.mass_unitTest, mul_one]
  have h2 : ⌊c / p.r⌋ ≤ ⌊(shift x.rep c) (unitTest ⊤) / p.r⌋ := by
    refine Int.floor_le_floor (div_le_div_of_nonneg_right ?_ hr.le)
    rw [h1]; linarith [h0.1]
  have h3 : ⌊(shift x.rep c) (unitTest ⊤) / p.r⌋ ≤ ⌊c / p.r⌋ + 1 := by
    rw [← Int.floor_add_one]
    refine Int.floor_le_floor ?_
    rw [div_add_one hr.ne']
    refine div_le_div_of_nonneg_right ?_ hr.le
    rw [h1]; linarith [h0.2]
  omega

private theorem deck_re (j : ℤ) (u : ℂ) : (deck j u).re = u.re := by
  simp [deck, fullTurn]

private theorem deck_im (j : ℤ) (u : ℂ) : (deck j u).im = u.im + 2 * π * j := by
  simp [deck, fullTurn]

/-- **Some turn puts the point below the wall.** `j k x` is the deck index at which the point is seen in the
field turned by `c k`; it goes to minus infinity uniformly. -/
theorem ae_cover_down (hp : p.good) (hk : p.q < 4) (α : ℝ) (u : ℂ) (c : ℕ → ℝ) (j : ℕ → WPField p.r → ℤ)
    (hj : ∀ M : ℤ, ∃ k, ∀ x, j k x ≤ M) :
    ∀ᵐ x ∂wpField p.r, ∃ k, deck (j k x) u ∈ downSet (N40_3Fin.wl p α (x.raise (c k)).rep) := by
  obtain ⟨V, hV, hVe⟩ := exists_wall_reader hp hk α
  set A : ℝ := |u.re| + 1 with hA
  haveI : IsProbabilityMeasure (wpField p.r) :=
    (Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hp).exists).1
  set O : ℕ → Set ℂ := fun N => {w | |w.re| < A ∧ w.im < -(N : ℝ)} with hO
  have hOo : ∀ N, IsOpen (O N) := fun N =>
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  set B : ℕ → Set (WPField p.r) := fun N => ⋃ q : ℚ, V q ⁻¹' O N with hBd
  refine ae_exists_of_moved (wpField p.r) (fun k x => x.raise (c k))
    (fun k => measurePreserving_raise hp (c k)) B
    (fun N => NullMeasurableSet.iUnion fun q => (hV q).nullMeasurableSet_preimage (hOo N).measurableSet)
    ?_ ?_ (fun k => {x | deck (j k x) u ∈ downSet (N40_3Fin.wl p α (x.raise (c k)).rep)}) ?_
  · intro N N' h x hx
    obtain ⟨q, hq⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨q, hq.1, hq.2.trans_le ?_⟩
    exact neg_le_neg (by exact_mod_cast h)
  · filter_upwards [hVe] with x hx
    obtain ⟨N, hN⟩ := properLine_slab_lower hx.1 A
    refine ⟨N, fun h => ?_⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1 h
    rw [mem_preimage, hx.2 q] at hq
    exact absurd (hN q hq.1) (not_le.2 hq.2)
  intro N
  obtain ⟨M, hM⟩ : ∃ M : ℤ, u.im + 2 * π * M < -(N : ℝ) := by
    obtain ⟨M, hM⟩ := exists_int_lt ((-(N : ℝ) - u.im) / (2 * π))
    have h2 := (lt_div_iff₀ Real.two_pi_pos).1 hM
    exact ⟨M, by linarith⟩
  obtain ⟨k, hk'⟩ := hj M
  refine ⟨k, ?_⟩
  have hae := (measurePreserving_raise hp (c k)).quasiMeasurePreserving.ae hVe
  filter_upwards [hae] with x hx hnot
  have hline : ∀ t, |(N40_3Fin.wl p α (x.raise (c k)).rep t).re| < A →
      -(N : ℝ) ≤ (N40_3Fin.wl p α (x.raise (c k)).rep t).im := by
    intro t ht
    by_contra hlt
    refine forall_of_rat hx.1.cont (hOo N) (fun q hq => hnot ?_) t ⟨ht, not_le.1 hlt⟩
    exact mem_iUnion.2 ⟨q, by rw [mem_preimage, hx.2 q]; exact hq⟩
  refine mem_downSet_of_strip hline (by rw [deck_re]; linarith) ?_
  rw [deck_im]
  have : (j k x : ℝ) ≤ M := by exact_mod_cast hk' x
  nlinarith [Real.pi_pos]

/-- **Some turn puts the point above the wall.** -/
theorem ae_cover_up (hp : p.good) (hk : p.q < 4) (α : ℝ) (u : ℂ) (c : ℕ → ℝ) (j : ℕ → WPField p.r → ℤ)
    (hj : ∀ M : ℤ, ∃ k, ∀ x, M ≤ j k x) :
    ∀ᵐ x ∂wpField p.r, ∃ k, deck (j k x) u ∈ upSet (N40_3Fin.wl p α (x.raise (c k)).rep) := by
  obtain ⟨V, hV, hVe⟩ := exists_wall_reader hp hk α
  set A : ℝ := |u.re| + 1 with hA
  haveI : IsProbabilityMeasure (wpField p.r) :=
    (Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hp).exists).1
  set O : ℕ → Set ℂ := fun N => {w | |w.re| < A ∧ (N : ℝ) < w.im} with hO
  have hOo : ∀ N, IsOpen (O N) := fun N =>
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  set B : ℕ → Set (WPField p.r) := fun N => ⋃ q : ℚ, V q ⁻¹' O N with hBd
  refine ae_exists_of_moved (wpField p.r) (fun k x => x.raise (c k))
    (fun k => measurePreserving_raise hp (c k)) B
    (fun N => NullMeasurableSet.iUnion fun q => (hV q).nullMeasurableSet_preimage (hOo N).measurableSet)
    ?_ ?_ (fun k => {x | deck (j k x) u ∈ upSet (N40_3Fin.wl p α (x.raise (c k)).rep)}) ?_
  · intro N N' h x hx
    obtain ⟨q, hq⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨q, hq.1, lt_of_le_of_lt ?_ hq.2⟩
    exact_mod_cast h
  · filter_upwards [hVe] with x hx
    obtain ⟨N, hN⟩ := properLine_slab_upper hx.1 A
    refine ⟨N, fun h => ?_⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1 h
    rw [mem_preimage, hx.2 q] at hq
    exact absurd (hN q hq.1) (not_le.2 hq.2)
  intro N
  obtain ⟨M, hM⟩ : ∃ M : ℤ, (N : ℝ) < u.im + 2 * π * M := by
    obtain ⟨M, hM⟩ := exists_int_gt (((N : ℝ) - u.im) / (2 * π))
    have h2 := (div_lt_iff₀ Real.two_pi_pos).1 hM
    exact ⟨M, by linarith⟩
  obtain ⟨k, hk'⟩ := hj M
  refine ⟨k, ?_⟩
  have hae := (measurePreserving_raise hp (c k)).quasiMeasurePreserving.ae hVe
  filter_upwards [hae] with x hx hnot
  have hline : ∀ t, |(N40_3Fin.wl p α (x.raise (c k)).rep t).re| < A →
      (N40_3Fin.wl p α (x.raise (c k)).rep t).im ≤ N := by
    intro t ht
    by_contra hlt
    refine forall_of_rat hx.1.cont (hOo N) (fun q hq => hnot ?_) t ⟨ht, not_le.1 hlt⟩
    exact mem_iUnion.2 ⟨q, by rw [mem_preimage, hx.2 q]; exact hq⟩
  refine mem_upSet_of_strip hline (by rw [deck_re]; linarith) ?_
  rw [deck_im]
  have : (M : ℝ) ≤ j k x := by exact_mod_cast hk' x
  nlinarith [Real.pi_pos]

/-- **A fixed point is on no origin ray**, of any angle. -/
theorem ae_off_wall (hp : p.good) (hk : p.q < 4) (α : ℝ) (z : ℂ) (hz : z ≠ 0) :
    ∀ᵐ x ∂wpField p.r, ∀ w : ℂ, Complex.exp w = z → w ∉ range (N40_3Fin.wl p α x.rep) := by
  have hΦ := N40_2Rep.planeVersion_spec hp hk
  obtain ⟨S, hS, hSo⟩ := N40_3Fin.exists_wall hp hk α
  have hm : ∀ᵐ y ∂entrance p, z ∉ range y.1.η := by
    have h := ae_notMem_range hp hk hz
    rw [← N24_5.Closed.map_fst_entrance hp] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hz' : ∀ᵐ h ∂plaw p, z ∉ range (con (planeVersion p) α h).η :=
    ae_read hp hΦ 0 _ (Q := fun y => z ∉ range y.1.η) hm
  filter_upwards [hSo, N40_3Fin.of_plaw hp hS.seq, N40_3Fin.of_plaw hp (ae_con hp hk hΦ α),
    N40_3Fin.of_plaw hp hz'] with h h1 h2 h3 h4
  obtain ⟨j, h2⟩ := h2
  rintro w hw ⟨t, ht⟩
  have e : N40_3Fin.wl p α h.rep = line (con (planeVersion p) α h.rep) j := by
    show (sheets p α (originRay p α h.rep).sequence 0).pos = _
    rw [← h1, h2, N31_6Fin.sheets_pos h3, add_zero]
  refine h4 ⟨t, ?_⟩
  rw [← hw, ← ht, e]
  unfold line
  rw [N29_1.exp_deck, N29_1.exp_tipLog ((logProps h3).tip t) ((logProps h3).ne t)]

end IGBlueprint.Lib.N46_1
