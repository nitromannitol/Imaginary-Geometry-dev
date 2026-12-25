import IGBlueprint.Boundary
import IGBlueprint.Lib.ExtMillerWuGi
import IGBlueprint.Lib.N5_4FinLand
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N15_4HitEvent
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N27_3FinSamp
import IGBlueprint.Lib.N27_3K7Side
import IGBlueprint.Lib.N27_4FinOrder
import IGBlueprint.Lib.N61_1F

/-!
# Half discs at real points: constant data, translation and scaling

For constant boundary data the line from any real point is a translate of one chordal curve, whose law
does not change under dilations.

* `line_law`: the law of a boundary line is a translated chordal law.
* `chord_dil`: for constant data this chordal law is invariant under dilations.
* `s1_scale`: the chance that the line from `p - 2^(-j)` lands to the right of `p` inside the ball of
  radius `K 2^(-j)` depends only on `K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.HalfDisc

open IGBlueprint.Lib IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin

/-- Constant boundary data. -/
def flat (c : ℝ) : Steps := ⟨fun _ => c, ∅⟩

/-- The start points `p - 2^(-j)`. -/
def startPt (p : ℝ) (j : ℕ) : ℝ := p - (1 / 2 : ℝ) ^ j

/-- The line of angle `θ` from `p - 2^(-j)` hits the real line to the right of `p` before it leaves the
ball of radius `K 2^(-j)` about `p`. -/
def LandsOver (k c θ p K : ℝ) (j : ℕ) : Set HField :=
  {g | ∃ t ∈ Ioo (0 : ℝ) 1, ∃ y : ℝ, p < y ∧
    ((flat c).line k (startPt p j) θ g).run t = realPt y ∧
    ((flat c).line k (startPt p j) θ g).run '' Icc 0 t ⊆ pt '' ball (p : ℂ) (K * (1 / 2 : ℝ) ^ j)}

variable {k c θ : ℝ}

/-! ## The word of constant data -/

theorem flat_valid (c : ℝ) : (flat c).valid := fun _ _ => Eventually.of_forall fun _ => rfl

theorem flat_out (c : ℝ) (s : Side) (y : ℝ) : outL (flat c).value s y = c := by
  cases s
  · show limL (fun _ => c) y = c
    exact limL_eq (Eventually.of_forall fun _ => rfl)
  · show limR (fun _ => c) y = c
    exact limR_eq (Eventually.of_forall fun _ => rfl)

theorem flat_cum (hk : 0 < k) (c x θ : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    s.sign * lam k * (1 + ((flat c).word k x θ).cum s r) = c + θ * chi k := by
  rw [cum_out hk (flat_valid c) x θ s hr, flat_out]

theorem flat_cum_eq (hk : 0 < k) (c x x' θ : ℝ) (s : Side) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    ((flat c).word k x θ).cum s r = ((flat c).word k x' θ).cum s r' := by
  have h := (flat_cum hk c x θ s hr).trans (flat_cum hk c x' θ s hr').symm
  have hl : 0 < lam k := InteractingSLE.Sec4.sleLambda_pos hk
  have hs : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hl.ne'
  linarith [mul_left_cancel₀ hs h]

theorem flat_legal (hk : flowing k) (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) (x : ℝ) :
    ((flat c).word k x θ).legal := by
  refine ⟨word_ordered _ k x θ, fun s r hr => ?_⟩
  have h := flat_cum hk.1 c x θ s hr
  have hl : 0 < lam k := InteractingSLE.Sec4.sleLambda_pos hk.1
  have hx : 0 < π * chi k := mul_pos Real.pi_pos (InteractingSLE.Sec4.chiC_pos hk.1 hk.2)
  by_contra hc
  rw [not_lt] at hc
  have h1 : 0 ≤ lam k * (-2 - ((flat c).word k x θ).cum s r) := mul_nonneg hl.le (by linarith)
  cases s
  · have h2 : -1 * lam k * (1 + ((flat c).word k x θ).cum .left r) = c + θ * chi k := h
    nlinarith [hv.2]
  · have h2 : 1 * lam k * (1 + ((flat c).word k x θ).cum .right r) = c + θ * chi k := h
    nlinarith [hv.1]

/-! ## The law of a boundary line -/

/-- **The law of a line from a real point is the translated chordal law of its word.** -/
theorem line_law (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ) :
    b.law.map (b.line k x θ) = (chordal k (b.word k x θ)).map fun A => A.map (translate (x : ℂ)) := by
  have hp := N42_1Fin.prob_law hk hb
  have ho := word_ordered b k x θ
  obtain ⟨η, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) (N27_4Fin.gff_law hb)
  obtain ⟨h', hT, hm, hP⟩ := flow_path hk.1 hF (A := fun ω => completedTrace (η ω) (ζ ω))
    (Eventually.of_forall fun _ => rfl)
  have e : h' = fun g => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) g :=
    funext fun ω => (N27_4Fin.translate_eq (hT ω)).symm
  have hG := N15_6.fieldGraph_graphPath hk.1 ho
  have h1 : b.law.map h' = (paired k (b.word k x θ)).map Prod.snd := by
    rw [← hP.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP.1]
    rfl
  have h2 : ((paired k (b.word k x θ)).map Prod.snd).map (graphPath k (b.word k x θ)) = chordal k (b.word k x θ) := by
    rw [Measure.map_map hG.1 measurable_snd, ← N15_6.paired_fst hk.1 ho]
    exact Measure.map_congr hG.2
  have h3 : b.line k x θ = (fun A : Curve => A.map (translate (x : ℂ))) ∘ graphPath k (b.word k x θ) ∘ h' := by
    rw [e]; rfl
  rw [h3, ← Measure.map_map (N61_1.measurable_cmap (continuous_translate _)) (hG.1.comp hm),
    ← Measure.map_map hG.1 hm, h1, h2]

/-- The chordal curve of constant data. -/
def chord (k c θ : ℝ) : Measure Curve := chordal k ((flat c).word k 0 θ)

theorem chord_eq (hk : flowing k) (c x θ : ℝ) : chordal k ((flat c).word k x θ) = chord k c θ :=
  N14_1.chordal_eq_of_cum hk.1 (word_ordered _ k x θ) (word_ordered _ k 0 θ)
    fun s _ hr => flat_cum_eq hk.1 c x 0 θ s hr hr

theorem flat_line_law (hk : flowing k) (c x θ : ℝ) :
    (flat c).law.map ((flat c).line k x θ) = (chord k c θ).map fun A => A.map (translate (x : ℂ)) := by
  rw [line_law hk (flat_valid c), chord_eq hk]

/-- **The chordal law of constant data does not change under dilations.** -/
theorem chord_dil (hk : flowing k) (c θ : ℝ) {r : ℝ} (hr : 0 < r) :
    (chord k c θ).map (fun A => A.map (dilation r)) = chord k c θ := by
  have ho := word_ordered (flat c) k 0 θ
  rw [chord, ← N61_1.chordal_wdil' hk.1 ho hr]
  refine N14_1.chordal_eq_of_cum hk.1 (N61_1.ordered_wdil hr ho) ho fun s x hx => ?_
  rw [N5_4Fin.cum_dil hr]
  exact flat_cum_eq hk.1 c 0 0 θ s (div_nonneg hx hr.le) hx

theorem chord_prob (hk : flowing k) (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) :
    IsProbabilityMeasure (chord k c θ) :=
  StageLaw.isProbabilityMeasure_chordal hk.1 (word_ordered (flat c) k 0 θ)

/-- The chordal curve starts at the origin, ends at infinity and is finite before its end. -/
theorem chord_ends (hk : flowing k) (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) :
    ∀ᵐ A ∂chord k c θ, A.run 0 = pt 0 ∧ A.run 1 = pole ∧ ∀ t ∈ Ico (0 : ℝ) 1, A.run t ≠ pole := by
  have hl := flat_legal hk hv 0
  filter_upwards [N4_5ZY.ae_rooted_noPole ⟨hk.1, hk.2.le⟩ (ready_of_legal hl), N19_2.ae_finish_legal hk.1 hl]
    with A h1 h2
  exact ⟨h1.1, h2, h1.2⟩

theorem run_zero_map {f : Sph → Sph} (hf : Continuous f) (A : Curve) : (A.map f).run 0 = f (A.run 0) := by
  show (A.map f).start = _
  rw [N61_1.map_eq_ofRaw hf, N4_3Rep.start_ofRaw]
  exact congrArg f (N1_2.run_eq_rep A 0).symm

theorem run_one_map {f : Sph → Sph} (hf : Continuous f) (A : Curve) : (A.map f).run 1 = f (A.run 1) := by
  show (A.map f).finish = _
  rw [N61_1.map_eq_ofRaw hf, N4_3Rep.finish_ofRaw]
  exact congrArg f (N1_2.run_eq_rep A 1).symm

theorem line_ends (hk : flowing k) (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) (x : ℝ) :
    ∀ᵐ g ∂(flat c).law, ((flat c).line k x θ g).run 0 = realPt x ∧ ((flat c).line k x θ g).run 1 = pole := by
  refine ae_of_ae_map (p := fun A : Curve => A.run 0 = realPt x ∧ A.run 1 = pole)
    (N27_3Fin.measurable_line hk (flat c) x θ).aemeasurable ?_
  have : BorelSpace Sph := ⟨rfl⟩
  have hm : MeasurableSet {A : Curve | A.run 0 = realPt x ∧ A.run 1 = pole} :=
    (N1_1.measurable_run 0 (measurableSet_singleton (realPt x))).inter
      (N1_1.measurable_run 1 (measurableSet_singleton pole))
  have ht := continuous_translate (x : ℂ)
  rw [flat_line_law hk, ae_map_iff (N61_1.measurable_cmap ht).aemeasurable hm]
  filter_upwards [chord_ends hk hv] with A hA
  rw [run_zero_map ht, run_one_map ht, hA.1, hA.2.1]
  refine ⟨?_, rfl⟩
  show pt (0 + (x : ℂ)) = pt (x : ℂ)
  rw [zero_add]

/-! ## Landings -/

/-- A landing of the image of a curve under an affine map. -/
theorem land_map {g : ℂ → ℂ} (hg : Continuous (atInfinity g)) {J J' : Set ℝ} {F : Set ℂ}
    (hJ : ∀ z : ℂ, (∃ x ∈ J, (x : ℂ) = g z) ↔ ∃ x ∈ J', (x : ℂ) = z) (A : Curve) :
    A.map (atInfinity g) ∈ N5_4Fin.Land J F ↔ A ∈ N5_4Fin.Land J' (g ⁻¹' F) := by
  have h1 : ∀ q : Sph, atInfinity g q ∈ realPt '' J ↔ q ∈ realPt '' J' := fun q => by
    induction q using OnePoint.rec with
    | infty =>
      exact iff_of_false (fun ⟨x, _, h⟩ => OnePoint.coe_ne_infty _ h) fun ⟨x, _, h⟩ => OnePoint.coe_ne_infty _ h
    | coe z =>
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨x', hx', h'⟩ := (hJ z).1 ⟨x, hx, OnePoint.coe_injective h⟩
        exact ⟨x', hx', congrArg pt h'⟩
      · rintro ⟨x, hx, h⟩
        obtain ⟨x', hx', h'⟩ := (hJ z).2 ⟨x, hx, OnePoint.coe_injective h⟩
        exact ⟨x', hx', congrArg pt h'⟩
  have h2 : ∀ q : Sph, atInfinity g q ∈ pt '' F ↔ q ∈ pt '' (g ⁻¹' F) := fun q => by
    induction q using OnePoint.rec with
    | infty =>
      exact iff_of_false (fun ⟨x, _, h⟩ => OnePoint.coe_ne_infty _ h) fun ⟨x, _, h⟩ => OnePoint.coe_ne_infty _ h
    | coe z =>
      constructor
      · rintro ⟨w, hw, h⟩
        have h' : w = g z := OnePoint.coe_injective h
        exact ⟨z, by rw [mem_preimage, ← h']; exact hw, rfl⟩
      · rintro ⟨w, hw, h⟩
        have h' : w = z := OnePoint.coe_injective h
        exact ⟨g z, by rw [← h']; exact hw, rfl⟩
  rw [N61_1.map_eq_ofRaw hg, N5_4Fin.mem_land_ofRaw]
  exact exists_congr fun t => and_congr (h1 _) (forall₂_congr fun u _ => h2 _)

/-- A compact set of finite points in an increasing union of open sets lies in one of them. -/
theorem inside_one {S : Set Sph} (hS : IsCompact S) {U : ℕ → Set ℂ} (hU : ∀ n, IsOpen (U n)) (hm : Monotone U)
    (h : S ⊆ pt '' ⋃ n, U n) : ∃ n, S ⊆ pt '' U n := by
  refine hS.elim_directed_cover (fun n => pt '' U n)
    (fun n => OnePoint.isOpenEmbedding_coe.isOpenMap _ (hU n)) (by rwa [image_iUnion] at h) ?_
  exact directed_of_isDirected_le fun m n hmn => image_mono (hm hmn)

theorem prefix_compact (A : Curve) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsCompact (A.run '' Icc 0 t) :=
  isCompact_Icc.image_of_continuousOn
    ((N1_2.continuousOn_run A).mono fun _ hu => ⟨hu.1, hu.2.trans ht.2⟩)

theorem mem_land_iff {J : Set ℝ} {F : Set ℂ} {A : Curve} : A ∈ N5_4Fin.Land J F ↔
    ∃ t ∈ unitInterval, A.run t ∈ realPt '' J ∧ A.run '' Icc 0 t ⊆ pt '' F := by
  rw [N5_4Fin.mem_land_run]
  constructor
  · rintro ⟨t, h1, h2⟩
    refine ⟨t, t.2, h1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact h2 ⟨u, hu.1, hu.2.trans t.2.2⟩ hu.2
  · rintro ⟨t, ht, h1, h2⟩
    exact ⟨⟨t, ht⟩, h1, fun u hu => h2 ⟨u, ⟨u.2.1, hu⟩, rfl⟩⟩

/-- The landing event of an open half line inside a ball is measurable. -/
theorem measurableSet_land (a : ℝ) (z : ℂ) (R : ℝ) : MeasurableSet (N5_4Fin.Land (Ioi a) (ball z R)) := by
  have e : N5_4Fin.Land (Ioi a) (ball z R) = ⋃ n : ℕ, {A : Curve | ∃ t ∈ unitInterval,
      A.run t ∈ realPt '' Icc (a + 1 / ((n : ℝ) + 1)) (a + n) ∧
        A.run '' Icc 0 t ⊆ pt '' closedBall z (R - 1 / ((n : ℝ) + 1))} := by
    ext A
    rw [mem_land_iff, mem_iUnion]
    constructor
    · rintro ⟨t, ht, ⟨y, hy, he⟩, h2⟩
      have hy' : 0 < y - a := sub_pos.2 hy
      have hmono : Monotone fun n : ℕ => ball z (R - 1 / ((n : ℝ) + 1)) := fun m n hmn =>
        ball_subset_ball (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
          (by have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
              linarith)) _)
      obtain ⟨n₀, h0⟩ := inside_one (prefix_compact A ht) (fun n => isOpen_ball) hmono (h2.trans (image_mono fun w hw => by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball.1 hw))
        exact mem_iUnion.2 ⟨n, mem_ball.2 (by linarith)⟩))
      have h3 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < y - a :=
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hy'
      have h4 : ∀ᶠ n : ℕ in atTop, y - a ≤ (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
      obtain ⟨n, h5, h6, h7⟩ := (h3.and (h4.and (eventually_ge_atTop n₀))).exists
      exact ⟨n, t, ht, ⟨y, ⟨by linarith, by linarith⟩, he⟩,
        h0.trans (image_mono ((hmono h7).trans ball_subset_closedBall))⟩
    · rintro ⟨n, t, ht, ⟨y, hy, he⟩, h2⟩
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨t, ht, ⟨y, mem_Ioi.2 (by linarith [hy.1]), he⟩,
        h2.trans (image_mono (closedBall_subset_ball (by linarith)))⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => N15_4.measurable_hit_prefix ?_ ?_
  · exact (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  · exact ((isCompact_closedBall z _).image OnePoint.continuous_coe).isClosed

/-! ## The probability of a landing -/

/-- For a line with the right ends the event `LandsOver` is a landing of the curve. -/
theorem lands_iff {p K : ℝ} {j : ℕ} {g : HField} (h0 : ((flat c).line k (startPt p j) θ g).run 0 = realPt (startPt p j))
    (h1 : ((flat c).line k (startPt p j) θ g).run 1 = pole) :
    g ∈ LandsOver k c θ p K j ↔
      (flat c).line k (startPt p j) θ g ∈ N5_4Fin.Land (Ioi p) (ball (p : ℂ) (K * (1 / 2 : ℝ) ^ j)) := by
  rw [mem_land_iff]
  constructor
  · rintro ⟨t, ht, y, hy, he, h2⟩
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, ⟨y, hy, he.symm⟩, h2⟩
  · rintro ⟨t, ht, ⟨y, hy, he⟩, h2⟩
    have hs : startPt p j < p := sub_lt_self p (by positivity)
    have ht0 : t ≠ 0 := by
      rintro rfl
      have h3 : y = startPt p j := Complex.ofReal_injective (OnePoint.coe_injective (he.trans h0))
      exact absurd (hs.trans hy) (by rw [h3]; exact lt_irrefl _)
    have ht1 : t ≠ 1 := by
      rintro rfl
      exact OnePoint.coe_ne_infty _ (he.trans h1)
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht1⟩, y, hy, he.symm, h2⟩

theorem lands_curve (hk : flowing k) (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) (p K : ℝ) (j : ℕ) :
    (flat c).law ((flat c).line k (startPt p j) θ ⁻¹' N5_4Fin.Land (Ioi p) (ball (p : ℂ) (K * (1 / 2 : ℝ) ^ j))) =
      chord k c θ (N5_4Fin.Land (Ioi 1) (ball 1 K)) := by
  set s : ℝ := (1 / 2 : ℝ) ^ j with hs
  have hs0 : 0 < s := by positivity
  have hx : startPt p j = p - s := rfl
  have ht := continuous_translate ((startPt p j : ℝ) : ℂ)
  have hd := N61_1.continuous_dilation hs0.ne'
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  rw [← Measure.map_apply (N27_3Fin.measurable_line hk _ _ _) (measurableSet_land _ _ _), flat_line_law hk,
    Measure.map_apply (N61_1.measurable_cmap ht) (measurableSet_land _ _ _)]
  have e1 : (fun A : Curve => A.map (translate ((startPt p j : ℝ) : ℂ))) ⁻¹' N5_4Fin.Land (Ioi p) (ball (p : ℂ) (K * s)) =
      N5_4Fin.Land (Ioi s) (ball (s : ℂ) (K * s)) := by
    ext A
    refine (land_map (g := fun z => z + ((startPt p j : ℝ) : ℂ)) (J' := Ioi s) ht (fun z => ?_) A).trans ?_
    · constructor
      · rintro ⟨x, h, he⟩
        refine ⟨x - startPt p j, ?_, by push_cast; rw [he]; ring⟩
        have : p < x := h
        show s < x - startPt p j
        rw [hx]; linarith
      · rintro ⟨x, h, he⟩
        refine ⟨x + startPt p j, ?_, by push_cast; rw [he]⟩
        have : s < x := h
        show p < x + startPt p j
        rw [hx]; linarith
    · have : (fun z : ℂ => z + ((startPt p j : ℝ) : ℂ)) ⁻¹' ball (p : ℂ) (K * s) = ball (s : ℂ) (K * s) := by
        ext z
        rw [mem_preimage, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, hx]
        have : z + ((p - s : ℝ) : ℂ) - p = z - s := by push_cast; ring
        rw [this]
      rw [this]
  rw [e1]
  conv_lhs => rw [← chord_dil hk c θ hs0]
  rw [Measure.map_apply (N61_1.measurable_cmap hd) (measurableSet_land _ _ _)]
  congr 1
  ext A
  refine (land_map (g := fun z => (s : ℂ) * z) (J' := Ioi 1) hd (fun z => ?_) A).trans ?_
  · constructor
    · rintro ⟨x, h, he⟩
      refine ⟨x / s, ?_, by push_cast; rw [he]; field_simp⟩
      show 1 < x / s
      rw [lt_div_iff₀ hs0, one_mul]; exact h
    · rintro ⟨x, h, he⟩
      refine ⟨s * x, ?_, by push_cast; rw [he]⟩
      have : 1 < x := h
      show s < s * x
      nlinarith
  · have : (fun z : ℂ => (s : ℂ) * z) ⁻¹' ball (s : ℂ) (K * s) = ball (1 : ℂ) K := by
      ext z
      rw [mem_preimage, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm]
      have : (s : ℂ) * z - s = s * (z - 1) := by ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, mul_comm K s]
      exact mul_lt_mul_iff_right₀ hs0
    rw [this]

/-- The chance of `LandsOver` in terms of one curve. -/
theorem lands_prob (hk : flowing k) (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) (p K : ℝ) (j : ℕ) :
    (flat c).law (LandsOver k c θ p K j) = chord k c θ (N5_4Fin.Land (Ioi 1) (ball 1 K)) := by
  rw [← lands_curve hk hv p K j]
  refine measure_congr ?_
  filter_upwards [line_ends hk hv (startPt p j)] with g hg
  exact propext (lands_iff hg.1 hg.2)

/-- **Scaling and translation.** -/
theorem s1_scale (k c θ : ℝ) (hk : flowing k)
    (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) (p K : ℝ) (j : ℕ) :
    (flat c).law (LandsOver k c θ p K j) = (flat c).law (LandsOver k c θ 0 K 0) := by
  rw [lands_prob hk hv, lands_prob hk hv]

end IGBlueprint.PrintedIV.HalfDisc
