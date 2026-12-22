import IGBlueprint.Lib.N6_3FinReach
import IGBlueprint.Lib.N6_3FinCover
import IGBlueprint.Lib.N6_3FinLines
import IGBlueprint.Lib.N15_1Gaps

/-!
# Node 6.3, final assembly: positive probability of a contact with the holder

* `cut`: a crosscut of the half plane from `0` to a point of the left ray;
* `J`-facts of the pocket word at a right base point: it is ready (`pword_ready`) and its left
  cumulative is `-2` beyond the pocket origin (`pword_left`);
* `far_arc`: the far left points of the pocket coordinate are late points of the holder;
* **`pocket_hit`**: with positive conditional probability the second line meets the holder after a
  given time, and before that it misses a thin strip over `[-M, t]` (IG.tex 2395-2404).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N5_2Fin

local notation "I" => unitInterval

/-- The statement of node 5.4 at `k` (a hypothesis, never proved here). -/
def Land54 (k : ℝ) : Prop :=
  ∀ w : Word, w.ready → ∀ (s : Side) (J : Set ℝ) (r : ℝ), OpenReading w s J r →
    Disjoint J w.marks → r ∈ Ioo (crit k) (avoid k) →
    ∀ a : Curve, Crosscut half a → a.start = pt 0 → a.finish ∈ realPt '' J →
    ∀ T U : Region, IsOpen T → a.trace ⊆ T → U ∈ 𝓝 (pt 0) →
    Positive (chordal k w) {c | ConfinedLanding c J T U (∀ e, w.cum e 0 = 0)}

/-! ### A crosscut -/

/-- The half circle from `0` to `-2r`. -/
def cutRaw (r : ℝ) : RawCurve :=
  ⟨fun u => pt (arcF r (1 - u) - r), OnePoint.continuous_coe.comp
    (((continuous_arcF r).comp (continuous_const.sub continuous_subtype_val)).sub continuous_const)⟩

theorem cutRaw_apply (r : ℝ) (u : I) : cutRaw r u = pt (arcF r (1 - u) - r) := rfl

theorem exists_cut {r : ℝ} (hr : 0 < r) :
    ∃ a : Curve, Crosscut half a ∧ a.start = pt 0 ∧ a.finish = realPt (-(2 * r)) ∧
      ∀ q ∈ a.trace, q ∈ half ∨ q = pt 0 ∨ q = realPt (-(2 * r)) := by
  have hinj : Function.Injective (cutRaw r) := fun a b h => by
    have h1 : arcF r (1 - a) = arcF r (1 - b) := sub_left_injective (OnePoint.coe_injective h)
    have h2 := injOn_arcF hr (show (1 - (a : ℝ)) ∈ I from ⟨by linarith [a.2.2], by linarith [a.2.1]⟩)
      (show (1 - (b : ℝ)) ∈ I from ⟨by linarith [b.2.2], by linarith [b.2.1]⟩) h1
    exact Subtype.ext (by linarith)
  have h0 : cutRaw r 0 = pt 0 := by
    rw [cutRaw_apply, Set.Icc.coe_zero, sub_zero, arcF_one, sub_self]
  have h1 : cutRaw r 1 = realPt (-(2 * r)) := by
    rw [cutRaw_apply, Set.Icc.coe_one, sub_self, arcF_zero]
    show pt (-(r : ℂ) - r) = pt ((-(2 * r) : ℝ) : ℂ)
    congr 1
    push_cast
    ring
  have hmid : ∀ u : I, (u : ℝ) ∈ Ioo (0 : ℝ) 1 → cutRaw r u ∈ half := fun u hu => by
    refine ⟨arcF r (1 - u) - r, ?_, rfl⟩
    show 0 < (arcF r (1 - u) - r).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact arcF_im_pos hr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hfr : ∀ x : ℝ, realPt x ∈ frontier half := fun x => by
    rw [N17_2Far.isOpen_half.frontier_eq]
    exact N4_5B.realPt_mem_frontier x
  have hst : (Curve.ofRaw (cutRaw r)).start = pt 0 := (N4_3Rep.start_ofRaw _).trans h0
  have hfi : (Curve.ofRaw (cutRaw r)).finish = realPt (-(2 * r)) :=
    (N4_3Rep.finish_ofRaw _).trans h1
  refine ⟨Curve.ofRaw (cutRaw r), ⟨N4_5B.simple_ofRaw hinj, ?_, ?_, ?_⟩, hst, hfi, ?_⟩
  · rw [N4_5B.openTrace_ofRaw hinj]
    rintro _ ⟨u, hu, rfl⟩
    exact hmid u hu
  · rw [hst]
    have := hfr 0
    simpa [realPt] using this
  · rw [hfi]
    exact hfr _
  · intro q hq
    rw [N15_3G1Cut.trace_ofRaw] at hq
    obtain ⟨u, rfl⟩ := hq
    rcases u.2.1.eq_or_lt with h | h
    · have : u = 0 := Subtype.ext h.symm
      rw [this, h0]
      exact Or.inr (Or.inl rfl)
    · rcases u.2.2.eq_or_lt with h' | h'
      · have : u = 1 := Subtype.ext h'
        rw [this, h1]
        exact Or.inr (Or.inr rfl)
      · exact Or.inl (hmid u ⟨h, h'⟩)

/-! ### The word of the pocket at a right base point -/

section PWord

variable {p : Pocket} {c : Curve} (hp : p.ofChord c) {k : ℝ} (hk : 0 < k) {b : Steps}
  (hb : b.valid) {ρ y : ℝ} (hρ : 0 < ρ) (hy : p.atReal (p.side.sign * ρ) = y - 0)

include hk hb hρ hy in
theorem pword_ready (hr : ∀ s, -2 < (b.word k y 0).cum s 0) : (pword hp (b.word k 0 0) k ρ).ready := by
  refine IGBlueprint.Lib.N5_2Fin.ready_of_cum (N5_2.word_ordered _ _ _ _) fun s => ?_
  have hz : s.sign * 0 + p.side.sign * ρ ∈ p.side.ray := by
    rw [mul_zero, zero_add]; exact mem_base_ray hρ
  rw [(pword_cum hp hk hb 0 0 hρ hy (s := s) le_rfl hz).2, mul_zero, zero_add, hy, sub_self,
    mul_zero]
  exact hr s

include hk in
/-- Beyond the pocket origin the left cumulative is `-2`. -/
theorem pword_left (w : Word) (hs : p.side = .right) {r : ℝ} (hr : ρ < r) (hr0 : 0 ≤ r) :
    (pword hp w k ρ).cum .left r = -2 := by
  have hval := pst_valid hp w k
  have h1 := cum_out hk hval (p.side.sign * ρ) 0 .left hr0
  have h2 : outL (pst hp w k).value .left (Side.left.sign * r + p.side.sign * ρ) = lam k := by
    have e : outL (pst hp w k).value .left (Side.left.sign * r + p.side.sign * ρ) =
        limL (pst hp w k).value (Side.left.sign * r + p.side.sign * ρ) := by
      simp [outL, Side.select]
    rw [e]
    refine limL_eq ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z < Side.left.sign * r + p.side.sign * ρ := hz
    rw [hs] at hz'
    simp only [Side.sign] at hz'
    have h3 : z ∉ p.side.ray := by
      rw [hs]
      simp only [Side.ray, Side.sign, mem_ofPred_eq, one_mul, not_lt]
      linarith
    refine (ite_eq_right h3).trans ?_
    rw [hs]
    simp [Side.sign]
  rw [h2] at h1
  have h3 : (pword hp w k ρ).cum .left r = ((pst hp w k).word k (p.side.sign * ρ) 0).cum .left r := rfl
  rw [h3]
  have hl := (N4_3.lam_pos hk).ne'
  have h4 : lam k * (((pst hp w k).word k (p.side.sign * ρ) 0).cum .left r + 2) = 0 := by
    simp only [Side.sign] at h1 ⊢
    linear_combination (-1) * h1
  rcases mul_eq_zero.1 h4 with h | h
  · exact absurd h hl
  · linarith

end PWord

/-- **The far left points of the pocket coordinate are late points of the holder.** -/
theorem far_arc {p : Pocket} {c : Curve} (hp : p.ofChord c) (hc : c.Simple) (hs : p.side = .right)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo p.first p.last) :
    ∃ N : ℝ, 0 < N ∧ ∀ x : ℝ, x < -N → ∃ σ ∈ Ioo s₀ p.last, p.chart (realPt x) = c.run σ := by
  obtain ⟨hcont, -, -, -, -⟩ := N5_2L.pocket_chart hp
  have hf0 := hp.1
  have hfl := hp.2.1
  have hl1 := hp.2.2.1
  have hend : p.chart pole = c.run p.last := hp.2.2.2.2.1.1.2.2
  have hK : IsClosed (c.run '' Icc 0 s₀) :=
    (isCompact_Icc.image_of_continuousOn ((continuousOn_run c).mono fun t ht =>
      ⟨ht.1, ht.2.trans (hs₀.2.le.trans hl1)⟩)).isClosed
  have hnot : c.run p.last ∉ c.run '' Icc 0 s₀ := by
    rintro ⟨t, ht, he⟩
    have := hc ⟨ht.1, ht.2.trans (hs₀.2.le.trans hl1)⟩ ⟨hf0.trans hfl.le, hl1⟩ he
    linarith [ht.2, hs₀.2]
  have hpole : pole ∈ closure half := ray_closure_half .right (pole_closure .right)
  have h1 : ∀ᶠ q in 𝓝[closure half] pole, p.chart q ∉ c.run '' Icc 0 s₀ := by
    have h2 : Tendsto p.chart (𝓝[closure half] pole) (𝓝 (p.chart pole)) := hcont pole hpole
    rw [hend] at h2
    exact h2 (hK.isOpen_compl.mem_nhds hnot)
  have hlim : Tendsto realPt atBot (𝓝[closure half] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun x =>
      N9_8.realPt_mem_closure_half x⟩
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    have e : (fun x : ℝ => ‖(x : ℂ)‖) = fun x : ℝ => |x| := by
      funext x; rw [Complex.norm_real, Real.norm_eq_abs]
    rw [e]
    exact tendsto_abs_atBot_atTop
  obtain ⟨N, hN⟩ := eventually_atBot.1 (hlim.eventually h1)
  refine ⟨max 1 (-N), lt_of_lt_of_le one_pos (le_max_left _ _), fun x hx => ?_⟩
  have h3 := le_max_left 1 (-N)
  have h4 := le_max_right 1 (-N)
  have h5 := hN x (by linarith)
  have h6 : p.chart (realPt x) ∈ (p.arc c).openTrace := by
    rw [← hp.2.2.2.2.2.2.2.1]
    refine ⟨realPt x, ⟨x, ?_, rfl⟩, rfl⟩
    show 0 < p.side.opp.sign * x
    rw [hs]
    simp only [Side.opp, Side.sign]
    linarith
  rw [show (p.arc c).openTrace = _ from N15_1.openTrace_part' hc hf0 hfl hl1] at h6
  obtain ⟨σ, hσ, he⟩ := h6
  refine ⟨σ, ⟨?_, hσ.2⟩, he.symm⟩
  by_contra hle
  push Not at hle
  exact h5 ⟨σ, ⟨hf0.trans hσ.1.le, hle⟩, he⟩

/-! ### The contact -/

/-- Points of a pocket path which are in the half plane or near the root are in the Koebe disc. -/
theorem in_koebe {e : Curve} {ρ : ℝ} (hρ : 0 < ρ) (he : e.trace ⊆ closure half) {t : ℝ} (ht : t ∈ I)
    (h : e.run t ∈ half ∨ e.run t ∈ pt '' ball (0 : ℂ) ρ) :
    ∃ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im ∧ e.run t = pt (koe Side.right.sign ρ z) := by
  have key : ∀ ζ : ℂ, (0 < ζ.im ∨ ζ.im = 0 ∧ 0 < ζ.re + ρ) → e.run t = pt ζ →
      ∃ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im ∧ e.run t = pt (koe Side.right.sign ρ z) := by
    intro ζ hζ hζe
    obtain ⟨z, hz, hz0, hz1⟩ := koe_surj (σ := Side.right.sign) (sign_sq' .right) hρ
      (ζ := ζ + ((Side.right.sign * ρ : ℝ) : ℂ)) (by
        rcases hζ with h | ⟨h, h'⟩
        · left; simpa using h
        · right
          refine ⟨by simp [h], ?_⟩
          simpa [Side.sign] using h')
    exact ⟨z, hz, hz0, by rw [hζe, add_right_cancel hz1]⟩
  rcases h with ⟨ζ, hζ, h⟩ | ⟨ζ, hζ, h⟩
  · exact key ζ (Or.inl hζ) h.symm
  · rcases closure_half_cases (he ⟨t, ht, rfl⟩) with h1 | ⟨ζ', hζ', h1⟩
    · rw [h1] at h
      exact absurd h (OnePoint.coe_ne_infty _)
    · have e1 : ζ = ζ' := OnePoint.coe_injective (h.trans h1)
      subst e1
      refine key ζ ?_ h1
      rcases hζ'.lt_or_eq with h2 | h2
      · exact Or.inl h2
      · refine Or.inr ⟨h2.symm, ?_⟩
        have h3 := (abs_le.1 ((Complex.abs_re_le_norm ζ).trans (mem_ball_zero_iff.1 hζ).le)).1
        have h4 := (Complex.abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ)
        linarith [(abs_lt.1 h4).1]

/-- **Positive conditional probability of a contact.** -/
theorem pocket_hit {k : ℝ} (hk : flowing k) (h41 : Local41 k) (h54 : Land54 k) {b : Steps}
    (hb : b.valid) {y M t : ℝ} (hty : t < y) (hr : ∀ s, -2 < (b.word k y 0).cum s 0)
    (Φ : Fam k (b.word k y 0)) {c : Curve} (hc : c.Simple) {p : Pocket} (hp : p.ofChord c)
    (hs : p.side = .right) (hy : realPt y ∈ p.base) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo p.first p.last)
    (hoff : ∀ s ∈ Icc s₀ 1, ∀ x ∈ Icc (-M) y, c.run s ≠ realPt x)
    {μ : Measure HField} [IsProbabilityMeasure μ]
    (hG : InteractingSLE.IsGFFWithBoundaryData μ (p.inPocket k) (p.pocketHeights (b.word k 0 0) k)
      (p.changes (b.word k 0 0)))
    (hgood : ∀ᵐ h ∂μ, Φ.good (shiftField y h)) :
    ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → ∀ A : HField → Prop, (∀ᵐ h ∂μ, A h) →
      ∃ h, A h ∧ ∃ τ ∈ I, ∃ σ ∈ Ioo s₀ p.last, c.run σ = (rootLine k b y h).run τ ∧
        ∀ r ∈ Icc 0 τ, (rootLine k b y h).run r ∉ strip (-M - η) (t + η) η := by
  have hk0 := hk.1
  obtain ⟨hcont, -, hmaps, -, hreal⟩ := N5_2L.pocket_chart hp
  -- the root in the pocket coordinate
  obtain ⟨_, ⟨ρ, hρr, rfl⟩, hρe⟩ := hy
  have hρ : 0 < ρ := by rw [hs] at hρr; simpa [Side.ray, Side.sign] using hρr
  have hsρ : p.side.sign * ρ = ρ := by rw [hs]; simp [Side.sign]
  have hyρ : p.atReal (p.side.sign * ρ) = y - 0 := by
    rw [hsρ, sub_zero]
    exact Complex.ofReal_injective (OnePoint.coe_injective ((hreal ρ hρr).symm.trans hρe))
  have hwr := pword_ready hp hk0 hb hρ hyρ hr
  set wh := pword hp (b.word k 0 0) k ρ with hwh
  -- the far interval
  obtain ⟨N, hN0, hN⟩ := far_arc hp hc hs hs₀
  obtain ⟨N₁, hN₁⟩ := (N7_1H.finite_marks wh).isBounded.exists_norm_le
  set N' : ℝ := max (N + ρ) (max N₁ 1) with hN'
  have hN1 : N + ρ ≤ N' := le_max_left _ _
  have hN2 : N₁ ≤ N' := (le_max_left _ _).trans (le_max_right _ _)
  have hN3 : 1 ≤ N' := (le_max_right _ _).trans (le_max_right _ _)
  have hJread : OpenReading wh .left (Iio (-N')) (-2) := by
    refine ⟨isOpen_Iio, isConnected_Iio, fun x hx => ?_, fun x hx => ?_⟩
    · have : x < -N' := hx
      show 0 < Side.left.sign * x
      simp only [Side.sign]; linarith
    · have h1 : x < -N' := hx
      rw [abs_of_neg (by linarith)]
      exact pword_left hp hk0 _ hs (by linarith) (by linarith)
  have hJmarks : Disjoint (Iio (-N')) wh.marks := by
    rw [disjoint_left]
    intro x hx hxm
    have h1 : x < -N' := hx
    have h2 := hN₁ x hxm
    rw [Real.norm_eq_abs, abs_of_neg (by linarith)] at h2
    linarith
  have hrange : (-2 : ℝ) ∈ Ioo (crit k) (avoid k) := by
    constructor
    · unfold crit; linarith [hk.2]
    · unfold avoid; linarith [hk.1]
  -- the crosscut and its image
  obtain ⟨a, ha, ha0, ha1, hacases⟩ := exists_cut (r := (N' + 1) / 2) (by linarith)
  have ha1' : a.finish = realPt (-(N' + 1)) := by rw [ha1]; congr 1; ring
  set Ψ : Sph → Sph := fun q => p.chart (translate (ρ : ℂ) q) with hΨ
  have htr : MapsTo (translate (ρ : ℂ)) (closure half) (closure half) :=
    N5_2L.translate_closure (Complex.ofReal_im _)
  have hΨc : ContinuousOn Ψ (closure half) :=
    hcont.comp (N5_2.continuous_translate _).continuousOn htr
  have hΨJ : ∀ x : ℝ, x < -N' → ∃ σ ∈ Ioo s₀ p.last, Ψ (realPt x) = c.run σ := by
    intro x hx
    obtain ⟨σ, hσ, h⟩ := hN (x + ρ) (by linarith)
    refine ⟨σ, hσ, ?_⟩
    rw [← h]
    show p.chart (pt ((x : ℂ) + (ρ : ℂ))) = p.chart (pt ((x + ρ : ℝ) : ℂ))
    push_cast
    rfl
  have hatr : a.trace ⊆ closure half := fun q hq => by
    rcases hacases q hq with h | h | h
    · exact subset_closure h
    · rw [h]
      have := N9_8.realPt_mem_closure_half 0
      simpa [realPt] using this
    · rw [h]; exact N9_8.realPt_mem_closure_half _
  have hK : IsClosed (Ψ '' a.trace) :=
    ((N37_3.isCompact_trace a).image_of_continuousOn (hΨc.mono hatr)).isClosed
  have hKoff : ∀ x ∈ Icc (-M) t, realPt x ∉ Ψ '' a.trace := by
    rintro x hx ⟨q, hq, hqe⟩
    rcases hacases q hq with h | h | h
    · have h1 : Ψ q ∈ half := hmaps (N5_2L.translate_half (Complex.ofReal_im _) h)
      rw [hqe] at h1
      exact (N4_5B.realPt_mem_frontier x).2 h1
    · have h1 : Ψ q = realPt y := by
        rw [h, ← hρe]
        show p.chart (pt ((0 : ℂ) + (ρ : ℂ))) = _
        rw [zero_add]
        rfl
      have h2 : x = y := Complex.ofReal_injective (OnePoint.coe_injective (hqe.symm.trans h1))
      linarith [hx.2]
    · obtain ⟨σ, hσ, h1⟩ := hΨJ (-(N' + 1)) (by linarith)
      rw [h, ← ha1, ha1'] at hqe
      exact hoff σ ⟨hσ.1.le, hσ.2.le.trans hp.2.2.1⟩ x ⟨hx.1, by linarith [hx.2]⟩
        (h1.symm.trans hqe)
  obtain ⟨η₀, hη₀, hstrip⟩ := strip_small hK hKoff
  refine ⟨η₀, hη₀, fun η hη0 hη A hA => ?_⟩
  set S := strip (-M - η) (t + η) η with hS
  have hSc : IsClosed S := (isCompact_strip _ _ _).isClosed
  set T : Region := (closure half ∩ Ψ ⁻¹' S)ᶜ with hT
  have hTo : IsOpen T := (hΨc.preimage_isClosed_of_isClosed isClosed_closure hSc).isOpen_compl
  have haT : a.trace ⊆ T := fun q hq h =>
    disjoint_left.1 (hstrip η hη) (mem_image_of_mem _ hq) h.2
  have hU : pt '' ball (0 : ℂ) ρ ∈ 𝓝 (pt 0) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hρ, rfl⟩
  obtain ⟨B, hBm, hBsub, hBpos⟩ := h54 wh hwr .left (Iio (-N')) (-2) hJread hJmarks hrange a ha ha0
    ⟨_, (show -(N' + 1) < -N' by linarith), ha1'.symm⟩ T _ hTo haT hU
  -- the laws
  obtain ⟨hHm, hlaw⟩ := pocket_law hp hk0 (b.word k 0 0) ρ hG
  have hHa : AEMeasurable (fun h => shiftField (p.side.sign * ρ) (p.inPocket k h)) μ :=
    ((measurable_shiftField _).comp hHm).aemeasurable
  have hvr : (b.word k y 0).ready :=
    IGBlueprint.Lib.N5_2Fin.ready_of_cum (N5_2.word_ordered _ _ _ _) hr
  have hfol := follow_kernel hp hk0 h41 hb (u := 0) (v := y) (θ := 0) hρ hyρ hvr hwr Φ hG
    (by rw [sub_zero]; exact hgood)
  have hex : ∃ᵐ h ∂μ, graphPath k wh (shiftField (p.side.sign * ρ) (p.inPocket k h)) ∈ B := by
    intro h1
    have h2 := N15_6.hasLawOn_graphPath hk0 hwr.1
    have h3 : ∀ᵐ g ∂wh.field k, graphPath k wh g ∉ B := by
      rw [← hlaw]
      exact (ae_map_iff hHa ((N15_6.fieldGraph_graphPath hk0 hwr.1).1 hBm.compl)).2 h1
    have h4 : chordal k wh B = 0 := by
      rw [← h2.2, Measure.map_apply_of_aemeasurable h2.1 hBm]
      exact measure_eq_zero_iff_ae_notMem.2 h3
    exact hBpos.ne' h4
  obtain ⟨h, hBh, hAh, he0, he, hfl⟩ := (hex.and_eventually (hA.and hfol)).exists
  refine ⟨h, hAh, ?_⟩
  set e := graphPath k wh (shiftField (p.side.sign * ρ) (p.inPocket k h)) with hedef
  obtain ⟨t', ht', hland, hin, hnear, -⟩ := hBsub hBh
  have ht'I : t' ∈ I := ⟨ht'.1.le, ht'.2⟩
  obtain ⟨s', hs', hse, hsb⟩ := reach_point hp hρ (rad_mono one_pos) (fun x hx => rad_exists hx)
    he ht'.1 ht'I (fun u hu => by
      have huI : u ∈ I := ⟨hu.1, hu.2.le.trans ht'.2⟩
      rw [hs]
      refine in_koebe hρ he huI ?_
      by_cases h1 : e.run u ∈ half
      · exact Or.inl h1
      · rcases hu.1.eq_or_lt with h2 | h2
        · rw [← h2, he0]
          exact Or.inr ⟨0, mem_ball_self hρ, rfl⟩
        · exact Or.inr (hnear u ⟨h2, hu.2⟩ h1)) hfl
  rw [hsρ] at hse hsb
  -- the root line is the moved curve
  set d := graphPath k (b.word k y 0) (shiftField (y - 0) h) with hddef
  have hroot : rootLine k b y h = d.map (translate (y : ℂ)) := by
    rw [hddef, sub_zero]; rfl
  have htry : ContinuousOn (translate (y : ℂ) ∘ d.run) I :=
    (N5_2.continuous_translate _).continuousOn.comp (continuousOn_run d) (mapsTo_univ _ _)
  obtain ⟨τ, hτ, hτe, hτb⟩ := (fol_run htry).1 s' hs'
  have hrun : ∀ r, (rootLine k b y h).run r = (Curve.ofFun (translate (y : ℂ) ∘ d.run)).run r :=
    fun r => by rw [hroot]; rfl
  have e0 : translate (((y - 0 : ℝ)) : ℂ) = translate (y : ℂ) := by rw [sub_zero]
  obtain ⟨x, hx, hxe⟩ := hland
  obtain ⟨σ, hσ, hσe⟩ := hΨJ x hx
  have hend : translate (y : ℂ) (d.run s') = c.run σ := by
    rw [← hσe, hxe, ← e0]
    exact hse
  refine ⟨τ, hτ, σ, hσ, ?_, fun r hr' => ?_⟩
  · rw [hrun, hτe]
    exact hend.symm
  · rw [hrun]
    obtain ⟨r', hr'', h1⟩ := hτb r hr'
    rw [h1]
    show translate (y : ℂ) (d.run r') ∉ S
    have hall : ∃ u' ∈ Icc 0 t', translate (y : ℂ) (d.run r') = Ψ (e.run u') := by
      rcases hr''.2.eq_or_lt with h2 | h2
      · refine ⟨t', ⟨ht'.1.le, le_rfl⟩, ?_⟩
        rw [h2, ← e0]
        exact hse
      · obtain ⟨u', hu', h3⟩ := hsb r' ⟨hr''.1, h2⟩
        refine ⟨u', ⟨hu'.1, hu'.2.le⟩, ?_⟩
        rw [← e0]
        exact h3
    obtain ⟨u', hu', h3⟩ := hall
    rw [h3]
    intro h4
    exact hin (mem_image_of_mem _ hu') ⟨he ⟨u', ⟨hu'.1, hu'.2.trans ht'.2⟩, rfl⟩, h4⟩

end IGBlueprint.Lib.N6_3Fin
