import IGBlueprint.Lib.N79_1PosShoRoot
import IGBlueprint.Lib.N79_1PosStaMat
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N42_1FinMWord

/-!
# Step 1a of 79.1, `ShortStep`: the words of the two lines from the height `y`

Near `y` the height of the inner edge is constant (`height_near`). So the word of the steps of the edge from `y` and the word of the band read from the
point `x₀` have no mark but 0 in the half disc, and the same height; the second is ready when the first is (`words`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSho

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N5_2Fin (limL_eq limR_eq eventually_limL eventually_limR cum_left_lim cum_right_lim)
open IGBlueprint.Lib.N79_1PosSta (edgeWord Flat spin edgeSteps_spec angle_turn)
open IGBlueprint.Lib.N79_1Pos (turn mark)

/-- Steps which are constant near a point. -/
theorem lim_const {b : Steps} (hb : b.valid) {t C : ℝ} (h : ∀ᶠ u in 𝓝 t, u ∉ b.changes → b.value u = C) :
    InteractingSLE.PiecewiseConstantBoundaryData.leftLim b.value t = C ∧ InteractingSLE.PiecewiseConstantBoundaryData.rightLim b.value t = C := by
  constructor
  · obtain ⟨u, h1, h2⟩ := ((eventually_limL hb t).and (nhdsWithin_le_nhds h)).exists
    exact h1.2.symm.trans (h2 h1.1)
  · obtain ⟨u, h1, h2⟩ := ((eventually_limR hb t).and (nhdsWithin_le_nhds h)).exists
    exact h1.2.symm.trans (h2 h1.1)

/-- No mark where the steps are constant, and the height there. -/
theorem word_const {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) {x θ X C : ℝ} (hX : X ≠ 0)
    (h : ∀ᶠ u in 𝓝 (X + x), u ∉ b.changes → b.value u = C) :
    X ∉ (b.word k x θ).marks ∧ (b.word k x θ).heights k X = C + θ * chi k := by
  obtain ⟨h1, h2⟩ := lim_const hb h
  have hm : X ∉ (b.word k x θ).marks := by
    rw [N5_2Fin.word_marks hb, not_or, not_not]; exact ⟨hX, h1.trans h2.symm⟩
  exact ⟨hm, by rw [N5_2Fin.word_heights hk hb x θ hm]; exact congrArg (· + θ * chi k) h2⟩

/-- Two roots with the same constant height: both words are ready or none. -/
theorem ready_same {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid) {x x' θ C : ℝ}
    (h : ∀ᶠ u in 𝓝 x, u ∉ b.changes → b.value u = C) (h' : ∀ᶠ u in 𝓝 x', u ∉ b'.changes → b'.value u = C + θ * chi k)
    (hr : (b.word k x θ).ready) : (b'.word k x' 0).ready := by
  rw [N42_1Fin.ready_iff] at hr ⊢
  refine ⟨N5_2.word_ordered b' k x' 0, fun s => ?_⟩
  have hl : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).ne'
  obtain ⟨l1, l2⟩ := lim_const hb h
  obtain ⟨l1', l2'⟩ := lim_const hb' h'
  have e : (b'.word k x' 0).cum s 0 = (b.word k x θ).cum s 0 := by
    cases s with
    | left =>
      have h1 := cum_left_lim hk hb x θ le_rfl
      have h2 := cum_left_lim hk hb' x' 0 le_rfl
      rw [neg_zero, zero_add] at h1 h2
      have h3 := h1.trans (congrArg (· + θ * chi k) l1)
      have h4 := h2.trans (congrArg (· + 0 * chi k) l1')
      have := mul_left_cancel₀ (neg_ne_zero.2 hl) (h4.trans ((by ring : C + θ * chi k + 0 * chi k = C + θ * chi k).trans h3.symm))
      linarith
    | right =>
      have h1 := cum_right_lim hk hb x θ le_rfl
      have h2 := cum_right_lim hk hb' x' 0 le_rfl
      rw [zero_add] at h1 h2
      have h3 := h1.trans (congrArg (· + θ * chi k) l2)
      have h4 := h2.trans (congrArg (· + 0 * chi k) l2')
      have := mul_left_cancel₀ hl (h4.trans ((by ring : C + θ * chi k + 0 * chi k = C + θ * chi k).trans h3.symm))
      linarith
  rw [e]; exact hr.2 s

variable {I : AnnularCut} {p : PairParameters} {m : Bool → ℝ} {η : ℝ} {T : N79_1Pos.Tube}

/-- **The height of the inner edge near `y`.** -/
theorem height_near (hM : 0 < I.modulus) (hη : 0 < η) (hR : N80_3Fin.RibbonFits I m η) {y d : ℝ} (h1 : d ≤ |y - I.force|)
    (h2 : |y - I.force| + d < 3 / 2 * η * I.modulus) {z : ℝ} (hz : |z - y| < d) : I.leftHeight p z = I.leftHeight p y := by
  obtain ⟨s1, s2⟩ := hR.2.1
  have h0 : 0 < η * I.modulus := mul_pos hη hM
  have hT : 0 < fullTurn := N79_1Pos.turn_pos
  have near : ∀ z, |z - y| < d → ⌊(z - I.driver) / fullTurn⌋ = 0 := fun z hz => by
    have h3 : |z - I.force| < 3 / 2 * η * I.modulus := by
      have := abs_add_le (z - y) (y - I.force)
      rw [show z - y + (y - I.force) = z - I.force by ring] at this
      linarith
    rw [abs_lt] at h3
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg (by nlinarith [h3.1]) hT.le, (div_lt_one hT).2 (by nlinarith [h3.2])⟩
  have hd : 0 < d := (abs_nonneg _).trans_lt hz
  have hs : z < I.force ↔ y < I.force := by
    rw [abs_lt] at hz
    rcases le_abs.1 h1 with h | h <;> constructor <;> intro _ <;> linarith [hz.1, hz.2]
  unfold AnnularCut.leftHeight
  simp only [near z hz, near y (by rw [sub_self, abs_zero]; exact hd), Int.cast_zero, mul_zero, sub_zero, hs]

theorem breaks_valid (k : ℝ) (w : Word) : (⟨w.heights k, w.breaks⟩ : Steps).valid := N7_3Base.isPiecewiseConstant_word_heights w k

/-- The band read from the point `x₀`. -/
abbrev rootWord (p : PairParameters) (T : N79_1Pos.Tube) (x₀ : ℝ) : Word := T.word.atNewRoot p.q x₀

/-- **The two words in the half disc of radius `4 r` around `y`.** -/
theorem words (hp : p.good) (hM : 0 < I.modulus) (hη : 0 < η) (hR : N80_3Fin.RibbonFits I m η) (hT : T.fits p I m η true) {c ε y r x₀ : ℝ}
    (hr : 0 < r) (hy : |y - c| + 4 * r < ε) (h1 : 4 * r ≤ |y - mark I true|) (h2 : |y - mark I true| + 4 * r < 3 / 2 * η * I.modulus)
    (hW : (edgeWord p I true c ε y).ready) {G : ℂ → ℂ} (hG : Flat (seen T.chart x₀) r y G) :
    (rootWord p T x₀).ready ∧ (∀ x : ℝ, |x| < 4 → x ≠ 0 → r * x ∉ (edgeWord p I true c ε y).marks) ∧
      (∀ x : ℝ, |x| < 4 → x ≠ 0 → (G x).re ∉ (rootWord p T x₀).marks) ∧
      ∀ x : ℝ, |x| < 4 → x ≠ 0 → (edgeWord p I true c ε y).heights p.q (r * x) = (rootWord p T x₀).heights p.q (G x).re := by
  have hq := hp.1.1
  obtain ⟨hv, hval⟩ := edgeSteps_spec p I c ε
  have hv' := breaks_valid p.q T.word
  set C := I.leftHeight p y + π * chi p.q / 2 with hC
  have hball : ∀ x : ℝ, |x| < 4 → (x : ℂ) ∈ ball (0 : ℂ) 4 := fun x hx => by rw [mem_ball_zero_iff, Complex.norm_real]; exact hx
  -- the steps of the edge
  have hE : ∀ t : ℝ, |t + y| < 4 * r → ∀ᶠ u in 𝓝 t, u ∉ (I.edgeSteps p c ε).changes → (I.edgeSteps p c ε).value u = C := fun t ht => by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun u : ℝ => |u + y|) continuous_const).mem_nhds ht] with u hu hu'
    have hu : |u + y| < 4 * r := hu
    have h3 : |-u - y| < 4 * r := by rw [show -u - y = -(u + y) by ring, abs_neg]; exact hu
    have h4 := abs_lt.1 hu
    have h5 := abs_le.1 (show |y - c| ≤ ε - 4 * r by linarith)
    have hε : 0 < ε := by linarith [abs_nonneg (y - c)]
    rw [hval u hu', min_eq_right (by linarith [h4.1, h5.2]), max_eq_right (by linarith [h4.2, h5.1]), height_near hM hη hR h1 h2 h3]
  -- the word of the band
  have hB : ∀ x : ℝ, |x| < 4 → ∀ᶠ u in 𝓝 ((G x).re + x₀), u ∉ T.word.breaks → T.word.heights p.q u = C + pathAngle p true * chi p.q := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := exists_between (abs_lt.1 hx).1
    obtain ⟨b, hxb, hb⟩ := exists_between (abs_lt.1 hx).2
    have hsub : Icc a b ⊆ Ioo (-4 : ℝ) 4 := fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
    set g : ℝ → ℝ := fun t => (G t).re + x₀ with hg
    have hgc : ContinuousOn g (Icc a b) := by
      refine (Complex.continuous_re.comp_continuousOn ?_).add continuousOn_const
      exact hG.diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => hball t (abs_lt.2 (hsub ht))
    have hgm : StrictMonoOn g (Icc a b) := fun s hs t ht hst => add_lt_add_left (hG.mono (hsub hs) (hsub ht) hst) x₀
    have hab := hax.trans hxb
    have himg := hgc.image_Icc_of_monotoneOn hab.le hgm.monotoneOn
    have m1 : g a < g x := hgm ⟨le_rfl, hab.le⟩ ⟨hax.le, hxb.le⟩ hax
    have m2 : g x < g b := hgm ⟨hax.le, hxb.le⟩ ⟨hab.le, le_rfl⟩ hxb
    filter_upwards [Icc_mem_nhds m1 m2] with u hu hu'
    rw [← himg] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    have ht4 : |t| < 4 := abs_lt.2 (hsub ht)
    have e1 : T.chart (realPt (g t)) = pt ((y - r * t : ℝ) * Complex.I) := by
      have e2 := hG.back t (hball t ht4) (by simp)
      have e3 : seen T.chart x₀ (pt (G t)) = T.chart (realPt (g t)) := by
        show T.chart (pt (G t + x₀)) = T.chart (pt (((G t).re + x₀ : ℝ) : ℂ))
        congr 2
        exact Complex.ext (by simp) (by simpa using hG.real t (hsub ht))
      rw [← e3, e2]
      exact congrArg pt (Complex.ext (by rw [N79_1PosSta.spin_re]; simp) (by rw [N79_1PosSta.spin_im]; simp))
    have h3 := (hT.2.2.2.2 _ hu').1 _ e1
    have h4 : |y - r * t - y| < 4 * r := by
      rw [show y - r * t - y = -(r * t) by ring, abs_neg, abs_mul, abs_of_pos hr]; nlinarith
    rw [h3, height_near hM hη hR h1 h2 h4, angle_turn hp, hC]; ring
  have hroot : (rootWord p T x₀) = Steps.word ⟨T.word.heights p.q, T.word.breaks⟩ p.q x₀ 0 := rfl
  have hsm : ∀ x : ℝ, |x| < 4 → |r * x + -y + y| < 4 * r := fun x hx => by
    rw [neg_add_cancel_right, abs_mul, abs_of_pos hr]; nlinarith
  have hne : ∀ x : ℝ, |x| < 4 → x ≠ 0 → (G x).re ≠ 0 := fun x hx hx0 h => by
    have h3 : G (x : ℂ) = 0 := Complex.ext h (hG.real x (abs_lt.1 hx))
    exact hx0 (Complex.ofReal_eq_zero.1 (hG.inj (hball x hx) (mem_ball_self (by norm_num)) (h3.trans hG.zero.symm)))
  refine ⟨?_, fun x hx hx0 => (word_const hq hv (mul_ne_zero hr.ne' hx0) (hE _ (hsm x hx))).1,
    fun x hx hx0 => (word_const hq hv' (hne x hx hx0) (hB x hx)).1, fun x hx hx0 => ?_⟩
  · rw [hroot]
    refine ready_same hq hv hv' (hE (-y) (by rw [neg_add_cancel, abs_zero]; linarith)) ?_ hW
    have := hB 0 (by simp)
    rwa [Complex.ofReal_zero, hG.zero, Complex.zero_re, zero_add] at this
  · refine (word_const hq hv (mul_ne_zero hr.ne' hx0) (hE _ (hsm x hx))).2.trans ?_
    refine Eq.trans ?_ (word_const hq hv' (hne x hx hx0) (hB x hx)).2.symm
    ring

end IGBlueprint.Lib.N79_1PosSho
