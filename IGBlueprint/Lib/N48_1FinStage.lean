import IGBlueprint.Lib.N48_1FinTrans

/-!
# Node 48.1: the two stages for samples of three rays

`stage_one`: with positive probability the middle ray meets the first ray inside a stretch of the first ray off the third ray.
`stage_two`: almost surely, next to a contact of the first and the third ray, the middle ray meets the first ray twice.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_9Fin (Smp3 nu3 codes aem_nu3 exists_middle)
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath StdAe)

section Det
variable {p : Seed} {θ φ : ℝ} {a b c : PlaneRay}

theorem squeeze_mem {f g h : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hh : ProperLine h) (h1 : Below f g)
    (h2 : Below g h) {s : ℝ} (hs : f s ∈ range h) : f s ∈ range g := by
  obtain ⟨u, hu⟩ := hs
  exact mem_range_of_notMem hg (h1.down hf s) (hu ▸ h2.up hh u)

theorem squeeze_mem' {f g h : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hh : ProperLine h) (h1 : Below f g)
    (h2 : Below g h) {s : ℝ} (hs : h s ∈ range f) : h s ∈ range g := by
  obtain ⟨u, hu⟩ := hs
  exact mem_range_of_notMem hg (hu ▸ h1.down hf u) (h2.up hh s)

theorem below_all {f : ℝ → ℂ} (hf : ProperLine f) (h : Below f (deck 1 ∘ f)) {m n : ℤ} (hmn : m ≤ n) :
    Below (deck m ∘ f) (deck n ∘ f) := by
  exact below_deck hf h hmn

theorem noarc_first (hP : Pair p θ φ a c) (i : ℤ) {s t : ℝ} (hst : s < t) : ¬ a.tipLog '' Icc s t ⊆ range (deck i ∘ c.tipLog) := by
  have h := (lines_of (fine_line hP.old p θ) (fine_line hP.new p φ) hP.share 0 i hst).1
  rwa [sheet_zero hP.old p θ, (sheet_line hP.new p φ i).2.1] at h

/-- A time of the first ray off the two next sheets of the second ray. -/
theorem off_time (hP : Pair p θ φ a c) {x y : ℝ} (hxy : x < y) :
    ∃ s : ℚ, (s : ℝ) ∈ Ioo x y ∧ a.tipLog s ∉ range c.tipLog ∧ a.tipLog s ∉ range (deck (-1) ∘ c.tipLog) := by
  have hc : ∀ i : ℤ, IsClosed {s | a.tipLog s ∈ range (deck i ∘ c.tipLog)} := fun i =>
    (N29_9Fin.line_embedding (N29_2.properLine_deck hP.new.line i)).isClosed_range.preimage hP.old.line.cont
  have key : ∀ (i : ℤ) {U : Set ℝ}, IsOpen U → U.Nonempty → (U ∩ {s | a.tipLog s ∈ range (deck i ∘ c.tipLog)}ᶜ).Nonempty := by
    intro i U hU ⟨u, hu⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU u hu
    by_contra hn
    refine noarc_first hP i (show u < u + ε / 2 by linarith) ?_
    rintro _ ⟨t, ht, rfl⟩
    by_contra h1
    refine hn ⟨t, hb ?_, h1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have o1 := (isOpen_Ioo (a := x) (b := y)).inter (hc 0).isOpen_compl
  have n1 := key 0 isOpen_Ioo (nonempty_Ioo.2 hxy)
  obtain ⟨_, hs, s, rfl⟩ := Rat.denseRange_cast (𝕜 := ℝ).inter_open_nonempty _ (o1.inter (hc (-1)).isOpen_compl) (key (-1) o1 n1)
  have e0 : (deck 0 ∘ c.tipLog) = c.tipLog := N29_7Fin.deck_zero_fun _
  refine ⟨s, hs.1.1, ?_, hs.2⟩
  have := hs.1.2
  rwa [e0] at this

/-- Off the two next sheets of the second ray the first ray is visited once. -/
theorem single_of (hP : Pair p θ φ a c) {s : ℝ} (h1 : a.tipLog s ∉ range c.tipLog)
    (h2 : a.tipLog s ∉ range (deck (-1) ∘ c.tipLog)) {s' : ℝ} (hs : a.η s' = a.η s) : s' = s := by
  have ha := hP.old.line
  have hc := hP.new.line
  have hd := fun n => N29_2.properLine_deck ha n
  have haa : Below a.tipLog (deck 1 ∘ a.tipLog) := hP.below.1.trans hP.below.2
  obtain ⟨k, hk⟩ := exp_eq_deck (show Complex.exp (a.tipLog s') = Complex.exp (a.tipLog s) by rw [hP.old.exp, hP.old.exp, hs])
  have hk' : a.tipLog s ∈ range (deck (-k) ∘ a.tipLog) := ⟨s', by
    show deck (-k) (a.tipLog s') = _
    rw [hk]; simp only [deck]; push_cast; ring⟩
  rcases lt_trichotomy (-k) 0 with h | h | h
  · exfalso
    have b1 : Below (deck (-1) ∘ a.tipLog) (deck (-1) ∘ c.tipLog) := N29_9Fin.below_shift ha hc hP.below.1 (-1)
    have b2 : Below (deck (-1) ∘ c.tipLog) a.tipLog := by
      have := N29_9Fin.below_shift hc (hd 1) hP.below.2 (-1)
      rwa [N29_9Fin.deck_comp, show (1 : ℤ) + -1 = 0 by norm_num, N29_7Fin.deck_zero_fun] at this
    exact h2 (squeeze_mem' (hd (-k)) (N29_2.properLine_deck hc _) ha ((below_all ha haa (by omega)).trans b1) b2 hk')
  · have : k = 0 := by omega
    subst this
    exact ha.inj (by rw [hk]; simp [deck])
  · exact absurd (squeeze_mem ha hc (hd (-k)) hP.below.1 (hP.below.2.trans (below_all ha haa (by omega))) hk') h1

/-- The two sheets of the second ray which the first ray can meet. -/
theorem eta_cases (hP : Pair p θ φ a c) {t u : ℝ} (h : c.η u = a.η t) :
    a.tipLog t ∈ range c.tipLog ∨ a.tipLog t ∈ range (deck (-1) ∘ c.tipLog) := by
  have ha := hP.old.line
  have hc := hP.new.line
  have hd := fun n => N29_2.properLine_deck hc n
  have hcc : Below c.tipLog (deck 1 ∘ c.tipLog) := hP.below.2.trans (N29_9Fin.below_shift ha hc hP.below.1 1)
  obtain ⟨m, hm⟩ := exp_eq_deck (show Complex.exp (a.tipLog t) = Complex.exp (c.tipLog u) by rw [hP.old.exp, hP.new.exp, h])
  have hm' : a.tipLog t ∈ range (deck m ∘ c.tipLog) := ⟨u, hm.symm⟩
  rcases le_or_gt 0 m with h0 | h0
  · left
    have b := below_all hc hcc h0
    rw [N29_7Fin.deck_zero_fun] at b
    exact squeeze_mem ha hc (hd m) hP.below.1 b hm'
  · right
    have b2 : Below (deck (-1) ∘ c.tipLog) a.tipLog := by
      have := N29_9Fin.below_shift hc (N29_2.properLine_deck ha 1) hP.below.2 (-1)
      rwa [N29_9Fin.deck_comp, show (1 : ℤ) + -1 = 0 by norm_num, N29_7Fin.deck_zero_fun] at this
    exact squeeze_mem' (hd m) (hd _) ha (below_all hc hcc (by omega)) b2 hm'

/-- A stretch of the first ray off the second ray, around a time off its two next sheets. -/
theorem free_stretch (hP : Pair p θ φ a c) {s : ℝ} (h1 : a.tipLog s ∉ range c.tipLog)
    (h2 : a.tipLog s ∉ range (deck (-1) ∘ c.tipLog)) :
    ∃ t₁ t₂ : ℚ, t₁ < t₂ ∧ ∀ t ∈ Icc (t₁ : ℝ) t₂, ∀ u, c.η u ≠ a.η t := by
  have o1 := ((N29_9Fin.line_embedding hP.new.line).isClosed_range.preimage hP.old.line.cont).isOpen_compl
  have o2 := ((N29_9Fin.line_embedding (N29_2.properLine_deck hP.new.line (-1))).isClosed_range.preimage
    hP.old.line.cont).isOpen_compl
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (o1.inter o2) s ⟨h1, h2⟩
  obtain ⟨t₁, a1, a2⟩ := exists_rat_btwn (show s - ε < s by linarith)
  obtain ⟨t₂, a3, a4⟩ := exists_rat_btwn (show s < s + ε by linarith)
  refine ⟨t₁, t₂, by exact_mod_cast a2.trans a3, fun t ht u hu => ?_⟩
  have h3 := hb (show t ∈ Metric.ball s ε by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  exact (eta_cases hP hu).elim h3.1 h3.2

end Det

/-! ### Measurable events -/

/-- The first ray meets the second ray in a stretch of time. -/
def hitSet (t₁ t₂ : ℝ) : Set (RayPath × RayPath) :=
  {q | ∃ s ∈ Icc t₁ t₂, ∃ u, (rayDecode q.2).η u = (rayDecode q.1).η s}

theorem meas_hitSet (t₁ t₂ : ℝ) : MeasurableSet (hitSet t₁ t₂) := by
  have h : IsClosed {q : (RayPath × RayPath) × (ℝ × ℝ) | q.2.1 ∈ Icc t₁ t₂ ∧ q.1.2.2.2 q.2.2 = q.1.1.2.2 q.2.1} :=
    (isClosed_Icc.preimage (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  have h1 := measurableSet_setOfPred.2 (N29_8Plane.meas_ex h)
  convert h1 using 1
  ext q
  constructor
  · rintro ⟨s, hs, u, hu⟩; exact ⟨(s, u), hs, hu⟩
  · rintro ⟨⟨s, u⟩, hs, hu⟩; exact ⟨s, hs, u, hu⟩

/-- Two separate meetings in a stretch of time. -/
def twoSet (t₁ t₂ : ℝ) : Set (RayPath × RayPath) := ⋃ r : ℚ, ⋃ r' : ℚ, ⋃ _ : r < r', hitSet t₁ r ∩ hitSet r' t₂

theorem meas_twoSet (t₁ t₂ : ℝ) : MeasurableSet (twoSet t₁ t₂) :=
  .iUnion fun _ => .iUnion fun _ => .iUnion fun _ => (meas_hitSet _ _).inter (meas_hitSet _ _)

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 3 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 3 → Ray} {e : Ω → Fin 3 → PlaneRay} {j : Ω → Fin 3 → ℤ}

/-- A meeting of the paths on one sheet. -/
theorem eta_of {q : Seed} {α β : ℝ} {a b : PlaneRay} (hP : Pair q α β a b) {s : ℝ} (h : a.tipLog s ∈ range b.tipLog) :
    ∃ u, b.η u = a.η s := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, by rw [← hP.new.exp, ← hP.old.exp, hu]⟩

/-- **Stage two**: next to a contact with the third ray there are two contacts with the middle ray. -/
theorem stage_two (S : Smp3 P p θ h γ e j) (hP : StdAe P) (hl : 0 ≤ θ 0) (h₁ : θ 0 < θ 1) (h₂ : θ 1 < θ 2)
    (hr : θ 2 < p.r / p.σ) (W : Touch p θ) :
    ∀ᵐ x ∂P, ∀ t₁ t₂ : ℚ, (∃ t : ℝ, t₁ ≤ t ∧ t < t₂ ∧ (e x 0).tipLog t ∈ range (nu3 e j 2 x).tipLog) →
      (e x 0).tipLog t₂ ∉ range (nu3 e j 2 x).tipLog →
      ∃ s₁ s₂ : ℝ, t₁ ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ t₂ ∧ (∃ u, (nu3 e j 1 x).η u = (e x 0).η s₁) ∧
        ∃ u, (nu3 e j 1 x).η u = (e x 0).η s₂ := by
  obtain ⟨κ, hM, -, up⟩ := mid_of S hP hl h₁ h₂ hr
  refine ae_all_iff.2 fun t₁ => ae_all_iff.2 fun t₂ => ?_
  have h3 := up ((fun q : (RayPath × RayPath) × RayPath => (q.1.1, q.2)) ⁻¹' twoSet t₁ t₂)
    ((meas_twoSet _ _).preimage (by fun_prop))
    (fun a c => (∃ t : ℝ, t₁ ≤ t ∧ t < t₂ ∧ a.tipLog t ∈ range c.tipLog) ∧ a.tipLog t₂ ∉ range c.tipLog) (by
      filter_upwards [hM, read3 S] with x hx hc ⟨⟨t, h3, h4, h5⟩, h6⟩
      filter_upwards [mid_near hx W h4 h5 h6, hx.inner] with y ⟨s₁, s₂, a1, a2, a3, a4, a5⟩ hy
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn a2
      obtain ⟨r', hr3, hr4⟩ := exists_rat_btwn hr2
      show (rayCode (e x 0), y.1) ∈ twoSet t₁ t₂
      refine mem_iUnion.2 ⟨r, mem_iUnion.2 ⟨r', mem_iUnion.2 ⟨by exact_mod_cast hr3, ?_, ?_⟩⟩⟩
      · refine ⟨s₁, ⟨by linarith, hr1.le⟩, ?_⟩
        show ∃ u, (rayDecode y.1).η u = (rayDecode (rayCode _)).η s₁
        rw [hc.1]; exact eta_of hy a4
      · refine ⟨s₂, ⟨hr4.le, a3.le⟩, ?_⟩
        show ∃ u, (rayDecode y.1).η u = (rayDecode (rayCode _)).η s₂
        rw [hc.1]; exact eta_of hy a5)
  filter_upwards [h3, read3 S] with x a1 a2 a3 a4
  have a5 := a1 ⟨a3, a4⟩
  change (rayCode (e x 0), rayCode (nu3 e j 1 x)) ∈ twoSet t₁ t₂ at a5
  obtain ⟨r, a5⟩ := mem_iUnion.1 a5
  obtain ⟨r', a5⟩ := mem_iUnion.1 a5
  obtain ⟨hrr, ⟨s₁, b1, b2⟩, ⟨s₂, b3, b4⟩⟩ := mem_iUnion.1 a5
  change ∃ u, (rayDecode (rayCode _)).η u = (rayDecode (rayCode _)).η _ at b2 b4
  rw [a2.1, a2.2.2] at b2 b4
  have hrr' : (r : ℝ) < r' := by exact_mod_cast hrr
  exact ⟨s₁, s₂, b1.1, by linarith [b1.2, b3.1], b3.2, b2, b4⟩

/-- **Stage one**: the middle ray meets a stretch of the first ray off the third ray with positive probability. -/
theorem stage_one (S : Smp3 P p θ h γ e j) (hP : StdAe P) (hl : 0 ≤ θ 0) (h₁ : θ 0 < θ 1) (h₂ : θ 1 < θ 2)
    (hr : θ 2 < p.r / p.σ) (W : Touch p θ) :
    ¬ ∀ᵐ x ∂P, ∀ t₁ t₂ : ℚ, t₁ < t₂ → (∀ s ∈ Icc (t₁ : ℝ) t₂, ∀ u, (nu3 e j 2 x).η u ≠ (e x 0).η s) →
      ∀ s ∈ Icc (t₁ : ℝ) t₂, ∀ u, (nu3 e j 1 x).η u ≠ (e x 0).η s := by
  intro hn
  have hPp : IsProbabilityMeasure P := S.fam.2.1
  obtain ⟨κ, hM, down, -⟩ := mid_of S hP hl h₁ h₂ hr
  have h3 := down {q | ∀ t₁ t₂ : ℚ, t₁ < t₂ → (∀ s ∈ Icc (t₁ : ℝ) t₂, ∀ u, (rayDecode q.1.2).η u ≠ (rayDecode q.1.1).η s) →
      ∀ s ∈ Icc (t₁ : ℝ) t₂, ∀ u, (rayDecode q.2).η u ≠ (rayDecode q.1.1).η s} (by
    filter_upwards [hn, read3 S] with x a1 a2
    show ∀ t₁ t₂ : ℚ, t₁ < t₂ → (∀ s ∈ Icc (t₁ : ℝ) t₂, ∀ u, (rayDecode (rayCode _)).η u ≠ (rayDecode (rayCode _)).η s) →
      ∀ s ∈ Icc (t₁ : ℝ) t₂, ∀ u, (rayDecode (rayCode _)).η u ≠ (rayDecode (rayCode _)).η s
    rw [a2.1, a2.2.1, a2.2.2]; exact a1)
  obtain ⟨x, hx, a1, a3⟩ := (hM.and (h3.and (read3 S))).exists
  obtain ⟨s, -, b1, b2⟩ := off_time hx.outer (zero_lt_one (α := ℝ))
  obtain ⟨t₁, t₂, ht, hfree⟩ := free_stretch hx.outer b1 b2
  refine mid_hit hx W (show (t₁ : ℝ) < t₂ by exact_mod_cast ht) (fun s hs h5 => ?_) ?_
  · obtain ⟨u, hu⟩ := eta_of hx.outer h5
    exact hfree s hs u hu
  · filter_upwards [a1, hx.inner] with y c1 c2 s hs h5
    obtain ⟨u, hu⟩ := eta_of c2 h5
    refine c1 t₁ t₂ ht ?_ s hs u ?_
    · show ∀ s ∈ Icc (t₁ : ℝ) t₂, ∀ u, (rayDecode (rayCode _)).η u ≠ (rayDecode (rayCode _)).η s
      rw [a3.1, a3.2.1]; exact hfree
    · show (rayDecode y.1).η u = (rayDecode (rayCode _)).η s
      rw [a3.1]; exact hu

end IGBlueprint.Lib.N48_1Fin
