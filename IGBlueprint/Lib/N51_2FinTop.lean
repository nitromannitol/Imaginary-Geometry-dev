import IGBlueprint.Lib.N51_2FinTal

/-!
# Node 51.2: a countable family of arcs

`select`: for each boundary point `p` and each sequence of distinct boundary points which comes near `p` infinitely often, one of countably many
arcs without special points contains infinitely many points of the sequence, and its large disc is in a given neighbourhood of `p`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Mob)

theorem marks_finite (w : Word) : w.marks.Finite := ((finite_range _).union (finite_range _)).insert 0

theorem special_finite (w : Word) : (special w).Finite := (toFinite _).union ((marks_finite w).image _)

theorem mob_frontier {χ : SphereMap} (h : Mob χ) : MapsTo χ (frontier half) (frontier half) := by
  intro q hq
  rw [N1_1.isOpen_half.frontier_eq] at hq ⊢
  refine ⟨h.closed hq.1, fun h1 => hq.2 ?_⟩
  obtain ⟨q', h2, h3⟩ := h.half.surjOn h1
  rwa [← h.bij.1 h3]

theorem coord_of {χ : SphereMap} (h : Mob χ) {q : Sph} (hq : q ∈ frontier half) {R : ℝ} (hR : χ q ∈ pt '' Metric.ball (0 : ℂ) R) :
    ∃ s : ℝ, |s| < R ∧ χ q = realPt s := by
  obtain ⟨z, hz, h1⟩ := hR
  rcases N17_2Far.frontier_half_cases (mob_frontier h hq) with h2 | ⟨x, h2⟩
  · rw [h2] at h1; exact absurd h1 (OnePoint.coe_ne_infty z)
  · refine ⟨x, ?_, h2⟩
    have h3 : z = (x : ℂ) := OnePoint.coe_injective (h1.trans h2)
    rwa [h3, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz

/-- The labels of the arcs. -/
abbrev Jx (w : Word) : Type := ((ℚ ⊕ w.marks) ⊕ Unit) × ℚ × Fin 3

instance (w : Word) : Countable (Jx w) := by
  have : Finite w.marks := (marks_finite w).to_subtype
  infer_instance

/-- The chart of a label. -/
def chartOf {w : Word} : Jx w → SphereMap
  | (Sum.inl (Sum.inl a), _) => translate ((-(a : ℝ) : ℝ) : ℂ)
  | (Sum.inl (Sum.inr m), _) => translate ((-(m : ℝ) : ℝ) : ℂ)
  | (Sum.inr _, _) => exchange

def radOf {w : Word} (j : Jx w) : ℝ := (j.2.1 : ℝ)

def loOf {w : Word} (j : Jx w) : ℝ := if j.2.2 = 1 then 0 else -radOf j

def hiOf {w : Word} (j : Jx w) : ℝ := if j.2.2 = 2 then 0 else radOf j

theorem chart_coord {w : Word} (j : Jx w) : Coord (chartOf j) := by
  obtain ⟨(a | m) | _, _⟩ := j
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

/-- The labels of the good arcs. -/
def adm {w : Word} (j : Jx w) : Prop := 0 < radOf j ∧ ∀ q ∈ special w, chartOf j q ∉ realPt '' Ioo (loOf j) (hiOf j)

theorem adm_ends {w : Word} {j : Jx w} (h : adm j) : -radOf j ≤ loOf j ∧ loOf j < hiOf j ∧ hiOf j ≤ radOf j := by
  have h0 := h.1
  unfold loOf hiOf
  by_cases h1 : j.2.2 = 1
  · have h2 : j.2.2 ≠ 2 := by rw [h1]; decide
    rw [ite_eq_left h1, ite_eq_right h2]
    exact ⟨by linarith, h0, le_rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : j.2.2 = 2
    · rw [ite_eq_left h2]; exact ⟨le_rfl, by linarith, h0.le⟩
    · rw [ite_eq_right h2]; exact ⟨le_rfl, by linarith, le_rfl⟩

theorem near_ball {χ : SphereMap} (h : Mob χ) {p : Sph} {z₀ : ℂ} (hp : χ p = pt z₀) {W : Set Sph} (hW : W ∈ 𝓝 p) :
    ∃ δ > 0, ∀ q, χ q ∈ pt '' Metric.ball z₀ δ → q ∈ W := by
  have h1 : h.homeo.symm (pt z₀) = p := by rw [← hp]; exact h.homeo.symm_apply_apply p
  have h2 : Tendsto (fun z : ℂ => h.homeo.symm (pt z)) (𝓝 z₀) (𝓝 p) := by
    have : Continuous fun z : ℂ => h.homeo.symm (pt z) := h.homeo.symm.continuous.comp OnePoint.continuous_coe
    have h3 := this.tendsto z₀
    rwa [h1] at h3
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 (h2 hW)
  refine ⟨δ, hδ, ?_⟩
  rintro q ⟨z, hz, h4⟩
  have h5 : h.homeo.symm (pt z) ∈ W := h3 hz
  have h6 : h.homeo.symm (pt z) = q := by rw [h4]; exact h.homeo.symm_apply_apply q
  rwa [h6] at h5

theorem freq_coord {χ : SphereMap} (h : Mob χ) {p : Sph} {s₀ r : ℝ} (hp : χ p = realPt s₀) (hs : |s₀| < r) {q : ℕ → Sph}
    (hq : ∀ n, q n ∈ frontier half) (hf : ∀ W ∈ 𝓝 p, ∃ᶠ n in atTop, q n ∈ W) : {n | ∃ s : ℝ, |s| < r ∧ χ (q n) = realPt s}.Infinite := by
  rw [← Nat.frequently_atTop_iff_infinite]
  have hO : IsOpen (χ ⁻¹' (pt '' Metric.ball (0 : ℂ) r)) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).preimage h.cont
  have hpO : p ∈ χ ⁻¹' (pt '' Metric.ball (0 : ℂ) r) := by
    show χ p ∈ pt '' Metric.ball (0 : ℂ) r
    rw [hp]
    exact ⟨(s₀ : ℂ), by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs], rfl⟩
  exact (hf _ (hO.mem_nhds hpO)).mono fun n hn => coord_of h (hq n) hn

/-- **The choice of an arc.** -/
theorem select (w : Word) {M : ℝ} (hM : 1 < M) {p : Sph} (hp : p ∈ frontier half) {V : Set Sph} (hV : V ∈ 𝓝 p) {q : ℕ → Sph}
    (hq : ∀ n, q n ∈ frontier half) (hinj : Function.Injective q) (hf : ∀ W ∈ 𝓝 p, ∃ᶠ n in atTop, q n ∈ W) :
    ∃ j : Jx w, adm j ∧ (∀ x, x ∉ exitSet (chartOf j) (M * radOf j) → x ∈ V) ∧
      {n | chartOf j (q n) ∈ realPt '' Ioo (loOf j) (hiOf j)}.Infinite := by
  set O : Set Sph := (special w \ {p})ᶜ with hO
  have hOp : O ∈ 𝓝 p := ((special_finite w).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  have hVO : V ∩ O ∈ 𝓝 p := inter_mem hV hOp
  by_cases hps : p ∈ special w
  · -- a special point: arcs on one side
    obtain ⟨c, hc⟩ : ∃ c : (ℚ ⊕ w.marks) ⊕ Unit, ∀ x, chartOf (w := w) (c, x) p = pt 0 := by
      have hmark : ∀ m : w.marks, p = realPt m → ∃ c : (ℚ ⊕ w.marks) ⊕ Unit, ∀ x, chartOf (w := w) (c, x) p = pt 0 := fun m hm =>
        ⟨Sum.inl (Sum.inr m), fun x => by
          show translate _ p = _
          rw [hm, translate_real, add_neg_cancel, ← pt_zero]⟩
      rcases hps with (h | h) | ⟨m, hm, h⟩
      · exact hmark ⟨0, Or.inl rfl⟩ (h.trans pt_zero)
      · refine ⟨Sum.inr (), fun x => ?_⟩
        show exchange p = _
        obtain rfl : p = pole := h
        have h1 : exchange (pt 0) = pole := by simp [exchange, invert, dilation, atInfinity, pt, pole]
        rw [← h1, N3_2.exchange_exchange]
      · exact hmark ⟨m, hm⟩ h.symm
    have hcc : ∀ x, chartOf (w := w) (c, x) = chartOf (w := w) (c, (0, 0)) := fun x => by
      obtain (a | m) | _ := c <;> rfl
    set χ := chartOf (w := w) (c, (0, 0)) with hχ
    have hm : Mob χ := (chart_coord _).mob
    obtain ⟨δ, hδ, hδV⟩ := near_ball hm (hc _) hVO
    obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (div_pos hδ (by linarith : (0 : ℝ) < M))
    have hMr : M * (r : ℝ) < δ := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < M)).1 hr1
      linarith
    have hrM : (r : ℝ) < M * r := by nlinarith
    have hN := freq_coord hm ((hc _).trans pt_zero) (by simpa using hr0 : |(0 : ℝ)| < (r : ℝ)) hq hf
    have hin : ∀ x, x ∉ exitSet χ (M * r) → x ∈ V ∩ O := fun x hx => hδV x (image_mono (Metric.ball_subset_ball hMr.le) (not_not.1 hx))
    have hadm : ∀ s : ℝ, |s| < r → s ≠ 0 → ∀ x ∈ special w, χ x ≠ realPt s := by
      intro s hs hs0 x hx h1
      have h2 := (hin x fun h => h (by
        rw [h1]
        exact ⟨(s : ℂ), by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs.trans hrM, rfl⟩)).2
      refine h2 ⟨hx, fun h3 => hs0 ?_⟩
      obtain rfl : x = p := h3
      exact (real_inj ((pt_zero.symm.trans (hc _).symm).trans h1)).symm
    have hfin : {n | q n = p}.Finite := Set.Subsingleton.finite fun a ha b hb => hinj (ha.trans hb.symm)
    have hcov : {n | ∃ s : ℝ, |s| < r ∧ χ (q n) = realPt s} ⊆ {n | q n = p} ∪
        ({n | χ (q n) ∈ realPt '' Ioo 0 (r : ℝ)} ∪ {n | χ (q n) ∈ realPt '' Ioo (-(r : ℝ)) 0}) := by
      rintro n ⟨s, hs, h1⟩
      rw [abs_lt] at hs
      rcases lt_trichotomy s 0 with h2 | h2 | h2
      · exact Or.inr (Or.inr ⟨s, ⟨hs.1, h2⟩, h1.symm⟩)
      · refine Or.inl (hm.bij.1 ?_)
        rw [h1, h2]
        exact ((hc _).trans pt_zero).symm
      · exact Or.inr (Or.inl ⟨s, ⟨h2, hs.2⟩, h1.symm⟩)
    rcases infinite_union.1 (hN.mono hcov) with h | h
    · exact absurd hfin h
    · rcases infinite_union.1 h with h | h
      · refine ⟨(c, (r, 1)), ⟨hr0, ?_⟩, fun x hx => ?_, ?_⟩
        · rw [hcc]
          rintro x hx ⟨s, hs, h1⟩
          have hs : s ∈ Ioo (0 : ℝ) r := hs
          exact hadm s (by rw [abs_of_pos hs.1]; exact hs.2) hs.1.ne' x hx h1.symm
        · rw [hcc] at hx; exact (hin x hx).1
        · rw [hcc]; exact h
      · refine ⟨(c, (r, 2)), ⟨hr0, ?_⟩, fun x hx => ?_, ?_⟩
        · rw [hcc]
          rintro x hx ⟨s, hs, h1⟩
          have hs : s ∈ Ioo (-(r : ℝ)) 0 := hs
          exact hadm s (by rw [abs_of_neg hs.2]; linarith [hs.1]) hs.2.ne x hx h1.symm
        · rw [hcc] at hx; exact (hin x hx).1
        · rw [hcc]; exact h
  · -- an ordinary point: a rational centre
    rcases N17_2Far.frontier_half_cases hp with h | ⟨x₀, h⟩
    · exact absurd (Or.inl (Or.inr h)) hps
    · obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 ((OnePoint.continuous_coe (X := ℂ)).tendsto (x₀ : ℂ) (h ▸ hVO))
      obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (div_pos hδ (by linarith : (0 : ℝ) < M + 1))
      have hMr : (M + 1) * (r : ℝ) < δ := by
        have := (lt_div_iff₀ (by linarith : (0 : ℝ) < M + 1)).1 hr1
        linarith
      have hrM : (r : ℝ) < M * r := by nlinarith
      obtain ⟨a, ha0, ha1⟩ := exists_rat_btwn (by linarith : x₀ - r < x₀ + (r : ℝ))
      have hax : |x₀ + -(a : ℝ)| < r := by rw [abs_lt]; exact ⟨by linarith, by linarith⟩
      let j : Jx w := (Sum.inl (Sum.inl a), (r, 0))
      have hm : Mob (chartOf j) := (chart_coord j).mob
      have hjp : chartOf j p = realPt (x₀ + -(a : ℝ)) := by rw [h]; exact translate_real _ _
      have hin : ∀ x, x ∉ exitSet (chartOf j) (M * r) → x ∈ V ∩ O := by
        intro x hx
        obtain ⟨z, hz, h1⟩ := not_not.1 hx
        have h2 : x = pt (z + a) := hm.bij.1 (by
          rw [← h1]
          show pt z = translate _ (pt (z + a))
          rw [N16_1Fin.translate_pt]
          congr 1; push_cast; ring)
        rw [h2]
        refine hδV ?_
        rw [mem_ball_zero_iff] at hz
        rw [Metric.mem_ball, dist_eq_norm]
        have h3 : z + (a : ℂ) - (x₀ : ℂ) = z - ((x₀ + -(a : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [h3]
        calc _ ≤ ‖z‖ + ‖((x₀ + -(a : ℝ) : ℝ) : ℂ)‖ := norm_sub_le _ _
          _ < M * r + r := by
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact add_lt_add hz hax
          _ < δ := by linarith
      refine ⟨j, ⟨hr0, ?_⟩, fun x hx => (hin x hx).1, ?_⟩
      · rintro x hx ⟨s, hs, h1⟩
        have hs : s ∈ Ioo (-(r : ℝ)) r := hs
        refine (hin x fun h2 => h2 ?_).2 ⟨hx, fun h2 => hps ?_⟩
        · show chartOf j x ∈ pt '' Metric.ball (0 : ℂ) (M * r)
          rw [← h1]
          refine ⟨(s : ℂ), ?_, rfl⟩
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        · obtain rfl : x = p := h2
          exact hx
      · refine (freq_coord hm hjp hax hq hf).mono ?_
        rintro n ⟨s, hs, h1⟩
        exact ⟨s, abs_lt.1 hs, h1.symm⟩

end IGBlueprint.Lib.N51_2Fin
