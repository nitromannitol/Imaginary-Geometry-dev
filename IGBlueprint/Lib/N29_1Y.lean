import IGBlueprint.Lib.N29_1W

/-!
# Node 29.1, one-sidedness: a change of side needs a crossing

For a proper line `f` and a straightening chart `φ` at `f s` (continuous, injective and open near
`f s`, real and strictly increasing along the line near `s`), the points near `f s` with
`im φ > 0` lie on one side of the line and those with `im φ < 0` on the other (`two_sided`).
Both sides accumulate at every point of the line, which decides the split.

Then a path `b` that, at each of its contacts with the line, stays locally on one closed side of
some straightening chart, and never runs along the line on an interval, lies in the closure of
one side (`oneSided`). Proof: if `b` meets both open sides, take the last time `t*` before the
second visit at which `b` is on the first side. Then `b t*` is on the line, the visits before
`t*` fix the local side to the first one, and after `t*` the path stays on the line.

In the printed route the local closed-side condition at a contact is the case `Δ > 0`
(`onSide`) of the rule of 27.5. The case `Δ < 0` is a crossing and `Δ = 0` a matched (shared)
continuation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N29_1

variable {f : ℝ → ℂ}

/-- A straightening chart of the line `f` at `s`. -/
def StraightChart (f : ℝ → ℂ) (s : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ V : Set ℂ, IsOpen V ∧ f s ∈ V ∧ ContinuousOn φ V ∧ InjOn φ V ∧
    (∀ W ⊆ V, IsOpen W → IsOpen (φ '' W)) ∧ φ (f s) = 0 ∧
    ∃ N ∈ 𝓝 s, StrictMonoOn (fun t => (φ (f t)).re) N ∧ ∀ t ∈ N, (φ (f t)).im = 0

/-- The two sides, in either order. -/
def SidePair (f : ℝ → ℂ) (S S' : Set ℂ) : Prop :=
  (S = upSet f ∧ S' = downSet f) ∨ (S = downSet f ∧ S' = upSet f)

theorem SidePair.props (hf : ProperLine f) {S S' : Set ℂ} (h : SidePair f S S') :
    IsOpen S ∧ IsOpen S' ∧ Disjoint S S' ∧ S ∪ S' = (range f)ᶜ := by
  obtain ⟨hU, hD, hdisj, hcov, -⟩ := hf.sides
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hU, hD, hdisj, hcov⟩
  · exact ⟨hD, hU, hdisj.symm, by rw [union_comm]; exact hcov⟩

theorem SidePair.eq (hf : ProperLine f) {S S' T T' : Set ℂ} (h : SidePair f S S')
    (h' : SidePair f T T') (hne : (S ∩ T).Nonempty) : S = T ∧ S' = T' := by
  obtain ⟨-, -, hdisj, -⟩ := hf.sides
  obtain ⟨z, hzS, hzT⟩ := hne
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd hzT (Set.disjoint_left.1 hdisj hzS)
  · exact absurd hzS (Set.disjoint_left.1 hdisj hzT)
  · exact ⟨rfl, rfl⟩

theorem SidePair.mem (hf : ProperLine f) {S S' : Set ℂ} (h : SidePair f S S') {z : ℂ}
    (hz : z ∉ range f) (hzS : z ∉ S) : z ∈ S' := by
  obtain ⟨-, -, -, hcov⟩ := h.props hf
  have : z ∈ S ∪ S' := by rw [hcov]; exact hz
  exact this.resolve_left hzS

/-- Points of the line far in parameter from `s` stay away from `f s`. -/
theorem ProperLine.exists_sep (hf : ProperLine f) (s : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ δ > 0, ∀ t, d ≤ |t - s| → δ ≤ ‖f t - f s‖ := by
  set C := {t | (f t).re ∈ Icc ((f s).re - 1) ((f s).re + 1)} ∩ {t | d ≤ |t - s|}
  have hCc : IsCompact C := (hf.isCompact_pre _ _).inter_right
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs))
  have hne : ∀ t ∈ C, f t ≠ f s := fun t ht h => by
    have := hf.inj h
    have h2 : d ≤ |t - s| := ht.2
    rw [this, sub_self, abs_zero] at h2
    linarith
  have hfar : ∀ t, (f t).re ∉ Icc ((f s).re - 1) ((f s).re + 1) → 1 ≤ ‖f t - f s‖ := by
    intro t ht
    have h1 : 1 ≤ |(f t - f s).re| := by
      rw [Complex.sub_re]
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact h1.trans (Complex.abs_re_le_norm _)
  rcases C.eq_empty_or_nonempty with hC | hC
  · refine ⟨1, one_pos, fun t ht => hfar t fun hre => ?_⟩
    have : t ∈ C := ⟨hre, ht⟩
    rw [hC] at this
    exact this
  · obtain ⟨t₀, ht₀, hmin⟩ := hCc.exists_isMinOn hC
      ((hf.cont.sub continuous_const).norm.continuousOn)
    have hpos : 0 < ‖f t₀ - f s‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne t₀ ht₀))
    refine ⟨min ‖f t₀ - f s‖ 1, lt_min hpos one_pos, fun t ht => ?_⟩
    by_cases hre : (f t).re ∈ Icc ((f s).re - 1) ((f s).re + 1)
    · exact (min_le_left _ _).trans (hmin ⟨hre, ht⟩)
    · exact (min_le_right _ _).trans (hfar t hre)

/-- **Local two-sidedness at a straightening chart.** -/
theorem two_sided (hf : ProperLine f) {s : ℝ} {φ : ℂ → ℂ} (hφ : StraightChart f s φ) :
    ∃ W ∈ 𝓝 (f s), ∃ Sp Sm : Set ℂ, SidePair f Sp Sm ∧ ∀ z ∈ W,
      (0 < (φ z).im → z ∈ Sp) ∧ ((φ z).im < 0 → z ∈ Sm) ∧ ((φ z).im = 0 → z ∈ range f) := by
  obtain ⟨V, hVo, hxV, hφc, hφi, hφo, hφ0, N, hN, hmono, hreal⟩ := hφ
  obtain ⟨hU, hD, hdisj, hcov, -⟩ := hf.sides
  have hfr := hf.subset_closure_sides
  set x₀ := f s
  -- a parameter interval inside `N` mapped into `V`
  have hNV : N ∩ f ⁻¹' V ∈ 𝓝 s :=
    inter_mem hN (hf.cont.continuousAt.preimage_mem_nhds (hVo.mem_nhds hxV))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hNV
  set d := r / 2 with hd_def
  have hd : 0 < d := by positivity
  have hIcc : Icc (s - d) (s + d) ⊆ N ∩ f ⁻¹' V := by
    intro t ht
    apply hball
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, hd_def]
  obtain ⟨δ, hδ, hsep⟩ := hf.exists_sep s hd
  obtain ⟨δ₁, hδ₁, hδV⟩ := Metric.isOpen_iff.1 hVo x₀ hxV
  set δ' := min δ δ₁
  have hδ' : 0 < δ' := lt_min hδ hδ₁
  set B := ball x₀ δ'
  have hBV : B ⊆ V := (ball_subset_ball (min_le_right _ _)).trans hδV
  have hBo : IsOpen (φ '' B) := hφo B hBV isOpen_ball
  have h0B : (0 : ℂ) ∈ φ '' B := ⟨x₀, mem_ball_self hδ', hφ0⟩
  obtain ⟨ρ₁, hρ₁, hρ₁B⟩ := Metric.isOpen_iff.1 hBo 0 h0B
  -- the ends of the straight interval
  have hsN : s ∈ N := (hIcc ⟨by linarith, by linarith⟩).1
  have hre0 : (φ (f s)).re = 0 := by rw [hφ0]; rfl
  have hr₁ : 0 < (φ (f (s + d))).re := by
    have := hmono hsN (hIcc ⟨by linarith, le_rfl⟩).1 (by linarith)
    simp only at this
    linarith
  have hr₂ : (φ (f (s - d))).re < 0 := by
    have := hmono (hIcc ⟨le_rfl, by linarith⟩).1 hsN (by linarith)
    simp only at this
    linarith
  set ρ := min ρ₁ (min (φ (f (s + d))).re (-(φ (f (s - d))).re))
  have hρ : 0 < ρ := lt_min hρ₁ (lt_min hr₁ (by linarith))
  have hρρ₁ : ρ ≤ ρ₁ := min_le_left _ _
  -- real points of the small disc are images of the line
  have hcontI : ContinuousOn (fun t => (φ (f t)).re) (Icc (s - d) (s + d)) := by
    apply Complex.continuous_re.comp_continuousOn
    exact hφc.comp hf.cont.continuousOn (fun t ht => (hIcc ht).2)
  have hrealL : ∀ ζ : ℂ, ‖ζ‖ < ρ → ζ.im = 0 → ∃ t ∈ Icc (s - d) (s + d), φ (f t) = ζ := by
    intro ζ hζ hζi
    have h1 : |ζ.re| < ρ := (Complex.abs_re_le_norm ζ).trans_lt hζ
    have h2 : ζ.re ∈ Icc (φ (f (s - d))).re (φ (f (s + d))).re := by
      have := min_le_right ρ₁ (min (φ (f (s + d))).re (-(φ (f (s - d))).re))
      have h3 := min_le_left (φ (f (s + d))).re (-(φ (f (s - d))).re)
      have h4 := min_le_right (φ (f (s + d))).re (-(φ (f (s - d))).re)
      rw [abs_lt] at h1
      constructor <;> linarith
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (by linarith) hcontI h2
    refine ⟨t, ht, Complex.ext hte ?_⟩
    rw [hreal t (hIcc ht).1, hζi]
  -- points of the line in `B` have real image
  have hLreal : ∀ t, f t ∈ B → (φ (f t)).im = 0 := by
    intro t ht
    apply hreal t
    by_contra hn
    have hfar : d ≤ |t - s| := by
      by_contra hlt
      push Not at hlt
      apply hn
      refine (hIcc ⟨?_, ?_⟩).1 <;> linarith [abs_lt.1 hlt]
    have := hsep t hfar
    rw [mem_ball, dist_eq_norm] at ht
    have := min_le_left δ δ₁
    linarith
  set W := B ∩ φ ⁻¹' ball 0 ρ
  have hφx : ContinuousAt φ x₀ := hφc.continuousAt (hVo.mem_nhds hxV)
  have hW : W ∈ 𝓝 x₀ := inter_mem (ball_mem_nhds _ hδ')
    (hφx.preimage_mem_nhds (by rw [hφ0]; exact ball_mem_nhds _ hρ))
  have hWreal : ∀ z ∈ W, (φ z).im = 0 → z ∈ range f := by
    intro z hz hzi
    obtain ⟨t, ht, hte⟩ := hrealL (φ z) (by have := hz.2; rwa [mem_preimage, mem_ball,
      dist_zero_right] at this) hzi
    exact ⟨t, hφi (hIcc ht).2 (hBV hz.1) hte⟩
  -- each half of the disc pulls back into one side
  have half : ∀ H : Set ℂ, IsPreconnected H → H ⊆ ball 0 ρ → (∀ ζ ∈ H, ζ.im ≠ 0) →
      (∀ z ∈ W, φ z ∈ H → z ∈ upSet f) ∨ (∀ z ∈ W, φ z ∈ H → z ∈ downSet f) := by
    intro H hH hHρ hHim
    have hcovH : H ⊆ φ '' (B ∩ upSet f) ∪ φ '' (B ∩ downSet f) := by
      intro ζ hζ
      obtain ⟨z, hzB, rfl⟩ := hρ₁B (ball_subset_ball hρρ₁ (hHρ hζ))
      have hzL : z ∉ range f := by
        rintro ⟨t, rfl⟩
        exact hHim _ hζ (hLreal t hzB)
      have : z ∈ upSet f ∪ downSet f := by rw [hcov]; exact hzL
      rcases this with h | h
      · exact Or.inl ⟨z, ⟨hzB, h⟩, rfl⟩
      · exact Or.inr ⟨z, ⟨hzB, h⟩, rfl⟩
    have hopen1 := hφo _ (inter_subset_left.trans hBV) (isOpen_ball.inter hU)
    have hopen2 := hφo _ (inter_subset_left.trans hBV) (isOpen_ball.inter hD)
    have hdisj' : Disjoint (φ '' (B ∩ upSet f)) (φ '' (B ∩ downSet f)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
      have := hφi (hBV hz'.1) (hBV hz.1) he
      rw [this] at hz'
      exact Set.disjoint_left.1 hdisj hz.2 hz'.2
    rcases hH.subset_or_subset hopen1 hopen2 hdisj' hcovH with h | h
    · left
      intro z hz hzH
      obtain ⟨z', hz', he⟩ := h hzH
      rw [hφi (hBV hz'.1) (hBV hz.1) he] at hz'
      exact hz'.2
    · right
      intro z hz hzH
      obtain ⟨z', hz', he⟩ := h hzH
      rw [hφi (hBV hz'.1) (hBV hz.1) he] at hz'
      exact hz'.2
  have hHp : IsPreconnected (ball (0 : ℂ) ρ ∩ {ζ | 0 < ζ.im}) :=
    ((convex_ball _ _).inter (convex_halfSpace_gt (f := Complex.imLm) Complex.imLm.isLinear 0)
      ).isPreconnected
  have hHm : IsPreconnected (ball (0 : ℂ) ρ ∩ {ζ | ζ.im < 0}) :=
    ((convex_ball _ _).inter (convex_halfSpace_lt (f := Complex.imLm) Complex.imLm.isLinear 0)
      ).isPreconnected
  have hP := half _ hHp inter_subset_left (fun ζ hζ => hζ.2.ne')
  have hM := half _ hHm inter_subset_left (fun ζ hζ => hζ.2.ne)
  -- both sides meet `W` off the line
  have hmeet : ∀ S : Set ℂ, IsOpen S → S ⊆ (range f)ᶜ → x₀ ∈ closure S →
      ∃ z ∈ W, z ∈ S ∧ (φ z).im ≠ 0 := by
    intro S hSo hSL hcl
    obtain ⟨z, hzW, hzS⟩ := mem_closure_iff_nhds.1 hcl W hW
    exact ⟨z, hzW, hzS, fun h => hSL hzS (hWreal z hzW h)⟩
  have hUL : upSet f ⊆ (range f)ᶜ := by rw [← hcov]; exact subset_union_left
  have hDL : downSet f ⊆ (range f)ᶜ := by rw [← hcov]; exact subset_union_right
  obtain ⟨zu, hzuW, hzu, hzui⟩ := hmeet _ hU hUL (hfr ⟨s, rfl⟩).1
  obtain ⟨zd, hzdW, hzd, hzdi⟩ := hmeet _ hD hDL (hfr ⟨s, rfl⟩).2
  have hzW : ∀ z ∈ W, φ z ∈ ball (0 : ℂ) ρ := fun z hz => hz.2
  have hcases : ∀ z ∈ W, (φ z).im ≠ 0 →
      φ z ∈ ball (0 : ℂ) ρ ∩ {ζ | 0 < ζ.im} ∨ φ z ∈ ball (0 : ℂ) ρ ∩ {ζ | ζ.im < 0} := by
    intro z hz hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr ⟨hzW z hz, h⟩
    · exact Or.inl ⟨hzW z hz, h⟩
  refine ⟨W, hW, ?_⟩
  rcases hP with hP | hP <;> rcases hM with hM | hM
  · exfalso
    rcases hcases zd hzdW hzdi with h | h
    · exact Set.disjoint_left.1 hdisj (hP zd hzdW h) hzd
    · exact Set.disjoint_left.1 hdisj (hM zd hzdW h) hzd
  · exact ⟨upSet f, downSet f, Or.inl ⟨rfl, rfl⟩, fun z hz =>
      ⟨fun h => hP z hz ⟨hzW z hz, h⟩, fun h => hM z hz ⟨hzW z hz, h⟩, hWreal z hz⟩⟩
  · exact ⟨downSet f, upSet f, Or.inr ⟨rfl, rfl⟩, fun z hz =>
      ⟨fun h => hP z hz ⟨hzW z hz, h⟩, fun h => hM z hz ⟨hzW z hz, h⟩, hWreal z hz⟩⟩
  · exfalso
    rcases hcases zu hzuW hzui with h | h
    · exact Set.disjoint_left.1 hdisj hzu (hP zu hzuW h)
    · exact Set.disjoint_left.1 hdisj hzu (hM zu hzuW h)

/-- Local closed-side condition at a contact `f s = b t`. -/
def LocallyOneSided (f b : ℝ → ℂ) (s t : ℝ) : Prop :=
  ∃ φ : ℂ → ℂ, StraightChart f s φ ∧
    ((∀ᶠ u in 𝓝 t, 0 ≤ (φ (b u)).im) ∨ (∀ᶠ u in 𝓝 t, (φ (b u)).im ≤ 0))

/-- The switching argument between two visits to opposite sides. -/
theorem no_switch (hf : ProperLine f) {b : ℝ → ℂ} (hb : Continuous b)
    (hloc : ∀ s t, f s = b t → LocallyOneSided f b s t)
    (harc : ∀ t₁ t₂, t₁ < t₂ → ¬ b '' Icc t₁ t₂ ⊆ range f)
    {S S' : Set ℂ} (hSS : SidePair f S S') {t₀ t₁ : ℝ} (h01 : t₀ < t₁) (h0 : b t₀ ∈ S) :
    b t₁ ∉ S' := by
  intro h1
  obtain ⟨hSo, hS'o, hdisj, hcov⟩ := hSS.props hf
  set A := {t | t ∈ Icc t₀ t₁ ∧ b t ∈ S}
  have hAne : A.Nonempty := ⟨t₀, ⟨le_rfl, h01.le⟩, h0⟩
  have hAbdd : BddAbove A := ⟨t₁, fun t ht => ht.1.2⟩
  set ts := sSup A
  have hts0 : t₀ ≤ ts := le_csSup hAbdd ⟨⟨le_rfl, h01.le⟩, h0⟩
  have hts1 : ts ≤ t₁ := csSup_le hAne fun t ht => ht.1.2
  -- after `ts` the path is off `S`
  have hafter : ∀ t, ts < t → t ≤ t₁ → b t ∉ S := fun t ht ht1 hS =>
    absurd (le_csSup hAbdd ⟨⟨hts0.trans ht.le, ht1⟩, hS⟩) (not_le.2 ht)
  -- visits to `S` just before `ts`
  have hbefore : ∀ ε > 0, ∃ a, ts - ε < a ∧ a ≤ ts ∧ b a ∈ S := by
    intro ε hε
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_csSup hAne (show ts - ε < ts by linarith)
    exact ⟨a, hlt, le_csSup hAbdd ha, ha.2⟩
  have hbtsS : b ts ∉ S := by
    intro hS
    have hlt : ts < t₁ := lt_of_le_of_ne hts1 (fun h => by
      rw [h] at hS; exact Set.disjoint_left.1 hdisj hS h1)
    obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 (hSo.preimage hb) ts hS
    have := hafter (min (ts + ε / 2) t₁) (lt_min (by linarith) hlt) (min_le_right _ _)
    apply this
    apply hεS
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor
    · have := lt_min (show ts < ts + ε / 2 by linarith) hlt
      linarith
    · have := min_le_left (ts + ε / 2) t₁
      linarith
  have hbtsS' : b ts ∉ S' := by
    intro hS'
    obtain ⟨ε, hε, hεS'⟩ := Metric.isOpen_iff.1 (hS'o.preimage hb) ts hS'
    obtain ⟨a, ha1, ha2, haS⟩ := hbefore ε hε
    have : b a ∈ S' := hεS' (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact Set.disjoint_left.1 hdisj haS this
  have hbtsL : b ts ∈ range f := by
    by_contra hL
    exact hbtsS' (hSS.mem hf hL hbtsS)
  obtain ⟨s, hs⟩ := hbtsL
  have hlt1 : ts < t₁ := lt_of_le_of_ne hts1 (fun h => by
    rw [h] at hs; exact hcov.symm ▸ (Set.mem_union_right S h1) |> fun h' => h' ⟨s, hs⟩)
  obtain ⟨φ, hφ, hside⟩ := hloc s ts hs
  obtain ⟨W, hW, Sp, Sm, hpair, hWp⟩ := two_sided hf hφ
  have hbW : ∀ᶠ u in 𝓝 ts, b u ∈ W := hb.continuousAt.preimage_mem_nhds (hs ▸ hW)
  -- the relevant local side and its points near `ts`
  obtain ⟨T, T', hTT, hnear⟩ : ∃ T T' : Set ℂ, SidePair f T T' ∧
      ∀ᶠ u in 𝓝 ts, b u ∈ T ∨ b u ∈ range f := by
    rcases hside with h | h
    · refine ⟨Sp, Sm, hpair, ?_⟩
      filter_upwards [h, hbW] with u hu huW
      rcases eq_or_lt_of_le hu with h0 | hpos
      · exact Or.inr ((hWp _ huW).2.2 h0.symm)
      · exact Or.inl ((hWp _ huW).1 hpos)
    · refine ⟨Sm, Sp, ?_, ?_⟩
      · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      filter_upwards [h, hbW] with u hu huW
      rcases eq_or_lt_of_le hu with h0 | hneg
      · exact Or.inr ((hWp _ huW).2.2 h0)
      · exact Or.inl ((hWp _ huW).2.1 hneg)
  obtain ⟨ε, hε, hεn⟩ := Metric.eventually_nhds_iff.1 hnear
  -- before `ts`: the local side is `S`
  obtain ⟨a, ha1, ha2, haS⟩ := hbefore ε hε
  have haT : b a ∈ T := by
    rcases hεn (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) with h | h
    · exact h
    · exact absurd h (fun hL => by
        have : b a ∈ S ∪ S' := Or.inl haS
        rw [hcov] at this
        exact this hL)
  have hTS : T = S := (hTT.eq hf hSS ⟨b a, haT, haS⟩).1
  -- after `ts`: the path runs along the line
  set η := min (ε / 2) (t₁ - ts)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  apply harc (ts + η / 2) (ts + η) (by linarith)
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : ts < u := by linarith [hu.1]
  have hu2 : u ≤ t₁ := by have := min_le_right (ε / 2) (t₁ - ts); linarith [hu.2]
  have hu3 : dist u ts < ε := by
    rw [Real.dist_eq, abs_lt]
    have := min_le_left (ε / 2) (t₁ - ts)
    constructor <;> linarith [hu.1, hu.2]
  rcases hεn hu3 with h | h
  · rw [hTS] at h
    exact absurd h (hafter u hu1 hu2)
  · exact h

/-- **One-sidedness.** A path that is locally one-sided at each contact with a proper line and
never runs along it lies in the closure of one side. -/
theorem oneSided (hf : ProperLine f) {b : ℝ → ℂ} (hb : Continuous b)
    (hloc : ∀ s t, f s = b t → LocallyOneSided f b s t)
    (harc : ∀ t₁ t₂, t₁ < t₂ → ¬ b '' Icc t₁ t₂ ⊆ range f) :
    range b ⊆ closure (upSet f) ∨ range b ⊆ closure (downSet f) := by
  obtain ⟨-, -, -, hcov, -⟩ := hf.sides
  have hfr := hf.subset_closure_sides
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := not_subset.1 h1
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ := not_subset.1 h2
  have huL : b u ∉ range f := fun h => hu (hfr h).1
  have hdL : b d ∉ range f := fun h => hd (hfr h).2
  have huD : b u ∈ downSet f := SidePair.mem hf
    (show SidePair f (upSet f) (downSet f) from Or.inl ⟨rfl, rfl⟩) huL
    (fun h => hu (subset_closure h))
  have hdU : b d ∈ upSet f := SidePair.mem hf
    (show SidePair f (downSet f) (upSet f) from Or.inr ⟨rfl, rfl⟩) hdL
    (fun h => hd (subset_closure h))
  rcases lt_trichotomy u d with hlt | heq | hgt
  · exact no_switch hf hb hloc harc (Or.inr ⟨rfl, rfl⟩) hlt huD hdU
  · rw [heq] at huD
    obtain ⟨-, -, hdisj, -⟩ := hf.sides
    exact Set.disjoint_left.1 hdisj hdU huD
  · exact no_switch hf hb hloc harc (Or.inl ⟨rfl, rfl⟩) hgt hdU huD

end IGBlueprint.Lib.N29_1
