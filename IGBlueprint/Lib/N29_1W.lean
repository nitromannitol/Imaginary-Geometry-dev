import IGBlueprint.Lib.MathlibAll
import InteractingSLE.Foundations.Topology.ThetaCurve

/-!
# Node 29.1, betweenness: the two sides of a proper line

A *proper line* is a continuous injective `f : ℝ → ℂ` whose real part tends to `-∞` and `+∞` at the
two ends. Its complement is the disjoint union of two open connected sets: the side `upSet f` of the
far points `y i` (`y → +∞`) and the side `downSet f` of the far points `y i` (`y → -∞`).

Proof. Let `q` be the lowest point of the line on the imaginary axis and `w₀ = H i` a point above
all points of the line there. In the chart `ζ = 1/(z - w₀)` the line with `∞` and the vertical ray
below `q` with `∞` give a θ-curve from `0` to `1/(q - w₀)`: the arcs `u` (left half of the line),
`v` (right half) and `w` (the ray, on the positive imaginary axis). The negative imaginary axis is
the image of the points above `w₀`; it misses the θ-curve, so it is outside every pair. Near `0` the
arc `u` lies in the left half plane and `v` in the right one, so a short segment joins `u°` (or
`v°`) to the negative imaginary axis off the other two arcs. Hence neither `u°` nor `v°` is inside
the other two arcs, and Leo's θ-curve lemma puts `w°` inside `u ∪ v`. Pulling back the inside and
outside of the Jordan curve `u ∪ v` gives the two sides.

Then a betweenness reduction: for the deck translates `F i = F 0 + c i·i` of a proper line and a set
`B` that lies, for each `i`, in the closure of one side of `F i`, some `i` has `B` in the closure of
the upper side of `F i` and of the lower side of `F (i+1)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N29_1

/-- A proper line. -/
structure ProperLine (f : ℝ → ℂ) : Prop where
  cont : Continuous f
  inj : Function.Injective f
  lo : Tendsto (Complex.re ∘ f) atBot atBot
  hi : Tendsto (Complex.re ∘ f) atTop atTop

/-- The side of the far upper points (as in `Passage.above`). -/
def upSet (f : ℝ → ℂ) : Set ℂ :=
  {z | ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range f)ᶜ (y * Complex.I)}

/-- The side of the far lower points (as in `Passage.below`). -/
def downSet (f : ℝ → ℂ) : Set ℂ :=
  {z | ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range f)ᶜ (y * Complex.I)}

/-! ### The chart `ζ = 1/(z - w₀)` and arcs through `∞` -/

def chart (w₀ z : ℂ) : ℂ := (z - w₀)⁻¹

theorem chart_eq_zero_iff {w₀ z : ℂ} : chart w₀ z = 0 ↔ z = w₀ := by
  rw [chart, inv_eq_zero, sub_eq_zero]

theorem chart_inj {w₀ z z' : ℂ} : chart w₀ z = chart w₀ z' ↔ z = z' := by
  rw [chart, chart, inv_inj, sub_left_inj]

theorem chart_inv {w₀ ζ : ℂ} : chart w₀ (ζ⁻¹ + w₀) = ζ := by
  rw [chart, add_sub_cancel_right, inv_inv]

theorem chart_re {w₀ z : ℂ} (hw : w₀.re = 0) :
    (chart w₀ z).re = z.re / Complex.normSq (z - w₀) := by
  rw [chart, Complex.inv_re, Complex.sub_re, hw, sub_zero]

theorem chart_re_neg {w₀ z : ℂ} (hw : w₀.re = 0) (hz : z.re < 0) : (chart w₀ z).re < 0 := by
  rw [chart_re hw]
  have hne : z - w₀ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hw] at this
    linarith
  exact div_neg_of_neg_of_pos hz (Complex.normSq_pos.2 hne)

theorem chart_re_pos {w₀ z : ℂ} (hw : w₀.re = 0) (hz : 0 < z.re) : 0 < (chart w₀ z).re := by
  rw [chart_re hw]
  have hne : z - w₀ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hw] at this
    linarith
  exact div_pos hz (Complex.normSq_pos.2 hne)

theorem chart_re_zero {w₀ z : ℂ} (hw : w₀.re = 0) (hz : z.re = 0) : (chart w₀ z).re = 0 := by
  rw [chart_re hw, hz, zero_div]

theorem continuousAt_chart {w₀ z : ℂ} (hz : z ≠ w₀) : ContinuousAt (chart w₀) z :=
  (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hz)

theorem tendsto_chart {α : Type*} {l : Filter α} {g : α → ℂ} (w₀ : ℂ)
    (hg : Tendsto (fun t => ‖g t‖) l atTop) : Tendsto (fun t => chart w₀ (g t)) l (𝓝 0) := by
  have h1 : Tendsto (fun t => ‖g t - w₀‖) l atTop := by
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖w₀‖) hg)
    have := norm_sub_norm_le (g t) w₀
    linarith
  exact tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 h1)

/-- The arc `s ↦ chart (g (1/s - 1))` from `0` (at `s = 0`, the point `∞`) to `chart (g 0)`. -/
def arcOf (w₀ : ℂ) (g : ℝ → ℂ) (s : ℝ) : ℂ := if s ≤ 0 then 0 else chart w₀ (g (s⁻¹ - 1))

theorem arcOf_pos {w₀ : ℂ} {g : ℝ → ℂ} {s : ℝ} (hs : 0 < s) :
    arcOf w₀ g s = chart w₀ (g (s⁻¹ - 1)) := if_neg (not_le.2 hs)

theorem chart_mem_arc {w₀ : ℂ} {g : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t) :
    chart w₀ (g t) ∈ arc (arcOf w₀ g) := by
  refine ⟨(t + 1)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
  rw [arcOf_pos (by positivity), inv_inv, add_sub_cancel_right]

theorem chart_mem_arcInt {w₀ : ℂ} {g : ℝ → ℂ} {t : ℝ} (ht : 0 < t) :
    chart w₀ (g t) ∈ arcInt (arcOf w₀ g) := by
  refine ⟨(t + 1)⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩, ?_⟩
  rw [arcOf_pos (by positivity), inv_inv, add_sub_cancel_right]

theorem zero_mem_arc {w₀ : ℂ} {g : ℝ → ℂ} : (0 : ℂ) ∈ arc (arcOf w₀ g) :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, if_pos le_rfl⟩

theorem mem_arc_arcOf {w₀ ζ : ℂ} {g : ℝ → ℂ} (h : ζ ∈ arc (arcOf w₀ g)) :
    ζ = 0 ∨ ∃ t, 0 ≤ t ∧ ζ = chart w₀ (g t) := by
  obtain ⟨s, hs, rfl⟩ := h
  rcases eq_or_lt_of_le hs.1 with h0 | hpos
  · left
    rw [← h0]
    exact if_pos le_rfl
  · right
    refine ⟨s⁻¹ - 1, ?_, arcOf_pos hpos⟩
    have : 1 ≤ s⁻¹ := one_le_inv₀ hpos |>.2 hs.2
    linarith

theorem isArcFrom_arcOf {w₀ : ℂ} {g : ℝ → ℂ} (hg : Continuous g)
    (hinf : Tendsto (fun t => ‖g t‖) atTop atTop) (hinj : InjOn g (Ici 0))
    (hw : ∀ t, 0 ≤ t → g t ≠ w₀) : IsArcFrom (arcOf w₀ g) 0 (chart w₀ (g 0)) := by
  refine ⟨?_, ?_, if_pos le_rfl, by rw [arcOf_pos one_pos, inv_one, sub_self]⟩
  · intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · subst h0
      have ht : Tendsto (fun s : ℝ => s⁻¹ - 1) (𝓝[>] 0) atTop :=
        tendsto_atTop_add_const_right _ (-1) tendsto_inv_nhdsGT_zero
      have h1 : Tendsto (arcOf w₀ g) (𝓝[>] 0) (𝓝 0) := by
        refine ((tendsto_chart w₀ (hinf.comp ht))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs'
        exact (arcOf_pos hs').symm
      have h2 : Tendsto (arcOf w₀ g) (𝓝[Icc 0 1] 0) (𝓝 0) := by
        have hsub : Icc (0 : ℝ) 1 ⊆ insert 0 (Ioi 0) := by
          intro x hx
          rcases eq_or_lt_of_le hx.1 with h | h
          · exact Or.inl h.symm
          · exact Or.inr h
        apply Tendsto.mono_left _ (nhdsWithin_mono _ hsub)
        rw [nhdsWithin_insert]
        refine tendsto_sup.2 ⟨?_, h1⟩
        rw [tendsto_pure_left]
        intro V hV
        rw [show arcOf w₀ g 0 = 0 from if_pos le_rfl]
        exact mem_of_mem_nhds hV
      show Tendsto (arcOf w₀ g) (𝓝[Icc 0 1] 0) (𝓝 (arcOf w₀ g 0))
      rw [show arcOf w₀ g 0 = 0 from if_pos le_rfl]
      exact h2
    · have hev : (fun s => chart w₀ (g (s⁻¹ - 1))) =ᶠ[𝓝 s] arcOf w₀ g := by
        filter_upwards [lt_mem_nhds hpos] with x hx
        exact (arcOf_pos hx).symm
      have hle : 0 ≤ s⁻¹ - 1 := by
        have : 1 ≤ s⁻¹ := one_le_inv₀ hpos |>.2 hs.2
        linarith
      have h1 : ContinuousAt (fun s : ℝ => s⁻¹ - 1) s :=
        (continuousAt_inv₀ hpos.ne').sub continuousAt_const
      have hc : ContinuousAt (fun s => chart w₀ (g (s⁻¹ - 1))) s :=
        ContinuousAt.comp (f := fun s => g (s⁻¹ - 1)) (continuousAt_chart (hw _ hle))
          (hg.continuousAt.comp h1)
      exact (hc.congr hev).continuousWithinAt
  · intro s₁ hs₁ s₂ hs₂ h
    have key : ∀ s ∈ Icc (0 : ℝ) 1, 0 < s → 0 ≤ s⁻¹ - 1 := fun s hs hp => by
      have : 1 ≤ s⁻¹ := one_le_inv₀ hp |>.2 hs.2
      linarith
    rcases eq_or_lt_of_le hs₁.1 with h1 | h1 <;> rcases eq_or_lt_of_le hs₂.1 with h2 | h2
    · rw [← h1, ← h2]
    · exfalso
      rw [← h1, show arcOf w₀ g 0 = 0 from if_pos le_rfl, arcOf_pos h2] at h
      exact hw _ (key s₂ hs₂ h2) (chart_eq_zero_iff.1 h.symm)
    · exfalso
      rw [← h2, show arcOf w₀ g 0 = 0 from if_pos le_rfl, arcOf_pos h1] at h
      exact hw _ (key s₁ hs₁ h1) (chart_eq_zero_iff.1 h)
    · rw [arcOf_pos h1, arcOf_pos h2, chart_inj] at h
      have := hinj (key s₁ hs₁ h1) (key s₂ hs₂ h2) h
      have h3 : s₁⁻¹ = s₂⁻¹ := by linarith
      exact inv_injective h3

/-! ### Proper lines -/

variable {f : ℝ → ℂ}

theorem ProperLine.tendsto_norm_atTop (hf : ProperLine f) :
    Tendsto (fun t => ‖f t‖) atTop atTop :=
  tendsto_atTop_mono (fun t => (le_abs_self _).trans (Complex.abs_re_le_norm _)) hf.hi

theorem ProperLine.tendsto_norm_atBot (hf : ProperLine f) :
    Tendsto (fun t => ‖f t‖) atBot atTop :=
  tendsto_atTop_mono (fun t => (neg_le_abs _).trans (Complex.abs_re_le_norm (f t)))
    (tendsto_neg_atBot_atTop.comp hf.lo)

theorem ProperLine.bounded_pre (hf : ProperLine f) (a b : ℝ) :
    ∃ T₁ T₂ : ℝ, ∀ t, (f t).re ∈ Icc a b → t ∈ Icc T₁ T₂ := by
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_lt_atBot a))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hf.hi.eventually (eventually_gt_atTop b))
  refine ⟨T₁, T₂, fun t ht => ⟨?_, ?_⟩⟩
  · by_contra h
    have := hT₁ t (not_le.1 h).le
    simp only [Function.comp] at this
    linarith [ht.1]
  · by_contra h
    have := hT₂ t (not_le.1 h).le
    simp only [Function.comp] at this
    linarith [ht.2]

theorem ProperLine.isCompact_pre (hf : ProperLine f) (a b : ℝ) :
    IsCompact {t | (f t).re ∈ Icc a b} := by
  obtain ⟨T₁, T₂, h⟩ := hf.bounded_pre a b
  exact isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.preimage (Complex.continuous_re.comp hf.cont)) h

theorem ProperLine.exists_im_bound (hf : ProperLine f) (a b : ℝ) :
    ∃ H : ℝ, ∀ t, (f t).re ∈ Icc a b → |(f t).im| < H := by
  obtain ⟨C, hC⟩ := (hf.isCompact_pre a b).exists_bound_of_continuousOn
    (Complex.continuous_im.comp hf.cont).continuousOn
  exact ⟨C + 1, fun t ht => by
    have := hC t ht
    rw [Real.norm_eq_abs] at this
    simp only [Function.comp] at this
    linarith⟩

/-! ### The separation theorem -/

/-- **The two sides of a proper line.** -/
theorem ProperLine.separation (hf : ProperLine f) :
    ∃ Up Dn : Set ℂ, IsOpen Up ∧ IsOpen Dn ∧ Disjoint Up Dn ∧ Up ∪ Dn = (range f)ᶜ ∧
      IsPreconnected Up ∧ IsPreconnected Dn ∧ (∃ Y : ℝ, ∀ y ≥ Y, (y : ℂ) * Complex.I ∈ Up) ∧
      (∃ Y : ℝ, ∀ y ≤ Y, (y : ℂ) * Complex.I ∈ Dn) ∧ range f ⊆ closure Up ∩ closure Dn := by
  -- the line on the imaginary axis
  obtain ⟨H, hH⟩ := hf.exists_im_bound 0 0
  have hS0n : {t | (f t).re ∈ Icc (0 : ℝ) 0}.Nonempty := by
    obtain ⟨t₁, ht₁⟩ := (hf.lo.eventually (eventually_lt_atBot (0 : ℝ))).exists
    obtain ⟨t₂, ht₂⟩ := (hf.hi.eventually (eventually_gt_atTop (0 : ℝ))).exists
    obtain ⟨t, ht⟩ := intermediate_value_univ t₁ t₂ (Complex.continuous_re.comp hf.cont)
      ⟨ht₁.le, ht₂.le⟩
    refine ⟨t, ?_⟩
    simp only [Function.comp] at ht
    simp [ht]
  obtain ⟨tq, htq, hmin⟩ := (hf.isCompact_pre 0 0).exists_isMinOn hS0n
    (Complex.continuous_im.comp hf.cont).continuousOn
  set q := f tq with hqdef
  have hq0 : q.re = 0 := le_antisymm htq.2 htq.1
  have hqH : q.im < H := lt_of_abs_lt (hH tq htq)
  have hmin' : ∀ t, (f t).re = 0 → q.im ≤ (f t).im := fun t ht =>
    hmin (show t ∈ {t | (f t).re ∈ Icc (0 : ℝ) 0} by simp [ht])
  have hH0 : ∀ t, (f t).re = 0 → (f t).im < H := fun t ht =>
    lt_of_abs_lt (hH t (by simp [ht]))
  set w₀ : ℂ := (H : ℂ) * Complex.I with hw₀
  have hw₀re : w₀.re = 0 := by simp [hw₀]
  have hw₀im : w₀.im = H := by simp [hw₀]
  have hw₀L : ∀ t, f t ≠ w₀ := by
    intro t h
    have h1 : (f t).re = 0 := by rw [h, hw₀re]
    have h2 := hH0 t h1
    rw [h, hw₀im] at h2
    exact lt_irrefl _ h2
  have hqI : q = (q.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hq0]
  -- the three generating curves
  set g₁ : ℝ → ℂ := fun t => f (tq - t)
  set g₂ : ℝ → ℂ := fun t => f (tq + t)
  set g₃ : ℝ → ℂ := fun t => q - (t : ℂ) * Complex.I
  have hg₁c : Continuous g₁ := hf.cont.comp (continuous_const.sub continuous_id)
  have hg₂c : Continuous g₂ := hf.cont.comp (continuous_const.add continuous_id)
  have hg₃c : Continuous g₃ :=
    continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hm : Tendsto (fun t : ℝ => tq - t) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left _ tq tendsto_neg_atTop_atBot
  have hg₁i : Tendsto (fun t => ‖g₁ t‖) atTop atTop := hf.tendsto_norm_atBot.comp hm
  have hg₂i : Tendsto (fun t => ‖g₂ t‖) atTop atTop :=
    hf.tendsto_norm_atTop.comp (tendsto_atTop_add_const_left _ tq tendsto_id)
  have hg₃i : Tendsto (fun t => ‖g₃ t‖) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-‖q‖) tendsto_id)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h1 := norm_sub_norm_le ((t : ℂ) * Complex.I) q
    rw [norm_sub_rev] at h1
    have h2 : ‖(t : ℂ) * Complex.I‖ = t := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
    simp only [g₃, id]
    linarith
  have hg₁j : InjOn g₁ (Ici 0) := fun a _ b _ h => by
    have := hf.inj h
    linarith
  have hg₂j : InjOn g₂ (Ici 0) := fun a _ b _ h => by
    have := hf.inj h
    linarith
  have hg₃j : InjOn g₃ (Ici 0) := fun a _ b _ h => by
    have h1 : (a : ℂ) * Complex.I = (b : ℂ) * Complex.I := by
      simpa [g₃] using h
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h1
  have hg₃w : ∀ t, 0 ≤ t → g₃ t ≠ w₀ := by
    intro t ht h
    have := congrArg Complex.im h
    simp [g₃, hw₀im] at this
    linarith
  have hu := isArcFrom_arcOf (w₀ := w₀) hg₁c hg₁i hg₁j (fun t _ => hw₀L _)
  have hv := isArcFrom_arcOf (w₀ := w₀) hg₂c hg₂i hg₂j (fun t _ => hw₀L _)
  have hw := isArcFrom_arcOf (w₀ := w₀) hg₃c hg₃i hg₃j hg₃w
  have e₁ : g₁ 0 = q := by simp [g₁, hqdef]
  have e₂ : g₂ 0 = q := by simp [g₂, hqdef]
  have e₃ : g₃ 0 = q := by simp [g₃]
  rw [e₁] at hu
  rw [e₂] at hv
  rw [e₃] at hw
  set u := arcOf w₀ g₁
  set v := arcOf w₀ g₂
  set w := arcOf w₀ g₃
  -- the line meets the ray only at `q`
  have hLw : ∀ t s, 0 ≤ s → f t = g₃ s → s = 0 := by
    intro t s hs h
    have h1 : (f t).re = 0 := by rw [h]; simp [g₃, hq0]
    have h2 := hmin' t h1
    rw [h] at h2
    simp [g₃] at h2
    linarith
  have huv : arc u ∩ arc v ⊆ {0, chart w₀ q} := by
    rintro ζ ⟨h1, h2⟩
    rcases mem_arc_arcOf h1 with h | ⟨a, ha, rfl⟩
    · exact Or.inl h
    rcases mem_arc_arcOf h2 with h | ⟨b, hb, hab⟩
    · exact Or.inl h
    rw [chart_inj] at hab
    have := hf.inj hab
    have ha0 : a = 0 := by linarith
    right
    simp [g₁, ha0, hqdef]
  have huw : arc u ∩ arc w ⊆ {0, chart w₀ q} := by
    rintro ζ ⟨h1, h2⟩
    rcases mem_arc_arcOf h1 with h | ⟨a, ha, rfl⟩
    · exact Or.inl h
    rcases mem_arc_arcOf h2 with h | ⟨b, hb, hab⟩
    · exact Or.inl h
    rw [chart_inj] at hab
    have hb0 := hLw _ b hb hab
    right
    rw [hab, hb0, e₃]
    rfl
  have hvw : arc v ∩ arc w ⊆ {0, chart w₀ q} := by
    rintro ζ ⟨h1, h2⟩
    rcases mem_arc_arcOf h1 with h | ⟨a, ha, rfl⟩
    · exact Or.inl h
    rcases mem_arc_arcOf h2 with h | ⟨b, hb, hab⟩
    · exact Or.inl h
    rw [chart_inj] at hab
    have hb0 := hLw _ b hb hab
    right
    rw [hab, hb0, e₃]
    rfl
  -- the negative imaginary axis misses the three arcs
  set N := (fun s : ℝ => -((s : ℂ) * Complex.I)) '' Ioi 0 with hN
  have hNpre : IsPreconnected N :=
    isPreconnected_Ioi.image _ (Complex.continuous_ofReal.mul continuous_const).neg.continuousOn
  have hNunb : ¬ IsBounded N := by
    intro hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
    have h := hC _ ⟨|C| + 1, by show (0:ℝ) < |C| + 1; positivity, rfl⟩
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h
    linarith [le_abs_self C]
  have hNmem : ∀ ζ ∈ N, ζ ≠ 0 ∧ ζ.re = 0 ∧ ∀ z, chart w₀ z = ζ → z.re = 0 ∧ H < z.im := by
    rintro ζ ⟨s, hs, rfl⟩
    have hs' : 0 < s := mem_Ioi.1 hs
    refine ⟨?_, by simp, fun z hz => ?_⟩
    · intro h
      have := congrArg Complex.im h
      exact hs'.ne' (by simpa using this)
    · have hz1 : chart w₀ z = -((s : ℂ) * Complex.I) := hz
      have hz' : z = (-((s : ℂ) * Complex.I))⁻¹ + w₀ := by
        rw [← hz1, chart, inv_inv, sub_add_cancel]
      have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs'.ne'
      have hmul : ((s⁻¹ : ℝ) : ℂ) * Complex.I * (-((s : ℂ) * Complex.I)) = 1 := by
        rw [show ((s⁻¹ : ℝ) : ℂ) * Complex.I * (-((s : ℂ) * Complex.I)) =
          -(((s⁻¹ : ℝ) : ℂ) * s) * (Complex.I * Complex.I) by ring]
        push_cast
        rw [inv_mul_cancel₀ hs0, Complex.I_mul_I]
        ring
      have hinv : (-((s : ℂ) * Complex.I))⁻¹ = ((s⁻¹ : ℝ) : ℂ) * Complex.I :=
        (eq_inv_of_mul_eq_one_left hmul).symm
      rw [hz', hinv]
      have hsi := inv_pos.2 hs'
      refine ⟨by simp [hw₀re], ?_⟩
      simp [hw₀im] <;> linarith
  have hNarc : ∀ ζ ∈ N, ζ ∉ arc u ∧ ζ ∉ arc v ∧ ζ ∉ arc w := by
    intro ζ hζ
    obtain ⟨hζ0, -, hζz⟩ := hNmem ζ hζ
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases mem_arc_arcOf h with h | ⟨a, -, ha⟩
      · exact hζ0 h
      · obtain ⟨h1, h2⟩ := hζz _ ha.symm
        have := hH0 _ h1
        linarith
    · rcases mem_arc_arcOf h with h | ⟨a, -, ha⟩
      · exact hζ0 h
      · obtain ⟨h1, h2⟩ := hζz _ ha.symm
        have := hH0 _ h1
        linarith
    · rcases mem_arc_arcOf h with h | ⟨a, ha, hae⟩
      · exact hζ0 h
      · obtain ⟨-, h2⟩ := hζz _ hae.symm
        simp [g₃] at h2
        linarith
  -- points of the three arcs
  have hwre : ∀ ζ ∈ arc w, ζ.re = 0 := by
    intro ζ h
    rcases mem_arc_arcOf h with h | ⟨a, -, rfl⟩
    · rw [h]; rfl
    · exact chart_re_zero hw₀re (by simp [g₃, hq0])
  have hchart0 : ∀ z, chart w₀ z = 0 → z = w₀ := fun z h => chart_eq_zero_iff.1 h
  -- a far point of the right half of the line in the left half plane would be near `∞`
  have farR : ∃ c > 0, ∀ t, 0 ≤ t → (g₂ t).re ≤ 0 → c ≤ ‖chart w₀ (g₂ t)‖ := by
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hf.hi.eventually (eventually_gt_atTop (0 : ℝ)))
    set K := {t : ℝ | 0 ≤ t ∧ (g₂ t).re ≤ 0}
    have hKc : IsCompact K := by
      refine (isCompact_Icc (a := 0) (b := |T₂ - tq|)).of_isClosed_subset
        ((isClosed_Ici).inter (isClosed_le (Complex.continuous_re.comp hg₂c) continuous_const))
        ?_
      intro t ht
      refine ⟨ht.1, ?_⟩
      by_contra h
      have := hT₂ (tq + t) (by linarith [le_abs_self (T₂ - tq), not_le.1 h])
      simp only [Function.comp] at this
      have := ht.2
      simp only [g₂] at this
      linarith
    have hKn : K.Nonempty := ⟨0, le_rfl, by simp [g₂, ← hqdef, hq0]⟩
    obtain ⟨t₀, ht₀, hmin₀⟩ := hKc.exists_isMinOn hKn
      ((continuous_norm.comp_continuousOn
        (continuousOn_of_forall_continuousAt fun t _ =>
          ContinuousAt.comp (f := g₂) (continuousAt_chart (hw₀L (tq + t))) hg₂c.continuousAt)))
    refine ⟨‖chart w₀ (g₂ t₀)‖, norm_pos_iff.2 (fun h => hw₀L _ (hchart0 _ h)),
      fun t ht htr => hmin₀ ⟨ht, htr⟩⟩
  have farL : ∃ c > 0, ∀ t, 0 ≤ t → 0 ≤ (g₁ t).re → c ≤ ‖chart w₀ (g₁ t)‖ := by
    obtain ⟨T₁, hT₁⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_lt_atBot (0 : ℝ)))
    set K := {t : ℝ | 0 ≤ t ∧ 0 ≤ (g₁ t).re}
    have hKc : IsCompact K := by
      refine (isCompact_Icc (a := 0) (b := |tq - T₁|)).of_isClosed_subset
        ((isClosed_Ici).inter (isClosed_le continuous_const (Complex.continuous_re.comp hg₁c)))
        ?_
      intro t ht
      refine ⟨ht.1, ?_⟩
      by_contra h
      have := hT₁ (tq - t) (by linarith [le_abs_self (tq - T₁), not_le.1 h])
      simp only [Function.comp] at this
      have := ht.2
      simp only [g₁] at this
      linarith
    have hKn : K.Nonempty := ⟨0, le_rfl, by simp [g₁, ← hqdef, hq0]⟩
    obtain ⟨t₀, ht₀, hmin₀⟩ := hKc.exists_isMinOn hKn
      ((continuous_norm.comp_continuousOn
        (continuousOn_of_forall_continuousAt fun t _ =>
          ContinuousAt.comp (f := g₁) (continuousAt_chart (hw₀L (tq - t))) hg₁c.continuousAt)))
    refine ⟨‖chart w₀ (g₁ t₀)‖, norm_pos_iff.2 (fun h => hw₀L _ (hchart0 _ h)),
      fun t ht htr => hmin₀ ⟨ht, htr⟩⟩
  -- points of `u°` near `∞` in the left half plane, of `v°` in the right one
  have nearL : ∀ c > 0, ∃ t, 0 < t ∧ (g₁ t).re < 0 ∧ ‖chart w₀ (g₁ t)‖ < c := by
    intro c hc
    have h1 : ∀ᶠ t in atTop, (g₁ t).re < 0 := (hf.lo.comp hm).eventually (eventually_lt_atBot 0)
    have h2 : ∀ᶠ t in atTop, ‖chart w₀ (g₁ t)‖ < c :=
      (tendsto_chart w₀ hg₁i).norm.eventually (gt_mem_nhds (by simpa using hc))
    obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and (eventually_gt_atTop 0))).exists
    exact ⟨t, ht3, ht1, ht2⟩
  have nearR : ∀ c > 0, ∃ t, 0 < t ∧ 0 < (g₂ t).re ∧ ‖chart w₀ (g₂ t)‖ < c := by
    intro c hc
    have h1 : ∀ᶠ t in atTop, 0 < (g₂ t).re :=
      (hf.hi.comp (tendsto_atTop_add_const_left _ tq tendsto_id)).eventually
        (eventually_gt_atTop 0)
    have h2 : ∀ᶠ t in atTop, ‖chart w₀ (g₂ t)‖ < c :=
      (tendsto_chart w₀ hg₂i).norm.eventually (gt_mem_nhds (by simpa using hc))
    obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and (eventually_gt_atTop 0))).exists
    exact ⟨t, ht3, ht1, ht2⟩
  have hp₂ : ∀ c > 0, -(((c / 2 : ℝ) : ℂ) * Complex.I) ∈ N ∧
      ‖-(((c / 2 : ℝ) : ℂ) * Complex.I)‖ < c := by
    intro c hc
    refine ⟨⟨c / 2, by show (0:ℝ) < c / 2; positivity, rfl⟩, ?_⟩
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  -- a segment from a point with negative (positive) real part to a point of `N`
  have seg : ∀ (p₁ p₂ : ℂ) (c : ℝ), ‖p₁‖ < c → ‖p₂‖ < c → p₂.re = 0 →
      ∀ ζ ∈ segment ℝ p₁ p₂, ζ = p₂ ∨ (‖ζ‖ < c ∧ ζ.re = (ζ.re / p₁.re) * p₁.re ∧
        ∃ a : ℝ, 0 < a ∧ ζ.re = a * p₁.re) := by
    intro p₁ p₂ c h1 h2 h3 ζ hζ
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hζ
    rcases eq_or_lt_of_le ha with h | h
    · left
      have : b = 1 := by linarith
      rw [← h, this]
      simp
    · right
      have hn : ‖a • p₁ + b • p₂‖ < c := by
        calc ‖a • p₁ + b • p₂‖ ≤ a * ‖p₁‖ + b * ‖p₂‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ < a * c + b * c := by nlinarith
          _ = c := by rw [← add_mul, hab, one_mul]
      have hre : (a • p₁ + b • p₂).re = a * p₁.re := by simp [h3]
      refine ⟨hn, ?_, a, h, hre⟩
      rcases eq_or_ne p₁.re 0 with h0 | h0
      · rw [hre, h0]; simp
      · field_simp
  have hJuv := isJordanCurve_arc_union hu hv huv
  have hNout : ∀ {Y : Set ℂ}, Y ⊆ arc u ∪ arc v ∪ arc w → N ⊆ jordanOut Y := by
    intro Y hY
    refine subset_jordanOut_of_not_isBounded hNpre (fun ζ hζ hζY => ?_) hNunb
    obtain ⟨h1, h2, h3⟩ := hNarc ζ hζ
    rcases hY hζY with (h | h) | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  have contra : ∀ {Y : Set ℂ}, LQGMetric.JordanMap.IsJordanCurve Y → ∀ p₁ p₂ : ℂ,
      p₁ ∈ jordanIn Y → p₂ ∈ jordanOut Y → ¬ segment ℝ p₁ p₂ ⊆ Yᶜ := by
    intro Y hY p₁ p₂ h1 h2 hs
    rcases subset_jordanIn_or_subset_jordanOut hY (convex_segment p₁ p₂).isPreconnected hs with
      h | h
    · exact Set.disjoint_left.1 (WangWu.disjoint_jordanIn_jordanOut Y) (h (right_mem_segment _ _ _)) h2
    · exact Set.disjoint_left.1 (WangWu.disjoint_jordanIn_jordanOut Y) h1 (h (left_mem_segment _ _ _))
  rcases exists_arcInt_subset_jordanIn hu hv hw huv huw hvw with hgood | hcase | hcase
  rotate_left
  · -- `u°` inside `v ∪ w` is impossible
    exfalso
    obtain ⟨c, hc, hcR⟩ := farR
    obtain ⟨t₁, ht₁, ht₁re, ht₁n⟩ := nearL c hc
    obtain ⟨hp₂N, hp₂n⟩ := hp₂ c hc
    set p₁ := chart w₀ (g₁ t₁)
    set p₂ := -(((c / 2 : ℝ) : ℂ) * Complex.I)
    have hp₁re : p₁.re < 0 := chart_re_neg hw₀re ht₁re
    have hJ := isJordanCurve_arc_union hv hw hvw
    refine contra hJ p₁ p₂ (hcase (chart_mem_arcInt ht₁))
      (hNout (fun ζ h => by rcases h with h | h; exact Or.inl (Or.inr h); exact Or.inr h) hp₂N)
      (fun ζ hζ hζY => ?_)
    rcases seg p₁ p₂ c ht₁n hp₂n (hNmem _ hp₂N).2.1 ζ hζ with rfl | ⟨hn, -, a, ha, hre⟩
    · obtain ⟨-, h2, h3⟩ := hNarc _ hp₂N
      rcases hζY with h | h
      · exact h2 h
      · exact h3 h
    · have hneg : ζ.re < 0 := by rw [hre]; nlinarith
      rcases hζY with h | h
      · rcases mem_arc_arcOf h with h0 | ⟨b, hb, hbe⟩
        · rw [h0] at hneg; exact lt_irrefl _ hneg
        · have hgre : (g₂ b).re ≤ 0 := by
            by_contra hpos
            have := chart_re_pos hw₀re (not_le.1 hpos)
            rw [← hbe] at this
            linarith
          have := hcR b hb hgre
          rw [← hbe] at this
          linarith
      · have := hwre ζ h
        linarith
  · -- `v°` inside `u ∪ w` is impossible
    exfalso
    obtain ⟨c, hc, hcL⟩ := farL
    obtain ⟨t₁, ht₁, ht₁re, ht₁n⟩ := nearR c hc
    obtain ⟨hp₂N, hp₂n⟩ := hp₂ c hc
    set p₁ := chart w₀ (g₂ t₁)
    set p₂ := -(((c / 2 : ℝ) : ℂ) * Complex.I)
    have hp₁re : 0 < p₁.re := chart_re_pos hw₀re ht₁re
    have hJ := isJordanCurve_arc_union hu hw huw
    refine contra hJ p₁ p₂ (hcase (chart_mem_arcInt ht₁))
      (hNout (fun ζ h => by rcases h with h | h; exact Or.inl (Or.inl h); exact Or.inr h) hp₂N)
      (fun ζ hζ hζY => ?_)
    rcases seg p₁ p₂ c ht₁n hp₂n (hNmem _ hp₂N).2.1 ζ hζ with rfl | ⟨hn, -, a, ha, hre⟩
    · obtain ⟨h1, -, h3⟩ := hNarc _ hp₂N
      rcases hζY with h | h
      · exact h1 h
      · exact h3 h
    · have hpos : 0 < ζ.re := by rw [hre]; positivity
      rcases hζY with h | h
      · rcases mem_arc_arcOf h with h0 | ⟨b, hb, hbe⟩
        · rw [h0] at hpos; exact lt_irrefl _ hpos
        · have hgre : 0 ≤ (g₁ b).re := by
            by_contra hneg
            have := chart_re_neg hw₀re (not_le.1 hneg)
            rw [← hbe] at this
            linarith
          have := hcL b hb hgre
          rw [← hbe] at this
          linarith
      · have := hwre ζ h
        linarith
  -- the main case: `w°` inside `Γ = u ∪ v`
  set Γ := arc u ∪ arc v
  have hmemΓ : ∀ z, chart w₀ z ∈ Γ ↔ z = w₀ ∨ z ∈ range f := by
    intro z
    constructor
    · rintro (h | h)
      · rcases mem_arc_arcOf h with h0 | ⟨a, -, ha⟩
        · exact Or.inl (hchart0 _ h0)
        · exact Or.inr ⟨_, (chart_inj.1 ha).symm⟩
      · rcases mem_arc_arcOf h with h0 | ⟨a, -, ha⟩
        · exact Or.inl (hchart0 _ h0)
        · exact Or.inr ⟨_, (chart_inj.1 ha).symm⟩
    · rintro (rfl | ⟨t, rfl⟩)
      · rw [show chart w₀ w₀ = 0 from chart_eq_zero_iff.2 rfl]
        exact Or.inl zero_mem_arc
      · rcases le_total t tq with h | h
        · left
          have := chart_mem_arc (w₀ := w₀) (g := g₁) (t := tq - t) (by linarith)
          simpa [g₁] using this
        · right
          have := chart_mem_arc (w₀ := w₀) (g := g₂) (t := t - tq) (by linarith)
          simpa [g₂] using this
  have h0Γ : (0 : ℂ) ∈ Γ := Or.inl zero_mem_arc
  have hΓb : IsBounded Γ := (hu.isCompact.union hv.isCompact).isBounded
  obtain ⟨R, hR⟩ := hΓb.subset_closedBall 0
  have hfar : ∀ ζ : ℂ, R < ‖ζ‖ → ζ ∈ jordanOut Γ := by
    intro ζ hζ
    have hR0 : 0 ≤ R := by
      have := hR h0Γ
      rw [mem_closedBall, dist_self] at this
      exact this
    have hζ0 : ζ ≠ 0 := by
      intro h; rw [h, norm_zero] at hζ; linarith
    set ray := (fun s : ℝ => (s : ℂ) * ζ) '' Ici 1
    have hrpre : IsPreconnected ray :=
      isPreconnected_Ici.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn
    have hrΓ : ray ⊆ Γᶜ := by
      rintro _ ⟨s, hs, rfl⟩ hmem
      have := hR hmem
      rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [mem_Ici.1 hs])] at this
      nlinarith [mem_Ici.1 hs]
    have hrunb : ¬ IsBounded ray := by
      intro hb
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
      have hpos : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
      have h := hC _ ⟨|C| / ‖ζ‖ + 1, by
        show (1 : ℝ) ≤ _
        have : 0 ≤ |C| / ‖ζ‖ := by positivity
        linarith, rfl⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul,
        div_mul_cancel₀ _ hpos.ne', one_mul] at h
      linarith [le_abs_self C]
    exact subset_jordanOut_of_not_isBounded hrpre hrΓ hrunb ⟨1, mem_Ici.2 le_rfl, by simp⟩
  have hNΓ : N ⊆ jordanOut Γ := hNout (fun ζ h => Or.inl h)
  set Up := chart w₀ ⁻¹' jordanOut Γ ∪ {w₀}
  set Dn := chart w₀ ⁻¹' jordanIn Γ
  have hw₀Dn : w₀ ∉ Dn := fun h => h.1 (by
    rw [show chart w₀ w₀ = 0 from chart_eq_zero_iff.2 rfl]; exact h0Γ)
  have himg : ∀ {S : Set ℂ}, (0 : ℂ) ∉ S →
      chart w₀ ⁻¹' S = (fun ζ => ζ⁻¹ + w₀) '' S := by
    intro S hS
    ext z
    constructor
    · intro hz
      refine ⟨chart w₀ z, hz, ?_⟩
      show (z - w₀)⁻¹⁻¹ + w₀ = z
      rw [inv_inv, sub_add_cancel]
    · rintro ⟨ζ, hζ, rfl⟩
      show chart w₀ (ζ⁻¹ + w₀) ∈ S
      rw [chart_inv]
      exact hζ
  have h0in : (0 : ℂ) ∉ jordanIn Γ := fun h => h.1 h0Γ
  have h0out : (0 : ℂ) ∉ jordanOut Γ := fun h => h.1 h0Γ
  have hcontinv : ∀ {S : Set ℂ}, (0 : ℂ) ∉ S → ContinuousOn (fun ζ : ℂ => ζ⁻¹ + w₀) S := by
    intro S hS ζ hζ
    exact ((continuousAt_inv₀ (fun h => hS (h ▸ hζ))).add continuousAt_const).continuousWithinAt
  refine ⟨Up, Dn, ?_, ?_, ?_, ?_, ?_, ?_, ⟨H + 1, fun y hy => ?_⟩, ⟨q.im - 1, fun y hy => ?_⟩,
    ?_⟩
  · -- `Up` is open
    rw [isOpen_iff_mem_nhds]
    intro z hz
    by_cases hzw : z = w₀
    · have hRp : 0 < R + 1 := by
        have := hR h0Γ
        rw [mem_closedBall, dist_self] at this
        linarith
      apply mem_of_superset (ball_mem_nhds z (inv_pos.2 hRp))
      intro z' hz'
      by_cases hzz : z' = z
      · exact Or.inr (hzz.trans hzw)
      · left
        apply hfar
        rw [chart, norm_inv, ← hzw]
        rw [mem_ball, dist_eq_norm] at hz'
        have hpos : 0 < ‖z' - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hzz)
        rw [lt_inv_comm₀ hpos hRp] at hz'
        linarith
    · have hz' : chart w₀ z ∈ jordanOut Γ := hz.resolve_right hzw
      exact mem_of_superset ((continuousAt_chart hzw).preimage_mem_nhds
        ((WangWu.isOpen_jordanOut hJuv).mem_nhds hz')) (fun x hx => Or.inl hx)
  · -- `Dn` is open
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzw : z ≠ w₀ := fun h => hw₀Dn (h ▸ hz)
    exact (continuousAt_chart hzw).preimage_mem_nhds ((WangWu.isOpen_jordanIn hJuv).mem_nhds hz)
  · -- disjoint
    rw [Set.disjoint_left]
    rintro z (hz | hz) hzD
    · exact Set.disjoint_left.1 (WangWu.disjoint_jordanIn_jordanOut Γ) hzD hz
    · exact hw₀Dn (hz ▸ hzD)
  · -- cover
    ext z
    simp only [mem_union, mem_compl_iff]
    constructor
    · rintro ((hz | hz) | hz) hzL
      · exact hz.1 ((hmemΓ z).2 (Or.inr hzL))
      · rw [mem_singleton_iff] at hz
        obtain ⟨t, rfl⟩ := hzL
        exact hw₀L t hz
      · exact hz.1 ((hmemΓ z).2 (Or.inr hzL))
    · intro hzL
      by_cases hzw : z = w₀
      · exact Or.inl (Or.inr hzw)
      · have : chart w₀ z ∉ Γ := fun h => by
          rcases (hmemΓ z).1 h with h | h
          · exact hzw h
          · exact hzL h
        rcases mem_jordanIn_or_mem_jordanOut this with h | h
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
  · -- `Up` is preconnected
    have hV := (WangWu.isPreconnected_jordanOut hJuv).image _ (hcontinv h0out)
    rw [← himg h0out] at hV
    apply hV.subset_closure subset_union_left
    rintro z (hz | hz)
    · exact subset_closure hz
    · rw [mem_singleton_iff] at hz
      rw [hz, Metric.mem_closure_iff]
      intro ε hε
      set r : ℝ := max R (1 / ε) + 1
      have hr : 0 < r := by
        have := le_max_right R (1 / ε)
        have : 0 < 1 / ε := by positivity
        linarith
      have hζ : ((r : ℝ) : ℂ) ∈ jordanOut Γ := by
        apply hfar
        rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
        have := le_max_left R (1 / ε)
        linarith
      refine ⟨((r : ℝ) : ℂ)⁻¹ + w₀, by
        show chart w₀ (((r : ℝ) : ℂ)⁻¹ + w₀) ∈ jordanOut Γ
        rw [chart_inv]; exact hζ, ?_⟩
      rw [dist_eq_norm, sub_add_cancel_right, norm_neg, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      have h1 : 1 / ε < r := by
        have := le_max_right R (1 / ε)
        linarith
      rw [inv_lt_comm₀ hr hε]
      rwa [one_div] at h1
  · -- `Dn` is preconnected
    have hV := (WangWu.isPreconnected_jordanIn hJuv).image _ (hcontinv h0in)
    rwa [← himg h0in] at hV
  · -- far upper points
    left
    apply hNΓ
    refine ⟨(y - H)⁻¹, by
      show (0 : ℝ) < (y - H)⁻¹
      exact inv_pos.2 (by linarith), ?_⟩
    show -((((y - H)⁻¹ : ℝ) : ℂ) * Complex.I) = ((y : ℂ) * Complex.I - (H : ℂ) * Complex.I)⁻¹
    have hyH : (y : ℂ) - H ≠ 0 := by
      have : (y : ℂ) - H = ((y - H : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact_mod_cast (show y - H ≠ 0 by linarith)
    rw [← sub_mul, mul_inv, Complex.inv_I]
    push_cast
    ring
  · -- far lower points
    show chart w₀ ((y : ℂ) * Complex.I) ∈ jordanIn Γ
    have hy' : (y : ℂ) * Complex.I = g₃ (q.im - y) := by
      show (y : ℂ) * Complex.I = q - ((q.im - y : ℝ) : ℂ) * Complex.I
      apply Complex.ext <;> simp [hq0]
    rw [hy']
    exact hgood (chart_mem_arcInt (by linarith))
  · -- every point of the line is a limit of both sides
    rintro _ ⟨t, rfl⟩
    have hζΓ : chart w₀ (f t) ∈ Γ := (hmemΓ _).2 (Or.inr ⟨t, rfl⟩)
    have hne : chart w₀ (f t) ≠ 0 := fun h => hw₀L t (hchart0 _ h)
    have hcont : ContinuousAt (fun ζ : ℂ => ζ⁻¹ + w₀) (chart w₀ (f t)) :=
      (continuousAt_inv₀ hne).add continuousAt_const
    have hback : (chart w₀ (f t))⁻¹ + w₀ = f t := by rw [chart, inv_inv, sub_add_cancel]
    constructor
    · have hcl : chart w₀ (f t) ∈ closure (jordanOut Γ) := by
        rw [← (WangWu.frontier_jordanOut hJuv)] at hζΓ
        exact frontier_subset_closure hζΓ
      have := hcont.continuousWithinAt.mem_closure_image hcl
      rw [hback, ← himg h0out] at this
      exact closure_mono subset_union_left this
    · have hcl : chart w₀ (f t) ∈ closure (jordanIn Γ) := by
        rw [← (WangWu.frontier_jordanIn hJuv)] at hζΓ
        exact frontier_subset_closure hζΓ
      have := hcont.continuousWithinAt.mem_closure_image hcl
      rwa [hback, ← himg h0in] at this

/-! ### The two sides as `upSet` and `downSet` -/

theorem cc_eq_of_split {S Up Dn : Set ℂ} (hU : IsOpen Up) (hD : IsOpen Dn) (hdisj : Disjoint Up Dn)
    (hcov : Up ∪ Dn = S) (hUc : IsPreconnected Up) {z : ℂ} (hz : z ∈ Up) :
    connectedComponentIn S z = Up := by
  have hzS : z ∈ S := hcov ▸ Or.inl hz
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hD hdisj
      (hcov ▸ connectedComponentIn_subset _ _) ⟨z, mem_connectedComponentIn hzS, hz⟩
  · exact hUc.subset_connectedComponentIn hz (hcov ▸ subset_union_left)

/-- **The sides of a proper line**, with the frontier property. -/
theorem ProperLine.sides' (hf : ProperLine f) :
    IsOpen (upSet f) ∧ IsOpen (downSet f) ∧ Disjoint (upSet f) (downSet f) ∧
      upSet f ∪ downSet f = (range f)ᶜ ∧ IsPreconnected (upSet f) ∧
      IsPreconnected (downSet f) ∧ (∃ Y : ℝ, ∀ y ≥ Y, (y : ℂ) * Complex.I ∈ upSet f) ∧
      (∃ Y : ℝ, ∀ y ≤ Y, (y : ℂ) * Complex.I ∈ downSet f) ∧
      range f ⊆ closure (upSet f) ∩ closure (downSet f) := by
  obtain ⟨Up, Dn, hU, hD, hdisj, hcov, hUc, hDc, ⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩, hfr⟩ := hf.separation
  have hup : upSet f = Up := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hzy, hy⟩ := (hz.and (eventually_ge_atTop Y₁)).exists
      rwa [cc_eq_of_split hU hD hdisj hcov hUc (hY₁ y hy)] at hzy
    · intro hz
      filter_upwards [eventually_ge_atTop Y₁] with y hy
      rwa [cc_eq_of_split hU hD hdisj hcov hUc (hY₁ y hy)]
  have hdown : downSet f = Dn := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hzy, hy⟩ := (hz.and (eventually_le_atBot Y₂)).exists
      rwa [cc_eq_of_split hD hU hdisj.symm (by rw [union_comm]; exact hcov) hDc (hY₂ y hy)]
        at hzy
    · intro hz
      filter_upwards [eventually_le_atBot Y₂] with y hy
      rwa [cc_eq_of_split hD hU hdisj.symm (by rw [union_comm]; exact hcov) hDc (hY₂ y hy)]
  rw [hup, hdown]
  exact ⟨hU, hD, hdisj, hcov, hUc, hDc, ⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩, hfr⟩

/-- **The sides of a proper line.** -/
theorem ProperLine.sides (hf : ProperLine f) :
    IsOpen (upSet f) ∧ IsOpen (downSet f) ∧ Disjoint (upSet f) (downSet f) ∧
      upSet f ∪ downSet f = (range f)ᶜ ∧ IsPreconnected (upSet f) ∧
      IsPreconnected (downSet f) ∧ (∃ Y : ℝ, ∀ y ≥ Y, (y : ℂ) * Complex.I ∈ upSet f) ∧
      (∃ Y : ℝ, ∀ y ≤ Y, (y : ℂ) * Complex.I ∈ downSet f) := by
  obtain ⟨a, b, c, d, e, g, i, j, -⟩ := hf.sides'
  exact ⟨a, b, c, d, e, g, i, j⟩

/-- Every point of a proper line is a limit of both sides. -/
theorem ProperLine.subset_closure_sides (hf : ProperLine f) :
    range f ⊆ closure (upSet f) ∩ closure (downSet f) :=
  hf.sides'.2.2.2.2.2.2.2.2

/-- A horizontal segment at a height above the line in its real range lies on one side. -/
theorem ProperLine.segment_side (hf : ProperLine f) {x h H : ℝ}
    (hH : ∀ t, (f t).re ∈ Icc (min x 0) (max x 0) → |(f t).im| < H) (hh : H ≤ |h|) :
    segment ℝ ((x : ℂ) + (h : ℂ) * Complex.I) ((h : ℂ) * Complex.I) ⊆ (range f)ᶜ := by
  intro ζ hζ hζL
  obtain ⟨t, rfl⟩ := hζL
  obtain ⟨a, b, ha, hb, hab, he⟩ := hζ
  have hre : (f t).re = a * x := by rw [← he]; simp
  have him : (f t).im = h := by
    rw [← he]
    simp
    rw [← add_mul, hab, one_mul]
  have hmem : (f t).re ∈ Icc (min x 0) (max x 0) := by
    rw [hre]
    have ha1 : a ≤ 1 := by linarith
    constructor
    · rcases le_total x 0 with hx | hx
      · rw [min_eq_left hx]; nlinarith
      · rw [min_eq_right hx]; positivity
    · rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx]; nlinarith
      · rw [max_eq_left hx]; nlinarith
  have := hH t hmem
  rw [him] at this
  linarith

/-- A point whose upward vertical ray misses the line is on the upper side. -/
theorem ProperLine.mem_upSet_of_ray (hf : ProperLine f) {z : ℂ}
    (hray : ∀ t : ℝ, 0 ≤ t → z + (t : ℂ) * Complex.I ∉ range f) : z ∈ upSet f := by
  obtain ⟨hU, hD, hdisj, hcov, -, -, ⟨Y, hY⟩, -⟩ := hf.sides
  obtain ⟨H, hH⟩ := hf.exists_im_bound (min z.re 0) (max z.re 0)
  set h := max (max Y H) (max z.im 0) + 1
  have hh1 : Y ≤ h := by have := le_max_left Y H; have := le_max_left (max Y H) (max z.im 0); linarith
  have hh2 : H ≤ |h| := by
    have := le_max_right Y H; have := le_max_left (max Y H) (max z.im 0)
    have := le_max_right z.im 0; have := le_max_right (max Y H) (max z.im 0)
    rw [abs_of_pos (by linarith)]; linarith
  have hh3 : z.im ≤ h := by
    have := le_max_left z.im 0; have := le_max_right (max Y H) (max z.im 0); linarith
  have hseg := hf.segment_side hH hh2
  rw [← hcov] at hseg
  have hsegU : segment ℝ ((z.re : ℂ) + (h : ℂ) * Complex.I) ((h : ℂ) * Complex.I) ⊆ upSet f := by
    rcases (convex_segment _ _).isPreconnected.subset_or_subset hU hD hdisj hseg with hs | hs
    · exact hs
    · exact absurd (hs (right_mem_segment _ _ _))
        (Set.disjoint_left.1 hdisj (hY h hh1))
  set ray := (fun t : ℝ => z + (t : ℂ) * Complex.I) '' Ici 0
  have hray' : ray ⊆ upSet f ∪ downSet f := by
    rw [hcov]
    rintro _ ⟨t, ht, rfl⟩
    exact hray t ht
  have hpt : z + ((h - z.im : ℝ) : ℂ) * Complex.I = (z.re : ℂ) + (h : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rcases (isPreconnected_Ici.image _ (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn).subset_or_subset hU hD hdisj
      hray' with hs | hs
  · simpa using hs ⟨0, mem_Ici.2 le_rfl, rfl⟩
  · exfalso
    have h1 : z + ((h - z.im : ℝ) : ℂ) * Complex.I ∈ downSet f :=
      hs ⟨h - z.im, mem_Ici.2 (by linarith), rfl⟩
    rw [hpt] at h1
    exact Set.disjoint_left.1 hdisj (hsegU (left_mem_segment _ _ _)) h1

/-- A point whose downward vertical ray misses the line is on the lower side. -/
theorem ProperLine.mem_downSet_of_ray (hf : ProperLine f) {z : ℂ}
    (hray : ∀ t : ℝ, 0 ≤ t → z - (t : ℂ) * Complex.I ∉ range f) : z ∈ downSet f := by
  obtain ⟨hU, hD, hdisj, hcov, -, -, -, ⟨Y, hY⟩⟩ := hf.sides
  obtain ⟨H, hH⟩ := hf.exists_im_bound (min z.re 0) (max z.re 0)
  set h := min (min Y (-H)) (min z.im 0) - 1
  have hh1 : h ≤ Y := by
    have := min_le_left Y (-H); have := min_le_left (min Y (-H)) (min z.im 0); linarith
  have hh2 : H ≤ |h| := by
    have := min_le_right Y (-H); have := min_le_left (min Y (-H)) (min z.im 0)
    have := min_le_right z.im 0; have := min_le_right (min Y (-H)) (min z.im 0)
    rw [abs_of_neg (by linarith)]; linarith
  have hh3 : h ≤ z.im := by
    have := min_le_left z.im 0; have := min_le_right (min Y (-H)) (min z.im 0); linarith
  have hseg := hf.segment_side hH hh2
  rw [← hcov] at hseg
  have hsegD : segment ℝ ((z.re : ℂ) + (h : ℂ) * Complex.I) ((h : ℂ) * Complex.I) ⊆
      downSet f := by
    rcases (convex_segment _ _).isPreconnected.subset_or_subset hU hD hdisj hseg with hs | hs
    · exact absurd (hs (right_mem_segment _ _ _))
        (Set.disjoint_right.1 hdisj (hY h hh1))
    · exact hs
  set ray := (fun t : ℝ => z - (t : ℂ) * Complex.I) '' Ici 0
  have hray' : ray ⊆ upSet f ∪ downSet f := by
    rw [hcov]
    rintro _ ⟨t, ht, rfl⟩
    exact hray t ht
  have hpt : z - ((z.im - h : ℝ) : ℂ) * Complex.I = (z.re : ℂ) + (h : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rcases (isPreconnected_Ici.image _ (continuous_const.sub
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn).subset_or_subset hU hD hdisj
      hray' with hs | hs
  · exfalso
    have h1 : z - ((z.im - h : ℝ) : ℂ) * Complex.I ∈ upSet f :=
      hs ⟨z.im - h, mem_Ici.2 (by linarith), rfl⟩
    rw [hpt] at h1
    exact Set.disjoint_left.1 hdisj h1 (hsegD (left_mem_segment _ _ _))
  · simpa using hs ⟨0, mem_Ici.2 le_rfl, rfl⟩

/-! ### Betweenness -/

/-- **Betweenness from one-sidedness.** For deck translates `F i = F 0 + c i·i` of a proper line,
a nonempty set lying, for each `i`, in the closure of one side of `F i` lies between some
consecutive translates. -/
theorem exists_between {F : ℤ → ℝ → ℂ} (hF : ∀ i, ProperLine (F i)) {c : ℝ} (hc : 0 < c)
    (htr : ∀ i t, F i t = F 0 t + ((c * i : ℝ) : ℂ) * Complex.I) {B : Set ℂ} (hB : B.Nonempty)
    (hside : ∀ i, B ⊆ closure (upSet (F i)) ∨ B ⊆ closure (downSet (F i))) :
    ∃ i, B ⊆ closure (upSet (F i)) ∩ closure (downSet (F (i + 1))) := by
  classical
  obtain ⟨z₀, hz₀⟩ := hB
  obtain ⟨H, hH⟩ := (hF 0).exists_im_bound z₀.re z₀.re
  have hre : ∀ i t, (F i t).re = (F 0 t).re := fun i t => by rw [htr]; simp
  have him : ∀ i t, (F i t).im = (F 0 t).im + c * i := fun i t => by rw [htr]; simp
  have key_up : ∀ i : ℤ, c * i + H ≤ z₀.im → z₀ ∈ upSet (F i) := by
    intro i hi
    apply (hF i).mem_upSet_of_ray
    rintro t ht ⟨s, hs⟩
    have h1 : (F 0 s).re = z₀.re := by rw [← hre i s, hs]; simp
    have h2 := hH s (by simp [h1])
    have h3 : (F i s).im = z₀.im + t := by rw [hs]; simp
    rw [him] at h3
    have := lt_of_abs_lt h2
    linarith
  have key_down : ∀ i : ℤ, z₀.im ≤ c * i - H → z₀ ∈ downSet (F i) := by
    intro i hi
    apply (hF i).mem_downSet_of_ray
    rintro t ht ⟨s, hs⟩
    have h1 : (F 0 s).re = z₀.re := by rw [← hre i s, hs]; simp
    have h2 := hH s (by simp [h1])
    have h3 : (F i s).im = z₀.im - t := by rw [hs]; simp
    rw [him] at h3
    have := neg_lt_of_abs_lt h2
    linarith
  have notcl_down : ∀ i, z₀ ∈ upSet (F i) → z₀ ∉ closure (downSet (F i)) := by
    intro i h
    obtain ⟨hU, -, hdisj, -⟩ := (hF i).sides
    exact Set.disjoint_left.1 (hdisj.closure_right hU) h
  have notcl_up : ∀ i, z₀ ∈ downSet (F i) → z₀ ∉ closure (upSet (F i)) := by
    intro i h
    obtain ⟨-, hD, hdisj, -⟩ := (hF i).sides
    exact Set.disjoint_left.1 (hdisj.symm.closure_right hD) h
  set S := fun i : ℤ => B ⊆ closure (upSet (F i))
  set iL : ℤ := ⌊(z₀.im - H) / c⌋
  set iH : ℤ := ⌈(z₀.im + H) / c⌉
  have hiL : S iL := by
    have h1 : c * (iL : ℝ) + H ≤ z₀.im := by
      have := Int.floor_le ((z₀.im - H) / c)
      have h2 : c * (iL : ℝ) ≤ c * ((z₀.im - H) / c) := mul_le_mul_of_nonneg_left this hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at h2
      linarith
    rcases hside iL with h | h
    · exact h
    · exact absurd (h hz₀) (notcl_down iL (key_up iL h1))
  have hbdd : ∀ i, S i → i ≤ iH := by
    intro i hi
    by_contra hlt
    push Not at hlt
    have h1 : z₀.im ≤ c * (i : ℝ) - H := by
      have := Int.le_ceil ((z₀.im + H) / c)
      have h2 : (iH : ℝ) ≤ i := by exact_mod_cast hlt.le
      have h3 : (z₀.im + H) / c ≤ i := this.trans h2
      rw [div_le_iff₀ hc] at h3
      linarith
    exact notcl_up i (key_down i h1) (hi hz₀)
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd ⟨iH, hbdd⟩ ⟨iL, hiL⟩
  have hnext : ¬ S (i + 1) := fun h => by
    have := hmax _ h
    omega
  have hdown : B ⊆ closure (downSet (F (i + 1))) := (hside (i + 1)).resolve_left hnext
  exact ⟨i, fun z hz => ⟨hi hz, hdown hz⟩⟩

end IGBlueprint.Lib.N29_1
