import IGBlueprint.Lib.N6_4CapCover
import IGBlueprint.Lib.N1_1Curve

/-! Node 6.4, windows off a rectangle over the left ray, shrinking a matched
chart to such a window, and absolute continuity of an image law from a
sequence of joinings that agree on events covering the source law. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib

/-- **Image laws from joinings.** The map need only be a.e. measurable. -/
theorem map_ac_of_joinings {α β X Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace X] [MeasurableSpace Ω] {μ : Measure α} {ν : Measure β}
    (J : ℕ → Measure Ω) {U : Ω → α} {V : Ω → β} (hU : Measurable U) (hV : Measurable V)
    (hJ₁ : ∀ n, (J n).map U = μ) (hJ₂ : ∀ n, (J n).map V ≪ ν)
    {f : α → X} {g : β → X} (hf : AEMeasurable f μ) (hg : Measurable g)
    (A : ℕ → Set α) (hA : ∀ n, MeasurableSet (A n)) (hcov : ∀ᵐ x ∂μ, ∃ n, x ∈ A n)
    (hagree : ∀ n, ∀ᵐ ω ∂J n, U ω ∈ A n → f (U ω) = g (V ω)) :
    μ.map f ≪ ν.map g := by
  obtain ⟨f', hf', hff'⟩ := hf
  intro s hs
  rw [Measure.map_congr hff']
  set t := toMeasurable (ν.map g) s with htdef
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have hts : (ν.map g) t = 0 := by rw [htdef, measure_toMeasurable]; exact hs
  refine measure_mono_null (subset_toMeasurable (ν.map g) s) ?_
  rw [Measure.map_apply hf' ht]
  have hgt : ν (g ⁻¹' t) = 0 := by rwa [Measure.map_apply hg ht] at hts
  have hpiece : ∀ n, μ (f' ⁻¹' t ∩ A n) = 0 := by
    intro n
    rw [← hJ₁ n, Measure.map_apply hU ((hf' ht).inter (hA n))]
    have hV0 : J n (V ⁻¹' (g ⁻¹' t)) = 0 := by
      rw [← Measure.map_apply hV (hg ht)]
      exact hJ₂ n hgt
    have hff : ∀ᵐ ω ∂J n, f (U ω) = f' (U ω) := by
      have h := hff'
      rw [← hJ₁ n] at h
      exact ae_of_ae_map (p := fun y => f y = f' y) hU.aemeasurable h
    have hnot := measure_eq_zero_iff_ae_notMem.1 hV0
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hagree n, hff, hnot] with ω h1 h2 h3 hω
    apply h3
    show g (V ω) ∈ t
    rw [← h1 hω.2, h2]
    exact hω.1
  refine measure_mono_null (t := (⋃ n, f' ⁻¹' t ∩ A n) ∪ {x | ¬∃ n, x ∈ A n}) ?_
    (measure_union_null (measure_iUnion_null hpiece) (ae_iff.1 hcov))
  intro x hx
  by_cases h : ∃ n, x ∈ A n
  · obtain ⟨n, hn⟩ := h
    exact Or.inl (mem_iUnion.2 ⟨n, hx, hn⟩)
  · exact Or.inr h

/-! ### Windows off a rectangle -/

/-- The upper half-plane off a closed rectangle. -/
def offWin (p q h : ℝ) : Window :=
  ⟨QuantumZipper.H ∩ (rect p q h)ᶜ, N4_5.isOpen_QH.inter (isCompact_rect p q h).isClosed.isOpen_compl⟩

variable {p q h : ℝ}

theorem mem_offWin {z : ℂ} : z ∈ points (offWin p q h) ↔ z ∈ QuantumZipper.H ∧ z ∉ rect p q h :=
  Iff.rfl

def openRect (p q h : ℝ) : Set ℂ := {z : ℂ | z.re ∈ Ioo p q ∧ z.im ∈ Ioo (-h) h}

theorem isOpen_openRect : IsOpen (openRect p q h) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem not_mem_openRect_of_closure {z : ℂ} (hz : z ∈ closure (points (offWin p q h))) :
    z ∉ openRect p q h := by
  have hd : Disjoint (openRect p q h) (points (offWin p q h)) :=
    Set.disjoint_left.2 fun _ hz' hw => hw.2 ⟨Ioo_subset_Icc_self hz'.1, Ioo_subset_Icc_self hz'.2⟩
  exact fun h' => Set.disjoint_left.1 (hd.closure_right isOpen_openRect) h' hz

theorem offWin_anti {p' q' h' : ℝ} (hp : p' ≤ p) (hq : q ≤ q') (hh : h ≤ h') :
    points (offWin p' q' h') ⊆ points (offWin p q h) := fun _ hz =>
  ⟨hz.1, fun hr => hz.2 ⟨⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩,
    ⟨by linarith [hr.2.1], by linarith [hr.2.2]⟩⟩⟩

theorem closure_offWin_sub {p' q' h' : ℝ} (hp : p < p') (hq : q' < q) (hh : h' < h) :
    closure (points (offWin p q h)) ∩ QuantumZipper.H ⊆ points (offWin p' q' h') := by
  rintro z ⟨hz, hzH⟩
  refine ⟨hzH, fun hr => not_mem_openRect_of_closure hz ⟨⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩,
    ⟨by linarith [hr.2.1], by linarith [hr.2.2]⟩⟩⟩

theorem real_of_closure (hh : 0 < h) {x : ℝ} (hx : (x : ℂ) ∈ closure (points (offWin p q h))) :
    x ≤ p ∨ q ≤ x := by
  by_contra hc
  push Not at hc
  refine not_mem_openRect_of_closure hx ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Complex.ofReal_re]; exact hc.1
  · rw [Complex.ofReal_re]; exact hc.2
  · rw [Complex.ofReal_im]; linarith
  · rw [Complex.ofReal_im]; exact hh

theorem isConnected_offWin (hh : 0 < h) : IsConnected (points (offWin p q h)) := by
  set T : Set ℂ := {z | h < z.im} with hT
  set L : Set ℂ := {z | (0 : ℝ) < z.im} ∩ {z | z.re < p} with hL
  set R : Set ℂ := {z | (0 : ℝ) < z.im} ∩ {z | q < z.re} with hR
  have he : points (offWin p q h) = (T ∪ L) ∪ R := by
    ext z
    constructor
    · rintro ⟨hz, hr⟩
      have hz' : 0 < z.im := hz
      by_cases h1 : h < z.im
      · exact Or.inl (Or.inl h1)
      by_cases h2 : z.re < p
      · exact Or.inl (Or.inr ⟨hz', h2⟩)
      by_cases h3 : q < z.re
      · exact Or.inr ⟨hz', h3⟩
      push Not at h1 h2 h3
      exact absurd (show z ∈ rect p q h from ⟨⟨h2, h3⟩, ⟨by linarith, h1⟩⟩) hr
    · rintro ((h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨show (0 : ℝ) < z.im by have : h < z.im := h1; linarith,
          fun hr => by have : h < z.im := h1; linarith [hr.2.2]⟩
      · exact ⟨h1, fun hr => by have : z.re < p := h2; linarith [hr.1.1]⟩
      · exact ⟨h1, fun hr => by have : q < z.re := h2; linarith [hr.1.2]⟩
  have cT : Convex ℝ T := convex_halfSpace_gt Complex.imLm.isLinear h
  have cL : Convex ℝ L :=
    (convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_halfSpace_lt Complex.reLm.isLinear p)
  have cR : Convex ℝ R :=
    (convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_halfSpace_gt Complex.reLm.isLinear q)
  have hTL : IsPreconnected (T ∪ L) :=
    IsPreconnected.union (⟨p - 1, h + 1⟩ : ℂ) (show h < h + 1 by linarith)
      ⟨show (0 : ℝ) < h + 1 by linarith, show p - 1 < p by linarith⟩ cT.isPreconnected cL.isPreconnected
  have hTLR : IsPreconnected ((T ∪ L) ∪ R) :=
    IsPreconnected.union (⟨q + 1, h + 1⟩ : ℂ) (Or.inl (show h < h + 1 by linarith))
      ⟨show (0 : ℝ) < h + 1 by linarith, show q < q + 1 by linarith⟩ hTL cR.isPreconnected
  rw [he]
  exact ⟨⟨⟨0, h + 1⟩, Or.inl (Or.inl (show h < h + 1 by linarith))⟩, hTLR⟩

theorem dist_offWin {j : ℝ} (hpj : p < j) (hjq : j < q) :
    ∀ ζ ∈ points (offWin p q h), min (min (j - p) (q - j)) h ≤ ‖ζ - j‖ := by
  intro ζ ⟨hζ, hr⟩
  have h1 := Complex.abs_re_le_norm (ζ - j)
  have h2 := Complex.abs_im_le_norm (ζ - j)
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
  have m1 : min (min (j - p) (q - j)) h ≤ j - p := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min (j - p) (q - j)) h ≤ q - j := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min (j - p) (q - j)) h ≤ h := min_le_right _ _
  by_cases c1 : ζ.re < p
  · have := neg_abs_le (ζ.re - j)
    linarith
  by_cases c2 : q < ζ.re
  · have := le_abs_self (ζ.re - j)
    linarith
  by_cases c3 : h < ζ.im
  · have := le_abs_self ζ.im
    linarith
  push Not at c1 c2 c3
  have hz' : 0 < ζ.im := hζ
  exact absurd (show ζ ∈ rect p q h from ⟨⟨c1, c2⟩, ⟨by linarith, c3⟩⟩) hr

theorem near_zero_offWin (hq : q < 0) :
    ∀ ζ ∈ QuantumZipper.H, ‖ζ‖ < -q → ζ ∈ points (offWin p q h) := fun ζ hζ hn =>
  ⟨hζ, fun hr => by
    have := Complex.abs_re_le_norm ζ
    have := neg_abs_le ζ.re
    linarith [hr.1.2]⟩

theorem far_offWin : ∀ ζ ∈ QuantumZipper.H, |p| + |q| + |h| < ‖ζ‖ → ζ ∈ points (offWin p q h) :=
  fun ζ hζ hn => ⟨hζ, fun hr => by
    have h1 := Complex.norm_le_abs_re_add_abs_im ζ
    have h2 : |ζ.re| ≤ max |p| |q| := abs_le_max_abs_abs hr.1.1 hr.1.2
    have h3 : |ζ.im| ≤ |h| := (abs_le.2 hr.2).trans (le_abs_self h)
    have h4 : max |p| |q| ≤ |p| + |q| := max_le (by linarith [abs_nonneg q]) (by linarith [abs_nonneg p])
    linarith⟩

theorem collar_offWin :
    ∀ x ∈ {x : ℝ | x ∉ Icc p q}, ∃ ε > 0, ∀ z : ℂ, ‖z - x‖ < ε → 0 < z.im → z ∈ points (offWin p q h) := by
  intro x hx
  have hx' : x < p ∨ q < x := by
    by_contra hc
    push Not at hc
    exact hx hc
  have hre : ∀ z : ℂ, |z.re - x| ≤ ‖z - x‖ := fun z => by
    have := Complex.abs_re_le_norm (z - x)
    rwa [Complex.sub_re, Complex.ofReal_re] at this
  rcases hx' with hx' | hx'
  · refine ⟨p - x, by linarith, fun z hz hzi => ⟨hzi, fun hr => ?_⟩⟩
    have := le_abs_self (z.re - x)
    linarith [hre z, hr.1.1]
  · refine ⟨x - q, by linarith, fun z hz hzi => ⟨hzi, fun hr => ?_⟩⟩
    have := neg_abs_le (z.re - x)
    linarith [hre z, hr.1.2]

theorem real_near_offWin {x p' q' h' : ℝ} (hx : x ≤ p ∨ q ≤ x) (hp : p < p') (hq : q' < q) :
    ∃ r > 0, ∀ ζ ∈ QuantumZipper.H, ‖ζ - x‖ < r → ζ ∈ points (offWin p' q' h') := by
  have hre : ∀ z : ℂ, |z.re - x| ≤ ‖z - x‖ := fun z => by
    have := Complex.abs_re_le_norm (z - x)
    rwa [Complex.sub_re, Complex.ofReal_re] at this
  refine ⟨min (p' - p) (q - q'), lt_min (by linarith) (by linarith), fun ζ hζ hn => ⟨hζ, fun hr => ?_⟩⟩
  have m1 := min_le_left (p' - p) (q - q')
  have m2 := min_le_right (p' - p) (q - q')
  rcases hx with hx | hx
  · have := le_abs_self (ζ.re - x)
    linarith [hre ζ, hr.1.1]
  · have := neg_abs_le (ζ.re - x)
    linarith [hre ζ, hr.1.2]

/-! ### Shrinking a matched chart -/

/-- A matched chart restricted to a smaller window and a smaller real set. -/
def shrinkChart {v w : Word} (M : MatchChart v w) (W' : Window) (I' : Set ℝ)
    (hW : points W' ⊆ points M.W) (hI : I' ⊆ M.I) (hIo : IsOpen I')
    (hcol : ∀ x ∈ I', ∃ ε > 0, ∀ z : ℂ, ‖z - x‖ < ε → 0 < z.im → z ∈ points W') :
    MatchChart v w where
  Φ := M.Φ
  f := M.f
  a := M.a
  W := W'
  I := I'
  W_sub := hW.trans M.W_sub
  I_open := hIo
  collar := hcol
  Φ_pt := fun z hz => M.Φ_pt z (union_subset_union hW (image_mono hI) hz)
  cont := M.cont.mono (union_subset_union hW (image_mono hI))
  inj := M.inj.mono (union_subset_union hW (image_mono hI))
  diff := M.diff.mono hW
  maps := M.maps.mono_left hW
  real := fun x hx => M.real x (hI hx)
  mono := M.mono.mono hI
  lift := ⟨M.lift.1.mono hW, fun z hz => M.lift.2 z (hW hz)⟩
  arg_lim := fun x hx => (M.arg_lim x (hI hx)).mono_left (nhdsWithin_mono _ hW)
  side := fun x hx => M.side x (hI hx)
  marks := fun x hx => M.marks x (hI hx)
  cum := fun x hx => M.cum x (hI hx)

/-- A matched chart fixing the pole is injective on its window, real set and pole. -/
theorem injOn_chart {v w : Word} (M : MatchChart v w) (hΦp : M.Φ pole = pole) :
    InjOn M.Φ ((fun z : ℂ => pt z) '' (points M.W ∪ Complex.ofReal '' M.I) ∪ {pole}) := by
  rintro y1 hy1 y2 hy2 he
  rcases hy1 with ⟨z1, hz1, rfl⟩ | rfl <;> rcases hy2 with ⟨z2, hz2, rfl⟩ | rfl
  · rw [M.Φ_pt z1 hz1, M.Φ_pt z2 hz2] at he
    rw [M.inj hz1 hz2 (OnePoint.coe_injective he)]
  · rw [M.Φ_pt z1 hz1, hΦp] at he
    exact absurd he (OnePoint.coe_ne_infty _)
  · rw [M.Φ_pt z2 hz2, hΦp] at he
    exact absurd he.symm (OnePoint.coe_ne_infty _)
  · rfl

end IGBlueprint.Lib.N6_4
