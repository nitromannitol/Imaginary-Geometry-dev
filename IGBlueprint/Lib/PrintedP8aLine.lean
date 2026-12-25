/-
Copyright (c) 2026 InteractingSLE contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteractingSLE.Spec.Restart.RetEndLimit
import InteractingSLE.Spec.Sec4.Prob41Avoid
import InteractingSLE.Spec.Supplement.S9BTransfer
import InteractingSLE.Foundations.Topology.ThetaCurve
import InteractingSLE.Frozen.Spec.AgreeAsCurvesAfter

/-!
# Two lines of the half plane which do not cross

The deterministic facts about two traces in the closed upper half plane which give the exceptional-set
statement for the components of the complement of the two traces.

A *good line* is a simple trace from a real point, ending at `∞` or on the real line, which never
returns to a region it has cut off. For two good lines which are ordered, or which merge, the trace of
one misses one of the two sides of the other (`Misses`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Complex Bornology
open scoped NNReal ENNReal
open QuantumZipper (H)
open InteractingSLE InteractingSLE.Supp9B
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.PrintedIV.P8a

/-- A simple trace from the real point `x`, with lifetime `ζ`, which never returns to the filling of
its past. -/
structure GoodLine (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (x : ℝ) : Prop where
  pos : 0 < ζ
  zero : η 0 = x
  cont : ContinuousOn η {t | (t : ℝ≥0∞) ≤ ζ}
  inj : InjOn η {t | (t : ℝ≥0∞) ≤ ζ}
  fresh : ∀ t₁ t₂ : ℝ≥0, t₁ < t₂ → (t₂ : ℝ≥0∞) ≤ ζ →
    ∃ s ∈ Ioc t₁ t₂, η s ∈ H \ fillH (η '' Icc 0 t₁)
  trans : ζ = ⊤ → Tendsto (fun t => ‖η t‖) atTop atTop
  endReal : ∀ T : ℝ≥0, (T : ℝ≥0∞) = ζ → (η T).im = 0

/-- The trace of a line. -/
def trace (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) : Set ℂ := η '' {t | (t : ℝ≥0∞) ≤ ζ}

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const continuous_im

theorem le_life {ζ : ℝ≥0∞} {s t : ℝ≥0} (hst : s ≤ t) (ht : (t : ℝ≥0∞) ≤ ζ) : (s : ℝ≥0∞) ≤ ζ :=
  (ENNReal.coe_le_coe.2 hst).trans ht

section Line

variable {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x : ℝ}

theorem GoodLine.Icc_subset {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ ζ) : Icc 0 t ⊆ {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ζ} :=
  fun _ hs => le_life hs.2 ht

theorem GoodLine.compact_Icc (hη : GoodLine η ζ x) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ ζ) :
    IsCompact (η '' Icc 0 t) :=
  isCompact_Icc.image_of_continuousOn (hη.cont.mono (GoodLine.Icc_subset ht))

theorem GoodLine.continuous_top (hη : GoodLine η ζ x) (h : ζ = ⊤) : Continuous η := by
  rw [← continuousOn_univ]
  exact hη.cont.mono fun t _ => by simp [h]

theorem GoodLine.eq_Icc {T : ℝ≥0} (h : (T : ℝ≥0∞) = ζ) : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ} = Icc 0 T := by
  ext t
  simp [← h]

theorem GoodLine.isClosed_trace (hη : GoodLine η ζ x) : IsClosed (trace η ζ) := by
  by_cases h : ζ = ⊤
  · have hc := hη.continuous_top h
    have hu : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ} = univ := by ext; simp [h]
    rw [trace, hu]
    refine isClosed_image_of_isCompact_norm_le hc (fun R => ?_) isClosed_univ
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((hη.trans h).eventually_gt_atTop R)
    refine (isCompact_Icc (a := 0) (b := T)).of_isClosed_subset
      (isClosed_le (continuous_norm.comp hc) continuous_const) fun t ht => ⟨zero_le, ?_⟩
    by_contra hc'
    exact absurd (hT t (le_of_not_ge hc')) (not_lt.2 ht)
  · obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 h
    have hT' : (T : ℝ≥0∞) = ζ := hT
    rw [trace, GoodLine.eq_Icc hT']
    exact (hη.compact_Icc hT'.le).isClosed

/-- Every neighbourhood of a point of the trace is visited during a whole time interval. -/
theorem GoodLine.exists_Ioc (hη : GoodLine η ζ x) {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ ζ) {V : Set ℂ}
    (hV : V ∈ 𝓝 (η s)) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ a b : ℝ≥0, a < b ∧ (b : ℝ≥0∞) ≤ ζ ∧ s - δ ≤ a ∧ b ≤ s + δ ∧ ∀ u ∈ Ioc a b, η u ∈ V := by
  have h1 : η ⁻¹' V ∈ 𝓝[{t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ}] s := hη.cont s hs hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set d : ℝ≥0 := min δ (Real.toNNReal (ε / 2)) with hd
  have hd0 : 0 < d := lt_min hδ (Real.toNNReal_pos.2 (by positivity))
  have hdε : (d : ℝ) ≤ ε / 2 := by
    have : d ≤ Real.toNNReal (ε / 2) := min_le_right _ _
    calc (d : ℝ) ≤ Real.toNNReal (ε / 2) := by exact_mod_cast this
      _ = ε / 2 := Real.coe_toNNReal _ (by positivity)
  have hdδ : d ≤ δ := min_le_left _ _
  have key : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ ζ → s - d ≤ u → u ≤ s + d → η u ∈ V := by
    intro u hu h1 h2
    refine hball ⟨?_, hu⟩
    rw [mem_ball, NNReal.dist_eq, abs_lt]
    have h1' : (s : ℝ) - d ≤ u := by
      have : s ≤ u + d := tsub_le_iff_right.1 h1
      have : (s : ℝ) ≤ u + d := by exact_mod_cast this
      linarith
    have h2' : (u : ℝ) ≤ s + d := by exact_mod_cast h2
    constructor <;> linarith
  rcases eq_or_ne s 0 with rfl | hs0
  · -- at the start, look to the right
    obtain ⟨b, hb0, hbd, hbζ⟩ : ∃ b : ℝ≥0, 0 < b ∧ b ≤ d ∧ (b : ℝ≥0∞) ≤ ζ := by
      rcases le_total (d : ℝ≥0∞) ζ with h | h
      · exact ⟨d, hd0, le_rfl, h⟩
      · obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top ENNReal.coe_ne_top h)
        have hT' : (T : ℝ≥0∞) = ζ := hT
        refine ⟨T, ?_, ?_, hT'.le⟩
        · have := hη.pos; rw [← hT'] at this; exact_mod_cast this
        · rw [← hT'] at h; exact_mod_cast h
    refine ⟨0, b, hb0, hbζ, by simp, by simpa using hbd.trans hdδ, fun u hu => ?_⟩
    refine key u (le_life hu.2 hbζ) (by simp) ?_
    simpa using hu.2.trans hbd
  · have hspos : 0 < s := pos_iff_ne_zero.2 hs0
    refine ⟨s - d, s, tsub_lt_self hspos hd0, hs, tsub_le_tsub_left hdδ _, le_self_add, fun u hu => ?_⟩
    exact key u (le_life hu.2 hs) hu.1.le (hu.2.trans le_self_add)

/-- Every neighbourhood of a point of the trace is visited in the open half plane. -/
theorem GoodLine.exists_mem_H (hη : GoodLine η ζ x) {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ ζ) {V : Set ℂ}
    (hV : V ∈ 𝓝 (η s)) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ u : ℝ≥0, (u : ℝ≥0∞) ≤ ζ ∧ s - δ ≤ u ∧ u ≤ s + δ ∧ η u ∈ V ∧ η u ∈ H := by
  obtain ⟨a, b, hab, hbζ, ha, hb, hV'⟩ := hη.exists_Ioc hs hV hδ
  obtain ⟨u, hu, huH⟩ := hη.fresh a b hab hbζ
  exact ⟨u, le_life hu.2 hbζ, ha.trans hu.1.le, hu.2.trans hb, hV' u hu, huH.1⟩

theorem GoodLine.im_nonneg (hη : GoodLine η ζ x) {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ ζ) : 0 ≤ (η s).im := by
  by_contra h
  rw [not_le] at h
  obtain ⟨u, -, -, -, huV, huH⟩ := hη.exists_mem_H hs
    ((isOpen_lt continuous_im continuous_const).mem_nhds (show (η s).im < 0 from h)) one_pos
  exact lt_asymm (show (η u).im < 0 from huV) huH

theorem GoodLine.trace_subset_im (hη : GoodLine η ζ x) : trace η ζ ⊆ {z | 0 ≤ z.im} := by
  rintro _ ⟨s, hs, rfl⟩
  exact hη.im_nonneg hs

theorem GoodLine.ofReal_mem_trace (hη : GoodLine η ζ x) : (x : ℂ) ∈ trace η ζ :=
  ⟨0, by simp, hη.zero⟩

/-- A line which lasts for ever leaves every ball in the open half plane. -/
theorem GoodLine.exists_far (hη : GoodLine η ζ x) (h : ζ = ⊤) (R : ℝ) :
    ∃ u : ℝ≥0, η u ∈ H ∧ R < ‖η u‖ := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hη.trans h).eventually_gt_atTop R)
  obtain ⟨u, hu, huH⟩ := hη.fresh T (T + 1) (lt_add_one T) (by simp [h])
  exact ⟨u, huH.1, hT u hu.1.le⟩

/-! ## Cutting off a region -/

theorem jordanIn_subset_fillH {J A : Set ℂ} (hJ : IsJordanCurve J) (hJH : jordanIn J ⊆ H)
    (hA : J ∩ H ⊆ A) : jordanIn J ⊆ fillH A := by
  intro z hz
  refine ⟨hJH hz, ?_⟩
  by_cases hzA : z ∈ closure A
  · exact Or.inl hzA
  refine Or.inr ((WangWu.isBounded_jordanIn hJ).subset ?_)
  have hsub : connectedComponentIn (H \ closure A) z ⊆ Jᶜ := by
    intro w hw hwJ
    have h := connectedComponentIn_subset _ _ hw
    exact h.2 (subset_closure (hA ⟨hwJ, h.1⟩))
  rcases Foundations.ThetaCurve.subset_jordanIn_or_subset_jordanOut hJ
    isPreconnected_connectedComponentIn hsub with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn ⟨hJH hz, hzA⟩))
      ((WangWu.disjoint_jordanIn_jordanOut J).notMem_of_mem_left hz)

/-- A line never enters a region which its past has cut off. -/
theorem GoodLine.notMem_of_cut (hη : GoodLine η ζ x) {J : Set ℂ} (hJ : IsJordanCurve J)
    (hJH : jordanIn J ⊆ H) {t s : ℝ≥0} (hJt : J ∩ H ⊆ η '' Icc 0 t) (ht : η t ∉ jordanIn J)
    (hts : t ≤ s) (hs : (s : ℝ≥0∞) ≤ ζ) : η s ∉ jordanIn J := by
  intro hsD
  set C : Set ℝ≥0 := Icc t s ∩ η ⁻¹' (jordanIn J)ᶜ with hC
  have hCcl : IsClosed C :=
    (hη.cont.mono fun u hu => le_life hu.2 hs).preimage_isClosed_of_isClosed isClosed_Icc
      (WangWu.isOpen_jordanIn hJ).isClosed_compl
  have hCc : IsCompact C := isCompact_Icc.of_isClosed_subset hCcl inter_subset_left
  obtain ⟨u, hu, hmax⟩ := hCc.exists_isGreatest ⟨t, ⟨le_rfl, hts⟩, ht⟩
  have hus : u < s := lt_of_le_of_ne hu.1.2 fun h => hu.2 (h ▸ hsD)
  obtain ⟨v, hv, hvH⟩ := hη.fresh u s hus hs
  have hvD : η v ∈ jordanIn J := by
    by_contra h
    exact absurd (hmax ⟨⟨hu.1.1.trans hv.1.le, hv.2⟩, h⟩) (not_le.2 hv.1)
  exact hvH.2 (jordanIn_subset_fillH hJ hJH
    (hJt.trans (image_mono (Icc_subset_Icc_right hu.1.1))) hvD)

/-- **The cut made by one excursion.** If the line starts on one side of the real point `y`, is at a
real point on the other side at time `t`, and has not visited `y`, then its past cuts off a half disc
at `y`. -/
theorem GoodLine.exists_cut (hη : GoodLine η ζ x) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ ζ) {y : ℝ}
    (htr : (η t).im = 0) (hsides : ((η t).re - y) * (x - y) < 0)
    (hy : ∀ s ≤ t, η s ≠ (y : ℂ)) :
    ∃ J : Set ℂ, IsJordanCurve J ∧ jordanIn J ⊆ H ∧ J ∩ H ⊆ η '' Icc 0 t ∧
      ∃ ρ > 0, ball (y : ℂ) ρ ∩ H ⊆ jordanIn J := by
  have hct : ContinuousOn η (Icc 0 t) := hη.cont.mono (GoodLine.Icc_subset ht)
  have hcre : ContinuousOn (fun s => ((η s).re - y) * (x - y)) (Icc 0 t) :=
    ((continuous_re.comp_continuousOn hct).sub continuousOn_const).mul continuousOn_const
  have hcim : ContinuousOn (fun s => (η s).im) (Icc 0 t) := continuous_im.comp_continuousOn hct
  have hne : ∀ s ≤ t, (η s).im = 0 → ((η s).re - y) * (x - y) ≠ 0 := by
    intro s hs h0 h
    rcases mul_eq_zero.1 h with h | h
    · exact hy s hs (Complex.ext (by simpa using sub_eq_zero.1 h) (by simpa using h0))
    · rw [h, mul_zero] at hsides
      exact lt_irrefl _ hsides
  -- the last time on the starting side
  set R : Set ℝ≥0 := (Icc 0 t ∩ (fun s => (η s).im) ⁻¹' {0}) ∩
    (fun s => ((η s).re - y) * (x - y)) ⁻¹' (Ici 0) with hR
  have hRc : IsCompact R := by
    have h1 : IsClosed (Icc 0 t ∩ (fun s => (η s).im) ⁻¹' {0}) :=
      hcim.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have h2 : IsClosed R := (hcre.mono inter_subset_left).preimage_isClosed_of_isClosed h1 isClosed_Ici
    exact isCompact_Icc.of_isClosed_subset h2 (inter_subset_left.trans inter_subset_left)
  have h0R : (0 : ℝ≥0) ∈ R := by
    refine ⟨⟨⟨le_rfl, zero_le⟩, ?_⟩, ?_⟩
    · simp [hη.zero]
    · simp [hη.zero, mul_self_nonneg]
  obtain ⟨s₀, hs₀, hmax⟩ := hRc.exists_isGreatest ⟨0, h0R⟩
  have hs₀t : s₀ ≤ t := hs₀.1.1.2
  -- the first time after it on the other side
  set S : Set ℝ≥0 := (Icc s₀ t ∩ (fun s => (η s).im) ⁻¹' {0}) ∩
    (fun s => ((η s).re - y) * (x - y)) ⁻¹' (Iic 0) with hS
  have hsub : Icc s₀ t ⊆ Icc 0 t := Icc_subset_Icc_left zero_le
  have hSc : IsCompact S := by
    have h1 : IsClosed (Icc s₀ t ∩ (fun s => (η s).im) ⁻¹' {0}) :=
      (hcim.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have h2 : IsClosed S := (hcre.mono (inter_subset_left.trans hsub)).preimage_isClosed_of_isClosed
      h1 isClosed_Iic
    exact isCompact_Icc.of_isClosed_subset h2 (inter_subset_left.trans inter_subset_left)
  have htS : t ∈ S := ⟨⟨⟨hs₀t, le_rfl⟩, htr⟩, hsides.le⟩
  obtain ⟨s₁, hs₁, hmin⟩ := hSc.exists_isLeast ⟨t, htS⟩
  have hs₁t : s₁ ≤ t := hs₁.1.1.2
  have hv₀ : 0 < ((η s₀).re - y) * (x - y) := lt_of_le_of_ne hs₀.2 (hne s₀ hs₀t hs₀.1.2).symm
  have hv₁ : ((η s₁).re - y) * (x - y) < 0 := lt_of_le_of_ne hs₁.2 (hne s₁ hs₁t hs₁.1.2)
  have h01 : s₀ < s₁ := lt_of_le_of_ne hs₁.1.1.1 fun h => by
    rw [h] at hv₀; exact lt_asymm hv₀ hv₁
  have hopen : ∀ s ∈ Ioo s₀ s₁, η s ∈ H := by
    intro s hs
    have hst : s ≤ t := (hs.2.trans_le hs₁t).le
    have h0 := hη.im_nonneg (le_life hst ht)
    refine lt_of_le_of_ne h0 fun h => ?_
    rcases lt_or_gt_of_ne (hne s hst h.symm) with hn | hp
    · exact absurd (hmin ⟨⟨⟨hs.1.le, hst⟩, h.symm⟩, hn.le⟩) (not_le.2 hs.2)
    · exact absurd (hmax ⟨⟨⟨zero_le, hst⟩, h.symm⟩, hp.le⟩) (not_le.2 hs.1)
  -- the Jordan curve
  set a : ℝ := (η s₀).re with ha
  set b : ℝ := (η s₁).re with hb
  have hηa : η s₀ = (a : ℂ) := Complex.ext (by simp [ha]) (by simpa using hs₀.1.2)
  have hηb : η s₁ = (b : ℂ) := Complex.ext (by simp [hb]) (by simpa using hs₁.1.2)
  have hxy : x - y ≠ 0 := fun h => by rw [h, mul_zero] at hsides; exact lt_irrefl _ hsides
  have haby : (a - y) * (b - y) < 0 := by
    have h := mul_neg_of_pos_of_neg hv₀ hv₁
    have e : (a - y) * (x - y) * ((b - y) * (x - y)) = (a - y) * (b - y) * (x - y) ^ 2 := by ring
    rw [e] at h
    by_contra hc
    exact absurd h (not_lt.2 (mul_nonneg (not_lt.1 hc) (sq_nonneg _)))
  have hab : a ≠ b := fun h => by
    rw [h] at haby; exact absurd haby (not_lt.2 (mul_self_nonneg _))
  set d : ℝ := (s₁ : ℝ) - s₀ with hd
  have hd0 : 0 < d := sub_pos.2 (by exact_mod_cast h01)
  set τ : ℝ → ℝ≥0 := fun r => Real.toNNReal (s₀ + r * d) with hτ
  have hτc : Continuous τ := continuous_real_toNNReal.comp (by fun_prop)
  have hτ0 : τ 0 = s₀ := by simp [hτ]
  have hτ1 : τ 1 = s₁ := by simp [hτ, hd]
  have hτv : ∀ r ∈ Icc (0 : ℝ) 1, (τ r : ℝ) = s₀ + r * d := fun r hr =>
    Real.coe_toNNReal _ (add_nonneg s₀.coe_nonneg (mul_nonneg hr.1 hd0.le))
  have hτm : ∀ r ∈ Icc (0 : ℝ) 1, τ r ∈ Icc s₀ s₁ := by
    intro r hr
    have h1 : (s₀ : ℝ) ≤ τ r := by
      rw [hτv r hr]; exact le_add_of_nonneg_right (mul_nonneg hr.1 hd0.le)
    have h2 : (τ r : ℝ) ≤ s₁ := by
      rw [hτv r hr]
      have := mul_le_of_le_one_left hd0.le hr.2
      rw [hd] at this ⊢
      linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hτs : τ '' Icc 0 1 = Icc s₀ s₁ := by
    refine Subset.antisymm (image_subset_iff.2 hτm) fun s hs => ?_
    have h1 : (s₀ : ℝ) ≤ s := by exact_mod_cast hs.1
    have h2 : (s : ℝ) ≤ s₁ := by exact_mod_cast hs.2
    have hr : ((s : ℝ) - s₀) / d ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 h1) hd0.le, (div_le_one hd0).2 (by rw [hd]; linarith)⟩
    refine ⟨_, hr, NNReal.coe_injective ?_⟩
    rw [hτv _ hr, div_mul_cancel₀ _ hd0.ne']
    ring
  have h1t : Icc s₀ s₁ ⊆ {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ζ} := fun s hs => le_life (hs.2.trans hs₁t) ht
  set u : ℝ → ℂ := fun r => η (τ r) with hu
  set v : ℝ → ℂ := fun r => (a : ℂ) + (r : ℂ) * ((b : ℂ) - a) with hv
  have huarc : Foundations.ThetaCurve.IsArcFrom u a b := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hη.cont.comp hτc.continuousOn fun r hr => h1t (hτm r hr)
    · intro r hr r' hr' h
      have := hη.inj (h1t (hτm r hr)) (h1t (hτm r' hr')) h
      have := congrArg (fun q : ℝ≥0 => (q : ℝ)) this
      simp only [hτv r hr, hτv r' hr'] at this
      exact mul_right_cancel₀ hd0.ne' (add_left_cancel this)
    · simp [hu, hτ0, hηa]
    · simp [hu, hτ1, hηb]
  have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.symm)
  have hvarc : Foundations.ThetaCurve.IsArcFrom v a b := by
    refine ⟨(Continuous.continuousOn (by fun_prop)), ?_, by simp [hv], by simp [hv]⟩
    intro r _ r' _ h
    exact_mod_cast mul_right_cancel₀ hba (add_left_cancel h)
  have huimg : Foundations.ThetaCurve.arc u = η '' Icc s₀ s₁ := by
    rw [← hτs, image_image]
  have hvim : ∀ z ∈ Foundations.ThetaCurve.arc v, z.im = 0 := by
    rintro _ ⟨r, -, rfl⟩
    simp [hv]
  have hmeet : Foundations.ThetaCurve.arc u ∩ Foundations.ThetaCurve.arc v ⊆ {(a : ℂ), (b : ℂ)} := by
    rintro z ⟨hzu, hzv⟩
    rw [huimg] at hzu
    obtain ⟨s, hs, rfl⟩ := hzu
    rcases hs.1.eq_or_lt with h | h
    · exact Or.inl (h ▸ hηa)
    rcases hs.2.eq_or_lt with h' | h'
    · exact Or.inr (mem_singleton_iff.2 (h' ▸ hηb))
    have h2 : 0 < (η s).im := hopen s ⟨h, h'⟩
    rw [hvim _ hzv] at h2
    exact absurd h2 (lt_irrefl 0)
  set J : Set ℂ := Foundations.ThetaCurve.arc u ∪ Foundations.ThetaCurve.arc v with hJdef
  have hJ : IsJordanCurve J := Foundations.ThetaCurve.isJordanCurve_arc_union huarc hvarc hmeet
  have hJim : ∀ z ∈ J, 0 ≤ z.im := by
    rintro z (hz | hz)
    · rw [huimg] at hz
      obtain ⟨s, hs, rfl⟩ := hz
      exact hη.im_nonneg (h1t hs)
    · exact (hvim z hz).ge
  have hJH : jordanIn J ⊆ H := by
    have h1 : jordanIn J ⊆ {z : ℂ | 0 ≤ z.im} := by
      intro z hz
      by_contra hzim
      have hL : IsPreconnected {w : ℂ | w.im < 0} := (convex_halfSpace_im_lt 0).isPreconnected
      have hLJ : {w : ℂ | w.im < 0} ⊆ Jᶜ := fun w hw hwJ => not_le.2 hw (hJim w hwJ)
      have hLu : ¬ IsBounded {w : ℂ | w.im < 0} := by
        intro hb'
        obtain ⟨M, hM⟩ := hb'.exists_norm_le
        have h0 : (0 : ℝ) < |M| + 1 := by positivity
        have := hM (-(((|M| + 1 : ℝ) : ℂ) * I)) (show (-(((|M| + 1 : ℝ) : ℂ) * I)).im < 0 by
          rw [neg_im, mul_I_im, ofReal_re]; linarith)
        rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h0] at this
        linarith [le_abs_self M]
      exact (WangWu.disjoint_jordanIn_jordanOut J).notMem_of_mem_left hz
        (WangWu.subset_jordanOut_of_isPreconnected hL hLu (subset_compl_iff_disjoint_right.1 hLJ) (show z.im < 0 from not_le.1 hzim))
    have h2 := (WangWu.isOpen_jordanIn hJ).subset_interior_iff.2 h1
    rwa [Complex.interior_setOfPred_le_im] at h2
  have hJHsub : J ∩ H ⊆ η '' Icc s₀ s₁ := by
    rintro z ⟨hz | hz, hzH⟩
    · rwa [huimg] at hz
    · exact absurd (hvim z hz) (ne_of_gt hzH)
  refine ⟨J, hJ, hJH, hJHsub.trans (image_mono (Icc_subset_Icc zero_le hs₁t)), ?_⟩
  -- the half disc
  have hyarc : (y : ℂ) ∉ Foundations.ThetaCurve.arc u := by
    rw [huimg]
    rintro ⟨s, hs, h⟩
    exact hy s (hs.2.trans hs₁t) h
  have hucl : IsClosed (Foundations.ThetaCurve.arc u) :=
    (isCompact_Icc.image_of_continuousOn huarc.1).isClosed
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 hucl.isOpen_compl (y : ℂ) hyarc
  refine ⟨ρ, hρ, ?_⟩
  have hyJ : (y : ℂ) ∈ J := by
    refine Or.inr ⟨(y - a) / (b - a), ?_, ?_⟩
    · rcases lt_or_gt_of_ne hab with h | h
      · have h1 : a < y := by
          by_contra hc
          exact absurd haby (not_lt.2 (mul_nonneg (by linarith) (by linarith)))
        have h2 : y < b := by
          by_contra hc
          exact absurd haby (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)))
        exact ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith)⟩
      · have h1 : y < a := by
          by_contra hc
          exact absurd haby (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)))
        have h2 : b < y := by
          by_contra hc
          exact absurd haby (not_lt.2 (mul_nonneg (by linarith) (by linarith)))
        exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
          (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
    · have hbar : b - a ≠ 0 := sub_ne_zero.2 hab.symm
      have : a + (y - a) / (b - a) * (b - a) = y := by
        rw [div_mul_cancel₀ _ hbar]; ring
      simp only [hv]
      exact_mod_cast this
  have hycl : (y : ℂ) ∈ closure (jordanIn J) := by
    rw [WangWu.closure_jordanIn hJ]
    exact Or.inr hyJ
  obtain ⟨w, hw, hwD⟩ := mem_closure_iff_nhds.1 hycl _ (ball_mem_nhds (y : ℂ) hρ)
  have hpc : IsPreconnected (ball (y : ℂ) ρ ∩ H) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hsubJ : ball (y : ℂ) ρ ∩ H ⊆ Jᶜ := by
    rintro z ⟨hzb, hzH⟩ (hz | hz)
    · exact hρsub hzb hz
    · exact absurd (hvim z hz) (ne_of_gt hzH)
  rcases Foundations.ThetaCurve.subset_jordanIn_or_subset_jordanOut hJ hpc hsubJ with h | h
  · exact h
  · exact absurd (h ⟨hw, hJH hwD⟩) ((WangWu.disjoint_jordanIn_jordanOut J).notMem_of_mem_left hwD)

/-- A finite line does not visit the real line beyond its end point. -/
theorem GoodLine.real_side (hη : GoodLine η ζ x) {T : ℝ≥0} (hT : (T : ℝ≥0∞) = ζ) {s : ℝ≥0}
    (hs : s ≤ T) (hs0 : (η s).im = 0) : 0 ≤ ((η s).re - (η T).re) * (x - (η T).re) := by
  by_contra h
  rw [not_le] at h
  set w : ℝ := (η T).re with hw
  have hηT : η T = (w : ℂ) := Complex.ext (by simp [hw]) (by simpa using hη.endReal T hT)
  have hsT : s < T := lt_of_le_of_ne hs fun e => by
    rw [e, ← hw, sub_self, zero_mul] at h; exact lt_irrefl _ h
  have hsζ : (s : ℝ≥0∞) ≤ ζ := le_life hs hT.le
  have hnot : ∀ u ≤ s, η u ≠ (w : ℂ) := by
    intro u hu e
    have huζ : (u : ℝ≥0∞) ≤ ζ := le_life hu hsζ
    have := hη.inj huζ hT.le (e.trans hηT.symm)
    exact absurd (this ▸ hu) (not_le.2 hsT)
  obtain ⟨J, hJ, hJH, hJs, ρ, hρ, hball⟩ := hη.exists_cut hsζ hs0 h hnot
  have hmem : ball (w : ℂ) ρ ∈ 𝓝 (η T) := hηT ▸ ball_mem_nhds _ hρ
  obtain ⟨a, b, hab, hbζ, ha, -, hV⟩ := hη.exists_Ioc hT.le hmem (tsub_pos_of_lt hsT)
  obtain ⟨v, hv, hvH⟩ := hη.fresh a b hab hbζ
  have hsa : s ≤ a := by rwa [tsub_tsub_cancel_of_le hsT.le] at ha
  exact hvH.2 (jordanIn_subset_fillH hJ hJH (hJs.trans (image_mono (Icc_subset_Icc_right hsa)))
    (hball ⟨hV v hv, hvH.1⟩))

end Line

end IGBlueprint.PrintedIV.P8a
