import IGBlueprint.Lib.N27_3_LineFlow
import IGBlueprint.Lib.N5_2T
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N6_3FinNull
import IGBlueprint.Lib.N6_3Line
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N5_2FinD
import IGBlueprint.Lib.N5_2CenterField
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N7_4FinD
import IGBlueprint.Lib.N43_4FinTim
import IGBlueprint.Lib.ExtWangWuLevelFollow
import IGBlueprint.Lib.N30_2Trace

/-!
# The edge lines of node 79.1 (block Q)

Boundary lines of one half-plane field at one angle, stopped at first exits.

* `noBranch_lines` (I3): two such lines which share an arc go on together. The supplier of the
  merging is IG I, Theorem 1.5(ii), in the form `N5_2.ae_agree`.
* `start_lines` (I4): two exits of one line start at the root and begin with the same arc.
* `simple_line` (E1): the line stopped in the half disc is simple, when one side of its word
  keeps cumulative weight above `-2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79Edges
open IGBlueprint IGBlueprint.Lib InteractingSLE

local notation "I" => unitInterval

/-! ### A monotone clock for a completed trace -/

/-- The run of a completed trace, read in the clock of the path up to a monotone change. -/
theorem exists_clock {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : N5_2.Regular η ζ)
    (hne : ∃ a b : ℝ, (completedTrace η ζ).run a ≠ (completedTrace η ζ).run b) :
    ∃ ψ : ℝ≥0 → ℝ, Monotone ψ ∧ (∀ σ, 0 ≤ ψ σ ∧ ψ σ ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r → r < 1 → ∃ σ, ψ σ = r) ∧
      ∀ σ : ℝ≥0, (completedTrace η ζ).run (ψ σ) = pt (η (min ζ (σ : ℝ≥0∞)).toNNReal) := by
  set q : RawCurve := Classical.epsilon (fun p : RawCurve => ∀ u : I, p u = N5_2.ctFun η ζ u) with hq
  have hqv : ∀ u : I, q u = N5_2.ctFun η ζ u := fun u =>
    N1_2.ofFun_spec (N5_2.continuousOn_ctFun hr) u
  have hA : completedTrace η ζ = Curve.ofRaw q := rfl
  have hL : 0 < Curve.clock q 1 := by
    refine lt_of_le_of_ne (N4_3Rep.clock_nonneg q 1) fun h0 => ?_
    have hconst : ∀ u : I, q 0 = q u := fun u => by
      refine N4_3Rep.eq_of_clock_eq q unitInterval.nonneg' (le_antisymm
        (N4_3Rep.clock_mono q unitInterval.nonneg') ?_)
      have h1 : Curve.clock q u ≤ Curve.clock q 1 := N4_3Rep.clock_mono q unitInterval.le_one'
      rw [← h0] at h1
      exact h1.trans (N4_3Rep.clock_nonneg q 0)
    have htr : ∀ t : ℝ, (completedTrace η ζ).run t = q 0 := fun t => by
      have h1 : ∀ s : I, (completedTrace η ζ).run s = q 0 := fun s => by
        have hm : (completedTrace η ζ).run s ∈ (completedTrace η ζ).trace := ⟨s, s.2, rfl⟩
        rw [hA, N15_3G1Cut.trace_ofRaw] at hm
        obtain ⟨u, hu⟩ := hm
        rw [hA, ← hu, ← hconst u]
      unfold Curve.run
      split_ifs with h h'
      · have := h1 ⟨t, h⟩
        rwa [N1_2.run_eq_rep] at this
      · have := h1 0
        rwa [N1_2.run_eq_rep] at this
      · have := h1 1
        rwa [N1_2.run_eq_rep] at this
    obtain ⟨a, b, hab⟩ := hne
    exact hab ((htr a).trans (htr b).symm)
  have hg : ∀ σ : ℝ≥0, (σ : ℝ) / (1 + σ) ∈ I := fun σ =>
    ⟨div_nonneg σ.2 (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
  set g : ℝ≥0 → I := fun σ => ⟨(σ : ℝ) / (1 + σ), hg σ⟩ with hgdef
  have hg1 : ∀ σ : ℝ≥0, ((g σ : I) : ℝ) < 1 := fun σ => by
    show (σ : ℝ) / (1 + σ) < 1
    rw [div_lt_one (by positivity)]
    linarith
  have hginv : ∀ σ : ℝ≥0, (((g σ : I) : ℝ) / (1 - (g σ : I))).toNNReal = σ := fun σ => by
    have h1 : (1 : ℝ) + σ ≠ 0 := by positivity
    have e : ((g σ : I) : ℝ) / (1 - (g σ : I)) = σ := by
      show ((σ : ℝ) / (1 + σ)) / (1 - (σ : ℝ) / (1 + σ)) = σ
      have h2 : (1 : ℝ) - (σ : ℝ) / (1 + σ) = 1 / (1 + σ) := by field_simp; ring
      rw [h2]
      field_simp
    rw [e, Real.toNNReal_coe]
  have hgm : Monotone g := fun a b hab => by
    show (a : ℝ) / (1 + a) ≤ (b : ℝ) / (1 + b)
    have h : (a : ℝ) ≤ b := hab
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨fun σ => (N4_3Rep.Phi q (g σ) : ℝ), fun a b hab => N4_3Rep.Phi_mono q (hgm hab),
    fun σ => (N4_3Rep.Phi q (g σ)).2, fun r hr0 hr1 => ?_, fun σ => ?_⟩
  · obtain ⟨t, ht⟩ := N4_3Rep.Phi_surj q hL ⟨r, hr0, hr1.le⟩
    have ht1 : (t : ℝ) < 1 := by
      refine lt_of_le_of_ne t.2.2 fun h => ?_
      have : t = 1 := Subtype.ext h
      rw [this, N4_3Rep.Phi_one q hL] at ht
      exact hr1.ne (congrArg Subtype.val ht).symm
    refine ⟨((t : ℝ) / (1 - t)).toNNReal, ?_⟩
    have e : g ((t : ℝ) / (1 - t)).toNNReal = t := by
      refine Subtype.ext ?_
      have h0 : 0 ≤ (t : ℝ) / (1 - t) := div_nonneg t.2.1 (by linarith)
      show ((((t : ℝ) / (1 - t)).toNNReal : ℝ≥0) : ℝ) / (1 + ((((t : ℝ) / (1 - t)).toNNReal : ℝ≥0) : ℝ)) = t
      rw [Real.coe_toNNReal _ h0]
      have h1 : (1 : ℝ) - t ≠ 0 := by linarith
      have h2 : (1 : ℝ) + (t : ℝ) / (1 - t) = 1 / (1 - t) := by field_simp; ring
      rw [h2]
      field_simp
    show (N4_3Rep.Phi q (g ((t : ℝ) / (1 - t)).toNNReal) : ℝ) = r
    rw [e, ht]
  · show (completedTrace η ζ).run (N4_3Rep.Phi q (g σ)) = _
    rw [hA, N1_2.run_eq_rep, N1_1.rep_ofRaw_Phi hL, hqv]
    show (if ((g σ : I) : ℝ) < 1 then _ else _) = _
    rw [if_pos (hg1 σ), hginv σ]

/-! ### Two curves with clocks -/

/-- If the path covers an arc of `C` from `C.run t0`, its end is at clock `t1`. -/
theorem end_eq {C : Curve} {F : ℝ≥0 → Sph} {ψ : ℝ≥0 → ℝ} (hm : Monotone ψ) (hb : ∀ σ, 0 ≤ ψ σ ∧ ψ σ ≤ 1)
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ σ, ψ σ = r) (hrun : ∀ σ, C.run (ψ σ) = F σ)
    {T t0 t1 : ℝ} (hinj : InjOn C.run (Icc 0 T)) (hT : T ≤ 1) (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 < T)
    {σ0 σ : ℝ≥0} (e0 : ψ σ0 = t0) (hσ : σ0 ≤ σ) (M : F '' Icc σ0 σ = C.run '' Icc t0 t1) :
    ψ σ = t1 := by
  rcases lt_trichotomy (ψ σ) t1 with h | h | h
  · have hmem : C.run t1 ∈ F '' Icc σ0 σ := M ▸ ⟨t1, ⟨h01, le_rfl⟩, rfl⟩
    obtain ⟨x, hx, he⟩ := hmem
    rw [← hrun x] at he
    have hx1 : ψ x < t1 := (hm hx.2).trans_lt h
    have := hinj ⟨(hb x).1, (hx1.trans h1).le⟩ ⟨h0.trans h01, h1.le⟩ he
    exact absurd this hx1.ne
  · exact h
  · set r := min ((t1 + T) / 2) ((t1 + ψ σ) / 2) with hr
    have hr1 : t1 < r := lt_min (by linarith) (by linarith)
    have hr2 : r < T := (min_le_left _ _).trans_lt (by linarith)
    have hr3 : r < ψ σ := (min_le_right _ _).trans_lt (by linarith)
    obtain ⟨x, hx⟩ := hs r (by linarith) (by linarith)
    have hx0 : σ0 ≤ x := by
      by_contra hc
      have := hm (le_of_lt (not_le.1 hc))
      linarith
    have hx1 : x ≤ σ := by
      by_contra hc
      have := hm (le_of_lt (not_le.1 hc))
      linarith
    have hmem : F x ∈ C.run '' Icc t0 t1 := M ▸ ⟨x, ⟨hx0, hx1⟩, rfl⟩
    obtain ⟨w, hw, he⟩ := hmem
    rw [← hrun x, hx] at he
    have := hinj ⟨h0.trans hw.1, (hw.2.trans_lt h1).le⟩ ⟨by linarith, hr2.le⟩ he
    linarith [hw.2]

/-- An arc of `C` is the image of a clock interval of the path. -/
theorem arc_eq {C : Curve} {F : ℝ≥0 → Sph} {ψ : ℝ≥0 → ℝ} (hm : Monotone ψ) (hb : ∀ σ, 0 ≤ ψ σ ∧ ψ σ ≤ 1)
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ σ, ψ σ = r) (hrun : ∀ σ, C.run (ψ σ) = F σ)
    {σ0 σ1 : ℝ≥0} (h01 : σ0 ≤ σ1) (h1 : ψ σ1 < 1) : C.run '' Icc (ψ σ0) (ψ σ1) = F '' Icc σ0 σ1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨x, hx⟩ := hs r ((hb σ0).1.trans hr.1) (hr.2.trans_lt h1)
    refine ⟨max σ0 (min x σ1), ⟨le_max_left _ _, max_le h01 (min_le_right _ _)⟩, ?_⟩
    rw [← hrun]
    congr 1
    rcases lt_or_ge x σ0 with h | h
    · rw [max_eq_left ((min_le_left _ _).trans h.le)]
      exact le_antisymm hr.1 (hx ▸ hm h.le)
    · rcases le_or_gt x σ1 with h' | h'
      · rw [min_eq_left h', max_eq_right h, hx]
      · rw [min_eq_right h'.le, max_eq_right h01]
        exact le_antisymm (hx ▸ hm h'.le) hr.2
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨ψ x, ⟨hm hx.1, hm hx.2⟩, hrun x⟩

/-- An order isomorphism of clock intervals carries images to images. -/
theorem image_iso {α : Type*} {F G : ℝ≥0 → α} {p q : ℝ≥0 → Prop} (e : {s // p s} ≃o {t // q t})
    (he : ∀ s : {s // p s}, G (e s) = F s) (x y : {s // p s})
    (hp : ∀ z, x.1 ≤ z → z ≤ y.1 → p z) (hq : ∀ w, (e x).1 ≤ w → w ≤ (e y).1 → q w) :
    F '' Icc x.1 y.1 = G '' Icc (e x).1 (e y).1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    have h := hp z hz.1 hz.2
    exact ⟨(e ⟨z, h⟩).1, ⟨e.monotone (show x ≤ ⟨z, h⟩ from hz.1),
      e.monotone (show (⟨z, h⟩ : {s // p s}) ≤ y from hz.2)⟩, he ⟨z, h⟩⟩
  · rintro _ ⟨w, hw, rfl⟩
    have h := hq w hw.1 hw.2
    have h1 : x ≤ e.symm ⟨w, h⟩ := e.le_symm_apply.2 (show e x ≤ ⟨w, h⟩ from hw.1)
    have h2 : e.symm ⟨w, h⟩ ≤ y := e.symm_apply_le.2 (show (⟨w, h⟩ : {t // q t}) ≤ e y from hw.2)
    refine ⟨(e.symm ⟨w, h⟩).1, ⟨h1, h2⟩, ?_⟩
    rw [← he, e.apply_symm_apply]

/-- A point at clock `r` can be taken inside the available time. -/
theorem exists_capped {C : Curve} {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {ψ : ℝ≥0 → ℝ} (hm : Monotone ψ)
    (hb : ∀ σ, 0 ≤ ψ σ ∧ ψ σ ≤ 1) (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ σ, ψ σ = r)
    (hrun : ∀ σ : ℝ≥0, C.run (ψ σ) = pt (η (min ζ (σ : ℝ≥0∞)).toNNReal))
    {T r : ℝ} (hinj : InjOn C.run (Icc 0 T)) (hT : T ≤ 1) (h0 : 0 ≤ r) (h1 : r < T) :
    ∃ σ : ℝ≥0, (σ : ℝ≥0∞) ≤ ζ ∧ ψ σ = r := by
  obtain ⟨σ, hσ⟩ := hs r h0 (h1.trans_le hT)
  rcases le_or_gt (σ : ℝ≥0∞) ζ with h | h
  · exact ⟨σ, h, hσ⟩
  · have hz : ζ ≠ ⊤ := ne_top_of_lt h
    have hc : (ζ.toNNReal : ℝ≥0∞) = ζ := ENNReal.coe_toNNReal hz
    refine ⟨ζ.toNNReal, hc.le, ?_⟩
    have hle : ζ.toNNReal ≤ σ := by
      rw [← ENNReal.coe_le_coe, hc]
      exact h.le
    have hψ : ψ ζ.toNNReal ≤ r := hσ ▸ hm hle
    refine hinj ⟨(hb _).1, (hψ.trans_lt h1).le⟩ ⟨h0, h1.le⟩ ?_
    rw [← hσ, hrun, hrun, hc, min_self, min_eq_left h.le]

/-- Two completed traces whose contacts merge: a common arc is followed by a common arc. -/
theorem extend_common {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {A B : Curve} {ψ₁ ψ₂ : ℝ≥0 → ℝ}
    (hm₁ : Monotone ψ₁) (hb₁ : ∀ σ, 0 ≤ ψ₁ σ ∧ ψ₁ σ ≤ 1)
    (hs₁ : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ σ, ψ₁ σ = r)
    (hr₁ : ∀ σ : ℝ≥0, A.run (ψ₁ σ) = pt (η₁ (min ζ₁ (σ : ℝ≥0∞)).toNNReal))
    (hm₂ : Monotone ψ₂) (hb₂ : ∀ σ, 0 ≤ ψ₂ σ ∧ ψ₂ σ ≤ 1)
    (hs₂ : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ σ, ψ₂ σ = r)
    (hr₂ : ∀ σ : ℝ≥0, B.run (ψ₂ σ) = pt (η₂ (min ζ₂ (σ : ℝ≥0∞)).toNNReal))
    (hag : ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ → (t : ℝ≥0∞) ≤ ζ₂ → η₁ s = η₂ t →
      AgreeAsCurvesAfter η₁ ζ₁ s η₂ ζ₂ t)
    {T T' r0 r1 t0 t1 : ℝ} (hT : T ≤ 1) (hT' : T' ≤ 1)
    (hA : InjOn A.run (Icc 0 T)) (hB : InjOn B.run (Icc 0 T'))
    (hr0 : 0 ≤ r0) (hr01 : r0 < r1) (hr1 : r1 < T) (ht0 : 0 ≤ t0) (ht01 : t0 < t1) (ht1 : t1 < T')
    (hM : A.run '' Icc r0 r1 = B.run '' Icc t0 t1) (h0 : A.run r0 = B.run t0) :
    ∃ r2 ∈ Ioo r1 T, ∃ t2 ∈ Ioo t1 T', A.run '' Icc r1 r2 = B.run '' Icc t1 t2 := by
  set F₁ : ℝ≥0 → Sph := fun σ => pt (η₁ (min ζ₁ (σ : ℝ≥0∞)).toNNReal) with hF₁
  set F₂ : ℝ≥0 → Sph := fun σ => pt (η₂ (min ζ₂ (σ : ℝ≥0∞)).toNNReal) with hF₂
  have hr₁' : ∀ σ, A.run (ψ₁ σ) = F₁ σ := hr₁
  have hr₂' : ∀ σ, B.run (ψ₂ σ) = F₂ σ := hr₂
  have hv₁ : ∀ σ : ℝ≥0, (σ : ℝ≥0∞) ≤ ζ₁ → F₁ σ = pt (η₁ σ) := fun σ h => by
    simp only [hF₁, min_eq_right h, ENNReal.toNNReal_coe]
  have hv₂ : ∀ σ : ℝ≥0, (σ : ℝ≥0∞) ≤ ζ₂ → F₂ σ = pt (η₂ σ) := fun σ h => by
    simp only [hF₂, min_eq_right h, ENNReal.toNNReal_coe]
  set r3 := (r1 + T) / 2 with hr3
  set t3 := (t1 + T') / 2 with ht3
  have hr13 : r1 < r3 := by rw [hr3]; linarith
  have hr3T : r3 < T := by rw [hr3]; linarith
  have ht13 : t1 < t3 := by rw [ht3]; linarith
  have ht3T : t3 < T' := by rw [ht3]; linarith
  obtain ⟨σ0, z0, e0⟩ := exists_capped hm₁ hb₁ hs₁ hr₁ hA hT hr0 (hr01.trans hr1)
  obtain ⟨σ1, z1, e1⟩ := exists_capped hm₁ hb₁ hs₁ hr₁ hA hT (hr0.trans hr01.le) hr1
  obtain ⟨σ3, z3, e3⟩ := exists_capped hm₁ hb₁ hs₁ hr₁ hA hT (by linarith : (0:ℝ) ≤ r3) hr3T
  obtain ⟨τ0, w0, f0⟩ := exists_capped hm₂ hb₂ hs₂ hr₂ hB hT' ht0 (ht01.trans ht1)
  obtain ⟨τ1, w1, f1⟩ := exists_capped hm₂ hb₂ hs₂ hr₂ hB hT' (ht0.trans ht01.le) ht1
  obtain ⟨τ3, w3, f3⟩ := exists_capped hm₂ hb₂ hs₂ hr₂ hB hT' (by linarith : (0:ℝ) ≤ t3) ht3T
  have s01 : σ0 < σ1 := hm₁.reflect_lt (by rw [e0, e1]; exact hr01)
  have s13 : σ1 < σ3 := hm₁.reflect_lt (by rw [e1, e3]; exact hr13)
  have w01 : τ0 < τ1 := hm₂.reflect_lt (by rw [f0, f1]; exact ht01)
  have contact : η₁ σ0 = η₂ τ0 := by
    have h : F₁ σ0 = F₂ τ0 := by rw [← hr₁', ← hr₂', e0, f0]; exact h0
    rw [hv₁ σ0 z0, hv₂ τ0 w0] at h
    exact OnePoint.coe_injective h
  obtain ⟨a, c, ha0, haζ, hc0, hcζ, hend, e, he⟩ := hag σ0 τ0 z0 w0 contact
  let D : ℝ≥0 → Prop := fun s => σ0 ≤ s ∧ (s : ℝ≥0∞) ≤ a
  let E : ℝ≥0 → Prop := fun t => τ0 ≤ t ∧ (t : ℝ≥0∞) ≤ c
  have hD0 : D σ0 := ⟨le_rfl, ha0⟩
  have hE0 : E τ0 := ⟨le_rfl, hc0⟩
  have e00 : (e ⟨σ0, hD0⟩).1 = τ0 := by
    refine le_antisymm ?_ (e ⟨σ0, hD0⟩).2.1
    have h : (⟨σ0, hD0⟩ : {s // D s}) ≤ e.symm ⟨τ0, hE0⟩ := (e.symm ⟨τ0, hE0⟩).2.1
    have h' := e.monotone h
    rw [e.apply_symm_apply] at h'
    exact h'
  have key : ∀ x y : {s // D s}, F₁ '' Icc x.1 y.1 = F₂ '' Icc (e x).1 (e y).1 := fun x y => by
    refine image_iso (p := D) (q := E) e (fun s => ?_) x y (fun z h1 h2 => ?_) (fun w h1 h2 => ?_)
    · rw [hv₂ _ ((e s).2.2.trans hcζ), hv₁ _ (s.2.2.trans haζ), he]
    · exact ⟨x.2.1.trans h1, (ENNReal.coe_le_coe.2 h2).trans y.2.2⟩
    · exact ⟨(e x).2.1.trans h1, (ENNReal.coe_le_coe.2 h2).trans (e y).2.2⟩
  have hAarc : A.run '' Icc r0 r1 = F₁ '' Icc σ0 σ1 := by
    rw [← e0, ← e1]
    exact arc_eq hm₁ hb₁ hs₁ hr₁' s01.le (by rw [e1]; exact hr1.trans_le hT)
  have hBarc : B.run '' Icc t0 t1 = F₂ '' Icc τ0 τ1 := by
    rw [← f0, ← f1]
    exact arc_eq hm₂ hb₂ hs₂ hr₂' w01.le (by rw [f1]; exact ht1.trans_le hT')
  have hmatch : ∃ σ : {s // D s}, ψ₁ σ.1 = r1 ∧ ψ₂ (e σ).1 = t1 := by
    by_cases h1 : (σ1 : ℝ≥0∞) ≤ a
    · set y : {s // D s} := ⟨σ1, s01.le, h1⟩ with hy
      refine ⟨y, e1, ?_⟩
      refine end_eq hm₂ hb₂ hs₂ hr₂' hB hT' ht0 ht01.le ht1 f0 (e y).2.1 ?_
      have h := key ⟨σ0, hD0⟩ y
      rw [e00] at h
      rw [← h, ← hAarc, hM]
    · have h1' : a < (σ1 : ℝ≥0∞) := not_le.1 h1
      have hc : c = ζ₂ := hend.resolve_left (ne_of_lt (h1'.trans_le z1))
      have hτ1 : E τ1 := ⟨w01.le, hc ▸ w1⟩
      set x := e.symm ⟨τ1, hτ1⟩ with hx
      have hex : (e x).1 = τ1 := by rw [hx, e.apply_symm_apply]
      refine ⟨x, ?_, by rw [hex, f1]⟩
      refine end_eq hm₁ hb₁ hs₁ hr₁' hA hT hr0 hr01.le hr1 e0 x.2.1 ?_
      have h := key ⟨σ0, hD0⟩ x
      rw [e00, hex] at h
      rw [h, ← hBarc, hM]
  obtain ⟨σ, hσr, hσt⟩ := hmatch
  have hσ3 : σ.1 < σ3 := hm₁.reflect_lt (by rw [hσr, e3]; exact hr13)
  have hστ : (e σ).1 < τ3 := hm₂.reflect_lt (by rw [hσt, f3]; exact ht13)
  have hstep : ∃ σ' : {s // D s}, σ ≤ σ' ∧ σ'.1 ≤ σ3 ∧ (e σ').1 ≤ τ3 ∧
      (r1 < ψ₁ σ'.1 ∨ t1 < ψ₂ (e σ').1) := by
    by_cases h3 : (τ3 : ℝ≥0∞) ≤ c
    · have hτ3 : E τ3 := ⟨(e σ).2.1.trans hστ.le, h3⟩
      set x := e.symm ⟨τ3, hτ3⟩ with hx
      have hex : (e x).1 = τ3 := by rw [hx, e.apply_symm_apply]
      have hσx : σ ≤ x := e.le_symm_apply.2 (show e σ ≤ ⟨τ3, hτ3⟩ from hστ.le)
      by_cases h4 : (σ3 : ℝ≥0∞) ≤ a
      · have hD3 : D σ3 := ⟨(s01.trans s13).le, h4⟩
        rcases le_total x (⟨σ3, hD3⟩ : {s // D s}) with h | h
        · exact ⟨x, hσx, h, hex.le, Or.inr (by rw [hex, f3]; exact ht13)⟩
        · refine ⟨⟨σ3, hD3⟩, hσ3.le, le_rfl, ?_, Or.inl (by rw [e3]; exact hr13)⟩
          exact hex ▸ e.monotone h
      · refine ⟨x, hσx, ?_, hex.le, Or.inr (by rw [hex, f3]; exact ht13)⟩
        exact ENNReal.coe_le_coe.1 (x.2.2.trans (not_le.1 h4).le)
    · have h3' : c < (τ3 : ℝ≥0∞) := not_le.1 h3
      have ha : a = ζ₁ := hend.resolve_right (ne_of_lt (h3'.trans_le w3))
      have hD3 : D σ3 := ⟨(s01.trans s13).le, ha ▸ z3⟩
      refine ⟨⟨σ3, hD3⟩, hσ3.le, le_rfl, ?_, Or.inl (by rw [e3]; exact hr13)⟩
      exact ENNReal.coe_le_coe.1 ((e ⟨σ3, hD3⟩).2.2.trans h3'.le)
  obtain ⟨σ', hle, h3, h3', hstr⟩ := hstep
  have hele : (e σ).1 ≤ (e σ').1 := e.monotone hle
  have hr2a : r1 ≤ ψ₁ σ'.1 := hσr ▸ hm₁ hle
  have ht2a : t1 ≤ ψ₂ (e σ').1 := hσt ▸ hm₂ hele
  have hr2b : ψ₁ σ'.1 ≤ r3 := e3 ▸ hm₁ h3
  have ht2b : ψ₂ (e σ').1 ≤ t3 := f3 ▸ hm₂ h3'
  have harcA : A.run '' Icc r1 (ψ₁ σ'.1) = F₁ '' Icc σ.1 σ'.1 := by
    rw [← hσr]
    exact arc_eq hm₁ hb₁ hs₁ hr₁' hle (by linarith)
  have harcB : B.run '' Icc t1 (ψ₂ (e σ').1) = F₂ '' Icc (e σ).1 (e σ').1 := by
    rw [← hσt]
    exact arc_eq hm₂ hb₂ hs₂ hr₂' hele (by linarith)
  have hval : ∀ z : {s // D s}, A.run (ψ₁ z.1) = B.run (ψ₂ (e z).1) := fun z => by
    rw [hr₁', hr₂', hv₁ _ (z.2.2.trans haζ), hv₂ _ ((e z).2.2.trans hcζ), he]
  have h1 : A.run r1 = B.run t1 := by
    have := hval σ
    rwa [hσr, hσt] at this
  have h2 : A.run (ψ₁ σ'.1) = B.run (ψ₂ (e σ').1) := hval σ'
  have hr2 : r1 < ψ₁ σ'.1 := by
    refine hstr.elim id fun ht => lt_of_le_of_ne hr2a fun h => ?_
    rw [← h, h1] at h2
    have := hB ⟨ht0.trans ht01.le, ht1.le⟩ ⟨(hb₂ _).1, (ht2b.trans_lt ht3T).le⟩ h2
    exact ht.ne this
  have ht2 : t1 < ψ₂ (e σ').1 := by
    refine lt_of_le_of_ne ht2a fun h => ?_
    rw [← h, ← h1] at h2
    have := hA ⟨(hb₁ _).1, (hr2b.trans_lt hr3T).le⟩ ⟨hr0.trans hr01.le, hr1.le⟩ h2
    exact hr2.ne' this
  refine ⟨_, ⟨hr2, hr2b.trans_lt hr3T⟩, _, ⟨ht2, ht2b.trans_lt ht3T⟩, ?_⟩
  rw [harcA, harcB]
  exact key σ σ'

/-! ### Stopped lines -/

theorem firstTime_mem (c : Curve) (S : Set Sph) : c.firstTime S ∈ I :=
  ⟨le_csInf ⟨1, mem_insert _ _⟩ (by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]),
    csInf_le ⟨0, by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]⟩ (mem_insert _ _)⟩

/-- A simple stopped curve has positive stopping time and the curve is injective up to it. -/
theorem of_through_simple {c : Curve} {S : Set Sph} (h : (c.through S).Simple) :
    0 < c.firstTime S ∧ InjOn c.run (Icc 0 (c.firstTime S)) := by
  have hT := firstTime_mem c S
  set T := c.firstTime S with hTdef
  have hrun : ∀ s ∈ I, (c.through S).run s = c.run (T * s) := fun s hs => N1_1.part_run c hT hs
  have h0 : 0 < T := by
    refine lt_of_le_of_ne hT.1 fun h0 => ?_
    have : (0 : ℝ) = 1 := h ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by
      rw [hrun 0 ⟨le_rfl, zero_le_one⟩, hrun 1 ⟨zero_le_one, le_rfl⟩, ← h0, zero_mul, zero_mul])
    exact zero_ne_one this
  refine ⟨h0, fun x hx y hy he => ?_⟩
  have hd : ∀ z ∈ Icc (0 : ℝ) T, z / T ∈ I ∧ T * (z / T) = z := fun z hz =>
    ⟨⟨div_nonneg hz.1 h0.le, (div_le_one h0).2 hz.2⟩, mul_div_cancel₀ _ h0.ne'⟩
  have := h (hd x hx).1 (hd y hy).1 (by
    rw [hrun _ (hd x hx).1, hrun _ (hd y hy).1, (hd x hx).2, (hd y hy).2, he])
  have := congrArg (T * ·) this
  simpa only [(hd x hx).2, (hd y hy).2] using this

theorem through_image {c : Curve} {S : Set Sph} {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (c.through S).run '' Icc p q = c.run '' Icc (c.firstTime S * p) (c.firstTime S * q) := by
  have hT := firstTime_mem c S
  rw [← Set.image_mul_left_Icc hT.1 hpq, image_image]
  exact image_congr fun s hs => N1_1.part_run c hT ⟨hp.trans hs.1, hs.2.trans hq⟩

/-! ### Boundary lines of one field -/

/-- **I3.** Two boundary lines of one field at one angle, stopped where one likes: if the stopped
curves are simple, a common arc is followed by a further common arc. -/
theorem noBranch_lines {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x x' θ : ℝ) :
    ∀ᵐ h ∂b.law, ∀ S S' : Set Sph, ((b.line k x θ h).through S).Simple →
      ((b.line k x' θ h).through S').Simple →
      ∀ p0 p q0 q : ℝ, 0 ≤ p0 → p0 < p → p < 1 → 0 ≤ q0 → q0 < q → q < 1 →
        ((b.line k x θ h).through S).run '' Icc p0 p =
          ((b.line k x' θ h).through S').run '' Icc q0 q →
        ((b.line k x θ h).through S).run p0 = ((b.line k x' θ h).through S').run q0 →
        ∃ u ∈ Ioc p 1, ∃ v ∈ Ioc q 1,
          ((b.line k x θ h).through S).run '' Icc p u =
            ((b.line k x' θ h).through S').run '' Icc q v := by
  have hm := N42_1WordField.steps_mean_spec hb
  have hB : IsGFFWithBoundaryData b.law id b.value b.changes :=
    N42_1WordField.gffLaw_boundary b.changes.finite_toSet hm
  have hmi : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have : IsProbabilityMeasure b.law :=
    N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  have hline : ∀ y : ℝ, BoundaryLine k b y θ b.law id (fun h => b.line k y θ h) := fun y => by
    obtain ⟨η, ζ, hF, he⟩ := N27_3.ae_line_flow hk hb y θ
    exact ⟨(N6_3Line.aemeasurable_completed hk.1 hF).congr (he.mono fun _ h => h.symm), η, ζ, hF, he⟩
  obtain ⟨η₁, η₂, ζ₁, ζ₂, h₁, h₂, hae⟩ := N5_2.ae_noMeeting_or_merge' hk hb hB
    (N5_2.word_ordered b k x θ) (N5_2.word_ordered b k x' θ) (hline x) (hline x')
  filter_upwards [hae, N5_2.ae_agree hk hb hB h₁ h₂] with h hh hag
  obtain ⟨hA, hB', reg₁, reg₂, -⟩ := hh
  intro S S' hS hS' p0 p q0 q hp0 hp hp1 hq0 hq hq1 hM h0
  obtain ⟨hT, hinj⟩ := of_through_simple hS
  obtain ⟨hT', hinj'⟩ := of_through_simple hS'
  have hT1 := (firstTime_mem (b.line k x θ h) S).2
  have hT1' := (firstTime_mem (b.line k x' θ h) S').2
  set T := (b.line k x θ h).firstTime S with hTdef
  set T' := (b.line k x' θ h).firstTime S' with hT'def
  have hne : ∀ (c : Curve) (τ : ℝ), 0 < τ → InjOn c.run (Icc 0 τ) → ∃ a b : ℝ, c.run a ≠ c.run b :=
    fun c τ hτ hi => ⟨0, τ, fun he => hτ.ne (hi ⟨le_rfl, hτ.le⟩ ⟨hτ.le, le_rfl⟩ he)⟩
  obtain ⟨ψ₁, m₁, bd₁, s₁, r₁⟩ := exists_clock reg₁ (hA ▸ hne _ T hT hinj)
  obtain ⟨ψ₂, m₂, bd₂, s₂, r₂⟩ := exists_clock reg₂ (hB' ▸ hne _ T' hT' hinj')
  have hA' : b.line k x θ h = completedTrace (η₁ h) (ζ₁ h) := hA
  have hB'' : b.line k x' θ h = completedTrace (η₂ h) (ζ₂ h) := hB'
  rw [← hA'] at r₁
  rw [← hB''] at r₂
  have hp' : p0 ≤ p := hp.le
  have hq' : q0 ≤ q := hq.le
  rw [through_image hp0 hp' hp1.le, through_image hq0 hq' hq1.le, ← hTdef, ← hT'def] at hM
  have h0' : (b.line k x θ h).run (T * p0) = (b.line k x' θ h).run (T' * q0) := by
    have e1 : ((b.line k x θ h).through S).run p0 = (b.line k x θ h).run (T * p0) :=
      N1_1.part_run _ (firstTime_mem _ _) ⟨hp0, hp'.trans hp1.le⟩
    have e2 : ((b.line k x' θ h).through S').run q0 = (b.line k x' θ h).run (T' * q0) :=
      N1_1.part_run _ (firstTime_mem _ _) ⟨hq0, hq'.trans hq1.le⟩
    rw [← e1, ← e2]
    exact h0
  have mlt : ∀ {τ a c : ℝ}, 0 < τ → a < c → τ * a < τ * c := fun hτ h => mul_lt_mul_of_pos_left h hτ
  have htop : ∀ {τ a : ℝ}, 0 < τ → a < 1 → τ * a < τ := fun hτ h => by
    simpa using mlt hτ h
  obtain ⟨r2, hr2, t2, ht2, harc⟩ := extend_common m₁ bd₁ s₁ r₁ m₂ bd₂ s₂ r₂ hag hT1 hT1' hinj hinj'
    (mul_nonneg hT.le hp0) (mlt hT hp) (htop hT hp1) (mul_nonneg hT'.le hq0) (mlt hT' hq)
    (htop hT' hq1) hM h0'
  have hu : p < r2 / T ∧ r2 / T ≤ 1 :=
    ⟨by rw [lt_div_iff₀ hT, mul_comm]; exact hr2.1, (div_le_one hT).2 hr2.2.le⟩
  have hv : q < t2 / T' ∧ t2 / T' ≤ 1 :=
    ⟨by rw [lt_div_iff₀ hT', mul_comm]; exact ht2.1, (div_le_one hT').2 ht2.2.le⟩
  refine ⟨r2 / T, hu, t2 / T', hv, ?_⟩
  rw [through_image (hp0.trans hp') hu.1.le hu.2, through_image (hq0.trans hq') hv.1.le hv.2,
    ← hTdef, ← hT'def, mul_div_cancel₀ _ hT.ne', mul_div_cancel₀ _ hT'.ne']
  exact harc

/-! ### Start and trace of a boundary line -/

theorem translate_injective' (a : ℂ) : Function.Injective (translate a) := by
  intro p q h
  have e : ∀ x : Sph, translate (-a) (translate a x) = x := by
    intro x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg pt (by ring : z + a + -a = z)
  rw [← e p, ← e q, h]

theorem graph_facts {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ H ∂w.field k, (graphPath k w H).start = pt 0 ∧ (graphPath k w H).trace ⊆ closure half := by
  have hpath := N14_1.pathOf_graphPath hk hw (N14_1.hasLawOn_id (w.field k))
  have hreg : ∀ᵐ z ∂paired k w, z.1.start = pt 0 ∧ z.1.trace ⊆ closure half := by
    refine ae_of_ae_map (μ := paired k w) measurable_fst.aemeasurable
      (p := fun c : Curve => c.start = pt 0 ∧ c.trace ⊆ closure half) ?_
    rw [N15_6.paired_fst hk hw]
    have hstart := N4_3Start.ae_start hk hw (PathMeasurable.aemeasurable_path hk hw)
    simpa only [realPt, Complex.ofReal_zero] using hstart.and (N3_2.ae_trace hk hw)
  have hFG := (N15_6.fieldGraph_graphPath hk hw).2
  have h' : ∀ᵐ z ∂paired k w, (graphPath k w z.2).start = pt 0 ∧
      (graphPath k w z.2).trace ⊆ closure half := by
    filter_upwards [hreg, hFG] with z hr hg
    rw [hg]
    exact hr
  rw [← hpath.2] at h'
  exact ae_of_ae_map hpath.1 h'

/-- The boundary line is the translate of the graph line of the translated field. -/
theorem line_graph {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) (x θ : ℝ) :
    ∃ h' : HField → HField, HasLawOn b.law h' ((b.word k x θ).field k) ∧
      ∀ g, b.line k x θ g = (graphPath k (b.word k x θ) (h' g)).map (translate x) := by
  have hm := N42_1WordField.steps_mean_spec hb
  have hB : IsGFFWithBoundaryData b.law id b.value b.changes :=
    N42_1WordField.gffLaw_boundary b.changes.finite_toSet hm
  have hmi : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have : IsProbabilityMeasure b.law :=
    N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  obtain ⟨η, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk hb (x := x) (θ := θ) hB
  obtain ⟨h', hT, -, hP⟩ := N5_2Fin.flow_path hk hF
    (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have hh' : ∀ g, h' g = pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) g := fun g =>
    N5_2.translate_eq_pullAdd (hT g)
  refine ⟨h', ⟨measurable_snd.aemeasurable.comp_aemeasurable hP.1, ?_⟩, fun g => ?_⟩
  · rw [← N37_3.paired_snd hk (N5_2.word_ordered b k x θ), ← hP.2,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP.1]
    rfl
  · rw [hh']
    rfl

theorem ae_start_trace {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) (x θ : ℝ) :
    ∀ᵐ g ∂b.law, (b.line k x θ g).start = pt (x : ℂ) ∧ (b.line k x θ g).trace ⊆ closure half := by
  obtain ⟨h', hlaw, hline⟩ := line_graph hk hb x θ
  have hae := graph_facts hk (N5_2.word_ordered b k x θ)
  rw [← hlaw.2] at hae
  filter_upwards [ae_of_ae_map hlaw.1 hae] with g hg
  have hT' := N30_2Trace.continuous_translate (x : ℂ)
  refine ⟨?_, ?_⟩
  · rw [hline]
    refine (N6_3Fin.map_start_of hT' _).trans ?_
    rw [hg.1]
    exact congrArg pt (zero_add _)
  · rw [hline, N30_2Trace.trace_map _ hT']
    refine (image_mono hg.2).trans ((image_closure_subset_closure_image hT').trans
      (closure_mono ?_))
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z + x, ?_, rfl⟩
    have h : 0 < z.im := hz
    show 0 < (z + (x : ℂ)).im
    simpa using h

/-- A curve of the closed half plane which starts inside a half disc stays there for a while. -/
theorem firstTime_pos {c : Curve} {x a ε : ℝ} (hs : c.start = pt (x : ℂ))
    (htr : c.trace ⊆ closure half) (hx : |x + a| < ε) :
    0 < c.firstTime (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + a‖ < ε})ᶜ := by
  set U : Set Sph := pt '' Metric.ball (-(a : ℂ)) ε with hU
  have hUo : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have h0 : c.run 0 ∈ U := by
    refine ⟨x, ?_, hs.symm⟩
    rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real]
    exact hx
  have hmem : c.run ⁻¹' U ∈ 𝓝[I] (0 : ℝ) :=
    (N1_2.continuousOn_run c 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin (hUo.mem_nhds h0)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hmem
  refine (lt_min hδ one_pos).trans_le (le_csInf (insert_nonempty _ _) ?_)
  rintro y (rfl | ⟨hy, hout⟩)
  · exact min_le_right _ _
  by_contra hlt
  have hlt' := not_le.1 hlt
  have hyU : c.run y ∈ U := by
    refine hsub ⟨?_, hy⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hy.1]
    exact hlt'.trans_le (min_le_left _ _)
  obtain ⟨z, hz, he⟩ := hyU
  have hcl : (pt z : Sph) ∈ closure half := he ▸ htr ⟨y, hy, rfl⟩
  have him : 0 ≤ z.im := by
    have h1 : z ∈ closure {w : ℂ | 0 < w.im} := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
      exact hcl
    rwa [Complex.closure_setOf_lt_im] at h1
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
  exact hout ⟨z, ⟨him, hz⟩, he⟩

/-- **I4.** Two exits of one boundary line from half discs about its root start at the root and
begin with the same arc. -/
theorem start_lines {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) (x θ : ℝ) :
    ∀ᵐ h ∂b.law, ∀ a ε a' ε' : ℝ, |x + a| < ε → |x + a'| < ε' →
      ((b.line k x θ h).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + a‖ < ε})ᶜ).run 0 = pt (x : ℂ) ∧
      ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        ((b.line k x θ h).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + a‖ < ε})ᶜ).run '' Icc 0 u =
          ((b.line k x θ h).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + a'‖ < ε'})ᶜ).run '' Icc 0 v := by
  filter_upwards [ae_start_trace hk hb x θ] with h hh a ε a' ε' hx hx'
  set c := b.line k x θ h with hc
  set S : Set Sph := (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + a‖ < ε})ᶜ with hS
  set S' : Set Sph := (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + a'‖ < ε'})ᶜ with hS'
  have hT : 0 < c.firstTime S := firstTime_pos hh.1 hh.2 hx
  have hT' : 0 < c.firstTime S' := firstTime_pos hh.1 hh.2 hx'
  set T := c.firstTime S with hTdef
  set T' := c.firstTime S' with hT'def
  set τ := min T T' with hτ
  have hτ0 : 0 < τ := lt_min hT hT'
  have hu : τ / T ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hτ0 hT, (div_le_one hT).2 (min_le_left _ _)⟩
  have hv : τ / T' ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hτ0 hT', (div_le_one hT').2 (min_le_right _ _)⟩
  refine ⟨?_, _, hu, _, hv, ?_⟩
  · refine (N1_1.part_run c (firstTime_mem c S) ⟨le_rfl, zero_le_one⟩).trans ?_
    rw [mul_zero]
    exact hh.1
  · rw [through_image le_rfl hu.1.le hu.2, through_image le_rfl hv.1.le hv.2, ← hTdef, ← hT'def,
      mul_zero, mul_zero, mul_div_cancel₀ _ hT.ne', mul_div_cancel₀ _ hT'.ne']

/-- **E1.** The line stopped in a half disc about its root is simple, when one side of its word
keeps cumulative weight above `-2`. -/
theorem simple_line {k : ℝ} (hk : ordinary k) {b : Steps} (hb : b.valid) (x θ : ℝ)
    (hready : (b.word k x θ).ready) {s : Side}
    (hopp : ∀ r : ℝ, 0 ≤ r → -2 < (b.word k x θ).cum s.opp r) :
    ∀ᵐ h ∂b.law, ∀ a ε : ℝ, |x + a| < ε →
      ((b.line k x θ h).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + a‖ < ε})ᶜ).Simple := by
  obtain ⟨h', hlaw, hline⟩ := line_graph hk.1 hb x θ
  have hsim := N7_4Fin.ae_simple_line hk hready hopp
  rw [← hlaw.2] at hsim
  filter_upwards [ae_of_ae_map hlaw.1 hsim, ae_start_trace hk.1 hb x θ] with h h1 h2 a ε hx
  have hL : (b.line k x θ h).Simple := by
    rw [hline]
    exact (ExtWangWuLevel.map_simple h1 (N30_2Trace.continuous_translate _)
      (translate_injective' _)).1
  exact N43_4Fin.part_simple hL (firstTime_pos h2.1 h2.2 hx) (firstTime_mem _ _).2

end IGBlueprint.Lib.N79Edges
