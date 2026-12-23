import IGBlueprint.Lib.N79_1FedConFld

/-!
# `ContactStep` of node 79.1: the two laws in the half disc of the edge

`law_transfer`: almost sure properties of the restricted field of the steps `b` hold for the pulled-back field of the word, with no measurability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedCon

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (Cht Back)
open IGBlueprint.Lib.N79_1PosSta (halfDisc_eq)
open IGBlueprint.Lib.N79_1Edge (halfBall)
open IGBlueprint.AnnularCut (halfDisc)

variable {Υ Φ : ℂ → ℂ} {a : ℂ → ℝ} {x₀ δ c ε q v : ℝ}

/-- The argument is bounded in a smaller half disc. -/
theorem arg_bound (hB : Back Υ Φ a x₀ δ c ε) : ∃ B, ∀ z ∈ points (halfDisc c (3 / 2 * ε)), |a z| ≤ B := by
  have hε := hB.pos
  set A := points (halfDisc c (2 * ε)) with hA
  set K : Set ℂ := closedBall (((-c : ℝ) : ℂ)) (3 / 2 * ε) ∩ {z : ℂ | 0 ≤ z.im} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hn : ∀ z ∈ K, ‖z + c‖ < 2 * ε := fun z hz => by
    have h1 := hz.1
    rw [mem_closedBall, dist_eq_norm, Complex.ofReal_neg, sub_neg_eq_add] at h1
    linarith
  have hKA : K ⊆ closure A := fun z hz => by
    rcases (show 0 ≤ z.im from hz.2).eq_or_lt with h0 | h0
    · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h0])
      have h1 := hn z hz
      rw [e] at h1 ⊢
      rw [hA, halfDisc_eq]
      refine N79_1Edge.mem_closure_halfBall ?_
      rwa [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, ← sub_neg_eq_add] at h1
    · exact subset_closure (mem_disc.2 ⟨h0, hn z hz⟩)
  have hlim : ∀ z ∈ K, ∃ y, Tendsto a (𝓝[A] z) (𝓝 y) := fun z hz => by
    rcases (show 0 ≤ z.im from hz.2).eq_or_lt with h0 | h0
    · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h0])
      have h1 := hn z hz
      rw [e] at h1 ⊢
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h1
      exact ⟨0, hB.zero _ h1⟩
    · exact ⟨a z, hB.lift.1 z (mem_disc.2 ⟨h0, hn z hz⟩)⟩
  obtain ⟨B, hB'⟩ := hKc.exists_bound_of_continuousOn (continuousOn_extendFrom hKA hlim)
  refine ⟨B, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := mem_disc.1 hz
  have hzK : z ∈ K := ⟨by rw [mem_closedBall, dist_eq_norm, Complex.ofReal_neg, sub_neg_eq_add]; exact h2.le, h1.le⟩
  have h3 := hB' z hzK
  rwa [extendFrom_eq (hKA hzK) (hB.lift.1 z (mem_disc.2 ⟨h1, hn z hzK⟩)), Real.norm_eq_abs] at h3

theorem pull_equiv {b₀ b : Steps} (hb₀ : b₀.valid) (hb : b.valid) (hC : Cht Υ x₀ δ) (hB : Back Υ Φ a x₀ δ c ε)
    (h₀ : ∀ x : ℝ, |x - x₀| < δ → x ∉ b₀.changes ∧ b₀.value x = v) (h₁ : ∀ x ∉ b.changes, b.value x = v) :
    Equivalent (b₀.law.map (coordField (halfDisc c ε) Φ a (chi q))) (b.law.map (restrictField (halfDisc c ε))) := by
  have hε := hB.pos
  obtain ⟨hM₀, ⟨B₀, hB₀⟩, hl₀⟩ := N25_6Fin.mean_spec hb₀
  obtain ⟨hM, ⟨B₁, hB₁⟩, hl⟩ := N25_6Fin.mean_spec hb
  obtain ⟨B₂, hB₂⟩ := arg_bound hB
  obtain ⟨d1, i1, m1⟩ := back_conf hC hB
  have hin : ∀ {z : ℂ}, z ∈ points (halfBall (-c) (3 / 2 * ε)) → 0 < z.im ∧ ‖z + c‖ < 2 * ε := fun {z} hz => by
    rw [← halfDisc_eq] at hz
    exact ⟨(mem_disc.1 hz).1, by have := (mem_disc.1 hz).2; linarith⟩
  have hsub : points (halfBall (-c) (3 / 2 * ε)) ⊆ {ζ : ℂ | ‖ζ + c‖ < 2 * ε} := fun z hz => (hin hz).2
  have hreal : ∀ t : ℝ, |t - -c| < 3 / 2 * ε → |t + c| < 2 * ε := fun t ht => by rw [sub_neg_eq_add] at ht; linarith
  have hnear : ∀ t : ℝ, |t + c| < 2 * ε → ∀ᶠ z in 𝓝[H] (t : ℂ), z ∈ points (halfDisc c (2 * ε)) := fun t ht => by
    have h3 : ∀ᶠ ζ : ℂ in 𝓝 (t : ℂ), ‖ζ + c‖ < 2 * ε := ((continuous_id.add continuous_const).norm.tendsto (t : ℂ)).eventually_lt_const (by
      show ‖(t : ℂ) + c‖ < 2 * ε
      rwa [← Complex.ofReal_add, Complex.norm_real])
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with ζ h4 h5 using mem_disc.2 ⟨h5, h4⟩
  rw [halfDisc_eq]
  refine N79_1Edge.equivalent_halfBall (x := -c) (ρ := 3 / 2 * ε) (ε := ε) (σ := chi q) (U := hWin) (m := b₀.mean) (M := b.mean) (a := a)
    (f := Φ) hε (by linarith) b.changes.finite_toSet ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩, LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl⟩ hM₀ (d1.mono hsub) (i1.mono hsub)
    (fun z hz => m1 z (hin hz).2 (hin hz).1) ?_ hM ?_ ?_ ?_
  · exact N4_1.harmonicOnNhd_lift (halfBall _ _).isOpen (d1.mono hsub)
      ⟨hB.lift.1.mono fun z hz => mem_disc.2 (hin hz), fun z hz => hB.lift.2 z (mem_disc.2 (hin hz))⟩
  · intro t ht K hK hKc
    obtain ⟨s, -, e, hc⟩ := back_real hC hB (hreal t ht)
    have hn : Φ t ∉ K := fun h => by
      have h1 : 0 < (Φ t).im := hK h
      rw [e, Complex.ofReal_im] at h1
      exact lt_irrefl _ h1
    exact nhdsWithin_le_nhds (hc.eventually (hKc.isClosed.isOpen_compl.mem_nhds hn))
  · refine ⟨B₀ + |chi q| * B₂ + B₁, fun z hz => ?_⟩
    have h1 := hB₀ _ (m1 z (hin hz).2 (hin hz).1)
    have h2 := hB₁ z (hin hz).1
    have h3 := hB₂ z (by rw [halfDisc_eq]; exact hz)
    have h4 : |chi q * a z| ≤ |chi q| * B₂ := by rw [abs_mul]; gcongr
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h4)) h2)
  · intro t ht htF
    have ht' := hreal t ht
    obtain ⟨s, hs, e, hc⟩ := back_real hC hB ht'
    obtain ⟨g1, g2⟩ := h₀ s hs
    have k1 : Tendsto Φ (𝓝[H] (t : ℂ)) (𝓝[H] (s : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨e ▸ hc.tendsto.mono_left nhdsWithin_le_nhds, (hnear t ht').mono fun z hz => ?_⟩
      exact m1 z (mem_disc.1 hz).2 (mem_disc.1 hz).1
    have k2 := (hl₀ s g1).comp k1
    have k3 : Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0) :=
      (hB.zero t ht').comp (tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds, hnear t ht'⟩)
    have k4 := (k2.sub (k3.const_mul (chi q))).sub (hl t htF)
    rw [g2, h₁ t htF, mul_zero, sub_zero, sub_self] at k4
    exact k4

theorem law_transfer {b₀ b : Steps} (hb₀ : b₀.valid) (hb : b.valid) (hC : Cht Υ x₀ δ) (hB : Back Υ Φ a x₀ δ c ε)
    (h₀ : ∀ x : ℝ, |x - x₀| < δ → x ∉ b₀.changes ∧ b₀.value x = v) (h₁ : ∀ x ∉ b.changes, b.value x = v)
    {P : Fld (halfDisc c ε) → Prop} (h : ∀ᵐ g ∂b.law, P (restrictField (halfDisc c ε) g)) :
    ∀ᵐ g ∂b₀.law, P (coordField (halfDisc c ε) Φ a (chi q) g) := by
  have hε := hB.pos
  have := HalfDiscLine.prob_steps hb
  have s1 : StandardBorelSpace (Fld (halfDisc c ε)) := LQGMetric.standardBorelSpace_distOn _
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨d1, i1, m1⟩ := back_conf hC hB
  have h2 : ∀ ζ ∈ points (halfDisc c ε), 0 < ζ.im ∧ ‖ζ + c‖ < 2 * ε := fun ζ hζ =>
    ⟨(mem_disc.1 hζ).1, by have := (mem_disc.1 hζ).2; linarith⟩
  have hm : Measurable (coordField (halfDisc c ε) Φ a (chi q) : HField → _) := N79Transfer.measurable_pull (d1.mono fun ζ hζ => (h2 ζ hζ).2)
    (i1.mono fun ζ hζ => (h2 ζ hζ).2) (fun ζ hζ => m1 ζ (h2 ζ hζ).2 (h2 ζ hζ).1)
    (continuousOn_const.mul (hB.lift.1.mono fun ζ hζ => mem_disc.2 (h2 ζ hζ)))
  exact ae_of_ae_map hm.aemeasurable ((pull_equiv (q := q) hb₀ hb hC hB h₀ h₁).1.ae_le
    (N79_1Image.ae_map_of_standard (N79Transfer.measurable_restrict (disc_le c ε)).aemeasurable h))

end IGBlueprint.Lib.N79_1FedCon
