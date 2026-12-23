import IGBlueprint.Lib.N53_1FinFloDefs
import IGBlueprint.Lib.N63_3FinCCap
import IGBlueprint.Lib.N63_3FinWal

/-!
# Node 53.1: a contact of a flow path with the line

`tst`: the graph test which asks for good stages. `Vis`: the path `β` of the half-plane comes at the time `t` to the point `x₀` of the line;
a chart `d` of the
half-plane near `x₀` carries the line to the ray `A` and the path to the ray `C` of the angle `φ`, and the contact is one of 62.8.
`Vis.sgn`: if the path leaves the
line, the height difference is positive on the side of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N63_3Fin (Rcn seat_rcn)

variable {k φ : ℝ} {S : Set Sample}

/-- The local pairs of good stages. -/
def tst (k : ℝ) (S : Set Sample) : GraphTest := fun w =>
  {y | ∃ X g, StageGoodD k S w X g ∧ (w, (X.path, g)) ∈ S ∧ y = (X.path.through (outerCircle 1), restrictField (hCap 2) g)}

theorem tst_sub (w : Word) : tst k S w ⊆ testOf S w := by
  rintro _ ⟨X, g, -, h, rfl⟩; exact ⟨X.path, g, h, rfl⟩

/-- **The test is usual.** -/
theorem usual_tst (hk : flowing k) (hS : Carrier k S) : usualGraph k (tst k S) := by
  intro w hw
  have hr := N5_2.ready_of_legal hw
  have : IsProbabilityMeasure (paired k w) := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  have : IsProbabilityMeasure (coupled k w) := N4_1.isProbabilityMeasure_coupled hk.1 hw.1
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (hCap 2)) := LQGMetric.standardBorelSpace_distOn _
  have hm : Measurable fun x : Curve × HField => (x.1.through (outerCircle 1), restrictField (hCap 2) x.2) :=
    ((N37_3.measurable_through (N24_1Fin.isClosed_outer 1)).comp measurable_fst).prodMk
      ((N2_3R.measurable_restrictField (N24_1Fin.hCap_le_hWin _)).comp measurable_snd)
  refine ae_map_std hm ?_
  obtain ⟨E, -, h1, h2⟩ := stageStepD hk S hS
  have h3 : ∀ᵐ x ∂paired k w, ∃ X g, StageGoodD k S w X g ∧ x = (X.path, g) := by
    have hsc : StandardBorelSpace N2_3.StageCode := N2_3.standardBorelSpace_stageCode
    have hstd : N22_1Fin.StdAe (coupled k w) := ⟨N2_3.StageCode × HField, inferInstance, inferInstance, fun p => (N2_3.code p.1, p.2), fun p => (N2_3.decode p.1, p.2),
      (N2_3.measurable_code.comp measurable_fst).prodMk measurable_snd, (N2_3.measurable_decode.comp measurable_fst).prodMk measurable_snd, by
        filter_upwards [N2_3.ae_decode_coupled hk.1 hw.1] with x hx
        exact Prod.ext hx rfl⟩
    refine N27_3Fin.ae_map_std hstd (N4_1.aemeasurable_pathPair hk.1 hw.1) ?_
    filter_upwards [h1 w hr] with x hx
    exact ⟨x.1, x.2, h2 _ hx, rfl⟩
  filter_upwards [h3, hS.2.2 w hr] with x ⟨X, g, h4, e⟩ h5
  subst e
  exact ⟨X, g, h4, h5, rfl⟩

/-- A contact of the path `β` with the line, seen in the plane. -/
structure Vis (k φ : ℝ) (S : Set Sample) (h : HField) (β : ℝ → ℂ) (t s₀ s₁ x₀ : ℝ) {U : Window} (T₀ : Fld U) (d : Receiver) (A C : Passage)
    (s' t' : ℝ) (O : Window) (σ : ℝ → ℝ) : Prop where
  rcn : Rcn U d A x₀ s'
  side : 0 < d.s.sign * x₀
  field : restrictField d.cap h = coordField d.cap (localCoord d.F) d.arg (chi k) T₀
  offset : C.offset = -(φ * chi k)
  pathA : IsPath A
  pathC : IsPath C
  lt : s₀ < t
  le : t ≤ s₁
  at_ : β t = x₀
  time : σ t = t'
  contβ : ContinuousOn β (Icc s₀ s₁)
  cont : ContinuousOn σ (Icc s₀ s₁)
  mono : StrictMonoOn σ (Icc s₀ s₁)
  mem : ∀ r ∈ Icc s₀ s₁, pt (β r) ∈ d.rim ∧ σ r ∈ C.I ∧ d.F (pt (β r)) = pt (C.pos (σ r))
  Ole : O ≤ U
  Omem : A.pos s' ∈ points O
  fresh : A.freshAt C s' t'
  rule : A.rule C k s' t'
  bankA : Banked k T₀ A s'
  bankC : ∀ᶠ r in 𝓝 t', Banked k T₀ C r
  land : LandBankE k (tst k S) (restrictField O T₀) A C s' t'

variable {h : HField} {β : ℝ → ℂ} {t s₀ s₁ x₀ s' t' : ℝ} {U O : Window} {T₀ : Fld U} {d : Receiver} {A C : Passage} {σ : ℝ → ℝ}

theorem Vis.cut (V : Vis k φ S h β t s₀ s₁ x₀ T₀ d A C s' t' O σ) {v₀ v₁ : ℝ} (h0 : v₀ ∈ Ico s₀ t) (h1 : v₁ ∈ Icc t s₁) :
    Vis k φ S h β t v₀ v₁ x₀ T₀ d A C s' t' O σ :=
  have hs : Icc v₀ v₁ ⊆ Icc s₀ s₁ := Icc_subset_Icc h0.1 h1.2
  { V with lt := h0.2, le := h1.1, contβ := V.contβ.mono hs, cont := V.cont.mono hs, mono := V.mono.mono hs, mem := fun r hr => V.mem r (hs hr) }

/-- The path seen from the point `x₀`. -/
theorem Vis.view (V : Vis k φ S h β t s₀ s₁ x₀ T₀ d A C s' t' O σ) {r : ℝ} (hr : r ∈ Icc s₀ s₁) :
    0 ≤ (β r).im ∧ C.pos (σ r) = seat d x₀ (β r - x₀) := by
  obtain ⟨h1, -, h2⟩ := V.mem r hr
  obtain ⟨z, h3, h4, -⟩ := N63_1Fin.rim_eq h1
  have h5 := pt_inj h3
  refine ⟨h5 ▸ h4, ?_⟩
  show _ = value (d.F (pt ((x₀ : ℂ) + (β r - x₀))))
  rw [add_sub_cancel, h2]; rfl

/-- Close to the time `t` the path is in a small half disc. -/
theorem Vis.close (V : Vis k φ S h β t s₀ s₁ x₀ T₀ d A C s' t' O σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r ∈ Icc s₀ s₁, |r - t| < δ → β r - x₀ ∈ base ε := by
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 (V.contβ t ⟨V.lt.le, V.le⟩) ε hε
  refine ⟨δ, hδ, fun r hr hrt => ⟨by simpa using (V.view hr).1, ?_⟩⟩
  have h2 := h1 hr (by rwa [Real.dist_eq])
  rwa [V.at_, dist_eq_norm] at h2

/-- **The side of the path and the sign of the height difference.** -/
theorem Vis.sgn (V : Vis k φ S h β t s₀ s₁ x₀ T₀ d A C s' t' O σ) (ha : ∀ v > t, ∃ r ∈ Ioo t v, β r ∈ H)
    (hlt : t < s₁) : ∃ D, A.signed C k s' t' d.s.opp D ∧ 0 < d.s.opp.sign * D := by
  obtain ⟨r₁, hr₁, L, ρ, hS⟩ := seat_rcn V.rcn one_pos
  -- the height in a flattening
  have key : ∀ f : Flattening, f.straight A s' → ∃ δ > 0, ∀ r ∈ Icc s₀ s₁, |r - t| < δ → 0 ≤ f.height d.s.opp C (σ r) ∧
      (β r ∈ H → 0 < f.height d.s.opp C (σ r)) := fun f hf => by
    obtain ⟨r, hr, m, f1, -, f3⟩ := flat_turn hS hf
    obtain ⟨δ, hδ, h1⟩ := V.close hr.1
    refine ⟨δ, hδ, fun u hu hut => ?_⟩
    have hz := h1 u hu hut
    have h2 := (V.view hu).2
    have h3 : f.height d.s.opp C (σ u) = (flat d x₀ f (β u - x₀)).im := by
      rw [flat_im, Flattening.height, h2]
      cases d.s <;> simp [Side.opp, Side.sign]
    rw [h3]
    have h4 : β u ∈ H → 0 < (flat d x₀ f (β u - x₀)).im := fun h => (f3 _ hz).1 (by simpa using (show 0 < (β u).im from h))
    refine ⟨?_, h4⟩
    rcases (V.view hu).1.lt_or_eq with h | h
    · exact (h4 h).le
    · have e1 : β u - x₀ = (((β u).re - x₀ : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      have h5 := hz.2
      rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h5
      rw [e1]; exact (f1 _ h5).ge
  have mt : t ∈ Icc s₀ s₁ := ⟨V.lt.le, V.le⟩
  -- times of the ray are times of the path
  have back : ∀ᶠ u in 𝓝 t', ∃ r ∈ Icc s₀ s₁, σ r = u := by
    have h1 := V.mono ⟨le_rfl, V.lt.le.trans V.le⟩ mt V.lt
    have h2 := V.mono mt ⟨V.lt.le.trans V.le, le_rfl⟩ hlt
    rw [V.time] at h1 h2
    filter_upwards [Icc_mem_nhds h1 h2] with u hu
    exact intermediate_value_Icc (V.lt.le.trans V.le) V.cont hu
  have small : ∀ δ > 0, ∀ᶠ u in 𝓝 t', ∃ r ∈ Icc s₀ s₁, |r - t| < δ ∧ σ r = u := fun δ hδ => by
    have h1 : max s₀ (t - δ / 2) < t := max_lt V.lt (by linarith)
    have h2 : t < min s₁ (t + δ / 2) := lt_min hlt (by linarith)
    have hs : Icc (max s₀ (t - δ / 2)) (min s₁ (t + δ / 2)) ⊆ Icc s₀ s₁ := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have m1 := hs ⟨le_rfl, (h1.trans h2).le⟩
    have m2 := hs ⟨(h1.trans h2).le, le_rfl⟩
    have h3 := V.mono m1 mt h1; have h4 := V.mono mt m2 h2
    rw [V.time] at h3 h4
    filter_upwards [Icc_mem_nhds h3 h4] with u hu
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc (h1.trans h2).le (V.cont.mono hs) hu
    refine ⟨r, hs hr, ?_, e⟩
    rw [abs_lt]; constructor <;> linarith [hr.1, hr.2, le_max_right s₀ (t - δ / 2), min_le_right s₁ (t + δ / 2)]
  obtain ⟨⟨e, D, hsg⟩, hrl, -⟩ := V.rule
  have hsg' := hsg
  obtain ⟨⟨hla, hlc, hpos⟩, f, hf, hside, -⟩ := hsg'
  have he : e = d.s.opp := by
    obtain ⟨δ, hδ, h1⟩ := key f hf
    obtain ⟨u, hu, r, hr, hrt, rfl⟩ := (hside.2.and_eventually ((small δ hδ).filter_mono nhdsWithin_le_nhds)).exists
    have h2 := (h1 r hr hrt).1
    by_contra hne
    have h3 : e = d.s := by revert hne; cases e <;> cases d.s <;> simp [Side.opp]
    rw [h3] at hu
    unfold Flattening.height at hu h2
    cases hs : d.s <;> rw [hs] at hu h2 <;> simp only [Side.sign, Side.opp] at hu h2 <;> linarith
  subst he
  refine ⟨D, hsg, ?_⟩
  obtain ⟨-, -, c1, c2, -⟩ := hrl _ _ hsg
  rcases lt_trichotomy (d.s.opp.sign * D) 0 with h | h | h
  · exfalso
    obtain ⟨-, f', hf', -, h2⟩ := c1.1 h
    obtain ⟨δ, hδ, h1⟩ := key f' hf'
    obtain ⟨u, hu, r, hr, hrt, rfl⟩ := (h2.and_eventually ((small δ hδ).filter_mono nhdsWithin_le_nhds)).exists
    have h3 := (h1 r hr hrt).1
    unfold Flattening.height at hu h3
    cases hs : d.s <;> rw [hs] at hu h3 <;> simp only [Side.sign, Side.opp] at hu h3 <;> linarith
  · exfalso
    obtain ⟨u, hu, v, hv, hsu, htv, hag⟩ := c2.1 h
    obtain ⟨u', hu', τ, τ0, F⟩ := (N28_2Fin.sameOut_iff V.pathA V.pathC (N28_2Fin.localArc_mem hla) (N28_2Fin.localArc_mem hlc)).1
      ⟨u, hu, v, hv, hsu, htv, hag.1⟩
    obtain ⟨δ, hδ, h1⟩ := key f hf
    -- near the contact the ray runs along the wall
    obtain ⟨N, hN, -, hN0⟩ := hf.2.2
    have h4 : ∀ᶠ w in 𝓝[>] t', (f.F (C.pos w)).im = 0 := by
      obtain ⟨m, hm, hmN⟩ := (mem_nhdsGE_iff_exists_Icc_subset (a := s')).1 (mem_nhdsWithin_of_mem_nhds hN)
      have h5 : s' < min m u' := lt_min hm hu'
      have hs : Icc s' (min m u') ⊆ Icc s' u' := Icc_subset_Icc_right (min_le_right _ _)
      have h6 := F.mono ⟨le_rfl, hu'.le⟩ (hs ⟨h5.le, le_rfl⟩) h5
      rw [τ0] at h6
      filter_upwards [Ioo_mem_nhdsGT h6] with w hw
      obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc h5.le (F.cont.mono hs) (show w ∈ Icc (τ s') _ from ⟨by rw [τ0]; exact hw.1.le, hw.2.le⟩)
      rw [F.pos r (hs hr)]
      exact hN0 r (hmN ⟨hr.1, hr.2.trans (min_le_left _ _)⟩)
    have h7 : Tendsto σ (𝓝[>] t) (𝓝[>] t') := by
      have h8 : ∀ᶠ r in 𝓝[>] t, r ∈ Ioc t s₁ := Ioc_mem_nhdsGT hlt
      refine tendsto_nhdsWithin_iff.2 ⟨?_, h8.mono fun r hr => V.time ▸ V.mono mt ⟨V.lt.le.trans hr.1.le, hr.2⟩ hr.1⟩
      have h9 := V.cont t mt
      rw [ContinuousWithinAt, V.time] at h9
      exact h9.mono_left (nhdsWithin_le_of_mem (h8.mono fun r hr => ⟨V.lt.le.trans hr.1.le, hr.2⟩))
    obtain ⟨m, hm, hm'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := t)).1 (h7.eventually h4)
    obtain ⟨r, hr, hrH⟩ := ha (min m (min s₁ (t + δ))) (lt_min hm (lt_min hlt (by linarith)))
    have a1 := hr.2.trans_le (min_le_left _ _)
    have a2 := hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have a3 := hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have a4 : (f.F (C.pos (σ r))).im = 0 := hm' ⟨hr.1, a1⟩
    have a5 := (h1 r ⟨V.lt.le.trans hr.1.le, a2.le⟩ (by rw [abs_lt]; constructor <;> linarith [hr.1])).2 hrH
    rw [Flattening.height, a4, mul_zero] at a5
    exact lt_irrefl _ a5
  · exact h

end IGBlueprint.Lib.N53_1Fin
