import IGBlueprint.Lib.N79_1FedSndAsm
import IGBlueprint.Lib.N79_1FedRepJoi
import IGBlueprint.Lib.N79_1FedTrnTop

/-!
# Second line of node 79.1: the transfer between the kernel, the disk field and the field of the edge

`ae_disk`: what holds for almost every disk field of the reference holds for the field of the kernel at the word of either line.
`edge_transferS`, `edged_allS`: `edge_transfer_ref` and `edged_all` for either line. `line_graphS`: the geometry of the line, with the start `strt I s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Trw

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedSnd
open IGBlueprint.Lib.N79_1PosSta (edgeSteps_spec)
open IGBlueprint.Lib.N79_1RulCal (Edged ae_held)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N79_1Clo (lineIn_spec ae_lineIn)

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {s : Bool} {R : Radial} {A : Curve} {L : CircleWord → Measure DiskPair}

/-- The height of the start of the line `s`. -/
def strt (I : AnnularCut) (s : Bool) : ℝ := if s then I.force else I.driver

theorem mid_mem (hx : x ∈ Ioo 0 I.modulus) : mid I x ∈ Ioo 0 I.modulus := by
  unfold mid; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩

/-- **Almost sure properties of the disk field.** -/
theorem ae_disk (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (s : Bool) {P : DiskField → Prop} (h : ∀ᵐ φ ∂refLaw p I, P φ) :
    ∀ᵐ y ∂L (refWordAt p I s), P y.2 := by
  rw [← snd_law p I hp hI hs ht hL s] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

/-- **Almost sure properties of the half-plane field hold for the field of the edge**, for either line. -/
theorem edge_transferS (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (s : Bool) {c ε : ℚ} (h0 : 0 < ε)
    (hε : 2*(ε : ℝ) < min π I.modulus) (hεx : (ε : ℝ) < mid I x)
    {P : Fld (halfDisc c ε) → Prop} (h : ∀ᵐ g ∂(I.edgeSteps p c ε).law, P (restrictField (halfDisc c ε) g)) :
    ∀ᵐ y ∂L (refWordAt p I s), ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 →
      P (I.edgeField p h c ε) := by
  have h0' : (0 : ℝ) < ε := by exact_mod_cast h0
  have := HalfDiscLine.prob_steps (edgeSteps_spec p I (c : ℝ) ε).1
  have s1 : StandardBorelSpace (Fld (halfDisc (c : ℝ) ε)) := LQGMetric.standardBorelSpace_distOn _
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have k1 := N79_1Image.ae_map_of_standard (N79Transfer.measurable_restrict (N79_1FedCon.disc_le c ε)).aemeasurable h
  have k2 := ae_of_ae_map (readHalf_meas hI ht hε).aemeasurable ((half_equiv (c := (c : ℝ)) hp hI hs ht h0' hε).1.ae_le k1)
  filter_upwards [ae_disk hp hI hs ht hL s k2] with y hy h' hh
  rw [edge_is_read hp hI hs ht (mid_mem hx) hε hεx hh]
  exact hy

/-- **The lines of the edge under the reference law**, from the rational heights and from the start. -/
theorem edged_allS (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I)
    (hx : x ∈ Ioo 0 I.modulus) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (s : Bool) :
    ∀ᵐ z ∂L (refWordAt p I s), ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) z.2 →
      ∀ (c ε : ℚ) (y : ℝ), 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → |y - c| < ε → (y = strt I s ∨ ∃ x : ℚ, y = x) →
        ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s)).ready → Edged p I s c ε y (I.edgeField p h c ε) := by
  have one : ∀ (c ε : ℚ) (y : ℝ), 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → |y - c| < ε →
      ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s)).ready → ∀ᵐ z ∂L (refWordAt p I s), ∀ h : Fld I.window,
        restrictField (collar I (mid I x)) h = toCollar p I (mid I x) z.2 → Edged p I s c ε y (I.edgeField p h c ε) := fun c ε y h0 hε hεx hy hW => by
    refine edge_transferS hp hI hs ht hx hL s h0 hε hεx ?_
    filter_upwards [ae_held hp.1 (edgeSteps_spec p I c ε).1 hW, (lineIn_spec hp hy hW).2, ae_lineIn hp hy hW] with g ⟨Y, g1, g2⟩ g3 g4
    exact ⟨g, Y, rfl, g1, by rw [g3, g2], g4⟩
  have k1 : ∀ᵐ z ∂L (refWordAt p I s), ∀ c ε : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x →
      (|strt I s - c| < ε → ((I.edgeSteps p c ε).word p.q (-strt I s) (pathAngle p s)).ready →
        ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) z.2 → Edged p I s c ε (strt I s) (I.edgeField p h c ε)) ∧
      ∀ y : ℚ, |(y : ℝ) - c| < ε → ((I.edgeSteps p c ε).word p.q (-(y : ℝ)) (pathAngle p s)).ready →
        ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) z.2 → Edged p I s c ε y (I.edgeField p h c ε) := by
    simp only [ae_all_iff, eventually_and]
    intro c ε h1 h2 h3
    exact ⟨fun h4 h5 => one c ε _ h1 h2 h3 h4 h5, fun y h4 h5 => one c ε y h1 h2 h3 h4 h5⟩
  filter_upwards [k1] with z hz h hh c ε y h1 h2 h3 h4 h5 h6
  rcases h5 with rfl | ⟨y', rfl⟩
  · exact (hz c ε h1 h2 h3).1 h4 h6 h hh
  · exact (hz c ε h1 h2 h3).2 y' h4 h6 h hh

/-- **The reference line has the geometry of a graph line** of the strip, for either line,  of width `x`. -/
theorem line_graphS (hx : 0 < x) (hA : RefLineAt I x R s A) : Graph x A ((strt I s : ℂ) * Complex.I) := by
  obtain ⟨h1, h2, -, h4, ⟨w, hw, h5⟩, h6, -⟩ := hA
  have hw : w.re = x := hw
  have first := (N79_1Cross.firstTime_eq_one A (QLines.level x)).1 h6
  have pts : ∀ t ∈ Icc (0:ℝ) 1, ∃ z : ℂ, A.run t = pt z ∧ 0 ≤ z.re := fun t ht => by
    rcases h4 ⟨t, ht, rfl⟩ with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · exact ⟨z, e.symm, (show z.re ∈ Ioo 0 I.modulus from hz).1.le⟩
    · exact ⟨z, e.symm, (show z.re = 0 from hz).ge⟩
  have hst : A.run 0 = pt ((strt I s : ℂ) * Complex.I) := h2
  have hfi : A.run 1 = pt w := h5.symm
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc : ContinuousOn (fun t => (value (A.run t)).re) (Icc 0 1) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuousOn_iff]
    exact (N60_4Fin.run_cont A).continuousOn.congr fun t ht => by obtain ⟨z, hz, -⟩ := pts t ht; show pt (value _) = _; rw [hz]; rfl
  have at_ : ∀ t ∈ Icc (0:ℝ) 1, (value (A.run t)).re = x → t = 1 := fun t ht e => by
    obtain ⟨z, hz, -⟩ := pts t ht
    refine first t ht ?_
    rw [hz] at e ⊢
    exact ⟨z, e, rfl⟩
  have e0 : (value (A.run 0)).re = 0 := by rw [hst, N79_1Cross.value_pt]; simp
  have le : ∀ t ∈ Icc (0:ℝ) 1, (value (A.run t)).re ≤ x := fun t ht => by
    by_contra hn
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc_right ht.2)) (show x ∈ Icc _ _ from ⟨by rw [e0]; exact hx.le, (not_le.1 hn).le⟩)
    have h7 := at_ r ⟨hr.1, hr.2.trans ht.2⟩ hr'
    have h8 : t = 1 := le_antisymm ht.2 (h7 ▸ hr.2)
    rw [h8, hfi, N79_1Cross.value_pt, hw] at hn
    exact hn le_rfl
  refine ⟨⟨h1, ?_, ?_, e0, ?_, hx.le, fun t ht _ => ⟨?_, le t ht⟩⟩, ?_, ?_, at_⟩
  · show A.run 0 ≠ _; rw [hst]; exact N79_1Cross.pt_ne _
  · show A.run 1 ≠ _; rw [hfi]; exact N79_1Cross.pt_ne _
  · show (value (A.run 1)).re = x; rw [hfi, N79_1Cross.value_pt, hw]
  · obtain ⟨z, hz, h7⟩ := pts t ht; rw [hz]; exact h7
  · rintro ⟨t, ht, e⟩
    obtain ⟨z, hz, -⟩ := pts t ht
    exact N79_1Cross.pt_ne z (hz.symm.trans e)
  · show value (A.run 0) = _; rw [hst]; rfl

end IGBlueprint.Lib.N79_1Trw
