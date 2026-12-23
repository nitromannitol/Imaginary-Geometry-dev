import IGBlueprint.Lib.N79_1PosShoFld
import IGBlueprint.Lib.N79_1PosShoCrv
import IGBlueprint.Lib.N79_1PosStaEnd
import IGBlueprint.Lib.N33_1FinBdWord
import IGBlueprint.Lib.N69_4FinUseRch

/-!
# Step 1a of 79.1, `ShortStep`: the reference half-plane

`line_zero`: the chord of the band is the line from 0 of the steps of its word. `ref_apart`: the image of the short line from `x₀` and the path of the
band do not branch, by `N79Edges.noBranch_lines` in the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSho

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N6_3Nest (semiNest semiNest_valid)
open IGBlueprint.Lib.N79_1PosSta
open IGBlueprint.Lib.N79_1Pos (turn bandWin mark goal ApartRays mouth)

/-- The steps of a word. -/
abbrev stepsW (k : ℝ) (w : Word) : Steps := ⟨w.heights k, w.breaks⟩

theorem root_paired {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) : paired k ((stepsW k w).word k 0 0) = paired k w := by
  refine N33_1FinBd.paired_eq_of_heights hk (N5_2.word_ordered _ _ _ _) hw (S := (w.breaks : Set ℝ)) (Finset.finite_toSet _) fun y hy => ?_
  have h0 : y ≠ 0 := fun h => hy (by rw [h]; simp [Word.breaks])
  rw [N5_2Fin.heights_value hk (breaks_valid k w) 0 0 h0 (by rw [add_zero]; exact hy), add_zero, zero_mul, add_zero]

/-- The second marginal is the law of the steps. -/
theorem snd_law {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) : (paired k w).map Prod.snd = (stepsW k w).law := by
  rw [← root_paired hk hw, N37_3.paired_snd hk (N5_2.word_ordered _ _ _ _), N42_1WordField.initial_word_law (breaks_valid k w) hk]

theorem line_zero {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) : ∀ᵐ x ∂paired k w, (stepsW k w).line k 0 0 x.2 = x.1 := by
  rw [← root_paired hk hw]
  filter_upwards [(N15_6.fieldGraph_graphPath hk (N5_2.word_ordered (stepsW k w) k 0 0)).2] with x hx
  have h1 : pullAdd hWin (fun z : ℂ => z + ((0 : ℝ) : ℂ)) (fun _ => 0 * chi k) x.2 = x.2 := by
    rw [pull_congr (g := fun z => z) (b := fun _ => 0) (fun z _ => by simp) (fun z _ => by simp) x.2,
      N27_5.pullAdd_id_gen le_rfl (fun _ => 0) (fun _ => rfl), N21_2.restrictField_self]
  show (graphPath k _ (pullAdd hWin _ _ x.2)).map (translate ((0 : ℝ) : ℂ)) = x.1
  rw [h1, hx]
  exact N15_8Fin.map_ident _ fun q => IGBlueprint.Lib.N69_4Use.translate_zero q

variable {I : AnnularCut} {p : PairParameters} {m : Bool → ℝ} {η : ℝ} {j : Bool} {T : N79_1Pos.Tube} {r y x₀ : ℝ} {G : ℂ → ℂ} {α : ℂ → ℝ}

theorem ref_apart (hp : p.good) (hT : T.fits p I m η j) (hI : 0 < I.modulus) (hη : 0 < η) (hr : 0 < r)
    (hx : T.chart (realPt x₀) = pt (y * Complex.I)) (hy : |y - mark I j| < 2 * η * I.modulus) (hG : Flat (seen T.chart x₀) r y G)
    (hin : ∀ z ∈ halfDisk 4, spin r y z ∈ N79_1Pos.band I m j (3 / 2 * η)) (hα : Lift (ball 0 4) G α) (hα0 : α 0 = 0)
    (hw : (rootWord p T x₀).ready) (hB : (flatB (rootWord p T x₀) G α).valid (semiNest 1)) {R : Fld Dw → Curve}
    (hR : ∀ᵐ x ∂paired p.q (rootWord p T x₀), R ((flatB (rootWord p T x₀) G α).localField (semiNest 1) p.q x.2) =
      (flatB (rootWord p T x₀) G α).segment (semiNest 1) x.1) :
    ∀ᵐ x ∂paired p.q T.word,
      ((R (bandTo p r y (T.read p (bandWin I m η j) x.2))).map (place r y)).trace ⊆ pt '' {w : ℂ | 0 ≤ w.re} ∧
      ApartRays ((R (bandTo p r y (T.read p (bandWin I m η j) x.2))).map (place r y)) (T.path I m η j x.1) := by
  have hq := hp.1.1
  have hTw := hT.2.2.2.1
  have hv := breaks_valid p.q T.word
  have hc := chart_at hT
  have hC := N79_1PosLan.cht_of hI hη hT
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hpl : Continuous (place r y) := aff_cont (scale_ne hr) _
  -- the facts of the line from `x₀`
  have hlaw := N79Transfer.field_law hq hv x₀ 0 hw
  have hpath := N14_1.pathOf_graphPath hq hw.1 (N14_1.hasLawOn_id ((rootWord p T x₀).field p.q))
  have hpath' : AEMeasurable (fun g => (graphPath p.q (rootWord p T x₀) g, g)) ((rootWord p T x₀).field p.q) ∧
    ((rootWord p T x₀).field p.q).map (fun g => (graphPath p.q (rootWord p T x₀) g, g)) = paired p.q (rootWord p T x₀) := hpath
  rw [← hpath'.2] at hR
  have h1 := ae_of_ae_map hlaw.1.1 (hlaw.1.2 ▸ (ae_of_ae_map hpath'.1 hR).and (ae_graph hp.1 hw))
  have h2 := N79Edges.noBranch_lines hp.1 hv x₀ 0 0
  have hall := h1.and h2
  rw [← snd_law hq hTw.1] at hall
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hall, line_zero hq hTw.1, ae_chord hp.1 hTw, N37_4Fin.path_offl hp.1 hTw]
    with x h3 h4 h5 h6
  obtain ⟨⟨e1, g1, g2, g3⟩, h7⟩ := h3
  set L := graphPath p.q (rootWord p T x₀) (N79Transfer.shift p.q x₀ 0 x.2) with hL
  have hline : (stepsW p.q T.word).line p.q x₀ 0 x.2 = L.map (translate (x₀ : ℂ)) := hlaw.2 x.2
  have hTc := N30_2Trace.continuous_translate (x₀ : ℂ)
  have hLt : (L.map (translate (x₀ : ℂ))).trace ⊆ closure half := by
    rw [N30_2Trace.trace_map _ hTc]
    rintro _ ⟨q, hq, rfl⟩
    exact trans_closure x₀ (g3 hq)
  have hLs : (L.map (translate (x₀ : ℂ))).Simple := (ExtWangWuLevel.map_simple g1 hTc (trans_inj x₀)).1
  -- no branching in the half-plane
  have thr : ∀ C : Curve, C.through ∅ = C := fun C => N6_3Fin.through_miss (disjoint_empty _)
  have hNB : N79_1Nest.NoBranch (L.map (translate (x₀ : ℂ))) x.1 := by
    have h8 := h7 ∅ ∅
    rw [thr, thr, hline, h4] at h8
    exact h8 hLs h6.1
  -- the short line is the image of the line from `x₀`
  have e2 : (R (bandTo p r y (T.read p (bandWin I m η j) x.2))).map (place r y) =
      ((L.map (translate (x₀ : ℂ))).map T.chart).through (place r y '' Arc) := by
    rw [root_field hT hI hη hr hx hy hG hin hα hα0 (rootWord p T x₀) x.2, e1,
      N17_2Chart.map_map hK hK g3 hTc.continuousOn (fun q => trans_closure x₀) hc.1.2]
    refine (launch_through (semiNest_valid one_pos) hB (F := seen T.chart x₀) (hc.1.2.comp hTc.continuousOn fun q => trans_closure x₀)
      (fun q hq => ?_) (aff_inj (scale_ne hr) _).injOn g2 g3).symm
    obtain ⟨z, rfl, z1, z2⟩ := outer_closed hq
    show seen T.chart x₀ (pt (G z)) = _
    rw [hG.back z (mem_ball_zero_iff.2 (by linarith)) z2]
    exact (place_pt _ _ _).symm
  refine ⟨?_, ?_⟩
  · have htr := N5_4.segment_trace_closed (semiNest_valid one_pos) hB g2 g3
    rw [root_field hT hI hη hr hx hy hG hin hα hα0 (rootWord p T x₀) x.2, e1, N30_2Trace.trace_map _ hpl]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, rfl, -, z2⟩ := outer_closed (htr hq)
    rw [place_pt]
    exact ⟨_, by show 0 ≤ (spin r y z).re; rw [spin_re]; exact mul_nonneg hr.le z2, rfl⟩
  · rw [e2]
    exact apart_map hK hc.1.2 hC.inj hLt h5.2 hLs h6.1 hNB _ _

end IGBlueprint.Lib.N79_1PosSho
