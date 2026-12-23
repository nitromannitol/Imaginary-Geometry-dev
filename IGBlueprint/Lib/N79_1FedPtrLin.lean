import IGBlueprint.Lib.N79_1FedPtrSid
import IGBlueprint.Lib.N79_1FedPtrEvt
import IGBlueprint.Lib.N79_1FedPtrAsm
import IGBlueprint.Lib.N79_1FedRwlTop
import IGBlueprint.Lib.N79_1FedRwa
import IGBlueprint.Lib.N79_1FedRwb
import IGBlueprint.Lib.N79_1FedRwc
import IGBlueprint.Lib.N79_1FedPdsArc
import IGBlueprint.Lib.N79_1CloMrk

/-!
# `RawFlatS` of node 79.1

`linePartS : LinePartS` is the proof of `N79_1FedRwl.linePart` with `same_side`: the given line and the line of the constant data are chords of the half-plane which
have a common arc at the contact, so their roots are on the same side of it. `rawFlatS : RawFlatS`, the exact text of `N79_1FedPteTxt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedPtr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1FedRwf (Inner)
open IGBlueprint.Lib.N79_1FedRwl
open IGBlueprint.Lib.N79_1FedPsd (flat flatLine Reader)
open IGBlueprint.Lib.N79_1FedCon (stepsOf stepsOf_valid steps_word)
open IGBlueprint.AnnularCut (halfDisc)

variable {q : ℝ}

/-- The lines of a field in the half disc are pieces of chords of the half-plane. -/
def Chords (q v : ℝ) (c ε : ℚ) (G : Fld (halfDisc c ε)) : Prop :=
  ∀ y : ℚ, |(y : ℝ) - c| < ε → ((flat v).word q (-(y : ℝ)) 0).ready → ∃ N : Curve, N.Simple ∧ N.run 0 = pt ((-(y : ℝ) : ℝ) : ℂ) ∧ N.run 1 = pole ∧
    N.trace ⊆ closure half ∧ realPt (-(y : ℝ) + 1) ∉ N.trace ∧ realPt (-(y : ℝ) - 1) ∉ N.trace ∧ (flatLine q v c ε y G).subarc N

theorem flat_chords (hq : flowing q) (v : ℝ) (c ε : ℚ) : ∀ᵐ h ∂(flat v).law, Chords q v c ε (restrictField (halfDisc c ε) h) := by
  refine ae_all_iff.2 fun y => ?_
  by_cases h : |(y : ℝ) - c| < ε ∧ ((flat v).word q (-(y : ℝ)) 0).ready
  swap
  · exact Eventually.of_forall fun g h1 h2 => absurd ⟨h1, h2⟩ h
  have hv := N79_1FedRwl.flat_valid v
  filter_upwards [(flat_spec hq v h.1 h.2).2, (N79_1FedPds.flat_facts hq h.2).2, N79_1Clo.ae_miss hq hv h.2 (y := -(y : ℝ) + 1) (by linarith),
    N79_1Clo.ae_miss hq hv h.2 (y := -(y : ℝ) - 1) (by linarith)] with g g1 g2 g3 g4 _ _
  have miss : ∀ x : ℝ, (∀ τ ∈ Ico (0:ℝ) 1, ((flat v).line q (-(y : ℝ)) 0 g).run τ ≠ realPt x) → realPt x ∉ ((flat v).line q (-(y : ℝ)) 0 g).trace := by
    rintro x hx ⟨τ, hτ, e⟩
    rcases hτ.2.eq_or_lt with h1 | h1
    · rw [h1, g2.2.1] at e; exact OnePoint.infty_ne_coe _ e
    · exact hx τ ⟨hτ.1, h1⟩ e
  refine ⟨_, g2.1, g2.2.2.1, g2.2.1, g2.2.2.2, miss _ g3, miss _ g4, ?_⟩
  rw [g1]
  have h0 := (N37_3.firstTime_mem ((flat v).line q (-(y : ℝ)) 0 g) (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + ((c : ℝ) : ℂ)‖ < ε})ᶜ)
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, _, h0, rfl⟩

/-- The geometry of the line of a legal word. -/
theorem chord_facts (hq : flowing q) {w : Word} (hw : w.legal) : ∀ᵐ k ∂paired q w, k.1.run 0 = pt 0 ∧ k.1.run 1 = pole ∧ k.1.trace ⊆ closure half ∧
    realPt 1 ∉ k.1.trace ∧ realPt (-1) ∉ k.1.trace := by
  have hr := N5_2.ready_of_legal hw
  have h1 : ∀ᵐ c ∂chordal q w, c.run 0 = pt 0 ∧ c.run 1 = pole ∧ c.trace ⊆ closure half ∧ realPt 1 ∉ c.trace ∧ realPt (-1) ∉ c.trace := by
    filter_upwards [N4_5I.C3a q w ⟨hq.1, hq.2.le⟩ hr hw, N79_1RulMrk.ae_point ⟨hq.1, hq.2.le⟩ hr (x := 1) one_ne_zero,
      N79_1RulMrk.ae_point ⟨hq.1, hq.2.le⟩ hr (x := -1) (by norm_num)] with c c1 c2 c3
    have hne : ∀ x : ℝ, c.finish ≠ realPt x := fun x e => OnePoint.infty_ne_coe _ (c1.2.2.1.symm.trans e)
    exact ⟨c1.2.1, c1.2.2.1, c1.2.2.2.1, fun h => hne _ (c2 h), fun h => hne _ (c3 h)⟩
  rw [← N15_6.paired_fst hq.1 hr.1] at h1
  exact ae_of_ae_map measurable_fst.aemeasurable h1

/-- **One line in the half-plane, read by an `Inner` chart, with the side of the root.** -/
theorem linePartS : LinePartS := by
  intro q hq V hV w hw v c ε Φ a I hdat
  obtain ⟨w', hw', hpp, hcl⟩ := clean hq hw
  have hd := fun (x : ℝ) (hx : |x + c| < 2 * (ε : ℝ)) => data_clean I hcl hdat hx
  rw [hpp]
  have hmap := (steps_word hq hw').2.1
  have hA := law_transfer (q := q) (stepsOf_valid q w') (flat_valid v) I (fun x hx => ⟨fun h => (hd x hx).2.1 (N42_1Fin.breaks_iff.1 h), (hd x hx).2.2⟩)
    (fun _ _ => rfl) (P := fun G => V c ε G = v ∧ Lines q v c ε G ∧ Chords q v c ε G) (((hV c ε (by exact_mod_cast I.pos)).2 v).and ((flat_big hq v c ε).and (flat_chords hq v c ε)))
  have hall := ae_of_ae_map measurable_snd.aemeasurable (hmap.symm ▸ hA)
  have hcon : ∀ᵐ k ∂paired q w', ∀ c₁ ε₁ : ℚ, (∃ x₀ δ : ℝ, Fit Φ a c ε c₁ ε₁ x₀ δ) →
      ∃ x₀ δ : ℝ, Fit Φ a c ε c₁ ε₁ x₀ δ ∧ Touch q v Φ a c ε c₁ ε₁ x₀ δ k := by
    refine ae_all_iff.2 fun c₁ => ae_all_iff.2 fun ε₁ => ?_
    by_cases h : ∃ x₀ δ : ℝ, Fit Φ a c ε c₁ ε₁ x₀ δ
    · obtain ⟨x₀, δ, hF⟩ := h
      filter_upwards [touch hq I hw' hd hF] with k hk _ using ⟨x₀, δ, hF, hk⟩
    · exact Eventually.of_forall fun k h' => absurd h' h
  filter_upwards [hall, hcon, N37_4Fin.path_offl hq (N5_2.ready_of_legal hw'), chord_facts hq hw'] with k ⟨h1, ⟨h2, h3⟩, h6⟩ h4 h5 h7
  refine ⟨h1, fun σ hσ x₁ hx hσe => ?_⟩
  obtain ⟨c₁, ε₁, g1, g2⟩ := fits I hx
  obtain ⟨x₀, δ, hF, hT⟩ := h4 c₁ ε₁ g2
  have hx2 : |x₁ + c| < 2 * (ε : ℝ) := by have := I.pos; linarith
  have e1 := pt_real I hx2
  have hm : Φ x₁ ∈ ball (x₀ : ℂ) δ := by
    obtain ⟨z, hz, e⟩ := hF.bck.cov x₁ (real_big (by have := hF.bck.pos; linarith))
    rw [← e, hF.bck.left z hz]; exact hz
  obtain ⟨y, y1, y2, u, v', u1, u2, u3, u4, hR⟩ := hT σ hσ (Φ x₁).re (by rw [hσe, ← e1])
    (by rwa [e1, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hm)
    (by rw [← e1, back_left I (real_big hx2)]; exact real_big g1)
  have y3 := near_mono hF.small y1
  have hN := h2 y y3 y2
  have hs := h3 c₁ ε₁ y y1 hF.small y2
  rw [restrict_coord I hF.small] at hs
  have hNt : (flatLine q v c ε y (coordField (halfDisc c ε) Φ a (chi q) k.2)).trace ⊆ pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ ≤ ε} := fun x hx => by
    obtain ⟨ζ, hζ, rfl⟩ := hN.near hx
    obtain ⟨z, e, hz⟩ := N79_1Clo.half_mem (hN.half hx) (OnePoint.coe_ne_infty ζ)
    obtain rfl := OnePoint.coe_injective e
    exact ⟨ζ, ⟨hz, by rwa [mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hζ⟩, rfl⟩
  have hRN : N79_1Fed.Runs (back Φ c ε) x₀ δ k.1 (flatLine q v c ε y (coordField (halfDisc c ε) Φ a (chi q) k.2)) u v' := ⟨hR.1, N63_1Fin.subarc_trans hR.2 hs⟩
  obtain ⟨N, n1, n2, n3, n4, n5, n6, n7⟩ := h6 y y3 y2
  have hsd : 0 < (Φ x₁).re * (x₁ + y) := same_side hF.cht h5.1 h7.1 h7.2.1 h7.2.2.1 h7.2.2.2.1 h7.2.2.2.2 n1 n2 n3 n4 n5 n6 u1 u4 ⟨u2, u3⟩ ⟨hRN.1, N63_1Fin.subarc_trans hRN.2 n7⟩
    (by rw [hσe, ← e1]) (by rwa [e1, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hm) (by rw [← e1]; exact back_left I (real_big hx2))
  exact ⟨y, y3, y2, hsd, hNt, traces I hF h5.1 hN.simple hNt hx hσe u1 u2 u3 u4 hRN⟩

/-- **The line of angle 0 given the line of another angle, for steps with one constant, with the side of the root.** -/
theorem rawFlatS : N79_1FedPte.RawFlatS :=
  rawFlatS_of_parts N79_1FedRwc.chartPart N79_1FedRwb.branchPart IGBlueprint.Lib.N79_1FedRwa.arcPart linePartS eventPartS

end IGBlueprint.Lib.N79_1FedPtr
