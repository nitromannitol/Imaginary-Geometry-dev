import IGBlueprint.Lib.N47_2FinFilHol
import IGBlueprint.Lib.N47_2FinFilCmp
import IGBlueprint.Lib.N19_1CorField
import IGBlueprint.Lib.N33_1FinFil
import IGBlueprint.Lib.N33_1FinArMain
import InteractingSLE.Spec.Supplement.GW1LaterR51

/-!
# Node 47.2, FillStep: the holes of a chord of a legal word, for `8 ≤ K`

`frame_unholed`: in a frame of safe data the counterflow fills every component between its two walks (node 19.2 in the components), so its
holes lie beyond the walks and are open to the real line. `chord_unholed`: the same for the chord of any legal word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2Fin.Fil

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint.Lib.N15_1 (walksPast walk_right walk_left)
open IGBlueprint.Lib.N17_1Fin (lam_pos dual_dual)

variable {K : ℝ} {b : Steps} {w : Word} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

/-- **The counterflow fills the components between its walks**, given the walks. -/
theorem frame_fill (hK : 8 ≤ K) (hl : Safe K b) (F : N17_1Fin.Frame K b w P h X E) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P (walksPast (dual K) b E) ω₀,
      ∀ V ∈ betweenComponents (boundaryWalkSet (dual K) b E .right ω₀) (boundaryWalkSet (dual K) b E .left ω₀),
        V ⊆ counterflowCompletedRange (X ω).W := by
  have hK4 : 4 < K := by linarith
  have hk := N15_1.dual_pos hK4
  have hk4 := N15_1.dual_lt_four hK4
  have hζ : ∀ᵐ ω ∂P, (X ω).life = ⊤ := F.live.mono fun _ hl => hl.2.1
  have hE1 := fun s hs => And.left (F.hist s hs)
  have hE2 := fun s hs => And.right (F.hist s hs)
  filter_upwards [IsCenteredCounterflowDriver.componentKernels hk hk4 b.value b.changes F.valid F.gff F.flow hζ E hE1 hE2,
    GW4Fix.ae_walkConnectorHeightBounds N2_3.theorem13 hk hk4 F.valid F.gff F.flow hζ hE1 hE2 true,
    GW4Fix.ae_walkConnectorHeightBounds N2_3.theorem13 hk hk4 F.valid F.gff F.flow hζ hE1 hE2 false,
    GW1X.walkConnectorSideRegStatement_of_theorem13 N2_3.theorem13 (dual K) hk hk4 b.value b.changes F.valid P h F.gff _ _ F.flow hζ
      E hE1 hE2, F.front hK4] with ω₀ hcomp hR hL hside ⟨L, R, _, eL, eR⟩
  set ν := condExpKernel P (walksPast (dual K) b E) ω₀ with hν
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hclR : IsClosed (boundaryWalkSet (dual K) b E .right ω₀) := eR ▸ N9_8.isClosed_finiteTrace R
  have hclL : IsClosed (boundaryWalkSet (dual K) b E .left ω₀) := eL ▸ N9_8.isClosed_finiteTrace L
  have hopen : ∀ V ∈ betweenComponents (boundaryWalkSet (dual K) b E .right ω₀) (boundaryWalkSet (dual K) b E .left ω₀),
      IsOpen V := fun V hV => GW4Reg.isOpen_of_mem_betweenComponents hclR hclL hV
  refine (ae_ball_iff (N15_1.countable_between hopen)).2 ?_
  rw [walk_right, walk_left] at hopen ⊢
  choose! cs hcs using hcomp.1
  obtain ⟨ℓ, hC, WC, ζC, hdata, -⟩ := hcomp.2 cs hcs
  intro V hV
  obtain ⟨-, -, ⟨bC, JC, hbC, hbd, hgC⟩, hWC, htr⟩ := hdata V hV
  have hfil : (N19_1Cor.cfW K ⟨bC, JC⟩).filling K :=
    comp_bounds hK4 hl rfl rfl hR hL hside.1 hside.2 (hcs V hV) (hopen V hV) hbC hbd
  obtain ⟨q1, q2, q3⟩ := N19_1Cor.gen_counter hK4 (b := ⟨bC, JC⟩) hbC hgC hfil.1 hWC
  have h1 := N33_1Fin.trace_half' N33_1Fin.fills hK hfil
  rw [← q2] at h1
  filter_upwards [htr, q3, ae_of_ae_map q1 h1] with ω h2 ⟨_, r, hr, hrW, hr0, hrp⟩ h3
  rw [hrp] at h3
  exact trav_fill (hopen V hV) (hcs V hV) hr hr0 h3 (hrW ▸ h2.2)

/-- **The holes of the counterflow are open to the real line.** -/
theorem frame_unholed (hK : 8 ≤ K) (hl : Safe K b) (F : N17_1Fin.Frame K b w P h X E) :
    ∀ᵐ ω ∂P, Unholed ((X ω).path.map exchange) := by
  have hK4 : 4 < K := by linarith
  have hcm : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have hS : MeasurableSet {ω | Unholed ((F.meas.mk _ ω).map exchange)} :=
    (hcm.comp F.meas.measurable_mk) measurable_unholed
  have h1 : ∀ᵐ ω ∂P, ω ∈ {ω | Unholed ((F.meas.mk _ ω).map exchange)} := by
    refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := walksPast (dual K) b E) hS.compl.nullMeasurableSet ?_
    filter_upwards [frame_fill hK hl F, N15_1.fixed_walks F.hist,
      CondKernelAe.ae_ae_condExpKernel (m := walksPast (dual K) b E) (F.front hK4),
      CondKernelAe.ae_ae_condExpKernel (m := walksPast (dual K) b E) F.live,
      CondKernelAe.ae_ae_condExpKernel (m := walksPast (dual K) b E) F.meas.ae_eq_mk] with ω₀ h1 h2 h3 h4 h5
    filter_upwards [h1, h2, h3, h4, h5] with ω h1 ⟨h2, h2'⟩ ⟨L, R, f, fL, fR⟩ h4 h5
    show Unholed ((F.meas.mk _ ω).map exchange)
    rw [← h5]
    rw [← h2, ← h2', ← fL, ← fR, ← h4.completed] at h1
    refine unholed_of fun z hz => ?_
    by_cases hc : z ∈ ((X ω).path.map exchange).finiteTrace
    · exact Or.inl hc
    refine Or.inr ?_
    by_cases hr : z ∈ rightSideOf R.finiteTrace
    · rw [← f.sideR] at hr
      obtain ⟨-, x, -, h6, h7⟩ := hr
      exact ⟨x, h6, h7⟩
    by_cases hl' : z ∈ leftSideOf L.finiteTrace
    · rw [← f.sideL] at hl'
      obtain ⟨-, x, -, h6, h7⟩ := hl'
      exact ⟨x, h6, h7⟩
    have hLs : L.trace ⊆ _ := f.order.2.2.2.2.2.2.2.2.1.1
    have hRs : R.trace ⊆ _ := f.order.2.2.2.2.2.2.2.2.2.1.1
    have hz' : z ∈ QuantumZipper.H \ (R.finiteTrace ∪ L.finiteTrace) :=
      ⟨hz, fun h => h.elim (fun h => hc (hRs h)) fun h => hc (hLs h)⟩
    exact absurd (h1 _ ⟨z, hz', hr, hl', rfl⟩ (mem_connectedComponentIn hz')) hc
  filter_upwards [h1, F.meas.ae_eq_mk] with ω h2 h3
  rw [h3]; exact h2

/-- The data of a legal word are safe. -/
theorem safe_outS (hK : 4 < K) (hw : w.legal) : Safe K (N19_1Cor.outS K w) := by
  have hK0 : 0 < K := by linarith
  have hlp := lam_pos hK0
  have hchi := N17_1Fin.chi_crit hK0
  constructor
  · intro ξ hξ _
    have h1 : 0 < -ξ⁻¹ := neg_pos.2 (inv_lt_zero.2 hξ)
    rw [N19_1Cor.outS_neg hξ, N19_1Cor.heights_right hw.1 h1.le, hchi]
    have := hw.2 .right _ h1.le
    nlinarith
  · intro ξ hξ hm
    have h1 : -ξ⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hξ)
    have h2 : -ξ⁻¹ ∉ w.marks := fun h => hm (by
      rw [← N7_1H.coe_marksF] at h
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, h, by rw [inv_neg, inv_inv, neg_neg]⟩))
    rw [N19_1Cor.outS_pos hξ, N19_1Cor.heights_left hw.1 h1 h2, hchi]
    have := hw.2 .left (-(-ξ⁻¹)) (by linarith)
    nlinarith

/-- **The holes of a chord of a legal word are open to the real line.** -/
theorem chord_unholed (hK : 8 ≤ K) (hw : w.legal) : ∀ᵐ c ∂chordal K w, Unholed (c.map exchange) := by
  have hK4 : 4 < K := by linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨ho, hch⟩ := N19_1Cor.outW_facts hK0 hw.1
  have hleg : (N19_1Cor.outW K w).legal := ⟨ho, fun s r hr => by rw [N19_1Cor.outW_cum hK0 hw.1 s hr]; exact hw.2 s r hr⟩
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := N17_1Fin.exists_frame hK4 (b := N19_1Cor.outS K w) N19_1Cor.outS_valid hleg rfl
  rw [← hch, ← F.law]
  exact (ae_map_iff F.meas ((N61_1.measurable_cmap N17_2Rev.continuous_exchange) measurable_unholed)).2
    (frame_unholed hK (safe_outS hK4 hw) F)

end IGBlueprint.Lib.N47_2Fin.Fil
