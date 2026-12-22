import IGBlueprint.S47RadialData
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N4_5

/-!
# A03: node 47.2 asks both directions of a bank to be ordinary rays

`exposedArc X s a` does not say in which direction `a` runs along the frontier: with the inverted
chart it is equivalent to `exposedArc X s.opp a.rev` (`exposedArc_rev`). So `originalPieces`
makes every subarc of `a` a directed piece of a ray of angle `s.θ`, and every subarc of `a.rev`
a directed piece of a ray of the other angle `s.opp.θ` in the same field
(`originalPieces_both`). The two rays then share an open physical arc, which node 31.5 excludes
("Two rays of different angles modulo 2π in the same ordinary field share no open physical arc").
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.DefectA03

theorem bijOn_exchange : BijOn exchange half half :=
  ⟨N17_2Raw.mapsTo_exchange_half, N7_1C.exchange_injective.injOn, fun x hx =>
    ⟨exchange x, N17_2Raw.mapsTo_exchange_half hx, N3_2.exchange_exchange x⟩⟩

theorem stripChart_exchange {f : SphereMap} {U : Region} {x y : Sph} (hf : StripChart f U x y) :
    StripChart (f ∘ exchange) U y x := by
  obtain ⟨⟨⟨⟨hH, hU, hbij, -, hdiff⟩, hcont⟩, hf0, hf1⟩, hinj⟩ := hf
  have hcont' : ContinuousOn (f ∘ exchange) (closure half) :=
    hcont.comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange
  refine ⟨⟨⟨⟨hH, hU, hbij.comp bijOn_exchange, hcont'.mono subset_closure,
    fun z hz hne => ?_⟩, hcont'⟩, ?_, ?_⟩,
    hinj.comp N7_1C.exchange_injective.injOn N17_2Raw.mapsTo_exchange⟩
  · have hzH : z ∈ QuantumZipper.H := N4_5.mem_H_of_pt hz
    have hne0 : ∀ w ∈ QuantumZipper.H, w ≠ 0 := by
      rintro w hw rfl
      exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hw)
    have hnear : ∀ᶠ w in 𝓝 z, localCoord (f ∘ exchange) w = localCoord f (-w⁻¹) := by
      filter_upwards [N4_5.isOpen_QH.mem_nhds hzH] with w hw
      show value (f (exchange (pt w))) = value (f (pt (-w⁻¹)))
      rw [N6_3.exchange_pt (hne0 w hw)]
    have hz' : pt (-z⁻¹) ∈ half := by
      rw [← N6_3.exchange_pt (hne0 z hzH)]
      exact N17_2Raw.mapsTo_exchange_half hz
    have hne' : f (pt (-z⁻¹)) ≠ pole := by
      rw [← N6_3.exchange_pt (hne0 z hzH)]
      exact hne
    have hd := hdiff _ hz' hne'
    have hc : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) z :=
      (differentiableAt_inv (hne0 z hzH)).neg
    have hcc : DifferentiableAt ℂ (localCoord f ∘ fun w : ℂ => -w⁻¹) z :=
      DifferentiableAt.comp z (g := localCoord f) hd hc
    exact hcc.congr_of_eventuallyEq hnear
  · show f (exchange (pt 0)) = y
    rw [N7_1C.exchange_zero]
    exact hf1
  · show f (exchange pole) = x
    rw [N7_1C.exchange_pole]
    exact hf0

theorem exchange_realPt {t : ℝ} (ht : t ≠ 0) : exchange (realPt t) = realPt (-t⁻¹) := by
  show exchange (pt (t : ℂ)) = pt ((-t⁻¹ : ℝ) : ℂ)
  rw [N6_3.exchange_pt (Complex.ofReal_ne_zero.2 ht)]
  push_cast
  rfl

theorem image_exchange_ray (s : Side) : exchange '' s.opp.physicalRay = s.physicalRay := by
  have key : ∀ (s : Side) (t : ℝ), t ∈ s.opp.ray → exchange (realPt t) ∈ s.physicalRay := by
    intro s t ht
    have h0 : 0 < s.opp.sign * t := ht
    have hne : t ≠ 0 := by
      rintro rfl
      simp at h0
    rw [exchange_realPt hne]
    refine ⟨_, ?_, rfl⟩
    cases s
    · have h1 : 0 < t := by simpa [Side.opp, Side.sign] using h0
      show 0 < (-1 : ℝ) * -t⁻¹
      have := inv_pos.2 h1
      linarith
    · have h1 : t < 0 := by simpa [Side.opp, Side.sign] using h0
      show 0 < (1 : ℝ) * -t⁻¹
      have := inv_lt_zero.2 h1
      linarith
  have ho : s.opp.opp = s := by cases s <;> rfl
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact key s t ht
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨exchange (realPt t), key s.opp t (by rwa [ho]), N3_2.exchange_exchange _⟩

theorem bank_exchange (f : SphereMap) (s : Side) : bank (f ∘ exchange) s.opp = bank f s := by
  unfold bank
  rw [image_comp, image_exchange_ray]

theorem openTrace_simple {c : Curve} (hc : c.Simple) :
    c.openTrace = c.trace \ {c.start, c.finish} := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, ?_⟩
    rintro (h | h)
    · exact ht.1.ne' (hc (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ h)
    · exact ht.2.ne (hc (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ h)
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · rintro rfl
      exact h (Or.inl rfl)
    · rintro rfl
      exact h (Or.inr rfl)

theorem openTrace_rev {c : Curve} (hc : c.Simple) : c.rev.openTrace = c.openTrace := by
  rw [openTrace_simple hc, openTrace_simple (N14_1.simple_rev hc), N31_6.start_rev,
    N31_6.finish_rev, N14_1.trace_rev_eq, pair_comm]

/-- **The definition does not fix the direction of the arc.** -/
theorem exposedArc_rev {X : Curve} {s : Side} {a : Curve} (h : exposedArc X s a) :
    exposedArc X s.opp a.rev := by
  obtain ⟨h1, h2, h3, U, f, hf, hb, hU, B, hB, h4, h5⟩ := h
  refine ⟨N14_1.simple_rev h1, ?_, ?_, U, f ∘ exchange, ?_, ?_, hU, B, hB, ?_, h5⟩
  · rwa [N14_1.trace_rev_eq]
  · rwa [N14_1.trace_rev_eq]
  · rw [N31_6.start_rev, N31_6.finish_rev]
    exact stripChart_exchange hf
  · rw [bank_exchange, openTrace_rev h1]
    exact hb
  · rwa [openTrace_rev h1]

/-- The directed ray pieces that `originalPieces` asks for. -/
def rayPiece (K : ℝ) (w : Word) (u : ℂ) (z : ℕ → ℂ) (g : HField) (s : Side) (c : Curve) : Prop :=
  let k := dual K
  let G := centeredOut k g
  ∃ i n, let Y := halfRay k s.θ (w.outerSteps K) (z i) G
         let b := (Ray.geometry hWin (z i) Y n).map (roundOut u)
         ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1, b.part r t = c

/-- An exposed arc has to be a piece of a ray of one angle in its own direction and of a ray of
the other angle in the opposite direction, both in the same field. -/
theorem originalPieces_both {K : ℝ} {w : Word} {u : ℂ} {z : ℕ → ℂ} {g : HField} {X : Curve}
    (H : originalPieces K w u z g X) {s : Side} {a : Curve} (h : exposedArc X s a) :
    ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo p 1,
      rayPiece K w u z g s (a.part p q) ∧ rayPiece K w u z g s.opp (a.rev.part p q) :=
  fun p hp q hq => ⟨H s a h p hp q hq, H s.opp a.rev (exposedArc_rev h) p hp q hq⟩

end IGBlueprint.Lib.DefectA03

#print axioms IGBlueprint.Lib.DefectA03.originalPieces_both
