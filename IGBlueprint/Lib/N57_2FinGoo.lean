import IGBlueprint.Lib.N57_2FinWrd
import IGBlueprint.Lib.N57_2FinUnc
import IGBlueprint.Lib.N60_4FinCvr

/-!
# Node 57.2: the law of the cells in terms of their fields

`Gd μ d v C X`: under `μ` the field of the cell has the critical law and the piece of the path is its chord. `good_of`, `graphs_of`: with the independence of
the fields this is `coverGraphs`. `Gd.tr`: it goes over to the image cell.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (jointGraph)
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)
open IGBlueprint.Lib.N49_1Fin (Cu)

variable {K : ℝ}

/-- The law of the field and the chord of a cell. -/
structure Gd (K : ℝ) (μ : Measure HField) (d : RoundCell) (v : ℂ) (C : Chamber) (X : HField → Curve) : Prop where
  law : HasLawOn μ (d.coverField K v) (Jc K)
  chord : ∀ᵐ g ∂μ, C.piece (X g) = (Gc K (d.coverField K v g)).map (d.f ∘ exchange)

theorem Gc_half (hK : narrow K) : ∀ᵐ h ∂Jc K, (Gc K h).trace ⊆ closure half :=
  N47_2FinLaw.graph_half (by linarith [hK.1]) (crit_legal hK)

theorem good_of (hK : narrow K) {μ : Measure HField} {d : RoundCell} {v : ℂ} {w : Word} {C : Chamber} {X : HField → Curve}
    (hi : (d.projected v).inherits K w v) (hg : (d.projected v).genuine v = ∅) (h1 : HasLawOn μ (d.coverField K v) ((d.b.innerWord K).field K))
    (h2 : ∀ᵐ g ∂μ, tracesGap d K v C (X g) g) : Gd K μ d v C X := by
  obtain ⟨e1, e2⟩ := crit_field hK hi hg
  have e1' : (d.b.innerWord K).field K = Jc K := e1
  rw [e1'] at h1
  refine ⟨h1, ?_⟩
  rw [← h1.2] at e2
  filter_upwards [ae_of_ae_map h1.1 e2, h2] with g a1 a2
  exact a2.trans (congrArg (fun c : Curve => c.map (d.f ∘ exchange)) a1)

/-- The chart of a cell can be undone. -/
theorem undo {d : RoundCell} (hc : ContinuousOn d.f (closure half)) (hi : InjOn d.f (closure half)) {A : Curve} (hA : A.trace ⊆ closure half) :
    (A.map (d.f ∘ exchange)).map (exchange ∘ InverseOn d.f (closure half)) = A := by
  have hE : MapsTo exchange (closure half) (closure half) := N17_2Raw.mapsTo_exchange
  have hEc := N17_2Rev.continuous_exchange
  have h1 : ContinuousOn (d.f ∘ exchange) A.trace := (hc.comp hEc.continuousOn hE).mono hA
  have hcl : IsCompact (closure half) := isClosed_closure.isCompact
  have h2 : ContinuousOn (exchange ∘ InverseOn d.f (closure half)) ((d.f ∘ exchange) '' A.trace) := by
    refine hEc.comp_continuousOn ((N14_1.continuousOn_inverseOn hcl hc hi).mono ?_)
    rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hE (hA hx), rfl⟩
  rw [N60_4Fin.map_comp h1 h2]
  refine N60_4Fin.map_self fun x hx => ?_
  have h3 := N14_1.inverseOn_spec (f := d.f) (K := closure half) (⟨_, hE (hA hx), rfl⟩ : d.f (exchange x) ∈ d.f '' closure half)
  have h4 := hi h3.1 (hE (hA hx)) h3.2
  show exchange (InverseOn d.f (closure half) (d.f (exchange x))) = x
  rw [h4, N3_2.exchange_exchange]

theorem gap_ae (hK : narrow K) {μ : Measure HField} {d : RoundCell} {v : ℂ} {C : Chamber} {X : HField → Curve}
    (hc : ContinuousOn d.f (closure half)) (hj : InjOn d.f (closure half)) (hG : Gd K μ d v C X) :
    ∀ᵐ g ∂μ, d.inGap K v C (X g) g = (Gc K (d.coverField K v g), d.coverField K v g) := by
  have h1 := Gc_half hK
  rw [← hG.law.2] at h1
  filter_upwards [ae_of_ae_map hG.law.1 h1, hG.chord] with g a1 a2
  refine Prod.ext ?_ rfl
  show (C.piece (X g)).map _ = _
  rw [a2]
  exact undo hc hj a1

theorem law_comp {A B D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D] {μ : Measure A} {f : A → B} {F : B → D} {G : A → D}
    {ν : Measure B} {ρ : Measure D} (hf : HasLawOn μ f ν) (hF : Measurable F) (hp : ν.map F = ρ) (hk : ∀ᵐ g ∂μ, G g = F (f g)) : HasLawOn μ G ρ := by
  refine ⟨(hF.comp_aemeasurable hf.1).congr (hk.mono fun g hg => hg.symm), ?_⟩
  rw [Measure.map_congr hk, ← hp, ← hf.2, AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hf.1]
  rfl

theorem gap_law (hK : narrow K) {μ : Measure HField} {d : RoundCell} {v : ℂ} {w : Word} {C : Chamber} {X : HField → Curve}
    (hi : (d.projected v).inherits K w v) (hg : (d.projected v).genuine v = ∅) (hG : Gd K μ d v C X)
    (hk : ∀ᵐ g ∂μ, d.inGap K v C (X g) g = (Gc K (d.coverField K v g), d.coverField K v g)) :
    HasLawOn μ (fun g => d.inGap K v C (X g) g) (paired K (d.b.innerWord K)) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hp : (Jc K).map (fun f : HField => (Gc K f, f)) = paired K (d.b.innerWord K) :=
    (paired_graph hK0 (crit_legal hK).1).trans (crit_word hK hi hg).symm
  exact law_comp hG.law ((meas_Gc K).prodMk measurable_id) hp hk

theorem gap_trace (hK : narrow K) {μ : Measure HField} {d : RoundCell} {v : ℂ} {w : Word} {C : Chamber} {X : HField → Curve}
    (hi : (d.projected v).inherits K w v) (hg : (d.projected v).genuine v = ∅) (hG : Gd K μ d v C X) :
    ∀ᵐ g ∂μ, tracesGap d K v C (X g) g := by
  have h1 : ∀ᵐ h ∂Jc K, jointGraph ((K, d.b.innerWord K), h) = Gc K h := (crit_field hK hi hg).2
  rw [← hG.law.2] at h1
  filter_upwards [ae_of_ae_map hG.law.1 h1, hG.chord] with g a1 a2
  exact a2.trans (congrArg (fun c : Curve => c.map (d.f ∘ exchange)) a1.symm)

theorem gap_field (hK : narrow K) {μ : Measure HField} {d : RoundCell} {v : ℂ} {w : Word} {C : Chamber} {X : HField → Curve}
    (hi : (d.projected v).inherits K w v) (hg : (d.projected v).genuine v = ∅) (hG : Gd K μ d v C X) :
    HasLawOn μ (d.coverField K v) ((d.b.innerWord K).field K) := by
  have e : (d.b.innerWord K).field K = Jc K := (crit_field hK hi hg).1
  rw [e]; exact hG.law

/-- **The clauses of `coverGraphs`** from the fields. -/
theorem graphs_of (hK : narrow K) {μ : Measure HField} {w : Word} {v : ℂ} {Z : BankPair} {d : Chamber → RoundCell}
    (hc : Z.disks.Countable)
    (h : ∀ C ∈ Z.disks, (d C).coverValid K w v Z C ∧ ((d C).projected v).genuine v = ∅ ∧ Gd K μ (d C) v C (fullLift K w v))
    (hi : iIndepFun (fun C : Z.disks => (d C.val).coverField K v) μ) : coverGraphs K w v Z d μ := by
  have hin : ∀ C ∈ Z.disks, ((d C).projected v).inherits K w v := fun C hC => (h C hC).1.2.2.2.1
  have key : ∀ C ∈ Z.disks, ∀ᵐ g ∂μ, (d C).inGap K v C (fullLift K w v g) g = (Gc K ((d C).coverField K v g), (d C).coverField K v g) :=
    fun C hC => gap_ae hK (h C hC).1.1.1.1.1.2 (h C hC).1.1.1.2 (h C hC).2.2
  have hm : Measurable fun f : HField => (Gc K f, f) := (meas_Gc K).prodMk measurable_id
  have A1 : coverFields K w v Z d μ := ⟨fun C hC => ⟨(h C hC).1, gap_field hK (hin C hC) (h C hC).2.1 (h C hC).2.2⟩, hi⟩
  have A3 : ∀ᵐ g ∂μ, ∀ C ∈ Z.disks, tracesGap (d C) K v C (fullLift K w v g) g :=
    (ae_ball_iff hc).2 fun C hC => gap_trace hK (hin C hC) (h C hC).2.1 (h C hC).2.2
  have A4 : iIndepFun (fun C : Z.disks => fun g => (d C.val).inGap K v C.val (fullLift K w v g) g) μ := by
    have h1 := hi.comp (fun _ => fun f : HField => (Gc K f, f)) fun _ => hm
    exact h1.congr fun C => (key C.1 C.2).mono fun g hg => hg.symm
  exact ⟨A1, fun C hC => gap_law hK (hin C hC) (h C hC).2.1 (h C hC).2.2 (key C hC), A3, A4⟩

/-- **The law of the image cell.** -/
theorem Gd.tr (hK : narrow K) {μ : Measure HField} {M : HField → HField} (hM : AEMeasurable M μ) {d d' : RoundCell} {v v' : ℂ} {C C' : Chamber}
    {X X' : HField → Curve} (h : Gd K (μ.map M) d' v' C' X') {φ : SphereMap} (hφ : ContinuousOn φ (d'.f '' closure half)) (hd : ContinuousOn d'.f (closure half))
    {a : ℝ} (ha : 0 < a) (hf : d.f = φ ∘ d'.f ∘ dilation a)
    (hF : ∀ᵐ g ∂μ, d.coverField K v g = dilField (inv_pos.2 (inv_pos.2 ha)) (d'.coverField K v' (M g)))
    (hX : ∀ᵐ g ∂μ, C.piece (X g) = (C'.piece (X' (M g))).map φ) : Gd K μ d v C X := by
  obtain ⟨⟨k1, k2⟩, k3⟩ := dil_graph hK (inv_pos.2 (inv_pos.2 ha))
  have hL := h.law
  have hm : AEMeasurable (fun g => d'.coverField K v' (M g)) μ := hL.1.comp_aemeasurable hM
  have e : μ.map (fun g => d'.coverField K v' (M g)) = Jc K := by
    rw [← hL.2, AEMeasurable.map_map_of_aemeasurable hL.1 hM]; rfl
  refine ⟨⟨((measurable_dilField _).comp_aemeasurable hm).congr (hF.mono fun g hg => hg.symm), ?_⟩, ?_⟩
  · rw [Measure.map_congr hF, ← k2, ← e, AEMeasurable.map_map_of_aemeasurable (measurable_dilField _).aemeasurable hm]; rfl
  · have h3 := Gc_half hK
    rw [← e] at k3 h3
    filter_upwards [hF, hX, ae_of_ae_map hM h.chord, ae_of_ae_map hm k3, ae_of_ae_map hm h3] with g a1 a2 a3 a4 a5
    have hE : MapsTo exchange (closure half) (closure half) := N17_2Raw.mapsTo_exchange
    have hEc := N17_2Rev.continuous_exchange
    have c1 : ContinuousOn (d'.f ∘ exchange) (Gc K (d'.coverField K v' (M g))).trace := (hd.comp hEc.continuousOn hE).mono a5
    have hdc : Continuous (dilation (a⁻¹)⁻¹) := N61_1.continuous_dilation (inv_pos.2 (inv_pos.2 ha)).ne'
    have hx : ∀ x : Sph, dilation a (exchange (dilation (a⁻¹)⁻¹ x)) = exchange x := fun x => by
      rw [inv_inv]
      induction x using OnePoint.rec with
      | infty =>
        show dilation a (exchange pole) = exchange pole
        rw [N59_2Fin.exchange_pole]; show pt _ = pt 0; simp
      | coe z =>
        show dilation a (exchange (pt (a * z))) = exchange (pt z)
        by_cases h0 : z = 0
        · rw [h0, mul_zero, N59_2Fin.exchange_zero]; rfl
        · have ha' : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
          rw [N59_2Fin.exchange_of_ne h0, N59_2Fin.exchange_of_ne (mul_ne_zero ha' h0)]
          show pt _ = pt _
          congr 1; field_simp
    have e1 : d.f ∘ exchange ∘ dilation (a⁻¹)⁻¹ = φ ∘ d'.f ∘ exchange := funext fun x => by
      rw [hf]; show φ (d'.f (dilation a (exchange (dilation (a⁻¹)⁻¹ x)))) = _; rw [hx]; rfl
    have c2 : ContinuousOn φ ((d'.f ∘ exchange) '' (Gc K (d'.coverField K v' (M g))).trace) := hφ.mono (by
      rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hE (a5 hx), rfl⟩)
    have c3 : ContinuousOn (d.f ∘ exchange) (dilation (a⁻¹)⁻¹ '' (Gc K (d'.coverField K v' (M g))).trace) := by
      have hda : Continuous (dilation (a⁻¹)⁻¹) := hdc
      have hdb : Continuous (dilation a) := N61_1.continuous_dilation ha.ne'
      have e2 : d.f ∘ exchange = (φ ∘ d'.f) ∘ (dilation a ∘ exchange) := by rw [hf]; rfl
      rw [e2]
      refine ContinuousOn.comp (t := closure half) (hφ.comp hd (mapsTo_image _ _)) (hdb.comp hEc).continuousOn ?_
      rintro _ ⟨x, hx', rfl⟩
      show dilation a (exchange (dilation (a⁻¹)⁻¹ x)) ∈ _
      rw [hx]; exact hE (a5 hx')
    rw [a2, a3, a1, a4, N60_4Fin.map_comp c1 c2, N60_4Fin.map_comp hdc.continuousOn c3]
    exact congrArg (fun f => (Gc K (d'.coverField K v' (M g))).map f) e1.symm

end IGBlueprint.Lib.N57_2Fin
