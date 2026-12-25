import MoT.Anc13Def
import MoT.S13P2A
import MoT.S03S2
import MoT.S13C2
import MoT.SRO4
import MoT.S15O1C
import MoT.SrfOpen

/-!
# 13.P2, part B: the right part of a cut thick wedge

The curve is independent of the field. For a fixed curve with good walls there are countably many pieces, up to dilations of the chart; in a fixed chart the field
of a piece is locally a GFF plus a continuous function (3.S2). So a property which all these laws have almost surely, and which does not depend on the
dilation, holds for all pieces at once, for almost every field; then Fubini.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13P2

open MoT.Anc MoT.S13C0

variable {γ : ℝ}

/-- The chart of a piece is a conformal map of the half-plane into itself. -/
theorem conf_piece {B : Side → Curve} {p : Piece} (hp : IsPiece half B p) : Conf (localCoord p.F) hWin hWin := by
  have hK : pole ∉ half := fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e
  have hsub : p.U ⊆ half := by
    obtain ⟨z, -, e⟩ := hp.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨-, d1, b1⟩ := chart_fin (hp.2 .left).1 (fun h => hK (hsub h))
  exact ⟨d1, b1.injOn, fun z hz => pt_mem.1 (hsub (b1.mapsTo hz))⟩

/-- One field with its curve, as a chain. -/
def one (p : HField × (ℕ → Fin 1 → Curve)) : RawChain (Dec hWin 1) := attach (RawChain.single p.1, p.2)

theorem measurable_one : Measurable one := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i = 0
  · subst hi
    exact measurable_some.comp (measurable_const.prodMk (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))
  · have : (fun p : HField × (ℕ → Fin 1 → Curve) => one p i) = fun _ => none := by
      funext p; simp [one, attach, RawChain.single, hi]
    rw [this]; exact measurable_const

theorem one_eq {p : HField × (ℕ → Fin 1 → Curve)} {i : ℕ} {l : ℝ} {h : HField} {c : Fin 1 → Curve} (e : one p i = some (l, h, c)) :
    i = 0 ∧ h = p.1 ∧ c = p.2 0 := by
  by_cases hi : i = 0
  · subst hi
    simp only [one, attach, RawChain.single, ite_true, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨rfl, e.2.1.symm, e.2.2.symm⟩
  · simp [one, attach, RawChain.single, hi] at e

theorem one_labelled (p : HField × (ℕ → Fin 1 → Curve)) : Labelled (one p) := by
  have h : ∀ i, (one p i).isSome → i = 0 := fun i hi => by
    obtain ⟨⟨l, h, c⟩, e⟩ := Option.isSome_iff_exists.1 hi
    exact (one_eq e).1
  intro i j hi hj _
  rw [h i hi, h j hj]

/-- **A fixed curve.** `E` is invariant and null for all laws of the class: almost surely no piece has its field in `E`. -/
theorem fixed_curve {E : Set HField} (hE : Inv γ E) (h0 : ∀ μ : Measure HField, LocGFF hWin μ → ∀ᵐ h ∂μ, h ∉ E) {μ : Measure HField}
    (hμ : LocGFF hWin μ) (cs : ℕ → Fin 1 → Curve) (hg : GoodWalls (walls (1 : Fin 2) (cs 0))) :
    ∀ᵐ h ∂μ, sector γ (1 : Fin 2) (one (h, cs)) ∈ Free γ E := by
  set B := walls (1 : Fin 2) (cs 0)
  have hO : IsOpen (half \ ((B .left).trace ∪ (B .right).trace)) :=
    isOpen_half.sdiff ((isClosed_trace _).union (isClosed_trace _))
  let S : Set Region := {U | ∃ p, IsPiece half B p ∧ p.U = U}
  have hS : S.Countable := (countable_comps hO).mono fun U ⟨p, hp, e⟩ => e ▸ hp.1
  have h1 : ∀ᵐ h ∂μ, ∀ U : Region, ∀ hU : U ∈ S, chg γ hWin (localCoord hU.choose.F) h ∉ E := by
    refine (ae_ball_iff hS).2 fun U hU => ?_
    have hc := conf_piece hU.choose_spec.1
    exact ae_of_ae_map (measurable_chg γ hc).aemeasurable (h0 _ ((S03S2.closed γ).2.1 _ hc hμ))
  filter_upwards [h1] with h hh
  obtain ⟨⟨d, hd⟩, hs⟩ := sector_chain (γ := γ) (one_labelled (h, cs)) (1 : Fin 2) fun j l g c e => by
    rw [(one_eq e).2.2]; exact hg
  rw [hs d hd, mem_free hE]
  intro m l g e hgE
  obtain ⟨l', h', c, e1, hp, rfl⟩ := hd.1 m l g e
  obtain ⟨-, rfl, rfl⟩ := one_eq e1
  have hU : (d.piece m).U ∈ S := ⟨_, hp, rfl⟩
  have h2 := same_surface (γ := γ) (V := hWin) hg Subset.rfl hp hU.choose_spec.1 hU.choose_spec.2.symm h'
  exact hh _ hU ((hE.of_eq h2).1 hgE)

/-- The curves in the beads. -/
def curves (γ w : ℝ) : Measure (ℕ → Fin 1 → Curve) := Measure.infinitePi fun _ => asProb (oneCurve (adjLaw (γ ^ 2) (2 - 2) (w - 2)))

instance (γ w : ℝ) : IsProbabilityMeasure (curves γ w) := by unfold curves; infer_instance

/-- The cut thick wedge as the image of a product. -/
theorem cut_law {w : ℝ} (hw : γ ^ 2 / 2 ≤ 2 + w) : cutWedge γ 2 w = ((thickField γ (2 + w)).prod (curves γ w)).map one := by
  unfold cutWedge rawDecorated rawWedge
  rw [ite_eq_left hw]
  have h1 := Measure.map_prod_map (thickField γ (2 + w)) (curves γ w) (RawChain.measurable_single (X := HField)) measurable_id
  rw [Measure.map_id] at h1
  have hat : Measurable (attach (U := hWin) (n := 1)) := S15O1.measurable_attach
  show (((thickField γ (2 + w)).map RawChain.single).prod (curves γ w)).map attach = _
  rw [h1, Measure.map_map hat (RawChain.measurable_single.prodMap measurable_id)]
  rfl

theorem ae_curves (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) {p : (Fin 1 → Curve) → Prop} (hp : ∀ᵐ c ∂oneCurve (adjLaw (γ ^ 2) (2 - 2) (w - 2)), p c) :
    ∀ᵐ cs ∂curves γ w, p (cs 0) := by
  have h1 : (curves γ w).map (fun cs => cs 0) = oneCurve (adjLaw (γ ^ 2) (2 - 2) (w - 2)) := by
    unfold curves
    rw [Measure.infinitePi_map_eval, asProb_adjLaw hγ two_pos hw]
  rw [← h1] at hp
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable hp

/-- For almost every curve the walls of the right part are good. -/
theorem ae_good (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) :
    ∀ᵐ cs ∂curves γ w, GoodWalls (walls (1 : Fin 2) (cs 0)) := by
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  have h1 := (S12G.chord_geometry hk (l := 2 - 2) (r := w - 2) (by norm_num) (by linarith)).1
  refine ae_curves (p := fun c => GoodWalls (walls (1 : Fin 2) c)) hγ hw ?_
  -- a null set of curves gives a null set of one-tuples
  have h2 : MeasurableEmbedding fun (c : Curve) (_ : Fin 1) => c := (MeasurableEquiv.funUnique (Fin 1) Curve).symm.measurableEmbedding
  unfold oneCurve
  refine h2.ae_map_iff.2 ?_
  filter_upwards [h1] with c hc
  exact goodWalls_chord (c := fun _ => c) hc.simple (fun s => hc.order s) 1

/-- The right part is a random variable (13.C2). -/
theorem aemeasurable_right (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) : AEMeasurable (sector γ (1 : Fin 2)) (cutWedge γ 2 w) := by
  have hv : ∀ i, 0 < (![2, w] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> simp [hw]
  have hW : γ ^ 2 / 2 ≤ 2 + w := by nlinarith [hγ.1, hγ.2]
  obtain ⟨G, hGm, hG, -, hm⟩ := S13C2.sectors_measurable hγ ![2, w] hv
  rw [SRO4.fanLaw_one hγ two_pos hw] at hG
  let D : Set (RawChain (Dec hWin 1)) := {r | (∀ i, i ≠ 0 → r i ∈ ({none} : Set _)) ∧ r 0 ∈ some '' {q : ℝ × Dec hWin 1 | q.2.2 ∈ G}}
  have hD : MeasurableSet D := by
    have hn : MeasurableSet ({none} : Set (Option (ℝ × Dec hWin 1))) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have hs : MeasurableSet (some '' {q : ℝ × Dec hWin 1 | q.2.2 ∈ G}) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, (measurable_snd.comp measurable_snd) hGm, rfl⟩)
    have e : D = (⋂ i, ⋂ _ : i ≠ 0, (fun r : RawChain (Dec hWin 1) => r i) ⁻¹' {none}) ∩
        (fun r : RawChain (Dec hWin 1) => r 0) ⁻¹' (some '' {q : ℝ × Dec hWin 1 | q.2.2 ∈ G}) := by
      ext r; simp only [D, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    rw [e]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (measurable_pi_apply i) hn).inter ((measurable_pi_apply 0) hs)
  have hsub : ∀ r ∈ D, Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ G := by
    rintro r ⟨h1, ⟨q, hq, e⟩⟩
    have h2 : ∀ i, (r i).isSome → i = 0 := fun i hi => by
      by_contra h
      rw [mem_singleton_iff.1 (h1 i h)] at hi; simp at hi
    refine ⟨fun i j hi hj _ => (h2 i hi).trans (h2 j hj).symm, fun j l h c hj => ?_⟩
    rw [h2 j (by rw [hj]; rfl), ← e] at hj
    rw [Option.some.inj hj] at hq
    exact hq
  have hae : ∀ᵐ r ∂cutWedge γ 2 w, r ∈ D := by
    rw [cut_law hW]
    refine (ae_map_iff measurable_one.aemeasurable hD).2 ?_
    have h3 := Measure.ae_prod_iff_ae_ae (μ := thickField γ (2 + w)) (ν := curves γ w) (p := fun x => x.2 0 ∈ G)
      (((measurable_pi_apply 0).comp measurable_snd) hGm)
    filter_upwards [h3.2 (.of_forall fun _ => ae_curves hγ hw hG)] with x hx
    refine ⟨fun i hi => ?_, ⟨(0, x.1, x.2 0), hx, rfl⟩⟩
    simp [one, attach, RawChain.single, hi]
  have h4 : Measurable fun r : D => sector γ (1 : Fin 2) r.1 :=
    (hm 1).comp (measurable_subtype_coe.subtype_mk (h := fun r => hsub r.1 r.2))
  have h5 := aemeasurable_restrict_of_measurable_subtype (μ := cutWedge γ 2 w) hD h4
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at h5

/-- **The chain `P_w` has no bead in a Borel invariant set `Z` which is null for all laws of the class.** -/
theorem aux_free (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) (hs : AEMeasurable (sector γ (1 : Fin 2)) (cutWedge γ 2 w)) {Z : Set HField} (hZ : Inv γ Z) (hZm : MeasurableSet Z)
    (h0 : ∀ μ : Measure HField, LocGFF hWin μ → ∀ᵐ h ∂μ, h ∉ Z) : ∀ᵐ x ∂auxLaw γ w, x ∈ Free γ Z := by
  have hW : γ ^ 2 / 2 ≤ 2 + w := by nlinarith [hγ.1, hγ.2]
  have hF := measurableSet_free hZ hZm
  unfold auxLaw
  refine (ae_map_iff hs hF).2 ?_
  rw [cut_law hW] at hs ⊢
  obtain ⟨f, hf, hfe⟩ := hs
  have h1 : ∀ᵐ r ∂((thickField γ (2 + w)).prod (curves γ w)).map one, f r ∈ Free γ Z := by
    refine (ae_map_iff measurable_one.aemeasurable (hf hF)).2 ?_
    have hm : MeasurableSet {x : HField × (ℕ → Fin 1 → Curve) | f (one x) ∈ Free γ Z} := (hf.comp measurable_one) hF
    have h2 := ae_of_ae_map measurable_one.aemeasurable hfe
    have h3 : ∀ᵐ cs ∂curves γ w, ∀ᵐ h ∂thickField γ (2 + w), sector γ (1 : Fin 2) (one (h, cs)) = f (one (h, cs)) := by
      refine Measure.ae_ae_of_ae_prod (p := fun x : (ℕ → Fin 1 → Curve) × HField => sector γ (1 : Fin 2) (one (x.2, x.1)) = f (one (x.2, x.1))) ?_
      exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h2
    refine (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 ?_)
    filter_upwards [h3, ae_good hγ hw] with cs h4 h5
    filter_upwards [h4, fixed_curve hZ h0 (S03S2.thick γ (2 + w)).1 cs h5] with h h6 h7
    exact h6 ▸ h7
  filter_upwards [h1, hfe] with r h2 h3
  rw [h3]; exact h2

end MoT.S13P2
