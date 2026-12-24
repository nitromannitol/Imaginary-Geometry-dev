import IGBlueprint.Lib.N79_1DlvThr

/-!
# Node 79.1, line 2 of a grown cut: one law of the field given line 1

`Moves`: the content of `MoveStep` for one held line, with fixed arguments and words. `Frame`: the disks of one held line. `kernel_tail`: if the field of `I` has a law `κ` which is
as `MoveStep` says in `I` for `B` and in `J` for `C`, then for almost every field line 2 of `J` is the rest of line 2 of `I`. From `SideStep`, `DiskStep`, `ChordStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlv

open IGBlueprint N79_1Rul
open IGBlueprint.Root79Tail (Grown Closes)
open IGBlueprint.Lib.N79_1RulMov (lane)

/-- `MoveStep` for one held line 1. -/
def Moves (p : PairParameters) (I : AnnularCut) (B : Curve) (κ : Measure (Fld I.window)) : Prop :=
  ∃ (a : Chamber → ℂ → ℝ) (w : Chamber → Word),
    (∀ D ∈ I.disks B true, Lift H (localCoord D.chart) (a D) ∧ rightWord p I B true D (w D) ∧
      HasLawOn κ (readDisk p I true D (a D)) ((w D).field p.q)) ∧
    ∀ D₀, IsLast I B true D₀ → ∀ᵐ h ∂κ, (I.experiment p h).2.finish ∈ I.oneEdge ∧
      (∀ D ∈ complete I B true, D.piece (I.experiment p h).2 = N79_1RulMov.chordIn p I true D (a D) (w D) h) ∧
      (I.experiment p h).2.after ((I.experiment p h).2.through {D₀.enter}) = (N79_1RulMov.chordIn p I true D₀ (a D₀) (w D₀) h).through I.oneEdge

/-- The disks of one held line 1. -/
def Frame (J : AnnularCut) (C : Curve) : Prop := (complete J C true).Countable ∧ ∃ D₀, IsLast J C true D₀ ∧ Pass J C D₀

/-- What is known of the two pairs of lines of a field. -/
structure Seen (p : PairParameters) (I J : AnnularCut) (B C : Curve) (h : Fld I.window) : Prop where
  ordI : I.ordered (B, (I.experiment p h).2)
  trI : (I.experiment p h).2.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge
  graphJ : J.graphAt p (restrictField J.window h) true (J.experiment p (restrictField J.window h)).2
  thin : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, (J.experiment p (restrictField J.window h)).2.run r ∉ J.base
  stay : ∀ L, J.lineBefore p (restrictField J.window h) true L → L.trace ⊆ lane J C true

/-- **Line 2 of `J` is the rest of line 2 of `I`**, for one law of the field given line 1. -/
theorem kernel_tail (hS : SideStep) (hD : DiskStep) (hC : ChordStep) {p : PairParameters} (hp : p.good) {I J : AnnularCut} {A B C : Curve} {T : ℝ}
    {Φ Φc : ℂ → ℂ} (hm : I.outer.matched p) (R : Rest I J A B C T Φ Φc) (rB : B.finish ∈ I.receive false) (rC : C.finish ∈ J.receive false)
    {κ : Measure (Fld I.window)} (hκ : IsProbabilityMeasure κ) {κ' : Measure (Fld J.window)} (law : HasLawOn κ (restrictField J.window) κ')
    (MI : Moves p I B κ) (MJ : Moves p J C κ') (F : Frame J C) (hs : ∀ᵐ h ∂κ, Seen p I J B C h) :
    ∀ᵐ h ∂κ, ∃ T₀ ∈ Ico (0 : ℝ) 1, (I.experiment p h).2.part T₀ 1 = (J.experiment p (restrictField J.window h)).2.map (read Φc) ∧
      (I.experiment p h).2.run T₀ = read Φc (J.start true) := by
  have mI : 0 < I.modulus := R.grown.markI.2.2.2.1
  have mJ : 0 < J.modulus := R.grown.markJ.2.2.2.1
  obtain ⟨aI, wI, dI, eI⟩ := MI
  obtain ⟨aJ, wJ, dJ, eJ⟩ := MJ
  obtain ⟨cnt, D₀, hD₀, P⟩ := F
  -- the chord in one disk
  have one : ∀ D, D ∈ complete J C true ∨ D = D₀ → ∀ᵐ h ∂κ, N79_1RulMov.chordIn p I true (image Φc D) (aI (image Φc D)) (wI (image Φc D)) h =
      (N79_1RulMov.chordIn p J true D (aJ D) (wJ D) (restrictField J.window h)).map (read Φc) := fun D h0 => by
    have h1 : D ∈ complete J C true ∨ IsLast J C true D := h0.imp id fun h => by rw [h]; exact hD₀
    have h2 : D ∈ J.disks C true := h1.elim (fun h => h.1) fun h => h.1
    obtain ⟨g1, g2, g3, g4, g5⟩ := hD I J A B C T Φ Φc R D h2
    obtain ⟨l1, l2, l3⟩ := dJ D h2
    obtain ⟨k1, k2, k3⟩ := dI _ g1
    have ent : D.enter ∉ J.oneEdge := by
      rcases h0 with h | rfl
      · exact fun h3 => disjoint_left.1 h.2 ((IGBlueprint.Lib.N79_1Rul.Nea.ends_closure h.1.2.1).1) h3
      · exact P.2.1
    refine hC p hp I J A B C T Φ Φc hm R rB rC D h1 g2 ent (h1.imp g4 g5) g3 κ hκ _ _ _ _ l1 k1 l2 k2 ?_ k3
    rw [← law.2] at l3
    exact ⟨l3.1.comp_aemeasurable law.1, by rw [← l3.2, AEMeasurable.map_map_of_aemeasurable l3.1 law.1]; rfl⟩
  have eJ' := eJ D₀ hD₀
  have fJ' := N79_1RulMov.chord_facts hp (Or.inr hD₀) (dJ D₀ hD₀.1).2.1 (dJ D₀ hD₀.1).2.2
  rw [← law.2] at eJ' fJ'
  have last₀ : IsLast I B true (image Φc D₀) := (hD I J A B C T Φ Φc R D₀ hD₀.1).2.2.2.2 hD₀
  filter_upwards [hs, (ae_ball_iff cnt).2 fun D h => one D (Or.inl h), one D₀ (Or.inr rfl), ae_of_ae_map law.1 eJ', ae_of_ae_map law.1 fJ', eI _ last₀]
    with h S c1 c2 e1 f1 e2
  obtain ⟨H', T₀, θ, hT, LH, hi, hθ, hrun, hmap, hst⟩ := landed_tail hS R S.ordI S.trI
  have LG : Landed J C (J.experiment p (restrictField J.window h)).2 := landed_graph mJ S.graphJ S.thin S.stay
  have sim : (I.experiment p h).2.Simple := (S.ordI.1 true).1
  have same : H' = (J.experiment p (restrictField J.window h)).2 := by
    refine same_of_pieces R.grown R.closes LH LG hi S.thin sim hT.1 hθ hrun P (fun D h1 => ?_) ?_
    · rw [e2.2.1 _ ((hD I J A B C T Φ Φc R D h1.1).2.2.2.1 h1), c1 D h1, e1.2.1 D h1]
    · rw [e2.2.2, c2, e1.2.2]
      exact through_edge R.closes mI mJ (f1.2.2.2.1.trans (disk_lid mJ hD₀.1 P.1))
  exact ⟨T₀, hT, same ▸ hmap, hst⟩

end IGBlueprint.Lib.N79_1Dlv
