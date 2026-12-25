import MoT.Sk04Join

/-!
# Row 4.S2, proved from the pieces: adding a constant keeps the law of a wedge and of a cone

Thick wedge and cone: `S04L4`. Thin wedge: 4.C2d (`eq:poisaction`) with 4.J0, 4.J1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk04

variable {γ : ℝ}

/-! ## Adding a constant -/

theorem sameChain_map {X Y : Type} (f : X → Y) {r s : RawChain X} (h : SameChain r s) : SameChain (r.map f) (s.map f) := by
  obtain ⟨e, h1, h2⟩ := h
  have i : ∀ (t : RawChain X) n, ((t.map f) n).isSome ↔ (t n).isSome := fun t n => by simp [RawChain.map]
  have g : ∀ (t : RawChain X) n (h : ((t.map f) n).isSome) (h' : (t n).isSome), ((t.map f) n).get h = (((t n).get h').1, f ((t n).get h').2) :=
    fun t n h h' => by simp [RawChain.map]
  refine ⟨⟨fun n => ⟨(e ⟨n.1, (i r _).1 n.2⟩).1, (i s _).2 (e ⟨n.1, (i r _).1 n.2⟩).2⟩,
    fun n => ⟨(e.symm ⟨n.1, (i s _).1 n.2⟩).1, (i r _).2 (e.symm ⟨n.1, (i s _).1 n.2⟩).2⟩, fun n => by simp, fun n => by simp⟩,
    fun n => ?_, fun n m => ?_⟩
  · exact (congrArg Prod.snd (g r n.1 n.2 _)).trans ((congrArg f (h1 ⟨n.1, (i r _).1 n.2⟩)).trans (congrArg Prod.snd (g s _ _ _)).symm)
  · have a1 := congrArg Prod.fst (g r n.1 n.2 ((i r _).1 n.2))
    have a2 := congrArg Prod.fst (g r m.1 m.2 ((i r _).1 m.2))
    have b1 := congrArg Prod.fst (g s _ ((i s _).2 (e ⟨n.1, (i r _).1 n.2⟩).2) (e ⟨n.1, (i r _).1 n.2⟩).2)
    have b2 := congrArg Prod.fst (g s _ ((i s _).2 (e ⟨m.1, (i r _).1 m.2⟩).2) (e ⟨m.1, (i r _).1 m.2⟩).2)
    exact (iff_of_eq (congrArg₂ (· < ·) a1 a2)).trans
      ((h2 ⟨n.1, (i r _).1 n.2⟩ ⟨m.1, (i r _).1 m.2⟩).trans (iff_of_eq (congrArg₂ (· < ·) b1 b2)).symm)

/-- The chain does not see the enumeration. -/
theorem plainBeads_inv (γ : ℝ) (r s : RawChain HField) (h : SamePoints r s) : plainBeads γ r = plainBeads γ s := by
  obtain ⟨e, he⟩ := h
  exact Quotient.sound (sameChain_map _ ⟨e, fun n => by rw [he], fun n m => by rw [he, he]⟩)

/-- Labels multiplied by `a > 0`, constant `b` added: the chain is that with `b` added. -/
theorem plainBeads_relabel (γ : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) (r : RawChain HField) :
    plainBeads γ (fun n => (r n).map fun p => (a * p.1, shift p.2 b)) = plainBeads γ (r.map fun h => shift h b) := by
  refine Quotient.sound (sameChain_map _ ?_)
  have i : ∀ n, (((r n).map fun p => (a * p.1, shift p.2 b)) : Option (ℝ × HField)).isSome ↔ ((r.map fun h => shift h b) n).isSome :=
    fun n => by simp [RawChain.map]
  have i' : ∀ n, (((r n).map fun p => (a * p.1, shift p.2 b)) : Option (ℝ × HField)).isSome ↔ (r n).isSome := fun n => by simp
  have g1 : ∀ n (h : (((r n).map fun p => (a * p.1, shift p.2 b)) : Option (ℝ × HField)).isSome) (h' : (r n).isSome),
      (((r n).map fun p => (a * p.1, shift p.2 b)) : Option (ℝ × HField)).get h = (a * ((r n).get h').1, shift ((r n).get h').2 b) :=
    fun n h h' => by simp
  have g2 : ∀ n (h : ((r.map fun h => shift h b) n).isSome) (h' : (r n).isSome),
      ((r.map fun h => shift h b) n).get h = (((r n).get h').1, shift ((r n).get h').2 b) := fun n h h' => by simp [RawChain.map]
  refine ⟨⟨fun n => ⟨n.1, (i _).1 n.2⟩, fun n => ⟨n.1, (i _).2 n.2⟩, fun _ => rfl, fun _ => rfl⟩, fun n => ?_, fun n m => ?_⟩
  · exact (congrArg Prod.snd (g1 n.1 n.2 ((i' _).1 n.2))).trans (congrArg Prod.snd (g2 n.1 ((i _).1 n.2) ((i' _).1 n.2))).symm
  · have a1 := congrArg Prod.fst (g1 n.1 n.2 ((i' _).1 n.2))
    have a2 := congrArg Prod.fst (g1 m.1 m.2 ((i' _).1 m.2))
    have b1 := congrArg Prod.fst (g2 n.1 ((i _).1 n.2) ((i' _).1 n.2))
    have b2 := congrArg Prod.fst (g2 m.1 ((i _).1 m.2) ((i' _).1 m.2))
    exact (iff_of_eq (congrArg₂ (· < ·) a1 a2)).trans ((mul_lt_mul_iff_right₀ ha).trans (iff_of_eq (congrArg₂ (· < ·) b1 b2)).symm)

theorem measurable_shift (b : ℝ) : Measurable fun h : HField => shift h b := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  simp only [S03F1.shift_eval]
  exact (LQGMetric.measurable_distOn_apply φ).add_const _

theorem thin_shift (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (b : ℝ) :
    HasLawOn (thinRaw γ w) (fun r => plainBeads γ (r.map fun h => shift h b)) ((thinRaw γ w).map (plainBeads γ)) := by
  have := sigmaFinite_bead hγ hw'
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set μ := (volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ w))
  have ha : 0 < Real.exp (-wedgeDrift γ w * b) := Real.exp_pos _
  have hf : Measurable fun p : ℝ × HField => (Real.exp (-wedgeDrift γ w * b) * p.1, shift p.2 b) :=
    (measurable_fst.const_mul _).prodMk ((measurable_shift b).comp measurable_snd)
  have hr : Measurable fun (r : RawChain HField) n => (r n).map fun p => (Real.exp (-wedgeDrift γ w * b) * p.1, shift p.2 b) :=
    measurable_pi_iff.2 fun n => (measurable_option_map hf).comp (measurable_pi_apply n)
  have hp := MoT.S04C2B.poisaction hγ hw hw' b
  have hN := MoT.S04J0.isPoisson_poissonSeq μ
  have h1 : Lev.IsPoisson (fun r : RawChain HField => pointMeasure fun n => (r n).map fun p => (Real.exp (-wedgeDrift γ w * b) * p.1, shift p.2 b))
      μ (thinRaw γ w) := POIA.isPoisson_of_identDistrib hN ⟨POIA.aemeasurable hN, hp.1, hp.2.symm⟩
  have h2 := MoT.S04J1.law_of_samePoints hr.aemeasurable h1 (measurable_plainBeads γ) (plainBeads_inv γ)
  simp only [plainBeads_relabel γ ha b] at h2
  exact h2

theorem single_map (f : HField → HField) (h : HField) : (RawChain.single h).map f = RawChain.single (f h) := by
  funext n; unfold RawChain.map RawChain.single; split_ifs <;> rfl

/-- One object is one object: the chain of `single h` is a function of the surface. -/
theorem plainBeads_single (γ : ℝ) (h : HField) : plainBeads γ (RawChain.single h) = Chain.mk (RawChain.single (Bead.of γ h)) := by
  unfold plainBeads; congr 1; funext n; unfold RawChain.map RawChain.single; split_ifs <;> rfl

theorem thick_shift' (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) (b : ℝ) :
    HasLawOn ((thickField γ W).map RawChain.single) (fun r => plainBeads γ (r.map fun h => shift h b))
      (((thickField γ W).map RawChain.single).map (plainBeads γ)) := by
  have hm : Measurable fun r : RawChain HField => plainBeads γ (r.map fun h => shift h b) :=
    (measurable_plainBeads γ).comp (RawChain.measurable_map (measurable_shift b))
  refine ⟨hm.aemeasurable, ?_⟩
  have hs := S04L4.thick_shift hγ hW b
  have hc : Measurable fun x : Bead γ => Chain.mk (RawChain.single x) := Chain.measurable_mk.comp RawChain.measurable_single
  rw [Measure.map_map hm RawChain.measurable_single, Measure.map_map (measurable_plainBeads γ) RawChain.measurable_single]
  have e1 : (fun r : RawChain HField => plainBeads γ (r.map fun h => shift h b)) ∘ RawChain.single =
      (fun x : Bead γ => Chain.mk (RawChain.single x)) ∘ fun h => Bead.of γ (shift h b) :=
    funext fun h => by simp only [Function.comp, single_map, plainBeads_single]
  have e2 : plainBeads γ ∘ RawChain.single = (fun x : Bead γ => Chain.mk (RawChain.single x)) ∘ Bead.of γ :=
    funext fun h => plainBeads_single γ h
  have hb : Measurable fun h => Bead.of γ (shift h b) := (Bead.measurable_of γ).comp (measurable_shift b)
  rw [e1, e2, ← Measure.map_map hc hb, ← Measure.map_map hc (Bead.measurable_of γ)]
  exact congrArg _ hs.2

theorem wedge_shift : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (c : ℝ),
    HasLawOn (rawWedge γ W) (fun r => plainBeads γ (r.map fun h => shift h c)) (wedge γ W) := by
  intro γ W hγ hW c
  unfold wedge rawWedge
  split_ifs with h
  · exact thick_shift' hγ h c
  · exact thin_shift hγ hW (not_le.1 h) c

theorem cone_shift : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (c : ℝ),
    HasLawOn (coneField γ W) (fun h => DSphere.mk γ (shift h c, (Fin.elim0 : Fin 0 → Curve)))
      (cone γ W) := @S04L4.cone_shift

end MoT.Sk04
