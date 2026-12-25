import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.Lib.N79_1RingUnique
import MoT.S05M5

/-!
# 16.C3b, 16.C3c, part A: from the labelled wedge to any chain with the law of the wedge

`ae_wedge_rep`: what holds almost surely for the labelled wedge `rawWedge γ W` holds for *some* labelled version of almost every ordered chain of law
`wedge γ W`. The property need not be measurable. Uses 5.M5b (`S05M5.record_borel`: a labelled version which is Borel in the chain).
`SameBeads`: what equality of two chains of surfaces means for the labelled fields.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C3B

/-- Almost surely, a point of the image law is the image of a point with an almost sure property. -/
theorem ae_map_exists {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → Y} (hf : Measurable f) {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ y ∂μ.map f, ∃ x, p x ∧ f x = y := by
  obtain ⟨G, hG, hGm, hG0⟩ := ae_iff_exists_measurableSet_conull h
  let _ := upgradeStandardBorel Y
  have hA : NullMeasurableSet (f '' G) (μ.map f) := InteractingSLE.analyticSet_nullMeasurableSet (hGm.analyticSet_image hf) _
  have h1 : ∀ᵐ y ∂μ.map f, y ∈ f '' G := by
    rw [ae_iff]
    have e : {y | y ∉ f '' G} = (f '' G)ᶜ := rfl
    rw [e, Measure.map_apply₀ hf.aemeasurable hA.compl]
    exact measure_mono_null (fun x hx hxG => hx ⟨x, hxG, rfl⟩) hG0
  filter_upwards [h1] with y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hG x hx, rfl⟩

/-- Without curves the chain of decorated beads is the chain of beads. -/
theorem beads_zero (γ : ℝ) (s : RawChain (Dec hWin 0)) : beads γ s = plainBeads γ (forget s) := by
  unfold beads plainBeads forget
  congr 1
  funext i
  simp only [RawChain.map, Option.map_map]
  refine congrArg (fun f => Option.map f (s i)) (funext fun x => ?_)
  show (x.1, DBead.mk γ x.2) = (x.1, DBead.mk γ (x.2.1, Fin.elim0))
  rw [show x.2 = (x.2.1, Fin.elim0) from Prod.ext rfl (Subsingleton.elim _ _)]

theorem forget_attach {n : ℕ} (r : RawChain HField) (c : ℕ → Fin n → Curve) : forget (attach (r, c)) = r := by
  funext i; simp [forget, attach, RawChain.map, Function.comp_def]

/-- **From the labelled wedge to every chain with the law of the wedge.** -/
theorem ae_wedge_rep {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {p : RawChain HField → Prop} (h : ∀ᵐ r ∂rawWedge γ W, p r) :
    ∀ᵐ x ∂wedge γ W, ∃ r, p r ∧ plainBeads γ r = x := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
  let μ : Measure (Fin 0 → Curve) := Measure.dirac Fin.elim0
  have hm := measurable_plainBeads γ
  have e1 : (rawDecorated γ W μ).map (beads γ) = wedge γ W := by
    unfold rawDecorated wedge
    rw [Measure.map_map (measurable_beads γ 0) S15O1.measurable_attach]
    have e : beads γ ∘ attach = plainBeads γ ∘ (Prod.fst : RawChain HField × (ℕ → Fin 0 → Curve) → _) := by
      funext ⟨r, c⟩
      rw [Function.comp_apply, beads_zero, forget_attach]; rfl
    rw [e, ← Measure.map_map hm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  obtain ⟨Ψ, hΨ, h1⟩ := S05M5.record_borel hγ hW μ
  rw [e1] at h1
  let Φ : Chain (Bead γ) → RawChain HField := fun x => forget (Ψ x)
  have hΦ : Measurable Φ := (RawChain.measurable_map measurable_fst).comp hΨ
  have h2 : ∀ᵐ x ∂wedge γ W, plainBeads γ (Φ x) = x := by
    filter_upwards [h1] with x hx
    exact (beads_zero γ (Ψ x)).symm.trans hx.1
  have h3 : ∀ᵐ r ∂rawWedge γ W, p r ∧ plainBeads γ (Φ (plainBeads γ r)) = plainBeads γ r := by
    filter_upwards [h, ae_of_ae_map hm.aemeasurable h2] with r a b using ⟨a, b⟩
  have h4 := ae_map_exists (hΦ.comp hm) h3
  rw [← Measure.map_map hΦ hm] at h4
  filter_upwards [h2, ae_of_ae_map hΦ.aemeasurable h4] with x hx ⟨r, ⟨hr, hr'⟩, he⟩
  refine ⟨r, hr, ?_⟩
  rw [← hr', ← hx]
  exact congrArg _ he

/-- What equality of two chains of surfaces means: a bijection of the entries which keeps the order, under which the fields differ by dilations. -/
def SameBeads (γ : ℝ) (r r' : RawChain HField) : Prop :=
  ∃ e : {m // (r m).isSome} ≃ {m // (r' m).isSome},
    (∀ m, ∃ a : ℝ, 0 < a ∧ fieldAt r' (e m) = chg γ hWin (mulChart a) (fieldAt r m)) ∧
    ∀ m m' : {m // (r m).isSome}, lab r m < lab r m' ↔ lab r' (e m) < lab r' (e m')

theorem sameBeads {γ : ℝ} {r r' : RawChain HField} (h : plainBeads γ r = plainBeads γ r') : SameBeads γ r r' := by
  have hs : ∀ (u : RawChain HField) (m : ℕ), (u.map (Bead.of γ) m).isSome ↔ (u m).isSome := fun u m => by simp [RawChain.map]
  have hl : ∀ (u : RawChain HField) (m : ℕ) (hm : (u.map (Bead.of γ) m).isSome),
      (u.map (Bead.of γ) m).get hm = (lab u m, Bead.of γ (fieldAt u m)) := fun u m hm => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hs u m).1 hm)
    simp [RawChain.map, lab, fieldAt, hx]
  obtain ⟨e, h1, h2⟩ : SameChain (r.map (Bead.of γ)) (r'.map (Bead.of γ)) := Quotient.exact h
  refine ⟨((Equiv.subtypeEquivRight fun m => hs r m).symm.trans e).trans (Equiv.subtypeEquivRight fun m => hs r' m), fun m => ?_, fun m m' => ?_⟩
  · have h3 := h1 ⟨m, (hs r m).2 m.2⟩
    rw [hl, hl] at h3
    obtain ⟨a, ha, h4⟩ := (DBead.mk_eq_iff γ _ _).1 h3
    exact ⟨a, ha, congrArg Prod.fst h4⟩
  · have h3 := h2 ⟨m, (hs r m).2 m.2⟩ ⟨m', (hs r m').2 m'.2⟩
    rwa [hl, hl, hl, hl] at h3

end MoT.S16C3B
