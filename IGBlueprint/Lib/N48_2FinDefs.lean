import IGBlueprint.Lib.N48_2FinVis

/-!
# Node 48.2: the steps and their assembly

The proof takes the rays at an enumeration of the dyadic points (`exists_env`). `MarkStep`: in almost every slice (the rays, the disk and the field
off the disk are fixed) the statement of the node holds at the label of a mark, for each list which covers the labels of the disk. `LabelStep`: the
labels of the disk are an injective dense list. `VisitStep`: the reversed curve has dense visits of each such list. `HitStep`: the event on which the
disk exists has positive probability. `PrjStep` (N48_2FinPrjDefs): the projection test in the slices, an input of `MarkStep`.
`labels_of`: the node for each filling, from these steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N31_2Fin (dy)
open IGBlueprint.Lib.N36_2Fin.Fie (bas)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_3Fin (JJ Fill markedG labelsG)

/-- **The statement at one mark, in the slices.** -/
def MarkStep : Prop := ∀ (K : ℝ) (G : HGraph) (F : WPField (sd (dual K)).r → PlaneRay) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray),
  Env K G F q L R → (∀ a, q a ∈ dyadicSeeds ⊤) → dy ⊆ range q → ∀ b i m, ∀ᵐ h ∂PE K b q L R i m,
    ∀ zs, Labs (lE K b q L R i h) (q i) zs → (∀ᵐ g ∂JJ K, (pairG K G g).denseVisits zs) →
      ∀ j, zs j = lm K b q i m (bas (dual K) (q b) q L R i h) → markedG K G zs (zs j)

/-- **The labels of the disk are an injective dense list.** -/
def LabelStep : Prop := ∀ (l : Lens) (c : ℂ) (q : ℕ → ℂ), l.valid → InjOn l.project H → Extended (l.chartAt c) half (N36_2Fin.vis l c) →
  DenseRange q → dy ⊆ range q → ∃ zs, inHalf zs ∧ Labs l c zs ∧ ∀ j, ∃ m, q m ∈ points (l.window c) ∧ zs j = lb l c (q m)

/-- **The reversed curve has dense visits.** -/
def VisitStep : Prop := ∀ (K : ℝ) (G : HGraph) (z : SeedList), narrow K → Fill K G → inHalf z → ∀ᵐ g ∂JJ K, (pairG K G g).denseVisits z

/-- **One mark is visited before one target with positive probability.** -/
def HitStep : Prop := ∀ (K : ℝ) (G : HGraph) (F : WPField (sd (dual K)).r → PlaneRay) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray),
  Env K G F q L R → dy ⊆ range q → ∃ b i, ¬ ∀ᵐ h ∂plaw (sd (dual K)), h ∉ act (dual K) (q b) q i

theorem markStep (h14 : PrjStep) : MarkStep := fun _ _ _ _ _ _ E hq hdy b i m => E.mark_slice h14 hq hdy b i m
theorem labelStep : LabelStep := fun _ _ _ hv hi hx hq hdy => exists_labels hv hi hx hq hdy
theorem visitStep : VisitStep := fun _ _ _ hK hG hz => pair_dense hK hG hz
theorem hitStep : HitStep := fun _ _ _ _ _ _ E hdy => E.exists_mark hdy

/-- **48.2 for each filling**, from 34.4 and the steps. -/
theorem labels_of (s1 : MarkStep) (s2 : LabelStep) (s3 : VisitStep) (s4 : HitStep) (h4 : Open34_4) {K : ℝ} {G : HGraph} (hK : narrow K) (hG : Fill K G) :
    ∃ z, labelsG K G z := by
  obtain ⟨q, hqi, hqr⟩ := N31_7Fin.exists_enum_inj
  have hdy : dy ⊆ range q := hqr.ge
  have hq : ∀ a, q a ∈ dyadicSeeds ⊤ := fun a => hqr.le (mem_range_self a)
  have hqd : DenseRange q := by
    show Dense (range q)
    rw [hqr]; exact fun x => N31_3Fin.dyadic_dense ⊤ trivial
  obtain ⟨F, L, R, E⟩ := exists_env hK h4 hG ⟨hqd, hqi⟩ hdy
  obtain ⟨b, i, hb⟩ := s4 K G F q L R E hdy
  have h1 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ m, h ∈ EE K b q L R i m → Fct K G F b q L R i m h ∧
      ∀ zs, Labs (lE K b q L R i h) (q i) zs → (∀ᵐ g ∂JJ K, (pairG K G g).denseVisits zs) →
        ∀ j, zs j = lm K b q i m (bas (dual K) (q b) q L R i h) → markedG K G zs (zs j) :=
    ae_all_iff.2 fun m => E.pe_ae.1 ((E.fct_ae b i m).and (s1 K G F q L R E hq hdy b i m))
  obtain ⟨h, hh, h2, h3⟩ : ∃ h, h ∈ act (dual K) (q b) q i ∧ h ∈ EE K b q L R i b ∧ ∀ m, h ∈ EE K b q L R i m → Fct K G F b q L R i m h ∧
      ∀ zs, Labs (lE K b q L R i h) (q i) zs → (∀ᵐ g ∂JJ K, (pairG K G g).denseVisits zs) →
        ∀ j, zs j = lm K b q i m (bas (dual K) (q b) q L R i h) → markedG K G zs (zs j) := by
    by_contra hc
    refine hb ?_
    filter_upwards [h1, E.tgt_ae b i] with h g1 g2 g3
    exact hc ⟨h, g3, g2 g3, g1⟩
  have S := (h3 b h2).1.tw
  have hi : InjOn (lE K b q L R i h).project H := fun w hw v hv e => S.prj_inj hw hv (congrArg (· + q i) e)
  obtain ⟨zs, hz, hl, hm⟩ := s2 (lE K b q L R i h) (q i) q S.val hi S.ext hqd hdy
  have hv := s3 K G zs hK hG hz
  refine ⟨zs, hz, hv, fun j => ?_⟩
  obtain ⟨m, hmw, hmj⟩ := hm j
  exact (h3 m ⟨hh, hmw⟩).2 zs hl hv j hmj

end IGBlueprint.Lib.N48_2Fin
