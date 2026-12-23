import IGBlueprint.Lib.N14_4DeletionAssembly
import IGBlueprint.Lib.N14_4ChartLaw

/-!
# Node 14.4: the last pair, given the earlier paths, is a bichord in the pocket (`hPair`)

`c` is the last path of the prefix, `f = betweenChart c (alongRay .right)` the chart of the region right of it,
`rd f` the reading of a curve in this chart. The three parts: `ShoreL`, `ShoreR` (1a: the two shore laws read in `f`),
`PairRd` (1b: the pair read in `f` is ordered), `CurveRd` (1c: `rd f` is Borel and `f` takes the read curve back).
`pair_of_parts`: the law of the pair is `BichordIn`. `hPair_of_parts`: the hypothesis `hPair` of
`N14_4.given_penultimate_of_prefix_bichord`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace IGBlueprint.Lib.N14_4FinPr
open IGBlueprint IGBlueprint.Lib.N14_4

/-- The chart of the region right of `c`. -/
abbrev rgt (c : Curve) : SphereMap := betweenChart c (alongRay .right)

/-- A curve read in the chart `f`. -/
def rd (f : SphereMap) : Curve → Curve := mapOnTrace (f '' closure half) (InverseOn f (closure half))

/-- The genuine right list, read in the chart `f`. -/
def pw (w : Word) (f : SphereMap) : Word := ⟨[], w.rechart f .right⟩

/-- 1a, the law of the left curve of the pair. -/
def ShoreL : Prop := ∀ (k : ℝ) (w : Word) (c a b : Curve), 0 < k → w.ordered →
  OrderedPair c a → OrderedPair c b → OrderedPair a b →
  (shoreLaw k w c b false false).map (rd (rgt c)) = shoreLaw k (pw w (rgt c)) (alongRay .left) (rd (rgt c) b) true false

/-- 1a, the law of the right curve of the pair. -/
def ShoreR : Prop := ∀ (k : ℝ) (w : Word) (c a b : Curve), 0 < k → w.ordered →
  OrderedPair c a → OrderedPair c b → OrderedPair a b →
  (shoreLaw k w a (alongRay .right) false true).map (rd (rgt c)) =
    shoreLaw k (pw w (rgt c)) (rd (rgt c) a) (alongRay .right) false true

/-- 1b. -/
def PairRd : Prop := ∀ c a b : Curve, OrderedPair c a → OrderedPair c b → OrderedPair a b →
  OrderedPair (rd (rgt c) a) (rd (rgt c) b)

/-- 1c. -/
def CurveRd : Prop := ∀ c a : Curve, OrderedPair c a → Measurable (rd (rgt c)) ∧
  Measurable (mapOnTrace (closure half) (rgt c)) ∧
  ∀ b, OrderedPair c b → (rd (rgt c) b).trace ⊆ closure half ∧ (rd (rgt c) b).map (rgt c) = b

/-- **The law of the pair is a bichord in the pocket.** -/
theorem pair_of_parts (hL : ShoreL) (hR : ShoreR) (hO : PairRd) (hC : CurveRd) {k : ℝ} (hk : 0 < k) {w : Word}
    (hw : w.ordered) {c : Curve} {P : Measure (Curve × Curve)} [IsProbabilityMeasure P]
    (h : ∀ᵐ z ∂P, OrderedPair c z.1 ∧ OrderedPair c z.2 ∧ OrderedPair z.1 z.2)
    (h1 : Given P Prod.snd Prod.fst (fun y => shoreLaw k w c y false false))
    (h2 : Given P Prod.fst Prod.snd (fun x => shoreLaw k w x (alongRay .right) false true)) :
    BichordIn (rgt c) k (pw w (rgt c)) P := by
  obtain ⟨z₀, hz₀, -, -⟩ := h.exists
  obtain ⟨hm, hm', hinv⟩ := hC c z₀.1 hz₀
  set f := rgt c with hf
  set B := mapOnTrace (closure half) f with hB
  have hBr : ∀ b, OrderedPair c b → B (rd f b) = b := fun b hb => by
    rw [hB, mapOnTrace_apply (hinv b hb).1]; exact (hinv b hb).2
  let Φ : Curve × Curve → Curve × Curve := Prod.map (rd f) (rd f)
  have hΦ : Measurable Φ := (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  have hG1 := given_transform measurable_snd measurable_fst h1 hm hm (h.mono fun z hz => hBr _ hz.2.1)
  have hG2 := given_transform measurable_fst measurable_snd h2 hm hm (h.mono fun z hz => hBr _ hz.1)
  have hG1' := N14_1.given_kernel_congr hG1 (K' := fun y => shoreLaw k (pw w f) (alongRay .left) y true false) (by
    refine AeFactor.ae_map_of_ae (hm.comp measurable_snd) (h.mono fun z hz => ?_)
    show (shoreLaw k w c (B (rd f z.2)) false false).map (rd f) = shoreLaw k (pw w f) (alongRay .left) (rd f z.2) true false
    rw [hBr _ hz.2.1]
    exact hL k w c z.1 z.2 hk hw hz.1 hz.2.1 hz.2.2)
  have hG2' := N14_1.given_kernel_congr hG2 (K' := fun x => shoreLaw k (pw w f) x (alongRay .right) false true) (by
    refine AeFactor.ae_map_of_ae (hm.comp measurable_fst) (h.mono fun z hz => ?_)
    show (shoreLaw k w (B (rd f z.1)) (alongRay .right) false true).map (rd f) =
      shoreLaw k (pw w f) (rd f z.1) (alongRay .right) false true
    rw [hBr _ hz.1]
    exact hR k w c z.1 z.2 hk hw hz.1 hz.2.1 hz.2.2)
  have hmm : Measurable (Prod.map B B) := (hm'.comp measurable_fst).prodMk (hm'.comp measurable_snd)
  have he : (fun xy : Curve × Curve => (xy.1.map f, xy.2.map f)) =ᵐ[P.map Φ] Prod.map B B :=
    AeFactor.ae_map_of_ae hΦ (h.mono fun z hz => by
      show ((rd f z.1).map f, (rd f z.2).map f) = (B (rd f z.1), B (rd f z.2))
      rw [hBr _ hz.1, hBr _ hz.2.1, (hinv _ hz.1).2, (hinv _ hz.2.1).2])
  refine ⟨P.map Φ, ⟨(Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩, ⟨_, hmm, he⟩, ?_⟩
  · exact AeFactor.ae_map_of_ae hΦ (h.mono fun z hz => hO c z.1 z.2 hz.1 hz.2.1 hz.2.2)
  · exact N14_1.given_map hΦ measurable_snd measurable_fst hG1'
  · exact N14_1.given_map hΦ measurable_fst measurable_snd hG2'
  · rw [Measure.map_congr he, Measure.map_map hmm hΦ]
    refine (Measure.map_congr ?_).trans Measure.map_id
    exact h.mono fun z hz => Prod.ext (hBr _ hz.1) (hBr _ hz.2.1)

/-- **The hypothesis `hPair` of the deletion step**, for all `n + 3` paths, from the parts. -/
theorem hPair_of_parts (hL : ShoreL) (hR : ShoreR) (hO : PairRd) (hC : CurveRd) {n : ℕ} {k : ℝ} (hk : 0 < k) {w : Word}
    (hw : w.ordered) {μ : Measure (Fin (n+3) → Curve)} (h : OrderedLaw k w μ) :
    haveI := h.1
    ∀ᵐ x ∂μ.map (prefixPaths n),
      let f := betweenChart (x (Fin.last n)) (alongRay .right)
      let v : Word := ⟨[], w.rechart f .right⟩
      let iL : Fin (n+3) := ⟨n+1, by omega⟩
      let iR : Fin (n+3) := ⟨n+2, by omega⟩
      BichordIn f k v ((condDistrib id (prefixPaths n) μ x).map (fun a => (a iL, a iR))) := by
  haveI := h.1
  filter_upwards [ae_prefix_fiber h] with x hx
  obtain ⟨hfix, hord, hsite⟩ := hx
  intro f v iL iR
  obtain ⟨h1, h2⟩ := given_last_pair_of_fixed_prefix hfix hsite
  have hm : Measurable (fun a : Fin (n+3) → Curve => (a iL, a iR)) :=
    (measurable_pi_apply iL).prodMk (measurable_pi_apply iR)
  haveI : IsProbabilityMeasure ((condDistrib id (prefixPaths n) μ x).map (fun a => (a iL, a iR))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine pair_of_parts hL hR hO hC hk hw ?_ h1 h2
  refine AeFactor.ae_map_of_ae hm ?_
  filter_upwards [hfix, hord] with a ha hoa
  have e : a ⟨n, by omega⟩ = x (Fin.last n) := congrFun ha (Fin.last n)
  refine ⟨?_, ?_, hoa iL iR (show n+1 < n+2 by omega)⟩
  · rw [← e]; exact hoa _ iL (show n < n+1 by omega)
  · rw [← e]; exact hoa _ iR (show n < n+2 by omega)

end IGBlueprint.Lib.N14_4FinPr
