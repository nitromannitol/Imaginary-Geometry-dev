import IGBlueprint.Lib.N27_4_Censor
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N30_2Rec

/-!
# Node 27.4: two slits read from one local field

For two slits determined by the field, the pair of windows is local for the intersection of the windows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem localOn_pair {m : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    {A B : HField → Window} (hA : Measurable A) (hB : Measurable B)
    (hcA : Containment (Background.proper hWin m) P id A)
    (hcB : Containment (Background.proper hWin m) P id B)
    {h' : HField → HField} (hm : Measurable h') (he : h' =ᵐ[P] id)
    {W : Window} (hW : W ≤ hWin) :
    N25_1.LocalOn (Background.proper hWin m) P h' (fun h => (A h, B h))
      (fun h => A h ⊓ B h) W := by
  obtain ⟨DA, a, hDA, ha, haE⟩ := censor_window hA hcA hW
  obtain ⟨DB, b, hDB, hb, hbE⟩ := censor_window hB hcB hW
  let F : HField → Fld W := fun x => restrictField W (h' x)
  have hF : Measurable F := (N2_3R.measurable_restrictField hW).comp hm
  let Q : Kernel (Fld W) HField := condDistrib h' F P
  have hG : Given P F h' Q := N21_2.given_condDistrib hF.aemeasurable hm.aemeasurable
  haveI hQM : IsMarkovKernel Q := inferInstanceAs (IsMarkovKernel (condDistrib h' F P))
  let replay : Fld W → Option (Window × Window) := fun T =>
    if T ∈ DA ∩ DB then some (a T, b T) else none
  have hreplay : Measurable replay :=
    Measurable.ite (hDA.inter hDB) (N30_2Rec.measurable_some'.comp (ha.prodMk hb)) measurable_const
  have hCI : N25_1.CondIndepGivenKernel P F h' (restrictField W : HField → Fld W) Q := by
    intro f g hf hg
    have hpair : Measurable fun q : Fld W × HField => f q.1 * g q.2 :=
      (hf.comp measurable_fst).mul (hg.comp measurable_snd)
    have hk : Measurable fun u : Fld W => f u * ∫⁻ T, g T ∂Q u := hf.mul hg.lintegral_kernel
    have hcp : P.map F ⊗ₘ Q = P.map fun x => (F x, h' x) :=
      compProd_map_condDistrib hF.aemeasurable hm.aemeasurable
    calc ∫⁻ x, f (F x) * g (h' x) ∂P
        = ∫⁻ q, f q.1 * g q.2 ∂(P.map fun x => (F x, h' x)) :=
          (lintegral_map hpair (hF.prodMk hm)).symm
      _ = ∫⁻ q, f q.1 * g q.2 ∂(P.map F ⊗ₘ Q) := by rw [hcp]
      _ = ∫⁻ u, ∫⁻ T, f u * g T ∂Q u ∂(P.map F) := Measure.lintegral_compProd hpair
      _ = ∫⁻ u, f u * ∫⁻ T, g T ∂Q u ∂(P.map F) :=
          lintegral_congr fun u => lintegral_const_mul (f u) hg
      _ = ∫⁻ x, f (F x) * ∫⁻ T, g T ∂Q (F x) ∂P := lintegral_map hk hF
  refine @N25_1.localOn_of_replay HField (Fld W) (Window × Window) _ _ _
    (Background.proper hWin m) P ‹IsProbabilityMeasure P› h' _ _ W F Q hQM hG hCI replay hreplay ?_
  filter_upwards [haE, hbE, he] with x h1 h2 h3
  have hx : h' x = x := h3
  have hwall : points hWin \ points (A x ⊓ B x) ⊆ points W ↔
      points hWin \ points (A x) ⊆ points W ∧ points hWin \ points (B x) ⊆ points W := by
    constructor
    · intro hs
      exact ⟨fun z hz => hs ⟨hz.1, fun hh => hz.2 hh.1⟩, fun z hz => hs ⟨hz.1, fun hh => hz.2 hh.2⟩⟩
    · rintro ⟨s1, s2⟩ z hz
      by_cases hzA : z ∈ points (A x)
      · exact s2 ⟨hz.1, fun hzB => hz.2 ⟨hzA, hzB⟩⟩
      · exact s1 ⟨hz.1, hzA⟩
  show (if restrictField W (h' x) ∈ DA ∩ DB then
      some (a (restrictField W (h' x)), b (restrictField W (h' x))) else none) =
    if points hWin \ points (A x ⊓ B x) ⊆ points W then some (A x, B x) else none
  rw [hx]
  by_cases hc : restrictField W x ∈ DA ∩ DB
  · rw [if_pos hc, if_pos (hwall.2 ⟨h1.1.1 hc.1, h2.1.1 hc.2⟩), h1.2 hc.1, h2.2 hc.2]
  · rw [if_neg hc, if_neg fun hh => hc ⟨h1.1.2 (hwall.1 hh).1, h2.1.2 (hwall.1 hh).2⟩]

end IGBlueprint.Lib.N27_4
