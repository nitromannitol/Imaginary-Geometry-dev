import IGBlueprint.Lib.N78_MzbTxt
import IGBlueprint.Lib.N78_MzbAgr
import IGBlueprint.Lib.N78_MzbVal
import IGBlueprint.Lib.N78_MypPic

/-!
# Node 78.1, `HeadWordStep`: one witness

`one_witness`: the chart `F` at the tip and the chart of the head differ by a boundary map `b` (`N78_Myp.Tr`); `chart_lim` carries the limits of `VanishStep`, and `words_agree`
compares the words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzb
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myz
open IGBlueprint.Lib.N78_Mxw (goes HeadOK headChart headArg headWord LineOK)
open IGBlueprint.Lib.N78_Myp (Tr Pic)
open IGBlueprint.Lib.N78_Myp.Pic (Z)
open IGBlueprint.Lib.N78_Mxh (Gd)
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters}

/-- **One witness**: the values off the edge. -/
theorem one_witness {s : ℝ} {j : Bool} {x x' : DirectedPair} (hp : p.good) (hx : orderedLifts (liftA x) (liftB x) x) {I : AnnularCut} {B : DirectedPair}
    (hg : Gd p s j x') (hpr : pr x' j = pr x j) (hst : I.stub = orderedPrefix x'.1 s) (hI : I.marked) (hsep : I.separated) (hsm : I.stubMark)
    (hB : crossProp I x' B) {D₀ : Chamber} (hD : D₀ ∈ I.disks (pr B j) (!j)) (hne : (closure D₀.U ∩ I.oneEdge).Nonempty) {v : Word}
    (hv : I.terminalWord p (!j) (pr B j) D₀ v) {z : ℂ} (hz : Holds (pr x j) z)
    {X : Curve} (hX : (lensAtSeed (pr x j) z).traversal (relativeLift (heldLift (pr x j)) (pr x' (!j))).packedLine = X) (hXs : X.trace ⊆ closure half)
    {S : Stop} (hS : S.good) {E : Set Sph} (hal : S.alive E X) (hT : TipFits (lensAtSeed (pr x j) z) I.stub S X)
    (hcut : ∀ S' : PrefixStop, S = some S' → ∃ (a : Stage) (T : ℝ≥0), a ∈ StrongMarkov.GoodSt ∧ a ∈ StrongMarkov.wordM (movingWord p j) ∧
      N78_Myq.Cut (movingWord p j) a T ∧ a.segment T = S.head X)
    {zm zh : ℂ} {k : Three} (hlh : LineOK zh k.2.2) (hEc : IsClosed E) (hgo : GoesOn zm k) (hed : EdgeOK zm zh k E)
    (hh : HeadOK (movingWord p j) (S.head X) (headChart S (S.head X)) (headArg S (S.head X)) (headWord S (movingWord p j) (S.head X))) {g : ℂ → ℝ}
    (hbv : ∀ x₀ r₀ : ℝ, 0 < r₀ → (∀ u ∈ H, ‖u - x₀‖ < r₀ → localCoord (headChart S (S.head X)) u ∉ recSet zm zh (k, S.head X)) →
      Tendsto (fun u => g (localCoord (headChart S (S.head X)) u) - chi p.q * headArg S (S.head X) u -
        (headWord S (movingWord p j) (S.head X)).mean p.q u) (𝓝[H] (x₀ : ℂ)) (𝓝 0))
    {F : SphereMap} (hF : ChamberFits (lensAtSeed (pr x j) z) I D₀ (recSet zm zh (k, S.head X)) E (S.head X).finish F) :
    ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧ ∃ E₀ : Finset ℝ, OffEdgeB p.q g I D₀ v F a E₀ := by
  obtain ⟨Dm, V, P₀, hVr⟩ := N78_Myp.pic_of hlh hEc hgo hed (head_off hal) hh hF.start hF.out hF.ext
  obtain ⟨φ, b, T₀⟩ := P₀.exists_Tr
  obtain ⟨-, -, -, hw₁, -, -, -, -, ha₁⟩ := hh
  obtain ⟨a, hla, hlim⟩ := chart_lim P₀ T₀ hVr ha₁ hbv
  have hhX : (S.head X).trace ⊆ X.trace ∨ S = none := by
    cases S with
    | none => exact Or.inr rfl
    | some S =>
      left
      have h1 : Stop.head (some S) X = S.cut X := ite_eq_left hal.1.1
      obtain ⟨θ, hθ, e'⟩ := (hS.1.2.2 _ hal.1.1).1
      rw [h1, ← e', N15_1.trace_part _ le_rfl hθ.1 hθ.2]
      exact image_mono (Icc_subset_Icc_right hθ.2)
  obtain ⟨hwI, hag⟩ := words_agree hp hx hg hpr hst hI hsep hsm hB hD hne hz hX hXs hal hT hcut hhX hw₁.1 hF P₀.pE P₀.vh P₀.e T₀
  set w₁ := headWord S (movingWord p j) (S.head X) with hw₁d
  have hfin : {t | t ∈ Z E F ∧ b t ∈ w₁.breaks}.Finite :=
    Set.Finite.of_finite_image ((w₁.breaks.finite_toSet).subset (by rintro _ ⟨t, ht, rfl⟩; exact ht.2)) fun s hs t ht h => T₀.mono.injOn hs.1 ht.1 h
  refine ⟨a, hla, v.breaks ∪ (I.word p (!j) (pr B j) D₀).breaks ∪ hfin.toFinset, fun t h0 htE hoff => ?_⟩
  rw [Finset.mem_union, Finset.mem_union, not_or, not_or, Set.Finite.mem_toFinset] at htE
  obtain ⟨⟨e1, e2⟩, e3⟩ := htE
  have htZ : t ∈ Z E F := fun h1 => hoff ((hF.edge _ (N9_8.realPt_mem_closure_half t)).1 h1)
  have e4 : b t ∉ w₁.breaks := fun h1 => e3 ⟨htZ, h1⟩
  obtain ⟨k1, k2⟩ := hag t htZ h0 e2 e4
  obtain ⟨l1, l2⟩ := hlim t htZ
  refine ⟨?_, fun h1 => l2 (k2 h1)⟩
  unfold N78_Myz.Reach
  rw [term_heights hv hwI p.q h0 e1 e2 hoff, k1]
  exact l1 fun h1 => e4 (N78_Myg.marks_iff.2 h1)

end IGBlueprint.Lib.N78_Mzb
