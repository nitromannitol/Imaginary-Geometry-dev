import IGBlueprint.Lib.N78_MyzJnd

/-!
# Node 78.1, `cx_mass`: TEXT CHANGE of `HeadWordStep` and `EdgeMeanStep`

`OffEdge` asks that the argument `a` tends to `0` at every `x` off the edge with `F x` on the wall, except finitely many. This fails if the first path moves and its
line touches the held path: a point `F x` where the stopped line touches the right wall is also seen from the left side of the line, there `F x` is real too, but the argument of the
derivative follows the line and does not tend to `0`; for `2 < κ` and small weights there are infinitely many such points. True, and enough next to the edge: the
argument tends to `0` at `x` if `F` is real on an interval around `x`. `OffEdgeB` has this clause; the rest of the words is unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzb
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myz
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-- The values off the edge, except at the points of `E₀`: the heights of `v`; inside an interval on the wall the argument is 0. -/
def OffEdgeB (q : ℝ) (g : ℂ → ℝ) (I : AnnularCut) (D₀ : Chamber) (v : Word) (F : SphereMap) (a : ℂ → ℝ) (E₀ : Finset ℝ) : Prop :=
  ∀ x : ℝ, x ≠ 0 → x ∉ E₀ → D₀.chart (realPt x) ∉ I.oneEdge →
    Reach q g F a x (v.heights q x) ∧ ((∀ᶠ t : ℝ in 𝓝 x, (localCoord F t).im = 0) → Tendsto a (𝓝[H] (x : ℂ)) (𝓝 0))

def HeadWordClaimB (K : Cond) : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → ∀ g, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn S g → OnCham K p u δ e D j G x Cn S fun h w D₀ v F =>
    ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧ ∃ E₀ : Finset ℝ, OffEdgeB p.q (g (recAt p e j x Cn S h)) w.1 D₀ v F a E₀

/-- `HeadWordStep` with the corrected clause. -/
def HeadWordStepB (K : Cond) : Prop := N78_Mxw.VanishStep → ForPairs (HeadWordClaimB K)

def EdgeMeanClaimB (K : Cond) : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → ∀ g, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn S g → OnCham K p u δ e D j G x Cn S fun h w D₀ v F =>
    let tab := EdgeTab p j (e.side j) (zM e j x) (zH e j x) (threeAt p e j x Cn h) (localCoord F)
    ∀ a : ℂ → ℝ, Lift H (localCoord F) a → ∀ E₀ : Finset ℝ, OffEdgeB p.q (g (recAt p e j x Cn S h)) w.1 D₀ v F a E₀ →
      (∀ t : ℝ, t ≠ 0 → t ∉ E₀ → D₀.chart (realPt t) ∈ w.1.oneEdge → ∃ b, tab t b) →
        ∃ E₁ : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E₁ → D₀.chart (realPt t) ∈ w.1.oneEdge → ∀ b, tab t b → Reach p.q (g (recAt p e j x Cn S h)) F a t b

/-- **Open** (ties). `EdgeMeanStep` with the corrected clause in its hypothesis. -/
def EdgeMeanStepB (K : Cond) : Prop := ForPairs (EdgeMeanClaimB K)

section Pair
attribute [local irreducible] edgeOf Curve.through Curve.firstTime Lift Fwd Bwd
variable {K : Cond} {p : PairParameters} {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {j : Bool} {x : DirectedPair}

theorem word_pairB {G₁ G₂ G₃ G₄ G₅ : Set (DirectedPair × (Ray × Ray))} (hp : p.good) (hs : SameLens e j (pr x j)) (hGr : GrowStep)
    (a₁ : HeadWordClaimB K p u δ e D j G₁ x) (a₂ : EdgeWordClaim K p u δ e D j G₂ x) (a₃ : EdgeMeanClaimB K p u δ e D j G₃ x)
    (a₄ : OpensClaim K p u δ e D j G₄ x) (a₅ : EdgeClaimC K p u δ e D j G₅ x) : WordClaimC K p u δ e D j (G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ G₅)))) x := by
  intro Cn hCn S hS g hg
  have b₁ := (a₁ Cn hCn S hS g hg).mono (G' := G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ G₅)))) fun _ h => h.1
  have b₂ := (a₂ Cn hCn S hS).mono (G' := G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ G₅)))) fun _ h => h.2.1
  have b₃ := (a₃ Cn hCn S hS g hg).mono (G' := G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ G₅)))) fun _ h => h.2.2.1
  have b₄ := (a₄ Cn hCn S hS).mono (G' := G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ G₅)))) fun _ h => h.2.2.2.1
  have b₅ := a₅ Cn hCn
  have b₆ := hGr p hp j (e.side j) (zM e j x) (zH e j x) (N78_Mxf.point_mem hs.1) (N78_Mxf.point_mem hs.2.1) Cn hCn S hS g hg
  have b₇ := hg.1.1
  filter_upwards [b₁, b₂, b₃, b₄, b₅, b₆, b₇] with h c₁ c₂ c₃ c₄ c₅ c₆ c₇
  intro hK x' γ hW w E r ha hT D₀ hD₀ hE v hv F hF
  obtain ⟨f₁, f₂⟩ := c₅ hK x' γ (witness_mono (fun _ h => h.2.2.2.2) hW)
  refine ⟨c₄ hK x' γ hW f₁ f₂ ha hT D₀ hD₀ hE v hv F hF, ?_⟩
  obtain ⟨a, hla, E₀, d₁⟩ := c₁ hK x' γ hW f₁ f₂ ha hT D₀ hD₀ hE v hv F hF
  obtain ⟨E₂, d₂⟩ := c₂ hK x' γ hW f₁ f₂ ha hT D₀ hD₀ hE v hv F hF
  obtain ⟨E₁, d₃⟩ := c₃ hK x' γ hW f₁ f₂ ha hT D₀ hD₀ hE v hv F hF a hla (E₀ ∪ E₂)
    (fun t h0 ht hne => d₁ t h0 (fun h => ht (Finset.mem_union_left _ h)) hne) fun t h0 ht he => ⟨_, d₂ t h0 (fun h => ht (Finset.mem_union_right _ h)) he⟩
  obtain ⟨z₀, hz₀, hExt⟩ := hF.ext
  refine ⟨a, hla, same_mean (E := insert 0 (E₀ ∪ (E₁ ∪ E₂))) hExt hla c₇ (fun s => (c₆ F ⟨z₀, hz₀, hExt⟩ s).1) (fun s => (c₆ F ⟨z₀, hz₀, hExt⟩ s).2) fun t ht => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at ht
  obtain ⟨h0, h1, h2, h3⟩ := ht
  by_cases he : D₀.chart (realPt t) ∈ (wOf e δ u D j x' γ).1.oneEdge
  · exact d₃ t h0 h2 he _ (d₂ t h0 h3 he)
  · exact (d₁ t h0 h1 he).1

end Pair

/-- **The assembly** (`N78_Myz.word_of` over the corrected texts). -/
theorem word_ofB {K : Cond} (hV : N78_Mxw.VanishStep) (hH : HeadWordStepB K) (hW : EdgeWordStep K) (hM : EdgeMeanStepB K) (hO : OpensStep K)
    (hE : ForPairs (EdgeClaimC K)) (hG : GrowStep) : ForPairs (WordClaimC K) := by
  intro p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₁, c₁, o₁⟩ := hH hV p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₂, c₂, o₂⟩ := hW p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₃, c₃, o₃⟩ := hM p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₄, c₄, o₄⟩ := hO p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₅, c₅, o₅⟩ := hE p P hp hP u hu δ hm hf ht e D j
  refine ⟨G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ G₅))), conull_inter c₁ (conull_inter c₂ (conull_inter c₃ (conull_inter c₄ c₅))), ?_⟩
  filter_upwards [o₁, o₂, o₃, o₄, o₅] with x a₁ a₂ a₃ a₄ a₅ hs
  exact word_pairB hp hs hG (a₁ hs) (a₂ hs) (a₃ hs) (a₄ hs) (a₅ hs)

/-- **The terminal word on fields with `Joined`.** -/
theorem wordStepJ_ofB (hH : HeadWordStepB joined) (hW : EdgeWordStep joined) (hM : EdgeMeanStepB joined) (hE : N78_Myu.EdgeStepJ) : N78_Myu.WordStepJ :=
  N78_Myv.ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC S hS g hg => joined_iff.1 (a Cn hC S hS g hg))
    (word_ofB N78_Myr.vanishStep hH hW hM (opensStep joined) (N78_Myv.ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC => joined_iff.2 (a Cn hC)) hE) growStep)

/-- **`ReadStepJ`** over the corrected texts. -/
theorem readStepJ_ofB (hO : N78_Myu.ObsStepJ) (hE : N78_Myu.EdgeStepJ) (hH : N78_Myu.HeadStepJ) (hC : N78_Myu.ChamberStepJ) (hL : N78_Myu.LandStepJ)
    (h₁ : HeadWordStepB joined) (h₂ : EdgeWordStep joined) (h₃ : EdgeMeanStepB joined) : N78_Myu.ReadStepJ :=
  N78_Myu.readStepJ_of hO hE hH hC (wordStepJ_ofB h₁ h₂ h₃ hE) hL

end IGBlueprint.Lib.N78_Mzb
