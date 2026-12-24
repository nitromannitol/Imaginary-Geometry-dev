import IGBlueprint.Lib.N78_MzfCov

/-!
# Node 78.1, `cx_cond`: TEXT CHANGE of `BackStep`

`BackClaim` has the hypothesis "`O` is the observation on ALL witnesses in `G`", with the set `G` which `BackStep` chooses. `ObsStepJ` gives such an `O` only on the witnesses
in a set of its own, and a trial outside this set may have another observation. So the two cannot be put together: on `G ∩ G₁` the hypothesis holds, but the claim is known only
for `G`. Repair, `BackClaimO`: the claim brings its `O` itself. Then it is monotone in `G`. `backO_of`: it follows from `BackClaim` for all smaller sets (`BackStepH`) and `ObsStepJ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzt
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Mzf
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-- The set `R` of records of `BackClaim`, for one observation map `O`, one stop and one level. -/
def BackSet (p : PairParameters) (u : ℝ) (δ : Decor) (e : Exp) (D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))) (x : DirectedPair)
    (Cn : HField → Curve) (O : Three → OuterObservation) (S : Stop) (k₀ : ℕ) : Prop :=
  ∃ R : Set (Three × Curve), MeasurableSet R ∧ ∀ᵐ h ∂(movingWord p j).field p.q,
    let k := threeAt p e j x Cn h
    let r := recAt p e j x Cn S h
    let E := edgeOf (lensM e j x) (O k)
    (both p e j x h → ∀ x' γ, Witness p e δ u D j G x h x' γ → cutLevel u D (obs e δ x' γ) = k₀ →
      TipFits (lensM e j x) (wOf e δ u D j x' γ).1.stub S (lineAt p j h) → r ∈ R) ∧
    (r ∈ R → S.alive E (lineAt p j h) → Arrives (O k) (lensM e j x) (!j) ((S.rest (lineAt p j h)).through E) →
      both p e j x h ∧ Sides p e j x h ∧ ∀ x' γ, (x', γ) ∈ G → Fits p e j x h x' γ → GapZero e x' γ →
        Succeeds e δ u D x' γ ∧ cutLevel u D (obs e δ x' γ) = k₀ ∧
          TipFits (lensM e j x) (wOf e δ u D j x' γ).1.stub S (lineAt p j h))

/-- `BackClaim`, with the observation map chosen by the claim. -/
def BackClaimO : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∃ O : Three → OuterObservation, Measurable O ∧
    N78_Myz.OnWitC both p u δ e D j G x (fun h x' γ => obs e δ x' γ = O (threeAt p e j x Cn h)) ∧
    ∀ S : Stop, S.good → ∀ k₀ : ℕ, BackSet p u δ e D j G x Cn O S k₀

/-- **Open** (flow lines, plane). The converse, corrected. `ObsStepJ` may be used in its proof. -/
def BackStepO : Prop := ForPairs BackClaimO

/-- `BackClaim` for all sets inside `G₀`. -/
def BackStepH : Prop := ForPairs fun p u δ e D j G₀ x => ∀ G ⊆ G₀, BackClaim p u δ e D j G x

theorem backO_of (hB : BackStepH) (hO : N78_Myu.ObsStepJ) : BackStepO := by
  intro p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₁, c₁, o₁⟩ := hB p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₂, c₂, o₂⟩ := hO p P hp hP u hu δ hm hf ht e D j
  refine ⟨G₁ ∩ G₂, conull_inter c₁ c₂, ?_⟩
  filter_upwards [o₁, o₂] with x a₁ a₂ hs Cn hCn
  obtain ⟨O, hOm, b⟩ := a₂ hs Cn hCn
  have hob : N78_Myz.OnWitC both p u δ e D j (G₁ ∩ G₂) x (fun h x' γ => obs e δ x' γ = O (threeAt p e j x Cn h)) :=
    b.mono fun h hh hb x' γ hw => hh hb.1 x' γ (witness_mono (fun _ h => h.2) hw)
  exact ⟨O, hOm, hob, fun S hS k₀ => a₁ hs _ inter_subset_left Cn hCn O hOm hob S hS k₀⟩

/-- `ReadJoinStepH` with the corrected `BackStep`. `ObsStepJ` is not needed any more: `BackStepO` brings the observation map. -/
def ReadJoinStepO : Prop := SeenStep → BackStepO → N78_Myu.EdgeStepJ → N78_Myu.HeadStepJ → N78_Myu.ChamberStepJ →
  ForPairs (N78_Myz.WordClaimC N78_Mzd.joinedH) → N78_Myu.LandStepJ → ReadEqStep

end IGBlueprint.Lib.N78_Mzt
