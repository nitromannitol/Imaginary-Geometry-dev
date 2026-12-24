import IGBlueprint.Lib.N78_MzbTxt

/-!
# Node 78.1, `cx_mass`: TEXT CHANGE of `EdgeTab`, `EdgeWordStep`, `EdgeMeanStep`, and of the condition on the field

**1. The table `EdgeTab` is wrong where the continuation `Cn` touches a wall.** `Cn` is the rest of the boundary line `X` after the landing point `y` of the seed line `L`. If the weight
of the wall is below `κ/2 - 2` (neighbours which touch), `X` touches this wall in a perfect set, at once after `y`. The last chamber sees `Cn` from the other side. At such a contact `F x` is real, so
the rows of `Cn` (which ask for points of the half plane on an interval) do not hold, and the wall row holds with the height of the wall. But the mean and the word have there the height of the side of
`Cn`. These `x` are uncountably many, so no finite exceptional set helps: `EdgeWordStep`, `EdgeMeanStep` and `EdgeMeanStepB` are false. Repair (`EdgeTabC`): a run along a line may touch the wall,
and the wall row asks for the wall on an interval around `x`.

**2. The held line `Lh` needs its gap.** `Witness` compares the curves; the index of the ray of `Lh` in the field is not read from the curve (as for `L`). For `8/3 < κ` the line `Lh` of
the field may land with another index; then its two sides have other values, and no tie speaks of them. Repair: one more clause of the condition, `HeldZero`: `Lh` lands with gap zero.
`WorldStepC K` and `ReadStepC K` are `WorldStepJ` and `ReadStepJ` for any condition `K`; the condition to be used is `joinedH`. The assemblies are here and in `N78_MzdAsm`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzd
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myz IGBlueprint.Lib.N78_Mzb
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-! ### The table -/

/-- Near `x` the map `φ` runs along `c` at the times `τ`; it may touch the wall. -/
def Along (φ : ℂ → ℂ) (c : Curve) (τ : ℝ → ℝ) (s t : ℝ) : Prop :=
  ContinuousOn τ (Ioo s t) ∧ ∀ x ∈ Ioo s t, τ x ∈ Icc (0 : ℝ) 1 ∧ pt (φ x) = c.run (τ x)

/-- `φ` runs along `c` with growing (falling) time on an interval around `x`, perhaps with contacts with the wall. -/
def FwdT (φ : ℂ → ℂ) (c : Curve) (x : ℝ) : Prop := ∃ s t : ℝ, x ∈ Ioo s t ∧ ∃ τ, Along φ c τ s t ∧ StrictMonoOn τ (Ioo s t)
def BwdT (φ : ℂ → ℂ) (c : Curve) (x : ℝ) : Prop := ∃ s t : ℝ, x ∈ Ioo s t ∧ ∃ τ, Along φ c τ s t ∧ StrictAntiOn τ (Ioo s t)

theorem Fwd.touch {φ : ℂ → ℂ} {c : Curve} {x : ℝ} (h : Fwd φ c x) : FwdT φ c x := by
  obtain ⟨s, t, hx, τ, h1, h2⟩ := h
  exact ⟨s, t, hx, τ, ⟨h1.1, fun y hy => (h1.2 y hy).2⟩, h2⟩
theorem Bwd.touch {φ : ℂ → ℂ} {c : Curve} {x : ℝ} (h : Bwd φ c x) : BwdT φ c x := by
  obtain ⟨s, t, hx, τ, h1, h2⟩ := h
  exact ⟨s, t, hx, τ, ⟨h1.1, fun y hy => (h1.2 y hy).2⟩, h2⟩

/-- `φ` is real on an interval around `x`. -/
def WallAt (φ : ℂ → ℂ) (x : ℝ) : Prop := ∀ᶠ t : ℝ in 𝓝 x, (φ (t : ℂ)).im = 0

/-- **The table, corrected**: `EdgeTab` with runs which may touch the wall, and with wall rows only inside an interval of the wall. -/
def EdgeTabC (p : PairParameters) (j σ : Bool) (zm zh : ℂ) (k : Three) (φ : ℂ → ℂ) (x b : ℝ) : Prop :=
  let L := Ray.limitPath hWin zm k.1
  let Lh := Ray.limitPath hWin zh k.2.2
  let θ := turn p j σ
  ((FwdT φ L x ∨ FwdT φ k.2.1 x) ∧ b = -lam p.q + turnF p.q x) ∨
  ((BwdT φ L x ∨ BwdT φ k.2.1 x) ∧ b = lam p.q + turnB p.q x) ∨
  (FwdT φ Lh x ∧ b = -lam p.q - θ * chi p.q + turnF p.q x) ∨
  (BwdT φ Lh x ∧ b = lam p.q - θ * chi p.q + turnB p.q x) ∨
  (WallAt φ x ∧ 0 < (φ x).re ∧ b = (movingWord p j).heights p.q (φ x).re + turnF p.q x) ∨
  (WallAt φ x ∧ (φ x).re < 0 ∧ b = (movingWord p j).heights p.q (φ x).re + turnB p.q x)

/-! ### The condition on the field -/

/-- The held line of the field lands on the wall with gap zero. -/
def HeldZero (p : PairParameters) (e : Exp) (j : Bool) (x : DirectedPair) (h : HField) : Prop :=
  ∃ y : ℝ, GapLands (zH e j x) (seedLine p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h) y

/-- **The condition**: the seed line goes along the boundary line from its first point on it, and the held line lands with gap zero. -/
def joinedH : Cond := fun p e j x h => joined p e j x h ∧ HeldZero p e j x h

/-- **Open** (law). `WorldStepJ` for the fields with the condition `K`. -/
def WorldStepC (K : Cond) : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (S : Source p P e) (D : ℝ), AEMeasurable (S.trial δ u D) S.μ →
    ∀ (j : Bool) (G : Set (DirectedPair × (Ray × Ray))), (∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G) → ∀ φ : AnnularCut × Curve → ℝ≥0∞, Measurable φ →
      ∫⁻ w, φ w ∂(onSuccess (S.R δ u D)).map (cxW j) ≤
        ∫⁻ x, (if SameLens e j (pr x j) then
          ∫⁻ h, (if K p e j x h then worth p e δ u D j G φ x h else 0) ∂(movingWord p j).field p.q else 0) ∂P

/-- The claim of `ReadStepJ` at one pair, for the fields with the condition `K`. -/
def ReadClaimC (K : Cond) : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∃ (κ : Three → ℕ) (E : Three → Set Sph) (St : ℕ → Stop), Measurable κ ∧ EdgeMeas E ∧ (∀ k, (St k).good) ∧
    ∀ g : ℕ → Three × Curve → ℂ → ℝ, (∀ k, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn (St k) (g k)) →
      ∃ Ln : ℕ → Set ((Three × Curve) × Curve), (∀ k, MeasurableSet (Ln k)) ∧ OnWitC K p u δ e D j G x fun h x' γ =>
        TermDraw p j (wOf e δ u D j x' γ) (cxTerm p j (wOf e δ u D j x' γ)) →
          AtWit p u δ e D j x Cn E (St (κ (threeAt p e j x Cn h))) (g (κ (threeAt p e j x Cn h))) (Ln (κ (threeAt p e j x Cn h))) h x' γ

def ReadStepC (K : Cond) : Prop := ForPairs (ReadClaimC K)

/-! ### The two parts on the edge -/

def EdgeWordClaimC (K : Cond) : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → OnCham K p u δ e D j G x Cn S fun h w D₀ v F =>
    ∃ E₀ : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E₀ → D₀.chart (realPt t) ∈ w.1.oneEdge →
      EdgeTabC p j (e.side j) (zM e j x) (zH e j x) (threeAt p e j x Cn h) (localCoord F) t (v.heights p.q t)

/-- **Open** (observation). `EdgeWordStep` with the corrected table. -/
def EdgeWordStepC (K : Cond) : Prop := ForPairs (EdgeWordClaimC K)

def EdgeMeanClaimC (K : Cond) : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → ∀ g, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn S g → OnCham K p u δ e D j G x Cn S fun h w D₀ v F =>
    let tab := EdgeTabC p j (e.side j) (zM e j x) (zH e j x) (threeAt p e j x Cn h) (localCoord F)
    ∀ a : ℂ → ℝ, Lift H (localCoord F) a → ∀ E₀ : Finset ℝ, OffEdgeB p.q (g (recAt p e j x Cn S h)) w.1 D₀ v F a E₀ →
      (∀ t : ℝ, t ≠ 0 → t ∉ E₀ → D₀.chart (realPt t) ∈ w.1.oneEdge → ∃ b, tab t b) →
        ∃ E₁ : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E₁ → D₀.chart (realPt t) ∈ w.1.oneEdge → ∀ b, tab t b → Reach p.q (g (recAt p e j x Cn S h)) F a t b

/-- **Open** (ties). `EdgeMeanStepB` with the corrected table. -/
def EdgeMeanStepC (K : Cond) : Prop := ForPairs (EdgeMeanClaimC K)

/-! ### Monotony in the condition -/

section Mono
variable {K K' : Cond} (hK : ∀ p e j x h, K' p e j x h → K p e j x h)
include hK

theorem OnWitC.mono {p : PairParameters} {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {j : Bool} {G : Set (DirectedPair × (Ray × Ray))} {x : DirectedPair}
    {R : HField → DirectedPair → Ray × Ray → Prop} (h : OnWitC K p u δ e D j G x R) : OnWitC K' p u δ e D j G x R :=
  Eventually.mono h fun _ a b => a (hK _ _ _ _ _ b)

theorem headWord_mono (h : HeadWordStepB K) : HeadWordStepB K' := fun hV =>
  N78_Myv.ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC S hS g hg => OnWitC.mono hK (a Cn hC S hS g hg)) (h hV)

theorem edgeWord_mono (h : EdgeWordStepC K) : EdgeWordStepC K' :=
  N78_Myv.ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC S hS => OnWitC.mono hK (a Cn hC S hS)) h

theorem edgeMean_mono (h : EdgeMeanStepC K) : EdgeMeanStepC K' :=
  N78_Myv.ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC S hS g hg => OnWitC.mono hK (a Cn hC S hS g hg)) h

end Mono

/-! ### The assembly of the terminal word -/

section Pair
attribute [local irreducible] edgeOf Curve.through Curve.firstTime Lift FwdT BwdT WallAt
variable {K : Cond} {p : PairParameters} {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {j : Bool} {x : DirectedPair}

theorem word_pairC {G₁ G₂ G₃ G₄ G₅ : Set (DirectedPair × (Ray × Ray))} (hp : p.good) (hs : SameLens e j (pr x j)) (hGr : GrowStep)
    (a₁ : HeadWordClaimB K p u δ e D j G₁ x) (a₂ : EdgeWordClaimC K p u δ e D j G₂ x) (a₃ : EdgeMeanClaimC K p u δ e D j G₃ x)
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

/-- **The terminal word**, for any condition. -/
theorem word_ofC {K : Cond} (hH : HeadWordStepB K) (hW : EdgeWordStepC K) (hM : EdgeMeanStepC K) (hE : ForPairs (EdgeClaimC K)) : ForPairs (WordClaimC K) := by
  intro p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₁, c₁, o₁⟩ := hH N78_Myr.vanishStep p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₂, c₂, o₂⟩ := hW p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₃, c₃, o₃⟩ := hM p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₄, c₄, o₄⟩ := opensStep K p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₅, c₅, o₅⟩ := hE p P hp hP u hu δ hm hf ht e D j
  refine ⟨G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ G₅))), conull_inter c₁ (conull_inter c₂ (conull_inter c₃ (conull_inter c₄ c₅))), ?_⟩
  filter_upwards [o₁, o₂, o₃, o₄, o₅] with x a₁ a₂ a₃ a₄ a₅ hs
  exact word_pairC hp hs growStep (a₁ hs) (a₂ hs) (a₃ hs) (a₄ hs) (a₅ hs)

end IGBlueprint.Lib.N78_Mzd
