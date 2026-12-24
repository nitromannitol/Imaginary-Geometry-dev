import IGBlueprint.Lib.PrintedP4CoverHolds
import IGBlueprint.Lib.PrintedP4OSAssembly
import IGBlueprint.Lib.PrintedP4OSContact
import IGBlueprint.Lib.PrintedP4WholeInputs

/-!
# The one-sided ends along whole lines

`core_whole` is the statement at one sample point, where the component is read at the component of the traces and the
real line at `a` if that is compact, and otherwise at the union of the components which are not compact.
`oneSidedEndsFull_of` is `OneSidedEndsFull` from the two statements about two lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Bornology
open scoped Classical Real unitInterval NNReal ENNReal

namespace IGBlueprint.PrintedIV.OneSidedAssembly

open IGBlueprint IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N30_1Fin
open IGBlueprint.PrintedIV.OneSidedLife IGBlueprint.PrintedIV.OneSidedPaths
open IGBlueprint.PrintedIV.OneSidedRays IGBlueprint.PrintedIV.OneSidedCore
open IGBlueprint.PrintedIV.OneSidedTopo

theorem core_whole {p q : ℕ} (z0 : ℂ) (hz0H : z0 ∈ H) (L : Fin p → Set ℂ) (Y : Fin p → ℝ → ℂ) (T : Fin p → Set ℂ)
    (x : Fin p → ℝ) (γ : Fin q → Ray) (z : Fin q → ℂ) (t : Fin q → EReal) (Jp : Finset ℝ) (A : Fin q → Passage)
    (B : Fin p → Passage) (hLc : ∀ i, IsClosed (L i)) (hLp : ∀ i, IsPreconnected (L i))
    (hLx : ∀ i, (x i : ℂ) ∈ L i) (hLd : ∀ i, ∀ y ∈ L i, y ≠ (x i : ℂ) → y ∈ closure (L i ∩ H))
    (hTL : ∀ i, T i ⊆ L i)
    (hlines : ∀ i, z0 ∉ L i → (L i).Subsingleton ∨ ∃ c β, LineData (Y i) z0 c β ∧
      (∀ u ∈ Ioo 0 c, Y i u ∈ T i) ∧ (fun w => (w - z0)⁻¹) '' L i ⊆ β '' Icc 0 1)
    (hll : ∀ i j, ∀ (c c' : ℝ) (β β' : ℝ → ℂ), LineData (Y i) z0 c β → LineData (Y j) z0 c' β' →
      (∀ u ∈ Ioo 0 c, Y i u ≠ z0) → Apart β β')
    (hrl : ∀ j i (a : ℝ → ℝ), Continuous a → StrictMono a → (∀ r, a r ∈ life (γ j) (z j)) →
      (∀ r, rpos (γ j) (z j) (a r) ≠ z0) → ∀ (α : ℝ → ℂ) (g : ℝ → ℝ),
      ArcOf α (fun r => (rpos (γ j) (z j) (a r) - z0)⁻¹) g →
      ∀ (c : ℝ) (β : ℝ → ℂ), LineData (Y i) z0 c β → Apart α β)
    (hG : ∀ j, Good (γ j) (z j)) (hzH : ∀ j, z j ∈ H)
    (hland : ∀ j, (∃ w : ℝ, Tendsto (rpos (γ j) (z j)) (late (life (γ j) (z j))) (𝓝 (w : ℂ))) ∨
      Tendsto (rpos (γ j) (z j)) (late (life (γ j) (z j))) (cobounded ℂ))
    (hpair : ∀ i j (a a' c c' : ℝ → ℝ) (A C : Set ℝ), Clock a a' A → Clock c c' C → A ⊆ life (γ i) (z i) →
      C ⊆ life (γ j) (z j) → PairRule (rpos (γ i) (z i) ∘ a) (rpos (γ j) (z j) ∘ c))
    (hAI : ∀ j, (A j).I = life (γ j) (z j))
    (hApos : ∀ j, EqOn (A j).pos (rpos (γ j) (z j)) (life (γ j) (z j)))
    (hBI : ∀ i, (B i).I = Ioo 0 1) (hBpos : ∀ i, (B i).pos = Y i) :
    let U := (⋃ i, L i) ∪ ⋃ j, closure ((A j).pos '' ((A j).I ∩ {s : ℝ | (s : EReal) ≤ t j}))
    let F := U ∪ range Complex.ofReal
    z0 ∈ H \ U →
      let V := connectedComponentIn (H \ U) z0
      ∀ a ∈ closure V ∩ F,
        CollarOneSided A (fun j => (A j).I ∩ {s : ℝ | (s : EReal) < t j}) B
          (fun i => {r ∈ (B i).I | (B i).pos r ∈ T i}) U Jp V
          (connectedComponentIn
            (if IsCompact (connectedComponentIn F a) then connectedComponentIn F a else wideSet F)ᶜ z0) := by
  intro U F hz0U V a ha
  have hz0i : 0 < z0.im := hz0H
  have hz0F : z0 ∉ F := by
    rintro (h0 | ⟨y, hy⟩)
    · exact hz0U.2 h0
    · rw [← hy] at hz0i
      simp at hz0i
  have h := core_gen z0 hz0H L Y T x γ z t Jp A B hLc hLp hLx hLd hTL hlines hll hrl hG hzH hland hpair hAI
    hApos hBI hBpos hz0U a ha
  split_ifs with hcomp
  · have haK : a ∈ connectedComponentIn F a := mem_connectedComponentIn ha.2
    refine h _ haK (connectedComponentIn_subset _ _) (fun y hy => ?_) ?_ ?_
    · rw [connectedComponentIn_eq hy]
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn haK fun v hv h' => h'.2 hv
    · refine (isPreconnected_connectedComponentIn.image _ fun w hw => ?_).closure
      refine ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 fun e => hz0F ?_)).continuousWithinAt
      have e' : w = z0 := e
      exact e' ▸ connectedComponentIn_subset _ _ hw
  -- the components which are not compact
  let S : Unit ⊕ Fin p ⊕ Fin q → Set ℂ := Sum.elim (fun _ => range Complex.ofReal)
    (Sum.elim L fun j => closure ((A j).pos '' ((A j).I ∩ {s : ℝ | (s : EReal) ≤ t j})))
  have hFS : F = ⋃ i, S i := by
    apply Subset.antisymm
    · refine union_subset (union_subset (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_)) ?_
      · exact subset_iUnion S (.inr (.inl i))
      · exact subset_iUnion S (.inr (.inr j))
      · exact subset_iUnion S (.inl ())
    · refine iUnion_subset fun i => ?_
      rcases i with _ | i | j
      · exact subset_union_right
      · exact (subset_iUnion L i).trans (subset_union_left.trans subset_union_left)
      · exact (subset_iUnion (fun j => closure ((A j).pos '' ((A j).I ∩ {s : ℝ | (s : EReal) ≤ t j}))) j).trans
          (subset_union_right.trans subset_union_left)
  have hSc : ∀ i, IsClosed (S i) := by
    rintro (_ | i | j)
    · exact Complex.isometry_ofReal.isClosedEmbedding.isClosed_range
    · exact hLc i
    · exact isClosed_closure
  have hSp : ∀ i, IsPreconnected (S i) := by
    rintro (_ | i | j)
    · exact isPreconnected_range Complex.continuous_ofReal
    · exact hLp i
    · have hl : ∀ s ∈ (A j).I ∩ {s : ℝ | (s : EReal) ≤ t j}, s ∈ life (γ j) (z j) := fun s hs => by
        rw [← hAI j]
        exact hs.1
      have hcont : ContinuousOn (A j).pos ((A j).I ∩ {s : ℝ | (s : EReal) ≤ t j}) :=
        ((hG j).continuousOn.mono hl).congr fun s hs => hApos j (hl s hs)
      refine (IsPreconnected.image ?_ _ hcont).closure
      rw [hAI j]
      refine Set.OrdConnected.isPreconnected ⟨fun u hu v hv w hw => ?_⟩
      exact ⟨life_lower hw.2 hv.1, (EReal.coe_le_coe_iff.2 hw.2).trans hv.2⟩
  obtain ⟨h1, h2, h3⟩ := noncompact_facts S hSc hSp (z0 := z0) (hFS ▸ hz0F) (K := wideSet F) hFS rfl
  have haK : a ∈ wideSet F := ⟨ha.2, hcomp⟩
  have hKF : wideSet F ⊆ F := fun y hy => hy.1
  refine h _ haK hKF (fun y hy w hw => ?_) ?_ h3
  · refine ⟨connectedComponentIn_subset _ _ hw, ?_⟩
    rw [← connectedComponentIn_eq hw]
    exact hy.2
  · exact subset_comp_of_unbounded h1 disjoint_sdiff_right h2 haK

/-- **One-sided finiteness for several lines, stopped or whole**, from the two statements about two lines. -/
theorem oneSidedEndsFull_of (hcov : CoverShared) (hLP : LinePairFinite) : OneSidedEndsFull := by
  intro Ω _ P _ p q k hk b hb h hh hlaw x φ hgap z θ η ζ γ hη hγ
  have hzH : ∀ j, z j ∈ H := fun j => (hγ j).1
  have hfine : ∀ᵐ ω ∂P, ∀ j, Lib.N28_2Fin.Fine (around hWin (z j)) (γ j ω) := ae_all_iff.2 fun j =>
    Lib.N28_2Fin.ae_fine Lib.N22_1Fin.n22_1_of Lib.N23_1Fin.n23_1 (Lib.N26_1Fin.flow_good k hk) hk.2
      (Lib.N43_1Fin.half_fits hb) (hγ j)
  have hland : ∀ᵐ ω ∂P, ∀ j, (∃ w : ℝ, Tendsto (rpos (γ j ω) (z j)) (late (life (γ j ω) (z j))) (𝓝 (w : ℂ))) ∨
      Tendsto (rpos (γ j ω) (z j)) (late (life (γ j ω) (z j))) (cobounded ℂ) := ae_all_iff.2 fun j =>
    ae_landing k hk b hb h hlaw (z j) (hzH j) (θ j) (γ j) (hγ j)
  have hrl : ∀ᵐ ω ∂P, ∀ j i, ∀ (z0 : ℂ) (a : ℝ → ℝ), Continuous a → StrictMono a →
      (∀ r, a r ∈ life (γ j ω) (z j)) → (∀ r, rpos (γ j ω) (z j) (a r) ≠ z0) → ∀ (α : ℝ → ℂ) (g : ℝ → ℝ),
      ArcOf α (fun r => (rpos (γ j ω) (z j) (a r) - z0)⁻¹) g → ∀ (c : ℝ) (β : ℝ → ℂ),
      LineData (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))).pos z0 c β → Apart α β :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i =>
      ae_apart_ray_line hcov P k (x i) (θ j) (φ i) (z j) hk b hb h hh hlaw (γ j) (hγ j) (η i) (ζ i) (hη i)
  have hdense := ae_all_iff.2 fun i => ae_dense (hη i)
  filter_upwards [ae_life k hk b hb h hlaw z θ γ hγ, hfine, hland, hrl, hdense,
    ae_line_arcs P k hk b hb h hh hlaw x φ η ζ hη, ae_apart_lines hLP P k hk b hb h hh hlaw x φ hgap η ζ hη]
    with ω hlife hf hl hr hd hla hll s hs t w A B U F z0 hz0
  set τ : Fin q → EReal := fun j => if w j then ⊤ else (t j : EReal) with hτ
  have e1 : ∀ (j : Fin q) (S : Set ℝ), (if w j then S else S ∩ Iic (t j)) = S ∩ {s : ℝ | (s : EReal) ≤ τ j} := by
    intro j I
    ext s
    by_cases hw : w j <;> simp [hτ, hw]
  have e2 : ∀ (j : Fin q) (S : Set ℝ), (if w j then S else S ∩ Iio (t j)) = S ∩ {s : ℝ | (s : EReal) < τ j} := by
    intro j I
    ext s
    by_cases hw : w j <;> simp [hτ, hw, EReal.coe_lt_top]
  have hU : U = (⋃ i, closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s i})) ∪
      ⋃ j, closure ((A j).pos '' ((A j).I ∩ {s : ℝ | (s : EReal) ≤ τ j})) := by
    simp only [U, e1]
  have hTA : (fun j => if w j then (A j).I else (A j).I ∩ Iio (t j)) =
      fun j => (A j).I ∩ {s : ℝ | (s : EReal) < τ j} := funext fun j => e2 j _
  intro V a ha
  simp only [hTA, F, V] at ha ⊢
  rw [hU] at hz0 ha ⊢
  have hx : ∀ i, (x i : ℂ) ∈ closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s i}) := fun i =>
    subset_closure ⟨0, by simp, (hd i).1⟩
  refine core_whole z0 hz0.1 (fun i => closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s i}))
    (fun i => (B i).pos) (fun i => η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) < s i}) x (fun j => γ j ω) z τ b.changes A B
    (fun _ => isClosed_closure) (fun i => ((hd i).2 (s i) (hs i)).1.closure) hx
    (fun i => ((hd i).2 (s i) (hs i)).2)
    (fun i => (image_mono (show {u : ℝ≥0 | (u : ℝ≥0∞) < s i} ⊆ {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s i} from
      fun _ hu => le_of_lt (α := ℝ≥0∞) hu)).trans subset_closure)
    (fun i hz => ?_) (fun i j => hll z0 hz0.1 i j) (fun j i => hr j i z0) hlife.1 hzH hl hlife.2
    (fun _ => rfl) (fun j s hs => (hf j).pos_eq hs) (fun _ => rfl) (fun _ => rfl) hz0 a ha
  rcases hla z0 hz0.1 i (s i) (hs i) hz with h1 | ⟨c, β, h1, h2, h3, -⟩
  · exact Or.inl h1
  · exact Or.inr ⟨c, β, h1, fun u hu => (h2 u hu).1, h3⟩

end IGBlueprint.PrintedIV.OneSidedAssembly

namespace IGBlueprint.PrintedIV

/-- One-sided ends along whole interior lines. -/
theorem oneSidedEndsFull : OneSidedEndsFull :=
  OneSidedAssembly.oneSidedEndsFull_of coverShared_holds OneSidedContact.linePairFinite


end IGBlueprint.PrintedIV
