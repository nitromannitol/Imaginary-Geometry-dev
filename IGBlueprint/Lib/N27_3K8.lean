import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N27_3K8Same
import IGBlueprint.Lib.N27_3K8Det
import IGBlueprint.Lib.N27_5FinFam
import IGBlueprint.Lib.N29_2Reindex
import IGBlueprint.Lib.N23_1Final
import IGBlueprint.Lib.N28_2FinOne

/-!
# Node 27.3, piece K8: the facts about pairs pass from proper windows to every background

`plane_transfer`: the rule at first contacts and persistence hold in every background, once they hold in all
proper windows. Two rays in a background are seen up to their exits from two bounded windows. There they are
the rays of a family over the zero boundary field of a large disc around the origin (`exists_reference`), up
to a null set and with the same lifts, so that the two passages agree up to the exits. The same argument
serves for the plane and for the proper windows, whether or not they contain the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K8

open IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin

/-- Two bounded windows of the domain lie in a bounded open subset and in a large disc. -/
theorem exists_windows {b : Background} {z : Fin 2 → ℂ} {V : Fin 2 → Window} (h0 : ∀ i, (0 : ℂ) ∈ points (V i))
    (hc : ∀ i, IsConnected (points (V i))) (hK : ∀ i, IsCompact (closure (points (V i))))
    (hU : ∀ i, ∀ w ∈ closure (points (V i)), w + z i ∈ points b.U) :
    ∃ (O : Window) (R : ℝ), 0 < R ∧ (∀ i, Ob b (z i) (V i) O) ∧
      ∀ i, Ob (.proper (ballWin 0 R) 0) (z i) (V i) O := by
  let K : Set ℂ := ⋃ i, (· + z i) '' closure (points (V i))
  have hKc : IsCompact K := isCompact_iUnion fun i => (hK i).image (by fun_prop)
  have hKU : K ⊆ points b.U := iUnion_subset fun i => by
    rintro _ ⟨w, hw, rfl⟩; exact hU i w hw
  obtain ⟨G, hG, hKG, hGU, hGc⟩ := exists_open_between_and_isCompact_closure hKc b.U.isOpen hKU
  obtain ⟨R, hR⟩ := hGc.isBounded.subset_ball (0 : ℂ)
  have hpG : points (win G) = G := hG.interior_eq
  have hpB : ∀ r : ℝ, points (ballWin 0 r) = ball 0 r := fun r => Metric.isOpen_ball.interior_eq
  have hR' : closure G ⊆ ball 0 (max R 1) := hR.trans (ball_subset_ball (le_max_left _ _))
  have hin : ∀ i, insideCompactly (V i) (around (win G) (z i)) := fun i =>
    ⟨hK i, fun w hw => mem_around.2 (by rw [hpG]; exact hKG (mem_iUnion.2 ⟨i, w, hw, rfl⟩))⟩
  have hz : ∀ i, z i ∈ points (win G) := fun i => by
    have := mem_around.1 ((hin i).2 (subset_closure (h0 i)))
    rwa [zero_add] at this
  refine ⟨win G, max R 1, lt_max_of_lt_right one_pos, fun i => ⟨hz i, h0 i, hc i, hin i, ?_⟩,
    fun i => ⟨hz i, h0 i, hc i, hin i, ?_⟩⟩
  · exact ⟨by rw [hpG]; exact hGc, by rw [hpG]; exact hGU⟩
  · refine ⟨by rw [hpG]; exact hGc, ?_⟩
    show closure (points (win G)) ⊆ points (ballWin 0 (max R 1))
    rw [hpG, hpB]; exact hR'

/-- An injectively selected subfamily is a family. -/
theorem precomp {ι κ : Type} {Ω : Type} [MeasurableSpace Ω] {b : Background} {k : ℝ} {P : Measure Ω}
    {z : ι → ℂ} {θ : ι → ℝ} {h : Ω → Fld b.U} {γ : Ω → ι → Ray} (hg : OrdinaryFamily b k P z θ h γ)
    (e : κ → ι) (he : Function.Injective e) :
    OrdinaryFamily b k P (z ∘ e) (θ ∘ e) h (fun x i => γ x (e i)) :=
  ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, fun i => hg.2.2.2.2.1 (e i),
    N29_2.independentOver_precomp_map hg.2.2.2.2.2 e he (fun _ => id) fun _ => measurable_id⟩

/-- The two facts about one pair of passages. -/
def Good2 (k : ℝ) (a b : Passage) : Prop :=
  (∀ T s t, a.firstAt b T s t → a.rule b k s t) ∧
    ∀ s t, a.freshAt b s t → a.matchedIn b k s t → a.matchedOut b k s t

section Reference

variable {k : ℝ} (hk : flowing k)
    (h1 : ∀ (U : Window) (m : ℂ → ℝ), properData U m → FirstRule k (.proper U m))
    (h2 : ∀ (U : Window) (m : ℂ → ℝ), properData U m → Persist k (.proper U m))
include hk h1 h2

/-- **The pair is seen in a large disc.** For almost every pair of rays of the background there is a pair
of fine rays in a disc with both facts and with the same rays stopped at the exits from `V`. -/
theorem exists_reference {b : Background} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : Fin 2 → ℂ}
    {θ : Fin 2 → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray} (hf : OrdinaryFamily b k P z θ h γ)
    {V : Fin 2 → Window} (h0 : ∀ i, (0 : ℂ) ∈ points (V i))
    (hc : ∀ i, IsConnected (points (V i))) (hK : ∀ i, IsCompact (closure (points (V i))))
    (hU : ∀ i, ∀ w ∈ closure (points (V i)), w + z i ∈ points b.U) :
    ∀ᵐ x ∂P, ∃ (W : Window) (g : Fin 2 → Ray), (∀ i, insideCompactly (V i) (around W (z i))) ∧
      (∀ i, Rg (.flow k 0 0) (around W (z i)) (g i)) ∧ (∀ i, Fine (around W (z i)) (g i)) ∧
      (∀ i, Ray.stop (around W (z i)) (V i) (g i) = Ray.stop (around b.U (z i)) (V i) (γ x i)) ∧
      Good2 k (Passage.ray W (z 0) (g 0) k (θ 0)) (Passage.ray W (z 1) (g 1) k (θ 1)) := by
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  have := hf.2.2.1
  obtain ⟨O, R, hR, hO, hO'⟩ := exists_windows h0 hc hK hU
  obtain ⟨hW1, hW2, hW3⟩ := N28_2Fin.disc_facts (q := 0) hR
  set W := ballWin 0 R with hW
  have hO₁ : ∀ i, z i ∈ points W := fun i => (hO' i).le (hO' i).mem
  let ζ : ℕ → ℂ := fun n => if n = 0 then z 0 else z 1
  let φ : ℕ → ℝ := fun n => if n = 0 then θ 0 else θ 1
  let e : Fin 2 → ℕ := fun i => i
  have he : Function.Injective e := Fin.val_injective
  have hζ : ζ ∘ e = z := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hφ : φ ∘ e = θ := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  obtain ⟨Λ, hΛ, -⟩ := N27_5Fin.exists_family hk hW1 hW2 hW3 ζ
    (fun n => by by_cases hn : n = 0 <;> simp only [ζ, hn, ite_true, ite_false] <;> exact hO₁ _) φ
  have hg := precomp hΛ e he
  rw [hζ, hφ] at hg
  have := hg.2.2.1
  have hprop : properData W 0 := ⟨hW1, hW3, by
    show (0 : ℂ) ∈ points (ballWin 0 R)
    rw [show points (ballWin 0 R) = ball 0 R from Metric.isOpen_ball.interior_eq]
    exact mem_ball_self hR, hW2, fun _ _ => InnerProductSpace.harmonicAt_const 0⟩
  have q1 := h1 W 0 hprop Λ z θ _ _ hg
  have q2 := h2 W 0 hprop Λ z θ _ _ hg
  have q3 := ae_rg h21 h22 hp hg.2
  have q4 : ∀ᵐ y ∂Λ, ∀ i, Fine (around W (z i)) (N28_2Fin.decR (y.2 (e i))) :=
    ae_all_iff.2 fun i => N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp
      (show (Seed.flow k 0 0).q < 4 from hk.2) hg.2.1 (hg.2.2.2.2.1 i)
  have : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
  filter_upwards [same_pair hp hW1 hW2 hW3 hf.2 measurable_fst hg.2 hO hO' (q1.and (q2.and (q3.and q4)))]
    with x ⟨y, ⟨y1, y2, y3, y4⟩, y5⟩
  exact ⟨W, fun i => N28_2Fin.decR (y.2 (e i)), fun i => (hO' i).exit.2.2, y3, y4, y5, y1, y2⟩

/-- Both facts hold for almost every pair of rays of a background. -/
theorem ae_good2 {b : Background} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : Fin 2 → ℂ}
    {θ : Fin 2 → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray} (hf : OrdinaryFamily b k P z θ h γ) :
    ∀ᵐ x ∂P, Good2 k (Passage.ray b.U (z 0) (γ x 0) k (θ 0)) (Passage.ray b.U (z 1) (γ x 1) k (θ 1)) := by
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  choose V hV using fun i => exists_wins (hf.2.2.2.2.1 i).1
  have hin : ∀ i n, insideCompactly (V i n) (around b.U (z i)) := fun i n =>
    ⟨(hV i).cpt n, fun w hw => mem_around.2 ((hV i).sub n w hw)⟩
  have h3 : ∀ᵐ x ∂P, ∀ n : Fin 2 → ℕ, ∃ (W : Window) (g : Fin 2 → Ray),
      (∀ i, insideCompactly (V i (n i)) (around W (z i))) ∧
      (∀ i, Rg (.flow k 0 0) (around W (z i)) (g i)) ∧ (∀ i, Fine (around W (z i)) (g i)) ∧
      (∀ i, Ray.stop (around W (z i)) (V i (n i)) (g i) = Ray.stop (around b.U (z i)) (V i (n i)) (γ x i)) ∧
      Good2 k (Passage.ray W (z 0) (g 0) k (θ 0)) (Passage.ray W (z 1) (g 1) k (θ 1)) :=
    ae_all_iff.2 fun n => exists_reference hk h1 h2 hf (fun i => (hV i).zero _) (fun i => (hV i).conn _)
      (fun i => (hV i).cpt _) fun i => (hV i).sub _
  have h4 : ∀ᵐ x ∂P, ∀ i, Fine (around b.U (z i)) (γ x i) :=
    ae_all_iff.2 fun i => N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp
      (show (Seed.flow k 0 0).q < 4 from hk.2) hf.2.1 (hf.2.2.2.2.1 i)
  filter_upwards [h3, h4, ae_rg h21 h22 hp hf.2] with x x1 x2 x3
  -- the passages agree with a good pair past any two given live times
  have key : ∀ T ∈ (Passage.ray b.U (z 0) (γ x 0) k (θ 0)).I, ∀ t ∈ (Passage.ray b.U (z 1) (γ x 1) k (θ 1)).I,
      ∃ (c d : Passage) (τ τ' : ℝ), Good2 k c d ∧ T < τ ∧ t < τ' ∧
        Agree (Passage.ray b.U (z 0) (γ x 0) k (θ 0)) c τ ∧
        Agree (Passage.ray b.U (z 1) (γ x 1) k (θ 1)) d τ' := by
    intro T hT t ht
    obtain ⟨n₀, hn₀⟩ := exists_window (x3 0) (x2 0) (hV 0) hT
    obtain ⟨n₁, hn₁⟩ := exists_window (x3 1) (x2 1) (hV 1) ht
    obtain ⟨W, g, g1, g2, g3, g4, g5⟩ := x1 ![n₀, n₁]
    exact ⟨_, _, _, _, g5, hn₀, hn₁,
      agree_of_stop (x3 0) (g2 0) (x2 0) (g3 0) ((hV 0).zero _) (hin 0 n₀) (g1 0) (g4 0) k (θ 0),
      agree_of_stop (x3 1) (g2 1) (x2 1) (g3 1) ((hV 1).zero _) (hin 1 n₁) (g1 1) (g4 1) k (θ 1)⟩
  refine ⟨fun T s t hT => ?_, fun s t hs hi => ?_⟩
  · obtain ⟨c, d, τ, τ', hg, h5, h6, h7, h8⟩ := key T hT.1 t hT.2.2.2.1.2.1.1
    exact N28_2Fin.rule_tr (h7.twin (hT.2.1.trans h5)).symm (h8.twin h6).symm
      (hg.1 T s t (h7.firstAt h8 h5.le h6.le hT))
  · obtain ⟨c, d, τ, τ', hg, h5, h6, h7, h8⟩ := key s hs.1.2.1.1 t hs.2.1.2.1.1
    exact N28_2Fin.out_tr (h7.twin h5).symm (h8.twin h6).symm
      (hg.2 s t (h7.freshAt h8 h5.le h6.le hs) (N28_2Fin.in_tr (h7.twin h5) (h8.twin h6) hi))

end Reference

/-- **The rule at first contacts and persistence in every background**, once they hold in all proper
windows. -/
theorem plane_transfer {k : ℝ} (hk : flowing k)
    (h1 : ∀ (U : Window) (m : ℂ → ℝ), properData U m → FirstRule k (.proper U m))
    (h2 : ∀ (U : Window) (m : ℂ → ℝ), properData U m → Persist k (.proper U m)) (b : Background) :
    FirstRule k b ∧ Persist k b :=
  ⟨fun _ _ _ _ _ hf => (ae_good2 hk h1 h2 hf).mono fun _ hx => hx.1,
    fun _ _ _ _ _ hf => (ae_good2 hk h1 h2 hf).mono fun _ hx => hx.2⟩

end IGBlueprint.Lib.N27_3K8
