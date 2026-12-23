import IGBlueprint.Lib.N27_3FinOrdB
import IGBlueprint.Lib.N27_3K5
import IGBlueprint.Lib.N27_3K6
import IGBlueprint.Lib.N27_3K10
import IGBlueprint.Lib.N27_5FinAsm

/-!
# Node 27.3, piece K13: the rule at first contacts and pairs of cuts from realized cuts

`firstRule_of_dom`, `firstRule_of_cuts`: in a proper window almost surely all rational cuts in the bounded regions of the list are realized;
a first contact lies in one of them (`N27_3K10.frame_first`), and there the frozen rule holds
(`N27_3K5.rule_of_cut`). `pairCuts_of_cuts`: the case of a disc with the zero mean, for one pair of a list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K13

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions PairCuts)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

/-- A fine ray stays in its window. -/
theorem ray_inside {U : Window} {z : ℂ} {γ : Ray} (h : Fine (around U z) γ) {k θ t : ℝ}
    (ht : t ∈ (Passage.ray U z γ k θ).I) : (Passage.ray U z γ k θ).pos t ∈ points U := by
  show (Passage.fromRay U z γ (.flow k 0 0) θ 0).pos t ∈ points U
  obtain ⟨n, h1, -, h2⟩ := h.at_live ht
  rw [h.pos_eq ht, h2 t le_rfl]
  exact N25_1Fin.mem_around.1 (h.walks.inside n t h1)

/-- **The rule at first contacts from realized cuts**, in windows which need not contain the origin. -/
theorem firstRule_of_dom {k : ℝ} (hk : flowing k)
    (h : ∀ T : GatePair → Set HField, Typical k T → BddCuts k T) (U : Window) (m : ℂ → ℝ)
    (hp : N27_3K1.Dom U m) : FirstRule k (.proper U m) := by
  obtain ⟨T, hT, hrule⟩ := N27_3K5.rule_of_cut hk (N27_3K6.lateGap hk)
  intro Ω _ P z θ f γ hF
  have hU : U ≠ ⊤ := hp.2.2.1
  have hfine : ∀ᵐ x ∂P, ∀ i, Fine (around U (z i)) (γ x i) :=
    ae_all_iff.2 fun i => N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (N26_1Fin.flow_good k hF.1)
      (show (Seed.flow k 0 0).q < 4 from hF.1.2) hF.2.1 (hF.2.2.2.2.1 i)
  have hcuts : ∀ᵐ x ∂P, ∀ D ∈ regions, ∀ s₀ s₁ t₀ t₁ : ℚ, Bornology.IsBounded D ∧ closure D ⊆ points U →
      Frm D (Passage.ray U (z 0) (γ x 0) k (θ 0)) (Passage.ray U (z 1) (γ x 1) k (θ 1)) s₀ s₁ t₀ t₁ → ∀ e,
        Cut k T (restrictField U (f x)) (Passage.ray U (z 0) (γ x 0) k (θ 0))
          (Passage.ray U (z 1) (γ x 1) k (θ 1)) e s₀ s₁ t₀ t₁ := by
    refine (ae_ball_iff N27_5Fin.countable_regions).2 fun D hD => ae_all_iff.2 fun s₀ => ae_all_iff.2 fun s₁ =>
      ae_all_iff.2 fun t₀ => ae_all_iff.2 fun t₁ => ?_
    by_cases hc : Bornology.IsBounded D ∧ closure D ⊆ points U
    · filter_upwards [h T hT U m P z θ f γ hp hF D hD hc.1 hc.2 s₀ s₁ t₀ t₁] with x hx _ hfr
      exact hx hfr U le_rfl (subset_closure.trans hc.2)
    · exact ae_of_all _ fun x hc' => absurd hc' hc
  filter_upwards [hfine, hcuts] with x hx hC
  intro a S s t hst
  have hsI : s ∈ (a 0).I := hst.2.2.1.2.1.1
  obtain ⟨D, hD, hDU, s₀, s₁, t₀, t₁, hs, ht, hS, hfr⟩ := N27_3K10.frame_first hk (hx 0) (hx 1) hU hst
    (points U ∩ ball ((Passage.ray U (z 0) (γ x 0) k (θ 0)).pos s) 1) (U.isOpen.inter isOpen_ball)
    ⟨ray_inside (hx 0) hsI, mem_ball_self one_pos⟩
  have hDb : Bornology.IsBounded D := isBounded_ball.subset (subset_closure.trans (hDU.trans inter_subset_right))
  have htI : ∀ r ∈ Ioo (t₀ : ℝ) t, r ∈ (a 1).I := fun r hr => N28_2Fin.low_alive hst.2.2.2.1.2.1.1 hr.2.le
  have hsI' : ∀ r ∈ Ioc (s₀ : ℝ) s₁, r ∈ (a 0).I := fun r hr => N28_2Fin.low_alive hfr.mem hr.2
  have hd : Disjoint ((a 1).pos '' Ioo (t₀ : ℝ) t) ((a 0).pos '' Ioc (s₀ : ℝ) s₁) :=
    disjoint_left.2 fun w ⟨r, hr, e⟩ ⟨r', hr', e'⟩ => disjoint_left.1 hst.2.2.2.2.2
      ⟨r, ⟨htI r hr, hr.2⟩, e⟩ ⟨r', ⟨hsI' r' hr', hr'.2.trans hS.le⟩, e'⟩
  exact hrule _ _ _ _ _ _ _ _ _ (hC D hD s₀ s₁ t₀ t₁ ⟨hDb, hDU.trans inter_subset_left⟩ hfr) (hx 0).isPath (hx 1).isPath hs ht
    hst.2.2.2.2.1 hd

/-- **The rule at first contacts from realized cuts.** -/
theorem firstRule_of_cuts {k : ℝ} (hk : flowing k)
    (h : ∀ T : GatePair → Set HField, Typical k T → BddCuts k T) (U : Window) (m : ℂ → ℝ)
    (hp : properData U m) : FirstRule k (.proper U m) :=
  firstRule_of_dom hk h U m ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

/-- A disc with the zero mean is a domain for the cuts. -/
theorem dom_ball {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) : N27_3K1.Dom (ballWin q ρ) 0 :=
  let h := N28_2Fin.disc_facts (q := q) hρ
  ⟨h.1, h.2.2, h.2.1, fun z _ => N21_3.harmonicAt_const 0 z⟩

set_option linter.unusedVariables false in
/-- **Realized cuts of ordinary pairs in a disc.** -/
theorem pairCuts_of_cuts {k : ℝ} (hk : flowing k) {T : GatePair → Set HField} (h : BddCuts k T) :
    PairCuts k T := by
  intro Ω _ Λ q ρ z θ g δ hρ hF D hD hDB i j hij s₀ s₁ t₀ t₁
  have h1 := N27_5Fin.ordinary_precomp hF (![i, j]) (by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all)
  have hcl : closure D ⊆ points (ballWin q ρ) := by
    rw [N28_2Fin.points_ball]
    exact ((closure_mono hDB).trans closure_ball_subset_closedBall).trans (closedBall_subset_ball (by linarith))
  filter_upwards [h (ballWin q ρ) 0 Λ (z ∘ ![i, j]) (θ ∘ ![i, j]) g (fun x a => δ x (![i, j] a)) (dom_ball hρ) h1
    D hD (isBounded_ball.subset hDB) hcl s₀ s₁ t₀ t₁] with x hx hfr
  refine hx (frm_of_frame hfr) (ballWin q (ρ / 2)) ?_ ?_
  · show points (ballWin q (ρ / 2)) ⊆ points (ballWin q ρ)
    rw [N28_2Fin.points_ball, N28_2Fin.points_ball]; exact ball_subset_ball (by linarith)
  · rwa [N28_2Fin.points_ball]

end IGBlueprint.Lib.N27_3K13
