import IGBlueprint.Lib.N78_1FinCutF
import IGBlueprint.Lib.N78_1FinCutS
import IGBlueprint.Lib.N78_1FinWrdB

/-! Node 78.1, `cuts` (the field of `Observed`): the assembly of `Cuts.lean` with our lemmas put in. Text and names of the other group; the one change is the
hypothesis `hone` (`OnceAt`), the only fact on the paths which is not proved. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

open IGBlueprint.Lib.N78_CrossPath

/-- lem:singlestub for the second path: its lift exists and is ordered with the first lift and its
translates. The order comes from `lifts_ordered` of node 77.1 (group L). -/
theorem second_lift_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor) (hm : ∀ e, Measurable (δ e))
    (J : Measure DirectedPair) (hJ : ∃ A, J = P.restrict A) (e : Exp) (S : Source p J e) (s : ℝ) (hs1 : ∀ᵐ x ∂P, singleTip x.1 s)
    (hone : IGBlueprint.Lib.N78_SexFin.OnceAt P s) :
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) → DecorGood p e δ (S.X ω) (S.Γ ω) →
      ∀ I, E1Cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) s I → ∀ n : ℤ, ∀ a₁ a₂ : ℝ, ∀ β₁ : ℝ → ℂ,
        Lifted (cutTurn I n) false (S.X ω).1 a₁ a₂ β₁ → ∃ b₁ b₂ : ℝ, ∃ β₂ : ℝ → ℂ,
          Lifted (cutTurn I n) true (S.X ω).2 b₁ b₂ β₂ ∧ Ordering (cutTurn I n) β₁ β₂ := by
  have pull : ∀ Q : DirectedPair → Prop, (∀ᵐ x ∂P, Q x) → ∀ᵐ ω ∂S.μ, Q (S.X ω) := by
    intro Q hQ
    refine ae_of_ae_map S.hX ?_
    rw [S.law]
    obtain ⟨A, rfl⟩ := hJ
    exact ae_restrict_of_ae hQ
  filter_upwards [IGBlueprint.Lib.N78_SexFin.second_exists_at p P hp hP u hu δ J hJ e S s hs1 hone,
    pull _ (IGBlueprint.Lib.N77_1Fin.lifts_ordered p P hP), pull _ (geometry_ae p P hp hP u hu),
    pull _ hs1, pull _ hP.2.1] with ω h2 hab hg hs hpr hB hD I hI n a₁ a₂ β₁ l1
  obtain ⟨b₁, b₂, β₂, l2⟩ := h2 hB hD I hI n a₁ a₂ β₁ l1
  exact ⟨b₁, b₂, β₂, l2,
    IGBlueprint.Lib.N78_OlfFin.order_of_lifts hD.1 hpr hg.2.1 hs (shift_marked hI n) hab l1 l2⟩

/-- lem:singlestub and the receivers: some turn of the cut carries both lifts. -/
theorem lifts_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor) (hm : ∀ e, Measurable (δ e))
    (J : Measure DirectedPair) (hJ : ∃ A, J = P.restrict A) (e : Exp) (S : Source p J e)
    (s : ℝ) (hs1 : ∀ᵐ x ∂P, singleTip x.1 s)
    (hone : IGBlueprint.Lib.N78_SexFin.OnceAt P s) :
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) → DecorGood p e δ (S.X ω) (S.Γ ω) →
      ∀ I, E1Cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) s I → ∃ n : ℤ, Lifts (cutTurn I n) (S.X ω) := by
  filter_upwards [IGBlueprint.Lib.N78_FlfFin.first_lift_ae_of_single p P hp hP δ hm J hJ e S s hs1,
    second_lift_ae p P hp hP u hu δ hm J hJ e S s hs1 hone] with ω h1 h2 hB hD I hI
  obtain ⟨n, a₁, a₂, β₁, l1, hb⟩ := h1 hB hD I hI
  obtain ⟨b₁, b₂, β₂, l2, ho⟩ := h2 hB hD I hI n a₁ a₂ β₁ l1
  exact ⟨n, a₁, a₂, b₁, b₂, β₁, β₂, l1, l2, hb, ho⟩

/-- **`cuts`** of the other group (`MovingLaw.lean`) in its words, with one more hypothesis, `hone`: at the levels `u - k` the second path visits the mark once.
The single tips are read from `SingleTips P u`. -/
theorem cuts_of_once (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ)
    (hu : SingleTips P u) (hone : ∀ k : ℕ, IGBlueprint.Lib.N78_SexFin.OnceAt P (u - (k : ℝ))) (δ : Decor) (hm : ∀ e, Measurable (δ e))
    (hg : GoodOn p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) :
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) →
      (∀ k : ℕ, stubHull (orderedPrefix (S.X ω).1 (u - (k : ℝ))) ⊆ (obs e δ (S.X ω) (S.Γ ω)).region →
        CutGood (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (k : ℝ))) ∧
      ∀ D : ℝ, stubHull (orderedPrefix (S.X ω).1 (u - (cutLevel u D (obs e δ (S.X ω) (S.Γ ω)) : ℝ))) ⊆
          (obs e δ (S.X ω) (S.Γ ω)).region ∧
        D < (cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (cutLevel u D (obs e δ (S.X ω) (S.Γ ω)) : ℝ))).modulus := by
  have hJ' : ∃ A, J = P.restrict A := ⟨univ, by rw [hJ, Measure.restrict_univ]⟩
  have hs1 : ∀ k : ℕ, ∀ᵐ x ∂P, singleTip x.1 (u - (k : ℝ)) := fun k => hu.mono fun x h => by
    have h1 := (h (-(k : ℚ))).1
    push_cast at h1
    simpa only [sub_eq_add_neg] using h1
  have pull : ∀ Q : DirectedPair → Prop, (∀ᵐ x ∂P, Q x) → ∀ᵐ ω ∂S.μ, Q (S.X ω) := by
    intro Q hQ
    refine ae_of_ae_map S.hX ?_
    rw [S.law, hJ]
    exact hQ
  have hsingle : ∀ᵐ ω ∂S.μ, ∀ k : ℕ, singleTip (S.X ω).1 (u - (k : ℝ)) := ae_all_iff.2 fun k => pull _ (hs1 k)
  have htip : ∀ᵐ ω ∂S.μ, ∀ k : ℕ, (orderedPrefix (S.X ω).1 (u - (k : ℝ))).finish ∉ (S.X ω).2.trace :=
    ae_all_iff.2 fun k => pull _ (tip_off p P hp hP u hu _ (hs1 k))
  have hlift : ∀ᵐ ω ∂S.μ, ∀ k : ℕ, Base e (S.X ω) (S.Γ ω) → DecorGood p e δ (S.X ω) (S.Γ ω) →
      ∀ I, E1Cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (k : ℝ)) I → ∃ n : ℤ, Lifts (cutTurn I n) (S.X ω) :=
    ae_all_iff.2 fun k => lifts_ae p P hp hP u hu δ hm J hJ' e S _ (hs1 k) (hone k)
  filter_upwards [pull _ (geometry_ae p P hp hP u hu), hsingle, htip, hlift, hg J hJ e S] with ω hω hs ht hl hdec hbase
  obtain ⟨hA, hsg, -⟩ := hω
  have hM : (obs e δ (S.X ω) (S.Γ ω)).good := (hdec hbase).1
  have hex := exit_point hbase hM
  have htop : Tendsto (coordinateRay (S.X ω).1).η atTop (Bornology.cobounded ℂ) :=
    IGBlueprint.Lib.N77_5RayMeas.tendsto_ray hA hsg
  have good : ∀ k : ℕ, stubHull (orderedPrefix (S.X ω).1 (u - (k : ℝ))) ⊆ (obs e δ (S.X ω) (S.Γ ω)).region →
      CutGood (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (k : ℝ)) := by
    intro k hk
    obtain ⟨I, hIo, hIs, hIt, hmk, hsep, hst, -⟩ :=
      IGBlueprint.Lib.N78_StubHull.cut_of_stub (S.X ω).1 hsg htop _ (hs k) _ hM hk
    have h1 : E1Cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (k : ℝ)) I := ⟨hIo, hIs, hIt, hmk, hsep, hst⟩
    obtain ⟨n, hn⟩ := hl k hbase (hdec hbase) I h1
    exact cutGood_of_lifts (shift_marked h1 n) hn (hs k) (ht k) hex.1 hex.2
  refine ⟨good, fun D => ?_⟩
  obtain ⟨hin, hdeep⟩ := cut_depth hM hsg u D
  obtain ⟨hIo, hIs, -, hmk, -⟩ := Classical.epsilon_spec (good _ hin).2.2.1
  exact ⟨hin, hdeep _ hIo hIs hmk⟩

/-- **`cuts` from `OpenPointStep`.** -/
theorem cuts_of_open (hZ : IGBlueprint.Lib.N78_SexFin.OpenPointStep) (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor) (hm : ∀ e, Measurable (δ e))
    (hg : GoodOn p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) :
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) →
      (∀ k : ℕ, stubHull (orderedPrefix (S.X ω).1 (u - (k : ℝ))) ⊆ (obs e δ (S.X ω) (S.Γ ω)).region →
        CutGood (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (k : ℝ))) ∧
      ∀ D : ℝ, stubHull (orderedPrefix (S.X ω).1 (u - (cutLevel u D (obs e δ (S.X ω) (S.Γ ω)) : ℝ))) ⊆
          (obs e δ (S.X ω) (S.Γ ω)).region ∧
        D < (cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (cutLevel u D (obs e δ (S.X ω) (S.Γ ω)) : ℝ))).modulus :=
  cuts_of_once p P hp hP u hu (fun k => IGBlueprint.Lib.N78_SexFin.onceAt_of_open hZ p P hp hP _) δ hm hg J hJ e S

end IGBlueprint.E3
