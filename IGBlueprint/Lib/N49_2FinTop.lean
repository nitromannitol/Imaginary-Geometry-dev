import IGBlueprint.Lib.N49_2FinMov
import IGBlueprint.Lib.N32_3FinBase

/-!
# Node 49.2: the graph and the statement from the steps

`exists_graph`: one measurable graph with all properties of `exists_loop`, at each target almost surely. `recovers_graph`: the curve determines
the field. `rooted_of`: the clauses of the statement. `repaired`: the statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (dense_visits)
open IGBlueprint.Lib.N49_1Fin (RT Cts Fine Crd openH pt_inj ae_chart ae_chart2 given_ac)

variable {K : ℝ} {s : Side} {q : ℂ}

/-- What the graph has at the target `q`. -/
structure At (K : ℝ) (s : Side) (q : ℂ) (A : Curve) (g : HField) : Prop where
  loop : Loop A
  sorted : SortedR K s A g
  proj : A.projectsTo half (pt q) (TR K s q g)
  once : Once A q
  blocky : Blocky K s q A g

/-- **One graph for all targets.** -/
theorem exists_graph (S : Steps) (hK : narrow K) : ∃ G : HGraph, Measurable G ∧ ∀ q ∈ H, ∀ᵐ g ∂JR K s, At K s q (G g) g := by
  obtain ⟨G, hG, h⟩ := S.pick K s hK
  refine ⟨G, hG, fun q hq => ?_⟩
  filter_upwards [h, exists_loop S hK hq] with g h1 ⟨A, h2, h3, h4, h5, h6⟩
  rw [h1 A h2 h3]
  exact ⟨h2, h3, h4, h5, h6⟩

theorem I_mem : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp

theorem stdAe_field {P : Measure HField} : N22_1Fin.StdAe P := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  exact ⟨HField, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩

/-- **The curve determines the field.** -/
theorem recovers_graph (S : Steps) (hK : narrow K) {G : HGraph} (hm : Measurable G) (hG : ∀ q ∈ H, ∀ᵐ g ∂JR K s, At K s q (G g) g) :
    Recovers (JR K s) G id := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨hF, -⟩ := S.sort K hK
  obtain ⟨-, Φ, hΦ, hΦe⟩ := hF.2.1
  obtain ⟨hst, ht⟩ := S.time K s hK _ I_mem
  have h1 : ∀ᵐ g ∂JR K s, ∀ n, (cr K s Complex.I g (tl K s Complex.I n g)).separated →
      Φ (plainFill K ((cr K s Complex.I g (tl K s Complex.I n g)).field K g)) = (cr K s Complex.I g (tl K s Complex.I n g)).field K g := by
    refine ae_all_iff.2 fun n => ?_
    exact ae_imp_of_ae_restrict (given_ac (S.markov K s hK _ I_mem _ (hst n)).1 hΦe)
  refine N32_3Fin.recovers_std stdAe_field hm.aemeasurable aemeasurable_id
    (D := {g | At K s Complex.I (G g) g ∧ FineR s Complex.I (RR K s Complex.I g) ∧ Tendsto (fun n => tl K s Complex.I n g) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, CutAt K s Complex.I g n) ∧
      ∀ n, (cr K s Complex.I g (tl K s Complex.I n g)).separated →
      Φ (plainFill K ((cr K s Complex.I g (tl K s Complex.I n g)).field K g)) = (cr K s Complex.I g (tl K s Complex.I n g)).field K g}) ?_ ?_
  · filter_upwards [hG _ I_mem, S.fine K s hK _ I_mem, ht, h1, cuts S hK I_mem] with g a b c d e using ⟨a, b, c.2.2, e, d⟩
  rintro g ⟨a1, a2, a3, a4, a5⟩ g' ⟨b1, b2, -, b4, b5⟩ he
  show g = g'
  have h2 : TR K s Complex.I g = TR K s Complex.I g' :=
    S.uniq (G g) _ _ _ a1.loop (subset_closure ⟨_, I_mem, rfl⟩) a1.proj (by rw [he]; exact b1.proj)
  rw [show TR K s Complex.I g = _ from branch_int I_mem g, show TR K s Complex.I g' = _ from branch_int I_mem g'] at h2
  obtain ⟨h3, h4⟩ := S.path s _ _ _ I_mem a2 b2 h2
  have hT : ∀ n, tl K s Complex.I n g' = tl K s Complex.I n g := fun n => by
    unfold tl gq; rw [h3, h4]
  have hf : ∀ t, (cr K s Complex.I g' t).f = (cr K s Complex.I g t).f ∧ (cr K s Complex.I g' t).U = (cr K s Complex.I g t).U ∧
      ((cr K s Complex.I g' t).separated ↔ (cr K s Complex.I g t).separated) := fun t => by
    have e1 : (RR K s Complex.I g').inv = (RR K s Complex.I g).inv := by unfold Radial.inv; rw [h3]
    have e2 : (RR K s Complex.I g').dom = (RR K s Complex.I g).dom := by unfold Radial.dom; rw [h3]
    have e3 : (cr K s Complex.I g' t).V = (cr K s Complex.I g t).V := by
      show (RR K s Complex.I g').V (ix s) t = (RR K s Complex.I g).V (ix s) t; rw [h4]
    have e4 : (cr K s Complex.I g' t).gap = (cr K s Complex.I g t).gap := by
      unfold OneCut.gap; rw [e3]; show _ - (RR K s Complex.I g').W t = _ - (RR K s Complex.I g).W t; rw [h3]
    refine ⟨?_, ?_, by unfold OneCut.separated; rw [e4]⟩
    · unfold OneCut.f OneCut.F OneCut.v
      rw [e4, e3]
      show diskToHalf Complex.I ∘ atInfinity ((RR K s Complex.I g').inv t) ∘ _ = _
      rw [e1]; rfl
    · show diskToHalf Complex.I '' (pt '' (RR K s Complex.I g').dom t) = _
      rw [e2]; rfl
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((a1.blocky.and b1.blocky).and a4).and b4)
  refine S.cutf K s _ _ _ g g' I_mem a2 b2 h3 h4 (fun n => tl K s Complex.I (n+N) g) (a3.comp (tendsto_add_atTop_nat N)) fun n => ?_
  obtain ⟨⟨⟨⟨c1, -, c2⟩, ⟨d1, -, d2⟩⟩, x1⟩, x2⟩ := hN (n+N) (Nat.le_add_left _ _)
  refine ⟨c1, ?_⟩
  have x3 := x2.shape
  have x4 := x2.sparse
  have e2 := b5 _ d1
  rw [hT] at d1 d2 x3 x4 e2
  rw [(hf _).1, (hf _).2.1, ← he, c2] at d2
  have h5 := S.inj _ _ _ _ x1.shape x1.sparse x3 x4 (S.chart s _ _ _ I_mem a2 c1).2.1 d2
  have h6 := a5 _ c1
  rw [h5] at h6
  exact h6.symm.trans e2

end IGBlueprint.Lib.N49_2Fin
