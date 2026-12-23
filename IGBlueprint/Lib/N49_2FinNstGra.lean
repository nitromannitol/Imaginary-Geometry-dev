import IGBlueprint.Lib.N49_2FinRep
import IGBlueprint.Lib.N49_2FinNstCut

/-!
# Node 49.2: the constructed curve satisfies `nestedPlain`

`rooted_form`: the graph of 49.2 together with its form `G₀` in the chart with the root at zero. `nested_of`: this graph satisfies `rooted`,
which contains `nestedPlain`. `repaired`: the statement from the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (dense_visits)
open IGBlueprint.Lib.N49_1Fin (Cts Crd openH pt_inj ae_chart ae_chart2)

variable {K : ℝ} {s : Side}

/-- **A graph with the clauses `rootedO`**, and its form in the chart with the root at zero. -/
theorem rooted_form (S : Steps) (hK : narrow K) : ∃ G : HGraph, rootedO K s G ∧ ∃ G₀ : HGraph,
    (∀ᵐ g ∂JR K s, Loop (G₀ g) ∧ SortedR K s (G₀ g) g) ∧ ∀ᵐ h ∂s.rootLaw K, G h = (G₀ (rootSigned K 0 h)).map (rootMap 0) := by
  obtain ⟨G₀, hm, hG⟩ := exists_graph (s := s) S hK
  obtain ⟨hl, haff⟩ := S.law K s hK
  have pull : ∀ (y : ℝ) {p : HField → Prop}, (∀ᵐ g ∂JR K s, p g) → ∀ᵐ h ∂s.rootLaw K, p (rootSigned K y h) := fun y p hp => by
    rw [← (hl y).1.2] at hp; exact ae_of_ae_map (hl y).1.1 hp
  have hcm := N61_1.measurable_cmap (mov_map 0).cont
  have hXm : AEMeasurable (fun h => (G₀ (rootSigned K 0 h)).map (rootMap 0)) (s.rootLaw K) :=
    hcm.comp_aemeasurable (hm.comp_aemeasurable (hl 0).1.1)
  set G : HGraph := hXm.mk _
  have eG : ∀ᵐ h ∂s.rootLaw K, G h = (G₀ (rootSigned K 0 h)).map (rootMap 0) := by
    filter_upwards [hXm.ae_eq_mk] with h h1 using h1.symm
  have good : ∀ᵐ h ∂s.rootLaw K, Loop (G₀ (rootSigned K 0 h)) ∧ SortedR K s (G₀ (rootSigned K 0 h)) (rootSigned K 0 h) :=
    pull 0 (p := fun g => Loop (G₀ g) ∧ SortedR K s (G₀ g) g) ((hG _ I_mem).mono fun _ h => ⟨h.loop, h.sorted⟩)
  have good' : ∀ᵐ h ∂s.rootLaw K, Chordy (G h) := by
    filter_upwards [eG, good] with h h1 h2; rw [h1]; exact loop_out h2.1 0
  refine ⟨G, ?_, G₀, (hG _ I_mem).mono fun _ h => ⟨h.loop, h.sorted⟩, eG⟩
  refine ⟨hXm.measurable_mk, ?_, (word_ok hK).1, (word_ok hK).2, ?_, ?_, ?_, ?_⟩
  · -- the curve determines the field
    have h1 : Recovers (s.rootLaw K) G fun h => G₀ (rootSigned K 0 h) := by
      refine ⟨hXm.measurable_mk.aemeasurable, _, N61_1.measurable_cmap (mov_back 0).cont, ?_⟩
      filter_upwards [eG] with h h1; rw [h1]; exact map_back 0 _
    have h2 : Recovers (s.rootLaw K) (fun h => G₀ (rootSigned K 0 h)) (rootSigned K 0) :=
      N30_2FinA2.recovers_pull (hl 0).1.1 (hl 0).1.2 (recovers_graph S hK hm hG) (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
    exact N30_4Fin.Recovers.trans h1 (N30_4Fin.Recovers.trans h2 (hl 0).2)
  · filter_upwards [good'] with h ⟨h1, h2, h3, _⟩ using ⟨⟨h1, h2, h3.subset⟩, h3⟩
  · intro z hz
    have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
    have h1 : ∀ᵐ h ∂s.rootLaw K, ∀ i, Once (G₀ (rootSigned K 0 h)) (bk 0 (z i)) :=
      ae_all_iff.2 fun i => pull 0 (p := fun g => Once (G₀ g) (bk 0 (z i))) ((hG _ (bk_mem (hzH i) 0)).mono fun _ h => h.once)
    filter_upwards [eG, good, good', h1] with h h2 h3 h4 h5
    refine dense_visits h4.2.2.2 hz fun i => ?_
    have h6 := (mov_map 0).once h3.1.2.2.2 (bk_mem (hzH i) 0) (h5 i)
    rw [bk_inv 0 (hzH i)] at h6
    rw [h2]; exact h6
  · intro x
    refine ⟨(hl x).1, fun v hv => ?_⟩
    obtain ⟨z, hz⟩ := exists_inHalf
    have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
    have hv' : rootBack x v ∈ closure half := by rw [← (mov_back x).clos]; exact ⟨v, hv, rfl⟩
    have h1 : ∀ᵐ h ∂s.rootLaw K, ∀ y ∈ range fun i => bk x (z i),
        ((G h).map (rootBack x)).projectsTo half (pt y) (TR K s y (rootSigned K x h)) ∧ Once ((G h).map (rootBack x)) y := by
      have h2 : ∀ᵐ h ∂s.rootLaw K, ∀ i, At K s (bk 0 (z i)) (G₀ (rootSigned K 0 h)) (rootSigned K 0 h) ∧
          rootBranch K s x (pt (z i)) h = rootBranch K s 0 (pt (z i)) h :=
        ae_all_iff.2 fun i => (pull 0 (p := fun g => At K s (bk 0 (z i)) (G₀ g) g) (hG _ (bk_mem (hzH i) 0))).and ((S.cov K s hK x _ (hzH i)).mono fun _ h => h.2)
      filter_upwards [eG, good', h2] with h h3 h4 h5
      rintro _ ⟨i, rfl⟩
      obtain ⟨h6, h7⟩ := h5 i
      have hi := hzH i
      have h8 := (mov_map 0).projects h6.loop.2.2.1.subset h6.proj
      have h9 := (mov_map 0).once h6.loop.2.2.2 (bk_mem hi 0) h6.once
      rw [bk_inv 0 hi, ← h3] at h9
      rw [(mov_map 0).eq _ (bk_mem hi 0), bk_inv 0 hi, ← h3] at h8
      have e0 : (TR K s (bk 0 (z i)) (rootSigned K 0 h)).map (rootMap 0) = rootBranch K s 0 (pt (z i)) h := by
        unfold rootBranch; rw [rootBack_pt 0 hi]
      have e1 : (rootBranch K s x (pt (z i)) h).map (rootBack x) = TR K s (bk x (z i)) (rootSigned K x h) := by
        unfold rootBranch; rw [rootBack_pt x hi]; exact map_back x _
      rw [e0, ← h7] at h8
      have h10 := (mov_back x).projects h4.2.2.1.subset h8
      rw [e1, rootBack_pt x hi] at h10
      exact ⟨h10, (mov_back x).once h4.2.2.2 hi h9⟩
    have h2 := S.target S.h35 K s hK (s.rootLaw K) (rootSigned K x) (hl x).1 (fun h => (G h).map (rootBack x))
      (good'.mono fun h h2 => loop_back h2 x) (range fun i => bk x (z i)) (by rintro _ ⟨i, rfl⟩; exact bk_mem (hzH i) x)
      (countable_range _) (dense_bk hz x) h1 _ hv'
    filter_upwards [h2, good'] with h h3 h4
    have h5 := (mov_map x).projects (loop_back h4 x).2.2.1.subset h3
    rw [map_forth, rootMap_rootBack] at h5
    exact h5
  · intro x a ha
    obtain ⟨hF, hFe⟩ := haff x a ha
    have pF : ∀ {p : HField → Prop}, (∀ᵐ h ∂s.rootLaw K, p h) → ∀ᵐ h ∂s.rootLaw K,
        p (pullAdd hWin (localCoord (translate x ∘ dilation a)) 0 h) := fun {p} hp => by
      rw [← hF.2] at hp; exact ae_of_ae_map hF.1 hp
    filter_upwards [eG, good, pF (p := fun h => G h = (G₀ (rootSigned K 0 h)).map (rootMap 0)) eG,
      pF (p := fun h => Loop (G₀ (rootSigned K 0 h)) ∧ SortedR K s (G₀ (rootSigned K 0 h)) (rootSigned K 0 h)) good, hFe, cov_ae S hK x] with h h1 h2 h3 h4 h5 h6
    show (G (pullAdd hWin (localCoord (translate x ∘ dilation a)) 0 h)).map (translate x ∘ dilation a) = G h
    rw [h1, h3]
    exact affine_one S hK ha h5 h6 h2.1 h2.2 h4.1 h4.2

/-- The exchange is the change of the chart at `0`. -/
theorem rootBack_zero : rootBack 0 = exchange := by
  funext x
  show exchange (translate (-(0:ℝ) : ℂ) x) = exchange x
  congr 1
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + -((0:ℝ) : ℂ)) = pt z; simp

/-- A property of the signed field in terms of the unsigned field. -/
theorem pull0 (S : Steps) (hK : narrow K) {p : HField → Prop} (hp : ∀ᵐ g ∂JR K s, p g) : ∀ᵐ h ∂s.rootLaw K, p (rootSigned K 0 h) := by
  have hl := ((S.law K s hK).1 0).1
  rw [← hl.2] at hp; exact ae_of_ae_map hl.1 hp

/-- **The rooted filling with the clause `nestedPlain`**, from the steps. -/
theorem nested_of (S : Steps) (hK : narrow K) : ∃ G : HGraph, rooted K s G ∧ nestedPlain K s G := by
  obtain ⟨G, hG, G₀, h1, h2⟩ := rooted_form (s := s) S hK
  suffices hN : nestedPlain K s G from ⟨G, rooted_iff.2 ⟨hG, hN⟩, hN⟩
  intro u hu ε hε
  filter_upwards [h2, pull0 S hK h1, pull0 S hK (nest_ae S hK hu hε)] with h a b c
  have e : (G h).map exchange = G₀ (rootSigned K 0 h) := by rw [a, ← rootBack_zero]; exact map_back 0 _
  show N49_1Fin.resolves _ K _ ((G h).map exchange)
  rw [e]
  exact c _ b.1 b.2

/-- **The statement from the steps.** -/
theorem repaired (S : Steps) : Stm49_2 := fun K s hK => by
  have h1 : rooted K s (rootFill K s) := Classical.epsilon_spec (p := rooted K s) ((nested_of S hK).imp fun _ h => h.1)
  exact ⟨heights hK, h1, fun U f hU hf => S.phys K s hK _ h1 U f hU hf⟩

end IGBlueprint.Lib.N49_2Fin
