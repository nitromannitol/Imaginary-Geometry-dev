import IGBlueprint.Lib.N51_3FinNstUni
import IGBlueprint.Lib.N51_3FinDefs
import IGBlueprint.Lib.N49_2FinNstDefs
import IGBlueprint.Lib.N49_2FinRep
import IGBlueprint.Lib.N49_2FinTim
import IGBlueprint.Lib.N49_2FinSml
import IGBlueprint.Lib.N49_2FinPck
import IGBlueprint.Lib.N49_2FinCut
import IGBlueprint.Lib.N49_2FinMkrMkv
import IGBlueprint.Lib.N36_2FinEnd

/-!
# The clause `nestedPlain` gives the blocks

`blocks_of_nested`: let `G` be a rooted filling (`rooted K s G`) which is the plain filling in the domain of each cut (`nestedPlain K s G`). Then
`G` has blocks. Only one target and the cuts with the levels `1/(n+1)` are used. Inputs: 35.3 and the clause of 36.2 about the plain filling.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past isClosed_past Uni Cvx Shape Repaired36_2 HA J Once)
open IGBlueprint.Lib.N49_2Fin (Mov Bl mov_map mov_back rootMap_rootBack rootBack_rootMap JR RR cr tl lvl ix gq TimeStep)
open IGBlueprint.Side (rootCut)
open IGBlueprint.Lib.N51_1Fin.Tre (trace_past)

local notation "I" => unitInterval

/-! ### The chart at the root -/

/-- A Moebius map of the half-plane keeps the property `Uni`. -/
theorem uni_map {T S : SphereMap} {φ ψ : ℂ → ℂ} (m : Mov T φ) (m' : Mov S ψ) (hST : ∀ x, S (T x) = x) (hTS : ∀ x, T (S x) = x) {A : Curve}
    (hA : N36_2Fin.Sparse A) (h : Uni A) : Uni (A.map T) := by
  obtain ⟨e, he⟩ := m.clock hA
  let Φ : Sph ≃ₜ Sph := ⟨⟨T, S, hST, hTS⟩, m.cont, m'.cont⟩
  rintro s hs hs1 V ⟨x, hx, rfl⟩
  obtain ⟨σ, hσ⟩ := e.surjective ⟨s, hs⟩
  have hσs : (e σ : ℝ) = s := congrArg Subtype.val hσ
  have hP : Past (A.map T) s = T '' Past A σ := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨r, hr⟩ := e.surjective ⟨t, ht.1, ht.2.trans hs.2⟩
      have hr' : (e r : ℝ) = t := congrArg Subtype.val hr
      have h1 : r ≤ σ := e.le_iff_le.1 (show (e r : ℝ) ≤ e σ by rw [hr', hσs]; exact ht.2)
      exact ⟨A.run r, ⟨r, ⟨r.2.1, h1⟩, rfl⟩, by rw [← he, hr']⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨e ⟨t, ht.1, ht.2.trans σ.2.2⟩, ⟨(e _).2.1, ?_⟩, he _⟩
      rw [← hσs]; exact e.monotone (show (⟨t, _⟩ : I) ≤ σ from ht.2)
  rw [show (A.map T).remaining half s = half \ Past (A.map T) s by show half \ ((A.map T).part 0 s).trace = _; rw [trace_past _ hs]] at hx ⊢
  have hO : half \ Past (A.map T) s = T '' (half \ Past A σ) := by rw [image_sdiff m.inj, m.onto, hP]
  rw [hO] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  have hσ1 : (σ : ℝ) < 1 := by
    refine lt_of_le_of_ne σ.2.2 fun h1 => hs1.ne ?_
    rw [← hσs, show σ = 1 from Subtype.ext h1]
    exact congrArg Subtype.val (e.map_top)
  have h1 := h σ σ.2 hσ1 (connectedComponentIn (half \ Past A σ) y)
    (by rw [show A.remaining half σ = half \ Past A σ by show half \ (A.part 0 σ).trace = _; rw [trace_past _ σ.2]]; exact ⟨y, hy, rfl⟩)
  have h2 : connectedComponentIn (T '' (half \ Past A σ)) (T y) = T '' connectedComponentIn (half \ Past A σ) y :=
    (Φ.image_connectedComponentIn hy).symm
  rw [h2]
  have h3 : {t : I | (A.map T).run t ∈ T '' connectedComponentIn (half \ Past A σ) y} =
      e.symm ⁻¹' {t : I | A.run t ∈ connectedComponentIn (half \ Past A σ) y} := by
    ext t
    have h4 := he (e.symm t)
    rw [e.apply_symm_apply] at h4
    show (A.map T).run t ∈ T '' connectedComponentIn (half \ Past A σ) y ↔ A.run (e.symm t) ∈ connectedComponentIn (half \ Past A σ) y
    rw [h4]; exact m.inj.mem_set_image
  show (closure _).OrdConnected
  rw [h3]
  have h5 := e.symm.toHomeomorph.preimage_closure {t : I | A.run t ∈ connectedComponentIn (half \ Past A σ) y}
  refine h5 ▸ OrdConnected.preimage_mono h1 e.symm.monotone

theorem exchange_eq : rootBack 0 = exchange := by
  funext x
  have h : translate (-((0 : ℝ) : ℂ)) x = x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe w => show pt (w + -((0 : ℝ) : ℂ)) = pt w; simp
  show exchange (translate (-((0 : ℝ) : ℂ)) x) = _
  rw [h]

/-! ### One field -/

/-- **The clause for one field.** -/
theorem uni_nested {s : Side} {q : ℂ} {r : Radial} (hq : q ∈ H) (hF : N49_2Fin.FineR s q r) {T : ℕ → ℝ≥0} (hT : Tendsto T atTop (𝓝 0)) {X : Curve}
    (hX : N36_2Fin.NC X.run) (h : ∀ᶠ n in atTop, ∃ B : Curve, Shape B ∧ N36_2Fin.Sparse B ∧ (⟨q, r, ix s, T n⟩ : OneCut).separated ∧
      X.singleBlock (⟨q, r, ix s, T n⟩ : OneCut).U ∧ X.inBlock (⟨q, r, ix s, T n⟩ : OneCut).U = B.map (⟨q, r, ix s, T n⟩ : OneCut).f) : Uni X := by
  refine uni_of_charts fun Γ hΓ hs => ?_
  have h0 : Γᶜ ∈ 𝓝 (pt 0) := hΓ.isClosed.isOpen_compl.mem_nhds fun h1 => by
    obtain ⟨w, hw, e⟩ := hs h1
    exact N49_2Fin.ne_zero_H hw (OnePoint.coe_injective e)
  obtain ⟨n, h1, B, h2, h3, h4, h5, h6⟩ := (((N49_2Fin.smallStep s q r hq hF T hT).1 _ h0).and h).exists
  obtain ⟨-, c1, -, c2⟩ := N49_2Fin.chartR s q r (T n) hq hF h4
  obtain ⟨ι, i1, i2, i3, i4⟩ := N49_2Fin.block_clock0 hX h3 h2.2.2.2.1 c1 h5 h6
  exact ⟨_, _, B, ι, ⟨c1, c2, h2.2.2.2.1, i1, i3, i4⟩, i2, h2.1, h2.2.2.2.2.1, fun y hy => by_contra fun h' => h1 ⟨hs hy, h'⟩ hy⟩

/-! ### The plain filling -/

/-- A random curve which visits each dense list once has the clauses `Sparse`. -/
theorem sparse_ae {P : Measure HField} [SFinite P] {G : HGraph} (hG : Measurable G) (h : ∀ z, inHalf z → ∀ᵐ g ∂P, (G g).denseVisits z) :
    ∀ᵐ g ∂P, N36_2Fin.Sparse (G g) := by
  obtain ⟨z, hz⟩ := exists_inHalf
  have hm : MeasurableSet {p : ℂ × HField | Once (G p.2) p.1} := N49_2Fin.meas_On.preimage ((hG.comp measurable_snd).prodMk measurable_fst)
  have h1 : ∀ᵐ v ∂HA, ∀ᵐ g ∂P, Once (G g) v := by
    filter_upwards [ae_restrict_mem N49_1Fin.openH.measurableSet] with v hv
    obtain ⟨y, hy, i, rfl⟩ := N49_2Fin.exists_inHalf_mem hv
    exact (h y hy).mono fun g hg => hg.1 i
  filter_upwards [(Measure.ae_ae_comm hm).1 h1, h z hz] with g h2 h3
  refine ⟨h2, h3.2.trans (closure_mono ?_)⟩
  rintro _ ⟨i, rfl⟩
  have h4 := N44_1Fin.Cod.visit_mem (G g) (z i)
  have h5 := N44_1Fin.Cod.visit_run h3 i
  exact ⟨z i, mem_dense hz.1 i, Subset.antisymm (fun t ht => (h3.1 i).unique ht ⟨h4, h5⟩) (singleton_subset_iff.2 ⟨h4, h5⟩)⟩

/-- The cut of the clause is the cut of the proof of 49.2. -/
theorem cut_eq {K : ℝ} {s : Side} {u : ℂ} {g : HField} {n : ℕ} (h : tl K s u n g < 1) : rootCut s K u ((n:ℝ)+1)⁻¹ g = cr K s u g (tl K s u n g) := by
  show (⟨_, _, _, _⟩ : OneCut) = ⟨_, _, _, _⟩
  have h1 : tl K s u n g = sInf {t : ℝ≥0 | (RR K s u g).V (s.select 3 1) t - (RR K s u g).W t = s.select (fullTurn - ((n:ℝ)+1)⁻¹) ((n:ℝ)+1)⁻¹} := by
    unfold tl at h ⊢
    set S := {t | gq (ix s) (RR K s u g) t = lvl s n} with hS
    show sInf (insert 1 S) = sInf S
    obtain ⟨t, ht, ht1⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) h
    have hSn : S.Nonempty := ⟨t, ht.resolve_left ht1.ne⟩
    rw [csInf_insert (OrderBot.bddBelow _) hSn] at h ⊢
    exact inf_eq_right.2 ((inf_lt_iff.1 h).resolve_left (lt_irrefl _)).le
  rw [h1]
  rfl

/-- **The clause `nestedPlain` gives the blocks.** -/
theorem blocks_of_nested (h36 : Repaired36_2) (h35 : Open35_3) {K : ℝ} {s : Side} (hK : narrow K) {G : HGraph} (hr : N49_2Fin.rooted K s G)
    (hn : N49_2Fin.nestedPlain K s G) : ∀ᵐ h ∂s.rootLaw K, (G h).blocks half := by
  have hF := (h36 K hK.1).1.1
  have hq : Complex.I ∈ H := N49_2Fin.I_mem
  have hFine := N49_2Fin.fineRStep h35
  obtain ⟨hm, -, -, -, h1, h2, h3, -⟩ := hr
  have hlaw := (h3 0).1
  have pull : ∀ {p : HField → Prop}, (∀ᵐ g ∂JR K s, p g) → ∀ᵐ h ∂s.rootLaw K, p (rootSigned K 0 h) := fun {p} hp => by
    rw [show JR K s = _ from hlaw.2.symm] at hp; exact ae_of_ae_map hlaw.1 hp
  obtain ⟨t1, t2⟩ := N49_2Fin.timeStep hFine K s hK _ hq
  have : SFinite (s.rootLaw K) := inferInstance
  have h4 : ∀ᵐ g ∂JR K s, ∀ n, (cr K s Complex.I g (tl K s Complex.I n g)).separated →
      Shape (N36_2Fin.plainFill K (OneCut.field (cr K s Complex.I g (tl K s Complex.I n g)) K g)) ∧
        N36_2Fin.Sparse (N36_2Fin.plainFill K (OneCut.field (cr K s Complex.I g (tl K s Complex.I n g)) K g)) :=
    ae_all_iff.2 fun n => ae_imp_of_ae_restrict
      (N49_1Fin.given_ac (N49_2Fin.markovR h35 K s hK _ hq _ (t1 n)).1 (hF.2.2.1.and (sparse_ae hF.1 hF.2.2.2.2)))
  have h5 : ∀ᵐ h ∂s.rootLaw K, ∀ n : ℕ,
      N49_1Fin.resolves (rootCut s K Complex.I ((n:ℝ)+1)⁻¹ (rootSigned K 0 h)) K (rootSigned K 0 h) ((G h).map exchange) :=
    ae_all_iff.2 fun n => hn _ hq _ (N49_2Fin.lvl_mem .right n)
  filter_upwards [h1, sparse_ae hm h2, h5, pull h4, pull t2, pull (hFine K s hK _ hq)] with h ⟨_, a1⟩ a2 a3 a4 ⟨_, _, a5⟩ a6
  have hX : Uni ((G h).map (rootBack 0)) := by
    refine uni_nested hq a6 a5 (N49_2Fin.nc_of_sparse ((mov_back 0).sparse a2)) ?_
    filter_upwards [a5.eventually (gt_mem_nhds one_pos)] with n hn1
    obtain ⟨b1, -, -, -, -, -, b2, b3⟩ := a3 n
    rw [cut_eq hn1] at b1 b2 b3
    rw [exchange_eq]
    exact ⟨_, (a4 n b1).1, (a4 n b1).2, b1, b2, b3⟩
  have h6 := uni_map (mov_map 0) (mov_back 0) (rootBack_rootMap 0) (rootMap_rootBack 0) ((mov_back 0).sparse a2) hX
  rw [N49_2Fin.map_forth] at h6
  exact N36_2Fin.blocks_of_cvx a1 h6

/-- The same from the exact statements of 34.2, 34.3, 34.4 and 35.3. -/
theorem blocks_of_nested_of (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h35 : Open35_3) {K : ℝ} {s : Side}
    (hK : narrow K) {G : HGraph} (hr : N49_2Fin.rooted K s G) (hn : N49_2Fin.nestedPlain K s G) : ∀ᵐ h ∂s.rootLaw K, (G h).blocks half :=
  blocks_of_nested (N36_2Fin.n36_2_end h2 h3 h4 h35) h35 hK hr hn

/-- **The rooted fillings have blocks.** -/
theorem rootBlocks (h36 : Repaired36_2) (h35 : Open35_3) (h49 : Stm49_2) : RootBlocks := fun K s hK =>
  have h := (h49 K s hK).2.1
  blocks_of_nested h36 h35 hK h (N49_2Fin.nested_of_rooted h)

end IGBlueprint.Lib.N51_3Fin
