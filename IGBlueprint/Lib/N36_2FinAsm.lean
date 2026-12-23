import IGBlueprint.Lib.N36_2FinAsmA
import IGBlueprint.Lib.N36_2FinMrp
import IGBlueprint.Lib.N36_2FinCrv

/-!
# Node 36.2, assembly: the graph and the statement

`Steps`: the steps and the open inputs. `exists_graph`: a measurable graph with `LensEq`. `intrinsic`: this graph has all properties.
`unique`: they determine the graph. `repaired`: the statement of 36.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law ae_pull)
open IGBlueprint.Lib.N34_5Fin

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem exists_inHalf : ∃ q : SeedList, inHalf q := by
  obtain ⟨z, hz, -⟩ := exists_sites (fun _ => 0) 0
  set A : Set ℂ := H ∩ range z with hA
  have hd : H ⊆ closure A := hz.dense.1.open_subset_closure_inter isOpen_H
  have hc : A.Countable := (countable_range z).mono inter_subset_right
  have hi : A.Infinite := fun hf => by
    rw [hf.isClosed.closure_eq] at hd
    refine (infinite_range_of_injective (f := fun n : ℕ => ((n : ℂ) + 1) * Complex.I) fun a b h => ?_) (hf.subset ?_)
    · simpa using h
    · rintro _ ⟨n, rfl⟩
      refine hd ?_
      show 0 < (((n : ℂ) + 1) * Complex.I).im
      simp; positivity
  have := hc.to_subtype
  have := hi.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := A)
  have hr : range (fun n => (e n : ℂ)) = A := by
    rw [show (fun n => (e n : ℂ)) = Subtype.val ∘ e from rfl, e.surjective.range_comp, Subtype.range_coe]
  exact ⟨fun n => e n, ⟨by rw [hr]; exact inter_subset_left, by rw [hr]; exact hd⟩, Subtype.val_injective.comp e.injective⟩

/-- The open inputs and the steps. -/
structure Steps : Prop where
  h3 : Open34_3
  h4 : Open34_4
  h5 : Open34_5
  h35 : Open35_3
  block : BlockStep
  mark : MarkStep'
  rule : RuleStep
  order : OrderStep
  chord : ChordStep
  law : LawStep
  rad : RadStep
  fub : FubStep
  tail : PoleStep
  target : TargetStep
  visit : VisitStep
  real : RealizeStep
  field : FieldStep
  scale : ScaleStep
  phys : PhysStep
  wide : WideStep

variable {K : ℝ} {z : ℂ} {L R : PlaneField → Ray}

theorem conv_ae (h : Open35_3) (hK : 4 < K) {y : ℂ} (hy : y ∈ H) : ∀ᵐ g ∂J K, Conv (radialTarget K .bare y g) :=
  ((h K .bare hK (bare_branching hK) half (pt 0) pole id N17_2Close.stripChart_id).2.1 y hy).1.2.2.2.2.2

/-- **The order rule at the marks.** -/
theorem Steps.rule_at (S : Steps) (hK : 4 < K) : RuleAt K := by
  intro u q L R hq h2
  obtain ⟨e, X, he⟩ := S.rad S.h3 S.h4 S.h5 K hK u q L R hq h2
  obtain ⟨n, hn⟩ := hq.mem
  filter_upwards [geo_ae S.h3 S.h4 (flw hK) hq h2, he] with h G ⟨C, M⟩
  intro i m l y y' hl hy hy' hne
  obtain ⟨-, -, b1, b2, -⟩ := S.block _ _ _ _ _ _ (flw hK) hq G i l hl
  have hy₁ : At l (q i) (q n) y := by rw [hn]; exact hy
  have hlt := (b1 n y hy₁).1
  rw [hn] at hlt
  have h3 := b2 m n y' y hy' hy₁
  rw [hn] at h3
  exact h3.trans (S.rule K _ u q _ _ _ _ _ hK rfl hq G C i m l y y' _ hlt hl hy hy' hne (M i l y hlt hl hy))

/-- The set of the coordinates of the points of the list. -/
def Crd (l : Lens) (z : ℂ) (q : ℕ → ℂ) : Set ℂ := {y | ∃ m, At l z (q m) y}

theorem Steps.disks (S : Steps) (hK : 4 < K) (h : Two (dual K) z L R) : ∃ q : ℕ → ℂ, ∀ᵐ x ∂plaw (sd (dual K)), ∀ l,
    Fit (dual K) (L x) (R x) l → Frame (trv (dual K) z l x) ∧ (8 ≤ K → (trv (dual K) z l x).noHoles) ∧
      Sorted K (trv (dual K) z l x) (fld (dual K) z L l x) ∧ Sparse (trv (dual K) z l x) ∧
      (∀ m y y', At l z (q m) y → At l z (q m) y' → y' = y) ∧ H ⊆ closure (Crd l z q) ∧
      ∀ y ∈ Crd l z q, Once (trv (dual K) z l x) y ∧ (Conv (radialTarget K .bare y (fld (dual K) z L l x)) →
        (trv (dual K) z l x).projectsTo half (pt y) (targetBranch K .bare (pt y) (fld (dual K) z L l x))) := by
  obtain ⟨q, L', R', i, hq, h2, hi, rfl, rfl⟩ := exists_list (flw hK) h
  subst hi
  refine ⟨q, ?_⟩
  have hs : ∀ m, Sites q (q m) := fun m => ⟨hq.dense, hq.dy, mem_range_self m⟩
  choose e X he using fun m => S.rad S.h3 S.h4 S.h5 K hK (q m) q L' R' (hs m) h2
  filter_upwards [geo_ae S.h3 S.h4 (flw hK) hq h2, ae_all_iff.2 he, S.fub S.block S.h3 S.h4 K hK (S.rule_at hK) _ _ _ h] with x G M F l hl
  obtain ⟨a1, a2, b1, -, b3, -⟩ := S.block _ _ _ _ _ _ (flw hK) hq G i l hl
  refine ⟨a1, fun h8 => a2 ?_, (F l hl).1, (F l hl).2, fun m y y' hy hy' => (b1 m y hy).2.2 y' hy', b3, ?_⟩
  · unfold dual; rw [div_le_iff₀ (by linarith)]; linarith
  rintro y ⟨m, hy⟩
  obtain ⟨hlt, h1, -⟩ := b1 m y hy
  exact ⟨h1, S.mark K _ (q m) q _ _ _ _ _ hK rfl (hs m) G (M m).1 i l y _ hlt hl hy ((M m).2 i l y hlt hl hy)⟩

/-- **The graph.** -/
theorem Steps.exists_graph (S : Steps) (hK : 4 < K) : ∃ G : HGraph, Measurable G ∧ LensEq K G := by
  obtain ⟨L, R, h⟩ := exists_two (flw hK) 0
  obtain ⟨q, hq⟩ := S.disks hK h
  obtain ⟨-, w, ⟨T, hT, hTe⟩, b⟩ := S.law S.h3 S.h4 K hK 0 L R h
  obtain ⟨l, hl⟩ := b (fun l g => (T (l.chartCode, g)).trace = closure half ∧ Sorted K (T (l.chartCode, g)) g ∧
    Sparse (T (l.chartCode, g))) (by
      filter_upwards [hq, hTe] with x h1 h2 l hl hw
      obtain ⟨a, -, b, c, -⟩ := h1 l hl
      rw [← h2 l hl hw]
      exact ⟨a.2.2.1, b, c⟩)
  refine ⟨fun g => T (l.chartCode, g), hT.comp measurable_prodMk_left, fun z L R h => ?_⟩
  obtain ⟨q, hq⟩ := S.disks hK h
  filter_upwards [hq, (S.law S.h3 S.h4 K hK z L R h).1 _ hl] with x h1 h2 l' hl'
  obtain ⟨a, -, b, c, -⟩ := h1 l' hl'
  obtain ⟨a', b', c'⟩ := h2 l' hl'
  refine S.order _ _ a.2.2.1 a' c c' ?_
  filter_upwards [b, b'] with p h3 h4
  exact h3.trans h4.symm

/-- What holds in the disks holds for the graph. -/
theorem Steps.push (S : Steps) (hK : 4 < K) {G : HGraph} (hG : LensEq K G) (h : Two (dual K) z L R) {Φ : Lens → Curve → HField → Prop}
    (H : ∀ᵐ x ∂plaw (sd (dual K)), ∀ l, Fit (dual K) (L x) (R x) l → Φ l (trv (dual K) z l x) (fld (dual K) z L l x)) :
    ∃ l, ∀ᵐ g ∂J K, Φ l (G g) g := by
  obtain ⟨-, w, -, b⟩ := S.law S.h3 S.h4 K hK z L R h
  refine b (fun l g => Φ l (G g) g) ?_
  filter_upwards [H, hG z L R h] with x h1 h2 l hl _
  rw [← h2 l hl]; exact h1 l hl

/-- **The clauses of `FillingGraph`.** -/
theorem Steps.filling (S : Steps) (hK : 4 < K) {G : HGraph} (hm : Measurable G) (hG : LensEq K G) :
    FillingGraph K .bare G ∧ (∀ᵐ g ∂J K, Sorted K (G g) g ∧ Sparse (G g)) ∧ (8 ≤ K → ∀ᵐ g ∂J K, (G g).noHoles) := by
  obtain ⟨L, R, h⟩ := exists_two (flw hK) 0
  obtain ⟨q, hq⟩ := S.disks hK h
  obtain ⟨l, hl⟩ := S.push hK hG h (Φ := fun l A g => Frame A ∧ (8 ≤ K → A.noHoles) ∧ Sorted K A g ∧ Sparse A ∧
    (∀ m y y', At l 0 (q m) y → At l 0 (q m) y' → y' = y) ∧ H ⊆ closure (Crd l 0 q) ∧ ∀ y ∈ Crd l 0 q, Once A y ∧
      (Conv (radialTarget K .bare y g) → A.projectsTo half (pt y) (targetBranch K .bare (pt y) g))) hq
  have h1 : ∀ v ∈ H, ∀ᵐ g ∂J K, Once (G g) v := S.visit S.block S.h3 S.h4 K hK G hm hG
  by_cases hJ : ∀ᵐ g ∂J K, False
  · exact ⟨⟨hm, S.field S.h3 S.h4 K hK G hm hG, hJ.mono fun _ h => h.elim, fun v _ => hJ.mono fun _ h => h.elim,
      fun z _ => hJ.mono fun _ h => h.elim⟩, hJ.mono fun _ h => h.elim, fun _ => hJ.mono fun _ h => h.elim⟩
  have hJ : ∃ᵐ g ∂J K, True := fun h => hJ (h.mono fun _ h => h trivial)
  obtain ⟨g, -, -, -, -, c1, c2, -⟩ := (hJ.and_eventually hl).exists.imp fun _ h => h.2
  have d1 : Crd l 0 q ⊆ H := by rintro y ⟨m, hy⟩; exact hy.1
  have d2 : (Crd l 0 q).Countable := by
    have : Crd l 0 q = ⋃ m, {y | At l 0 (q m) y} := by ext y; simp [Crd]
    rw [this]
    exact countable_iUnion fun m => (Set.Subsingleton.countable fun y hy y' hy' => (c1 m y' y hy' hy))
  have hl : ∀ᵐ g ∂J K, Frame (G g) ∧ (8 ≤ K → (G g).noHoles) ∧ Sorted K (G g) g ∧ Sparse (G g) ∧
      (∀ m y y', At l 0 (q m) y → At l 0 (q m) y' → y' = y) ∧ H ⊆ closure (Crd l 0 q) ∧ ∀ y ∈ Crd l 0 q, Once (G g) y ∧
        (G g).projectsTo half (pt y) (targetBranch K .bare (pt y) g) := by
    filter_upwards [hl, (ae_ball_iff d2).2 fun y hy => conv_ae S.h35 hK (d1 hy)] with g ⟨a1, a2, a3, a4, a5, a6, a7⟩ hc
    exact ⟨a1, a2, a3, a4, a5, a6, fun y hy => ⟨(a7 y hy).1, (a7 y hy).2 (hc y hy)⟩⟩
  have h2 : ∀ᵐ g ∂J K, Shape (G g) := by
    filter_upwards [hl, S.tail S.h35 K hK _ d1 d2 c2] with g ⟨a, _, _, b, _, _, c⟩ hp
    have h := hp _ a b c
    exact ⟨a.1, a.2.1, h, a.2.2.1, a.2.2.2.1, a.2.2.2.2 h⟩
  have h3 : ∀ v ∈ closure half, ∀ᵐ g ∂J K, (G g).projectsTo half v (targetBranch K .bare v g) :=
    S.target S.h35 K hK G hm (h2.and (hl.mono fun _ h => h.2.2.2.1)) (Crd l 0 q) d1 d2 c2
      (hl.mono fun _ h y hy => ⟨(h.2.2.2.2.2.2 y hy).2, (h.2.2.2.2.2.2 y hy).1⟩)
  refine ⟨⟨hm, S.field S.h3 S.h4 K hK G hm hG, h2, h3, fun z hz => ?_⟩, hl.mono fun _ h => ⟨h.2.2.1, h.2.2.2.1⟩,
    fun h8 => hl.mono fun _ h => h.2.1 h8⟩
  filter_upwards [hl, ae_all_iff.2 fun i => h1 (z i) (hz.1.1 (mem_range_self i))] with g h4 h5
  exact dense_visits h4.2.2.2.1 hz h5

/-- **The continued order.** -/
theorem Steps.continued (S : Steps) (hK : 4 < K) {G : HGraph} (hm : Measurable G) (hG : LensEq K G) : continuedOrder K G := by
  have hF := (S.filling hK hm hG).1
  intro Ω _ P z h L R hW i q hq
  obtain ⟨L₀, R₀, W, hh, he⟩ := exists_trees hW
  have h2 := two_of_trees W i
  have h1 := ((hG _ _ _ h2).and ((S.law S.h3 S.h4 K hK _ _ _ h2).1 _ (hF.2.2.2.2 q hq))).and
    (S.real S.block S.h3 S.h4 K hK G hm hG (S.visit S.block S.h3 S.h4 K hK G hm hG) z L₀ R₀ W i q hq)
  filter_upwards [ae_pull hh h1, he] with x ⟨⟨a, b⟩, c⟩ ⟨e1, e2⟩
  rw [e1, e2]
  intro d h₀ c' l hl hs H₀ A B
  refine ⟨a l ⟨hl, hs⟩, ?_, c l ⟨hl, hs⟩⟩
  have h3 := b l ⟨hl, hs⟩
  rw [← a l ⟨hl, hs⟩] at h3
  exact h3

/-- **All properties of the graph.** -/
theorem Steps.intrinsic (S : Steps) (hK : 4 < K) {G : HGraph} (hm : Measurable G) (hG : LensEq K G) : intrinsicPlain K G := by
  obtain ⟨h1, h2, h3⟩ := S.filling hK hm hG
  refine ⟨h1, S.continued hK hm hG, S.scale K hK G hm ?_, fun h8 => ?_⟩
  · filter_upwards [h1.2.2.1, h2] with g a b using ⟨a.2.2.2.1, b.1, b.2⟩
  · have hp : pole ∈ closure half := N1_1.pole_mem_closure_half
    filter_upwards [h1.2.2.1, h2, h3 h8, h1.2.2.2.1 pole hp] with g a b c d
    refine S.chord _ _ a b.2 c ?_
    have e : targetBranch K .bare pole g = graphPath K .bare g := by
      unfold targetBranch
      rw [ite_eq_right (show ¬ pole = pt 0 from OnePoint.infty_ne_coe _), ite_eq_left rfl]
    rwa [e] at d

/-- **The properties determine the graph.** -/
theorem Steps.unique (S : Steps) (hK : 4 < K) {G G' : HGraph} (hG : LensEq K G) (h : continuedOrder K G') : G' =ᵐ[J K] G := by
  obtain ⟨z, hz⟩ : ∃ z : SeedList, distinctDense z := by
    obtain ⟨q, hq, -⟩ := exists_sites (fun _ => 0) 0
    exact ⟨q, hq.dense⟩
  obtain ⟨q, hq⟩ := exists_inHalf
  choose L R hLR using fun i => exists_two (flw hK) (z i)
  have hk := flw hK
  have W : WholeTrees (dual K) (plaw (sd (dual K))) z id (fun x i => L i x) (fun x i => R i x) :=
    ⟨hz, ⟨hk, (hLR 0).1.1, isProb_plaw (good hk), by rw [per hk]; exact id_law _, fun i => (hLR i).1.2.2⟩,
      ⟨hk, (hLR 0).1.1, isProb_plaw (good hk), by rw [per hk]; exact id_law _, fun i => (hLR i).2.2.2⟩⟩
  have h1 := h _ z id _ _ W 0 q hq
  obtain ⟨l, hl⟩ := S.push hK hG (hLR 0) (Φ := fun _ A g => A = G' g) (by
    filter_upwards [h1] with x h2 l hl
    exact (h2 l hl.1 hl.2).1)
  exact hl.mono fun _ h => h.symm

/-- **36.2**, from the steps. -/
theorem Steps.repaired (S : Steps) : Repaired36_2 := by
  intro K hK
  obtain ⟨G, hm, hG⟩ := S.exists_graph hK
  have hi : intrinsicPlain K (plainFill K) := Classical.epsilon_spec (p := intrinsicPlain K) ⟨G, S.intrinsic hK hm hG⟩
  have hu : ∀ G', intrinsicPlain K G' → G' =ᵐ[J K] G := fun G' h => S.unique hK hG h.2.1
  refine ⟨hi, fun G' h => (hu G' h).trans (hu _ hi).symm, fun U x y f hU hf => S.phys K hK _ hi.1 U x y f hU hf, fun h8 => ?_⟩
  refine S.wide S.h3 S.h4 K h8 fun z L R h => ?_
  have e : ∀ᵐ g ∂J K, graphPath K .bare g = G g := (hi.2.2.2 h8).symm.trans (hu _ hi)
  filter_upwards [hG z L R h, (S.law S.h3 S.h4 K hK z L R h).1 _ e] with x h1 h2 l hl
  rw [h1 l hl, h2 l hl]

end IGBlueprint.Lib.N36_2Fin
