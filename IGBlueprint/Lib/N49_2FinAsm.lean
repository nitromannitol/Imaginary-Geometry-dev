import IGBlueprint.Lib.N49_2FinRul
import IGBlueprint.Lib.N36_2FinCrv

/-!
# Node 49.2, assembly: the rooted curve of one field

`exists_loop`: for each target `q`, almost surely there is a rooted curve with the order of the rule `RuleR`, whose projection to `q` is the
branch, and whose blocks in the domains of the cuts of this branch are the plain fillings.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (FillingGraph)
open IGBlueprint.Lib.N36_2Fin (dense_visits)
open IGBlueprint.Lib.N49_1Fin (RT Cts Fine Crd crd_of crd_eq openH pt_inj ae_chart2 given_ac ct)

/-- All steps. -/
structure Steps : Prop extends RuleSteps where
  sort : N49_1Fin.SortStep
  dom : N49_1Fin.DomStep
  block : N49_1Fin.BlockStep
  law : LawStep
  time : TimeStep
  cov : CovStep
  scale : ScaleR
  compose : ComposeStep
  small : SmallStep
  union : UnionStep
  ord : OrdStep
  proj : ProjStep
  uniq : UniqStep
  path : PathStep
  inj : InjStep
  cutf : CutField
  pick : PickStep
  target : TargetR
  phys : PhysR

variable {K : ℝ} {s : Side} {q : ℂ}

/-! ### Null sets under a chart, forwards -/

theorem HA2 : HA.prod HA = (volume : Measure (ℂ × ℂ)).restrict (H ×ˢ H) := Measure.prod_restrict H H

theorem measHH : MeasurableSet (H ×ˢ H : Set (ℂ × ℂ)) := openH.measurableSet.prod openH.measurableSet

/-- Almost every pair of points of the image of a chart. -/
theorem ae_fwd {φ : ℂ → ℂ} (h : Crd φ) {p : ℂ × ℂ → Prop} (hp : ∀ᵐ z ∂HA.prod HA, p (φ z.1, φ z.2)) :
    ∀ᵐ v ∂HA.prod HA, v.1 ∈ φ '' H → v.2 ∈ φ '' H → p v := by
  rw [HA2, ae_restrict_iff' measHH] at hp ⊢
  have hd : DifferentiableOn ℝ (fun z : ℂ × ℂ => (φ z.1, φ z.2)) (H ×ˢ H) := by
    have h1 : DifferentiableOn ℝ φ H := h.diff.restrictScalars ℝ
    exact (h1.comp differentiableOn_fst fun z hz => hz.1).prodMk (h1.comp differentiableOn_snd fun z hz => hz.2)
  haveI : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  have h0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume : Measure (ℂ × ℂ))
    (hd.mono (s := {z | ¬ (z ∈ H ×ˢ H → p (φ z.1, φ z.2))}) fun z hz => by
      by_contra h'; exact hz fun h2 => absurd h2 h') hp
  refine measure_mono_null (fun v hv => ?_) h0
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hv
  obtain ⟨-, ⟨a, ha, h1⟩, ⟨b, hb, h2⟩, h3⟩ := hv
  refine ⟨(a, b), ?_, Prod.ext h1 h2⟩
  show ¬ (_ → _)
  intro h4
  refine h3 ?_
  have h5 := h4 ⟨ha, hb⟩
  dsimp only at h5
  rw [h1, h2] at h5
  exact h5

/-! ### Fixed points are visited once -/

theorem exists_inHalf : ∃ q : SeedList, inHalf q := by
  let z : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  have hz : DenseRange z := TopologicalSpace.denseRange_denseSeq ℂ
  set A : Set ℂ := H ∩ range z with hA
  have hd : H ⊆ closure A := Dense.open_subset_closure_inter hz openH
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

theorem exists_inHalf_mem {v : ℂ} (hv : v ∈ H) : ∃ z : SeedList, inHalf z ∧ ∃ i, z i = v := by
  obtain ⟨q, ⟨hq, hd⟩, hi⟩ := exists_inHalf
  by_cases h : ∃ i, q i = v
  · exact ⟨q, ⟨⟨hq, hd⟩, hi⟩, h⟩
  refine ⟨fun n => Nat.casesOn n v q, ⟨⟨?_, hd.trans (closure_mono ?_)⟩, ?_⟩, 0, rfl⟩
  · rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact hv
    | succ n => exact hq ⟨n, rfl⟩
  · rintro _ ⟨n, rfl⟩; exact ⟨n+1, rfl⟩
  · intro a b hab
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b => exact absurd ⟨b, hab.symm⟩ h
    | succ a =>
      cases b with
      | zero => exact absurd ⟨a, hab⟩ h
      | succ b => exact congrArg Nat.succ (hi hab)

theorem once_of_filling {G : HGraph} (h : FillingGraph K .bare G) {v : ℂ} (hv : v ∈ H) : ∀ᵐ g ∂J K, Once (G g) v := by
  obtain ⟨z, hz, i, rfl⟩ := exists_inHalf_mem hv
  exact (h.2.2.2.2 z hz).mono fun g hg => hg.1 i

theorem branch_int {w : Word} {v : ℂ} (hv : v ∈ H) (g : HField) :
    targetBranch K w (pt v) g = (radialTarget K w v g).path.map (diskToHalf v) := by
  have h0 : pt v ≠ pt 0 := fun e => by
    have h1 : (0 : ℝ) < v.im := hv
    rw [pt_inj e] at h1; simp at h1
  unfold targetBranch
  rw [ite_eq_right h0, ite_eq_right (show ¬ pt v = pole from OnePoint.coe_ne_infty _), ite_eq_left (show pt v ∈ half from ⟨v, hv, rfl⟩)]
  rfl

/-! ### The cuts -/

theorem lvl_mem (s : Side) (n : ℕ) : lvl s n ∈ Ioo 0 fullTurn := by
  have h1 : (0 : ℝ) < ((n:ℝ)+1)⁻¹ := by positivity
  have h2 : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  have h3 : (1 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]
  unfold lvl fullTurn
  cases s
  · exact ⟨by show 0 < 2*π - _; linarith, by show 2*π - _ < _; linarith⟩
  · exact ⟨h1, by show ((n:ℝ)+1)⁻¹ < _; linarith⟩

theorem ul_mem (s : Side) (n : ℕ) : ul s n ∈ H := by
  obtain ⟨h1, h2⟩ := lvl_mem s n
  show 0 < (cis ((fullTurn - lvl s n)/2)).im
  unfold cis
  rw [Complex.exp_ofReal_mul_I_im]
  have h3 : fullTurn = 2 * π := rfl
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- What holds at the cut `n`. -/
structure CutAt (K : ℝ) (s : Side) (q : ℂ) (g : HField) (n : ℕ) : Prop where
  sep : (cr K s q g (tl K s q n g)).separated
  cen : (cr K s q g (tl K s q n g)).v = ul s n
  shape : Shape (plainFill K ((cr K s q g (tl K s q n g)).field K g))
  sparse : N36_2Fin.Sparse (plainFill K ((cr K s q g (tl K s q n g)).field K g))
  rule : ∀ᵐ p ∂HA.prod HA, (RuleR K s (localCoord (cr K s q g (tl K s q n g)).f p.1) (localCoord (cr K s q g (tl K s q n g)).f p.2) g ↔
    Prior (plainFill K ((cr K s q g (tl K s q n g)).field K g)) p.2 p.1)
  proj : (plainFill K ((cr K s q g (tl K s q n g)).field K g)).projectsTo half (pt (ul s n))
    ((RT K (ul s n) ((cr K s q g (tl K s q n g)).field K g)).path.map (diskToHalf (ul s n)))
  once : Once (plainFill K ((cr K s q g (tl K s q n g)).field K g)) (ul s n)
  fine : Fine (ul s n) (RT K (ul s n) ((cr K s q g (tl K s q n g)).field K g))
  dom : ∀ t, (plainFill K ((cr K s q g (tl K s q n g)).field K g)).singleBlock (ct K (ul s n) ((cr K s q g (tl K s q n g)).field K g) t).U
  res : ResR (ix s) (RR K s q g) (RT K (ul s n) ((cr K s q g (tl K s q n g)).field K g)) (tl K s q n g)

theorem cuts (S : Steps) (hK : narrow K) (hq : q ∈ H) : ∀ᵐ g ∂JR K s, ∀ᶠ n in atTop, CutAt K s q g n := by
  obtain ⟨hst, ht⟩ := S.time K s hK q hq
  obtain ⟨hF, hso⟩ := S.sort K hK
  have h1 : ∀ᵐ g ∂JR K s, ∀ n, (cr K s q g (tl K s q n g)).separated → (cr K s q g (tl K s q n g)).v = ul s n → CutAt K s q g n := by
    refine ae_all_iff.2 fun n => ?_
    obtain ⟨hGv, hres⟩ := S.markov K s hK q hq _ (hst n)
    have hn := ul_mem s n
    have h2 : ∀ᵐ g ∂J K, Shape (plainFill K g) ∧ (N36_2Fin.Sorted K (plainFill K g) g ∧ N36_2Fin.Sparse (plainFill K g)) ∧
        (plainFill K g).projectsTo half (pt (ul s n)) (targetBranch K .bare (pt (ul s n)) g) ∧ Once (plainFill K g) (ul s n) ∧
        Fine (ul s n) (RT K (ul s n) g) ∧ ∀ t, (plainFill K g).singleBlock (ct K (ul s n) g t).U := by
      filter_upwards [hF.2.2.1, hso, hF.2.2.2.1 _ (subset_closure ⟨_, hn, rfl⟩), once_of_filling hF hn, S.fineP K hK _ hn, S.dom K hK hF _ hn]
        with g a b c d e f using ⟨a, b, c, d, e, f⟩
    refine (ae_imp_of_ae_restrict ((given_ac hGv h2).and (hres.and (rule_ae S.toRuleSteps hK hq (hst n))))).mono fun g h hs hc => ?_
    obtain ⟨⟨a, ⟨b, b'⟩, c, d, e, f⟩, ⟨-, r⟩, l⟩ := h hs
    rw [hc] at r
    rw [branch_int hn] at c
    refine ⟨hs, hc, a, b', ?_, c, d, e, f, r⟩
    filter_upwards [l, b] with p h3 h4
    exact h3.trans h4.symm
  filter_upwards [h1, ht] with g h2 ⟨h3, _, _⟩
  filter_upwards [h3] with n h4
  have h5 : (cr K s q g (tl K s q n g)).gap = lvl s n := h4
  refine h2 n (by unfold OneCut.separated; rw [h5]; exact lvl_mem s n) ?_
  unfold OneCut.v ul; rw [h5]

theorem coord_comp {φ₁ φ₂ ψ : SphereMap} {V : Region} (hψ : Extended ψ half V)
    (hV : V ⊆ half) (h : ∀ x ∈ closure half, φ₂ (ψ x) = φ₁ x) {z : ℂ} (hz : z ∈ H) :
    localCoord φ₂ (localCoord ψ z) = localCoord φ₁ z := by
  have h1 := h (pt z) (subset_closure ⟨z, hz, rfl⟩)
  rw [(crd_eq hψ hV hz).1] at h1
  show value (φ₂ (pt _)) = value (φ₁ (pt z))
  rw [h1]

theorem img_eq {φ : SphereMap} {U : Region} (h : Extended φ half U) (hU : U ⊆ half) {v : ℂ} (hv : pt v ∈ U) :
    v ∈ localCoord φ '' H := by
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h.1.2.2.1.surjOn hv
  refine ⟨z, hz, ?_⟩
  rw [(crd_eq h hU hz).1] at e
  exact pt_inj e

/-- **The rooted curve of one field.** -/
theorem exists_loop (S : Steps) (hK : narrow K) (hq : q ∈ H) : ∀ᵐ g ∂JR K s, ∃ A, Loop A ∧ SortedR K s A g ∧
    A.projectsTo half (pt q) (TR K s q g) ∧ Once A q ∧ Blocky K s q A g := by
  filter_upwards [cuts S hK hq, (S.time K s hK q hq).2, S.fine K s hK q hq] with g hc ⟨_, hanti, hlim⟩ hf
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  set T : ℕ → ℝ≥0 := fun n => tl K s q (N+n) g
  have hC : ∀ n, CutAt K s q g (N+n) := fun n => hN _ (Nat.le_add_right _ _)
  set c : ℕ → OneCut := fun n => cr K s q g (T n)
  set B : ℕ → Curve := fun n => plainFill K ((c n).field K g)
  set r' : ℕ → Radial := fun n => RT K (ul s (N+n)) ((c n).field K g)
  set c' : ℕ → OneCut := fun n => ⟨(c (n+1)).v, r' (n+1), 1, T n - T (n+1)⟩
  have hch : ∀ n, (c n).v ∈ H ∧ Extended (c n).f half (c n).U ∧ (c n).f (pt (c n).v) = pt (c n).u ∧ (c n).U ⊆ half :=
    fun n => S.chart s q (RR K s q g) (T n) hq hf (hC n).sep
  have hT : ∀ n, T (n+1) ≤ T n := fun n => hanti (by omega)
  have hTl : Tendsto T atTop (𝓝 0) := by
    have := hlim.comp (tendsto_add_atTop_nat N)
    refine this.congr fun n => ?_
    show tl K s q (n+N) g = tl K s q (N+n) g
    rw [Nat.add_comm]
  have hco : ∀ n, Extended (c' n).f half (c' n).U ∧ (c' n).U ⊆ half ∧ (∀ x ∈ closure half, (c (n+1)).f ((c' n).f x) = (c n).f x) ∧
      (c n).U = (c (n+1)).f '' (c' n).U := fun n =>
    S.compose s q (RR K s q g) (r' (n+1)) (T n) (T (n+1)) hq hf (hT n) (hC n).sep (hC (n+1)).sep
      (by have := (hC (n+1)).fine; rw [← (hC (n+1)).cen] at this; convert this using 1; show RT K _ _ = _; rw [(hC (n+1)).cen]; rfl)
      (hC (n+1)).res
  have hdom : ∀ n, (B (n+1)).singleBlock (c' n).U := fun n => by
    have h1 := (hC (n+1)).dom (T n - T (n+1))
    have h2 : c' n = ct K (ul s (N+(n+1))) ((c (n+1)).field K g) (T n - T (n+1)) := by
      show (⟨(c (n+1)).v, _, _, _⟩ : OneCut) = _
      rw [show (c (n+1)).v = ul s (N+(n+1)) from (hC (n+1)).cen]; rfl
    rw [h2]; exact h1
  have hNest : Nest (fun n => (c n).f) (fun n => (c' n).f) (fun n => (c n).U) (fun n => (c' n).U) B := by
    refine ⟨fun n => (hch n).2.1, fun n => (hch n).2.2.2, fun n => (hco n).1, fun n => (hco n).2.1, fun n => (hco n).2.2.1,
      fun n => (hco n).2.2.2, fun n => (hC n).shape, fun n => (hC n).sparse, fun n => ⟨hdom n, ?_⟩,
      (S.small s q (RR K s q g) hq hf T hTl).1, ((S.small s q (RR K s q g) hq hf T hTl).2 fun n => (hC n).sep).1,
      ((S.small s q (RR K s q g) hq hf T hTl).2 fun n => (hC n).sep).2⟩
    refine S.block _ _ _ _ (hC (n+1)).shape (hC (n+1)).sparse (hC n).shape (hC n).sparse (hco n).1 (hco n).2.1 (hdom n) ?_
    have h1 := ae_chart2 (crd_of (hco n).1 (hco n).2.1) (hC (n+1)).rule
    have hH : ∀ᵐ p ∂HA.prod HA, p.1 ∈ H ∧ p.2 ∈ H := by
      rw [HA2]; exact (ae_restrict_mem measHH).mono fun p hp => hp
    filter_upwards [h1, (hC n).rule, hH] with p h2 h3 ⟨h4, h5⟩
    rw [coord_comp (hco n).1 (hco n).2.1 (hco n).2.2.1 h4,
      coord_comp (hco n).1 (hco n).2.1 (hco n).2.2.1 h5] at h2
    exact h2.symm.trans h3
  obtain ⟨A, hA, hb⟩ := S.union _ _ _ _ _ hNest
  have hso : SortedR K s A g := by
    have h1 : ∀ n, ∀ᵐ v ∂HA.prod HA, v.1 ∈ localCoord (c n).f '' H → v.2 ∈ localCoord (c n).f '' H →
        (Prior A v.2 v.1 ↔ RuleR K s v.1 v.2 g) := fun n => by
      have hcr := crd_of (hch n).2.1 (hch n).2.2.2
      refine ae_fwd (p := fun v => Prior A v.2 v.1 ↔ RuleR K s v.1 v.2 g) hcr ?_
      have hH : ∀ᵐ p ∂HA.prod HA, p.1 ∈ H ∧ p.2 ∈ H := by
        rw [HA2]; exact (ae_restrict_mem measHH).mono fun p hp => hp
      filter_upwards [(hC n).rule, hH] with p h2 ⟨h3, h4⟩
      exact (S.ord A (B n) (c n).f (c n).U hA.2.2.1 (hC n).shape (hC n).sparse (hch n).2.1 (hch n).2.2.2 (hb n).1 (hb n).2 _ h3 _ h4).trans h2.symm
    have hH : ∀ᵐ p ∂HA.prod HA, p.1 ∈ H ∧ p.2 ∈ H := by
      rw [HA2]; exact (ae_restrict_mem measHH).mono fun p hp => hp
    filter_upwards [ae_all_iff.2 h1, hH] with v h2 ⟨h3, h4⟩
    have h5 : ∀ {x : ℂ}, x ∈ H → ∀ᶠ n in atTop, pt x ∈ (c n).U := fun {x} hx => by
      have h0 : pt x ≠ pt 0 := fun e => by
        have h1 : (0 : ℝ) < x.im := hx
        rw [pt_inj e] at h1; simp at h1
      filter_upwards [(S.small s q (RR K s q g) hq hf T hTl).1 {pt x}ᶜ (isOpen_compl_singleton.mem_nhds h0.symm)] with n hn
      by_contra h'
      exact hn ⟨⟨x, hx, rfl⟩, h'⟩ rfl
    obtain ⟨n, h6, h7⟩ := ((h5 h3).and (h5 h4)).exists
    exact h2 n (img_eq (hch n).2.1 (hch n).2.2.2 h6) (img_eq (hch n).2.1 (hch n).2.2.2 h7)
  have hp := S.proj s q (RR K s q g) A hq hf hA T r' B hTl fun n =>
    ⟨(hC n).sep, (hC n).shape, by have := (hC n).proj; rw [← (hC n).cen] at this; exact (hC n).cen ▸ (hC n).proj,
      (hC n).cen ▸ (hC n).once, (hC n).sparse, (hC n).cen ▸ (hC n).fine, (hC n).res, (hb n).1, (hb n).2⟩
  refine ⟨A, hA, hso, by rw [show TR K s q g = _ from branch_int hq g]; exact hp.1, hp.2, ?_⟩
  refine eventually_atTop.2 ⟨N, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨(hC n).sep, (hb n).1, (hb n).2⟩

end IGBlueprint.Lib.N49_2Fin
