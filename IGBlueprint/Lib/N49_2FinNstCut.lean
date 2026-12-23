import IGBlueprint.Lib.N49_2FinNstStp
import IGBlueprint.Lib.N49_2FinCut
import IGBlueprint.Lib.N36_2FinOrd

/-!
# Node 49.2: the blocks of the rooted curve in the domains of `rootCut`

`CutL K s q g t z`: what holds at a cut at the time `t` whose centre is `z`. `cutL_ae`: it holds at the time of `rootCut`. `loop_of_seq`: for
cuts at decreasing times which tend to zero there is one rooted curve with the order of the rule whose blocks are the plain fillings.
`sorted_of_blocks`: a curve with such blocks has the order of the rule. `nest_ae`: the curve with the order of the rule has the plain filling as
its block in the domain of `rootCut`; for this the cut is put in front of the cuts at small times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (RT Cts Fine Crd crd_of crd_eq openH pt_inj ae_chart2 given_ac ct)

variable {K : ℝ} {s : Side} {q : ℂ} {ε : ℝ}

/-- What holds at a cut at the time `t` whose centre is `z`. -/
structure CutL (K : ℝ) (s : Side) (q : ℂ) (g : HField) (t : ℝ≥0) (z : ℂ) : Prop where
  sep : (cr K s q g t).separated
  cen : (cr K s q g t).v = z
  shape : Shape (plainFill K ((cr K s q g t).field K g))
  sparse : N36_2Fin.Sparse (plainFill K ((cr K s q g t).field K g))
  rule : ∀ᵐ p ∂HA.prod HA, (RuleR K s (localCoord (cr K s q g t).f p.1) (localCoord (cr K s q g t).f p.2) g ↔
    Prior (plainFill K ((cr K s q g t).field K g)) p.2 p.1)
  fine : Fine z (RT K z ((cr K s q g t).field K g))
  dom : ∀ t', (plainFill K ((cr K s q g t).field K g)).singleBlock (ct K z ((cr K s q g t).field K g) t').U
  res : ResR (ix s) (RR K s q g) (RT K z ((cr K s q g t).field K g)) t

theorem CutAt.toL {g : HField} {n : ℕ} (h : CutAt K s q g n) : CutL K s q g (tl K s q n g) (ul s n) :=
  ⟨h.sep, h.cen, h.shape, h.sparse, h.rule, h.fine, h.dom, h.res⟩

/-- The centre of `rootCut`. -/
def cen (s : Side) (ε : ℝ) : ℂ := cis ((fullTurn - s.select (fullTurn - ε) ε) / 2)

theorem cen_mem (hε : ε ∈ Ioo 0 fullTurn) : cen s ε ∈ H := by
  obtain ⟨h1, h2⟩ := sel_mem (s := s) hε
  show 0 < (cis ((fullTurn - _)/2)).im
  unfold cis
  rw [Complex.exp_ofReal_mul_I_im]
  have h3 : fullTurn = 2 * π := rfl
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- **The cut `rootCut`.** -/
theorem cutL_ae (S : Steps) (hK : narrow K) (hq : q ∈ H) (hε : ε ∈ Ioo 0 fullTurn) : ∀ᵐ g ∂JR K s, CutL K s q g (tcut K s q ε g) (cen s ε) := by
  obtain ⟨hF, hso⟩ := S.sort K hK
  have hst := tcut_stop (s := s) S.h35 hK hq hε
  obtain ⟨hGv, hres⟩ := S.markov K s hK q hq _ hst
  have hn := cen_mem (s := s) hε
  have h2 : ∀ᵐ g ∂J K, Shape (plainFill K g) ∧ (N36_2Fin.Sorted K (plainFill K g) g ∧ N36_2Fin.Sparse (plainFill K g)) ∧
      Fine (cen s ε) (RT K (cen s ε) g) ∧ ∀ t, (plainFill K g).singleBlock (ct K (cen s ε) g t).U := by
    filter_upwards [hF.2.2.1, hso, S.fineP K hK _ hn, S.dom K hK hF _ hn] with g a b c d using ⟨a, b, c, d⟩
  filter_upwards [ae_imp_of_ae_restrict ((given_ac hGv h2).and (hres.and (rule_ae S.toRuleSteps hK hq hst))), tcut_ae (s := s) S.h35 hK hq hε]
    with g h h3
  have h5 : (cr K s q g (tcut K s q ε g)).gap = s.select (fullTurn - ε) ε := tcut_gap h3
  have hs : (cr K s q g (tcut K s q ε g)).separated := by unfold OneCut.separated; rw [h5]; exact sel_mem hε
  have hc : (cr K s q g (tcut K s q ε g)).v = cen s ε := by unfold OneCut.v cen; rw [h5]
  obtain ⟨⟨a, ⟨b, b'⟩, c, d⟩, ⟨-, r⟩, l⟩ := h hs
  rw [hc] at r
  refine ⟨hs, hc, a, b', ?_, c, d, r⟩
  filter_upwards [l, b] with p h3 h4
  exact h3.trans h4.symm

theorem pairs_mem : ∀ᵐ p ∂HA.prod HA, p.1 ∈ H ∧ p.2 ∈ H := by
  rw [HA2]; exact (ae_restrict_mem measHH).mono fun p hp => hp

/-- **A curve with the plain fillings as its blocks has the order of the rule.** -/
theorem sorted_of_blocks (S : Steps) (hq : q ∈ H) {g : HField} (hf : FineR s q (RR K s q g)) {A : Curve} (hA : A.trace = closure half)
    {T : ℕ → ℝ≥0} (hTl : Tendsto T atTop (𝓝 0)) {z : ℕ → ℂ} (hC : ∀ n, CutL K s q g (T n) (z n))
    (hb : ∀ n, A.singleBlock (cr K s q g (T n)).U ∧ A.inBlock (cr K s q g (T n)).U =
      (plainFill K ((cr K s q g (T n)).field K g)).map (cr K s q g (T n)).f) : SortedR K s A g := by
  set c : ℕ → OneCut := fun n => cr K s q g (T n)
  have hch : ∀ n, (c n).v ∈ H ∧ Extended (c n).f half (c n).U ∧ (c n).f (pt (c n).v) = pt (c n).u ∧ (c n).U ⊆ half :=
    fun n => S.chart s q (RR K s q g) (T n) hq hf (hC n).sep
  have h1 : ∀ n, ∀ᵐ v ∂HA.prod HA, v.1 ∈ localCoord (c n).f '' H → v.2 ∈ localCoord (c n).f '' H →
      (Prior A v.2 v.1 ↔ RuleR K s v.1 v.2 g) := fun n => by
    have hcr := crd_of (hch n).2.1 (hch n).2.2.2
    refine ae_fwd (p := fun v => Prior A v.2 v.1 ↔ RuleR K s v.1 v.2 g) hcr ?_
    filter_upwards [(hC n).rule, pairs_mem] with p h2 ⟨h3, h4⟩
    exact (S.ord A _ (c n).f (c n).U hA (hC n).shape (hC n).sparse (hch n).2.1 (hch n).2.2.2 (hb n).1 (hb n).2 _ h3 _ h4).trans h2.symm
  filter_upwards [ae_all_iff.2 h1, pairs_mem] with v h2 ⟨h3, h4⟩
  have h5 : ∀ {x : ℂ}, x ∈ H → ∀ᶠ n in atTop, pt x ∈ (c n).U := fun {x} hx => by
    have h0 : pt x ≠ pt 0 := fun e => by
      have h1 : (0 : ℝ) < x.im := hx
      rw [pt_inj e] at h1; simp at h1
    filter_upwards [(S.small s q (RR K s q g) hq hf T hTl).1 {pt x}ᶜ (isOpen_compl_singleton.mem_nhds h0.symm)] with n hn
    by_contra h'
    exact hn ⟨⟨x, hx, rfl⟩, h'⟩ rfl
  obtain ⟨n, h6, h7⟩ := ((h5 h3).and (h5 h4)).exists
  exact h2 n (img_eq (hch n).2.1 (hch n).2.2.2 h6) (img_eq (hch n).2.1 (hch n).2.2.2 h7)

/-- **The rooted curve of a sequence of cuts.** -/
theorem loop_of_seq (S : Steps) (hq : q ∈ H) {g : HField} (hf : FineR s q (RR K s q g))
    {T : ℕ → ℝ≥0} (hT : ∀ n, T (n+1) ≤ T n) (hTl : Tendsto T atTop (𝓝 0)) {z : ℕ → ℂ} (hC : ∀ n, CutL K s q g (T n) (z n)) :
    ∃ A, Loop A ∧ SortedR K s A g ∧ ∀ n, A.singleBlock (cr K s q g (T n)).U ∧ A.inBlock (cr K s q g (T n)).U =
      (plainFill K ((cr K s q g (T n)).field K g)).map (cr K s q g (T n)).f := by
  set c : ℕ → OneCut := fun n => cr K s q g (T n)
  set B : ℕ → Curve := fun n => plainFill K ((c n).field K g)
  set r' : ℕ → Radial := fun n => RT K (z n) ((c n).field K g)
  set c' : ℕ → OneCut := fun n => ⟨(c (n+1)).v, r' (n+1), 1, T n - T (n+1)⟩
  have hch : ∀ n, (c n).v ∈ H ∧ Extended (c n).f half (c n).U ∧ (c n).f (pt (c n).v) = pt (c n).u ∧ (c n).U ⊆ half :=
    fun n => S.chart s q (RR K s q g) (T n) hq hf (hC n).sep
  have hco : ∀ n, Extended (c' n).f half (c' n).U ∧ (c' n).U ⊆ half ∧ (∀ x ∈ closure half, (c (n+1)).f ((c' n).f x) = (c n).f x) ∧
      (c n).U = (c (n+1)).f '' (c' n).U := fun n => by
    have hfi : Fine (c (n+1)).v (r' (n+1)) := by
      rw [show (c (n+1)).v = z (n+1) from (hC (n+1)).cen]; exact (hC (n+1)).fine
    exact S.compose s q (RR K s q g) (r' (n+1)) (T n) (T (n+1)) hq hf (hT n) (hC n).sep (hC (n+1)).sep hfi (hC (n+1)).res
  have hdom : ∀ n, (B (n+1)).singleBlock (c' n).U := fun n => by
    have h1 := (hC (n+1)).dom (T n - T (n+1))
    have h2 : c' n = ct K (z (n+1)) ((c (n+1)).field K g) (T n - T (n+1)) := by
      show (⟨(c (n+1)).v, _, _, _⟩ : OneCut) = _
      rw [show (c (n+1)).v = z (n+1) from (hC (n+1)).cen]; rfl
    rw [h2]; exact h1
  have hsm := S.small s q (RR K s q g) hq hf T hTl
  have hNest : Nest (fun n => (c n).f) (fun n => (c' n).f) (fun n => (c n).U) (fun n => (c' n).U) B := by
    refine ⟨fun n => (hch n).2.1, fun n => (hch n).2.2.2, fun n => (hco n).1, fun n => (hco n).2.1, fun n => (hco n).2.2.1,
      fun n => (hco n).2.2.2, fun n => (hC n).shape, fun n => (hC n).sparse, fun n => ⟨hdom n, ?_⟩,
      hsm.1, (hsm.2 fun n => (hC n).sep).1, (hsm.2 fun n => (hC n).sep).2⟩
    refine S.block _ _ _ _ (hC (n+1)).shape (hC (n+1)).sparse (hC n).shape (hC n).sparse (hco n).1 (hco n).2.1 (hdom n) ?_
    have h1 := ae_chart2 (crd_of (hco n).1 (hco n).2.1) (hC (n+1)).rule
    filter_upwards [h1, (hC n).rule, pairs_mem] with p h2 h3 ⟨h4, h5⟩
    rw [coord_comp (hco n).1 (hco n).2.1 (hco n).2.2.1 h4,
      coord_comp (hco n).1 (hco n).2.1 (hco n).2.2.1 h5] at h2
    exact h2.symm.trans h3
  obtain ⟨A, hA, hb⟩ := S.union _ _ _ _ _ hNest
  exact ⟨A, hA, sorted_of_blocks S hq hf hA.2.2.1 hTl hC hb, hb⟩

/-- Two rooted curves with the order of the rule agree. -/
theorem loop_unique {A A' : Curve} {g : HField} (hA : Loop A) (hS : SortedR K s A g) (hA' : Loop A') (hS' : SortedR K s A' g) : A = A' := by
  refine N36_2Fin.orderStep _ _ hA.2.2.1 hA'.2.2.1 hA.2.2.2 hA'.2.2.2 ?_
  filter_upwards [hS, hS'] with p h1 h2 using h1.trans h2.symm

/-- **The block of the rooted curve in the domain of `rootCut` is the plain filling.** -/
theorem nest_ae (S : Steps) (hK : narrow K) (hq : q ∈ H) (hε : ε ∈ Ioo 0 fullTurn) : ∀ᵐ g ∂JR K s, ∀ A, Loop A → SortedR K s A g →
    N49_1Fin.resolves (rootCut s K q ε g) K g A := by
  filter_upwards [cuts S hK hq, (S.time K s hK q hq).2, tcut_ae (s := s) S.h35 hK hq hε, cutL_ae S hK hq hε]
    with g hc ⟨_, hanti, hlim⟩ hF hC0 A hA hS
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.and (hlim.eventually (gt_mem_nhds (tcut_pos hε hF))))
  -- the cut in front of the cuts at small times
  let T : ℕ → ℝ≥0 := fun n => Nat.casesOn n (tcut K s q ε g) fun n => tl K s q (N+n) g
  let z : ℕ → ℂ := fun n => Nat.casesOn n (cen s ε) fun n => ul s (N+n)
  have hT : ∀ n, T (n+1) ≤ T n := fun n => by
    cases n with
    | zero => exact (hN _ (Nat.le_add_right _ _)).2.le
    | succ n => exact hanti (show N+n ≤ N+(n+1) by omega)
  have hTl : Tendsto T atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    refine (hlim.comp (tendsto_add_atTop_nat N)).congr fun n => ?_
    show tl K s q (n+N) g = tl K s q (N+n) g
    rw [Nat.add_comm]
  have hC : ∀ n, CutL K s q g (T n) (z n) := fun n => by
    cases n with
    | zero => exact hC0
    | succ n => exact (hN _ (Nat.le_add_right _ _)).1.toL
  obtain ⟨A', hA', hS', hb⟩ := loop_of_seq S hq hF.1 hT hTl hC
  obtain rfl := loop_unique hA hS hA' hS'
  have h := hF.1.cu hq hC0.sep
  exact ⟨hC0.sep, h.F_zero, h.F_pole, h.lift, h.extended, h.f_centre, (hb 0).1, (hb 0).2⟩

end IGBlueprint.Lib.N49_2Fin
