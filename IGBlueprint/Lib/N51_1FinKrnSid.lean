import IGBlueprint.Lib.N51_1FinKrnCut
import IGBlueprint.Lib.N51_1FinLst
import IGBlueprint.Lib.N34_5FinDskId

/-!
# Node 51.1, the step `SameStep`

`Tgt K w u g`: the facts on one target. `same_access`: two targets in one cell have the same cut (the order of the prefixes of one branch), the
same time after the change of the clock, the same side (the image of the extreme mark), and charts which differ by a real affine map.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N51_1Fin.Krn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin.Tre
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N49_3Fin (Run toH)
open IGBlueprint.Lib.N49_1Fin (Ur Old rho bet cz mm Ur_inj dom_maps toHalf_cz mm_strict)
open IGBlueprint.Lib.N49_1Fin.Cu (isOpen_H)
open IGBlueprint.Lib.N49_2Fin (Oth drvR FineR markR ix gq mov_aff)

/-- **Two targets in the cell of the first one have the same cut.** -/
theorem past_eq {c c' A A' : Curve} {u v : ℂ} (hu : Cut c A u) (hv : Cut c' A' v)
    (hs : c'.toSplit half (pt u) (pt v) = c.toSplit half (pt u) (pt v)) (h : pt v ∈ A.atPoint u) : A = A' := by
  have hav : Av (pt u) (pt v) A := (av_iff hv.hq (atPoint_sub h).2).2 ⟨hu.off, subset_closure (by
    have : A.atPoint v = A.atPoint u := (connectedComponentIn_eq h).symm
    rw [this]; exact hu.mem)⟩
  have h1 := split_prefix hs hu.pre hav
  by_contra hne
  obtain ⟨t, ht, e⟩ := h1
  obtain ⟨t', ht', e'⟩ := hv.pre
  rcases le_total t t' with h2 | h2
  · have h3 : A.StrictPrefix A' := ⟨by rw [← e, ← e']; exact StrongMarkov.prefix_part ht ht' h2, hne⟩
    have h4 := hv.yes A h3
    rw [show A.atPoint v = A.atPoint u from (connectedComponentIn_eq h).symm] at h4
    exact hu.no h4
  · have h3 : A'.StrictPrefix A := ⟨by rw [← e, ← e']; exact StrongMarkov.prefix_part ht' ht h2, fun h => hne h.symm⟩
    have h4 := hu.yes A' h3
    have h5 : pt v ∈ A'.atPoint u := atPoint_anti (N49_3Fin.trace_prefix h3.1) u h
    rw [show A'.atPoint u = A'.atPoint v from connectedComponentIn_eq h5] at h4
    exact hv.no h4

theorem tb_eq {K : ℝ} {w : Word} {q : ℂ} {g : HField} (hq : q ∈ H) :
    targetBranch K w (pt q) g = (radialTarget K w q g).path.map (diskToHalf q) := by
  have h0 : pt q ≠ pt 0 := fun e => by
    rw [OnePoint.coe_injective e] at hq; exact lt_irrefl (0:ℝ) hq
  unfold targetBranch
  rw [ite_eq_right h0, ite_eq_right (show pt q ≠ pole from OnePoint.coe_ne_infty _), ite_eq_left (show pt q ∈ half from ⟨q, hq, rfl⟩)]
  rfl

/-- The facts on one target. -/
structure Tgt (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Prop where
  hu : u ∈ H
  tame : Tame (radialTarget K w u g)
  run : Run (w.circular K u) (radialTarget K w u g)
  start : (radialTarget K w u g).W 0 = 2 * u.arg
  val : Fusion.valid (fusedAt K w g u)
  cut : Cut ((radialTarget K w u g).path.map (diskToHalf u)) (Fusion.past (fusedAt K w g u)) u

variable {K : ℝ} {w : Word} {u v : ℂ} {g : HField}

theorem Tgt.cell (h : Tgt K w u g) : Fusion.cell (fusedAt K w g u) = Ur u (radialTarget K w u g) (Fusion.time (fusedAt K w g u)) := by
  refine (cell_eq h.tame h.run.gen h.run.whole h.hu _).trans ?_
  unfold Ur; rw [image_image]; rfl

/-- The branch to `v` after the change of the target, at the cut. -/
theorem Tgt.link (h : Tgt K w u g) (h' : Tgt K w v g) (O : Oth u v (radialTarget K w u g) (radialTarget K w v g))
    (hp : Fusion.past (fusedAt K w g u) = Fusion.past (fusedAt K w g v)) (hm : pt v ∈ Fusion.cell (fusedAt K w g u)) :
    Fusion.cell (fusedAt K w g u) = Fusion.cell (fusedAt K w g v) ∧ ∃ y,
      Old (radialTarget K w u g).W (Fusion.time (fusedAt K w g u)) (cz u v) y ∧
      (rho (radialTarget K w u g).W (Fusion.time (fusedAt K w g u)) y (Fusion.time (fusedAt K w g u))).toNNReal = Fusion.time (fusedAt K w g v) := by
  have e1 : Fusion.cell (fusedAt K w g u) = Fusion.cell (fusedAt K w g v) := by
    refine (connectedComponentIn_eq hm).trans ?_
    show (Fusion.past (fusedAt K w g u)).atPoint v = (Fusion.past (fusedAt K w g v)).atPoint v
    rw [hp]
  refine ⟨e1, ?_⟩
  set r := radialTarget K w u g
  set r' := radialTarget K w v g
  set T := Fusion.time (fusedAt K w g u)
  have h1 : cz u v ∈ r.dom T := by
    rw [h.cell] at hm
    unfold Ur at hm
    rw [image_image, ← toHalf_cz h.hu h'.hu] at hm
    exact (N49_1Fin.isEmb h.hu).injective.mem_set_image.1 hm
  obtain ⟨y, hy⟩ := h1
  have h2 : Old r.W T (cz u v) y := ⟨h.run.gen.cont, hy⟩
  refine ⟨y, h2, ?_⟩
  have h3 := (drvR h.hu h'.run.whole h'.hu O h.start h'.start h2 le_rfl).1
  rw [← h.cell, e1, h'.cell] at h3
  exact (dom_maps h'.run.gen.cont h'.run.gen.cont (Ur_inj h'.hu h3)).1

/-- **The sides agree.** -/
theorem Tgt.side (h : Tgt K w u g) (h' : Tgt K w v g) (O : Oth u v (radialTarget K w u g) (radialTarget K w v g)) {y : ℝ → ℂ}
    (hy : Old (radialTarget K w u g).W (Fusion.time (fusedAt K w g u)) (cz u v) y)
    (ht : (rho (radialTarget K w u g).W (Fusion.time (fusedAt K w g u)) y (Fusion.time (fusedAt K w g u))).toNNReal = Fusion.time (fusedAt K w g v)) :
    Fusion.side (fusedAt K w g u) = Fusion.side (fusedAt K w g v) := by
  have key : ∀ {q : ℂ}, Tgt K w q g → ∃ P : Angle, FineR .right q ⟨(radialTarget K w q g).W, fun _ => P, (radialTarget K w q g).life⟩ ∧
      ((radialTarget K w q g).fullFusion (w.circular K q) (Fusion.time (fusedAt K w g q)) ↔
        P (Fusion.time (fusedAt K w g q)) = (radialTarget K w q g).W (Fusion.time (fusedAt K w g q))) := by
    intro q hq
    obtain ⟨i, j, oi, -, hM, -⟩ := hq.run.marks
    refine ⟨(radialTarget K w q g).V i.val, ⟨hq.run.whole.life, hq.run.whole.valid, hq.run.gen.cont, fun _ => hM.contP, hq.start,
      fun t => ⟨sub_nonneg.2 (hM.low t), by have := hM.le t; have := hM.high t; show (radialTarget K w q g).V i.val t - _ ≤ _; linarith⟩, hM.ncP,
      fun t => ?_, hq.run.whole.lim⟩, ?_⟩
    · refine (hM.eqP t).trans ?_
      rw [hM.startP, hq.start]
      show _ = 2 * q.arg + 0 + _
      rw [add_zero]; rfl
    · have hg : ∀ t, (radialTarget K w q g).gap (w.circular K q) i t = (radialTarget K w q g).V i.val t - (radialTarget K w q g).W t :=
        fun t => by unfold Radial.gap; rw [oi, add_zero]
      constructor
      · intro h1; have := h1 i; rw [hg] at this; linarith
      · intro h1
        refine (hq.val.2.1.1 : (radialTarget K w q g).allFused (w.circular K q) _).resolve_right fun h2 => ?_
        have : (radialTarget K w q g).gap (w.circular K q) i (Fusion.time (fusedAt K w g q)) = fullTurn := h2 i
        rw [hg, h1, sub_self] at this
        unfold fullTurn at this
        linarith [Real.pi_pos]
  obtain ⟨P, F, e⟩ := key h
  obtain ⟨P', F', e'⟩ := key h'
  have hw' : Whole ⟨(radialTarget K w v g).W, fun _ => P', (radialTarget K w v g).life⟩ :=
    ⟨h'.run.whole.life, h'.run.whole.valid, h'.run.whole.lim, h'.run.whole.cont⟩
  have m1 := markR (s := .right) (r := ⟨(radialTarget K w u g).W, fun _ => P, (radialTarget K w u g).life⟩) h.hu hw' h'.hu O F F' hy le_rfl
  have m2 := (drvR h.hu h'.run.whole h'.hu O h.start h'.start hy le_rfl).2.2
  rw [ht] at m1 m2
  have e3 : (radialTarget K w u g).fullFusion (w.circular K u) (Fusion.time (fusedAt K w g u)) ↔
      (radialTarget K w v g).fullFusion (w.circular K v) (Fusion.time (fusedAt K w g v)) := by
    rw [e, e']
    replace m1 : P' (Fusion.time (fusedAt K w g v)) = _ := m1
    rw [m1, m2]
    exact (mm_strict (hy.y_lt ⟨NNReal.coe_nonneg _, le_rfl⟩) _).injective.eq_iff.symm
  show (if (radialTarget K w u g).fullFusion (w.circular K u) (Fusion.time (fusedAt K w g u)) then Side.right else Side.left) =
    if (radialTarget K w v g).fullFusion (w.circular K v) (Fusion.time (fusedAt K w g v)) then Side.right else Side.left
  by_cases h1 : (radialTarget K w u g).fullFusion (w.circular K u) (Fusion.time (fusedAt K w g u))
  · rw [ite_eq_left h1, ite_eq_left (e3.1 h1)]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (e3.2 h2)]

/-- **Two targets in one cell.** -/
theorem same_access (h : Tgt K w u g) (h' : Tgt K w v g) (O : Oth u v (radialTarget K w u g) (radialTarget K w v g))
    (hp : Fusion.past (fusedAt K w g u) = Fusion.past (fusedAt K w g v)) (hm : pt v ∈ Fusion.cell (fusedAt K w g u)) :
    Fusion.sameAccess (fusedAt K w g u) (fusedAt K w g v) := by
  obtain ⟨e1, y, hy, ht⟩ := h.link h' O hp hm
  have c1 := fused_ck (d := fusedAt K w g u) h.hu h.run (Fusion.time (fusedAt K w g u))
  have c2 := fused_ck (d := fusedAt K w g v) h'.hu h'.run (Fusion.time (fusedAt K w g v))
  obtain ⟨a, b, ha, hab⟩ := same_cut h.run.whole h.hu h'.run.whole h'.hu O h.start h'.start hy c1 (ht ▸ c2)
  rw [ht] at hab
  have hM := mov_aff b ha
  refine ⟨e1, hp, h.side h' O hy ht, a, b, ha, ?_, ?_⟩
  · have e2 : EqOn (Fusion.chart (fusedAt K w g u)) (Fusion.chart (fusedAt K w g v) ∘ (translate b ∘ dilation a)) half := by
      rintro _ ⟨z, hz, rfl⟩
      refine (c1.K_pt hz).trans ?_
      show _ = Fusion.chart (fusedAt K w g v) ((translate b ∘ dilation a) (pt z))
      rw [hM.eq z hz, show kk (fusedAt K w g u).u (Fusion.r (fusedAt K w g u)).W (Fusion.time (fusedAt K w g u)) z = _ from (hab z hz).2.1]
      exact (c2.K_pt (hab z hz).1).symm
    refine e2.of_subset_closure c1.K_cont (ContinuousOn.comp c2.K_cont hM.cont.continuousOn fun x hx => ?_) subset_closure subset_rfl
    rw [← hM.clos]; exact mem_image_of_mem _ hx
  · have e3 : EqOn (localCoord (translate b ∘ dilation a)) (fun z : ℂ => (a:ℂ) * z + b) H := fun z hz => by
      exact congrArg value (hM.eq z hz)
    have ha0 : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    have d1 : DifferentiableOn ℂ (fun z : ℂ => (a:ℂ) * z + b) H :=
      (((differentiable_const _).mul differentiable_id).add (differentiable_const _)).differentiableOn
    have d2 : InjOn (fun z : ℂ => (a:ℂ) * z + b) H := fun z _ w _ e => mul_left_cancel₀ ha0 (add_right_cancel e)
    have d3 : MapsTo (fun z : ℂ => (a:ℂ) * z + b) H H := fun z hz => (hab z hz).1
    rw [show pullAdd hWin (localCoord (translate b ∘ dilation a)) 0 (Fusion.unsigned (fusedAt K w g v)) =
        pullAdd hWin (fun z : ℂ => (a:ℂ) * z + b) 0 (Fusion.unsigned (fusedAt K w g v)) from
        N14_1.pullAdd_congrOn (U := hWin) (V := hWin) e3 (fun _ _ => rfl) _,
      uns_eq (d := fusedAt K w g u) c1, uns_eq (d := fusedAt K w g v) c2, N34_5FinDsk.pull_neg (U := hWin) (V := hWin) (b := 0) d1 d2 d3 continuousOn_const]
    congr 1
    have e := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) c2.k_diff c2.k_inj (fun z hz => c2.k_mem hz)
      (a := fun z => -chi K * tt (radialTarget K w v g).W (Fusion.time (fusedAt K w g v)) z) (continuousOn_const.mul (tt_cont c2))
      (g := fun z : ℂ => (a:ℂ) * z + b) (b := fun _ => -0) d1 d2 d3 continuousOn_const g
    refine Eq.trans ?_ e.symm
    exact N14_1.pullAdd_congrOn (U := hWin) (V := hWin) (fun z hz => (hab z hz).2.1)
      (fun z hz => by show _ = _ * _ + -0; rw [neg_zero, add_zero, ← (hab z hz).2.2]; rfl) g

/-! ### Almost every field -/

theorem start_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (radialTarget K w u g).W 0 = 2 * u.arg := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls (N35_3.circular35 K w hK.1 hw u hu).1
  obtain ⟨ε', M, hC⟩ := ctx hK hw hu
  have h1 := N35_2Fin.ae_good (μ := 0 / Real.sqrt K) hK0 hε hcl
  have h2 := N24_2Fin.ae_pair hC.data.fst (h1.mono fun r h => congrArg CircleWord.w h.2)
  obtain ⟨hm, hL⟩ := pr_law h35 hK hw hu
  rw [← hL] at h2
  filter_upwards [ae_of_ae_map hm h2] with g hg
  refine hg.trans ?_
  show 2 * (u - ((0:ℝ) : ℂ)).arg = _
  rw [Complex.ofReal_zero, sub_zero]

theorem tgt_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, Tgt K w u g := by
  obtain ⟨ε', M, hC⟩ := ctx hK hw hu
  obtain ⟨hm, hL⟩ := pr_law h35 hK hw hu
  have h1 := hC.pair
  rw [← hL] at h1
  filter_upwards [cut_ae h35 hK hw hu, start_ae h35 hK hw hu, ae_of_ae_map hm h1] with g a1 a2 a3
  exact ⟨hu, a3.1, a1.1, a2, a1.2.1, tb_eq hu ▸ a1.2.2⟩

/-- **The step `SameStep`.** -/
theorem _root_.IGBlueprint.Lib.N51_1Fin.sameStep : SameStep := by
  intro h35 K w hK hw u hu v hv
  by_cases huv : u = v
  · subst huv
    filter_upwards [tgt_ae h35 hK hw hu] with g h hm
    exact same_access h h N49_2Fin.oth_self rfl hm
  filter_upwards [tgt_ae h35 hK hw hu, tgt_ae h35 hK hw hv,
    split_ae h35 hK hw (pt_closure hu) (pt_closure hv) fun e => huv (OnePoint.coe_injective e)] with g h h' hs hm
  rw [tb_eq hu, tb_eq hv] at hs
  exact same_access h h' (N49_2Fin.oth_of_split h.run.whole hu h'.run.whole hv hs) (past_eq h.cut h'.cut hs.symm hm) hm

end IGBlueprint.Lib.N51_1Fin.Krn
