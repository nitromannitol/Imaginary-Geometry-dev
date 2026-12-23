import IGBlueprint.Lib.N25_6FinCmp
import IGBlueprint.Lib.N24_1Fin

/-!
# Node 25.6: the exterior of the plane ray seen from a stop of the exit law

Let `κ y` be the conditional law of the triple (plane ray, plane field, proper field) given the
record `y` of a stop of the exit law. Then for almost every `y` the reading of the plane pair in the
chart of the trace at the stop has under `κ y` the null sets of the disk kernel at the recorded word
(`Setup.ae_compare`). The stop is cut into the pieces of node 22.1; on a piece it is a stop of the
plane ray, where the restart property of the entrance law applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N21_3Fin (r_pos)
open IGBlueprint.Lib.N21_2Fin (GivenL givenL_of_given)

/-! ### The code of a chart reading -/

instance punctured_fact : Fact (points punctured).Nonempty := ⟨N24_1Fin.punctured_nonempty⟩

abbrev Rdg (r : ℝ) := Radial × ModField punctured r

def cc {r : ℝ} (x : Rdg r) : RadialCode × Fld punctured := (encodeRadial x.1, x.2.rep)
def cd (r : ℝ) (c : RadialCode × Fld punctured) : Rdg r := (decodeRadial c.1, reduceField r c.2)

theorem measurable_cc {r : ℝ} (hr : 0 < r) : Measurable (cc (r := r)) :=
  (measurable_encodeRadial.comp measurable_fst).prodMk
    ((N21_2Fin.measurable_rep (V := punctured) hr).comp measurable_snd)

theorem measurable_cd (r : ℝ) : Measurable (cd r) :=
  (measurable_decodeRadial.comp measurable_fst).prodMk
    ((N21_2Fin.measurable_reduce r).comp measurable_snd)

theorem cd_cc {r : ℝ} (hr : 0 < r) {x : Rdg r} (h : x.1 ∈ Cset) : cd r (cc x) = x :=
  Prod.ext (decodeRadial_encode h) (N21_2Fin.reduce_rep hr _)

theorem cset_inward {a : PlaneRay} (h : a ∈ Good) (s : ℝ) : a.inward s ∈ Cset := by
  have hU : Continuous fun t : ℝ≥0 => a.U (s + (t : ℝ)) :=
    h.1.comp (continuous_const.add NNReal.continuous_coe)
  have hX : Continuous fun t : ℝ≥0 => a.X (s + (t : ℝ)) :=
    h.2.2.comp (continuous_const.add NNReal.continuous_coe)
  have hW : Continuous (a.inward s).W := continuous_const.sub (hU.sub continuous_const)
  refine ⟨hW, fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi
    exact hW.sub hX
  · simp only [PlaneRay.inward, ite_eq_right hi]
    exact continuous_const

/-- the reading of a plane pair in the chart of the trace -/
def rdg (p : Seed) (s : ℝ) (x : PlanePair p) : Rdg p.r := (x.1.inward s, x.1.rechart p s x.2)

variable {p : Seed} {ν : Measure (PlanePair p)} {m : ℂ → ℝ} {V O U : Window} {T : ℝ}
  {M₀ : PlanePair p → PlaneField}

section Record

variable (S : Setup p ν m V O U T M₀) {τ : PlaneRay → ℝ} (hτ : exitStop V S.law τ)
  {κ : Kernel (ℝ × PlaneRay) (PlanePair p × Fld U)} [IsMarkovKernel κ]
  (hκ : GivenL S.Q (fun x => rcd τ (ray V T M₀ x)) id κ)
include S hτ hκ

/-- **The conditional law sits on its record.** -/
theorem ae_record : ∀ᵐ y ∂S.Q.map fun x => rcd τ (ray V T M₀ x),
    y.2 ∈ Good ∧ ∀ᵐ x ∂κ y, rcd τ (ray V T M₀ x) = y := by
  have := S.prob
  have hY := S.aem_rcd hτ
  have hg : ∀ᵐ x ∂S.Q, (rcd τ (ray V T M₀ x)).2 ∈ Good :=
    S.ae_adm_ray.mono fun x hx => good_absolute hx.good _
  have hg' : ∀ᵐ y ∂S.Q.map fun x => rcd τ (ray V T M₀ x), y.2 ∈ Good :=
    (ae_map_iff hY (measurable_snd measurableSet_good)).2 hg
  let c : ℝ × PlaneRay → ℝ × RayPath := fun y => (y.1, rayCode y.2)
  have hc : Measurable c := measurable_fst.prodMk (measurable_rayCode.comp measurable_snd)
  let E : Set ((ℝ × PlaneRay) × (PlanePair p × Fld U)) := {z | c z.1 = c (hY.mk _ z.2)}
  have hE : MeasurableSet E := measurableSet_eq_fun (hc.comp measurable_fst)
    (hc.comp (hY.measurable_mk.comp measurable_snd))
  have h1 := fibre hκ hE (hY.ae_eq_mk.mono fun x hx => by
    show c (rcd τ (ray V T M₀ x)) = c _
    exact congrArg c hx)
  filter_upwards [hg', h1, fibre' hκ hY.ae_eq_mk, fibre' hκ hg] with y h2 h3 h4 h5
  refine ⟨h2, ?_⟩
  filter_upwards [h3, h4, h5] with x h6 h7 h8
  have h9 : c y = c (rcd τ (ray V T M₀ x)) := (show c y = c _ from h6).trans (congrArg c h7.symm)
  have h11 : y.1 = (rcd τ (ray V T M₀ x)).1 := congrArg (fun z : ℝ × RayPath => z.1) h9
  refine (Prod.ext h11 ?_).symm
  have h10 := congrArg (fun z : ℝ × RayPath => rayDecode z.2) h9
  exact (rayDecode_rayCode h2).symm.trans (h10.trans (rayDecode_rayCode h8))

end Record

section Compare

variable (S : Setup p ν m V O U T M₀) {τ : PlaneRay → ℝ} (hτ : exitStop V S.law τ)
include S hτ

/-- **One piece.** -/
theorem compare_piece {L : CircleWord → Measure DiskPair}
    (hL : ∀ σ : PlaneRay → ℝ, RecordStop (ν.map Prod.fst) PlaneRay.past σ →
      Given ν (fun x => x.1.record p.ρ (σ x.1)) (fun x => rdg p (σ x.1) x)
        (fun z => (L z.2.2).map (diskReduction p.r)))
    {κ : Kernel (ℝ × PlaneRay) (PlanePair p × Fld U)} [IsMarkovKernel κ]
    (hκ : GivenL S.Q (fun x => rcd τ (ray V T M₀ x)) id κ) (n : ℕ) (k : ℤ) :
    ∃ G : PlanePair p → Rdg p.r, Measurable G ∧
      (∀ᵐ x ∂S.Q, lab (rcd τ (ray V T M₀ x)) = (n, k) →
        G x.1 = rdg p (rcd τ (ray V T M₀ x)).1 x.1) ∧
      ∀ᵐ y ∂S.Q.map fun x => rcd τ (ray V T M₀ x), lab y = (n, k) →
        Equivalent ((κ y).map fun x => G x.1) ((L (dec p y).2.2).map (diskReduction p.r)) := by
  have := S.prob
  have := S.hJ.1
  have hr := r_pos S.hp
  have hPp : IsProbabilityMeasure (ν.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 this
  set s : ℝ := -(n : ℝ)
  set σ := pull V k s τ
  set A : Set (ℝ × PlaneRay) := {y | lab y = (n, k)}
  have hA : MeasurableSet A := measurable_lab (measurableSet_singleton (n, k))
  have hσ : RecordStop (ν.map Prod.fst) PlaneRay.past σ :=
    stop_lift (S.ae_leaves hτ) S.transfer hτ.1 k s
  have hσT : ∀ᵐ x ∂ν, σ x.1 ≤ T := by
    filter_upwards [S.hleave] with x h2 using (min_le_left _ _).trans h2.2
  obtain ⟨M₁, n₁, h₁⟩ := exists_stopData S.hJ hσ
  obtain ⟨M, h⟩ := relift S.hp S.hJ h₁ s hσT k
  have hle := S.ae_le_exit hτ
  have hlvl := S.lvl_eq h hσT
  have hY := S.aem_rcd hτ
  -- the reading and its kernel on the plane
  have hG := hL σ hσ
  have hGm : AEMeasurable (fun x : PlanePair p => rdg p (σ x.1) x) ν := hG.2.1
  have : Nonempty (Rdg p.r) := ⟨(default, default)⟩
  obtain ⟨Λ₀, hΛ, hΛe⟩ := N1_1.exists_markov_version hG.2.2.1 hG.2.2.2.1
  have g0 : GivenL ν (hist σ) (fun x : PlanePair p => rdg p (σ x.1) x) Λ₀ :=
    givenL_of_given hG ((ae_of_ae_map hG.1 hΛe).mono fun x hx => hx.symm)
  obtain ⟨g', hg', hgg⟩ := read_lift (ae_good_fst S.hJ) hσ.1 s k
  let Pr : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord → ℝ × PlaneRay := fun z => (z.1, g' (z.1, z.2.1))
  have hPr : Measurable Pr := measurable_fst.prodMk
    (hg'.comp (measurable_fst.prodMk measurable_snd.fst))
  have hPe : ∀ᵐ x ∂ν, Pr (hist σ x) = prd V k s τ x.1 := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hgg] with x hx
    exact Prod.ext rfl hx.symm
  have hdec : ∀ᵐ x ∂ν, dec p (prd V k s τ x.1) = hist σ x := by
    filter_upwards [S.ae_good_plane] with x hx
    exact dec_eq p hx _ _
  let Λ : Kernel (ℝ × PlaneRay) (Rdg p.r) := Λ₀.comap (dec p) (measurable_dec p)
  have g1 : GivenL ν (fun x : PlanePair p => prd V k s τ x.1) (hGm.mk _) Λ := by
    refine (g0.coarsen (K' := Λ) hPr ?_).congr hPe hGm.ae_eq_mk
    filter_upwards [hPe, hdec] with x h1 h2
    show Λ₀ (hist σ x) = Λ₀ (dec p (Pr (hist σ x)))
    rw [h1, h2]
  have hcc := measurable_cc hr
  have hGk : Measurable fun x : PlanePair p × Fld U => cc (hGm.mk _ x.1) :=
    hcc.comp (hGm.measurable_mk.comp measurable_fst)
  let ΛC : Kernel (ℝ × PlaneRay) (RadialCode × Fld punctured) := Λ.map cc
  let κC : Kernel (ℝ × PlaneRay) (RadialCode × Fld punctured) := κ.map fun x => cc (hGm.mk _ x.1)
  have hΛC : IsMarkovKernel ΛC := Kernel.IsMarkovKernel.map Λ hcc
  have hκC : IsMarkovKernel κC := Kernel.IsMarkovKernel.map κ hGk
  have g2 : GivenL ν (fun x : PlanePair p => prd V k s τ x.1) (fun x => cc (hGm.mk _ x)) ΛC :=
    g1.output (T := fun z => cc z.2) (hcc.comp measurable_snd)
      (ae_of_all _ fun x => (Kernel.map_apply _ hcc _).symm)
  have g3 : GivenL S.Q (fun x => rcd τ (ray V T M₀ x)) (fun x => cc (hGm.mk _ x.1)) κC :=
    hκ.output (T := fun z => cc (hGm.mk _ z.2.1)) (hGk.comp measurable_snd)
      (ae_of_all _ fun x => (Kernel.map_apply _ hGk _).symm)
  have e2 := g2.map_eq
  have e3 := g3.map_eq
  have hY' := g2.mF
  have : IsFiniteMeasure (S.Q.map fun x => rcd τ (ray V T M₀ x)) := inferInstance
  have : IsFiniteMeasure (ν.map fun x : PlanePair p => prd V k s τ x.1) := inferInstance
  -- the two joint laws have the same null sets on the piece
  have key := ae_equiv (μ := S.Q.map fun x => rcd τ (ray V T M₀ x))
    (μ' := ν.map fun x : PlanePair p => prd V k s τ x.1) (κ := κC) (κ' := ΛC) hA fun D hD => by
      have hD' : MeasurableSet (D ∩ A ×ˢ univ) := hD.inter (hA.prod MeasurableSet.univ)
      rw [← e2, ← e3, Measure.map_apply_of_aemeasurable (g3.mF.prodMk g3.mG) hD',
        Measure.map_apply_of_aemeasurable (g2.mF.prodMk g2.mG) hD']
      constructor
      · intro h0
        have h1 := measure_eq_zero_iff_ae_notMem.1 h0
        have h2 : ∀ᵐ x ∂ν, (prd V k s τ x.1, cc (hGm.mk _ x)) ∉ D ∩ A ×ˢ univ := by
          refine sel_null S h (q := fun x => (prd V k s τ x.1, cc (hGm.mk _ x)) ∉ D ∩ A ×ˢ univ) ?_
          filter_upwards [h1, hle, hlvl] with x h3 h4 h5 h6 h7
          have h9 : lvl T M₀ x = k - turn (x.1.1.U (min s (σ x.1.1))) := by omega
          have h10 : prd V k s τ x.1.1 = rcd τ (ray V T M₀ x) := prd_bwd h4 h9 h7.2.1
          rw [h10] at h7
          exact h3 h7
        exact measure_eq_zero_iff_ae_notMem.2 h2
      · intro h0
        have h1 := S.ae_of_plane (measure_eq_zero_iff_ae_notMem.1 h0)
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [h1, hle] with x h3 h4 h5
        have h10 : prd V k s τ x.1.1 = rcd τ (ray V T M₀ x) := prd_fwd h4 h5.2.1
        refine h3 ?_
        show (prd V k s τ x.1.1, cc (hGm.mk _ x.1)) ∈ D ∩ A ×ˢ univ
        rw [h10]; exact h5
  -- the kernel is the disk kernel
  have hΛd : ∀ᵐ y ∂ν.map fun x : PlanePair p => prd V k s τ x.1,
      Λ y = (L (dec p y).2.2).map (diskReduction p.r) := by
    have h1 : ∀ᵐ x ∂ν, Λ (prd V k s τ x.1) = (L (dec p (prd V k s τ x.1)).2.2).map (diskReduction p.r) := by
      filter_upwards [ae_of_ae_map hG.1 hΛe, hdec] with x h2 h3
      show Λ₀ (dec p _) = _
      rw [h3]; exact h2
    have h2 : ∀ᵐ x ∂ν, Pr (hist σ x) = prd V k s τ x.1 := hPe
    have h3 : (ν.map (hist σ)).map (dec p ∘ Pr) = ν.map (hist σ) := by
      rw [AEMeasurable.map_map_of_aemeasurable ((measurable_dec p).comp hPr).aemeasurable g0.mF]
      refine Measure.map_congr ?_
      filter_upwards [hPe, hdec] with x h1 h2
      show dec p (Pr (hist σ x)) = hist σ x
      rw [h1, h2]
    have h4 : ν.map (hist σ) = (ν.map fun x : PlanePair p => prd V k s τ x.1).map (dec p) := by
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_dec p).aemeasurable hY']
      exact Measure.map_congr (hdec.mono fun x hx => hx.symm)
    have h5 : ∀ᵐ z ∂(ν.map fun x : PlanePair p => prd V k s τ x.1).map (dec p),
        Λ₀ z = (L z.2.2).map (diskReduction p.r) := h4 ▸ hΛe
    exact ae_of_ae_map (measurable_dec p).aemeasurable h5
  -- both kernels sit on continuous paths
  have hC : MeasurableSet {x : Rdg p.r | x.1 ∈ Cset} := measurable_fst measurableSet_Cset
  have hC1 : ∀ᵐ x ∂ν, (hGm.mk _ x).1 ∈ Cset := by
    filter_upwards [hGm.ae_eq_mk, S.ae_good_plane] with x h1 h2
    rw [← h1]; exact cset_inward h2 _
  have hC2 : ∀ᵐ y ∂ν.map fun x : PlanePair p => prd V k s τ x.1, ∀ᵐ x ∂Λ y, x.1 ∈ Cset := by
    have h1 : ∀ᵐ z ∂ν.map fun x : PlanePair p => (prd V k s τ x.1, hGm.mk _ x), z.2.1 ∈ Cset :=
      (ae_map_iff (g1.mF.prodMk g1.mG) (measurable_snd hC)).2 hC1
    rw [g1.map_eq] at h1
    exact Measure.ae_ae_of_ae_compProd h1
  have hC3 := fibre' hκ (S.ae_of_plane hC1)
  refine ⟨hGm.mk _, hGm.measurable_mk, ?_, ?_⟩
  · filter_upwards [hle, S.ae_of_plane hGm.ae_eq_mk] with x h1 h2 h3
    obtain ⟨-, -, h6, -⟩ := piece_fwd h1 h3
    rw [← h2]
    show rdg p (σ x.1.1) x.1 = _
    rw [show σ x.1.1 = _ from h6]
    rfl
  · have hac := (ae_restrict_iff' hA).1 (key.1.ae_le (ae_restrict_of_ae (hΛd.and hC2)))
    filter_upwards [key.2, hac, hC3] with y h1 h2 h3 h4
    obtain ⟨h5, h6⟩ := h2 h4
    rw [← h5]
    have hGf : Measurable fun x : PlanePair p × Fld U => hGm.mk _ x.1 :=
      hGm.measurable_mk.comp measurable_fst
    refine equivalent_of_code hcc (measurable_cd p.r)
      (((ae_map_iff hGf.aemeasurable hC).2 h3).mono fun x hx => cd_cc hr hx)
      (h6.mono fun x hx => cd_cc hr hx) ?_
    · have h7 := h1 h4
      rw [show κC y = _ from Kernel.map_apply _ hGk _, show ΛC y = _ from Kernel.map_apply _ hcc _]
        at h7
      rwa [Measure.map_map hcc hGf]

end Compare

end IGBlueprint.Lib.N25_6Fin
