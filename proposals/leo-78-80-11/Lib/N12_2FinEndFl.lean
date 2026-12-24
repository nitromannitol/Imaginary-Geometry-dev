import IGBlueprint.Lib.N12_2FinEndCl

/-!
# Node 12.2: symmetry near the ends

`flipTV`: the step `FlipTV`. Given the middle at time `0`, the later and the earlier outputs are independent, and their laws have the same
trivial tail; so the pair and the exchanged pair are close on the sets which see the ends only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (CL cl_of_map_eq)
open IGBlueprint.Lib.N12_1Fin (Flt Rel TT two rel_two tw twO flt_twO)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-- The paths from the middle at time `0`, the later outputs and the earlier outputs. -/
def gluB (x : Curve) (f b : ℕ → Output) : Tr
  | Int.ofNat 0 => (x, (f 0).1)
  | Int.ofNat (n + 1) => ((f n).2, (f (n + 1)).1)
  | Int.negSucc n => ((b n).2, (b n).1)

theorem gluB_trk (X : Chain) : gluB (X.old 0) (fu k p 0 X) (ba k p 0 X) = trk k p X := by
  funext j
  match j with
  | Int.ofNat 0 =>
    show (X.old 0, (X (0 + ((0 : ℕ) : ℤ))).walks p k) = (X.old 0, (X 0).walks p k)
    simp
  | Int.ofNat (n + 1) =>
    show (X.old (0 + (n : ℤ) + 1), (X (0 + ((n + 1 : ℕ) : ℤ))).walks p k) = (X.old ((n + 1 : ℕ) : ℤ), (X ((n + 1 : ℕ) : ℤ)).walks p k)
    rw [show (0 : ℤ) + n + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zero_add]
  | Int.negSucc n =>
    show (X.old (0 - 1 - (n : ℤ)), (X (0 - 1 - (n : ℤ))).walks p k) = (X.old (Int.negSucc n), (X (Int.negSucc n)).walks p k)
    rw [show (0 : ℤ) - 1 - n = Int.negSucc n by rw [Int.negSucc_eq]; ring]

theorem gluB_back (X : Chain) : gluB (X.old 1) (ba k p 1 X) (fu k p 1 X) = (trk k p X).back := by
  funext j
  match j with
  | Int.ofNat 0 =>
    show (X.old 1, (X (1 - 1 - ((0 : ℕ) : ℤ))).walks p k) = (X.old (1 - 0), (X (-0)).walks p k)
    simp
  | Int.ofNat (n + 1) =>
    show (X.old (1 - 1 - (n : ℤ)), (X (1 - 1 - ((n + 1 : ℕ) : ℤ))).walks p k) = (X.old (1 - ((n + 1 : ℕ) : ℤ)), (X (-((n + 1 : ℕ) : ℤ))).walks p k)
    rw [show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = 1 - 1 - n by push_cast; ring, show -((n + 1 : ℕ) : ℤ) = 1 - 1 - ((n + 1 : ℕ) : ℤ) by push_cast; ring]
  | Int.negSucc n =>
    show (X.old (1 + (n : ℤ) + 1), (X (1 + (n : ℤ))).walks p k) = (X.old (1 - Int.negSucc n), (X (-Int.negSucc n)).walks p k)
    rw [show (1 : ℤ) - Int.negSucc n = 1 + n + 1 by rw [Int.negSucc_eq]; ring, show -Int.negSucc n = 1 + (n : ℤ) by rw [Int.negSucc_eq]; ring]

theorem meas_gluB : Measurable fun q : Curve × ((ℕ → Output) × (ℕ → Output)) => gluB q.1 q.2.1 q.2.2 := by
  refine measurable_pi_iff.2 fun j => ?_
  have m1 : ∀ n : ℕ, Measurable fun q : Curve × ((ℕ → Output) × (ℕ → Output)) => q.2.1 n := fun n =>
    (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
  have m2 : ∀ n : ℕ, Measurable fun q : Curve × ((ℕ → Output) × (ℕ → Output)) => q.2.2 n := fun n =>
    (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)
  match j with
  | Int.ofNat 0 => exact measurable_fst.prodMk (measurable_fst.comp (m1 0))
  | Int.ofNat (n + 1) => exact (measurable_snd.comp (m1 n)).prodMk (measurable_fst.comp (m1 (n + 1)))
  | Int.negSucc n => exact (measurable_snd.comp (m2 n)).prodMk (measurable_fst.comp (m2 n))

theorem gluB_fine {x : Curve} {f b : ℕ → Output} (hx : Middle x) (hf : f ∈ FineF) (hb : b ∈ FineF) : Fine (gluB x f b) := by
  intro j
  match j with
  | Int.ofNat 0 => exact ⟨(hf 0).1, hx⟩
  | Int.ofNat (n + 1) => exact ⟨(hf (n + 1)).1, (hf n).2⟩
  | Int.negSucc n => exact hb n

theorem gluB_mat {x : Curve} {f b f' b' : ℕ → Output} {M : ℕ} {H : ℝ} (hf : ∀ i ≤ M, MatO H (f i) (f' i)) (hb : ∀ i ≤ M, MatO H (b i) (b' i)) :
    MatT M H (gluB x f b) (gluB x f' b') := by
  intro j hj
  match j with
  | Int.ofNat 0 => exact ⟨(hf 0 (Nat.zero_le _)).1, mat_refl H x⟩
  | Int.ofNat (n + 1) =>
    have h3 : ((n + 1 : ℕ) : ℤ) ≤ M := (le_abs_self _).trans hj
    have h4 : n + 1 ≤ M := by exact_mod_cast h3
    exact ⟨(hf (n + 1) h4).1, (hf n (by omega)).2⟩
  | Int.negSucc n =>
    have h3 : -Int.negSucc n ≤ (M : ℤ) := (neg_le_abs _).trans hj
    have h4 : n ≤ M := by rw [Int.negSucc_eq] at h3; omega
    exact hb n h4

/-- Two independent outputs. -/
theorem prod_cl {Ω X C D : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace C] [MeasurableSpace D] {P : Measure Ω}
    {F : Ω → X} {G : Ω → C} {H : Ω → D} {κ : Kernel X C} {η : Kernel X D} [IsMarkovKernel κ] [IsMarkovKernel η] (h1 : CL P F G κ)
    (h2 : CL P (fun ω => (F ω, G ω)) H (η.comap Prod.fst measurable_fst)) :
    CL P F (fun ω => (G ω, H ω)) (κ ×ₖ η) ∧ CL P F (fun ω => (H ω, G ω)) (η ×ₖ κ) := by
  have h3 := cl_pair h1 h2
  have e : ∀ x, (κ ⊗ₖ η.comap (Prod.fst : X × C → X) measurable_fst) x = (κ ×ₖ η) x := fun x => by
    rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.prod_apply, ← Measure.compProd_const]; rfl
  refine ⟨h3.coarsen (g := id) measurable_id (.of_forall fun ω => e _), ?_⟩
  refine h3.output (T := fun q => q.2.swap) (measurable_swap.comp measurable_snd) (.of_forall fun ω => ?_)
  rw [e, Kernel.prod_apply, Kernel.prod_apply]
  exact Measure.prod_swap

/-- **The step `FlipTV`.** -/
theorem flipTV (hk : ordinary k) (hp : p.valid) (hw : p.one = none) : FlipTV k p := by
  rintro A P ⟨hP, hU, rfl⟩ hac M ε hε
  have hPp := hP.1
  have iμ := mid_prob hP
  obtain ⟨κ, φ, z₀, h⟩ := exists_fwk hk hp hw hP
  have iκ := h.mark
  have nO : Nonempty Output := ⟨z₀⟩
  obtain ⟨G, mG, g1, g2, g3⟩ := tail_all hk hp hw hP h (twO 0 z₀) (M + 1)
  have hs := flt_sq flt_twO (twO 0 z₀) (M + 1)
  let K : Kernel Curve (ℕ → Output) := Kn κ z₀ (M + 1)
  have iK : IsMarkovKernel K := itk_markov _
  have mo := (measurable_old 0).aemeasurable (μ := P)
  have mb : AEMeasurable (fun X => tru z₀ (M + 1) (ba k p 0 X)) P := (meas_tru z₀ (M + 1)).comp_aemeasurable (ba_aem hk hp hP 0)
  let L : Kernel Curve (ℕ → Output) := condDistrib (fun X => tru z₀ (M + 1) (ba k p 0 X)) (fun X : Chain => X.old 0) P
  have iL : IsMarkovKernel L := by
    show IsMarkovKernel (condDistrib (fun X => tru z₀ (M + 1) (ba k p 0 X)) (fun X : Chain => X.old 0) P); infer_instance
  have cf : CL P (fun X => X.old 0) (fun X => tru z₀ (M + 1) (fu k p 0 X)) K := fwk_cl0 h (M + 1)
  have cb : CL P (fun X => X.old 0) (fun X => tru z₀ (M + 1) (ba k p 0 X)) L := cl_of_map_eq mo mb (compProd_map_condDistrib mo mb).symm
  -- independence
  have cj : CL P (fun X => (X.old 0, tru z₀ (M + 1) (ba k p 0 X))) (fun X => tru z₀ (M + 1) (fu k p 0 X)) (K.comap Prod.fst measurable_fst) := by
    let g : Pst → Curve × (ℕ → Output) := fun y => (y.1, tru z₀ (M + 1) fun i => (φ (y.2 i), (y.2 i).1))
    have mg : Measurable g := by
      have m : ∀ i : ℕ, Measurable fun y : Pst => y.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
      exact measurable_fst.prodMk ((meas_tru z₀ (M + 1)).comp (measurable_pi_iff.2 fun i => (h.ver.1.comp (m i)).prodMk (measurable_fst.comp (m i))))
    refine ((fu_cl (z₀ := z₀) h.ver h.cl (M + 1) 0).coarsen (g := g) (K' := K.comap Prod.fst measurable_fst) mg (.of_forall fun X => rfl)).congr
      (h.ver.2.mono fun X hX => ?_) .rfl
    show (X.old 0, tru z₀ (M + 1) fun i : ℕ => (φ (X (0 - 1 - (i : ℤ))), (X (0 - 1 - (i : ℤ))).1)) = _
    simp only [← hX]; rfl
  obtain ⟨c1, c2⟩ := prod_cl cb cj
  -- the common tail
  have hLK : midL P ⊗ₘ L ≪ midL P ⊗ₘ K := by
    refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    rw [(cl_apply cf hN).1] at h0
    rw [(cl_apply cb hN).1]
    have h1 := ba_null (z₀ := z₀) h.ver hP hU hac h.cl (M + 1) Nᶜ hN.compl (measure_eq_zero_iff_ae_notMem.1 h0)
    exact measure_eq_zero_iff_ae_notMem.2 h1
  have hac' : ∀ᵐ x ∂midL P, L x ≪ K x := hLK.kernel_of_compProd
  have ht : ∀ᵐ x ∂midL P, TT (obsq twO (twO 0 z₀) (M + 1)) (K x) (L x) := by
    filter_upwards [g1, hac'] with x a1 a2
    exact TT.of_null hs (fun B hB => ((g2 x a1 x a1 (Rel.refl x)).2.2 B hB).2) fun B _ h0 => a2 h0
  have hS : ∀ᵐ x ∂midL P, ∀ᵐ q ∂((K ×ₖ L) x + (L ×ₖ K) x), q ∈ FineF ×ˢ FineF := by
    filter_upwards [g1, hac'] with x a1 a2
    have b1 := (g3 x a1).2
    have b2 : ∀ᵐ f ∂L x, f ∈ FineF := a2.ae_le b1
    rw [Kernel.prod_apply, Kernel.prod_apply]
    refine ae_add_measure_iff.2 ⟨?_, ?_⟩
    · exact (Measure.quasiMeasurePreserving_fst.ae b1).and (Measure.quasiMeasurePreserving_snd.ae b2)
    · exact (Measure.quasiMeasurePreserving_fst.ae b2).and (Measure.quasiMeasurePreserving_snd.ae b1)
  obtain ⟨m, hm⟩ := tv_fibre (hs.two hs) (μ := midL P) (κ := K ×ₖ L) (κ' := L ×ₖ K)
    (ht.mono fun x hx => by rw [Kernel.prod_apply, Kernel.prod_apply]; exact TT.prod hs hs hx hx.symm) hS
    (R := fun n q r => NearF M n q.1 r.1 ∧ NearF M n q.2 r.2) (fun _ _ h _ _ hr => ⟨nearF_mono h hr.1, nearF_mono h hr.2⟩)
    (fun q hq r hr hqr => by
      obtain ⟨r1, r2⟩ := (rel_two hs hs).1 hqr
      obtain ⟨n1, h1⟩ := nearF_of hq.1 hr.1 r1
      obtain ⟨n2, h2⟩ := nearF_of hq.2 hr.2 r2
      exact ⟨max n1 n2, nearF_mono (le_max_left _ _) h1, nearF_mono (le_max_right _ _) h2⟩) hε
  refine ⟨(m : ℝ) + 1, by positivity, fun H hH B hB hi => ?_⟩
  -- the event
  set E : Set (Curve × ((ℕ → Output) × (ℕ → Output))) := {q | Middle q.1 ∧ gluB q.1 q.2.1 q.2.2 ∈ B} with hE
  have mE : MeasurableSet E := (measurable_fst N9_4Fin.measurableSet_middle).inter (meas_gluB hB)
  have h4 := hm E mE fun x q hq r hr hqr => and_congr_right fun hx => hi _ _ (gluB_fine hx hq.1 hq.2) (gluB_fine hx hr.1 hr.2) rfl
    (gluB_mat (fun i hi => matO_mono (by positivity) hH (hqr.1 i hi)) fun i hi => matO_mono (by positivity) hH (hqr.2 i hi))
  have hfine := fine_ae hk hp hw hP
  have near : ∀ (f : ℕ → Output) {i : ℕ}, i ≤ M → MatO H (tru z₀ (M + 1) f i) (f i) := fun f i hj => by
    rw [tru_of_le hj]; exact matO_refl _ _
  have cut : ∀ (x : Curve) (f b : ℕ → Output), Middle x → f ∈ FineF → b ∈ FineF →
      ((x, (tru z₀ (M + 1) f, tru z₀ (M + 1) b)) ∈ E ↔ gluB x f b ∈ B) := fun x f b hx hf hb =>
    (and_iff_right hx).trans (hi _ _ (gluB_fine hx (tru_fine h.fine _ hf) (tru_fine h.fine _ hb)) (gluB_fine hx hf hb) rfl
      (gluB_mat (fun _ hj => near _ hj) fun _ hj => near _ hj))
  have e1 : (midL P ⊗ₘ (K ×ₖ L)) E = P {X | trk k p X ∈ B} := by
    rw [(cl_apply c2 mE).1]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 (hfine.mono fun X hX => ?_))
    have := cut (X.old 0) (fu k p 0 X) (ba k p 0 X) (hX 0).2 (fine_fu hX 0) (fine_ba hX 0)
    rwa [gluB_trk] at this
  have e2 : (midL P ⊗ₘ (L ×ₖ K)) E = P {X | (trk k p X).back ∈ B} := by
    rw [(cl_apply c1 mE).1]
    have m1 : AEMeasurable (fun X : Chain => (X.old 0, (tru z₀ (M + 1) (ba k p 0 X), tru z₀ (M + 1) (fu k p 0 X)))) P := c1.mF.prodMk c1.mG
    have e3 : P {X | (X.old 0, (tru z₀ (M + 1) (ba k p 0 X), tru z₀ (M + 1) (fu k p 0 X))) ∈ E} =
        P {X | (X.old 1, (tru z₀ (M + 1) (ba k p 1 X), tru z₀ (M + 1) (fu k p 1 X))) ∈ E} := by
      have m2 : NullMeasurableSet {X | (X.old 0, (tru z₀ (M + 1) (ba k p 0 X), tru z₀ (M + 1) (fu k p 0 X))) ∈ E} (P.map fun X => X.shift 1) := by
        rw [(hP.2 1).1]; exact m1.nullMeasurableSet_preimage mE
      conv_lhs => rw [← (hP.2 1).1, Measure.map_apply₀ (meas_shift 1).aemeasurable m2]
      refine congrArg P (Set.ext fun X => ?_)
      show ((X.shift 1).old 0, (tru z₀ (M + 1) (ba k p 0 (X.shift 1)), tru z₀ (M + 1) (fu k p 0 (X.shift 1)))) ∈ E ↔ _
      rw [shift_ba, shift_fu, shift_old, zero_add]; rfl
    rw [e3]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 (hfine.mono fun X hX => ?_))
    have := cut (X.old 1) (ba k p 1 X) (fu k p 1 X) (hX 1).2 (fine_ba hX 1) (fine_fu hX 1)
    rwa [gluB_back] at this
  unfold Measure.real at h4 ⊢
  rwa [e1, e2] at h4

end IGBlueprint.Lib.N12_2Fin
