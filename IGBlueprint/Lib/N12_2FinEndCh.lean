import IGBlueprint.Lib.N12_2FinEndTv
import IGBlueprint.Lib.N12_2FinGlu

/-!
# Node 12.2: the future and the past of the chain

`fu j`, `ba j`: the outputs after the middle `j`, forward and backward. `fwd_all`: one forward kernel for all rows.
`fu_cl`: the law of the first `n` later outputs given the past. `ba_null`: if the reversed step law is absolutely continuous, then so is the
law of the first `n` earlier outputs, together with the present middle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (CL)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile} {P : Measure Chain}

/-- The outputs after the middle `j`. -/
def fu (k : ℝ) (p : Profile) (j : ℤ) (X : Chain) : ℕ → Output := fun n => ((X (j + n)).walks p k, X.old (j + n + 1))

/-- The outputs of the reversed chain after the middle `j`. -/
def ba (k : ℝ) (p : Profile) (j : ℤ) (X : Chain) : ℕ → Output := fun n => ((X (j - 1 - n)).walks p k, X.old (j - 1 - n))

theorem fu_zero (j : ℤ) (X : Chain) : fu k p j X 0 = ((X j).walks p k, X.old (j + 1)) := by simp [fu]

theorem fu_succ (j : ℤ) (X : Chain) (n : ℕ) : fu k p j X (n + 1) = fu k p (j + 1) X n := by
  unfold fu
  rw [show j + ((n + 1 : ℕ) : ℤ) = j + 1 + n by push_cast; ring]

theorem ba_zero (j : ℤ) (X : Chain) : ba k p (j + 1) X 0 = ((X j).walks p k, X.old j) := by simp [ba]

theorem ba_succ (j : ℤ) (X : Chain) (n : ℕ) : ba k p (j + 1) X (n + 1) = ba k p j X n := by
  unfold ba
  rw [show j + 1 - 1 - ((n + 1 : ℕ) : ℤ) = j - 1 - n by push_cast; ring]

theorem tru_fu (z₀ : Output) (n : ℕ) (j : ℤ) (X : Chain) :
    tru z₀ (n + 1) (fu k p j X) = csq (((X j).walks p k, X.old (j + 1)), tru z₀ n (fu k p (j + 1) X)) := by
  rw [tru_cs, fu_zero]; simp only [fu_succ]

theorem tru_ba (z₀ : Output) (n : ℕ) (j : ℤ) (X : Chain) :
    tru z₀ (n + 1) (ba k p (j + 1) X) = csq (((X j).walks p k, X.old j), tru z₀ n (ba k p j X)) := by
  rw [tru_cs, ba_zero]; simp only [ba_succ]

/-! ### Stationarity -/

theorem meas_shift (j : ℤ) : Measurable fun X : Chain => X.shift j := measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem shift_ae (hP : StripChain p k P) (j : ℤ) {Q : Chain → Prop} (h : ∀ᵐ X ∂P, Q X) : ∀ᵐ X ∂P, Q (X.shift j) := by
  have h1 : ∀ᵐ X ∂P.map (fun X => X.shift j), Q X := by rw [(hP.2 j).1]; exact h
  exact ae_of_ae_map (meas_shift j).aemeasurable h1

theorem shift_old (X : Chain) (i j : ℤ) : (X.shift j).old i = X.old (i + j) := rfl

theorem shift_fu (X : Chain) (i j : ℤ) : fu k p i (X.shift j) = fu k p (i + j) X := by
  funext n
  show ((X (i + n + j)).walks p k, X.old (i + n + 1 + j)) = ((X (i + j + n)).walks p k, X.old (i + j + n + 1))
  rw [show i + n + j = i + j + n by ring, show i + (n : ℤ) + 1 + j = i + j + n + 1 by ring]

theorem shift_ba (X : Chain) (i j : ℤ) : ba k p i (X.shift j) = ba k p (i + j) X := by
  funext n
  show ((X (i - 1 - n + j)).walks p k, X.old (i - 1 - n + j)) = ((X (i + j - 1 - n)).walks p k, X.old (i + j - 1 - n))
  rw [show i - 1 - (n : ℤ) + j = i + j - 1 - n by ring]

theorem fu_aem (hk : ordinary k) (hp : p.valid) (hP : StripChain p k P) (j : ℤ) : AEMeasurable (fu k p j) P :=
  .of_eval fun _ => (walks_row hk hp hP _).prodMk (measurable_old _).aemeasurable

theorem ba_aem (hk : ordinary k) (hp : p.valid) (hP : StripChain p k P) (j : ℤ) : AEMeasurable (ba k p j) P :=
  .of_eval fun _ => (walks_row hk hp hP _).prodMk (measurable_old _).aemeasurable

/-! ### Conditional laws -/

section CLs

variable {Ω X C D : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace C] [MeasurableSpace D]

/-- Two outputs, one after the other. -/
theorem cl_pair {P : Measure Ω} {F : Ω → X} {G : Ω → C} {H : Ω → D} {κ : Kernel X C} {η : Kernel (X × C) D} [IsMarkovKernel κ] [IsMarkovKernel η]
    (h1 : CL P F G κ) (h2 : CL P (fun ω => (F ω, G ω)) H η) : CL P F (fun ω => (G ω, H ω)) (κ ⊗ₖ η) := by
  refine ⟨h1.mF, h1.mG.prodMk h2.mG, fun f hf => ?_⟩
  have m : Measurable fun q : (X × C) × D => f (q.1.1, (q.1.2, q.2)) := hf.comp
    ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  refine (h2.test _ m).trans ((h1.test _ (Measurable.lintegral_kernel_prod_right' (κ := η) m)).trans (lintegral_congr fun ω => ?_))
  exact (Kernel.lintegral_compProd _ _ _ (hf.comp measurable_prodMk_left)).symm

theorem meas_aeset {κ : Kernel X C} [IsMarkovKernel κ] {N : Set (X × C)} (hN : MeasurableSet N) :
    MeasurableSet {x | ∀ᵐ c ∂κ x, (x, c) ∈ N} := by
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ) hN.compl
  have e : {x | ∀ᵐ c ∂κ x, (x, c) ∈ N} = (fun x => κ x (Prod.mk x ⁻¹' Nᶜ)) ⁻¹' {0} := by
    ext x; exact ae_iff
  rw [e]; exact h (measurableSet_singleton 0)

end CLs

/-- **One forward kernel for all rows.** -/
theorem fwd_all (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hP : StripChain p k P) :
    ∃ κ : Kernel Curve Output, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map (fun X => X.old 0), κ x = N12_1Fin.fw k p x) ∧
      ∀ j, CL P (fun X => X.past j) (fun X => ((X j).walks p k, X.old (j + 1))) (κ.comap Prod.fst measurable_fst) := by
  have hPp := hP.1
  have mo := (measurable_old 0).aemeasurable (μ := P)
  have hμ : IsProbabilityMeasure (P.map fun X => X.old 0) := (Measure.isProbabilityMeasure_map_iff mo).2 hPp
  have hm := (ae_map_iff mo N9_4Fin.measurableSet_middle).2 (hP.2 0).2.1
  obtain ⟨κ, i, e⟩ := N9_4Fin.exists_markov (N12_1Fin.fw_msb hk hp _ hμ hm) (hm.mono fun x hx => N12_1Fin.fw_prob hk hp hx)
  refine ⟨κ, i, e.mono fun x hx => hx.symm, fun j => ?_⟩
  obtain ⟨κ', i', e', c⟩ := fwd_ker hk hp hw hP j
  have e1 : ∀ᵐ X ∂P, N12_1Fin.fw k p (X.old j) = κ (X.old j) := by
    have := shift_ae hP j (ae_of_ae_map mo e)
    simpa only [shift_old, zero_add] using this
  refine c.coarsen (K' := κ.comap Prod.fst measurable_fst) (g := id) measurable_id ?_
  filter_upwards [e', e1] with X a b
  show κ' (X.old j) = κ (X.old j)
  rw [a, N12_1Fin.forward_eq hw, b]

section Run

variable {κ : Kernel Curve Output} [IsMarkovKernel κ] {z₀ : Output}

/-- The kernel of the first `n` outputs. -/
abbrev Kn (κ : Kernel Curve Output) (z₀ : Output) (n : ℕ) : Kernel Curve (ℕ → Output) := Itk κ Prod.snd measurable_snd z₀ n

/-- What is known at the middle `j + 1`, read at the middle `j`. -/
def unp (φ : StripRow → Walks) (y : Pst) : Pst × Output := (((y.2 0).1, fun i => y.2 (i + 1)), (φ (y.2 0), y.1))

theorem meas_unp {φ : StripRow → Walks} (h : Measurable φ) : Measurable (unp φ) := by
  have m : ∀ i : ℕ, Measurable fun y : Pst => y.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  exact ((measurable_fst.comp (m 0)).prodMk (measurable_pi_iff.2 fun i => m (i + 1))).prodMk ((h.comp (m 0)).prodMk measurable_fst)

theorem unp_eq (φ : StripRow → Walks) (j : ℤ) (X : Chain) : unp φ (X.past (j + 1)) = (X.past j, (φ (X j), X.old (j + 1))) := by
  unfold unp Chain.past
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (Prod.ext ?_ rfl)
  · show (X (j + 1 - 1 - ((0 : ℕ) : ℤ))).1 = (X j).1
    simp
  · show X (j + 1 - 1 - ((i + 1 : ℕ) : ℤ)) = X (j - 1 - i)
    congr 1; push_cast; ring
  · show φ (X (j + 1 - 1 - ((0 : ℕ) : ℤ))) = φ (X j)
    simp

/-- **The law of the later outputs given the past.** -/
theorem fu_cl {φ : StripRow → Walks} (hφ : Ver k p P φ)
    (hc : ∀ j, CL P (fun X => X.past j) (fun X => ((X j).walks p k, X.old (j + 1))) (κ.comap Prod.fst measurable_fst)) (n : ℕ) :
    ∀ j, CL P (fun X => X.past j) (fun X => tru z₀ n (fu k p j X)) ((Kn κ z₀ n).comap Prod.fst measurable_fst) := by
  induction n with
  | zero =>
    intro j
    have e : ∀ X, tru z₀ 0 (fu k p j X) = fun _ => z₀ := fun X => by funext i; simp [tru]
    simp only [e]
    refine ⟨(measurable_past j).aemeasurable, aemeasurable_const, fun f hf => lintegral_congr fun X => ?_⟩
    exact (lintegral_dirac' (fun _ : ℕ => z₀) (hf.comp measurable_prodMk_left)).symm
  | succ n ih =>
    intro j
    have c1 := (ih (j + 1)).coarsen (g := unp φ) (K' := (Kn κ z₀ n).comap (fun q : Pst × Output => q.2.2) (measurable_snd.comp measurable_snd))
      (meas_unp hφ.1) (.of_forall fun X => rfl)
    have c2 := c1.congr (F' := fun X => (X.past j, ((X j).walks p k, X.old (j + 1)))) (hφ.2.mono fun X h => by
      show unp φ (X.past (j + 1)) = _
      rw [unp_eq, ← h j]) .rfl
    have c3 := (cl_pair (hc j) c2).output (T := fun q => csq q.2) (K' := (Kn κ z₀ (n + 1)).comap Prod.fst measurable_fst)
      (meas_cs.comp measurable_snd) (.of_forall fun X => by
        rw [Kernel.comap_apply, itk_succ, Kernel.compProd_apply_eq_compProd_sectR]; rfl)
    exact c3.congr .rfl (.of_forall fun X => (tru_fu z₀ n j X).symm)

/-- The later outputs given the present. -/
theorem fu_now {φ : StripRow → Walks} (hφ : Ver k p P φ)
    (hc : ∀ j, CL P (fun X => X.past j) (fun X => ((X j).walks p k, X.old (j + 1))) (κ.comap Prod.fst measurable_fst)) (n : ℕ) :
    CL P (now k p) (fun X => tru z₀ n (fu k p (0 + 1) X))
      ((Kn κ z₀ n).comap (fun q : Pst × Output => q.2.2) (measurable_snd.comp measurable_snd)) := by
  have c1 := (fu_cl (z₀ := z₀) hφ hc n (0 + 1)).coarsen (g := unp φ)
    (K' := (Kn κ z₀ n).comap (fun q : Pst × Output => q.2.2) (measurable_snd.comp measurable_snd)) (meas_unp hφ.1) (.of_forall fun X => rfl)
  exact c1.congr (hφ.2.mono fun X h => by
    show unp φ (X.past (0 + 1)) = _
    rw [unp_eq, ← h 0]; rfl) .rfl

/-- **The reversed chain is absolutely continuous.** -/
theorem ba_null {φ : StripRow → Walks} (hφ : Ver k p P φ) (hP : StripChain p k P) (hU : AEMeasurable (Sys.upd k p) P)
    (hac : (P.map (Sys.upd k p)).map Update.swap ≪ P.map (Sys.upd k p))
    (hc : ∀ j, CL P (fun X => X.past j) (fun X => ((X j).walks p k, X.old (j + 1))) (κ.comap Prod.fst measurable_fst)) (n : ℕ) :
    ∀ N : Set (Curve × (ℕ → Output)), MeasurableSet N → (∀ᵐ X ∂P, (X.old 0, tru z₀ n (fu k p 0 X)) ∈ N) →
      ∀ᵐ X ∂P, (X.old 0, tru z₀ n (ba k p 0 X)) ∈ N := by
  induction n with
  | zero =>
    intro N _ h
    refine h.mono fun X hX => ?_
    have e : ∀ f g : ℕ → Output, tru z₀ 0 f = tru z₀ 0 g := fun f g => by funext i; simp [tru]
    rwa [e _ (fu k p 0 X)]
  | succ n ih =>
    intro N hN h
    have hf := fu_cl (z₀ := z₀) hφ hc n
    -- the first output, reversed
    let T : Update × (ℕ → Output) → Curve × (ℕ → Output) := fun q => (q.1.1, csq (q.1.2, q.2))
    have mT : Measurable T := (measurable_fst.comp measurable_fst).prodMk (meas_cs.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have mg : Measurable fun q : Pst × Output => ((q.1.1, q.2) : Update) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have mn : Measurable (Update.new) := measurable_snd.comp measurable_snd
    have c1 : CL P (Sys.upd k p) (fun X => tru z₀ n (fu k p (0 + 1) X)) ((Kn κ z₀ n).comap Update.new mn) :=
      ((hf (0 + 1)).coarsen (g := fun y => (((unp φ y).1.1, (unp φ y).2) : Update)) (K' := (Kn κ z₀ n).comap Update.new mn)
        (mg.comp (meas_unp hφ.1)) (.of_forall fun X => rfl)).congr (hφ.2.mono fun X h => by
          show (((unp φ (X.past (0 + 1))).1.1, (unp φ (X.past (0 + 1))).2) : Update) = _
          rw [unp_eq, ← h, zero_add]; rfl) .rfl
    have h1 : ∀ᵐ X ∂P, (Sys.upd k p X, tru z₀ n (fu k p (0 + 1) X)) ∈ T ⁻¹' N := h.mono fun X hX => by
      rw [tru_fu] at hX; exact hX
    have h2 := (c1.ae_iff (mT hN)).1 h1
    have mQ := meas_aeset (κ := (Kn κ z₀ n).comap Update.new mn) (mT hN)
    have h3 : ∀ᵐ u ∂P.map (Sys.upd k p), u ∈ {u | ∀ᵐ c ∂(Kn κ z₀ n).comap Update.new mn u, (u, c) ∈ T ⁻¹' N} :=
      (ae_map_iff hU mQ).2 h2
    have h4 := ae_of_ae_map hU (ae_of_ae_map measurable_swapU.aemeasurable (hac.ae_le h3))
    -- exchange with the later outputs
    have c0 : CL P (fun X => X.old 0) (fun X => ((X 0).walks p k, X.old (0 + 1))) κ :=
      (hc 0).coarsen (g := Prod.fst) measurable_fst (.of_forall fun X => rfl)
    have c4 : CL P (fun X => X.old 0) (fun X => tru z₀ n (fu k p 0 X)) (Kn κ z₀ n) :=
      (hf 0).coarsen (g := Prod.fst) measurable_fst (.of_forall fun X => rfl)
    let R : (Curve × (ℕ → Output)) × Output → Curve × (ℕ → Output) := fun q => (q.2.2, csq ((q.2.1, q.1.1), q.1.2))
    have mR : Measurable R := (measurable_snd.comp measurable_snd).prodMk (meas_cs.comp
      (((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)))
    let R' : (Curve × Output) × (ℕ → Output) → Curve × (ℕ → Output) := fun q => R ((q.1.1, q.2), q.1.2)
    have mR' : Measurable R' := mR.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
    let K1 : Kernel (Curve × Output) (ℕ → Output) := (Kn κ z₀ n).comap Prod.fst measurable_fst
    let K2 : Kernel (Curve × (ℕ → Output)) Output := κ.comap Prod.fst measurable_fst
    have i1 : IsMarkovKernel K1 := Kernel.IsMarkovKernel.comap _ _
    have i2 : IsMarkovKernel K2 := Kernel.IsMarkovKernel.comap _ _
    have mE := meas_aeset (κ := K1) (mR' hN)
    have h5 : ∀ᵐ X ∂P, (X.old 0, ((X 0).walks p k, X.old (0 + 1))) ∈
        {q : Curve × Output | ∀ᵐ f ∂K1 q, (q, f) ∈ R' ⁻¹' N} := by
      refine h4.mono fun X hX => ?_
      rw [zero_add]; exact hX
    have h6 := (c0.ae_iff mE).1 h5
    have mE' := meas_aeset (κ := K2) (mR hN)
    have h7 : ∀ᵐ X ∂P, (X.old 0, tru z₀ n (fu k p 0 X)) ∈
        {q : Curve × (ℕ → Output) | ∀ᵐ z ∂K2 q, (q, z) ∈ R ⁻¹' N} := by
      refine (c4.ae_iff mE').2 (h6.mono fun X hX => ?_)
      have mS : MeasurableSet {q : Output × (ℕ → Output) | ((X.old 0, q.2), q.1) ∈ R ⁻¹' N} :=
        ((measurable_const.prodMk measurable_snd).prodMk measurable_fst) (mR hN)
      exact (Measure.ae_ae_comm (μ := κ (X.old 0)) (ν := Kn κ z₀ n (X.old 0)) (p := fun z f => ((X.old 0, f), z) ∈ R ⁻¹' N) mS).1 hX
    have h8 := ih _ mE' h7
    -- the reversed chain
    let g : Pst → Curve × (ℕ → Output) := fun y => (y.1, tru z₀ n fun i => (φ (y.2 i), (y.2 i).1))
    have mg' : Measurable g := by
      have m : ∀ i : ℕ, Measurable fun y : Pst => y.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
      exact measurable_fst.prodMk ((meas_tru z₀ n).comp (measurable_pi_iff.2 fun i => (hφ.1.comp (m i)).prodMk (measurable_fst.comp (m i))))
    have c5 : CL P (fun X => (X.old 0, tru z₀ n (ba k p 0 X))) (fun X => ((X 0).walks p k, X.old (0 + 1))) K2 :=
      ((hc 0).coarsen (g := g) mg' (.of_forall fun X => rfl)).congr (hφ.2.mono fun X h => by
        show (X.old 0, tru z₀ n fun i : ℕ => (φ (X (0 - 1 - (i : ℤ))), (X (0 - 1 - (i : ℤ))).1)) = _
        simp only [← h]; rfl) .rfl
    have h9 := (c5.ae_iff (mR hN)).2 h8
    have h10 : ∀ᵐ X ∂P, (X.old (0 + 1), tru z₀ (n + 1) (ba k p (0 + 1) X)) ∈ N := h9.mono fun X hX => by
      rw [tru_ba]; exact hX
    have h11 := shift_ae hP (-1) h10
    simpa only [shift_old, shift_ba, show (0 : ℤ) + 1 + -1 = 0 by norm_num] using h11

end Run

end IGBlueprint.Lib.N12_2Fin
