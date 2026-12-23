import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N81_3FinReg
import IGBlueprint.Lib.BesselHit

/-! # Node 81.3: the independent pieces of the two sided path

A Wiener path is cut at `S ≤ n`: the path up to `S`, the increment over `[S,n]` and the path after `n` are independent (`one_path`). `frame`: for the
two sided process the outer paths, the phase at `-n`, the inner paths and the two increments over `[-n,-S]` and `[S,n]` are independent. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 QuantumZipper.RS RadTransfer

abbrev Path := ℝ≥0 → ℝ

/-- The path up to `S`. -/
def past (S : ℝ≥0) (f : CPath) : Path := fun t => canonBM0 (min t S) f
/-- The path after `n`. -/
def fut (n : ℝ≥0) (f : CPath) : Path := fun t => canonBM0 (n + t) f - canonBM0 n f

theorem past_measurable (S : ℝ≥0) : Measurable (past S) := Measurable.of_eval fun _ => measurable_canonBM0 _
theorem fut_measurable (n : ℝ≥0) : Measurable (fut n) := Measurable.of_eval fun _ => (measurable_canonBM0 _).sub (measurable_canonBM0 _)

/-- The three pieces of one path are independent. -/
theorem one_path {S n : ℝ≥0} (h : S ≤ n) :
    W0.map (fun f => (fut n f, (past S f, canonBM0 n f - canonBM0 S f))) =
      (W0.map (fut n)).prod ((W0.map (past S)).prod (gaussianReal 0 (n - S))) := by
  have hB := brown0.toIsPreBrownianReal
  have hd : Measurable fun f => canonBM0 n f - canonBM0 S f := (measurable_canonBM0 _).sub (measurable_canonBM0 _)
  have hpd : Measurable fun f => (past S f, canonBM0 n f - canonBM0 S f) := (past_measurable S).prodMk hd
  have i1 : IndepFun (fut n) (fun f => (past S f, canonBM0 n f - canonBM0 S f)) W0 := by
    have hi := hB.indepFun_shift n
    let G : (Set.Iic n → ℝ) → Path × ℝ := fun y => (fun t => y ⟨min t S, Set.mem_Iic.2 ((min_le_right _ _).trans h)⟩, y ⟨n, Set.mem_Iic.2 le_rfl⟩ - y ⟨S, h⟩)
    have hG : Measurable G := (Measurable.of_eval fun t => measurable_pi_apply _).prodMk ((measurable_pi_apply _).sub (measurable_pi_apply _))
    exact hi.comp measurable_id hG
  have i2 : IndepFun (past S) (fun f => canonBM0 n f - canonBM0 S f) W0 := by
    have hi := (hB.indepFun_shift S).symm
    let G : (Set.Iic S → ℝ) → Path := fun y t => y ⟨min t S, Set.mem_Iic.2 (min_le_right _ _)⟩
    have hG : Measurable G := Measurable.of_eval fun t => measurable_pi_apply _
    have := hi.comp hG (measurable_pi_apply (n - S))
    refine this.congr (ae_of_all _ fun f => rfl) (ae_of_all _ fun f => ?_)
    show canonBM0 (S + (n - S)) f - canonBM0 S f = _
    rw [add_tsub_cancel_of_le h]
  have hl : W0.map (fun f => canonBM0 n f - canonBM0 S f) = gaussianReal 0 (n - S) := by
    have h1 := (hB.shift S).hasLaw_eval (n - S)
    rw [← h1.map_eq]
    exact congrArg (fun F => W0.map F) (funext fun f => by rw [add_tsub_cancel_of_le h])
  rw [(indepFun_iff_map_prod_eq_prod_map_map (fut_measurable n).aemeasurable hpd.aemeasurable).1 i1,
    (indepFun_iff_map_prod_eq_prod_map_map (past_measurable S).aemeasurable hd.aemeasurable).1 i2, hl]

section shuffle
variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]

/-- Interchange of the two middle factors. -/
theorem shuffle (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D) [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    ((a.prod b).prod (c.prod d)).map (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))) = (a.prod c).prod (b.prod d) := by
  have hm : Measurable fun x : (A × B) × (C × D) => ((x.1.1, x.2.1), (x.1.2, x.2.2)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfm : Measurable fun x : (A × B) × (C × D) => f ((x.1.1, x.2.1), (x.1.2, x.2.2)) := hf.comp hm
  have g1 : Measurable fun x : A × B => ∫⁻ y : C × D, f ((x.1, y.1), (x.2, y.2)) ∂c.prod d := hfm.lintegral_prod_right'
  have g2 : Measurable fun x : A × C => ∫⁻ y : B × D, f (x, y) ∂b.prod d := hf.lintegral_prod_right'
  rw [lintegral_map hf hm, lintegral_prod _ hfm.aemeasurable, lintegral_prod _ hf.aemeasurable,
    lintegral_prod _ g1.aemeasurable, lintegral_prod _ g2.aemeasurable]
  refine lintegral_congr fun x => ?_
  have e1 : ∀ y : B, ∫⁻ z : C × D, f ((x, z.1), (y, z.2)) ∂c.prod d = ∫⁻ z, ∫⁻ w, f ((x, z), (y, w)) ∂d ∂c := fun y =>
    lintegral_prod (fun z : C × D => f ((x, z.1), (y, z.2))) (by fun_prop)
  have e2 : ∀ z : C, ∫⁻ y : B × D, f ((x, z), y) ∂b.prod d = ∫⁻ y, ∫⁻ w, f ((x, z), (y, w)) ∂d ∂b := fun z =>
    lintegral_prod (fun y : B × D => f ((x, z), y)) (by fun_prop)
  simp only [e1, e2]
  exact lintegral_lintegral_swap (by fun_prop)

end shuffle

/-- The outer paths of the two sides. -/
def outer (n : ℝ≥0) (w : CPath × CPath) : Path × Path := (fut n w.1, fut n w.2)
/-- The inner paths of the two sides. -/
def inner (S : ℝ≥0) (w : CPath × CPath) : Path × Path := (past S w.1, past S w.2)
/-- The two increments between. -/
def gapInc (S n : ℝ≥0) (w : CPath × CPath) : ℝ × ℝ := (canonBM0 n w.1 - canonBM0 S w.1, canonBM0 n w.2 - canonBM0 S w.2)

theorem outer_measurable (n : ℝ≥0) : Measurable (outer n) := ((fut_measurable n).comp measurable_fst).prodMk ((fut_measurable n).comp measurable_snd)
theorem inner_measurable (S : ℝ≥0) : Measurable (inner S) := ((past_measurable S).comp measurable_fst).prodMk ((past_measurable S).comp measurable_snd)
theorem gapInc_measurable (S n : ℝ≥0) : Measurable (gapInc S n) :=
  (((measurable_canonBM0 _).sub (measurable_canonBM0 _)).comp measurable_fst).prodMk
    (((measurable_canonBM0 _).sub (measurable_canonBM0 _)).comp measurable_snd)

/-- Law of the outer paths. -/
def outLaw (n : ℝ≥0) : Measure (Path × Path) := (W0.prod W0).map (outer n)
/-- Law of the inner paths. -/
def inLaw (S : ℝ≥0) : Measure (Path × Path) := (W0.prod W0).map (inner S)

theorem prob_map' {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → X} (hf : Measurable f) :
    IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

instance (n : ℝ≥0) : IsProbabilityMeasure (outLaw n) := prob_map' (outer_measurable n)
instance (n : ℝ≥0) : IsProbabilityMeasure (inLaw n) := prob_map' (inner_measurable n)
instance (n : ℝ≥0) : IsProbabilityMeasure (W0.map (fut n)) := prob_map' (fut_measurable n)
instance (n : ℝ≥0) : IsProbabilityMeasure (W0.map (past n)) := prob_map' (past_measurable n)

theorem outLaw_eq (n : ℝ≥0) : outLaw n = (W0.map (fut n)).prod (W0.map (fut n)) :=
  (Measure.map_prod_map _ _ (fut_measurable n) (fut_measurable n)).symm
theorem inLaw_eq (n : ℝ≥0) : inLaw n = (W0.map (past n)).prod (W0.map (past n)) :=
  (Measure.map_prod_map _ _ (past_measurable n) (past_measurable n)).symm

/-- The pieces of the two paths are independent. -/
theorem two_paths {S n : ℝ≥0} (h : S ≤ n) :
    (W0.prod W0).map (fun w => (outer n w, (inner S w, gapInc S n w))) =
      (outLaw n).prod ((inLaw S).prod ((gaussianReal 0 (n - S)).prod (gaussianReal 0 (n - S)))) := by
  let T : CPath → Path × (Path × ℝ) := fun f => (fut n f, (past S f, canonBM0 n f - canonBM0 S f))
  have hT : Measurable T := (fut_measurable n).prodMk ((past_measurable S).prodMk ((measurable_canonBM0 _).sub (measurable_canonBM0 _)))
  have h1 : (W0.prod W0).map (Prod.map T T) = (W0.map T).prod (W0.map T) := (Measure.map_prod_map _ _ hT hT).symm
  let s1 : (Path × (Path × ℝ)) × (Path × (Path × ℝ)) → (Path × Path) × ((Path × ℝ) × (Path × ℝ)) := fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
  have hs1 : Measurable s1 := by fun_prop
  let s2 : (Path × ℝ) × (Path × ℝ) → (Path × Path) × (ℝ × ℝ) := fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
  have hs2 : Measurable s2 := by fun_prop
  have e : (fun w : CPath × CPath => (outer n w, (inner S w, gapInc S n w))) = Prod.map id s2 ∘ s1 ∘ Prod.map T T := rfl
  rw [e, ← Measure.map_map (measurable_id.prodMap hs2) (hs1.comp (hT.prodMap hT)), ← Measure.map_map hs1 (hT.prodMap hT), h1,
    show W0.map T = _ from one_path h, shuffle, ← Measure.map_prod_map _ _ measurable_id hs2, shuffle, Measure.map_id, ← outLaw_eq, ← inLaw_eq]

variable {v m₀ m₁ : ℝ}

/-- The pieces of the process: outer paths, phase at `-n`, inner paths, increments between. -/
def pieces (v m₀ m₁ : ℝ) (S n : ℝ≥0) (x : EntranceSample) : (Path × Path) × (ℂ × ((Path × Path) × (ℝ × ℝ))) :=
  (outer n x.1, (cis (pr v m₀ m₁ x (-n)), (inner S x.1, gapInc S n x.1)))

theorem pieces_measurable (S n : ℝ≥0) : Measurable (pieces v m₀ m₁ S n) :=
  ((outer_measurable n).comp measurable_fst).prodMk ((N73_1Fin.measurable_cis.comp ((measurable_pi_apply _).comp pr_measurable)).prodMk
    (((inner_measurable S).comp measurable_fst).prodMk ((gapInc_measurable S n).comp measurable_fst)))

/-- **The pieces of the process are independent.** -/
theorem frame {S n : ℝ≥0} (h : S ≤ n) : Q0.map (pieces v m₀ m₁ S n) =
    (outLaw n).prod (uniformPhase.prod ((inLaw S).prod ((gaussianReal 0 (n - S)).prod (gaussianReal 0 (n - S))))) := by
  let T : CPath × CPath → (Path × Path) × ((Path × Path) × (ℝ × ℝ)) := fun w => (outer n w, (inner S w, gapInc S n w))
  have hT : Measurable T := (outer_measurable n).prodMk ((inner_measurable S).prodMk (gapInc_measurable S n))
  have h0 := pr_law (v := v) (m₀ := m₀) (m₁ := m₁) (-(n : ℝ))
  have hm : Measurable fun x : EntranceSample => (x.1, cis (pr v m₀ m₁ x (-n))) :=
    measurable_fst.prodMk (N73_1Fin.measurable_cis.comp ((measurable_pi_apply _).comp pr_measurable))
  let s : ((Path × Path) × ((Path × Path) × (ℝ × ℝ))) × ℂ → (Path × Path) × (ℂ × ((Path × Path) × (ℝ × ℝ))) := fun x => (x.1.1, (x.2, x.1.2))
  have hs : Measurable s := by fun_prop
  have hs' : ∀ (a : Measure (Path × Path)) (b : Measure ((Path × Path) × (ℝ × ℝ))) (c : Measure ℂ) [SFinite a] [SFinite b] [SFinite c],
      ((a.prod b).prod c).map s = a.prod (c.prod b) := by
    intro a b c _ _ _
    have e : s = Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc := rfl
    rw [e, ← Measure.map_map (measurable_id.prodMap measurable_swap) MeasurableEquiv.prodAssoc.measurable,
      (measurePreserving_prodAssoc a b c).map_eq, ← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id, Measure.prod_swap]
  have e : pieces v m₀ m₁ S n = s ∘ Prod.map T id ∘ fun x : EntranceSample => (x.1, cis (pr v m₀ m₁ x (-n))) := rfl
  rw [e, ← Measure.map_map hs ((hT.prodMap measurable_id).comp hm), ← Measure.map_map (hT.prodMap measurable_id) hm, h0,
    ← Measure.map_prod_map _ _ hT measurable_id, Measure.map_id, show (W0.prod W0).map T = _ from two_paths h, hs']

end IGBlueprint.Lib.N81_3Fin
