import IGBlueprint.Lib.N78_MufJme
import IGBlueprint.Lib.N78_MufFre
import IGBlueprint.Lib.N78_MhgEvt
import IGBlueprint.Lib.N78_MweGat

/-!
# Node 78.1, `LawStep`, part (a): the order of the lenses and the lens of the tip are measurable in the pair

`later_iff`: on the held path the lens `n` is before the lens `m` if the moving path visits the gate of `n` first. `Pairs`: the joint facts for a random pair `x`
with the held path `pr x j`. `mid_null`, `tip_null`, `tipAt_aem`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace ProbabilityTheory
open scoped Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N29_8Plane IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N77_5FinFst.Len (ex Clk exists_clk)
open IGBlueprint.Lib.N77_5Second (gap)

variable {A B : Curve} {n m : ℕ}

theorem gate_time {φ ψ : ℝ → ℝ} (hc : Clk B (relativeLift (heldLift A) B) φ ψ) {σ τ : ℝ}
    (S : N77_5Second.Span (lensAt A m) (relativeLift (heldLift A) B) σ τ) (honce : ∃ τ : ℝ, B.times (lensGate A m) = {τ}) :
    B.firstTime {lensGate A m} = φ σ := by
  have hg : B.run (φ σ) = lensGate A m := by rw [hc.run σ S.s0, lensGate, S.entry]
  obtain ⟨t, ht⟩ := honce
  have h2 : φ σ ∈ B.times (lensGate A m) := ⟨hc.mφ S.s0, hg⟩
  have h3 : {t ∈ unitInterval | B.run t ∈ ({lensGate A m} : Set Sph)} = {φ σ} := by
    rw [ht, mem_singleton_iff] at h2
    rw [h2]; exact ht
  unfold Curve.firstTime
  rw [h3]
  exact (isLeast_pair.csInf_eq).trans (min_eq_right (hc.mφ S.s0).2)

/-- The order of the lenses is the order of the visits of their gates. -/
theorem later_iff (hB : Moves A B) (hn : n ∈ lensIdx A) (hm : m ∈ lensIdx A) (h1 : ∃ τ : ℝ, B.times (lensGate A n) = {τ})
    (h2 : ∃ τ : ℝ, B.times (lensGate A m) = {τ}) : Later A n m ↔ B.firstTime {lensGate A n} < B.firstTime {lensGate A m} := by
  obtain ⟨φ, ψ, hc⟩ := exists_clk hB.lifts.2.1
  have hc : Clk B (relativeLift (heldLift A) B) φ ψ := hc
  obtain ⟨σ, τ, S⟩ := hB.span hn
  obtain ⟨σ', τ', S'⟩ := hB.span hm
  rw [gate_time hc S h1, gate_time hc S' h2]
  constructor
  · intro h
    exact hc.mono S.s0 S'.s0 (S.lt.trans_le (hB.later hn h S S'))
  · intro h
    by_contra hL
    by_cases hne : n = m
    · subst hne
      have e := N77_5Second.arc_inj (N77_5Second.triple_of hB.lifts).1.hb S.s0 S'.s0 (S.entry.symm.trans S'.entry)
      rw [e] at h; exact lt_irrefl _ h
    · have h3 := (later_or hB hn hm hne).resolve_left hL
      exact lt_asymm h (hc.mono S'.s0 S.s0 (S'.lt.trans_le (hB.later hm h3 S' S)))

/-! ### The tip in the chart -/

abbrev Fs := C(Hs, ℂ)

theorem tip_iff {F : Fs} (h : ∀ z : Hs, F z = (lensAt A n).liftMap z) (hL : N29_7Fin.LiftOK (lensAt A n)) (S : Curve) :
    TipIn A n S ↔ ∃ z : Hs, pt (Complex.exp (F z)) = S.finish := by
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, e⟩
    obtain ⟨z, hz, ez⟩ := hL.surj hv
    exact ⟨⟨z, hz⟩, by rw [h, ez]; exact e⟩
  · rintro ⟨z, e⟩
    exact ⟨_, ⟨_, hL.maps z.2, rfl⟩, by rw [← h]; exact e⟩

theorem meas_reach : Measurable fun v : Fs × Sph => ∃ z : Hs, pt (Complex.exp (v.1 z)) = v.2 := by
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  exact meas_ex (S := {q : (Fs × Sph) × Hs | pt (Complex.exp (q.1.1 q.2)) = q.1.2})
    (isClosed_eq (OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (by fun_prop))) (by fun_prop))

/-- The point of the chart over the point `v.2`. -/
def back (v : Fs × Sph) : Sph :=
  if h : (∀ z w : Hs, z ≠ w → Complex.exp (v.1 z) ≠ Complex.exp (v.1 w)) ∧ ∃ z : Hs, pt (Complex.exp (v.1 z)) = v.2 then pt (h.2.choose : ℂ) else pole

theorem back_eq {v : Fs × Sph} (hi : ∀ z w : Hs, z ≠ w → Complex.exp (v.1 z) ≠ Complex.exp (v.1 w)) {z : Hs} (h : pt (Complex.exp (v.1 z)) = v.2) :
    back v = pt (z : ℂ) := by
  have h1 : (∀ z w : Hs, z ≠ w → Complex.exp (v.1 z) ≠ Complex.exp (v.1 w)) ∧ ∃ z : Hs, pt (Complex.exp (v.1 z)) = v.2 := ⟨hi, z, h⟩
  unfold back
  rw [dite_eq_left h1]
  by_contra hne
  refine hi h1.2.choose z (fun e => hne (by rw [e])) (OnePoint.coe_injective (h1.2.choose_spec.trans h.symm))

theorem back_aem (μ : Measure (Fs × Sph)) [IsFiniteMeasure μ] : AEMeasurable back μ := by
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have i2 : StandardBorelSpace Sph := N78_Mwe.std_sph
  have hi : Measurable fun w : (Fs × Sph) × Sph => ∀ z z' : Hs, z ≠ z' → Complex.exp (w.1.1 z) ≠ Complex.exp (w.1.1 z') :=
    meas_inj.comp (by fun_prop : Measurable fun w : (Fs × Sph) × Sph => (((w.1.1,0),((0:C(ℝ,ℂ)),(0:C(ℝ,ℂ))),(ContinuousMap.const _ pole : C(unitInterval,Sph)),(0:C(unitInterval,ℝ))) : Cd))
  have he : Measurable fun w : (Fs × Sph) × Sph => ∃ z : Hs, pt (Complex.exp (w.1.1 z)) = w.1.2 ∧ pt (z : ℂ) = w.2 :=
    meas_ex (S := {q : ((Fs × Sph) × Sph) × Hs | pt (Complex.exp (q.1.1.1 q.2)) = q.1.1.2 ∧ pt (q.2 : ℂ) = q.1.2})
      ((isClosed_eq (OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (by fun_prop))) (by fun_prop)).inter
        (isClosed_eq (OnePoint.continuous_coe.comp (continuous_subtype_val.comp continuous_snd)) (by fun_prop)))
  refine (Ana.of_meas (hi.and he)).graph (T := back) (z₀ := pole) ?_ ?_ μ
  · rintro v p ⟨h1, z, h2, h3⟩
    exact (back_eq h1 h2).trans h3
  · intro v h
    exact dite_eq_right fun ⟨h1, z, h2⟩ => h ⟨pt (z : ℂ), h1, z, h2, rfl⟩

/-- **The tip in the chart of the lens.** -/
theorem tipAt_eq {F : Fs} (h : ∀ z : Hs, F z = (lensAt A n).liftMap z) (hi : InjOn (lensAt A n).project H) {S : Curve} {z : Hs}
    (hz : pt (Complex.exp (F z)) = S.finish) : tipAt A n S = back (F, S.finish) := by
  have hF : ∀ z w : Hs, z ≠ w → Complex.exp (F z) ≠ Complex.exp (F w) := fun z w hzw e => hzw (Subtype.ext (hi z.2 w.2 (by
    show Complex.exp _ = Complex.exp _
    rw [← h, ← h]; exact e)))
  rw [back_eq (v := (F, S.finish)) hF hz]
  have hex : ∃ p, p ∈ half ∧ atInfinity (lensAt A n).project p = S.finish := ⟨pt (z : ℂ), ⟨_, z.2, rfl⟩, by
    show pt (Complex.exp ((lensAt A n).liftMap z)) = _
    rw [← h]; exact hz⟩
  have hs : InverseOn (atInfinity (lensAt A n).project) half S.finish ∈ half ∧
      atInfinity (lensAt A n).project (InverseOn (atInfinity (lensAt A n).project) half S.finish) = S.finish := Classical.epsilon_spec hex
  obtain ⟨⟨w, hw, ew⟩, h2⟩ := hs
  show InverseOn (atInfinity (lensAt A n).project) half S.finish = _
  rw [← ew] at h2 ⊢
  have h3 : pt (Complex.exp ((lensAt A n).liftMap w)) = S.finish := h2
  exact congrArg pt (hi hw z.2 (OnePoint.coe_injective (h3.trans (by rw [← hz, h]; rfl))))

/-! ### A random pair -/

variable {p : PairParameters} {P : Measure DirectedPair} [IsProbabilityMeasure P]

theorem good_ta (hR : OrderedResampling p P) (j : Bool) : ∀ᵐ x ∂P, SeedM.Good (ta j x) := by
  cases j
  · exact N77_1Fin.lifts_ordered p P hR
  · have h := resampling_exch hR
    have := h.1
    exact ae_of_ae_map measurable_swap.aemeasurable (N77_1Fin.lifts_ordered p.swap (P.map Prod.swap) h)

/-- The index sets, the chords and the charts. -/
theorem joint_chart (hR : OrderedResampling p P) (j : Bool) (n : ℕ) : NullMeasurableSet {x : DirectedPair | n ∈ lensIdx (pr x j)} P ∧
    AEMeasurable (fun x => allT (pr x j) (pr x (!j)) n) P ∧
      ∃ G : DirectedPair → Fs, Measurable G ∧ ∀ᵐ x ∂P, n ∈ lensIdx (pr x j) → ∀ z : Hs, G x z = (lensAt (pr x j) n).liftMap z := by
  have hf := meas_ta j
  have hG : ∀ᵐ q ∂P.map (ta j), SeedM.Good q := by
    have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
    exact E3.ae_map_code P (ta j) hf.aemeasurable id measurable_id SeedM.Good (good_ta hR j)
  have : IsProbabilityMeasure (P.map (ta j)) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  obtain ⟨h1, h2, G, h3, h4⟩ := Jm.chart_aem n (P.map (ta j)) hG
  exact ⟨null_pull hf.aemeasurable h1, h2.comp_aemeasurable hf.aemeasurable, fun x => G (ta j x), h3.comp hf, ae_of_ae_map hf.aemeasurable h4⟩

/-- **The order of the lenses is measurable.** -/
theorem later_null (hp : p.good) (hR : OrderedResampling p P) (j : Bool) (n m : ℕ) :
    NullMeasurableSet {x : DirectedPair | n ∈ lensIdx (pr x j) ∧ Later (pr x j) n m} P := by
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  obtain ⟨K, hK, hPK, hcomp⟩ := held_law hR j
  set μ := P.map fun x => pr x j with hμd
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (measurable_pr j).aemeasurable).2 inferInstance
  have tof : ∀ {Q : DirectedPair → Prop}, (∀ᵐ x ∂P, Q x) → ∀ᵐ A ∂μ, ∀ᵐ b ∂K A, Q (sg j (A, b)) := fun h =>
    to_fibre (meas_ta j) (meas_sg j) (sg_ta j) hPK h
  have e1 : ∀ A b, pr (sg j (A, b)) j = A := fun A b => by cases j <;> rfl
  have e2 : ∀ A b, pr (sg j (A, b)) (!j) = b := fun A b => by cases j <;> rfl
  have hF : ∀ᵐ A ∂μ, N78_Mwe.Fine A := (tof (N78_Mwe.fine_pr hR j)).mono fun A hA => by
    obtain ⟨b, hb⟩ := hA.exists
    rwa [e1] at hb
  obtain ⟨g, hg, hge⟩ := N78_Mwe.gate_aem (f := id) aemeasurable_id hF n
  obtain ⟨g', hg', hge'⟩ := N78_Mwe.gate_aem (f := id) aemeasurable_id hF m
  have hD : MeasurableSet {q : Curve × Curve | q.2.firstTime {g q.1} < q.2.firstTime {g' q.1}} :=
    measurableSet_lt (N78_CcdFin.ft_meas measurable_snd (hg.comp measurable_fst)) (N78_CcdFin.ft_meas measurable_snd (hg'.comp measurable_fst))
  have h0 : NullMeasurableSet {A : Curve | n ∈ lensIdx A ∧ Later A n m} μ := by
    refine (((N78_Mwe.idx_null (f := id) aemeasurable_id hF n).inter (N78_Mwe.idx_null (f := id) aemeasurable_id hF m)).inter
      ((Kernel.measurable_kernel_prodMk_left (κ := K) hD) (measurableSet_singleton 1)).nullMeasurableSet).congr ?_
    filter_upwards [hcomp, hge, hge', tof (gates_double hp hR j), tof hR.2.1] with A a1 a2 a3 a4 a5
    have hpr : ∀ᵐ b ∂K A, b ∈ properCurves := a5.mono fun b hb => by
      cases j
      · exact hb.2
      · exact hb.1
    obtain ⟨b₁, hb₁⟩ := a4.exists
    rw [e1] at hb₁
    change lensGate A n = g A at a2
    change lensGate A m = g' A at a3
    refine propext ⟨?_, ?_⟩
    · rintro ⟨⟨hn, hm⟩, h1⟩
      have h1 : K A {b | b.firstTime {g A} < b.firstTime {g' A}} = 1 := h1
      have h2 : ∀ᵐ b ∂K A, b.firstTime {g A} < b.firstTime {g' A} := (prob_compl_eq_zero_iff (measurable_prodMk_left hD)).2 h1
      obtain ⟨b, b1, b2, b3, b4⟩ := (h2.and ((ae_moves a1).and ((gate_once (heldPar_good hp j) a1 hpr (hb₁ n hn)).and
        (gate_once (heldPar_good hp j) a1 hpr (hb₁ m hm))))).exists
      rw [← a2, ← a3] at b1
      exact ⟨hn, (later_iff b2 hn hm b3 b4).2 b1⟩
    · rintro ⟨hn, hL⟩
      refine ⟨⟨hn, hL.1⟩, ?_⟩
      show K A {b | b.firstTime {g A} < b.firstTime {g' A}} = 1
      refine (prob_compl_eq_zero_iff (measurable_prodMk_left hD)).1 ?_
      show ∀ᵐ b ∂K A, b.firstTime {g A} < b.firstTime {g' A}
      filter_upwards [ae_moves a1, gate_once (heldPar_good hp j) a1 hpr (hb₁ n hn), gate_once (heldPar_good hp j) a1 hpr (hb₁ m hL.1)] with b b2 b3 b4
      rw [← a2, ← a3]
      exact (later_iff b2 hn hL.1 b3 b4).1 hL
  exact null_pull (measurable_pr j).aemeasurable h0

/-- **The lens of the tip is measurable**, and so is the tip in its chart. -/
theorem tip_joint (hR : OrderedResampling p P) (j : Bool) (n : ℕ) {S : DirectedPair → Curve} (hS : AEMeasurable S P) :
    NullMeasurableSet {x : DirectedPair | n ∈ lensIdx (pr x j) ∧ TipIn (pr x j) n (S x)} P ∧
      AEMeasurable (fun x => tipAt (pr x j) n (S x)) (P.restrict {x : DirectedPair | n ∈ lensIdx (pr x j) ∧ TipIn (pr x j) n (S x)}) := by
  obtain ⟨h1, -, G, h3, h4⟩ := joint_chart hR j n
  have hGo := good_ta hR j
  have hv : AEMeasurable (fun x => (G x, (S x).finish)) P := h3.aemeasurable.prodMk (N17_2Ends.continuous_finish.measurable.comp_aemeasurable hS)
  have hiff : ∀ᵐ x ∂P, n ∈ lensIdx (pr x j) → (TipIn (pr x j) n (S x) ↔ ∃ z : Hs, pt (Complex.exp (G x z)) = (S x).finish) := by
    filter_upwards [h4, hGo] with x a b hn
    have h' : orderedLifts (heldLift (ta j x).1) (liftB (ta j x)) (ta j x) := b
    exact tip_iff (a hn) (N77_1Fin.Lin.lift_ok (N77_2Fin.core_of_ordered h') (lensAt_spec hn).1.1) _
  have hN : NullMeasurableSet {x : DirectedPair | n ∈ lensIdx (pr x j) ∧ TipIn (pr x j) n (S x)} P := by
    refine (h1.inter (hv.nullMeasurableSet_preimage (measurableSet_setOfPred.2 meas_reach))).congr ?_
    filter_upwards [hiff] with x hx
    exact propext (and_congr_right fun hn => (hx hn).symm)
  refine ⟨hN, ?_⟩
  have hv' := hv.mono_measure (Measure.restrict_le_self (s := {x : DirectedPair | n ∈ lensIdx (pr x j) ∧ TipIn (pr x j) n (S x)}))
  refine ((back_aem _).comp_aemeasurable hv').congr ?_
  filter_upwards [ae_restrict_mem₀ hN, ae_restrict_of_ae hiff, ae_restrict_of_ae h4, ae_restrict_of_ae hGo] with x a b c d
  obtain ⟨z, hz⟩ := (b a.1).1 a.2
  have h' : orderedLifts (heldLift (ta j x).1) (liftB (ta j x)) (ta j x) := d
  exact (tipAt_eq (c a.1) (N77_1Fin.Lin.proj_inj (N77_2Fin.core_of_ordered h') (lensAt_spec a.1).1.1).injOn hz).symm

end IGBlueprint.Lib.N78_Muf
