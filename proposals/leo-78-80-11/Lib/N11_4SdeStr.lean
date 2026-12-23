import IGBlueprint.Lib.N11_4SdePack
import IGBlueprint.Lib.N11_4SdeMeas

/-!
# Node 11.4, the walk side: one walk of one side of one copy

`quad_of_strand`: the data of the four parts for one strand give the reference law of the record, the kernel of the missing ends and
the good set, with the law of the walk, the bounds and the locality.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sde

open IGBlueprint IGBlueprint.Lib.N11_4

variable {A : Scheme}

instance run_finite (Φ : Strand A) (x y : Curve) : IsFiniteMeasure (Φ.run x y) := by
  have : IsProbabilityMeasure (Φ.p.sideKernel Φ.k Φ.s x) := N7_4Fin.sidek_prob x
  unfold Strand.run
  split_ifs <;> infer_instance

instance law₀_finite (Φ : Strand A) (x y : Curve) : IsFiniteMeasure (Φ.law₀ x y) := by unfold Strand.law₀; infer_instance
instance law₁_finite (Φ : Strand A) (x y : Curve) : IsFiniteMeasure (Φ.law₁ x y) := by unfold Strand.law₁; infer_instance

theorem measurableSet_test (Φ : Strand A) (hA : ∀ e, (A e).valid Φ.p e Φ.L) (y : Curve) : MeasurableSet (Φ.test y) := by
  unfold Strand.test
  split_ifs
  · exact measurableSet_firstTest hA _ _
  · exact measurable_prodMk_left (measurableSet_sideTest hA Φ.C Φ.s)

theorem measurable_ends (Φ : Strand A) : Measurable Φ.ends := by
  refine measurable_pi_iff.2 fun e => ?_
  unfold Strand.ends
  by_cases h : e = Φ.a
  · simp only [h, ite_true]; exact measurable_fst
  · simp only [h, ite_false]; exact measurable_rev_c.comp measurable_snd

/-- What the references give for one strand. -/
structure Serves (X : Quad) (Φ : Strand A) (M : ℝ) : Prop where
  hK : X.K = M
  law : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, ((Φ.run x y).restrict (Φ.test y)).map Φ.read =
    X.B (Φ.view x y).1 ⊗ₘ X.L.comap (Prod.mk (Φ.view x y)) measurable_prodMk_left
  full : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, ∀ᵐ r ∂X.B (Φ.view x y).1, (Φ.view x y, r) ∈ X.T
  low : ∀ x ∈ Φ.mids true, ∀ᵐ y ∂Φ.pre x, ∀ᵐ r ∂X.B (Φ.view x y).1,
    1/M * (1/M) * Real.exp (-(3 * M)) ≤ (X.L (Φ.view x y, r)).real univ

theorem quad_of_strand (Φ : Strand A) (hA : ∀ e, (A e).valid Φ.p e Φ.L) (hsub : Φ.mids true ⊆ Φ.mids false) {M : ℝ}
    (hM : 0 < M) {Q₁ : DepData} {Q₂ : MidData} {Q₃ : ArrData} {Q₄ : JoinData} (H₁ : DepHolds Q₁ Φ M)
    (H₂ : MidHolds Q₂ Φ M) (H₃ : ArrHolds Q₃ Φ M) (H₄ : JoinHolds Q₄ Φ) :
    ∃ X : Quad, Serves X Φ M ∧ ∀ R ε : ℝ, 0 ≤ ε → DepNear Q₁ Φ R ε → MidNear Q₂ Φ R ε → ArrNear Q₃ Φ R ε → JoinNear Q₄ Φ R →
      ∀ z ∈ X.T, ∀ t ∈ X.T, z.1.2 = t.1.2 → Φ.Match R z.1.1 t.1.1 z.2 t.2 →
        tv (X.L z) (X.L t) ≤ Real.exp (3 * M) * |3 * ε| := by
  -- the good version of the first log factor
  set ν : Kernel View (Curve × Curve) := (Q₁.β.comap Prod.fst measurable_fst) ⊗ₖ Q₁.E with hν
  have νe : ∀ v, ν v = Q₁.ref v := fun v => by
    rw [hν, Kernel.compProd_apply_eq_compProd_sectR]; rfl
  obtain ⟨d, dm, db, de, dn⟩ := N11_4Rdd2.canon ν Q₁.g Q₁.meas hM H₁.bdd
  let X : Quad :=
    { Q₁ := Q₁, Q₂ := Q₂, Q₃ := Q₃, Q₄ := Q₄, d := d, en := Φ.ends, K := M, md := dm, me := measurable_ends Φ, b₁ := db,
      b₂ := H₂.bdd, b₃ := H₃.bdd, one₁ := H₁.mass, one₃ := H₃.mass }
  have mg₂ := Q₂.meas
  have mg₃ := Q₃.meas
  have bd : ∀ {r : ℝ}, |r| ≤ M → ENNReal.ofReal (Real.exp r) ≤ ENNReal.ofReal (Real.exp M) := fun h =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((le_abs_self _).trans h))
  have fmd : ∀ v, IsFiniteKernel (Q₂.ker v) := fun v =>
    Kernel.isFiniteKernel_withDensity_of_bounded _ (B := ENNReal.ofReal (Real.exp M)) ENNReal.ofReal_ne_top
      fun u m => bd (H₂.bdd _)
  have far : ∀ v, IsFiniteKernel (Q₃.ker v) := fun v =>
    Kernel.isFiniteKernel_withDensity_of_bounded _ (B := ENNReal.ofReal (Real.exp M)) ENNReal.ofReal_ne_top
      fun u m => bd (H₃.bdd _)
  -- the true pieces in one environment
  have four : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, Four (Q₁.β (Φ.view x y).1)
      (Q₁.E.comap (Prod.mk (Φ.view x y)) measurable_prodMk_left) (Q₂.R.comap (Prod.mk (Φ.view x y).1) measurable_prodMk_left)
      (Q₃.E.comap (Prod.mk (Φ.view x y)) measurable_prodMk_left)
      (fun u => ENNReal.ofReal (Real.exp (d (Φ.view x y, u))))
      (fun t => ENNReal.ofReal (Real.exp (Q₂.g ((Φ.view x y, t.1), t.2))))
      (fun t => ENNReal.ofReal (Real.exp (Q₃.g (((Φ.view x y, t.1.1), t.1.2), t.2))))
      (Φ.law₀ x y) (Q₂.ker (Φ.view x y)) (Q₃.ker (Φ.view x y)) := by
    intro x hx
    filter_upwards [H₁.law x hx] with y h1
    refine ⟨by fun_prop, by fun_prop, by fun_prop, fun u => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne',
      fun u => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ?_, fun u => ?_, fun z => ?_⟩
    · refine h1.trans (withDensity_congr_ae ?_)
      have := de (Φ.view x y)
      rw [νe] at this
      filter_upwards [this] with u hu
      show ENNReal.ofReal (Real.exp (Q₁.g (Φ.view x y, u))) = ENNReal.ofReal (Real.exp (d (Φ.view x y, u)))
      rw [hu]
    · unfold MidData.ker
      rw [Kernel.withDensity_apply _ (by unfold Function.uncurry; fun_prop)]
      rfl
    · unfold ArrData.ker
      rw [Kernel.withDensity_apply _ (by unfold Function.uncurry; fun_prop)]
      rfl
  have rd : ∀ (w : Curve × Curve) (t : Curve × Curve), (w, t) ∈ Q₄.Ch → Q₄.ps (t.1.join t.2) = t := fun w t ht =>
    H₄.inv w t.1 t.2 ht
  have hgl : Measurable fun t : Curve × Curve => t.1.join t.2 := CurveMeas.measurable_join
  -- almost sure facts on the record, from facts on crossing and arc
  have pull : ∀ (w : Curve × Curve) {P : Set Curve}, MeasurableSet P →
      (∀ᵐ q ∂Q₁.β w, ∀ᵐ m ∂Q₂.R (w, q), (w, (q, m)) ∈ Q₄.Ch → q.join m ∈ P) → ∀ᵐ r ∂X.B w, r ∈ P := by
    intro w P hP h
    have hC : MeasurableSet {t : Curve × Curve | (w, t) ∈ Q₄.Ch} := measurable_prodMk_left Q₄.measCh
    rw [X.B_apply]
    refine (ae_map_iff (p := fun r => r ∈ P) hgl.aemeasurable hP).2 ((ae_restrict_iff' hC).2 ?_)
    have hm : MeasurableSet {t : Curve × Curve | t ∈ {t : Curve × Curve | (w, t) ∈ Q₄.Ch} → t.1.join t.2 ∈ P} :=
      hC.imp (hP.preimage hgl)
    exact (Measure.ae_compProd_iff hm).2 h
  refine ⟨X, ⟨rfl, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · filter_upwards [four x hx, H₂.law x hx, H₃.law x hx, H₄.meas x hx, H₄.test x hx, H₄.read x hx] with y hf h2 h3 h4 h5 h6
    set v := Φ.view x y with hv
    have := fmd v
    have := far v
    set S : Set (((Curve × Curve) × Curve) × Curve) := {z | (v.1, (z.1.1.1, z.1.2)) ∈ Q₄.Ch} with hS
    have mS : MeasurableSet S := Q₄.measCh.preimage (by fun_prop)
    set Θ : ((Curve × Curve) × Curve) × Curve → Curve × Ends :=
      fun z => (z.1.1.1.join z.1.2, Φ.ends (z.1.1.2, z.2)) with hΘ
    have mΘ : Measurable Θ := (hgl.comp (f := fun z : ((Curve × Curve) × Curve) × Curve => (z.1.1.1, z.1.2))
      (by fun_prop)).prodMk ((measurable_ends Φ).comp (by fun_prop))
    have pm : AEMeasurable Φ.pieces ((Φ.run x y).restrict {c | Φ.Arr y c}) := h4.restrict
    have mt := measurableSet_test Φ hA y
    have e1 : ((Φ.run x y).restrict (Φ.test y)).map Φ.read = ((Φ.run x y).restrict (Φ.test y)).map (Θ ∘ Φ.pieces) :=
      Measure.map_congr ((ae_restrict_iff' mt).2 h6)
    have e2 : (Φ.run x y).restrict (Φ.test y) = ((Φ.run x y).restrict {c | Φ.Arr y c}).restrict (Φ.pieces ⁻¹' S) := by
      rw [Measure.restrict_restrict₀ (pm.nullMeasurable mS)]
      refine Measure.restrict_congr_set ?_
      filter_upwards [h5] with c hc
      exact propext (hc.trans and_comm)
    have e3 : ((Φ.run x y).restrict {c | Φ.Arr y c}).map Φ.pieces = (Φ.law₀ x y ⊗ₘ Q₂.ker v) ⊗ₘ Q₃.ker v := by
      rw [← h2, ← h3]; rfl
    rw [e1, e2, ← AEMeasurable.map_map_of_aemeasurable mΘ.aemeasurable pm.restrict,
      ← Measure.restrict_map_of_aemeasurable pm mS, e3]
    have key := hf.four_law (gl := fun t => t.1.join t.2) hgl (ps := Q₄.ps) (measurable_ends Φ)
      (Ch := {t | (v.1, t) ∈ Q₄.Ch}) (measurable_prodMk_left Q₄.measCh) (fun t ht => rd _ t ht)
      (X.L.comap (Prod.mk v) measurable_prodMk_left) (fun r F hF => X.L_lintegral (v, r) F hF)
    rw [X.B_apply]
    exact key
  · filter_upwards [four x hx, H₂.law x hx, H₁.mem x hx, H₂.full x hx, H₃.full x hx] with y hf h2 h3 h4 h5
    have := fmd (Φ.view x y)
    rw [h2] at h4 h5
    have k := hf.four_ae (T := {z | ((Φ.view x y, z.1), z.2) ∈ Q₂.T ∩ Q₃.T})
      ((Q₂.measT.inter Q₃.measT).preimage (by fun_prop)) (h4.and h5)
    refine pull _ (X.meas_T.preimage measurable_prodMk_left) (k.mono fun q hq => hq.mono fun m hm hc => ?_)
    have e : Q₄.ps (q.join m) = (q, m) := rd _ _ hc
    refine ⟨?_, ?_, h3, ?_⟩
    · show ((Φ.view x y).1, Q₄.ps (q.join m)) ∈ Q₄.Ch
      rw [e]; exact hc
    · show (Q₄.ps (q.join m)).1.join (Q₄.ps (q.join m)).2 = q.join m
      rw [e]
    · show ∀ᵐ o ∂Q₁.E (Φ.view x y, (Q₄.ps (q.join m)).1),
        ((Φ.view x y, ((Q₄.ps (q.join m)).1, o)), (Q₄.ps (q.join m)).2) ∈ Q₂.T ∩ Q₃.T
      rw [e]; exact hm
  · have hx' := hsub hx
    filter_upwards [four x hx', H₂.law x hx', H₁.low x hx, H₃.low x hx] with y hf h2 h3 h4
    have := fmd (Φ.view x y)
    rw [h2] at h4
    have mr : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (κ : Kernel α β), Measurable fun a => (κ a).real univ :=
      fun κ => (κ.measurable_coe MeasurableSet.univ).ennreal_toReal
    have k := hf.four_ae (T := {z | 1/M ≤ (Q₃.E (Φ.view x y, (z.1.1, z.2))).real univ})
      (measurableSet_le measurable_const ((mr Q₃.E).comp (by fun_prop))) h4
    refine pull _ (measurableSet_le measurable_const ((mr X.L).comp measurable_prodMk_left)) ?_
    filter_upwards [k, h3] with q hq h3
    filter_upwards [hq] with m hm hc
    have e : Q₄.ps (q.join m) = (q, m) := rd _ _ hc
    have hne : Q₁.E (Φ.view x y, q) ≠ 0 := by
      intro h0
      rw [h0, measureReal_def] at h3
      have : 0 < 1/M := one_div_pos.2 hM
      simp at h3
      linarith [inv_pos.2 hM]
    have : (ae (Q₁.E (Φ.view x y, q))).NeBot := ae_neBot.2 hne
    have hm' : ∀ᵐ _o ∂Q₁.E (Φ.view x y, q), 1/M ≤ (Q₃.E (Φ.view x y, (q, m))).real univ := hm
    obtain ⟨-, h5⟩ := hm'.exists
    refine X.le_mass (z := (Φ.view x y, q.join m)) (one_div_pos.2 hM).le ?_ ?_
    · show _ ≤ (Q₁.E (Φ.view x y, (Q₄.ps (q.join m)).1)).real univ
      rw [e]; exact h3
    · show _ ≤ (Q₃.E (Φ.view x y, Q₄.ps (q.join m))).real univ
      rw [e]; exact h5
  · intro R ε hε n₁ n₂ n₃ n₄ z hz t ht he hm
    refine X.near (fun v hv v' hv' h1 h2 => ?_) n₂ n₃ n₄ hz ht he hm
    obtain ⟨k1, k2, k3⟩ := n₁ v hv v' hv' h1 h2
    refine ⟨k2, dn v v' ε hε ?_ (by rw [νe]; exact k3)⟩
    rw [νe, νe]
    unfold DepData.ref
    rw [← k1]
    congr 1
    ext q : 1
    exact k2 q

end IGBlueprint.Lib.N11_4Sde
