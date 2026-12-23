import IGBlueprint.Lib.N11_4Rdm2Defs
import IGBlueprint.Lib.N11_4FitChart
import IGBlueprint.Lib.DefectA06Cut
import IGBlueprint.Lib.N10_10FinView
import IGBlueprint.Lib.N11_1WidRTop

/-! # Node 11.4: 11.1 for a Borel family of comparisons

`famStep`: from `NearOrd` and `FacFull`: for a Borel family `C z` whose laws are kernels there are a Borel log density `g (z, e)` and an
analytic good set `G` with full measure; `g` is bounded on `G` by a constant, and is close at two points of `G` which are `TwinAt` in both
partitions. The constants depend on `k δ B n N` only. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_1FinAff (af af_le_one af_comm)
open IGBlueprint.Lib.N11_1FinDefs (af_triangle)
open IGBlueprint.Lib.N11_1Rep (log_close never never_valid)
open IGBlueprint.Lib.N11_1Wid (tallC tallP tallC_valid tall_law tall_nearby place_tall sig_center)
open IGBlueprint.Lib.Wid (Tall Hh)

variable {n N : ℕ} {k δ B : ℝ}

theorem const_match {Z : Region} {a b : Sph} (h : a ∈ Z ∨ b ∈ Z → a = b) : OrderedMatch Z (Curve.const a) (Curve.const b) := by
  have e : ∀ (q : Sph) (t : unitInterval), (Curve.const q).rep t = q := fun q t => by
    have h1 : (Curve.const q).run (t : ℝ) = (Curve.const q).rep t := dite_eq_left t.2
    have h2 : (Curve.const q).run (t : ℝ) ∈ (Curve.const q).trace := ⟨t, t.2, rfl⟩
    rw [DefectA06.trace_const, h1] at h2
    exact h2
  exact ⟨OrderIso.refl _, fun t ht => by rw [e, e] at *; exact h ht⟩

theorem zero_edge : pt 0 ∈ closure half \ half := by
  refine ⟨zero_mem_closure_half, ?_⟩
  rintro ⟨z, hz, e⟩
  have h1 : z = 0 := OnePoint.coe_injective e
  rw [h1] at hz
  exact lt_irrefl _ (show (0:ℝ) < (0:ℂ).im from hz)

theorem reading_zero {a b : ChordData} {v : Sph} (h : a.sameReading b (pt 0) v) : v = pt 0 := by
  rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨s, x, hx, y, -, h, -⟩
  · exact absurd h (OnePoint.coe_ne_infty _)
  · exact h
  · have h1 : (0 : ℂ) = (x : ℂ) := OnePoint.coe_injective h
    have h2 : x = 0 := by exact_mod_cast h1.symm
    rw [h2] at hx
    exact absurd (show 0 < s.sign * 0 from hx) (by simp)

/-- Agreeing chords have the same launch, if one of the two is in the window. -/
theorem launch_eq {a b : ChordData} {Z : Region} (h : a.agrees b Z) (hz : a.f (pt 0) ∈ Z ∨ b.f (pt 0) ∈ Z) :
    a.f (pt 0) = b.f (pt 0) := by
  rcases hz with hz | hz
  · obtain ⟨v, -, h1, h2, -⟩ := h.2.1 _ zero_edge hz
    rw [h1, reading_zero h2]
  · obtain ⟨v, -, h1, h2, -⟩ := h.2.2 _ zero_edge hz
    rw [h1, reading_zero h2]

/-- Twins stay twins at the constant record. -/
theorem TwinTall.zero [Tall] {R : ℝ} {P P' : Wid.Partition n} (hP : P.valid N B δ) (hP' : P'.valid N B δ) {e e' : Curve}
    (h : TwinTall R P P' e e') : TwinTall R P P' (Curve.const (pt 0)) (Curve.const (pt 0)) := by
  refine ⟨h.place, h.agree, h.order, fun i => ?_⟩
  have c : ∀ {Q : Wid.Partition n}, Q.valid N B δ → Q.physical (Curve.const (pt 0)) = Curve.const (Q.d.f (pt 0)) := fun {Q} hQ =>
    N10_10Fin.map_const fun p hp => by
      rw [DefectA06.trace_const] at hp
      obtain rfl : p = pt 0 := hp
      rw [Function.comp_apply, Wid.N11_1Rep.core_zero hQ]
  rw [c hP, c hP']
  exact const_match fun hz => launch_eq h.agree (hz.imp (fun x => mem_iUnion.2 ⟨i, x⟩) fun x => mem_iUnion.2 ⟨i, x⟩)

/-- Twins are twins for the tall gates. -/
theorem TwinAt.tall [Tall] (hH : Hh * min δ 1 = 1) (hδ : 0 < δ) {C E : Comparison n} (hC : Comparison.validW C N B δ)
    (hE : Comparison.validW E N B δ) {R : ℝ} {t : Bool} {e e' : Curve} (h : TwinAt R (C.A t) (E.A t) e e') :
    TwinTall R ((tallC C δ).A t) ((tallC E δ).A t) e e' := by
  have vC := (N11_3Rmu.valid'_of hδ hC).2.2.2.1 t
  have vE := (N11_3Rmu.valid'_of hδ hE).2.2.2.1 t
  have w : ∀ i, level (((tallC C δ).A t).place i Wid.rCenter) = level ((C.A t).place i rCenter) := fun i => by
    show level ((C.A t).place i (N11_1Wid.sig _ Wid.rCenter)) = _
    rw [sig_center]
  refine ⟨fun i => place_tall hH hδ vC vE (h.place i), ?_, fun i => ?_, fun i => ?_⟩
  · have := h.agree
    rw [← tall_nearby (C.A t) (b := N11_1Wid.wd (C.A t) δ)] at this
    exact this
  · rw [w]; exact h.order i
  · rw [w]; exact h.arc i

/-- **11.1 for a Borel family.** -/
theorem famStep (H₁ : NearOrd) (H₂ : FacFull) (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (n N : ℕ) :
    ∃ (M : ℝ) (Rad : ℝ → ℝ), 0 < M ∧ (∀ ε, 0 < ε → 0 < Rad ε) ∧
      ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (V : Set Z) (C : Z → Comparison n), Ana V →
        (∀ z ∈ V, Comparison.validW (C z) N B δ) → Fam V C → ∀ (R₀ R₁ : Kernel Z Curve) [IsFiniteKernel R₀] [IsFiniteKernel R₁],
        (∀ z ∈ V, (C z).law k false = R₀ z) → (∀ z ∈ V, (C z).law k true = R₁ z) →
        ∃ (g : Z × Curve → ℝ) (G : Set (Z × Curve)), Measurable g ∧ Ana G ∧
          (∀ y ∈ G, y.1 ∈ V ∧ |g y| ≤ M ∧ y.2.trace ⊆ closure half) ∧
          (∀ z ∈ V, logDensity ((C z).law k true) ((C z).law k false) fun e => g (z, e)) ∧
          (∀ z ∈ V, ∀ᵐ e ∂(C z).law k false, (z, e) ∈ G) ∧
          ∀ ε : ℝ, 0 < ε → ∀ y ∈ G, ∀ y' ∈ G, (∀ t, TwinAt (Rad ε) ((C y.1).A t) ((C y'.1).A t) y.2 y'.2) → |g y - g y'| ≤ ε := by
  have h0 : 0 < min δ 1 := lt_min hδ one_pos
  let _ : Tall := ⟨1 / min δ 1, (one_le_div h0).2 (min_le_right _ _)⟩
  have hH : Hh * min δ 1 = 1 := one_div_mul_cancel h0.ne'
  have hH0 : 0 < Hh := Wid.Hh_pos
  have hδ' : 0 < δ / Hh := div_pos hδ hH0
  have H := Wid.N11_1Rep.all
  obtain ⟨c, hc, hcu⟩ := H.unif H.start k (δ/Hh) B n N hk hδ' hB
  have hη : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ 4 * (2 * √(2 * η) / c) ≤ ε := fun ε hε => by
    refine ⟨(ε * c / 16) ^ 2 / 2, by positivity, ?_⟩
    rw [mul_div_cancel₀ _ (two_ne_zero), Real.sqrt_sq (by positivity)]
    rw [show 4 * (2 * (ε * c / 16) / c) = ε / 2 by field_simp; norm_num]
    linarith
  have hR : ∀ ε : ℝ, ∃ R : ℝ, 0 < ε → 0 < R ∧ ∃ η : ℝ, 0 < η ∧ 4 * (2 * √(2 * η) / c) ≤ ε ∧
      ∀ P P' : Wid.Partition n, P.valid N B (δ/Hh) → P'.valid N B (δ/Hh) → ∀ e e' : Curve, TwinTall R P P' e e' →
        ∀ K K' m m', Wid.N11_1Rep.Law k P e K m → Wid.N11_1Rep.Law k P' e' K' m' →
          1 - η ≤ af (K.map (Wid.N11_1FinDefs.obs k P)) (K'.map (Wid.N11_1FinDefs.obs k P')) := fun ε => by
    by_cases hε : 0 < ε
    · obtain ⟨η, h1, h2⟩ := hη ε hε
      obtain ⟨R, h3, h4⟩ := H₁ k (δ/Hh) B n N hk hδ' hB η h1
      exact ⟨R, fun _ => ⟨h3, η, h1, h2, h4⟩⟩
    · exact ⟨0, fun h => absurd h hε⟩
  choose Rad hRad using hR
  -- the initial laws, and the lower bounds
  have hZ : ∀ P : Wid.Partition n, P.valid N B (δ/Hh) →
      Wid.N11_1Rep.Law k P (Curve.const (pt 0)) (P.d.w.field k) (P.d.w.mean k) := fun P hP =>
    (H.read H.conv k (δ/Hh) B n N hk hδ' P never hP never_valid).2.2.1
  have low : ∀ (C : Comparison n), Comparison.validW C N B δ → ∀ e x K m, Wid.N11_1Rep.Fac k (tallC C δ) e x K m →
      c ≤ af (Wid.N11_1FinDefs.initial k ((tallC C δ).A false)) ((K true).map (Wid.N11_1FinDefs.obs k ((tallC C δ).A true))) ∧
      c ≤ af (Wid.N11_1FinDefs.initial k ((tallC C δ).A true)) ((K false).map (Wid.N11_1FinDefs.obs k ((tallC C δ).A false))) :=
    fun C hC e x K m he => by
      have vC := tallC_valid hH hδ (N11_3Rmu.valid'_of hδ hC)
      have hv := vC.2.2.2.1
      refine ⟨hcu _ vC _ _ _ _ _ _ (hZ _ (hv false)) (he.1 true), ?_⟩
      rw [af_comm]
      exact hcu _ vC _ _ _ _ _ _ (he.1 false) (hZ _ (hv true))
  refine ⟨4 * (1 / c), Rad, by positivity, fun ε hε => (hRad ε hε).1, ?_⟩
  intro Z _ _ V C hV hC hF R₀ R₁ _ _ e₀ e₁
  -- the density
  let g : Z × Curve → ℝ := fun y => Real.log (Kernel.rnDeriv R₁ R₀ y.1 y.2).toReal
  have mg : Measurable g := Real.measurable_log.comp (Kernel.measurable_rnDeriv R₁ R₀).ennreal_toReal
  have hd : ∀ z ∈ V, logDensity ((C z).law k true) ((C z).law k false) fun e => g (z, e) := fun z hz => by
    obtain ⟨g', ok, K, m, hg', -⟩ := Wid.N11_1Rep.exists_ratio H hk hδ' (tallC_valid hH hδ (N11_3Rmu.valid'_of hδ (hC z hz)))
    rw [tall_law hH hδ (N11_3Rmu.valid'_of hδ (hC z hz)) hk, tall_law hH hδ (N11_3Rmu.valid'_of hδ (hC z hz)) hk] at hg'
    obtain ⟨a1, a2, a3⟩ := hg'
    refine ⟨mg.comp measurable_prodMk_left, a2, ?_⟩
    rw [e₀ z hz, e₁ z hz] at a3
    have b1 : (R₁ z).rnDeriv (R₀ z) =ᵐ[R₀ z] fun e => ENNReal.ofReal ((Real.exp ∘ g') e) := by
      rw [a3]
      exact Measure.rnDeriv_withDensity _ (Real.measurable_exp.comp a1).ennreal_ofReal
    have b2 := Kernel.rnDeriv_eq_rnDeriv_measure (κ := R₁) (η := R₀) (a := z)
    rw [e₀ z hz, e₁ z hz]
    refine a3.trans (withDensity_congr_ae ?_)
    filter_upwards [b1, b2] with e h1 h2
    show ENNReal.ofReal (Real.exp (g' e)) = ENNReal.ofReal (Real.exp (Real.log (Kernel.rnDeriv R₁ R₀ z e).toReal))
    rw [h2, h1, Function.comp_apply, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  obtain ⟨G, aG, hG, hfull⟩ := H₂ k δ B n N hk hδ hB hH Z V C hV hC hF g mg hd
  refine ⟨g, G, mg, aG, fun y hy => ?_, hd, hfull, fun ε hε y hy y' hy' ht => ?_⟩
  · obtain ⟨hz, K, m, hf⟩ := hG y hy
    have vC := tallC_valid hH hδ (N11_3Rmu.valid'_of hδ (hC _ hz))
    have hv := vC.2.2.2.1
    obtain ⟨l0, l1⟩ := low _ (hC _ hz) _ _ _ _ hf
    refine ⟨hz, ?_, (hf.1 false).half⟩
    have p := fun t => (hf.1 t).prob' (hv t)
    have z : ∀ t, IsProbabilityMeasure (Wid.N11_1FinDefs.initial k ((tallC (C y.1) δ).A t)) := fun t => (hZ _ (hv t)).prob' (hv t)
    have pt := p true; have pf := p false; have zt := z true; have zf := z false
    have u0 := af_le_one (Wid.N11_1FinDefs.initial k ((tallC (C y.1) δ).A false))
      ((K true).map (Wid.N11_1FinDefs.obs k ((tallC (C y.1) δ).A true)))
    have u1 := af_le_one (Wid.N11_1FinDefs.initial k ((tallC (C y.1) δ).A true))
      ((K false).map (Wid.N11_1FinDefs.obs k ((tallC (C y.1) δ).A false)))
    have := log_close (s := 1) (x' := 0) (a0' := 1) (a1' := 1) hc l0 l1 (l0.trans u0) (l0.trans u0)
      hf.2 (by simp) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    rwa [sub_zero] at this
  · obtain ⟨-, η, hη0, hη1, near⟩ := hRad ε hε
    obtain ⟨hz, K, m, hf⟩ := hG y hy
    obtain ⟨hz', K', m', hf'⟩ := hG y' hy'
    have hv := (tallC_valid hH hδ (N11_3Rmu.valid'_of hδ (hC _ hz))).2.2.2.1
    have hv' := (tallC_valid hH hδ (N11_3Rmu.valid'_of hδ (hC _ hz'))).2.2.2.1
    obtain ⟨l0, l1⟩ := low _ (hC _ hz) _ _ _ _ hf
    obtain ⟨l0', l1'⟩ := low _ (hC _ hz') _ _ _ _ hf'
    have p := fun t => (hf.1 t).prob' (hv t)
    have z : ∀ t, IsProbabilityMeasure (Wid.N11_1FinDefs.initial k ((tallC (C y.1) δ).A t)) := fun t => (hZ _ (hv t)).prob' (hv t)
    have p' := fun t => (hf'.1 t).prob' (hv' t)
    have z' : ∀ t, IsProbabilityMeasure (Wid.N11_1FinDefs.initial k ((tallC (C y'.1) δ).A t)) := fun t =>
      (hZ _ (hv' t)).prob' (hv' t)
    have p1 := p true; have p2 := p false; have p3 := z true; have p4 := z false
    have p5 := p' true; have p6 := p' false; have p7 := z' true; have p8 := z' false
    have tw := fun t => (ht t).tall hH hδ (hC _ hz) (hC _ hz')
    have q1 := fun t => near _ _ (hv t) (hv' t) _ _ (tw t) _ _ _ _ (hf.1 t) (hf'.1 t)
    have q0 := fun t => near _ _ (hv t) (hv' t) _ _ ((tw t).zero (hv t) (hv' t)) _ _ _ _ (hZ _ (hv t)) (hZ _ (hv' t))
    exact (log_close hc l0 l1 l0' l1' hf.2 hf'.2
      (af_triangle (q0 false) (q1 true)) (af_triangle (q0 true) (q1 false))).trans hη1

end IGBlueprint.Lib.N11_4Rdm2
