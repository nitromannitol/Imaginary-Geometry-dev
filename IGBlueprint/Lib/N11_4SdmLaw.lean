import IGBlueprint.Lib.N11_4SdmPar
import IGBlueprint.Lib.N11_4Rdm2Fam

/-! # Node 11.4, the middle of a walk: the laws in one gate

`ob k δ C t K`: the law in the gate (made tall) of the side `t` of the comparison `C`, for the law `K` of the field. `obs_near`, `obs_pair`: `SeenNear` and
`PairStep` for two comparisons with one gate at the same place. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_1FinAff (af Pos)
open IGBlueprint.Lib.N11_1Wid (tallC tallP tallC_valid tall_law place_tall sig_center sig wd wd_eq hb_of sig_edge)
open IGBlueprint.Lib.Wid (Tall Hh)
open IGBlueprint.Lib.Wid.N11_1FinDefs (Row obs initial measurable_obs)
open IGBlueprint.Lib.Wid.N11_1Rep (Law)

/-! ### Tilts -/

section tilt
variable {Y : Type} [MeasurableSpace Y] {μ₀ μ₁ ν₀ ν₁ : Measure Y} {x : ℝ}

theorem dens_inv {μ : Measure Y} {D : Y → ℝ≥0∞} (hD : Pos D) : (μ.withDensity D).withDensity (fun y => (D y)⁻¹) = μ := by
  refine (withDensity_mul μ hD.1 (g := fun y => (D y)⁻¹) hD.1.inv).symm.trans ?_
  have : D * (fun y => (D y)⁻¹) = 1 := funext fun y => ENNReal.mul_inv_cancel (hD.2 y).1 (hD.2 y).2
  rw [this, withDensity_one]

/-- The two worlds exchanged. -/
theorem Tilt.symm' (h1 : ν₁ ≪ μ₁) {D : Y → ℝ≥0∞} (hD : Pos D) (h2 : μ₁ = μ₀.withDensity D)
    (h3 : ENNReal.ofReal (Real.exp x) • ν₁ = ν₀.withDensity D) : Tilt μ₁ μ₀ ν₁ ν₀ (-x) := by
  refine ⟨h1, fun y => (D y)⁻¹, hD.inv, by rw [h2, dens_inv hD], ?_⟩
  have h4 : ν₀ = ENNReal.ofReal (Real.exp x) • ν₁.withDensity fun y => (D y)⁻¹ := by
    rw [← withDensity_smul_measure, h3, dens_inv hD]
  rw [h4, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_smul]

theorem Tilt.refl' {μ : Measure Y} : Tilt μ μ μ μ 0 :=
  ⟨Measure.AbsolutelyContinuous.rfl, 1, ⟨measurable_one, fun _ => ⟨one_ne_zero, ENNReal.one_ne_top⟩⟩, withDensity_one.symm,
    by rw [Real.exp_zero, ENNReal.ofReal_one, one_smul, withDensity_one]⟩

/-- After the stage nothing changes any more. -/
theorem Tilt.last (h : Tilt μ₀ μ₁ ν₀ ν₁ x) : Tilt ν₀ ν₁ ν₀ ν₁ 0 := by
  obtain ⟨-, D, hD, -, h2⟩ := h
  have hc : ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (Real.exp x) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  have h0 : ENNReal.ofReal (Real.exp (-x)) ≠ 0 := by simpa using Real.exp_pos _
  have e : ν₁ = ν₀.withDensity fun y => ENNReal.ofReal (Real.exp (-x)) * D y := by
    have := (withDensity_smul (μ := ν₀) (ENNReal.ofReal (Real.exp (-x))) hD.1)
    refine Eq.trans ?_ this.symm
    rw [← h2, smul_smul, hc, one_smul]
  exact ⟨Measure.AbsolutelyContinuous.rfl, _, ⟨hD.1.const_mul _, fun y => ⟨mul_ne_zero h0 (hD.2 y).1, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hD.2 y).2⟩⟩, e,
    by rw [Real.exp_zero, ENNReal.ofReal_one, one_smul]; exact e⟩

end tilt

/-! ### The laws in the gate -/

section gate
variable [Tall] {k δ B : ℝ} {N : ℕ}

/-- The law in the gate. -/
def ob (k δ : ℝ) (C : Comparison 1) (t : Bool) (K : Measure HField) : Measure (Row 1) := K.map (obs k ((tallC C δ).A t))

/-- The law of the field in the gate before the curve. -/
def ini₀ (k δ : ℝ) (C : Comparison 1) (t : Bool) : Measure (Row 1) := ob k δ C t (((tallC C δ).A t).d.w.field k)

variable (hH : Hh * min δ 1 = 1) (hδ : 0 < δ)
include hH hδ

theorem tval' {C : Comparison 1} (hC : Comparison.validW C N B δ) (t : Bool) : ((tallC C δ).A t).valid N B (δ / Hh) :=
  (tallC_valid hH hδ (N11_3Rmu.valid'_of hδ hC)).2.2.2.1 t

theorem law_zero (hk : ordinary k) {C : Comparison 1} (hC : Comparison.validW C N B δ) (t : Bool) :
    Law k ((tallC C δ).A t) (Curve.const (pt 0)) (((tallC C δ).A t).d.w.field k) (((tallC C δ).A t).d.w.mean k) :=
  (Wid.N11_1Rep.all.read Wid.N11_1Rep.all.conv k (δ/Hh) B 1 N hk (div_pos hδ Wid.Hh_pos) _ N11_1Rep.never (tval' hH hδ hC t) N11_1Rep.never_valid).2.2.1

theorem prob_ob {C : Comparison 1} (hC : Comparison.validW C N B δ) {t : Bool} {e : Curve} {K : Measure HField} {m : ℂ → ℝ}
    (h : Law k ((tallC C δ).A t) e K m) : IsProbabilityMeasure (ob k δ C t K) := by
  have := h.prob
  exact (Measure.isProbabilityMeasure_map_iff (measurable_obs (tval' hH hδ hC t)).aemeasurable).2 this

omit [Tall] hH in
/-- All sides have the gate at the same place, with the same readings. -/
theorem side_place {C C' : Comparison 1} (hC : Comparison.validW C N B δ) (hC' : Comparison.validW C' N B δ)
    (hp : EqOn (C.before.place 0) (C'.before.place 0) withRails) (t t' : Bool) :
    EqOn ((C.A t).place 0) ((C'.A t').place 0) withRails := by
  have key : ∀ {E : Comparison 1}, Comparison.validW E N B δ → ∀ t, EqOn ((E.A t).place 0) (E.before.place 0) withRails := fun hE t => by
    cases t
    exacts [fun _ _ => rfl, ((N11_3Rmu.valid'_of hδ hE).2.2.2.2.1 0).symm]
  exact fun q hq => (key hC t hq).trans ((hp hq).trans (key hC' t' hq).symm)

omit [Tall] hH in
theorem side_read {C C' : Comparison 1} (hC : Comparison.validW C N B δ) (hC' : Comparison.validW C' N B δ)
    (hr : ∀ q ∈ withRails \ rect, C.before.d.sameReading C'.before.d (C.before.gate 0 q) (C'.before.gate 0 q)) (t t' : Bool) :
    ∀ q ∈ withRails \ rect, (C.A t).d.sameReading (C'.A t').d ((C.A t).gate 0 q) ((C'.A t').gate 0 q) := by
  intro q hq
  have bdr : ∀ {E : Comparison 1}, Comparison.validW E N B δ → E.before.gate 0 q ∈ closure half ∧ E.before.gate 0 q ∉ half := fun {E} hE => by
    obtain ⟨-, -, -, h4, -⟩ := (N11_3Rmu.valid'_of hδ hE).2.2.2.1 false |>.2.2.1 0
    obtain ⟨s, x, -, e, -⟩ := h4 q hq
    have e' : E.before.gate 0 q = realPt x := e
    rw [e']
    exact ⟨N2_9.realPt_mem_closure_half x, N15_6P.realPt_not_half x⟩
  have key : ∀ {E : Comparison 1}, Comparison.validW E N B δ → ∀ t, (E.A t).d.sameReading E.before.d ((E.A t).gate 0 q) (E.before.gate 0 q) := fun hE t => by
    cases t
    · exact N11_4Ext.sameReading_boundary _ (bdr hE).1 (bdr hE).2
    · exact N11_3Fin.sameReading_symm ((N11_3Rmu.valid'_of hδ hE).2.2.2.2.2 0 q hq)
  exact N11_3Fin.sameReading_trans (N11_3Fin.sameReading_trans (key hC t) (hr q hq)) (N11_3Fin.sameReading_symm (key hC' t'))

/-- `SeenNear` for comparisons. -/
theorem obs_near (H : SeenNear) (hk : ordinary k) (hB : 0 < B) (N : ℕ) {η : ℝ} (hη : 0 < η) : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ C C' : Comparison 1,
    Comparison.validW C N B δ → Comparison.validW C' N B δ → EqOn (C.before.place 0) (C'.before.place 0) withRails → ∀ t (e e' : Curve),
      Twn k (C.before.place 0 rCenter) R (C.A t).d ((C.A t).physical e) (C'.A t).d ((C'.A t).physical e') →
        ∀ K K' m m', Law k ((tallC C δ).A t) e K m → Law k ((tallC C' δ).A t) e' K' m' → 1 - η ≤ af (ob k δ C t K) (ob k δ C' t K') := by
  obtain ⟨R₀, h0, h⟩ := H k (δ/Hh) B N hk (div_pos hδ Wid.Hh_pos) hB η hη
  refine ⟨R₀, h0, fun R hR C C' hC hC' hp t e e' tw K K' m m' l l' => ?_⟩
  have vC := (N11_3Rmu.valid'_of hδ hC).2.2.2.1 t
  have vC' := (N11_3Rmu.valid'_of hδ hC').2.2.2.1 t
  refine h R hR _ _ (tval' hH hδ hC t) (tval' hH hδ hC' t) (place_tall hH hδ vC vC' (side_place hδ hC hC' hp t t)) e e' ?_ K K' m m' l l'
  have c : ((tallC C δ).A t).place 0 Wid.rCenter = C.before.place 0 rCenter := by
    show (C.A t).place 0 (sig _ Wid.rCenter) = _
    rw [sig_center]
    have hm : rCenter ∈ withRails := by
      have := N11_1Wid.rCenter_rect
      exact ⟨this.1, this.2.1.le, this.2.2.le⟩
    exact side_place hδ hC hC (fun _ _ => rfl) t false hm
  rw [c]
  exact tw

/-- `PairStep` for comparisons. -/
theorem obs_pair (H : PairStep) (hk : ordinary k) (hB : 0 < B) (N : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ C C' : Comparison 1,
    Comparison.validW C N B δ → Comparison.validW C' N B δ → EqOn (C.before.place 0) (C'.before.place 0) withRails →
      (∀ q ∈ withRails \ rect, C.before.d.sameReading C'.before.d (C.before.gate 0 q) (C'.before.gate 0 q)) → ∀ t t' e e' K K' m m',
        Law k ((tallC C δ).A t) e K m → Law k ((tallC C' δ).A t') e' K' m' →
          Equivalent (ob k δ C t K) (ob k δ C' t' K') ∧ c ≤ af (ob k δ C t K) (ob k δ C' t' K') := by
  obtain ⟨c, h0, h⟩ := H k (δ/Hh) B N hk (div_pos hδ Wid.Hh_pos) hB
  refine ⟨c, h0, fun C C' hC hC' hp hr t t' e e' K K' m m' l l' => ?_⟩
  have vC := (N11_3Rmu.valid'_of hδ hC).2.2.2.1 t
  have vC' := (N11_3Rmu.valid'_of hδ hC').2.2.2.1 t'
  have pl := side_place hδ hC hC' hp t t'
  refine h _ _ (tval' hH hδ hC t) (tval' hH hδ hC' t') (place_tall hH hδ vC vC' pl) (fun z hz => ?_) e e' K K' m m' l l'
  show (C.A t).d.sameReading (C'.A t').d ((C.A t).gate 0 (sig (wd (C.A t) δ 0) z)) ((C'.A t').gate 0 (sig (wd (C'.A t') δ 0) z))
  rw [← wd_eq hδ vC vC' pl]
  exact side_read hδ hC hC' hr t t' _ (sig_edge (hb_of hH vC 0) hz)

/-- The constant record. -/
theorem phys_const {C : Comparison 1} (hC : Comparison.validW C N B δ) (t : Bool) :
    (C.A t).physical (Curve.const (pt 0)) = Curve.const (C.A t).d.launch :=
  N10_10Fin.map_const fun p hp => by
    rw [DefectA06.trace_const] at hp
    obtain rfl : p = pt 0 := hp
    have := Wid.N11_1Rep.core_zero (tval' hH hδ hC t)
    show (C.A t).d.f ((C.A t).core (pt 0)) = _
    rw [show (C.A t).core (pt 0) = pt 0 from this]; rfl

omit [Tall] hH in
/-- The two sides have one common chart. -/
theorem phys_alt {C : Comparison 1} (hC : Comparison.validW C N B δ) {e : Curve} (he : e.trace ⊆ closure half) (t : Bool) :
    (C.A t).physical e = C.before.physical e := by
  cases t
  · rfl
  · exact CurveMapCongr.map_congr fun q hq => ((N11_3Rmu.valid'_of hδ hC).2.2.1.1 (he hq)).symm

theorem launch_alt {C : Comparison 1} (hC : Comparison.validW C N B δ) (t : Bool) : (C.A t).d.launch = C.before.d.launch := by
  have h := phys_alt hδ hC (e := Curve.const (pt 0)) (by rw [DefectA06.trace_const]; exact singleton_subset_iff.2 zero_edge.1) t
  rw [phys_const hH hδ hC t, show C.before.physical (Curve.const (pt 0)) = Curve.const C.before.d.launch from phys_const hH hδ hC false] at h
  have h2 := congrArg Curve.trace h
  rw [DefectA06.trace_const, DefectA06.trace_const] at h2
  exact singleton_injective h2

end gate

end IGBlueprint.Lib.N11_4Sdm
