import IGBlueprint.Lib.N11_4SdmGat
import IGBlueprint.Lib.N1_1RestartJoin

/-! # Node 11.4, the middle of a walk: the records of a state

`Rk j z σ t K`: `K` is the law of the field for the side `t` of the comparison `C j z` after the record whose picture is `σ`. `rk_ini`: before the
stroke; `rk_fk`: after a good stroke. `Setup.close_rk`: records which are seen as twins from the gate have close laws; `Setup.low_rk`: a lower bound
for all records with the same key. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.N11_1Wid (tallC)
open IGBlueprint.Lib.Wid (Tall Hh)
open IGBlueprint.Lib.Wid.N11_1Rep (Law)

variable {A : Scheme}

/-! ### Paths -/

section paths
variable {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {σ m : Curve}

theorem join_ok (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hs : Stroke Φ z σ) : z.m.finish = σ.start := by
  rw [hs.start]
  cases hz : z.μ with
  | fresh =>
    obtain ⟨-, h1, h2⟩ := h.fresh hz
    have h3 : z.m.finish ∈ z.m.trace := mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
    rw [h1, DefectA06.trace_const] at h3
    rw [h2, h1]
    exact h3
  | launch => exact (h.launch hz).1.symm
  | idle => exact absurd hz hi

theorem Follow.joined (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hs : Stroke Φ z σ) (hf : Follow Φ z σ m) : (z.m.join σ).Prefix m := by
  rcases hf with ⟨-, rfl⟩ | ⟨w, h1, -, -, rfl⟩
  · exact N10_6.prefix_refl _
  · exact N10_9Fin.prefix_join ((N1_1.join_finish _ _ (join_ok h hi hs)).trans h1.symm)

theorem Follow.pre (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hs : Stroke Φ z σ) (hf : Follow Φ z σ m) : z.m.Prefix m :=
  StrongMarkov.prefix_trans (N10_9Fin.prefix_join (join_ok h hi hs)) (hf.joined h hi hs)

end paths

theorem Seat.congr {Φ : Strand A} {H : ℝ} {z : Pt} {j : Fin 3} {g g' : ℂ → Sph} (h : Seat Φ H z j g) (e : EqOn g g' withRails) : Seat Φ H z j g' := by
  have hr : rect ⊆ withRails := fun q hq => ⟨hq.1, hq.2.1.le, hq.2.2.le⟩
  have e1 : g' '' rect = g '' rect := image_congr fun q hq => (e (hr hq)).symm
  have e2 : g' '' withRails = g '' withRails := image_congr fun q hq => (e hq).symm
  refine ⟨h.cont.congr fun q hq => (e hq).symm, e1 ▸ h.inside, fun q hq => e hq ▸ h.near q hq, ?_, fun σ hσ => e2 ▸ h.off σ hσ, fun hj => ?_⟩
  swap
  · obtain ⟨K, k1, k2, k3, k4⟩ := h.past hj
    have e3 : g' '' transverse = g '' transverse := image_congr fun q hq => (e hq.1).symm
    exact ⟨K, k1, k2, e3 ▸ k3, k4⟩
  rcases h.rails with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨fun q hq h0 => e hq ▸ a q hq h0, fun q hq h0 => e hq ▸ b q hq h0⟩
  · exact Or.inr ⟨fun q hq h0 => e hq ▸ a q hq h0, fun q hq h0 => e hq ▸ b q hq h0⟩

/-! ### Uniform constants -/

/-- The conclusion of `obs_near` for one `R` and one `η`. -/
def NearAt [Tall] (k δ B : ℝ) (N : ℕ) (R η : ℝ) : Prop := ∀ C C' : Comparison 1,
    Comparison.validW C N B δ → Comparison.validW C' N B δ → EqOn (C.before.place 0) (C'.before.place 0) withRails → ∀ t (e e' : Curve),
      Twn k (C.before.place 0 rCenter) R (C.A t).d ((C.A t).physical e) (C'.A t).d ((C'.A t).physical e') →
        ∀ K K' m m', Law k ((tallC C δ).A t) e K m → Law k ((tallC C' δ).A t) e' K' m' → 1 - η ≤ af (ob k δ C t K) (ob k δ C' t K')

/-- The conclusion of `obs_pair` for one `c`. -/
def PairAt [Tall] (k δ B : ℝ) (N : ℕ) (c : ℝ) : Prop := ∀ C C' : Comparison 1,
    Comparison.validW C N B δ → Comparison.validW C' N B δ → EqOn (C.before.place 0) (C'.before.place 0) withRails →
      (∀ q ∈ withRails \ rect, C.before.d.sameReading C'.before.d (C.before.gate 0 q) (C'.before.gate 0 q)) → ∀ t t' e e' K K' m m',
        Law k ((tallC C δ).A t) e K m → Law k ((tallC C' δ).A t') e' K' m' →
          Equivalent (ob k δ C t K) (ob k δ C' t' K') ∧ c ≤ af (ob k δ C t K) (ob k δ C' t' K')

/-! ### Records -/

/-- The law of the field after the record with the picture `σ`. -/
def Rk [Tall] (k δ : ℝ) (C : Comparison 1) (σ : Curve) (t : Bool) (K : Measure HField) : Prop :=
  ∃ (e : Curve) (m : ℂ → ℝ), (C.A t).physical e = σ ∧ Law k ((tallC C δ).A t) e K m

section cap
variable [Tall] {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B δ H : ℝ} {C : Fin 3 → Pt → Comparison 1} {T : Fin 4 → Pt → Measure Curve}
  {Rf : Kernel (Ref × Curve) Curve} (hH : Hh * min δ 1 = 1) (hδ : 0 < δ) (h : CapOK Φ N₀ B₀ N B δ H C T Rf)
include hH hδ

theorem Rk.prob {C : Comparison 1} {k : ℝ} (hC : Comparison.validW C N B δ) {σ : Curve} {t : Bool} {K : Measure HField} (h : Rk k δ C σ t K) :
    IsProbabilityMeasure (ob k δ C t K) := by
  obtain ⟨e, m, -, hl⟩ := h
  exact prob_ob hH hδ hC hl

omit hH in
theorem Fk.rk {C : Comparison 1} {k : ℝ} (hC : Comparison.validW C N B δ) {σ : Curve} {x : ℝ} {KK : Bool → Measure HField} (h : Fk k δ C σ x KK) (t : Bool) :
    Rk k δ C σ t (KK t) := by
  obtain ⟨e, m, he, hs, hl, -⟩ := h
  exact ⟨e, m t, (phys_alt hδ hC he t).trans hs, hl t⟩

include h

/-- All domains of the chain have the same first point. -/
theorem cap_launch {z : Pt} (hz : Ready Φ N₀ B₀ z) {j : Fin 3} (hj : Act j z) (t : Bool) : ((C j z).A t).d.launch = z.d.launch := by
  have L : ∀ j, Act j z → ((C j z).A true).d.launch = (C j z).before.d.launch := fun j hj => launch_alt hH hδ (h.valid z hz j hj) true
  have a1 : Act 1 z := fun h => absurd h (by decide)
  have a2 : Act 2 z := fun h => absurd h (by decide)
  have k1 : (C 1 z).before.d.launch = z.d.launch := by
    have hd := h.dom z hz
    by_cases hf : z.μ = .fresh
    · rw [ite_eq_left hf] at hd
      rw [← h.next₀ z hz hf, ← hd]
      exact L 0 fun _ => hf
    · rw [ite_eq_right hf] at hd
      rw [hd]
  have k2 : (C 2 z).before.d.launch = z.d.launch := by
    rw [← h.next₁ z hz, ← k1]
    exact L 1 a1
  refine (launch_alt hH hδ (h.valid z hz j hj) t).trans ?_
  fin_cases j
  · have hd := h.dom z hz
    rw [ite_eq_left (hj rfl)] at hd
    exact congrArg _ hd
  · exact k1
  · exact k2

theorem rk_ini (hk : ordinary Φ.k) {z : Pt} (hz : Ready Φ N₀ B₀ z) {j : Fin 3} (hj : Act j z) (t : Bool) :
    Rk Φ.k δ (C j z) (Curve.const z.d.launch) t (((tallC (C j z) δ).A t).d.w.field Φ.k) :=
  ⟨_, _, by rw [phys_const hH hδ (h.valid z hz j hj) t, cap_launch hH hδ h hz hj t], law_zero hH hδ hk (h.valid z hz j hj) t⟩

omit hH hδ in
/-- **Twins seen from the gate have close laws.** -/
theorem close_rk {R η : ℝ} (hR : 0 < R) (hr : Rad Φ H R) (hn : NearAt Φ.k δ B N R η) {z z' : Pt} (hz : Ready Φ N₀ B₀ z) (hz' : Ready Φ N₀ B₀ z')
    (hq : key Φ z = key Φ z') {j : Fin 3} (hj : Act j z) (hj' : Act j z') {σ σ' : Curve} (hs : StrokeOr Φ z σ) (hs' : StrokeOr Φ z' σ')
    (hf : Firm z.d σ) (hf' : Firm z'.d σ')
    (ht : ∀ g, Seat Φ H z j g → Seat Φ H z' j g → Twn Φ.k (g rCenter) R z.d σ z'.d σ') {t : Bool} {K K' : Measure HField}
    (h1 : Rk Φ.k δ (C j z) σ t K) (h2 : Rk Φ.k δ (C j z') σ' t K') : 1 - η ≤ af (ob Φ.k δ (C j z) t K) (ob Φ.k δ (C j z') t K') := by
  obtain ⟨e, m, he, hl⟩ := h1
  obtain ⟨e', m', he', hl'⟩ := h2
  have pl := h.place z z' hz hz' hq j hj hj'
  have tw := h.loc z z' hz hz' hq j hj hj' σ σ' hs hs' hf hf' R hR hr
    (ht _ (h.seat z hz j hj) ((h.seat z' hz' j hj').congr fun q hq => (pl hq).symm)) t
  exact hn _ _ (h.valid z hz j hj) (h.valid z' hz' j hj') pl t e e' (by rw [he, he']; exact tw) _ _ _ _ hl hl'

omit hH hδ in
/-- **All records with the same key.** -/
theorem low_rk {c : ℝ} (hc : PairAt Φ.k δ B N c) {z z' : Pt} (hz : Ready Φ N₀ B₀ z) (hz' : Ready Φ N₀ B₀ z')
    (hq : key Φ z = key Φ z') {j : Fin 3} (hj : Act j z) (hj' : Act j z') {σ σ' : Curve} {t t' : Bool} {K K' : Measure HField}
    (h1 : Rk Φ.k δ (C j z) σ t K) (h2 : Rk Φ.k δ (C j z') σ' t' K') :
    Equivalent (ob Φ.k δ (C j z) t K) (ob Φ.k δ (C j z') t' K') ∧ c ≤ af (ob Φ.k δ (C j z) t K) (ob Φ.k δ (C j z') t' K') := by
  obtain ⟨e, m, -, hl⟩ := h1
  obtain ⟨e', m', -, hl'⟩ := h2
  exact hc _ _ (h.valid z hz j hj) (h.valid z' hz' j hj') (h.place z z' hz hz' hq j hj hj') (h.read z z' hz hz' hq j hj hj') _ _ _ _ _ _ _ _ hl hl'

end cap

/-- Equivalent laws are a (trivial) tilt. -/
theorem Tilt.of_equiv {Y : Type} [MeasurableSpace Y] {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : Equivalent μ ν) :
    Tilt μ ν μ ν 0 := by
  let f := ν.rnDeriv μ
  let D : Y → ℝ≥0∞ := fun y => if f y = 0 ∨ f y = ∞ then 1 else f y
  have mf : Measurable f := Measure.measurable_rnDeriv _ _
  have mD : Measurable D := Measurable.ite ((mf (measurableSet_singleton 0)).union (mf (measurableSet_singleton ∞))) measurable_const mf
  have pD : N11_1FinAff.Pos D := ⟨mD, fun y => by
    by_cases hy : f y = 0 ∨ f y = ∞
    · simp only [D, ite_eq_left hy]; exact ⟨one_ne_zero, ENNReal.one_ne_top⟩
    · simp only [D, ite_eq_right hy]; exact not_or.1 hy⟩
  have e1 : μ.withDensity f = ν := Measure.withDensity_rnDeriv_eq _ _ h.2
  have p1 : ∀ᵐ y ∂μ, 0 < f y := h.1.ae_le (Measure.rnDeriv_pos h.2)
  have p2 : ∀ᵐ y ∂μ, f y < ∞ := Measure.rnDeriv_lt_top _ _
  have e : ν = μ.withDensity D := by
    rw [← e1]
    refine (withDensity_congr_ae ?_)
    filter_upwards [p1, p2] with y h1 h2
    show f y = D y
    simp only [D, ite_eq_right (not_or.2 ⟨h1.ne', h2.ne⟩)]
  exact ⟨Measure.AbsolutelyContinuous.rfl, D, pD, e, by rw [Real.exp_zero, ENNReal.ofReal_one, one_smul]; exact e⟩

end IGBlueprint.Lib.N11_4Sdm
