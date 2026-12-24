import IGBlueprint.Lib.N11_4RfcLus
import IGBlueprint.Lib.N11_4Rdm2Defs
import IGBlueprint.Lib.N34_4Reading
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N11_1WidRTop
import IGBlueprint.Lib.N11_1WidStaWall
import IGBlueprint.Lib.N8_1FinSb
import IGBlueprint.Lib.N4_6FieldRandom

/-! # Node 11.4, `FacFull`: the cores, the widths and the gates of a Borel family

For a family `Fam V C` of valid comparisons these are measurable functions of the parameter `z : V`: the core chart at a point of the closed
half-plane (`meas_core`, `meas_bk`), the width of a gate (`meas_wd`), the tall gate at a point of the rectangle (`meas_gate`), its reading in the
half-plane and the derivative (`meas_gp`, `meas_dgp`). The chart `d.f` is injective on the open half-plane only, so the points of the boundary are
limits. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rfc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_1Wid (tallC tallP tallC_valid wd wd_spec Width sig sig_rect sig_rails hb_of rCenter_rect isOpen_rect stretch_cont stretch_center)
open IGBlueprint.Lib.Wid (Tall Hh Hh_pos)
open IGBlueprint.Lib.Wid.N11_1FinGeo (gp gp_rail rect_eq)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem rect_rails {z : ℂ} (h : z ∈ rect) : z ∈ withRails := ⟨h.1, h.2.1.le, h.2.2.le⟩

theorem isOpen_half : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H

theorem inj_f {d : ChordData} (h : d.good) : InjOn d.f half := h.2.1.1.2.2.1.injOn

/-- A Borel function of two variables at a measurable point. -/
theorem read2 {W A B : Type} [MeasurableSpace W] [MeasurableSpace A] [MeasurableSpace B] {f : W × A → B} (hf : Measurable f) {V : Set W} {x : V → A}
    (hx : Measurable x) : Measurable fun z : V => f (z, x z) := hf.comp (measurable_subtype_coe.prodMk hx)

variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {V : Set Z} {n N : ℕ} {C : Z → Comparison n} {k δ B : ℝ}

/-- **A point of the open half-plane is measurable if its image under the chart is.** -/
theorem meas_lift (hV : Ana V) (F : Fam V C) (hg : ∀ z ∈ V, ∀ t, ((C z).A t).d.good) (t : Bool) {q p : V → Sph} (hp : Measurable p)
    (hq : ∀ z, q z ∈ half) (h : ∀ z : V, ((C z).A t).d.f (q z) = p z) : Measurable q := by
  have : StandardBorelSpace Sph := N34_4.sph_standard
  obtain ⟨f, mf, hf⟩ := F.charts
  refine meas_graph hV (R := {x : V × Sph | x.2 ∈ half ∧ f t (x.1, x.2) = p x.1}) (MeasurableSet.ana ?_) fun z y => ?_
  · refine (measurable_snd isOpen_half.measurableSet).inter (measurableSet_eq_fun ?_ (hp.comp measurable_fst))
    exact (mf t).comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  · constructor
    · rintro ⟨h1, h2⟩
      refine inj_f (hg z z.2 t) h1 (hq z) ?_
      rw [h z, ← h2]
      exact hf z z.2 t (subset_closure h1)
    · rintro rfl
      refine ⟨hq z, ?_⟩
      show f t (z, q z) = p z
      rw [← h z]
      exact (hf z z.2 t (subset_closure (hq z))).symm

section widths
variable (hδ : 0 < δ) (hC : ∀ z ∈ V, N11_1Wid.Comparison.valid' (C z) N B δ) (F : Fam V C)
include hδ hC F

omit [StandardBorelSpace Z] in
/-- **The width of a gate is measurable.** -/
theorem meas_wd (t : Bool) (i : Fin n) : Measurable fun z : V => wd ((C z).A t) δ i := by
  obtain ⟨pic, mp, hp⟩ := F.gates
  let g : ℂ → V → ℂ := fun x z => value (pic i (z, x))
  have mg : ∀ x, Measurable (g x) := fun x => N1_1.measurable_value.comp (read2 (mp i) measurable_const)
  let D : ℂ → ℕ → V → ℂ := fun u m z => ((m : ℂ) + 1) * (g (rCenter + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * u) z - g rCenter z)
  have mD : ∀ u m, Measurable (D u m) := fun u m => measurable_const.mul ((mg _).sub (mg _))
  have key : ∀ z : V, ∃ G' : ℂ, G' ≠ 0 ∧ Tendsto (fun m => D 1 m z) atTop (𝓝 (G' * (wd ((C z).A t) δ i : ℂ))) ∧
      Tendsto (fun m => D Complex.I m z) atTop (𝓝 (G' * Complex.I)) := fun z => by
    set a := wd ((C z).A t) δ i with ha
    obtain ⟨-, h0, h1, h2⟩ := wd_spec ((hC z z.2).2.2.2.1 t) i
    rw [← ha] at h0 h1 h2
    set Q := ((C z).A t)
    have h3 : deriv (value ∘ Q.d.f ∘ Q.gate i ∘ stretch a) rCenter ≠ 0 := fun h0 => by
      rw [h0, norm_zero, zero_div] at h2; linarith
    have h4 := (differentiableAt_of_deriv_ne_zero h3).hasDerivAt
    refine ⟨_, h3, ?_⟩
    have lim : ∀ u w : ℂ, (∀ s : ℝ, stretch a (rCenter + s * w) = rCenter + s * u) →
        Tendsto (fun m => D u m z) atTop (𝓝 (deriv (value ∘ Q.d.f ∘ Q.gate i ∘ stretch a) rCenter * w)) := fun u w hw => by
      have e1 : HasDerivAt (fun s : ℂ => rCenter + s * w) w ((0 : ℝ) : ℂ) := by
        simpa using ((hasDerivAt_id (((0 : ℝ) : ℂ))).mul_const w).const_add rCenter
      have e2 : HasDerivAt (value ∘ Q.d.f ∘ Q.gate i ∘ stretch a) (deriv (value ∘ Q.d.f ∘ Q.gate i ∘ stretch a) rCenter)
          (rCenter + ((0 : ℝ) : ℂ) * w) := by simpa using h4
      have e3 := (HasDerivAt.comp ((0 : ℝ) : ℂ) e2 e1).hasFDerivAt.lim (1 : ℂ) (c := fun m : ℕ => (m : ℂ) + 1) (l := atTop) (by
        refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        rw [show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
        exact le_abs_self _)
      have c1 : Tendsto (fun m : ℕ => rCenter + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * u) atTop (𝓝 rCenter) := by
        have := (((Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const u).const_add rCenter
        simpa using this
      have c2 := c1.eventually (isOpen_rect.mem_nhds rCenter_rect)
      have e4 : (fun m => D u m z) =ᶠ[atTop] fun m : ℕ => ((m : ℂ) + 1) • (((value ∘ Q.d.f ∘ Q.gate i ∘ stretch a) ∘ fun s : ℂ => rCenter + s * w)
          (((0 : ℝ) : ℂ) + ((m : ℂ) + 1)⁻¹ • (1 : ℂ)) - ((value ∘ Q.d.f ∘ Q.gate i ∘ stretch a) ∘ fun s : ℂ => rCenter + s * w) ((0 : ℝ) : ℂ)) := by
        filter_upwards [c2] with m hm
        have r1 := hp z z.2 t i (rect_rails hm)
        have r2 := hp z z.2 t i (rect_rails rCenter_rect)
        have s1 := hw (1 / ((m : ℝ) + 1))
        have s2 := hw 0
        have s3 : ((0 : ℝ) : ℂ) + ((m : ℂ) + 1)⁻¹ • (1 : ℂ) = ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) := by
          push_cast; simp
        rw [s3]
        show _ * (value (pic i (z, _)) - value (pic i (z, _))) = _ * (value (Q.place i (stretch a _)) - value (Q.place i (stretch a _)))
        rw [s1, s2, r1]
        have s4 : rCenter + ((0 : ℝ) : ℂ) * u = rCenter := by simp
        rw [s4, r2]
      refine (e3.congr' e4.symm).trans (le_of_eq ?_)
      simp
    constructor
    · refine lim 1 (a : ℂ) fun s => ?_
      apply Complex.ext
      · simp only [stretch, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.one_re, N11_1Wid.rCenter_re, zero_add]
        field_simp
      · simp [stretch]
    · refine lim Complex.I Complex.I fun s => ?_
      apply Complex.ext
      · simp [stretch, N11_1Wid.rCenter_re]
      · simp [stretch]
  have m1 := (StronglyMeasurable.limUnder (l := atTop) fun m => (mD 1 m).stronglyMeasurable).measurable
  have m2 := (StronglyMeasurable.limUnder (l := atTop) fun m => (mD Complex.I m).stronglyMeasurable).measurable
  convert m1.norm.div m2.norm using 1
  funext z
  obtain ⟨G', h1, h2, h3⟩ := key z
  show _ = ‖limUnder atTop fun m => D 1 m z‖ / ‖limUnder atTop fun m => D Complex.I m z‖
  have h4 : 0 < wd ((C z).A t) δ i := (wd_spec ((hC z z.2).2.2.2.1 t) i).2.1
  rw [h2.limUnder_eq, h3.limUnder_eq, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h4.le,
    mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 h1)]

end widths

/-! ### Cores and tall gates -/

section tall
variable [Tall] (hV : Ana V) (hH : Hh * min δ 1 = 1) (hδ : 0 < δ) (hC : ∀ z ∈ V, N11_1Wid.Comparison.valid' (C z) N B δ) (F : Fam V C)

omit [MeasurableSpace Z] [StandardBorelSpace Z] in
include hH hδ hC in
theorem tval (z : V) (t : Bool) : ((tallC (C z) δ).A t).valid N B (δ / Hh) := (tallC_valid hH hδ (hC z z.2)).2.2.2.1 t

include hV hH hδ hC F

theorem meas_core_half (t : Bool) {q : Sph} (hq : q ∈ half) : Measurable fun z : V => ((C z).A t).core q := by
  obtain ⟨φ, mφ, hφ⟩ := F.common
  exact meas_lift hV F (fun z hz t => ((hC z hz).2.2.2.1 t).1) t (p := fun z : V => φ (z, q)) (read2 mφ measurable_const)
    (fun z => Wid.N11_1Rep.core_half (tval hH hδ hC z t) hq) fun z => hφ z z.2 t (subset_closure hq)

/-- **The core chart at a point is measurable.** -/
theorem meas_core (t : Bool) {q : Sph} (hq : q ∈ closure half) : Measurable fun z : V => ((C z).A t).core q := by
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 hq
  refine measurable_of_tendsto_metrizable (fun m => meas_core_half hV hH hδ hC F t (hx m)) (tendsto_pi_nhds.2 fun z => ?_)
  have h1 : ContinuousOn ((C z).A t).core (closure half) := Wid.N11_1Rep.core_cont (tval hH hδ hC z t)
  exact ((h1 q hq).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun m => subset_closure (hx m)⟩)

theorem meas_bk (t : Bool) : Measurable fun z : V => N8_1Fin.bk ((C z).A t).core := by
  have e : (fun z : V => N8_1Fin.bk ((C z).A t).core) =
      fun z : V => N8_1Fin.bk fun q => if q ∈ closure half then ((C z).A t).core q else pole :=
    funext fun z => N8_1Fin.bk_congr fun q hq => (ite_eq_left hq).symm
  rw [e]
  refine N8_1Fin.measurable_bk.comp (Measurable.of_eval fun q => ?_)
  by_cases hq : q ∈ closure half
  · simp only [ite_eq_left hq]; exact meas_core hV hH hδ hC F t hq
  · simp only [ite_eq_right hq]; exact measurable_const

/-- **The tall gate at a point is measurable.** -/
theorem meas_gate (t : Bool) (i : Fin n) {ζ : ℂ} (hζ : ζ ∈ Wid.rect) : Measurable fun z : V => ((tallC (C z) δ).A t).gate i ζ := by
  obtain ⟨pic, mp, hp⟩ := F.gates
  have ms : Measurable fun z : V => sig (wd ((C z).A t) δ i) ζ := by
    have e : (fun z : V => sig (wd ((C z).A t) δ i) ζ) = fun z : V =>
        ((ζ.re / (Hh * wd ((C z).A t) δ i) : ℝ) : ℂ) + ((ζ.im / Hh : ℝ) : ℂ) * Complex.I := funext fun z => Complex.mk_eq_add_mul_I _ _
    rw [e]
    exact (Complex.measurable_ofReal.comp (measurable_const.div (measurable_const.mul (meas_wd hδ hC F t i)))).add measurable_const
  have hs : ∀ z : V, sig (wd ((C z).A t) δ i) ζ ∈ rect := fun z => sig_rect (hb_of hH ((hC z z.2).2.2.2.1 t) i) hζ
  refine meas_lift hV F (fun z hz t => ((hC z hz).2.2.2.1 t).1) t (p := fun z : V => pic i (z, sig (wd ((C z).A t) δ i) ζ)) (read2 (mp i) ms)
    (fun z => Wid.N11_1FinSta.gate_half (tval hH hδ hC z t) i hζ) fun z => hp z z.2 t i (rect_rails (hs z))

theorem meas_gp (t : Bool) (i : Fin n) {ζ : ℂ} (hζ : ζ ∈ Wid.rect) : Measurable fun z : V => gp ((tallC (C z) δ).A t) i ζ :=
  N1_1.measurable_value.comp (meas_gate hV hH hδ hC F t i hζ)

theorem meas_dgp (t : Bool) (i : Fin n) {ζ : ℂ} (hζ : ζ ∈ Wid.rect) : Measurable fun z : V => deriv (gp ((tallC (C z) δ).A t) i) ζ := by
  have ho : IsOpen Wid.rect := (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_Ioo.preimage Complex.continuous_im)
  have m : ∀ x, Measurable fun z : V => if x ∈ Wid.rect then gp ((tallC (C z) δ).A t) i x else 0 := fun x => by
    by_cases hx : x ∈ Wid.rect
    · simp only [ite_eq_left hx]; exact meas_gp hV hH hδ hC F t i hx
    · simp only [ite_eq_right hx]; exact measurable_const
  obtain ⟨d, md, hd⟩ := N4_6FieldRandom.exists_measurable_deriv_at m ζ
  convert md using 1
  funext z
  have e : (fun x => if x ∈ Wid.rect then gp ((tallC (C z) δ).A t) i x else 0) =ᶠ[𝓝 ζ] gp ((tallC (C z) δ).A t) i := by
    filter_upwards [ho.mem_nhds hζ] with x hx using ite_eq_left hx
  have h1 : DifferentiableAt ℂ (gp ((tallC (C z) δ).A t) i) ζ := by
    have := (gp_rail (tval hH hδ hC z t) i).diff
    rw [← rect_eq] at this
    exact this.differentiableAt (ho.mem_nhds hζ)
  rw [hd z (e.differentiableAt_iff.2 h1), e.deriv_eq]

end tall

end IGBlueprint.Lib.N11_4Rfc
