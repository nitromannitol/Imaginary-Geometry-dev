import IGBlueprint.Lib.N78_MucSid

/-!
# Node 78.1: the side chart on codes, the event

`Sc`: the clauses of `SideChart` on codes. `sc_iff`: they say the same. `sc_meas`: they are an event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real
open QuantumZipper (H)
open QuantumZipper.K3 (IsConformalOnto)
open IGBlueprint.Lib.N79_1FedBev (all_pos all_le)
open IGBlueprint.Lib.N78_Mhg (gp gp_pos gp_cont gp_meas tr_pos trd_meas)
open IGBlueprint.E3 (SideChart)

namespace IGBlueprint.Lib.N78_Muc

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- The strip off a curve. -/
def gq (m : ℝ) (E : Curve) (z : ℂ) : ℝ := gp m E E (pt z)

theorem gq_cont (m : ℝ) (E : Curve) : Continuous (gq m E) := (gp_cont _ _ _).comp Piece.GACross.continuous_pt

theorem gq_set (m : ℝ) (E : Curve) : {z | 0 < gq m E z} = vst m \ pt ⁻¹' E.trace := by
  ext z
  show 0 < gp m E E (pt z) ↔ _
  rw [gp_pos, union_self]
  refine and_congr ⟨?_, fun h => ⟨z, h, rfl⟩⟩ Iff.rfl
  rintro ⟨w, hw, e⟩
  rwa [show w = z from OnePoint.coe_injective e] at hw

theorem tr_closed (E : Curve) : IsClosed (pt ⁻¹' E.trace) := (N77_3Fin.Sup.trace_shut E).preimage Piece.GACross.continuous_pt

/-- The edge clause in the uniform form. -/
def Ed (m : ℝ) (E : Curve) (Φ : Cf) (α : Cr) : Prop :=
  ∀ c d : ℚ, (∀ t : Icc (c : ℝ) d, 0 < infDist (pt ((m : ℂ) + (t : ℝ) * Complex.I)) E.trace) → ∀ j : ℕ, ∃ n : ℕ, ∀ z : HO,
    0 < min (1 / ((n : ℝ) + 1) - (m - (Φ z).re)) (min ((Φ z).im - c) (d - (Φ z).im)) → |α z - π / 2| - 1 / ((j : ℝ) + 1) ≤ 0

theorem ed_iff {m : ℝ} (hm : 0 < m) {E : Curve} {Φ : Cf} {α : Cr} {w₀ : ℂ}
    (hΦ : IsConformalOnto (fx Φ) H (connectedComponentIn (vst m \ pt ⁻¹' E.trace) w₀)) (hinf : Tendsto (fx Φ) (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ)) :
    Ed m E Φ α ↔ ∀ ξ y : ℝ, pt ((m : ℂ) + y * Complex.I) ∉ E.trace → Tendsto (fx Φ) (𝓝[H] (ξ : ℂ)) (𝓝 ((m : ℂ) + y * Complex.I)) →
      Tendsto (fx α) (𝓝[H] (ξ : ℂ)) (𝓝 (π / 2)) := by
  have hre : ∀ z : HO, (Φ z).re < m := fun z => by
    have : Φ z ∈ connectedComponentIn (vst m \ pt ⁻¹' E.trace) w₀ := by rw [← hΦ.image_eq]; exact ⟨z.1, z.2, fx_eq Φ z⟩
    exact (connectedComponentIn_subset _ _ this).1.2
  have hc : Continuous fun t : ℝ => (m : ℂ) + t * Complex.I := by fun_prop
  constructor
  · intro h ξ y hy hl
    have ho : IsOpen {t : ℝ | pt ((m : ℂ) + t * Complex.I) ∉ E.trace} := (tr_closed E).isOpen_compl.preimage hc
    obtain ⟨c, d, h1, h2, h3⟩ := ev_rat (ho.mem_nhds hy)
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h c d (fun t => tr_pos.2 (h3 t t.2)) j
    have o : IsOpen {w : ℂ | 0 < min (1 / ((n : ℝ) + 1) - (m - w.re)) (min (w.im - c) (d - w.im))} := isOpen_lt continuous_const (by fun_prop)
    have hp : (m : ℂ) + y * Complex.I ∈ {w : ℂ | 0 < min (1 / ((n : ℝ) + 1) - (m - w.re)) (min (w.im - c) (d - w.im))} := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [mem_ofPred_eq, lt_min_iff]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]
      exact ⟨by linarith, by linarith, by linarith⟩
    filter_upwards [hl.eventually (o.mem_nhds hp), self_mem_nhdsWithin] with z h4 h5
    rw [fx_mem Φ h5] at h4
    have := hn ⟨z, h5⟩ h4
    rw [fx_mem α h5, Real.dist_eq]; linarith
  · intro h c d hcd j
    by_contra hcon
    push Not at hcon
    choose z hz hz' using hcon
    simp only [lt_min_iff] at hz
    have hbox : ∀ n, Φ (z n) ∈ Icc (m - 1) m ×ℂ Icc (c : ℝ) d := fun n => by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; have := n.cast_nonneg (α := ℝ); linarith
      exact Complex.mem_reProdIm.2 ⟨⟨by linarith [(hz n).1], (hre _).le⟩, by linarith [(hz n).2.1], by linarith [(hz n).2.2]⟩
    obtain ⟨p, hp, φ, hφ, hl⟩ := (isCompact_Icc.reProdIm isCompact_Icc).tendsto_subseq hbox
    have hp' := Complex.mem_reProdIm.1 hp
    have hpm : p.re = m := by
      refine le_antisymm hp'.1.2 ?_
      have h1 : Tendsto (fun n => (Φ (z (φ n))).re) atTop (𝓝 p.re) := (Complex.continuous_re.tendsto p).comp hl
      have h2 : Tendsto (fun n => m - 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 (m - 0)) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop).const_sub m
      rw [sub_zero] at h2
      exact le_of_tendsto_of_tendsto' h2 h1 fun n => by linarith [(hz (φ n)).1]
    have hpe : p = (m : ℂ) + p.im * Complex.I := by apply Complex.ext <;> simp [hpm]
    have hpK : p ∉ pt ⁻¹' E.trace := by
      rw [hpe]; exact tr_pos.1 (hcd ⟨p.im, hp'.2⟩)
    have hl' : Tendsto (fx Φ) (map (fun n => (z (φ n)).1) atTop) (𝓝 p) := by
      rw [tendsto_map'_iff]; exact hl.congr fun n => (fx_eq Φ _).symm
    have hlH : map (fun n => (z (φ n)).1) atTop ≤ 𝓟 H := by
      rw [le_principal_iff]; exact mem_map.2 (Filter.Eventually.of_forall fun n => (z (φ n)).2)
    obtain ⟨ξ, h1, h2⟩ := bdry_point (tr_closed E) hm hΦ hinf hpm hpK hlH hl'
    rw [hpe] at h2 hpK
    have h3 := h ξ p.im hpK h2
    have h4 := h3.mono_left (le_inf h1 hlH)
    rw [tendsto_map'_iff] at h4
    obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 h4) (1 / ((j : ℝ) + 1)) (by positivity)).exists
    have h5 := hz' (φ n)
    simp only [Function.comp, fx_eq, Real.dist_eq] at hn
    linarith

/-- The clauses of a side chart, without the base point. -/
def Sc (m : ℝ) (E : Curve) (Φ : Cf) (α : Cr) (ξ y : ℝ) : Prop :=
  ((DifferentiableOn ℂ (fx Φ) H ∧ InjOn (fx Φ) H) ∧ Lift H (fx Φ) (fx α)) ∧
    ((∀ z, 0 < gq m E (Φ z)) ∧ ∀ n : ℕ, ∃ k : ℕ, ∀ z : HO, 0 < far k z → min (gq m E (Φ z)) (1 / (1 + ‖Φ z‖)) - 1 / ((n : ℝ) + 1) ≤ 0) ∧
    (∀ n : ℕ, ∃ k : ℕ, ∀ z : HO, 0 < ‖z.1‖ - k → (n : ℝ) - ‖Φ z‖ ≤ 0) ∧
    (0 < infDist (pt ((m : ℂ) + y * Complex.I)) E.trace ∧
      ∀ n : ℕ, ∃ k : ℕ, ∀ z : HO, 0 < 1 / ((k : ℝ) + 1) - dist z.1 (ξ : ℂ) → dist (Φ z) ((m : ℂ) + y * Complex.I) - 1 / ((n : ℝ) + 1) ≤ 0) ∧
    Ed m E Φ α

theorem sc_iff {I : AnnularCut} (hm : 0 < I.modulus) {E : Curve} {w₀ : ℂ} {Φ : Cf} {α : Cr} :
    SideChart I E w₀ (fx Φ) (fx α) ↔ (∃ u, Φ u = w₀) ∧ ∃ ξ y : ℝ, Sc I.modulus E Φ α ξ y := by
  have hs : I.openStrip \ pt ⁻¹' E.trace = {z | 0 < gq I.modulus E z} := (gq_set _ _).symm
  constructor
  · rintro ⟨h1, h2, h3, ⟨ξ, y, h4, h5⟩, h6⟩
    have a1 := h1.image_eq
    rw [hs] at a1
    replace a1 := (onto_iff (gq_cont _ _) h1.diffOn h1.injOn w₀).1 a1
    exact ⟨a1.1, ξ, y, ⟨⟨h1.diffOn, h1.injOn⟩, h3⟩, a1.2, inf_iff.1 h2, ⟨tr_pos.2 h4, lim_iff.1 h5⟩, (ed_iff hm h1 h2).2 h6⟩
  · rintro ⟨hu, ξ, y, ⟨⟨h1, h2⟩, h3⟩, h4, h5, ⟨h6, h7⟩, h8⟩
    have hc : IsConformalOnto (fx Φ) H (connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) w₀) :=
      ⟨H_isOpen, h1, h2, by rw [hs]; exact (onto_iff (gq_cont _ _) h1 h2 w₀).2 ⟨hu, h4⟩,
        fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn H_isOpen h1 h2 hz⟩
    have hi := inf_iff.2 h5
    exact ⟨hc, hi, h3, ⟨ξ, y, tr_pos.1 h6, lim_iff.2 h7⟩, (ed_iff hm hc hi).1 h8⟩

/-- A side chart only depends on the values on the half plane. -/
theorem side_congr {I : AnnularCut} {E : Curve} {w₀ : ℂ} {Φ Φ' : ℂ → ℂ} {α α' : ℂ → ℝ} (h : EqOn Φ' Φ H) (h' : EqOn α' α H) (hS : SideChart I E w₀ Φ α) :
    SideChart I E w₀ Φ' α' := by
  obtain ⟨h1, h2, h3, ⟨ξ, y, h4, h5⟩, h6⟩ := hS
  have hd : ∀ z ∈ H, deriv Φ' z = deriv Φ z := fun z hz => (h.eventuallyEq_of_mem (H_isOpen.mem_nhds hz)).deriv_eq
  have he : ∀ x : ℂ, Φ' =ᶠ[𝓝[H] x] Φ := fun x => h.eventuallyEq_of_mem self_mem_nhdsWithin
  refine ⟨⟨H_isOpen, h1.diffOn.congr h, h1.injOn.congr h.symm, (image_congr h).trans h1.image_eq, fun z hz => by rw [hd z hz]; exact h1.deriv_ne z hz⟩,
    h2.congr' ((h.symm.eventuallyEq_of_mem (mem_inf_of_right (mem_principal_self H)))), ⟨h3.1.congr h', fun z hz => by rw [hd z hz, h' hz]; exact h3.2 z hz⟩,
    ⟨ξ, y, h4, h5.congr' (he _).symm⟩, fun ξ y a b => (h6 ξ y a (b.congr' (he _))).congr' ?_⟩
  exact h'.symm.eventuallyEq_of_mem self_mem_nhdsWithin

variable {Ω : Type} [MeasurableSpace Ω]

theorem gq_meas {m : Ω → ℝ} (hm : Measurable m) {E : Ω → Curve} (hE : Measurable E) {z : Ω → ℂ} (hz : Measurable z) :
    Measurable fun ω => gq (m ω) (E ω) (z ω) := gp_meas hm hE hE (Piece.GACross.continuous_pt.measurable.comp hz)

theorem edp_meas {m : Ω → ℝ} (hm : Measurable m) {y : Ω → ℝ} (hy : Measurable y) : Measurable fun ω => (m ω : ℂ) + (y ω : ℂ) * Complex.I :=
  (Complex.measurable_ofReal.comp hm).add ((Complex.measurable_ofReal.comp hy).mul_const _)

theorem sc_meas {m : Ω → ℝ} (hm : Measurable m) {E : Ω → Curve} (hE : Measurable E) {Φ : Ω → Cf} (hΦ : Measurable Φ) {α : Ω → Cr} (hα : Measurable α)
    {ξ y : Ω → ℝ} (hξ : Measurable ξ) (hy : Measurable y) : Measurable fun ω => Sc (m ω) (E ω) (Φ ω) (α ω) (ξ ω) (y ω) := by
  have P {S : Set Ω} (h : MeasurableSet S) : Measurable fun ω => ω ∈ S := measurableSet_setOfPred.1 h
  have hv := fun z => cev hΦ z
  have hgc : ∀ ω, Continuous fun z => gq (m ω) (E ω) (Φ ω z) := fun ω => (gq_cont _ _).comp (Φ ω).continuous
  have hgm : ∀ z, Measurable fun ω => gq (m ω) (E ω) (Φ ω z) := fun z => gq_meas hm hE (hv z)
  have hnc : ∀ ω, Continuous fun z => 1 / (1 + ‖Φ ω z‖) := fun ω => continuous_const.div (by fun_prop) fun z => by positivity
  have a1 := P (lift_meas hΦ hα)
  have a2 := P (all_pos hgc hgm)
  have a3 := fun n k : ℕ => P (all_imp (a := fun (_ : Ω) z => far k z) (b := fun ω z => min (gq (m ω) (E ω) (Φ ω z)) (1 / (1 + ‖Φ ω z‖)) - 1 / ((n : ℝ) + 1))
    (fun _ => far_cont k) (fun ω => ((hgc ω).min (hnc ω)).sub continuous_const) (fun _ => measurable_const)
    fun z => ((hgm z).min (measurable_const.div (measurable_const.add (hv z).norm))).sub_const _)
  have a4 := fun n k : ℕ => P (all_imp (a := fun (_ : Ω) (z : HO) => ‖z.1‖ - k) (b := fun ω z => (n : ℝ) - ‖Φ ω z‖)
    (fun _ => by fun_prop) (fun ω => by fun_prop) (fun _ => measurable_const) fun z => (hv z).norm.const_sub _)
  have a5 := P (measurableSet_lt (measurable_const (a := (0 : ℝ))) (trd_meas hE (Piece.GACross.continuous_pt.measurable.comp (edp_meas hm hy))))
  have a6 := fun n k : ℕ => P (all_imp (a := fun ω (z : HO) => 1 / ((k : ℝ) + 1) - dist z.1 (ξ ω : ℂ)) (b := fun ω z => dist (Φ ω z) ((m ω : ℂ) + y ω * Complex.I) - 1 / ((n : ℝ) + 1))
    (fun _ => by fun_prop) (fun ω => by fun_prop) (fun z => (measurable_const.dist (Complex.measurable_ofReal.comp hξ)).const_sub _)
    fun z => ((hv z).dist (edp_meas hm hy)).sub_const _)
  have a7 := fun c d : ℚ => P (all_pos (F := fun ω (t : Icc (c : ℝ) d) => infDist (pt ((m ω : ℂ) + (t : ℝ) * Complex.I)) (E ω).trace)
    (fun ω => (continuous_infDist_pt _).comp (Piece.GACross.continuous_pt.comp (by fun_prop)))
    fun t => trd_meas hE (Piece.GACross.continuous_pt.measurable.comp (edp_meas hm measurable_const)))
  have a8 := fun (c d : ℚ) (j n : ℕ) => P (all_imp (a := fun ω z => min (1 / ((n : ℝ) + 1) - (m ω - (Φ ω z).re)) (min ((Φ ω z).im - c) (d - (Φ ω z).im)))
    (b := fun ω z => |α ω z - π / 2| - 1 / ((j : ℝ) + 1)) (fun _ => by fun_prop) (fun ω => by fun_prop)
    (fun z => ((hm.sub (Complex.measurable_re.comp (hv z))).const_sub _).min
      (((Complex.measurable_im.comp (hv z)).sub_const _).min ((Complex.measurable_im.comp (hv z)).const_sub _)))
    fun z => (_root_.continuous_abs.measurable.comp ((cev hα z).sub_const _)).sub_const _)
  exact a1.and ((a2.and (.forall fun n => .exists fun k => a3 n k)).and ((Measurable.forall fun n => .exists fun k => a4 n k).and
    ((a5.and (.forall fun n => .exists fun k => a6 n k)).and (.forall fun c => .forall fun d => (a7 c d).imp (.forall fun j => .exists fun n => a8 c d j n)))))

end IGBlueprint.Lib.N78_Muc
