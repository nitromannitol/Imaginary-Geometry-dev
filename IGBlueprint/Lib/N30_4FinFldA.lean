import IGBlueprint.Lib.N30_2FinD
import IGBlueprint.Lib.N30_3FinPl

/-!
# Node 30.4: the field is read off a finite set

`far_read`: let `F` be a finite set. Every pairing of a field with the background law is the almost sure limit of a constant plus
pairings with tests which vanish near `F`. Points have no energy, so the Riesz vector of a test is a limit of functions which
vanish near `F` (`N30_3FinPl.point_polar`), and the field is an isometry. In the plane the mass of the test is first moved to a
fixed test away from `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N30_4FinFld
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  LQGMetric.MarkovExt LQGMetric.MarkovGerm LQGMetric.MarkovAsm

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- **A vector of the window is read away from a finite set.** -/
theorem appr {U : Window} {h : Ω → Fld U} (L : HH →L[ℝ] Lp ℝ 2 P)
    (hL : ∀ f : zsSub (U : Set ℂ), (L (gd (up f)) : Ω → ℝ) =ᵐ[P] fun x => h x (cmTestOn f)) {F : Set ℂ} (hF : F.Finite)
    {u : HH} (hu : u ∈ rg U) :
    ∃ g : ℕ → zsSub (U : Set ℂ), (∀ k, tsupport (g k).1 ⊆ points U \ F) ∧
      ∀ᵐ x ∂P, Tendsto (fun k => h x (cmTestOn (g k))) atTop (𝓝 (L u x)) := by
  let W : Window := ⟨points U \ F, U.isOpen.sdiff hF.isClosed⟩
  have hW : u ∈ rg W := by rw [N30_3FinPl.point_polar U W F hF rfl]; exact hu
  obtain ⟨f, hf⟩ := exists_seq_rg hW
  have hc : ∀ n : ℕ, ∃ f' : zsSub (W : Set ℂ), ‖gd (up f') - u‖ ≤ (1/2) ^ n := fun n => by
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hf ((1/2) ^ n) (by positivity))
    exact ⟨f k, by rw [← dist_eq_norm]; exact (hk k le_rfl).le⟩
  choose f' hf' using hc
  let g : ℕ → zsSub (U : Set ℂ) := fun n =>
    ⟨(f' n).1, (f' n).2.1, (f' n).2.2.1, fun z hz => ((f' n).2.2.2 hz).1⟩
  have hsq : ∀ n, ‖gd (up (g n)) - u‖ ^ 2 ≤ (1/4) ^ n := fun n => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hf' n) 2).trans_eq ?_
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine ⟨g, fun k => (f' k).2.2.2, ?_⟩
  have h3 : ∀ n, (L (gd (up (g n)) - u) : Ω → ℝ) =ᵐ[P] fun x => h x (cmTestOn (g n)) - L u x := fun n => by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (L (gd (up (g n)))) (L u), hL (g n)] with x a1 a2
    rw [a1, Pi.sub_apply, a2]
  have h1 : ∀ᵐ x ∂P, Tendsto (fun n => h x (cmTestOn (g n)) - L u x) atTop (𝓝 0) := by
    refine N30_2FinD.ae_zero (C := ‖L‖ ^ 2) (fun n => ?_) (sq_nonneg _) fun n => ?_
    · exact (Lp.aestronglyMeasurable _).aemeasurable.congr (h3 n)
    · set w := L (gd (up (g n)) - u) with hw
      have h4 : ∫⁻ x, ENNReal.ofReal ((h x (cmTestOn (g n)) - L u x) ^ 2) ∂P = ENNReal.ofReal (‖w‖ ^ 2) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ofReal_integral_eq_lintegral_ofReal
          (L2.integrable_inner w w) (ae_of_all _ fun x => real_inner_self_nonneg)]
        refine lintegral_congr_ae ((h3 n).mono fun x hx => ?_)
        show ENNReal.ofReal ((h x (cmTestOn (g n)) - L u x) ^ 2) = ENNReal.ofReal (inner ℝ (w x) (w x))
        rw [show w x = _ from hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [h4]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hsq n) (sq_nonneg _)
  filter_upwards [h1] with x hx
  have h5 := hx.add_const (L u x)
  simpa using h5

theorem far_proper {U : Window} {m : ℂ → ℝ} (h1 : Greenian U) (h2 : Harmonic (points U) m) {h : Ω → Fld U}
    (h3 : GFF P h m) {F : Set ℂ} (hF : F.Finite) (φ : Test U) :
    ∃ (c : ℝ) (g : ℕ → Test U), (∀ k, tsupport (g k : ℂ → ℝ) ⊆ points U \ F) ∧
      ∀ᵐ x ∂P, Tendsto (fun k => c + h x (g k)) atTop (𝓝 (h x φ)) := by
  obtain ⟨g, hg, hgl⟩ := appr (h := h) (isoProper h1 h2 h3).L (isoProper h1 h2 h3).lap hF (rv_mem U (extC U φ))
  refine ⟨∫ z, m z * φ z, fun k => cmTestOn (g k), fun k => (tsupport_cmTest_subset (g k).2).trans (hg k), ?_⟩
  filter_upwards [hgl, isoProper_affine h1 h2 h3 φ] with x hx hx'
  rw [hx'] at hx
  have h4 := hx.const_add (∫ z, m z * φ z)
  rwa [add_sub_cancel] at h4

theorem far_plane {r : ℝ} (hr : 0 < r) {h : Ω → PlaneField} (hh : Measurable h) (hl : P.map h = (Background.plane r).law)
    {F : Set ℂ} (hF : F.Finite) (φ : PlaneTest) :
    ∃ (c : ℝ) (g : ℕ → PlaneTest), (∀ k, tsupport (g k : ℂ → ℝ) ⊆ points ⊤ \ F) ∧
      ∀ᵐ x ∂P, Tendsto (fun k => c + h x (g k)) atTop (𝓝 (h x φ)) := by
  have hc := planeChar_of_law hr hh hl
  let W : Window := ⟨points ⊤ \ F, isOpen_univ.sdiff hF.isClosed⟩
  have hne : (points W).Nonempty := by
    obtain ⟨z, hz⟩ := hF.infinite_compl.nonempty
    exact ⟨z, trivial, hz⟩
  obtain ⟨ψ, hψ⟩ := N21_2Fin.exists_mass_one hne
  let φ₀ : PlaneTest := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, fun _ _ => trivial⟩
  have h0 : mass (φ - mass φ • φ₀) = 0 := by
    show ∫ z, (φ z - mass φ * ψ z) = 0
    rw [integral_sub (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
      ((ψ.contDiff.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).const_mul _), integral_const_mul]
    show mass φ - mass φ * mass ψ = 0
    rw [hψ, mul_one, sub_self]
  obtain ⟨g, hg, hgl⟩ := appr (U := ⊤) (h := h) (plL hh hc) (fun f => by
    rw [show gd (up f) = pr (lap0 f) from rfl, plL_pr]
    exact (plane_memLp hh hc (lap0 f)).coeFn_toLp) hF (pr_mem (mk0 _ h0))
  refine ⟨0, fun k => mass φ • φ₀ + cmTestOn (g k), fun k => ?_, ?_⟩
  · refine (tsupport_add _ _).trans (union_subset ?_ ((tsupport_cmTest_subset (g k).2).trans (hg k)))
    exact (tsupport_smul_subset_right (fun _ : ℂ => mass φ) (ψ : ℂ → ℝ)).trans ψ.tsupport_subset
  · rw [plL_pr] at hgl
    filter_upwards [hgl, (plane_memLp hh hc (mk0 _ h0)).coeFn_toLp] with x hx hx'
    rw [hx'] at hx
    have h4 := hx.const_add (h x (mass φ • φ₀))
    have h5 : h x (mass φ • φ₀) + h x (mk0 _ h0).1 = h x φ := by
      rw [← map_add]; congr 1
      show mass φ • φ₀ + (φ - mass φ • φ₀) = φ
      abel
    rw [h5] at h4
    refine h4.congr fun k => ?_
    rw [zero_add]
    exact (map_add (h x) _ _).symm

/-- `far_read` for a measurable field. -/
theorem far_read₀ {b : Background} {p : Seed} (hp : p.good) (hb : b.fits p) {h : Ω → Fld b.U} (hh : Measurable h)
    (hl : P.map h = b.law) {F : Set ℂ} (hF : F.Finite) (φ : Test b.U) :
    ∃ (c : ℝ) (g : ℕ → Test b.U), (∀ k, tsupport (g k : ℂ → ℝ) ⊆ points b.U \ F) ∧
      ∀ᵐ x ∂P, Tendsto (fun k => c + h x (g k)) atTop (𝓝 (h x φ)) := by
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, -⟩ | ⟨-, rfl⟩
  · have hm : LocallyIntegrableOn m (points U) :=
      (N25_2.continuousOn_of_harmonic h2).locallyIntegrableOn U.isOpen.measurableSet
    have e : (Background.proper U m).law = gffLaw U m := ite_eq_right hU
    have h3 : GFF P h m := gff_map hm (N25_2.gff_gffLaw h1.2 hm) inferInstance hh
      (hl.trans (e.trans Measure.map_id.symm))
    exact far_proper h1 h2 h3 hF φ
  · exact far_plane (N21_3Fin.r_pos hp) hh hl hF φ

/-- **A pairing of the field is read away from a finite set.** -/
theorem far_read {b : Background} {p : Seed} (hp : p.good) (hb : b.fits p) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law)
    {F : Set ℂ} (hF : F.Finite) (φ : Test b.U) :
    ∃ (c : ℝ) (g : ℕ → Test b.U), (∀ k, tsupport (g k : ℂ → ℝ) ⊆ points b.U \ F) ∧
      ∀ᵐ x ∂P, Tendsto (fun k => c + h x (g k)) atTop (𝓝 (h x φ)) := by
  obtain ⟨c, g, hg, h1⟩ := far_read₀ hp hb hh.1.measurable_mk
    ((Measure.map_congr hh.1.ae_eq_mk).symm.trans hh.2) hF φ
  refine ⟨c, g, hg, ?_⟩
  filter_upwards [h1, hh.1.ae_eq_mk] with x hx hx'
  rw [hx']; exact hx

end IGBlueprint.Lib.N30_4FinFld
