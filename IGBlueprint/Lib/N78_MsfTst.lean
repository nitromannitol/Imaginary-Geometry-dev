import IGBlueprint.Lib.N78_MsePts
import InteractingSLE.GFF.LocalSets.Prop38Version

/-!
# Node 78.1, the Markov step: the average of a field over a ball is measurable

`meas_tst`: `(h, y, r) ↦ h (tst y r)` is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Msf

open IGBlueprint IGBlueprint.Lib.N78_Mse LQGMetric
open InteractingSLE.GFF (bumpTest bumpMass bumpFun bumpFun_eq_zero)
open LQGMetric.GM (radProf contDiff_radProf)

/-- The places whose ball is in the half-plane. -/
def Pl : Set (ℂ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1.im}

theorem pl_open : IsOpen Pl :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd (Complex.continuous_im.comp continuous_fst))

theorem pl_iff {p : ℂ × ℝ} : p ∈ Pl ↔ 0 < p.2 ∧ closedBall p.1 p.2 ⊆ points hWin :=
  and_congr_right fun h => (InteractingSLE.LocalSets.closedBall_subset_H_iff h.le).symm

open scoped Classical in
/-- The bump of a place. -/
def bp (p : ℂ × ℝ) : HTest := if h : 0 < p.2 ∧ closedBall p.1 p.2 ⊆ points hWin then bumpTest p.1 h.1 h.2 else 0

theorem bp_apply {p : ℂ × ℝ} (h : p ∈ Pl) (z : ℂ) : bp p z = bumpFun p.1 p.2 z := by
  unfold bp
  rw [dite_eq_left (pl_iff.1 h)]
  rfl

theorem tst_eq (y : ℂ) (r : ℝ) : tst y r = (r ^ 2 * bumpMass)⁻¹ • bp (y, r) := by
  unfold tst bp
  by_cases h : 0 < r ∧ closedBall y r ⊆ points hWin
  · rw [dite_eq_left h, dite_eq_left (show 0 < (y, r).2 ∧ closedBall (y, r).1 (y, r).2 ⊆ points hWin from h)]
  · rw [dite_eq_right h, dite_eq_right (show ¬ (0 < (y, r).2 ∧ closedBall (y, r).1 (y, r).2 ⊆ points hWin) from h), smul_zero]

theorem bp_cont {p₀ : ℂ × ℝ} (h₀ : p₀ ∈ Pl) : ContinuousAt bp p₀ := by
  obtain ⟨h1, h2⟩ := h₀
  obtain ⟨ρ, hρ, a1, a2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < p₀.2 ∧ p₀.2 + 2 * ρ < p₀.1.im := by
    refine ⟨min (p₀.2 / 2) ((p₀.1.im - p₀.2) / 4), lt_min (by linarith) (by linarith), ?_, ?_⟩
    · linarith [min_le_left (p₀.2 / 2) ((p₀.1.im - p₀.2) / 4)]
    · linarith [min_le_right (p₀.2 / 2) ((p₀.1.im - p₀.2) / 4)]
  let S := closedBall p₀ ρ
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hS : ∀ p ∈ S, dist p.1 p₀.1 ≤ ρ ∧ |p.2 - p₀.2| ≤ ρ := fun p hp => by
    have := mem_closedBall.1 hp
    rw [Prod.dist_eq] at this
    exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
  have hSP : ∀ p ∈ S, p ∈ Pl := fun p hp => by
    obtain ⟨b1, b2⟩ := hS p hp
    have b3 : |p.1.im - p₀.1.im| ≤ ρ := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans ((dist_eq_norm _ _).symm.trans_le b1)
    exact ⟨by linarith [(abs_le.1 b2).1], by linarith [(abs_le.1 b2).2, (abs_le.1 b3).1]⟩
  let K : Compacts ℂ := ⟨closedBall p₀.1 (p₀.2 + 2 * ρ), isCompact_closedBall _ _⟩
  have hKH : (K : Set ℂ) ⊆ (hWin : Set ℂ) := (InteractingSLE.LocalSets.closedBall_subset_H_iff (by linarith)).2 a2
  let Ψ : S → ℂ → ℝ := fun p z => radProf 1 ((p : ℂ × ℝ).2⁻¹ • z + -((p : ℂ × ℝ).2⁻¹ • (p : ℂ × ℝ).1))
  have hΨ : ∀ (p : S) (z : ℂ), bumpFun (p : ℂ × ℝ).1 (p : ℂ × ℝ).2 z = Ψ p z := fun p z => by
    show radProf 1 ((z - (p : ℂ × ℝ).1) / ((p : ℂ × ℝ).2 : ℂ)) = radProf 1 _
    congr 1
    rw [← sub_eq_add_neg, ← smul_sub, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  have hs : ∀ p : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ p) := fun p =>
    (contDiff_radProf 1).comp ((contDiff_const_smul _).add contDiff_const)
  have hK : ∀ p : S, ∀ z ∉ (K : Set ℂ), Ψ p z = 0 := fun p z hz => by
    rw [← hΨ]
    obtain ⟨b1, b2⟩ := hS p p.2
    refine bumpFun_eq_zero (hSP p p.2).1 ?_
    have hz' : p₀.2 + 2 * ρ < dist z p₀.1 := by simpa [K, mem_closedBall, not_le] using hz
    linarith [dist_triangle z (p : ℂ × ℝ).1 p₀.1, (abs_le.1 b2).2]
  have hD : ∀ i : ℕ, Continuous fun x : S × ℂ => iteratedFDeriv ℝ i (Ψ x.1) x.2 := fun i => by
    have hinv : Continuous fun x : S × ℂ => ((x.1 : ℂ × ℝ).2)⁻¹ :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).inv₀ fun x => (hSP _ x.1.2).1.ne'
    have hfst : Continuous fun x : S × ℂ => (x.1 : ℂ × ℝ).1 := continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have e : (fun x : S × ℂ => iteratedFDeriv ℝ i (Ψ x.1) x.2) = fun x => ((x.1 : ℂ × ℝ).2)⁻¹ ^ i •
        iteratedFDeriv ℝ i (radProf 1) (((x.1 : ℂ × ℝ).2)⁻¹ • x.2 + -(((x.1 : ℂ × ℝ).2)⁻¹ • (x.1 : ℂ × ℝ).1)) := by
      funext x
      have := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := i)
        (f := fun w => radProf 1 (w + -(((x.1 : ℂ × ℝ).2)⁻¹ • (x.1 : ℂ × ℝ).1))) ((x.1 : ℂ × ℝ).2)⁻¹
        (((contDiff_radProf 1).comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast le_top))) x.2
      refine this.trans ?_
      rw [iteratedFDeriv_comp_add_right]
    rw [e]
    exact (hinv.pow i).smul (((contDiff_radProf 1).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      ((hinv.smul continuous_snd).add (hinv.smul hfst).neg))
  have hc := continuous_testFamK K Ψ hs hK hD
  have e : S.domRestrict bp = (TestFunction.ofSupportedInCLM ℝ hKH) ∘ testFamK K _ hs hK := by
    funext p
    ext z
    show bp (p : ℂ × ℝ) z = _
    rw [bp_apply (hSP p p.2), hΨ]
    rfl
  have h3 : Continuous (S.domRestrict bp) := by
    rw [e]; exact (TestFunction.ofSupportedInCLM ℝ hKH).continuous.comp hc
  exact (continuousOn_iff_continuous_domRestrict.2 h3).continuousAt (closedBall_mem_nhds _ hρ)

theorem meas_bp : Measurable fun x : HField × (ℂ × ℝ) => x.1 (bp x.2) := by
  classical
  let G : Pl → HField → ℝ := fun p h => h (bp p)
  have h1 : Measurable (Function.uncurry G) := measurable_uncurry_of_continuous_of_measurable
    (fun h => continuous_iff_continuousAt.2 fun p =>
      ((map_continuous h).continuousAt.comp (bp_cont p.2)).comp continuous_subtype_val.continuousAt)
    (fun p => measurable_distOn_apply _)
  have hs : MeasurableSet (Prod.snd ⁻¹' Pl : Set (HField × (ℂ × ℝ))) := measurable_snd pl_open.measurableSet
  have e : (fun x : HField × (ℂ × ℝ) => x.1 (bp x.2)) =
      fun x => if hx : x ∈ (Prod.snd ⁻¹' Pl : Set (HField × (ℂ × ℝ))) then G ⟨x.2, hx⟩ x.1 else 0 := by
    funext x
    by_cases hx : x ∈ (Prod.snd ⁻¹' Pl : Set (HField × (ℂ × ℝ)))
    · rw [dite_eq_left hx]
    · rw [dite_eq_right hx]
      have : bp x.2 = 0 := by
        unfold bp
        exact dite_eq_right fun h => hx (pl_iff.2 h)
      rw [this, map_zero]
  rw [e]
  refine Measurable.dite (f := fun q : (Prod.snd ⁻¹' Pl : Set (HField × (ℂ × ℝ))) => G ⟨q.1.2, q.2⟩ q.1.1) ?_ measurable_const hs
  exact h1.comp ((Measurable.subtype_mk (measurable_snd.comp measurable_subtype_coe)).prodMk (measurable_fst.comp measurable_subtype_coe))

/-- **The average of a field over a ball** is measurable in the field, the centre and the radius. -/
theorem meas_tst {A : Type} [MeasurableSpace A] {D : A → HField} {y : A → ℂ} {r : A → ℝ} (hD : Measurable D) (hy : Measurable y)
    (hr : Measurable r) : Measurable fun a => D a (tst (y a) (r a)) := by
  have e : (fun a => D a (tst (y a) (r a))) = fun a => (r a ^ 2 * bumpMass)⁻¹ * D a (bp (y a, r a)) := by
    funext a
    rw [tst_eq, map_smul, smul_eq_mul]
  rw [e]
  exact ((hr.pow_const 2).mul_const _).inv.mul (meas_bp.comp (hD.prodMk (hy.prodMk hr)))

end IGBlueprint.Lib.N78_Msf
