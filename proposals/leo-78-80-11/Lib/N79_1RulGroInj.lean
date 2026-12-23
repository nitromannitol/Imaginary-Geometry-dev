import IGBlueprint.Lib.N27_1FinAtm
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N37_4FinTipAcv
import IGBlueprint.Lib.N79_1PosStaPul
import IGBlueprint.Lib.N79_1RulGroWgt

/-!
# Node 79.1, `GrowStep`: a field read through a map which is not injective is constant

`inj_of_law`: `pullAdd hWin f g` has a value by its rule only if `f` is injective. Otherwise it is one constant, and its law is a point mass. So
if this law is the one of a free field, then `f` is injective on the half-plane. No geometry of the disks is needed for that.
`read_back`: the field in the image of an injective chart, from the field read in the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Gro

open IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)

variable {U V W : Window} {f : ℂ → ℂ} {g m : ℂ → ℝ}

theorem inj_of_pull {h : Fld U} {k : Fld V} (hk : PullAdd f g h k) : InjOn f (points V) := by
  intro z₁ h1 z₂ h2 he
  by_contra hne
  have test : ∀ (x : ℂ) (S : Set ℂ), x ∈ points V → IsOpen S → x ∈ S → ∃ φ : Test V, φ x = 1 ∧ ∀ y ∉ S, φ y = 0 := fun x S hx hS hxS => by
    obtain ⟨φ, a1, a2, a3, -, a5⟩ := exists_contDiff_tsupport_subset (E := ℂ) (n := ⊤) ((V.isOpen.inter hS).mem_nhds ⟨hx, hxS⟩)
    exact ⟨⟨φ, a3, a2, fun y hy => (a1 hy).1⟩, a5, fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (a1 h).2⟩
  obtain ⟨φ, b1, b2⟩ := test z₁ {z₂}ᶜ h1 isOpen_compl_singleton hne
  obtain ⟨φ', c1, -⟩ := test z₂ univ h2 isOpen_univ (mem_univ _)
  obtain ⟨ψ, -, d1, -⟩ := hk φ
  obtain ⟨ψ', -, d2, -⟩ := hk φ'
  have e1 := d1 z₁ h1
  have e2 := d1 z₂ h2
  have e3 := d2 z₂ h2
  rw [b1, he] at e1
  rw [b2 z₂ fun h => h rfl] at e2
  rw [c1] at e3
  rcases mul_eq_zero.1 e2 with h | h
  · rw [h, zero_mul] at e1; exact zero_ne_one e1
  · rw [h, mul_zero] at e3; exact zero_ne_one e3

/-- **A chart in which a free field is read is injective.** -/
theorem inj_of_law {κ : Measure (Fld U)} (hκ : IsProbabilityMeasure κ) (hm : Harmonic H m)
    (hl : HasLawOn κ (pullAdd hWin f g) (gffLaw hWin m)) : InjOn f H := by
  by_contra hf
  have h0 : ∀ h : Fld U, PullAdd (V := hWin) f g h = fun _ => False := fun h => funext fun k => eq_false fun hk => hf (inj_of_pull hk)
  have h1 : (pullAdd hWin f g : Fld U → HField) = fun _ => Classical.epsilon fun _ => False := funext fun h => by
    unfold pullAdd; rw [h0 h]
  obtain ⟨φ, hφ⟩ := N27_1Fin.exists_test (V := hWin) ⟨Complex.I, by show 0 < Complex.I.im; simp⟩
  have hP := N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_subset_H subset_rfl) (harm_loc (V := hWin) hm)
  have hpos := N27_1Fin.test_pos hφ
  have hX := hP.2.2.gaussian.hasGaussianLaw_eval φ
  have hc := hP.2.2.covariance_eq φ φ
  rw [covariance_self hX.aemeasurable, ← hl.2, h1, Measure.map_const, measure_univ, one_smul, variance_dirac] at hc
  exact hpos.ne hc

/-- The field in the image `W` of the chart `f`, from the field `T` of `U` read in the chart. -/
theorem read_back (hWU : W ≤ U) {η : ℂ → ℂ} (hf : IsConformalBijection f (points V) (points W)) (hη : IsConformalBijection η (points W) (points V))
    (hfη : ∀ y ∈ points W, f (η y) = y) (hg : ContinuousOn g (points V)) (T : Fld U) :
    pullAdd W η (fun y => -g (η y)) (pullAdd V f g T) = restrictField W T := by
  have hgη : ContinuousOn (fun y => -g (η y)) (points W) := (hg.comp hη.1.continuousOn hη.2.mapsTo).neg
  rw [N4_6FieldCompose.pullAdd_comp hf.1 hf.2.injOn (fun z hz => hWU (hf.2.mapsTo hz)) hg hη.1 hη.2.injOn hη.2.mapsTo hgη T,
    N37_4Fin.restrict_pull hWU]
  exact N79_1PosSta.pull_congr (fun y hy => hfη y hy) (fun y _ => add_neg_cancel _) T

end IGBlueprint.Lib.N79_1Rul.Gro
