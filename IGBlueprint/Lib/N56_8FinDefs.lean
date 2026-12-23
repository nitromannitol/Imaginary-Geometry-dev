import IGBlueprint.S56OrdinaryData
import IGBlueprint.S56ExamplesData
import IGBlueprint.Lib.N43_2FinCopy
import IGBlueprint.Lib.N43_4FinCrd
import IGBlueprint.Lib.N40_3FinRetBox
import IGBlueprint.Lib.N56_6FinPln

/-!
# Node 56.8: the separate steps

`Loc d x y s t`: near the times `s`, `t` the common points of the two paths have dimension exactly `d`, in arbitrarily small windows.
`Ans δ x y s t`: this holds for the dimension at variance two which belongs to the angle difference `δ`, and `δ` is not the excluded one.

* `PlaneStep`: at each common point of two rays of one plane field `Ans` holds;
* `HalfStep`: the same for two rays of the half-plane field;
* `RideStep`: a boundary line of a legal word runs, near each time in the half-plane, along a ray of its field;
* `LineStep`: a `BoundaryLine` is the line which is read from the field;
* `DeadStep`: a `BoundaryLine` of a word which is not legal has no point in the half-plane.

The assembly is in `N56_8FinAsm`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd plaw ln Germ)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N40_3Fin (germ_nhds)

/-- Near the times `s`, `t` the common points have dimension `d`. -/
def Loc (d : ℝ) (x y : ℝ → ℂ) (s t : ℝ) : Prop :=
  (∃ I ∈ 𝓝 s, ∃ J ∈ 𝓝 t, dimH (x '' I ∩ y '' J) ≤ ENNReal.ofReal d) ∧
    ∀ I ∈ 𝓝 s, ∀ J ∈ 𝓝 t, ENNReal.ofReal d ≤ dimH (x '' I ∩ y '' J)

/-- The dimension at variance two near a contact. -/
def Ans (δ : ℝ) (x y : ℝ → ℂ) (s t : ℝ) : Prop :=
  twoDistance δ < lam 2 ∧ Loc (contactDimension 2 (twoDistance δ)) x y s t

theorem Loc.germ {d : ℝ} {x x' y y' : ℝ → ℂ} {s s' t t' : ℝ} (hx : Germ x x' s s') (hy : Germ y y' t t')
    (h : Loc d x' y' s' t') : Loc d x y s t := by
  obtain ⟨⟨I, hI, J, hJ, h1⟩, h2⟩ := h
  constructor
  · obtain ⟨I', hI', a⟩ := germ_nhds hx hI
    obtain ⟨J', hJ', b⟩ := germ_nhds hy hJ
    exact ⟨I', hI', J', hJ', (dimH_mono (inter_subset_inter a b)).trans h1⟩
  · intro I hI J hJ
    obtain ⟨I', hI', a⟩ := germ_nhds (N29_11Fin.Germ.symm hx) hI
    obtain ⟨J', hJ', b⟩ := germ_nhds (N29_11Fin.Germ.symm hy) hJ
    exact (h2 I' hI' J' hJ').trans (dimH_mono (inter_subset_inter a b))

theorem Ans.germ {δ : ℝ} {x x' y y' : ℝ → ℂ} {s s' t t' : ℝ} (hx : Germ x x' s s') (hy : Germ y y' t t')
    (h : Ans δ x' y' s' t') : Ans δ x y s t := ⟨h.1, h.2.germ hx hy⟩

/-! ### Numbers -/

theorem flowing_two : flowing 2 := by constructor <;> norm_num

theorem lam_two_pos : 0 < lam 2 := N4_3.lam_pos (by norm_num)

theorem pi_chi_two : π * chi 2 = lam 2 := by
  have h := N43_3Fin.period_dual 2 (by norm_num)
  have : period 2 = 2 * π * chi 2 := rfl
  rw [this] at h; linarith

theorem period_two : period 2 = 2 * lam 2 := by
  have : period 2 = 2 * π * chi 2 := rfl
  rw [this]; linarith [pi_chi_two]

theorem twoDistance_le (δ : ℝ) (n : ℤ) : twoDistance δ ≤ |δ * chi 2 - n * period 2| :=
  csInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩ ⟨n, rfl⟩

theorem twoDistance_nonneg (δ : ℝ) : 0 ≤ twoDistance δ :=
  le_csInf (range_nonempty _) (by rintro _ ⟨m, rfl⟩; exact abs_nonneg _)

/-- A height of size at most `λ` attains the distance. -/
theorem twoDistance_eq {δ : ℝ} {n : ℤ} (h : |δ * chi 2 - n * period 2| ≤ lam 2) : twoDistance δ = |δ * chi 2 - n * period 2| := by
  refine le_antisymm (twoDistance_le δ n) (le_csInf (range_nonempty _) ?_)
  rintro _ ⟨m, rfl⟩
  rcases eq_or_ne m n with rfl | hmn
  · exact le_rfl
  have h1 : (1 : ℝ) ≤ |((n - m : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hmn.symm)
  have h2 : ((n - m : ℤ) : ℝ) * period 2 = (δ * chi 2 - m * period 2) - (δ * chi 2 - n * period 2) := by push_cast; ring
  have h3 := abs_sub (δ * chi 2 - m * period 2) (δ * chi 2 - n * period 2)
  have hl := lam_two_pos
  rw [← h2, abs_mul, period_two, abs_of_pos (by linarith : 0 < 2 * lam 2)] at h3
  rw [period_two] at h ⊢
  show _ ≤ |δ * chi 2 - m * (2 * lam 2)|
  nlinarith

theorem twoDistance_mem (δ : ℝ) : twoDistance δ ∈ Icc 0 (lam 2) := by
  refine ⟨twoDistance_nonneg δ, (twoDistance_le δ (round (δ * chi 2 / period 2))).trans ?_⟩
  have hp : 0 < period 2 := by rw [period_two]; linarith [lam_two_pos]
  have h1 := abs_sub_round (δ * chi 2 / period 2)
  have h2 : δ * chi 2 - round (δ * chi 2 / period 2) * period 2 =
      (δ * chi 2 / period 2 - round (δ * chi 2 / period 2)) * period 2 := by field_simp
  rw [h2, abs_mul, abs_of_pos hp]
  rw [period_two] at h1 ⊢
  nlinarith [lam_two_pos]

/-! ### The steps -/

def PlaneStep : Prop := ∀ F : WPField (sd 2).r → PlaneRay, PlaneVersion (sd 2) F → ∀ (θ φ : ℝ) (z w : ℂ),
  ∀ᵐ g ∂plaw (sd 2), ∀ s t, ln F θ z g s = ln F φ w g t → Ans (θ - φ) (ln F θ z g) (ln F φ w g) s t

def HalfStep : Prop := ∀ (b : Steps) (θ φ : ℝ) (z w : ℂ), b.valid → z ∈ H → w ∈ H →
  ∀ᵐ h ∂b.law, ∀ s ∈ Lv 2 θ b z h, ∀ t ∈ Lv 2 φ b w h, Xr 2 θ b z h s = Xr 2 φ b w h t →
    Ans (θ - φ) (Xr 2 θ b z h) (Xr 2 φ b w h) s t

def RideStep : Prop := ∀ (b : Steps) (x θ : ℝ) (d : ℕ → ℂ), b.valid → denseList hWin d → (b.word 2 x θ).ready →
  ∀ᵐ h ∂b.law, ∀ t ∈ Icc (0 : ℝ) 1, (b.line 2 x θ h).run t ∈ half →
    ∃ j, ∃ τ ∈ Lv 2 θ b (d j) h, Germ (fun r => value ((b.line 2 x θ h).run r)) (Xr 2 θ b (d j) h) t τ

def LineStep : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (x θ : ℝ) (b : Steps), b.valid → ∀ h : Ω → HField, InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
  ∀ A : Ω → Curve, BoundaryLine 2 b x θ P h A → (b.word 2 x θ).ready → ∀ᵐ ω ∂P, A ω = b.line 2 x θ (h ω)

def DeadStep : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (x θ : ℝ) (b : Steps), b.valid → ∀ h : Ω → HField, InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
  ∀ A : Ω → Curve, BoundaryLine 2 b x θ P h A → ¬ (b.word 2 x θ).ready → ∀ᵐ ω ∂P, H ∩ (A ω).finiteTrace = ∅

end IGBlueprint.Lib.N56_8Fin
