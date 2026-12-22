import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N25_6SeparatedBankLimit
import IGBlueprint.Lib.N21_3ExtLog
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6
open IGBlueprint.Lib.N21_3
namespace Items

variable {U : Window} {b : PlaneRay} {T s d q : ℝ}
variable {e : Side} {c r : ℚ} {g : ℂ → ℂ} {p : ℝ → ℝ} {k : ℝ}

open N4_2

/-- IG 27.1 piece 7.20: the boundary value of the mean on the bank. -/
theorem faceHeight (hk : flowing k) (h : ExitReg U b T)
    (hc : CleanSlit b T s d q) (hf : FaceData U b T s q e c r g p) :
    ∀ x ∈ Ioo (-(r:ℝ)) r,
      Tendsto (fun z => b.mean (Seed.flow k 0 0) q (g z) - chi k * bankF b q c g z)
        (𝓝[halfDisk r] (x:ℂ)) (𝓝 (e.sign * lam k)) := by
  intro x hx
  obtain ⟨-, -, -, -, -, -, -, hX⟩ := hc.2
  have hqT : q ≤ T := by
    obtain ⟨-, -, h3, -⟩ := hc
    exact h3.le
  obtain ⟨-, -, heq, -, -, -, -, -, -, -, hedge, -⟩ := hf
  have hrec : reciprocalDisk (b.trace q) q (b.inv q) := (h.1.1.2.2.2 q hqT).2.1.1
  have hsec : inSector b q e ((c:ℝ) + x) := (hedge x hx).2.1
  have hζ : ∀ w ∈ IGBlueprint.H,
      Complex.exp (Complex.I * ((c:ℂ) + w)) ∈ (puncDisc : Set ℂ) := by
    intro w hw
    have hw' : 0 < w.im := hw
    refine ⟨?_, fun h0 => Complex.exp_ne_zero _ h0⟩
    rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    have h1 : (Complex.I * ((c:ℂ) + w)).re = -w.im := by simp
    rw [h1]
    linarith
  have hsh : ∀ w ∈ IGBlueprint.H,
      shore b q c w = chart (b.inv q) (Complex.exp (Complex.I * ((c:ℂ) + w))) := by
    intro w hw
    unfold shore
    rw [if_pos hw]
    rfl
  have hmap : MapsTo (fun w => shore b q c w - 0) IGBlueprint.H (b.exterior q) := by
    intro w hw
    show shore b q c w - 0 ∈ b.exterior q
    rw [sub_zero, hsh w hw, ← exterior_eq hrec]
    exact mem_image_of_mem _ (hζ w hw)
  have hG : Tendsto (fun w => b.jCoord q (shore b q c w - 0))
      (𝓝[IGBlueprint.H] (x:ℂ)) (𝓝 (cis ((c:ℝ) + x))) := by
    have h1 : Tendsto (fun w : ℂ => Complex.exp (Complex.I * ((c:ℂ) + w)))
        (𝓝[IGBlueprint.H] (x:ℂ)) (𝓝 (cis ((c:ℝ) + x))) := by
      have h2 : Continuous fun w : ℂ => Complex.exp (Complex.I * ((c:ℂ) + w)) := by fun_prop
      have h3 : cis ((c:ℝ) + x) = Complex.exp (Complex.I * ((c:ℂ) + (x:ℂ))) := by
        show Complex.exp ((((c:ℝ) + x : ℝ) : ℂ) * Complex.I) = _
        congr 1
        push_cast
        ring
      rw [h3]
      exact (h2.tendsto _).mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [sub_zero, hsh w hw]
    exact (jCoord_chart hrec (hζ w hw)).symm
  have hre : Tendsto (fun w : ℂ => (c:ℝ) + w.re) (𝓝[IGBlueprint.H] (x:ℂ))
      (𝓝 ((c:ℝ) + x)) := by
    have h1 : Continuous fun w : ℂ => (c:ℝ) + w.re := by fun_prop
    have h2 := (h1.tendsto (x:ℂ)).mono_left
      (nhdsWithin_le_nhds (s := IGBlueprint.H))
    simpa using h2
  have hside : (c:ℝ) + x + b.U q ∈ Ioo 0 (fullTurn - b.X q) ∨
      (c:ℝ) + x + b.U q ∈ Ioo (-(b.X q)) 0 := by
    cases e
    · exact Or.inr hsec
    · exact Or.inl hsec
  have hlim := separated_corrected_bank_limit (F := shore b q c) (z := 0)
    (δ := fun w => (c:ℝ) + w.re) (θ := fun w => (c:ℝ) + w.re + π/2)
    (u := x) (b := (c:ℝ) + x) (p := 0) hk hX hmap hG hre (hre.add_const (π/2)) hside
  have hval : (if 0 < (c:ℝ) + x + b.U q then lam k else -lam k) = e.sign * lam k := by
    cases e
    · have h1 : (c:ℝ) + x + b.U q < 0 := hsec.2
      rw [if_neg (not_lt.2 h1.le)]
      simp [Side.sign, Side.select]
    · have h1 : 0 < (c:ℝ) + x + b.U q := hsec.1
      rw [if_pos h1]
      simp [Side.sign, Side.select]
  rw [hval] at hlim
  have hsub : halfDisk (r:ℝ) ⊆ IGBlueprint.H := inter_subset_left
  refine (hlim.mono_left (nhdsWithin_mono _ hsub)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [sub_zero, bankF]
  rw [heq hw]
  ring

end Items
end IGBlueprint.Lib.N27_1.Q025
