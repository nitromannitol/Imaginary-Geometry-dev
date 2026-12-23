import IGBlueprint.Lib.N62_8FinBkGerm
import IGBlueprint.Lib.N62_8FinDetRdg

/-!
# Node 62.8: the reading at the bank, seen through a germ

`local_read`: a boundary value on an interval is a local reading at each of its points, with one radius. `recentre`: a germ at
the origin is a germ at the near real points. `germ_read`: a boundary value on an interval passes through a germ to an
interval around the origin.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N59_2Fin
open QuantumZipper (Hbar)

theorem win_le (q ε : ℝ) : win (ball (q : ℂ) ε ∩ H) ≤ hWin := fun z hz => by
  have : z ∈ points (win (ball (q : ℂ) ε ∩ H)) := hz
  rw [points_half] at this; exact this.2

theorem hWin_pts : points hWin = H := rfl

theorem local_read {F : ℂ → ℂ} {β : ℂ → ℝ} (hp : Plate F β) {χ v q ε : ℝ} {h : HField} {J : Set ℝ}
    (hb : boundaryValue (coordField hWin F β χ h) J v) (hJ : Ioo (q - ε) (q + ε) ⊆ J) :
    LocalRead F β q ε χ h (fun _ => v) := by
  have hUp := points_half q ε
  have hUH : points (win (ball (q : ℂ) ε ∩ H)) ⊆ H := by rw [hUp]; exact inter_subset_right
  refine ⟨hp.inj.mono hUH, hp.up.mono_left hUH, ⟨hp.lift.1.mono hUH, fun z hz => hp.lift.2 z (hUH hz)⟩, fun s => ?_⟩
  have h1 : ∀ x : ℝ, s.sign * (x - q) ∈ Ioo 0 ε → x ∈ Ioo (q - ε) (q + ε) := fun x hx => by
    cases s <;> simp only [Side.sign] at hx <;> constructor <;> linarith [hx.1, hx.2]
  have h2 := bv_restrict (win_le q ε) (I := {y | s.sign * (y - q) ∈ Ioo 0 ε}) hUp hb (fun x hx => hJ (h1 x hx)) h1
  have h3 : restrictField (win (ball (q : ℂ) ε ∩ H)) (coordField hWin F β χ h) =
      coordField (win (ball (q : ℂ) ε ∩ H)) F β χ h :=
    N21_2.restrictField_pullAdd (win_le q ε) (by rw [hWin_pts]; exact hp.hol) (by rw [hWin_pts]; exact hp.inj)
      (by rw [hWin_pts]; exact hp.up) (by rw [hWin_pts]; exact continuousOn_const.mul hp.lift.1) h
  rw [← h3]; exact h2

theorem recentre {G Ψ : ℂ → ℂ} {q r ρ : ℝ} (g : Germ G Ψ 0 q r ρ) {η m s : ℝ} (hη : η ≤ r)
    (hm : ∀ z ∈ ball (0 : ℂ) η, G z ∈ ball (q : ℂ) m) (hs : |s| < η / 2) (hmρ : 4 * m ≤ ρ) :
    Germ G Ψ s (G s).re (η / 2) (3 * m) ∧ |(G s).re - q| < m := by
  have hsb : ball (s : ℂ) (η / 2) ⊆ ball (0 : ℂ) η := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hsr : ball (0 : ℂ) η ⊆ ball ((0 : ℝ) : ℂ) r := by rw [h0]; exact ball_subset_ball hη
  have hs0 : (s : ℂ) ∈ ball (0 : ℂ) η := hsb (mem_ball_self (by linarith [abs_nonneg s]))
  have hval : G s = ((G s).re : ℂ) := Complex.ext (by simp) (by simp [g.rhG.real s (hsr hs0)])
  have h1 : dist (G s) q < m := hm _ hs0
  have h2 : |(G s).re - q| < m := by
    rw [hval, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at h1; exact h1
  have hsub : ball (((G s).re : ℝ) : ℂ) (3 * m) ⊆ ball (q : ℂ) ρ := by
    refine ball_subset_ball' ?_
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith
  refine ⟨⟨⟨g.rhG.diff.mono (hsb.trans hsr), fun x hx => g.rhG.real x (hsr (hsb hx))⟩,
    ⟨g.rhΨ.diff.mono hsub, fun x hx => g.rhΨ.real x (hsub hx)⟩, g.injΨ.mono hsub, hval,
    fun z hz => g.re z (hsr (hsb hz)), fun z hz => ?_, fun z hz => g.left z (hsr (hsb hz))⟩, h2⟩
  have h3 : dist (G z) q < m := hm z (hsb hz)
  rw [mem_ball, ← hval]
  have h4 := dist_triangle_right (G z) (G s) q
  linarith [dist_nonneg (x := G s) (y := (q : ℂ))]

/-- **A boundary value on an interval passes through a germ to an interval around the origin.** -/
theorem germ_read {F F' G Ψ : ℂ → ℂ} {β L' : ℂ → ℝ} (hp : Plate F β) {χ v q r ρ ε₀ δ : ℝ} {h : HField} {J : Set ℝ}
    (hb : boundaryValue (coordField hWin F β χ h) J v) (hr : 0 < r) (g : Germ G Ψ 0 q r ρ) (hε₀ : 0 < ε₀)
    (hJ : Ioo (q - ε₀) (q + ε₀) ⊆ J) (hδ : 0 < δ) (n : ℤ) (hF : ∀ z ∈ halfDisk δ, F' z = F (G z))
    (hL : ∀ z ∈ halfDisk δ, L' z = β (G z) + (Complex.arg (deriv G z) + n * (2 * π))) :
    ∃ r' ∈ Ioc 0 δ, boundaryValue (coordField (hCap r') F' L' χ h) (Ioo (-r') r') (v - χ * (n * (2 * π))) := by
  have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hρ : 0 < ρ := (dist_nonneg).trans_lt (mem_ball.1 (g.maps (mem_ball_self hr)))
  set m := min (ε₀ / 4) (ρ / 8) with hmd
  have hm : 0 < m := by positivity
  have m1 : m ≤ ε₀ / 4 := min_le_left _ _
  have m2 : m ≤ ρ / 8 := min_le_right _ _
  have hc : ContinuousAt G 0 := by
    have := g.rhG.diff.continuousOn.continuousAt (ball_mem_nhds _ hr); rwa [h0] at this
  obtain ⟨η₁, hη₁, hηm⟩ := Metric.continuousAt_iff.1 hc m hm
  set η := min η₁ (min r δ) with hηd
  have hη : 0 < η := by positivity
  have e1 : η ≤ η₁ := min_le_left _ _
  have e2 : η ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hval0 : G 0 = (q : ℂ) := by have := g.val; rwa [h0] at this
  have hball : ∀ z ∈ ball (0 : ℂ) η, G z ∈ ball (q : ℂ) m := fun z hz => by
    have := hηm ((mem_ball.1 hz).trans_le e1); rwa [hval0] at this
  have hs : |(-(η / 4))| < η / 2 := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
  obtain ⟨g', hq⟩ := recentre g e2 hball hs (by linarith)
  have hsb : ball ((-(η / 4) : ℝ) : ℂ) (η / 2) ⊆ ball (0 : ℂ) η := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hq' := abs_lt.1 hq
  have h1 := local_read hp (q := (G ((-(η / 4) : ℝ) : ℂ)).re) (ε := 2 * m) hb
    ((Ioo_subset_Ioo (by linarith) (by linarith)).trans hJ)
  have hin : ∀ z ∈ ball ((-(η / 4) : ℝ) : ℂ) (η / 2) ∩ H, z ∈ halfDisk δ := fun z hz =>
    ⟨hz.2, ball_subset_ball e3 (hsb hz.1)⟩
  obtain ⟨t1, t2, t3, t4⟩ := transfer_aux h1 g' (ε := η / 2) le_rfl (by linarith) (fun z hz => by
    have h3 : dist (G z) q < m := hball z (hsb hz)
    have h4 : dist (q : ℂ) ((G ((-(η / 4) : ℝ) : ℂ)).re : ℂ) < m := by
      rw [dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hq
    exact mem_ball.2 (by linarith [dist_triangle (G z) q ((G ((-(η / 4) : ℝ) : ℂ)).re : ℂ)])) n
    (fun z hz => hF z (hin z hz)) (fun z hz => hL z (hin z hz))
  have h5 := t4 Side.right
  set U := win (ball ((-(η / 4) : ℝ) : ℂ) (η / 2) ∩ H) with hU
  have hUp : points U = _ := points_half _ _
  have hr' : 0 < η / 4 := by positivity
  have hVp : points (hCap (η / 4)) = ball ((0 : ℝ) : ℂ) (η / 4) ∩ H := by rw [cap_pts, halfDisk, inter_comm, h0]
  have hVU : hCap (η / 4) ≤ U := fun z hz => by
    have h6 : z ∈ points (hCap (η / 4)) := hz
    rw [hVp] at h6
    show z ∈ points U
    rw [hUp]
    refine ⟨?_, h6.2⟩
    have h7 := h6.1
    rw [h0, mem_ball, dist_zero_right] at h7
    rw [mem_ball, dist_eq_norm]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr']; linarith
  have h6 := bv_restrict hVU (I := Ioo (-(η / 4)) (η / 4)) hVp h5 (fun x hx => by
    show Side.right.sign * (x - -(η / 4)) ∈ Ioo 0 (η / 2)
    simp only [Side.sign]; constructor <;> linarith [hx.1, hx.2]) (fun x hx => by simpa using hx)
  refine ⟨η / 4, ⟨hr', by linarith⟩, ?_⟩
  have h7 : restrictField (hCap (η / 4)) (coordField U F' L' χ h) = coordField (hCap (η / 4)) F' L' χ h :=
    N21_2.restrictField_pullAdd hVU (fun z hz => (differentiableAt_of_deriv_ne_zero (t3.2 z hz).1).differentiableWithinAt)
      t1 (t2.mono_right hWin_pts.ge) (continuousOn_const.mul t3.1) h
  rw [← h7]; exact h6

end IGBlueprint.Lib.N62_8Fin
