import IGBlueprint.Lib.PrintedR4ABranch
import IGBlueprint.Lib.N29_12FinTest
import IGBlueprint.Lib.N29_12FinLoc
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.PrintedR4AGoSample
import IGBlueprint.Lib.N29_12FinRead
import IGBlueprint.JordanOrder

/-!
# A travel disc off the cone reads the singular field as a launch of the ordinary field

On a disc on which the cutoff of the singular field equals the single valued branch `lineK`, the
reading of the travel disc (moved by the cone point, with the sheet of that branch) is the launch of
the ordinary graph in the field with the cutoff part removed.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped Classical NNReal ENNReal ComplexConjugate ContDiff

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint.Lib
open InteractingSLE LQGMetric
open SupercriticalConformalCovariance.GM24 (smoothDist smoothDist_apply)

/-- The sheet of the branch `lineArg`, in coordinates moved to the cone point. -/
def lineSheet (p : ℕ → ℂ) (n : ℕ) : Sheet :=
  ⟨0, fun y => (Real.log ‖y‖ : ℂ) + (lineArg p n (y + p 0) : ℂ) * I⟩

theorem flow_A {κ α β : ℝ} (hκ : 0 < κ) : (Seed.flow κ α β).A = α := by
  have h0 : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  have h1 : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
  have h2 : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold Seed.A Seed.r Seed.σ Seed.flow
  simp only [InteractingSLE.sleLambda, QuantumZipper.chiC, fullTurn]
  field_simp
  rw [Real.sq_sqrt hκ.le]
  ring

theorem exp_lineSheet {p : ℕ → ℂ} {n : ℕ} {y : ℂ} (hy : ∀ k ≤ n, y + p 0 - p k ≠ 0) :
    Complex.exp ((lineSheet p n).log y) = y := by
  have h0 : y ≠ 0 := by simpa using hy 0 (Nat.zero_le _)
  have h1 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 h0
  show Complex.exp ((Real.log ‖y‖ : ℂ) + (lineArg p n (y + p 0) : ℂ) * I) = y
  rw [Complex.exp_add, exp_lineArg hy, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h0),
    unitOf, add_sub_cancel_right, mul_div_cancel₀]
  exact_mod_cast h1

theorem over_lineSheet {p : ℕ → ℂ} {n : ℕ} {O : Window}
    (hO : ∀ y ∈ points O, y + p 0 ∉ cutSet p n) : (lineSheet p n).over O := by
  have hne : ∀ y ∈ points O, ∀ k ≤ n, y + p 0 - p k ≠ 0 := fun y hy k hk =>
    ne_of_notMem_cutSet (hO y hy) hk
  refine ⟨fun y hy => ?_, fun y hy => by
    rw [exp_lineSheet (hne y hy)]; exact (sub_zero y).symm⟩
  have h0 : y ≠ 0 := by simpa using hne y hy 0 (Nat.zero_le _)
  have hc : ContinuousAt (lineSheet p n).log y := by
    refine ContinuousAt.add ?_ (ContinuousAt.mul ?_ continuousAt_const)
    · exact Complex.continuous_ofReal.continuousAt.comp
        (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 h0))
    · refine Complex.continuous_ofReal.continuousAt.comp ?_
      have h1 : ContinuousAt (lineArg p n) (y + p 0) :=
        (harmonicAt_lineArg (hO y hy)).1.continuousAt
      exact h1.comp (f := fun y : ℂ => y + p 0) (continuous_id.add continuous_const).continuousAt
  have h2 : ∀ᶠ v in 𝓝 y, Complex.exp ((lineSheet p n).log v) = v :=
    Filter.eventually_of_mem (O.isOpen.mem_nhds hy) fun v hv => exp_lineSheet (hne v hv)
  exact (HasDerivAt.of_local_left_inverse hc (Complex.hasDerivAt_exp _)
    (Complex.exp_ne_zero _) h2).differentiableAt.differentiableWithinAt

/-- The graph of a travel disc as a function of its three windows. -/
def graphOn (k : ℝ) (V O U : Window) : ModField O (Seed.flow k 0 0).r → Curve :=
  Classical.epsilon fun G : ModField O (Seed.flow k 0 0).r → Curve =>
    Measurable G ∧ ∀ᵐ x ∂exitJoint (Seed.flow k 0 0) (fun _ => 0) V U,
      G (reduceField (Seed.flow k 0 0).r (restrictField O x.2)) = x.1.exitPath V

theorem graph_eq (d : TravelDisk) (k : ℝ) (w : ℂ) :
    d.graph k w = graphOn k (around d.inside w) (around d.collar w) (around d.outer w) := rfl

theorem graphOn_congr {k : ℝ} {V O U V' O' U' : Window} (hV : V = V') (hO : O = O') (hU : U = U')
    {f : Fld O} {f' : Fld O'} (hf : HEq f f') :
    graphOn k V O U (reduceField (Seed.flow k 0 0).r f) =
      graphOn k V' O' U' (reduceField (Seed.flow k 0 0).r f') := by
  subst hV hO hU
  rw [eq_of_heq hf]

theorem heq_moveField {U U' O O' : Window} {z z' : ℂ} {c c' : ℝ} {h : Fld U} {h' : Fld U'}
    (e : O = O') (H : moveField O z c h = moveField O z' c' h') :
    HEq (moveField O z c h) (moveField O' z' c' h') := by
  subst e; exact heq_of_eq H

/-- **A travel disc off the cone reads the singular field as a launch of the ordinary field.** -/
theorem read_sheet {κ α β θ : ℝ} (hκ : 0 < κ) {p : ℕ → ℂ} {n : ℕ} {K : ℂ → ℝ}
    (hK : ContDiff ℝ ∞ K) (B : TravelDisk) (h₀ : HField) (zz : ℂ)
    (hp0 : 0 < (p 0).im)
    (hgood : ∀ w ∈ points B.collar, 0 < w.im ∧ w ∉ cutSet p n ∧ K w = lineK α β p n w) :
    let d : TravelDisk := ⟨B.z - p 0, B.r⟩
    (lineSheet p n).over d.collar ∧
      d.read (Seed.flow κ α β) (zz - p 0) (θ * chi κ) (lineSheet p n)
          (moveField (around hWin (p 0)) (p 0) 0 h₀) =
        (B.graph κ zz (reduceField (Seed.flow κ 0 0).r (moveField (around B.collar zz) zz
          (θ * chi κ) (h₀ - smoothDist upperHalfPlaneOpens
            (fun y => mirrorPart α β (p 0) y - K y))))).map (translate (zz - p 0)) := by
  intro d
  set z := p 0 with hz
  set Y : ℂ → ℝ := fun y => mirrorPart α β z y - K y with hY
  have hcol : ∀ (x : ℂ) (r : ℝ), x ∈ points (ballWin (B.z - z) r) ↔ x + z ∈ points (ballWin B.z r) := by
    intro x r
    have e : ∀ (c : ℂ) (ρ : ℝ), points (ballWin c ρ) = ball c ρ := fun c ρ => N25_2.points_ballWin c ρ
    rw [e, e, mem_ball, mem_ball, dist_eq_norm,
      dist_eq_norm, show x - (B.z - z) = x + z - B.z by ring]
  have hover : (lineSheet p n).over d.collar :=
    over_lineSheet fun y hy => (hgood (y + z) ((hcol y _).1 hy)).2.1
  refine ⟨hover, ?_⟩
  have hwin : ∀ r : ℝ, around (ballWin (B.z - z) r) (zz - z) = around (ballWin B.z r) zz := by
    intro r
    rw [N29_12Fin.around_ball, N29_12Fin.around_ball, show B.z - z - (zz - z) = B.z - zz by ring]
  unfold TravelDisk.read
  dsimp only
  congr 1
  rw [graph_eq, graph_eq]
  refine graphOn_congr (hwin _) (hwin _) (hwin _) (heq_moveField (hwin _) ?_)
  set O := around d.collar (zz - z) with hOdef
  have hO : ∀ x ∈ points O, x + zz ∈ points B.collar := fun x hx => by
    rw [hOdef] at hx
    have := N25_1Fin.mem_around.1 hx
    have := (hcol _ _).1 this
    rwa [show x + (zz - z) + z = x + zz by ring] at this
  have hOd : ∀ x ∈ points O, x + (zz - z) ∈ points d.collar := fun x hx => by
    rw [hOdef] at hx; exact N25_1Fin.mem_around.1 hx
  symm
  show moveField O zz (θ * chi κ) (h₀ - smoothDist upperHalfPlaneOpens Y) =
      moveField O (zz - z) (θ * chi κ) ((lineSheet p n).field d.collar (Seed.flow κ α β)
        (moveField (around hWin z) z 0 h₀))
  refine N25_2.fld_ext fun φ => ?_
  have hH : ∀ x ∈ points O, x + zz ∈ points hWin := fun x hx => (hgood _ (hO x hx)).1
  have hdV : d.collar ≤ around hWin z := fun y hy =>
    N25_1Fin.mem_around.2 (hgood _ ((hcol y _).1 hy)).1
  have hdH : ∀ x ∈ points d.collar, x + z ∈ points hWin := fun x hx =>
    N25_1Fin.mem_around.1 (hdV hx)
  rw [N28_2Fin.moveField_apply hH, N28_2Fin.moveField_apply hOd]
  congr 1
  set ψ := N28_2Fin.bk (zz - z) hOd φ with hψ
  set χ := N28_2Fin.bk zz hH φ with hχ
  have hsub : (h₀ - smoothDist upperHalfPlaneOpens Y) χ =
      h₀ χ - smoothDist upperHalfPlaneOpens Y χ := rfl
  have hadd : (lineSheet p n).field d.collar (Seed.flow κ α β)
        (moveField (around hWin z) z 0 h₀) ψ =
      restrictField d.collar (moveField (around hWin z) z 0 h₀) ψ +
        regular d.collar ((lineSheet p n).insertion (Seed.flow κ α β)) ψ := rfl
  have hYc : ContinuousOn Y (upperHalfPlaneOpens : Set ℂ) := by
    intro y hy
    have hy' : 0 < y.im := hy
    have hs : y - conj z ∈ slitPlane := Or.inr (by
      rw [sub_im, conj_im]; linarith)
    refine ContinuousAt.continuousWithinAt (ContinuousAt.sub ?_ hK.continuous.continuousAt)
    have h0 : y - conj z ≠ 0 := slitPlane_ne_zero hs
    refine ContinuousAt.add (continuousAt_const.mul ?_) (continuousAt_const.mul ?_)
    · exact (continuousAt_arg hs).comp (f := fun y : ℂ => y - conj z)
        (continuous_sub_right _).continuousAt
    · exact (continuous_sub_right _).continuousAt.norm.log (norm_ne_zero_iff.2 h0)
  have hinsc : ContinuousOn ((lineSheet p n).insertion (Seed.flow κ α β)) (points d.collar) := by
    have h1 := hover.1.continuousOn
    exact ((continuous_const.continuousOn).mul (Complex.continuous_im.comp_continuousOn h1)).sub
      ((continuous_const.continuousOn).mul (Complex.continuous_re.comp_continuousOn h1))
  rw [hsub, hadd, N29_12Fin.restrict_moveField hdV (fun w hw => N25_1Fin.mem_around.1 hw),
    N28_2Fin.moveField_apply hdH, zero_mul, add_zero,
    smoothDist_apply hYc,
    N25_2.regular_apply (hinsc.locallyIntegrableOn d.collar.isOpen.measurableSet)]
  have hbk : N28_2Fin.bk z hdH ψ = χ := by
    refine DFunLike.ext _ _ fun u => ?_
    rw [N28_2Fin.bk_apply, hψ, hχ, N28_2Fin.bk_apply, N28_2Fin.bk_apply]
    congr 1; ring
  rw [hbk, sub_eq_add_neg, ← integral_neg]
  congr 1
  have hshift : ∫ y, (lineSheet p n).insertion (Seed.flow κ α β) y * ψ y =
      ∫ u, (lineSheet p n).insertion (Seed.flow κ α β) (u - z) * ψ (u - z) :=
    (integral_sub_right_eq_self
      (fun y => (lineSheet p n).insertion (Seed.flow κ α β) y * ψ y) z).symm
  rw [hshift]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hψu : ψ (u - z) = φ (u - zz) := by
    rw [hψ, N28_2Fin.bk_apply]; congr 1; ring
  have hχu : χ u = φ (u - zz) := by rw [hχ, N28_2Fin.bk_apply]
  show -(χ u * Y u) = (lineSheet p n).insertion (Seed.flow κ α β) (u - z) * ψ (u - z)
  rw [hψu, hχu]
  by_cases hu : φ (u - zz) = 0
  · rw [hu]; ring
  have hmem : u ∈ points B.collar := by
    have := hO _ (φ.tsupport_subset (subset_tsupport _ hu))
    rwa [sub_add_cancel] at this
  have hins : (lineSheet p n).insertion (Seed.flow κ α β) (u - z) = -Y u := by
    have huz : u - z + p 0 = u := by rw [← hz]; ring
    unfold Sheet.insertion
    rw [flow_A hκ]
    show -α * ((Real.log ‖u - z‖ : ℂ) + (lineArg p n (u - z + p 0) : ℂ) * I).im -
      β * ((Real.log ‖u - z‖ : ℂ) + (lineArg p n (u - z + p 0) : ℂ) * I).re = -Y u
    rw [huz]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, add_re, mul_re, mul_one,
      mul_zero, add_zero, zero_add, sub_zero, sub_self]
    rw [hY]
    simp only [mirrorPart, (hgood u hmem).2.2, lineK, ← hz]
    ring
  rw [hins]; ring

end IGBlueprint.PrintedIV.R4A
