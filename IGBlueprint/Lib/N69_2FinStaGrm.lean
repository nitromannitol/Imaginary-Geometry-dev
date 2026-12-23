import IGBlueprint.Lib.N69_2FinResA
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N63_3FinFld
import IGBlueprint.Lib.N62_8FinPrHlp
import IGBlueprint.Lib.N50_2FinYTrf
import InteractingSLE.Spec.Supplement.R6RefPhase

/-!
# Node 69.2, `StartStep`: two samples compared through a conformal map of a half disc

`P` is conformal in a half disc at `0`, continuous and real on the real points, `P 0 = 0`. **`germ_go`**: if the fields of two samples agree through `P` up to a constant,
and the two words have the same weights at the root, then the constant is that of the argument, and the two paths agree through `P` up to a positive radius.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads bv_shift cap_pts)
open IGBlueprint.Lib.N59_2Fin (RH Germ LocalRead points_half isOpen_uh)
open IGBlueprint.Lib.N62_4 (openingWord)
open InteractingSLE.R16 (IsRealBoundaryConformal)
open QuantumZipper.CA (schwarzReflect)

/-- A constant added to the additive term. -/
theorem pull_cst {U V : Window} {G : ℂ → ℂ} {a : ℂ → ℝ} (h1 : DifferentiableOn ℂ G (points V)) (h2 : InjOn G (points V)) (h3 : MapsTo G (points V) (points U))
    (h4 : ContinuousOn a (points V)) (h : Fld U) (e : ℝ) : pullAdd V G (fun z => a z + e) h = shift (pullAdd V G a h) e := by
  rw [← N50_2Fin.LowY.id_shift e (pullAdd V G a h), N4_6FieldCompose.pullAdd_comp (U := U) (V := V) (W := V) (f := G) (g := fun u => u) (a := a)
    (b := fun _ => e) h1 h2 h3 h4 differentiableOn_id (fun _ _ _ _ h => h) (fun _ hz => hz) continuousOn_const h]
  rfl

theorem self_coord (χ : ℝ) (g : HField) : coordField hWin (fun z : ℂ => z) (fun _ => 0) χ g = g := N63_3Fin.coord_id χ g

/-- The heights of a sample at the root. -/
theorem read_root {k : ℝ} {w : Word} {g : HField} (hR : Reads k w g) :
    ∃ ε > 0, LocalRead (fun z => z) (fun _ => 0) 0 ε (chi k) g fun s => s.sign * lam k * (1 + w.cum s 0) :=
  N59_1Fin.read_tip N28_2P2.plate_id (by rwa [self_coord])

theorem cap_ball (r : ℝ) : points (hCap r) = ball ((0 : ℝ) : ℂ) r ∩ H := by rw [cap_pts, Complex.ofReal_zero, inter_comm]; rfl

/-- **Two samples compared through a conformal map of a half disc.** -/
theorem germ_go {k : ℝ} {C : Set Sample} (hR : Rigid k C) (hC : ∀ p ∈ C, Reads k p.1 p.2.2) {w₁ w₂ : Word} {c₁ c₂ : Curve} {g₁ g₂ : HField}
    (h₁ : (w₁, (c₁, g₁)) ∈ C) (h₂ : (w₂, (c₂, g₂)) ∈ C) (hW : openingWord w₁ = openingWord w₂) {P : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hP : IsRealBoundaryConformal P 0 r) (hP0 : P 0 = 0) {α : ℂ → ℝ} (hα : Lift (points (hCap r)) P α) {e : ℝ}
    (hf : restrictField (hCap r) g₁ = shift (coordField (hCap r) P α (chi k) g₂) e) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ ContinuousOn σ (Icc 0 t) ∧ StrictMonoOn σ (Icc 0 t) ∧ MapsTo σ (Icc 0 t) (Ico 0 1) ∧
      (∀ u ∈ Icc 0 t, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < r ∧ c₁.run u = pt z ∧ c₂.run (σ u) = pt (P z)) ∧ c₁.run t ≠ pt 0 := by
  have h00 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  set G := schwarzReflect P with hG
  have hGP : ∀ z : ℂ, 0 ≤ z.im → G z = P z := fun z hz => ite_eq_left hz
  have hd := hP.differentiableOn_schwarzReflect
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) r → (G x).im = 0 := fun x hx => (hP.im_schwarzReflect hx).2.1 (Complex.ofReal_im x)
  have hpos := (hP.deriv_schwarzReflect_pos (y := 0) (mem_ball_self hr)).2
  have hdd : DifferentiableOn ℂ (deriv G) (ball ((0 : ℝ) : ℂ) r) := hd.deriv isOpen_ball
  obtain ⟨δ, hδ, hre⟩ := Metric.eventually_nhds_iff.1 ((Complex.continuous_re.continuousAt.comp
    (hdd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt).eventually (lt_mem_nhds hpos))
  obtain ⟨δ₁, hδ₁, m1⟩ := below_marks w₁
  obtain ⟨δ₂, hδ₂, m2⟩ := below_marks w₂
  have hG0 : G 0 = 0 := by rw [hGP 0 (by simp), hP0]
  obtain ⟨δ₃, hδ₃, m3⟩ := Metric.continuousAt_iff.1 (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt δ₂ hδ₂
  set R := min (min r δ) (min δ₁ δ₃) with hRd
  have hR0 : 0 < R := lt_min (lt_min hr hδ) (lt_min hδ₁ hδ₃)
  have hRr : R ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hB : ball ((0 : ℝ) : ℂ) R ⊆ ball ((0 : ℝ) : ℂ) r := ball_subset_ball hRr
  have hre' : ∀ z ∈ ball ((0 : ℝ) : ℂ) R, 0 < (deriv G z).re := fun z hz => hre ((mem_ball.1 hz).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hRH : RH G 0 R := ⟨hd.mono hB, fun x hx => hreal x (hB hx)⟩
  -- the number of turns
  set D := ball ((0 : ℝ) : ℂ) R ∩ H with hD
  have hDc : IsPreconnected D := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hDr : D ⊆ points (hCap r) := by rw [cap_ball]; exact inter_subset_inter_left _ hB
  have hdP : ∀ z ∈ D, deriv P z = deriv G z := fun z hz => by
    refine (Filter.EventuallyEq.deriv_eq ?_).symm
    filter_upwards [isOpen_uh.mem_nhds hz.2] with v hv using hGP v (le_of_lt hv)
  have hcg := N59_2Fin.continuousOn_arg_deriv hRH hre'
  have hlift : ∀ z ∈ D, ArgOf (α z) (deriv G z) ∧ ArgOf (Complex.arg (deriv G z)) (deriv G z) := fun z hz =>
    ⟨hdP z hz ▸ hα.2 z (hDr hz), N59_2Fin.argOf_principal fun h => by have := hre' z hz.1; rw [h] at this; simp at this⟩
  set z0 : ℂ := (R / 2 : ℝ) * Complex.I with hz0
  have hz0D : z0 ∈ D := by
    refine ⟨?_, show 0 < z0.im by simp [hz0, hR0]⟩
    rw [h00, mem_ball_zero_iff, hz0, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  obtain ⟨n, hn⟩ := N4_1Gap.argOf_turns (hlift z0 hz0D).1 (hlift z0 hz0D).2
  have key : ∀ z ∈ D, α z = Complex.arg (deriv G z) + n * (2 * π) := fun z hz => by
    have h4 := N4_1Gap.lifts_sub_const hDc (hα.1.mono hDr) (hcg.mono inter_subset_left) hlift hz hz0D
    rw [hn] at h4
    linarith
  -- the constant, by the heights at the root
  obtain ⟨ε₁, hε₁, r₁⟩ := read_root (hC _ h₁)
  obtain ⟨ε₂, hε₂, r₂⟩ := read_root (hC _ h₂)
  obtain ⟨Ψ, r', ρ, hr', -, hg⟩ := N59_2Fin.exists_germ hR0 hRH (fun z hz h => (hP.im_schwarzReflect (hB hz)).2.2 h) hre'
  have hq : (G ((0 : ℝ) : ℂ)).re = 0 := by rw [h00, hG0]; rfl
  rw [hq] at hg
  obtain ⟨ε₃, hε₃, r₃⟩ := N59_2Fin.read_transfer (F' := P) (L' := α) r₂ hε₂ hg hr' hR0 n (fun z hz => (hGP z (le_of_lt hz.2)).symm) fun z hz => by
    rw [key z hz, zero_add]
  set ε := min (min ε₁ ε₃) R with hεd
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₃) hR0
  have q₁ := (r₁.shrink ((min_le_left _ _).trans (min_le_left _ _) : ε ≤ ε₁)).2.2.2 .right
  have q₃ := (r₃.shrink ((min_le_left _ _).trans (min_le_right _ _) : ε ≤ ε₃)).2.2.2 .right
  have hUp := points_half 0 ε
  have hUr : win (ball ((0 : ℝ) : ℂ) ε ∩ H) ≤ hCap r := fun z hz => by
    have h1 : z ∈ points (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) := hz
    rw [hUp] at h1
    have h2 : z ∈ points (hCap r) := by rw [cap_ball]; exact ⟨ball_subset_ball ((min_le_right _ _).trans hRr) h1.1, h1.2⟩
    exact h2
  have hPd : DifferentiableOn ℂ P (points (hCap r)) := by rw [cap_ball, inter_comm]; exact hP.1
  have hPi : InjOn P (points (hCap r)) := by rw [cap_ball, inter_comm]; exact hP.2.2.2.2
  have hPm : MapsTo P (points (hCap r)) (points hWin) := by rw [cap_ball, inter_comm]; exact hP.2.2.2.1
  have hcα : ContinuousOn (fun z => -chi k * α z) (points (hCap r)) := continuousOn_const.mul hα.1
  have hid : coordField (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) (fun z => z) (fun _ => 0) (chi k) g₁ =
      shift (coordField (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) P α (chi k) g₂) e := by
    have h1 := congrArg (restrictField (win (ball ((0 : ℝ) : ℂ) ε ∩ H))) hf
    rw [N21_2.restrictField_trans hUr (N62_8Fin.hCap_sub r), N21_2.restrict_shift hUr] at h1
    rw [show coordField (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) (fun z => z) (fun _ => 0) (chi k) g₁ = _ from N62_8Fin.coord_id (N62_8Fin.win_le 0 ε) g₁, h1]
    congr 1
    exact N21_2.restrictField_pullAdd hUr hPd hPi hPm hcα g₂
  rw [hid] at q₁
  have hcum : w₁.cum .right 0 = w₂.cum .right 0 := by
    have h1 : w₁.cum .right 0 :: ([] : List ℝ) = w₂.cum .right 0 :: [] := congrArg (fun w : Word => w.right.map Prod.snd) hW
    exact (List.cons.inj h1).1
  have he : e = chi k * (n * (2 * π)) := by
    have h1 := N59_2Fin.boundaryValue_unique (isOpen_Ioo.preimage (by fun_prop)) ?_ q₁ (bv_shift (c := e) q₃)
    · simp only [hcum] at h1; linarith
    · exact ⟨ε / 2, show Side.right.sign * (ε / 2 - 0) ∈ Ioo 0 ε by simp only [Side.sign, one_mul, sub_zero]; constructor <;> linarith⟩
  -- the comparison
  have hsl : ∀ z ∈ ball (0 : ℂ) R, deriv G z ∈ Complex.slitPlane := fun z hz => Or.inl (hre' z (h00.symm ▸ hz))
  have hRsub : hCap R ≤ hCap r := fun z hz => by
    have h1 : z ∈ points (hCap R) := hz
    rw [cap_ball] at h1
    exact hDr h1
  have hG' : hCap R = hCap R := rfl
  rw [h00] at hB hdd hd
  have hdd' := hdd.mono hB
  have hcD : points (hCap R) = D := cap_ball R
  obtain ⟨t, ht, s, s0, sc, sm, sI, hrun, z₁, hz₁, hz₁'⟩ := hR w₁ w₂ c₁ c₂ g₁ g₂ h₁ h₂ hW G (fun z => Complex.log (deriv G z)) R hR0 (hd.mono hB)
    ((h00 ▸ hP.injOn_schwarzReflect).mono hB) hG0
    (fun z hz => (hP.im_schwarzReflect (h00.symm ▸ hB hz.2)).1 hz.1) (hdd'.clog hsl)
    (fun z hz => Complex.exp_log (Complex.slitPlane_ne_zero (hsl z hz)))
    (fun y hy => by
      have hy' : (y : ℂ) ∈ ball ((0 : ℝ) : ℂ) R := by rwa [h00, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact ⟨hRH.real y hy', by rw [Complex.log_im]; exact N59_2Fin.arg_deriv_real hRH hre' y hy'⟩)
    (fun s y hy h => m1 s y hy (h.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    (fun s y hy v hv h => m2 s y hy (by
      have h1 := m3 (x := (v : ℂ)) (by
        rw [h00, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hv.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      rw [h00, show schwarzReflect P 0 = 0 from hG0, dist_zero_right] at h1
      rw [h]; exact (Complex.abs_re_le_norm _).trans_lt h1))
    (by
      have h1 := congrArg (restrictField (hCap R)) hf
      rw [N21_2.restrictField_trans hRsub (N62_8Fin.hCap_sub r), N21_2.restrict_shift hRsub] at h1
      rw [h1, show restrictField (hCap R) (coordField (hCap r) P α (chi k) g₂) = coordField (hCap R) P α (chi k) g₂ from
        N21_2.restrictField_pullAdd hRsub hPd hPi hPm hcα g₂]
      show shift (pullAdd (hCap R) P (fun z => -chi k * α z) g₂) e = _
      rw [← pull_cst (hPd.mono hRsub) (hPi.mono hRsub) (hPm.mono_left hRsub) (hcα.mono hRsub)]
      refine N4_6FieldRead.pullAdd_congr_on g₂ (fun z hz => ?_) (fun z hz => ?_)
      · exact (hGP z (le_of_lt (hcD ▸ hz : z ∈ D).2)).symm
      · show -chi k * α z + e = -chi k * (Complex.log (deriv G z)).im
        rw [key z (hcD ▸ hz), he, Complex.log_im]; ring)
    (R / 2) ⟨by positivity, by linarith⟩
  refine ⟨t, ht, s, s0, sc, sm, sI, fun v hv => ?_, fun h => ?_⟩
  · obtain ⟨z, a1, a2, a3, a4⟩ := hrun v hv
    exact ⟨z, a1, a2.trans_le hRr, a3, by rw [a4, hGP z a1]⟩
  · rw [hz₁] at h
    rw [OnePoint.coe_injective h, norm_zero] at hz₁'
    linarith

end IGBlueprint.Lib.N69_2Fin
