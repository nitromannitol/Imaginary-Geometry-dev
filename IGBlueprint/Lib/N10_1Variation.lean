import IGBlueprint.Lib.N10_1CapExit

/-! On the kept interval, the total variation of the added component
is the absolute value of its terminal coordinate. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N10_1

variable {nL nR : ℕ} (K : CapObs nL nR)
open ProbabilityTheory InteractingSLE.Zhan IGBlueprint.Lib.N2_6
open scoped Classical
variable {Ω : Type*} (S : Proc Ω nL nR) (G : Set Ω) (T : ℕ → Ω → ℝ≥0)
  (M : ℝ) (n : ℕ)

def packRate (s : ℝ) (ω : Ω) : Co nL nR × ℝ :=
  (S.lamG G s ω, logRate K (S.Lam G (T n)) (S.Bg G) (floorAt K M n) s ω)

def packBound : ℝ :=
  (∑ j, (1 + |S.ρL j| / 2) * (|S.xL j| + n) +
    ∑ i, (1 + |S.ρR i| / 2) * (|S.xR i| + n)) + n

variable {K S G T M n}

theorem pack_eq_integral (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω)
    (ω : Ω) (s : ℝ≥0) (hs : s ≤ capExit K S G T M n ω) :
    IntervalIntegrable (packRate K S G T M n · ω) volume 0 s ∧
      pack K S G T M n s ω = pack K S G T M n 0 ω +
      ∫ v in (0 : ℝ)..s, packRate K S G T M n v ω := by
  have h := hs.trans (capExit_le ω).1
  exact augment_density K (floorAt_spec K M n).1 (Proc.continuous_Lam (S := S) hG n)
    (Proc.continuous_Bg (S := S) hG) ω s (Proc.intervalIntegrable_lamG (S := S) hG n ω h)
    (Proc.Lam_eq (S := S) hq hG n ω s h)

theorem logRate_nonpos {U : ℝ≥0 → Ω → Co nL nR} {B : ℝ≥0 → Ω → ℝ}
    {ε s : ℝ} {ω : Ω} : logRate K U B ε s ω ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

theorem pack_log_nonpos (ω : Ω) (t : ℝ≥0) : (pack K S G T M n t ω).2 ≤ 0 := by
  let g := fun s => logRate K (S.Lam G (T n)) (S.Bg G) (floorAt K M n) s ω
  have h : 0 ≤ ∫ s in (0 : ℝ)..t, -g s :=
    intervalIntegral.integral_nonneg t.2 fun _ _ => neg_nonneg.mpr logRate_nonpos
  rw [intervalIntegral.integral_neg,neg_nonneg] at h
  exact h

theorem pack_variation (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω)
    (hinit : startPt S ∉ exitSet (liveRegion K) (ratioQ K) M n) (ω : Ω) :
    ∫ s in (0 : ℝ)..(capExit K S G T M n ω), ‖packRate K S G T M n s ω‖ ≤
      packBound S n := by
  let σ := capExit K S G T M n ω
  let L := fun s => S.lamG G s ω
  let g := fun s => logRate K (S.Lam G (T n)) (S.Bg G) (floorAt K M n) s ω
  let p := packedX K S G T M n σ ω
  have hn : ‖p‖ ≤ n := (packedX_mem hq hG hinit (ω := ω) le_rfl).2.1
  have hn₁ : ‖(S.Lam G (T n) σ ω, S.Bg G σ ω)‖ ≤ (n : ℝ) := by
    rw [Prod.norm_def]
    exact max_le (((norm_fst_le p.1).trans (norm_fst_le p)).trans hn) ((norm_snd_le p).trans hn)
  have hn₂ : |∫ s in (0 : ℝ)..σ, g s| ≤ (n : ℝ) := by
    rw [← Real.norm_eq_abs]
    exact ((norm_snd_le p.1).trans (norm_fst_le p)).trans hn
  have hi : IntervalIntegrable L volume 0 σ := Proc.intervalIntegrable_lamG (S := S) hG n ω (capExit_le ω).1
  have hj : IntervalIntegrable g volume 0 σ :=
    (continuous_logRate K (floorAt_spec K M n).1 (Proc.continuous_Lam (S := S) hG n)
      (Proc.continuous_Bg (S := S) hG) ω).intervalIntegrable 0 σ
  have hv := Proc.integral_norm_lamG_of_bound (S := S) hG ω σ (capExit_le ω).1
    (fun h => capExit_off h) hn₁
  have hgi := (pack_eq_integral hq hG ω σ (le_refl (capExit K S G T M n ω))).1
  calc
    _ ≤ ∫ s in (0 : ℝ)..σ, ‖L s‖ + -g s := by
      refine intervalIntegral.integral_mono_on σ.2 hgi.norm (hi.norm.add hj.neg) fun s _ => ?_
      change ‖(L s,g s)‖ ≤ _
      rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonpos (show g s ≤ 0 from logRate_nonpos)]
      exact max_le (le_add_of_nonneg_right (neg_nonneg.mpr logRate_nonpos))
        (le_add_of_nonneg_left (norm_nonneg _))
    _ ≤ _ := by
      erw [intervalIntegral.integral_add hi.norm hj.neg,intervalIntegral.integral_neg]
      exact add_le_add hv ((neg_le_abs _).trans hn₂)

end IGBlueprint.Lib.N10_1
