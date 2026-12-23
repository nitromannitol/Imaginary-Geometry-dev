import IGBlueprint.Lib.N62_8FinDetMrk
import IGBlueprint.Lib.N27_4FinZip
import IGBlueprint.Lib.N69_2FinStaGrm
import QuantumZipper.Proofs.Complex.KoebeBasic

/-!
# Node 72.8, `Goi.TwinStep`: marks and turns at an inner tip

`mark_real`: the chart of the past sends the marks of the remaining word to real points. `opening_none`: a word without mark at the root has no weight there.
`exists_theta`: the logarithm of the derivative of a real conformal map on a disc. `field_theta`: when two samples have the heights of their words and no weight at the root, and their
fields agree through a real conformal map with some lift of the argument, then they agree with the lift that is zero on the real line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real ComplexOrder

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap)
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N62_8Fin (Reads bv_shift cap_pts)
open IGBlueprint.Lib.N59_2Fin (RH LocalRead points_half isOpen_uh)
open QuantumZipper (Hbar)

/-- **The marks go to real points.** -/
theorem mark_real {v : Word} {X : Stage} (h : Reg v X) {t : ℝ≥0} (h0 : 0 < t) (ht : (t : ℝ≥0∞) < X.life) {s : Side} {y : ℝ} (hy : y ∈ (X.reword v t).sites s) :
    (zipMap X t y).im = 0 := by
  obtain ⟨T, U, hT, hU, hU0, hUt, hη, hUE, hR, hL, hZ⟩ := N62_8Fin.tip_data h.gen h.fr.1 h.zero h.tr ht
  have hB := hη.hasBdryLimits hU hU0 t.coe_nonneg hT
  suffices h1 : ∃ r : ℝ, X.zipChart t (realPt y) = realPt r by
    obtain ⟨r, h1⟩ := h1
    show (value (X.zipChart t (realPt y))).im = 0
    rw [h1]; exact Complex.ofReal_im r
  obtain ⟨b, hb⟩ := hy
  cases s
  · have hb' : (y, b) ∈ List.ofFn fun i => (X.toDrive.left v i t - X.W t, v.ρL i) := by
      simpa [Word.atSide, Side.select, Stage.reword] using hb
    obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 hb'
    obtain ⟨r, -, h1⟩ := N62_8Fin.back_left hU hU0 t.coe_nonneg hB (v.xL i)
    refine ⟨r, ?_⟩
    rw [← show X.toDrive.left v i t - X.W t = y from congrArg Prod.fst hi, hL i, ← hUt]
    exact (hZ h0 _ (by simp [Hbar])).trans (congrArg pt h1)
  · have hb' : (y, b) ∈ List.ofFn fun i => (X.toDrive.right v i t - X.W t, v.ρR i) := by
      simpa [Word.atSide, Side.select, Stage.reword] using hb
    obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 hb'
    obtain ⟨r, -, h1⟩ := N62_8Fin.back_right hU hU0 t.coe_nonneg hB (v.xR i)
    refine ⟨r, ?_⟩
    rw [← show X.toDrive.right v i t - X.W t = y from congrArg Prod.fst hi, hR i, ← hUt]
    exact (hZ h0 _ (by simp [Hbar])).trans (congrArg pt h1)

/-- No mark at the root, no weight at the root. -/
theorem cum_none {w : Word} {s : Side} (h : (0 : ℝ) ∉ w.sites s) : w.cum s 0 = 0 := by
  unfold Word.cum
  refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => h ?_
  have h1 : ((w.atSide s).get i).1 = 0 := abs_nonpos_iff.1 hi
  exact ⟨((w.atSide s).get i).2, by rw [← h1]; exact List.get_mem _ _⟩

theorem opening_none {w₁ w₂ : Word} (h₁ : ∀ s, (0 : ℝ) ∉ w₁.sites s) (h₂ : ∀ s, (0 : ℝ) ∉ w₂.sites s) : openingWord w₁ = openingWord w₂ := by
  unfold openingWord
  rw [cum_none (h₁ _), cum_none (h₁ _), cum_none (h₂ _), cum_none (h₂ _)]

variable {P : ℂ → ℂ} {R : ℝ}

theorem real_ball {x : ℝ} : (x : ℂ) ∈ ball (0 : ℂ) R ↔ |x| < R := by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]

theorem argOf_pos {z : ℂ} (hz : 0 < z) : ArgOf 0 z := by
  have h1 : z = (z.re : ℂ) := Complex.ext rfl (by rw [Complex.lt_def] at hz; simpa using hz.2.symm)
  have h2 : 0 < z.re := by rw [Complex.lt_def] at hz; exact hz.1
  refine ⟨hz.ne', ?_⟩
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]; simp [cis]

/-- **The logarithm of the derivative**, real on the real line. -/
theorem exists_theta (hR : 0 < R) (hd : DifferentiableOn ℂ P (ball 0 R)) (hi : InjOn P (ball 0 R)) (hr : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) R → (P x).im = 0 ∧ 0 < deriv P x) :
    ∃ ϑ : ℂ → ℂ, DifferentiableOn ℂ ϑ (ball 0 R) ∧ (∀ z ∈ ball (0 : ℂ) R, Complex.exp (ϑ z) = deriv P z) ∧ ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) R → (ϑ x).im = 0 := by
  have hne : ∀ z ∈ ball (0 : ℂ) R, deriv P z ≠ 0 := fun z hz => QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi hz
  obtain ⟨ϑ, h1, h2⟩ := QuantumZipper.CA.Koebe.exists_log_of_ne_zero_ball (hd.deriv isOpen_ball) hne
  have h0 : ((0 : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by rw [Complex.ofReal_zero]; exact mem_ball_self hR
  have harg : ∀ z ∈ ball (0 : ℂ) R, ArgOf (ϑ z).im (deriv P z) := fun z hz => by
    refine ⟨hne z hz, ?_⟩
    rw [← h2 z hz, Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  obtain ⟨n, hn⟩ := N4_1Gap.argOf_turns (harg _ h0) (argOf_pos (hr 0 h0).2)
  rw [sub_zero] at hn
  have hU : IsPreconnected {x : ℝ | (x : ℂ) ∈ ball (0 : ℂ) R} := by
    rw [show {x : ℝ | (x : ℂ) ∈ ball (0 : ℂ) R} = Ioo (-R) R from by ext x; exact real_ball.trans abs_lt]
    exact isPreconnected_Ioo
  refine ⟨fun z => ϑ z - (n * (2 * π) : ℝ) * Complex.I, h1.sub_const _, fun z hz => ?_, fun x hx => ?_⟩
  · rw [Complex.exp_sub, h2 z hz]
    have : Complex.exp ((n * (2 * π) : ℝ) * Complex.I) = 1 := Complex.exp_eq_one_iff.2 ⟨n, by push_cast; ring⟩
    rw [this, div_one]
  · have h3 := N4_1Gap.lifts_sub_const (a := fun x : ℝ => (ϑ x).im) (b := fun _ => 0) (v := fun x : ℝ => deriv P x) hU
      (Complex.continuous_im.comp_continuousOn (h1.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx => hx)) continuousOn_const
      (fun x hx => ⟨harg _ hx, argOf_pos (hr x hx).2⟩) (show x ∈ {x : ℝ | (x : ℂ) ∈ ball (0 : ℂ) R} from hx) h0
    simp only [sub_zero] at h3
    rw [Complex.sub_im, h3, hn]; simp

/-- **The fields agree with the lift which is zero on the real line.** -/
theorem field_theta {k : ℝ} {w₁ w₂ : Word} {g₁ g₂ : HField} (hR₁ : Reads k w₁ g₁) (hR₂ : Reads k w₂ g₂) (hcum : w₁.cum .right 0 = w₂.cum .right 0) (hR : 0 < R)
    (hd : DifferentiableOn ℂ P (ball 0 R)) (hi : InjOn P (ball 0 R)) (h0 : P 0 = 0) (hsg : ∀ z ∈ ball (0 : ℂ) R, z.im < 0 → (P z).im < 0) (hH : MapsTo P (halfDisk R) H)
    (hr : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) R → (P x).im = 0 ∧ 0 < deriv P x) {β : ℂ → ℝ} (hl : Lift (halfDisk R) P β) {ϑ : ℂ → ℂ} (hϑ : DifferentiableOn ℂ ϑ (ball 0 R))
    (he : ∀ z ∈ ball (0 : ℂ) R, Complex.exp (ϑ z) = deriv P z) (hϑr : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) R → (ϑ x).im = 0)
    (hf : restrictField (hCap R) g₁ = coordField (hCap R) P β (chi k) g₂) : restrictField (hCap R) g₁ = coordField (hCap R) P (fun z => (ϑ z).im) (chi k) g₂ := by
  have h00 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hne : ∀ z ∈ ball (0 : ℂ) R, deriv P z ≠ 0 := fun z hz => QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi hz
  have harg : ∀ z ∈ ball (0 : ℂ) R, ArgOf (ϑ z).im (deriv P z) := fun z hz => by
    refine ⟨hne z hz, ?_⟩
    rw [← he z hz, Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  have hϑc : ContinuousOn (fun z => (ϑ z).im) (ball (0 : ℂ) R) := Complex.continuous_im.comp_continuousOn hϑ.continuousOn
  have hsub : halfDisk R ⊆ ball (0 : ℂ) R := fun z hz => hz.2
  have hDc : IsPreconnected (halfDisk R) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  set z0 : ℂ := (R / 2 : ℝ) * Complex.I with hz0
  have hz0D : z0 ∈ halfDisk R := by
    refine ⟨show 0 < z0.im by simp [hz0, hR], ?_⟩
    rw [mem_ball_zero_iff, hz0, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  obtain ⟨n, hn⟩ := N4_1Gap.argOf_turns (hl.2 z0 hz0D) (harg z0 (hsub hz0D))
  have key : ∀ z ∈ halfDisk R, β z = (ϑ z).im + n * (2 * π) := fun z hz => by
    have h4 := N4_1Gap.lifts_sub_const hDc hl.1 (hϑc.mono hsub) (fun z hz => ⟨hl.2 z hz, harg z (hsub hz)⟩) hz hz0D
    rw [hn] at h4
    linarith
  -- a small disc with a derivative of positive real part
  have hdd : DifferentiableOn ℂ (deriv P) (ball 0 R) := hd.deriv isOpen_ball
  have hpos : 0 < (deriv P 0).re := by
    have := (hr 0 (by rw [h00]; exact mem_ball_self hR)).2
    rw [h00, Complex.lt_def] at this; exact this.1
  obtain ⟨δ, hδ, hre⟩ := Metric.eventually_nhds_iff.1 ((Complex.continuous_re.continuousAt.comp
    (hdd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt).eventually (lt_mem_nhds hpos))
  set r := min R δ with hrd
  have hr0 : 0 < r := lt_min hR hδ
  have hB : ball ((0 : ℝ) : ℂ) r ⊆ ball (0 : ℂ) R := by rw [h00]; exact ball_subset_ball (min_le_left _ _)
  have hre' : ∀ z ∈ ball ((0 : ℝ) : ℂ) r, 0 < (deriv P z).re := fun z hz => hre (by rw [h00] at hz; exact (mem_ball.1 hz).trans_le (min_le_right _ _))
  have hRH : RH P 0 r := ⟨hd.mono hB, fun x hx => (hr x (hB hx)).1⟩
  have hcg := N59_2Fin.continuousOn_arg_deriv hRH hre'
  have key2 : ∀ z ∈ ball ((0 : ℝ) : ℂ) r, (ϑ z).im = Complex.arg (deriv P z) := fun z hz => by
    have h4 := N4_1Gap.lifts_sub_const (convex_ball _ _).isPreconnected (hϑc.mono hB) hcg (fun z hz => ⟨harg z (hB hz), N59_2Fin.argOf_principal (hne z (hB hz))⟩) hz (mem_ball_self hr0)
    rw [hϑr 0 (hB (mem_ball_self hr0)), N59_2Fin.arg_deriv_real hRH hre' 0 (mem_ball_self hr0)] at h4
    linarith
  -- the number of turns, by the heights at the root
  obtain ⟨ε₁, hε₁, r₁⟩ := N69_2Fin.read_root hR₁
  obtain ⟨ε₂, hε₂, r₂⟩ := N69_2Fin.read_root hR₂
  obtain ⟨Ψ, r', ρ, hr', -, hg⟩ := N59_2Fin.exists_germ hr0 hRH (fun z hz h => hsg z (hB hz) h) hre'
  have hq : (P ((0 : ℝ) : ℂ)).re = 0 := by rw [h00, h0]; rfl
  rw [hq] at hg
  obtain ⟨ε₃, hε₃, r₃⟩ := N59_2Fin.read_transfer (F' := P) (L' := β) r₂ hε₂ hg hr' hr0 n (fun z _ => rfl) fun z hz => by
    rw [key z ⟨hz.2, hB hz.1⟩, key2 z hz.1, zero_add]
  set ε := min (min ε₁ ε₃) R with hεd
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₃) hR
  have q₁ := (r₁.shrink ((min_le_left _ _).trans (min_le_left _ _) : ε ≤ ε₁)).2.2.2 .right
  have q₃ := (r₃.shrink ((min_le_left _ _).trans (min_le_right _ _) : ε ≤ ε₃)).2.2.2 .right
  have hUp := points_half 0 ε
  have hUr : win (ball ((0 : ℝ) : ℂ) ε ∩ H) ≤ hCap R := fun z hz => by
    have h1 : z ∈ points (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) := hz
    rw [hUp, h00] at h1
    have h2 : z ∈ points (hCap R) := by rw [cap_pts]; exact ⟨h1.2, ball_subset_ball (min_le_right _ _) h1.1⟩
    exact h2
  have hPd : DifferentiableOn ℂ P (points (hCap R)) := by rw [cap_pts]; exact hd.mono hsub
  have hPi : InjOn P (points (hCap R)) := by rw [cap_pts]; exact hi.mono hsub
  have hPm : MapsTo P (points (hCap R)) (points hWin) := by rw [cap_pts]; exact hH
  have hcα : ContinuousOn (fun z => -chi k * β z) (points (hCap R)) := by rw [cap_pts]; exact continuousOn_const.mul hl.1
  have hid : coordField (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) (fun z => z) (fun _ => 0) (chi k) g₁ = coordField (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) P β (chi k) g₂ := by
    have h1 := congrArg (restrictField (win (ball ((0 : ℝ) : ℂ) ε ∩ H))) hf
    rw [N21_2.restrictField_trans hUr (N62_8Fin.hCap_sub R)] at h1
    rw [show coordField (win (ball ((0 : ℝ) : ℂ) ε ∩ H)) (fun z => z) (fun _ => 0) (chi k) g₁ = _ from N62_8Fin.coord_id (N62_8Fin.win_le 0 ε) g₁, h1]
    exact N21_2.restrictField_pullAdd hUr hPd hPi hPm hcα g₂
  rw [hid] at q₁
  have hz : chi k * (n * (2 * π)) = 0 := by
    have h1 := N59_2Fin.boundaryValue_unique (isOpen_Ioo.preimage (by fun_prop)) ?_ q₁ q₃
    · simp only [hcum] at h1; linarith
    · exact ⟨ε / 2, show Side.right.sign * (ε / 2 - 0) ∈ Ioo 0 ε by simp only [Side.sign, one_mul, sub_zero]; constructor <;> linarith⟩
  rw [hf]
  refine N4_6FieldRead.pullAdd_congr_on g₂ (fun _ _ => rfl) fun z hz' => ?_
  rw [cap_pts] at hz'
  show -chi k * β z = -chi k * (ϑ z).im
  rw [key z hz']; linear_combination -hz

end IGBlueprint.Lib.N72_8Fin.Rid
