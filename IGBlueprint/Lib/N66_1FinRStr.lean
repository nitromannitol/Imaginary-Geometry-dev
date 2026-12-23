import IGBlueprint.Lib.N66_1FinRWal
import IGBlueprint.Lib.N66_1FinRTip
import IGBlueprint.Lib.N59_1FinTrkTst
import IGBlueprint.Lib.N53_1FinGenCap
import IGBlueprint.Lib.N62_8FinDetRdg

/-!
# Node 66.1, `ReadStep`: a strand

`Strand`: on the times `[i, j]` the curve `c` is the image of the path of a tested stage. `Strand.bad`: the times at which it is over a mark at a rational time of the
stage; they are countable. `Disc`: a half disc along the curve `c` near the time `T`, off the curve. `Strand.setup`: a rational time of the stage just after `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate zipMap zipArg zip_plate zip_eq)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N59_1Fin (Tested)

variable {C : Set Sample} {k e r₀ T : ℝ} {ω G : HField} {c : ℝ → ℂ} {i j : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {w : Word} {S₀ : Set ℂ} {a₀ : ℂ} {s : ℝ → ℝ≥0}

/-- **A strand.** On the times `[i, j]` the curve `c` is the image of the path of the stage `X`, with the clock `s`, under the chart `f` of the complement of `S₀`. -/
structure Strand (C : Set Sample) (k : ℝ) (ω : HField) (c : ℝ → ℂ) (i j : ℝ) (f : ℂ → ℂ) (θ : ℂ → ℝ) (X : Stage) (w : Word) (G : HField) (e r₀ : ℝ) (S₀ : Set ℂ)
    (a₀ : ℂ) (s : ℝ → ℝ≥0) : Prop where
  slit : N59_1Fin.Slit r₀ S₀ a₀ f θ
  good : Tested k C w X G
  fld : G = coordField hWin f θ (chi k) (shift ω e)
  cts : ContinuousOn s (Icc i j)
  mono : StrictMonoOn s (Icc i j)
  lt : ∀ t ∈ Icc i j, (s t : ℝ≥0∞) < X.life
  run : ∀ t ∈ Icc i j, c t = f (X.η (s t))
  past : ∀ v ≤ s j, ∃ t ∈ Icc (0 : ℝ) 1, c t = f (X.η v)
  free : ∀ t ∈ Icc i j, c t ∉ S₀
  one : InjOn c (Icc i j)

/-- The times at which the strand is over a mark at a rational time. -/
def sbad (c : ℝ → ℂ) (i j : ℝ) (f : ℂ → ℂ) (X : Stage) (w : Word) : Set ℝ :=
  {t ∈ Icc i j | ∃ q : ℚ, ∃ m ∈ (X.reword w (q : ℝ).toNNReal).marks, c t = f (zipMap X (q : ℝ).toNNReal m)}

theorem sbad_countable (hc : InjOn c (Icc i j)) : (sbad c i j f X w).Countable := by
  have h : sbad c i j f X w = ⋃ q : ℚ, ⋃ m ∈ (X.reword w (q : ℝ).toNNReal).marks, {t ∈ Icc i j | c t = f (zipMap X (q : ℝ).toNNReal m)} := by
    ext t; simp only [sbad, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h1, q, m, hm, h2⟩; exact ⟨q, m, hm, h1, h2⟩
    · rintro ⟨q, m, hm, h1, h2⟩; exact ⟨h1, q, m, hm, h2⟩
  rw [h]
  refine countable_iUnion fun q => (N4_1.marks_finite _).countable.biUnion fun m _ => Subsingleton.countable fun t ht t' ht' => ?_
  exact hc ht.1 ht'.1 (ht.2.trans ht'.2.symm)

/-- **A half disc along a curve**, off the curve, with its middle point at the time `T`. -/
structure Disc (c : ℝ → ℂ) (T : ℝ) (Ξ : ℂ → ℂ) (A : ℂ → ℝ) (r : ℝ) (σ : Side) (κ : ℝ → ℝ) : Prop where
  pos : 0 < r
  cont : ContinuousOn Ξ (base r)
  diff : DifferentiableOn ℂ Ξ (halfDisk r)
  inj : InjOn Ξ (halfDisk r)
  up : MapsTo Ξ (halfDisk r) H
  lift : Lift (halfDisk r) Ξ A
  time : ContinuousOn κ (Ioo (-r) r)
  mono : StrictMonoOn (fun x => σ.sign * κ x) (Ioo (-r) r)
  at_ : κ 0 = T
  run : ∀ x ∈ Ioo (-r) r, Ξ (x : ℝ) = c (κ x)
  off : ∀ z ∈ halfDisk r, ∀ t ∈ Icc (0 : ℝ) 1, Ξ z ≠ c t

variable {Ξ : ℂ → ℂ} {A : ℂ → ℝ} {r : ℝ} {σ : Side} {κ : ℝ → ℝ}

theorem Disc.small (D : Disc c T Ξ A r σ κ) {r' : ℝ} (h0 : 0 < r') (h : r' ≤ r) : Disc c T Ξ A r' σ κ := by
  have h1 : Ioo (-r') r' ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith) h
  exact ⟨h0, D.cont.mono (base_mono' h), D.diff.mono (half_mono h), D.inj.mono (half_mono h), D.up.mono_left (half_mono h),
    ⟨D.lift.1.mono (half_mono h), fun z hz => D.lift.2 z (half_mono h hz)⟩, D.time.mono h1, D.mono.mono h1, D.at_, fun x hx => D.run x (h1 hx),
    fun z hz => D.off z (half_mono h hz)⟩

/-- **A rational time of the stage just after the middle time**, with the point in the half-plane, reached at the point `x₀` of the half disc. -/
theorem Strand.setup (S : Strand C k ω c i j f θ X w G e r₀ S₀ a₀ s) (D : Disc c T Ξ A r σ κ) (hT : T ∈ Ioo i j) :
    ∃ r₁ ∈ Ioc 0 r, (∀ x ∈ Ioo (-r₁) r₁, κ x ∈ Ioo i j) ∧ (∀ z ∈ base r₁, Ξ z ∉ S₀) ∧
      ∃ q : ℚ, ∃ x₀ ∈ Ioo (-r₁) r₁, x₀ ≠ 0 ∧ s (κ x₀) = (q : ℝ).toNNReal ∧ X.η (q : ℝ).toNNReal ∈ H ∧ 0 < (q : ℝ).toNNReal ∧ ∀ x : ℝ, |x| < |x₀| → κ x < κ x₀ := by
  have h0r : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith [D.pos], D.pos⟩
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), κ x ∈ Ioo i j := (D.time.continuousAt (Ioo_mem_nhds h0r.1 h0r.2)).eventually (by rw [D.at_]; exact Ioo_mem_nhds hT.1 hT.2)
  obtain ⟨d₁, hd₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h2 : ∀ᶠ z in 𝓝[base r] ((0 : ℝ) : ℂ), Ξ z ∈ S₀ᶜ := (D.cont _ (mem_base h0r)).eventually (S.slit.closed.isOpen_compl.mem_nhds (by
    rw [D.run 0 h0r, D.at_]; exact S.free T (Ioo_subset_Icc_self hT)))
  obtain ⟨d₂, hd₂, h2⟩ := Metric.mem_nhdsWithin_iff.1 h2
  set r₁ := min r (min d₁ d₂) with hr₁
  have hr₁0 : 0 < r₁ := lt_min D.pos (lt_min hd₁ hd₂)
  have hr₁r : r₁ ≤ r := min_le_left _ _
  have k1 : ∀ x ∈ Ioo (-r₁) r₁, κ x ∈ Ioo i j := fun x hx => h1 x (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (abs_lt.2 hx).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨r₁, ⟨hr₁0, hr₁r⟩, k1, fun z hz => h2 ⟨?_, base_mono' hr₁r hz⟩, ?_⟩
  · rw [Complex.ofReal_zero, mem_ball_zero_iff]
    exact hz.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsub : Ioo (-r₁) r₁ ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith) hr₁r
  have hsq : σ.sign * σ.sign = 1 := by cases σ <;> simp [Side.sign]
  have hσa : |σ.sign| = 1 := by cases σ <;> simp [Side.sign]
  -- the clock grows in the direction `σ`
  have hup : ∀ x ∈ Ioo (-r₁) r₁, ∀ y ∈ Ioo (-r₁) r₁, σ.sign * x < σ.sign * y → κ x < κ y := fun x hx y hy hxy => by
    cases σ with
    | left =>
      have hyx : y < x := by simp only [Side.sign] at hxy; linarith
      have := D.mono (hsub hy) (hsub hx) hyx
      simp only [Side.sign] at this; linarith
    | right =>
      have hyx : x < y := by simp only [Side.sign] at hxy; linarith
      have := D.mono (hsub hx) (hsub hy) hyx
      simp only [Side.sign] at this; linarith
  set x₁ : ℝ := σ.sign * (r₁ / 2) with hx₁
  have hx₁a : |x₁| = r₁ / 2 := by rw [hx₁, abs_mul, hσa, one_mul, abs_of_pos (by positivity)]
  have hx₁I : x₁ ∈ Ioo (-r₁) r₁ := abs_lt.1 (by rw [hx₁a]; linarith)
  have h0I : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁0⟩
  have hσx₁ : σ.sign * x₁ = r₁ / 2 := by rw [hx₁, ← mul_assoc, hsq, one_mul]
  have hκ1 : T < κ x₁ := by rw [← D.at_]; exact hup 0 h0I x₁ hx₁I (by rw [hσx₁, mul_zero]; positivity)
  have hTI := Ioo_subset_Icc_self hT
  have hκI := Ioo_subset_Icc_self (k1 x₁ hx₁I)
  -- a rational time
  obtain ⟨v, hv1, hv2, hvH⟩ := S.good.leaves (s T) (s (κ x₁)) (S.mono hTI hκI hκ1) (S.lt _ hκI)
  have hn : Ioo (s T) (s (κ x₁)) ∩ X.η ⁻¹' H ∈ 𝓝 v :=
    inter_mem (Ioo_mem_nhds hv1 hv2) (S.good.reg.cont.continuousAt (QuantumZipper.isOpen_H.mem_nhds hvH))
  obtain ⟨a, b, hab, hsubab⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨_, hv1⟩ ⟨_, hv2⟩).1 hn
  obtain ⟨q, hq1, hq2⟩ := rat_between hab.2
  obtain ⟨⟨hqT, hqx⟩, hqH⟩ := hsubab ⟨hab.1.trans hq1, hq2⟩
  -- the point of the half disc
  have hseg : uIcc 0 x₁ ⊆ Ioo (-r₁) r₁ := OrdConnected.uIcc_subset ordConnected_Ioo h0I hx₁I
  have hsc : ContinuousOn (fun x => s (κ x)) (uIcc 0 x₁) := S.cts.comp (D.time.mono (hseg.trans hsub)) fun x hx => Ioo_subset_Icc_self (k1 x (hseg hx))
  obtain ⟨x₀, hx₀, hx₀q⟩ := intermediate_value_uIcc hsc (show (q : ℝ).toNNReal ∈ uIcc (s (κ 0)) (s (κ x₁)) by
    rw [D.at_, uIcc_of_le (hqT.trans hqx).le]; exact ⟨hqT.le, hqx.le⟩)
  have hx₀0 : x₀ ≠ 0 := by
    rintro rfl
    dsimp only at hx₀q
    rw [D.at_] at hx₀q; exact hqT.ne hx₀q
  refine ⟨q, x₀, hseg hx₀, hx₀0, hx₀q, hqH, bot_le.trans_lt hqT, fun x hx => ?_⟩
  have hx₀σ : σ.sign * x₀ = |x₀| := by
    have h3 : 0 ≤ σ.sign * x₀ := by
      cases σ with
      | left =>
        have h4 : x₁ ≤ 0 := by rw [hx₁]; simp only [Side.sign]; linarith
        rw [uIcc_of_ge h4] at hx₀; simp only [Side.sign]; linarith [hx₀.2]
      | right =>
        have h4 : 0 ≤ x₁ := by rw [hx₁]; simp only [Side.sign]; linarith
        rw [uIcc_of_le h4] at hx₀; simp only [Side.sign]; linarith [hx₀.1]
    rw [← abs_of_nonneg h3, abs_mul, hσa, one_mul]
  have hxI : x ∈ Ioo (-r₁) r₁ := abs_lt.1 (hx.trans (abs_lt.2 (hseg hx₀)))
  refine hup x hxI x₀ (hseg hx₀) ?_
  rw [hx₀σ]
  refine lt_of_le_of_lt ((le_abs_self _).trans ?_) hx
  rw [abs_mul, hσa, one_mul]

end IGBlueprint.Lib.N66_1Fin
