import IGBlueprint.Lib.N27_1FinDsB
import IGBlueprint.Lib.N27_1FinDsA

/-!
# Node 27.1: the bank chart of the receiver and its boundary values

`exists_chart`: at an isolated visit before the live time `q` the receiver has a bank chart, on either side,
in any neighbourhood of the visit; this chart is a bank chart of the remaining domain, and the mean of the
field given the receiver's past has the constant value `d.sign * lam k` on its real points, after the
subtraction of the argument of the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (Psi Lam)

variable {U : Window} {z : ℂ} {k θ : ℝ} {γ : Ray} {e : PlaneRay} {q s : ℝ} {d : Side}

theorem shd_sub {r r' : ℝ} (h : r' ≤ r) : shd r' ⊆ shd r := fun _ hw => ⟨hw.1, hw.2.trans_le h⟩
theorem half_sub {r r' : ℝ} (h : r' ≤ r) : halfDisk r' ⊆ halfDisk r := fun _ hw => ⟨hw.1, ball_subset_ball h hw.2⟩
theorem half_shd {r : ℝ} : halfDisk r ⊆ shd r := fun _ hw => ⟨le_of_lt hw.1, mem_ball_zero_iff.1 hw.2⟩

theorem real_shd {r x : ℝ} (hx : x ∈ Ioo (-r) r) : (x : ℂ) ∈ shd r :=
  ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx⟩

theorem Bank.shrink {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} {r r' : ℝ} {φ : ℂ → ℂ} {A : ℂ → ℂ → ℝ} {T : ℝ → ℝ}
    (h : Bank d e F L q s r φ A T) (h0 : 0 < r') (h1 : r' ≤ r) : Bank d e F L q s r' φ A T := by
  have hI : Ioo (-r') r' ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith) h1
  exact
  { rpos := h0
    diff := h.diff.mono (half_sub h1)
    cont := h.cont.mono (shd_sub h1)
    inj := h.inj.mono (shd_sub h1)
    out := fun w hw => h.out w (half_sub h1 hw)
    time := fun x hx => h.time x (hI hx)
    zero := h.zero
    tcont := h.tcont.mono hI
    mono := by
      have := h.mono
      cases d
      · exact StrictMonoOn.mono (this : StrictMonoOn T _) hI
      · exact StrictAntiOn.mono (this : StrictAntiOn T _) hI
    real := fun x hx => h.real x (hI hx)
    incr := h.incr.mono (image_mono hI)
    side := fun w hw => h.side w (half_sub h1 hw)
    acont := h.acont.mono fun p hp => ⟨shd_sub h1 hp.1, shd_sub h1 hp.2.1, hp.2.2⟩
    aarg := fun z hz w hw => h.aarg z (shd_sub h1 hz) w (shd_sub h1 hw)
    adiag := fun w hw => h.adiag w (half_sub h1 hw)
    asymm := fun z hz w hw => h.asymm z (shd_sub h1 hz) w (shd_sub h1 hw)
    arc := fun x hx y hy => h.arc x (hI hx) y (hI hy)
    near := h.near }

/-- All visits near an isolated one are isolated. -/
theorem Str.iso_near {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} {δ ε T : ℝ} (h : Str e T s F L δ ε) (hc : Continuous e.η)
    {t : ℝ} (ht : t ≤ T) (hb : F (e.η t) ∈ ball (0 : ℂ) ε) :
    ∀ N ∈ 𝓝 t, e.η t ∉ closure (e.η '' (Iic T \ N)) := by
  intro N hN hcl
  obtain ⟨V, hVN, hV, htV⟩ := _root_.mem_nhds_iff.1 hN
  set C : Set ℝ := Icc (s - δ) (s + δ) \ V with hC
  have hCc : IsCompact C := isCompact_Icc.diff hV
  have hB : IsOpen {w | F w ∈ ball (0 : ℂ) ε} := isOpen_ball.preimage F.continuous
  have h1 : e.η '' (Iic T \ N) ⊆ e.η '' C ∪ {w | F w ∈ ball (0 : ℂ) ε}ᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    by_cases hb' : F (e.η u) ∈ ball (0 : ℂ) ε
    · exact .inl ⟨u, ⟨Ioo_subset_Icc_self (h.away u hu.1 hb'), fun h' => hu.2 (hVN h')⟩, rfl⟩
    · exact .inr hb'
  have h2 := closure_minimal h1 ((hCc.image hc).isClosed.union hB.isClosed_compl) hcl
  rcases h2 with ⟨u, hu, hue⟩ | h2
  · have h3 : u = t := h.mono.injOn hu.1 (Ioo_subset_Icc_self (h.away t ht hb)) (by simp only [hue])
    exact hu.2 (h3 ▸ htV)
  · exact h2 hb

/-- The upper half disc to the side `d` of the straightened ray. -/
def flip (d : Side) : ℂ ≃ₜ ℂ := d.select (Homeomorph.refl ℂ) Complex.conjCLE.toHomeomorph

theorem flip_real (d : Side) (x : ℝ) : flip d (x : ℂ) = x := by
  cases d
  · rfl
  · exact Complex.conj_ofReal x

theorem flip_flip (d : Side) (v : ℂ) : flip d (flip d v) = v := by
  cases d
  · rfl
  · exact Complex.conj_conj v

theorem flip_norm (d : Side) (v : ℂ) : ‖flip d v‖ = ‖v‖ := by
  cases d
  · rfl
  · exact Complex.norm_conj v

theorem flip_im (d : Side) (v : ℂ) : (flip d v).im = -(d.sign * v.im) := by
  cases d
  · show v.im = -(-1 * v.im); ring
  · show ((starRingEnd ℂ) v).im = -(1 * v.im); rw [Complex.conj_im]; ring

/-- The collar on the side `d` of a visit. -/
def collar (d : Side) (F : ℂ ≃ₜ ℂ) (z : ℂ) {ε : ℝ} (hε : (ε : ℂ) ≠ 0) : ℂ ≃ₜ ℂ :=
  (((flip d).trans (Homeomorph.mulLeft₀ (ε : ℂ) hε)).trans F.symm).trans (Homeomorph.addRight z)

theorem collar_apply {F : ℂ ≃ₜ ℂ} {ε : ℝ} (hε : (ε : ℂ) ≠ 0) (v : ℂ) :
    collar d F z hε v = F.symm (ε * flip d v) + z := rfl

theorem collar_eq {F : ℂ ≃ₜ ℂ} {ε : ℝ} (hε : (ε : ℂ) ≠ 0) (p : ℂ) :
    collar d F z hε (flip d (F p / ε)) = p + z := by
  rw [collar_apply, flip_flip, mul_div_cancel₀ _ hε, F.symm_apply_apply]

end IGBlueprint.Lib.N27_1Fin
