import IGBlueprint.Lib.N37_4FinTipInl
import IGBlueprint.Lib.N21_2PullRestrict

/-!
# Node 37.4: the additive constant of a field is known from its boundary values

A field `η` in a window at the real line is in `Vn q A` after at most one shift `κ`. `pin q A η` is this shifted field: a Borel function of `η`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib

/-- The window contains a half disc at the real line. -/
def Rim (A : Window) : Prop := ∃ x r : ℚ, 0 < r ∧ MapsTo (shR x) (halfDisk r) (points A)

theorem rim_cap {A : Cap} (hA : A.valid) : Rim A.inside := by
  obtain ⟨ε, hε, h1, -⟩ := N28_2P2b.base_ball hA (x := 0) ⟨hA.1, hA.2.1⟩
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hε
  refine ⟨0, r, by exact_mod_cast hr, fun w hw => ?_⟩
  have h2 : shR 0 w = w := by simp [shR]
  rw [h2]
  exact h1 w (by rw [Complex.ofReal_zero]; exact ball_subset_ball hr'.le hw.2) hw.1

/-- A constant which has an odd continuation is zero. -/
theorem odd_const {r κ : ℝ} (hr : 0 < r) (h : oddAcross r fun _ => κ) : κ = 0 := by
  obtain ⟨u, hu, he, ho⟩ := h
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have h1 : u 0 = 0 := by have := ho 0 h0; rw [star_zero] at this; linarith
  have hc : ContinuousAt u 0 := (N30_4Fin.HD.cont hu).continuousAt (isOpen_ball.mem_nhds h0)
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by fun_prop
    have h2 := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ => u ((t : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
    have := hc.tendsto.comp ht
    rwa [h1] at this
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, u ((t : ℂ) * Complex.I) = κ := by
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    refine he ⟨show 0 < ((t : ℂ) * Complex.I).im by simpa using ht.1, ?_⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (h3.mono fun t h => h.symm)) h2

variable {q : ℝ} {A : Window}

/-- **There is at most one shift.** -/
theorem vn_shift (hA : Rim A) {η : Fld A} {κ : ℝ} (h1 : η ∈ Vn q A) (h2 : shift η κ ∈ Vn q A) : κ = 0 := by
  obtain ⟨x, r, hr, hm⟩ := hA
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hm' : MapsTo (shR x) (points (hCap r)) (points A) := by rw [hc_pts]; exact hm
  have hc : ContinuousOn (fun w => -Word.bare.mean q (shR x w)) (points (hCap r)) := by
    rw [hc_pts]; exact N30_4Fin.HD.cont (shift_mean_harm q x r)
  have h3 := h2 x r hr hm
  rw [N21_2.pullAdd_shift_window (shR_diff x _) (shR_inj x _) hm' hc] at h3
  refine odd_const hr' (N37_2Fin.oddAcross_of_nice (h3.sub (h1 x r hr hm)) (fun w _ => InnerProductSpace.harmonicAt_const _) fun φ _ => ?_)
  show shift (pullAdd (hCap r) (shR x) (fun w => -Word.bare.mean q (shR x w)) η) κ φ -
    pullAdd (hCap r) (shR x) (fun w => -Word.bare.mean q (shR x w)) η φ = _
  rw [N25_2Pin.shift_apply, integral_const_mul]
  unfold mass
  ring

theorem exists_pin (hA : Rim A) : ∃ c : Fld A → ℝ, Measurable c ∧ ∀ η κ, shift η κ ∈ Vn q A → c η = κ := by
  have : StandardBorelSpace (Fld A) := LQGMetric.standardBorelSpace_distOn A
  set D : Set (Fld A × ℝ) := {x | shift x.1 x.2 ∈ Vn q A} with hD
  have hDm : MeasurableSet D := N28_2P3.measurable_shift_joint measurable_fst measurable_snd (measurableSet_vn q A)
  have : StandardBorelSpace D := hDm.standardBorel
  have hinj : Function.Injective fun x : D => x.1.1 := fun a b hab => by
    obtain ⟨⟨η, κ⟩, ha⟩ := a
    obtain ⟨⟨η', κ'⟩, hb⟩ := b
    change η = η' at hab
    subst hab
    have h1 : shift (shift η κ) (κ' - κ) ∈ Vn q A := by
      rw [N25_2Pin.shift_shift, add_sub_cancel]; exact hb
    have := vn_shift hA ha h1
    have h2 : κ' = κ := by linarith
    subst h2; rfl
  have he : MeasurableEmbedding fun x : D => x.1.1 := (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hinj
  obtain ⟨c, hc, hce⟩ := he.exists_measurable_extend (measurable_snd.comp measurable_subtype_coe : Measurable fun x : D => x.1.2) fun _ => ⟨0⟩
  exact ⟨c, hc, fun η κ h => congrFun hce ⟨(η, κ), h⟩⟩

/-- The shift. -/
def pinc (q : ℝ) (A : Window) : Fld A → ℝ := if h : Rim A then (exists_pin (q := q) h).choose else 0

/-- **The field with its additive constant.** -/
def pin (q : ℝ) (A : Window) (η : Fld A) : Fld A := shift η (pinc q A η)

theorem measurable_pin : Measurable (pin q A) := by
  refine N28_2P3.measurable_shift_joint measurable_id ?_
  unfold pinc
  split_ifs with h
  · exact (exists_pin (q := q) h).choose_spec.1
  · exact measurable_const

theorem pin_shift (hA : Rim A) {η : Fld A} {κ : ℝ} (h : shift η κ ∈ Vn q A) : pin q A η = shift η κ := by
  unfold pin pinc
  rw [dite_eq_left hA, (exists_pin (q := q) hA).choose_spec.2 η κ h]

theorem pin_self (hA : Rim A) {η : Fld A} (h : η ∈ Vn q A) : pin q A η = η := by
  have h1 := pin_shift hA (η := η) (κ := 0) (by rw [N25_2Pin.shift_zero]; exact h)
  rw [h1, N25_2Pin.shift_zero]

/-- Two fields with the same additive constant are equal if they differ by a constant. -/
theorem vn_eq (hA : Rim A) {η η' : Fld A} (h : η ∈ Vn q A) (h' : η' ∈ Vn q A) {κ : ℝ} (he : η' = shift η κ) : η' = η := by
  subst he
  rw [vn_shift hA h h', N25_2Pin.shift_zero]

/-- The constant does not matter if the result is flat. -/
theorem pin_shift' (hA : Rim A) {η : Fld A} (h : pin q A η ∈ Vn q A) (κ : ℝ) : pin q A (shift η κ) = pin q A η := by
  unfold pin at h
  have h1 : shift (shift η κ) (pinc q A η - κ) ∈ Vn q A := by rw [N25_2Pin.shift_shift, add_sub_cancel]; exact h
  rw [pin_shift hA h1, N25_2Pin.shift_shift, add_sub_cancel]
  rfl

end IGBlueprint.Lib.N37_4Fin
