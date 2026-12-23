import IGBlueprint.Lib.N23_1FinMono
import IGBlueprint.Lib.N23_1FinExclude

/-! The boundary points of the disc at one time, followed backward along the
radial flow. A point of the unit circle, written as an angle within one turn
of the driver, either stays strictly between two lifts of the driver down to
time zero, or is the tip of an earlier time, reached from one of the two
sides. The order of the angles decides which: the angles that reach the tip
from the upper side are an upper interval, those that reach it from the lower
side a lower interval, and in between the base point increases. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_Boundary
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin

variable {W : Angle} {τ : ℝ≥0} {θ θ₁ θ₂ : ℝ}

/-- The angle at time `u` of the point `θ` of time `τ`, seen from the driver. -/
def gap (W : Angle) (τ : ℝ≥0) (θ : ℝ) (u : ℝ≥0) : ℝ := (coverStep W u τ θ).re - W u

/-- At time `u` the point is still on the circle and away from the driver. -/
def Away (W : Angle) (τ : ℝ≥0) (θ : ℝ) (u : ℝ≥0) : Prop :=
  (coverStep W u τ θ).im = 0 ∧ gap W τ θ u ∈ Ioo 0 (2 * π)

/-- The point stays away from the driver down to time zero. -/
def Survives (W : Angle) (τ : ℝ≥0) (θ : ℝ) : Prop := ∀ u ≤ τ, Away W τ θ u

/-- The last time, going backward, at which the point meets the driver, with the gap there. -/
def Exits (W : Angle) (τ : ℝ≥0) (θ : ℝ) (c : ℝ) : Prop :=
  ∃ σ ≤ τ, (∀ u ∈ Ioc σ τ, Away W τ θ u) ∧ (coverStep W σ τ θ).im = 0 ∧ gap W τ θ σ = c

lemma step_self (hA : AllGen W) (θ : ℝ) : coverStep W τ τ (θ : ℂ) = θ :=
  coverStep_self hA τ (by simp)

lemma gap_self (hA : AllGen W) (θ : ℝ) : gap W τ θ τ = θ - W τ := by
  rw [gap, step_self hA, Complex.ofReal_re]

lemma step_zero (W : Angle) (τ : ℝ≥0) : coverStep W 0 τ = radialCoverInv W τ := by
  unfold coverStep
  rw [N23_1Fin.shiftW_zero, tsub_zero]

/-- A strict order of two angles is kept, and the difference does not shrink, going backward. -/
lemma gap_lt (hA : AllGen W) (h : θ₁ < θ₂) {σ : ℝ≥0} (hσ : σ ≤ τ)
    (h1 : ∀ u ∈ Ioc σ τ, Away W τ θ₁ u) (h2 : ∀ u ∈ Ioc σ τ, Away W τ θ₂ u) :
    gap W τ θ₁ σ < gap W τ θ₂ σ := by
  set f : ℝ → ℝ → ℝ := fun θ u => (coverStep W u.toNNReal τ θ).re with hf
  set d : ℝ → ℝ := fun u => f θ₂ u - f θ₁ u with hd
  have hdc : ContinuousOn d (Icc σ τ) :=
    (continuousOn_backre hA τ θ₂ le_rfl).sub (continuousOn_backre hA τ θ₁ le_rfl)
  have hdτ : d τ = θ₂ - θ₁ := by
    simp only [hd, hf, Real.toNNReal_coe, step_self hA, Complex.ofReal_re]
  have hgood (θ : ℝ) (hθ : ∀ u ∈ Ioc σ τ, Away W τ θ u) (u : ℝ) (hu : u ∈ Ioc (σ : ℝ) τ) :
      Away W τ θ u.toNNReal :=
    hθ _ ⟨Real.lt_toNNReal_iff_coe_lt.2 hu.1, Real.toNNReal_le_iff_le_coe.2 hu.2⟩
  have hmono : ∀ a : ℝ, (σ : ℝ) < a → a ≤ τ → (∀ u ∈ Icc a τ, 0 ≤ d u) → θ₂ - θ₁ ≤ d a := by
    intro a ha haτ hpos
    have ha0 : 0 ≤ a := σ.coe_nonneg.trans ha.le
    have hsub : ∀ u ∈ Icc a (τ : ℝ), u ∈ Ioc (σ : ℝ) τ := fun u hu => ⟨ha.trans_le hu.1, hu.2⟩
    have hI (θ : ℝ) (hθ : ∀ u ∈ Ioc σ τ, Away W τ θ u) :
        ∫ u in a..τ, Real.cot ((f θ u - W u.toNNReal) / 2) = f θ τ - f θ a :=
      back_integral hA τ θ ha0 haτ le_rfl (fun u hu => (hgood θ hθ u (hsub u hu)).1)
        fun u hu => (hgood θ hθ u (hsub u hu)).2
    have hint (θ : ℝ) (hθ : ∀ u ∈ Ioc σ τ, Away W τ θ u) :
        IntervalIntegrable (fun u => Real.cot ((f θ u - W u.toNNReal) / 2)) volume a τ :=
      (continuousOn_backcot hA τ θ le_rfl
        fun u hu => (hgood θ hθ u (hsub u hu)).2).intervalIntegrable_of_Icc haτ
    have hle : ∫ u in a..τ, (Real.cot ((f θ₂ u - W u.toNNReal) / 2)
        - Real.cot ((f θ₁ u - W u.toNNReal) / 2)) ≤ ∫ u in a..(τ : ℝ), (0 : ℝ) := by
      refine intervalIntegral.integral_mono_on haτ ((hint θ₂ h2).sub (hint θ₁ h1))
        intervalIntegrable_const fun u hu => ?_
      have hu1 := (hgood θ₁ h1 u (hsub u hu)).2
      have hu2 := (hgood θ₂ h2 u (hsub u hu)).2
      have h12 : gap W τ θ₁ u.toNNReal ≤ gap W τ θ₂ u.toNNReal := by
        have := hpos u hu
        simp only [hd, hf] at this
        unfold gap
        linarith
      exact sub_nonpos.2 (cot_half_le hu1 hu2 h12)
    rw [intervalIntegral.integral_sub (hint θ₂ h2) (hint θ₁ h1), hI θ₂ h2, hI θ₁ h1,
      intervalIntegral.integral_zero] at hle
    have : d τ ≤ d a := by
      simp only [hd]
      linarith
    exact hdτ ▸ this
  have hpos : ∀ u ∈ Icc (σ : ℝ) τ, 0 < d u := by
    by_contra! hex
    obtain ⟨u₀, hu₀, hd₀⟩ := hex
    set Z : Set ℝ := Icc (σ : ℝ) τ ∩ d ⁻¹' Iic 0 with hZ
    have hZc : IsClosed Z := hdc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hZb : BddAbove Z := ⟨τ, fun x hx => hx.1.2⟩
    have hz : sSup Z ∈ Z := hZc.csSup_mem ⟨u₀, hu₀, hd₀⟩ hZb
    set z := sSup Z with hzdef
    have hzτ : z < τ := by
      refine lt_of_le_of_ne hz.1.2 fun e => ?_
      have : d z ≤ 0 := hz.2
      rw [e, hdτ] at this
      linarith
    have habove : ∀ u ∈ Ioc z τ, 0 < d u := by
      intro u hu
      by_contra! hc
      exact hu.1.not_ge (le_csSup hZb ⟨⟨hz.1.1.trans hu.1.le, hu.2⟩, hc⟩)
    have hge : ∀ a ∈ Ioc z τ, θ₂ - θ₁ ≤ d a := fun a ha =>
      hmono a (hz.1.1.trans_lt ha.1) ha.2 fun u hu => (habove u ⟨ha.1.trans_le hu.1, hu.2⟩).le
    have hcl : z ∈ closure (Ioc z (τ : ℝ)) := by
      rw [closure_Ioc hzτ.ne]
      exact left_mem_Icc.2 hzτ.le
    have hcw : ContinuousWithinAt d (Ioc z τ) z :=
      (hdc z hz.1).mono fun u hu => ⟨hz.1.1.trans hu.1.le, hu.2⟩
    haveI := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have : θ₂ - θ₁ ≤ d z := ge_of_tendsto hcw (eventually_mem_nhdsWithin.mono hge)
    have h0 : d z ≤ 0 := hz.2
    linarith
  have hfin : 0 < d σ := hpos σ ⟨le_rfl, NNReal.coe_le_coe.2 hσ⟩
  simp only [hd, hf, Real.toNNReal_coe] at hfin
  unfold gap
  linarith

/-- Every angle within one turn of the driver survives, or exits at one of the two sides. -/
theorem trichotomy (hA : AllGen W) (hθ : θ ∈ Icc (W τ) (W τ + 2 * π)) :
    Survives W τ θ ∨ Exits W τ θ (2 * π) ∨ Exits W τ θ 0 := by
  by_cases hs : Survives W τ θ
  · exact Or.inl hs
  refine Or.inr ?_
  set E : Set ℝ≥0 := {u | u ≤ τ ∧ ¬Away W τ θ u} with hE
  have hne : E.Nonempty := by
    simp only [Survives, not_forall] at hs
    obtain ⟨u, hu, h⟩ := hs
    exact ⟨u, hu, h⟩
  have hbdd : BddAbove E := ⟨τ, fun u hu => hu.1⟩
  set σ := sSup E with hσ
  have hστ : σ ≤ τ := csSup_le hne fun u hu => hu.1
  have hafter : ∀ u ∈ Ioc σ τ, Away W τ θ u := by
    intro u hu
    by_contra h
    exact hu.1.not_ge (le_csSup hbdd ⟨hu.2, h⟩)
  have hat : (coverStep W σ τ θ).im = 0 ∧ gap W τ θ σ ∈ Icc 0 (2 * π) := by
    rcases hστ.eq_or_lt with h | h
    · rw [h, step_self hA, gap_self hA]
      exact ⟨by simp, by linarith [hθ.1], by linarith [hθ.2]⟩
    have hcl : σ ∈ closure (Ioc σ τ) := by
      rw [closure_Ioc h.ne]
      exact left_mem_Icc.2 h.le
    haveI := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hc : Tendsto (fun u => coverStep W u τ θ) (𝓝[Ioc σ τ] σ) (𝓝 (coverStep W σ τ θ)) :=
      ((continuousOn_coverStep hA τ (z := (θ : ℂ)) (by simp)) σ hστ).mono fun u hu => hu.2
    have him : (coverStep W σ τ θ).im = 0 := by
      refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hc) ?_
      exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun u hu => (hafter u hu).1.symm)
    have hg : Tendsto (fun u => gap W τ θ u) (𝓝[Ioc σ τ] σ) (𝓝 (gap W τ θ σ)) :=
      ((Complex.continuous_re.tendsto _).comp hc).sub (hA.cont.continuousWithinAt)
    exact ⟨him, isClosed_Icc.mem_of_tendsto hg
      (eventually_mem_nhdsWithin.mono fun u hu => Ioo_subset_Icc_self (hafter u hu).2)⟩
  have hnot : gap W τ θ σ ∉ Ioo 0 (2 * π) := by
    intro hg
    have haway : Away W τ θ σ := ⟨hat.1, hg⟩
    have hσE : σ ∉ E := fun h => h.2 haway
    have hσ0 : 0 < σ := by
      refine pos_iff_ne_zero.2 fun h0 => hσE ?_
      obtain ⟨u, hu⟩ := hne
      have : u = 0 := nonpos_iff_eq_zero.1 (h0 ▸ le_csSup hbdd hu)
      rw [h0, ← this]
      exact hu
    set c := (coverStep W σ τ θ).re with hc
    have hcz : coverStep W σ τ θ = (c : ℂ) := Complex.ext (by simp [hc]) (by simpa using hat.1)
    have hsin : Real.sin ((c - W σ) / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by have := hg.1; unfold gap at this; linarith)
        (by have := hg.2; unfold gap at this; linarith)).ne'
    obtain ⟨Θ, hΘσ, hΘd, hΘ⟩ := coverStep_back hA hσ0 hsin
    have hcont : ContinuousWithinAt (fun u : ℝ => Θ u - W u.toNNReal) (Iic (σ : ℝ)) σ :=
      hΘd.continuousWithinAt.sub (hA.cont.comp continuous_real_toNNReal).continuousWithinAt
    have hval : Θ σ - W (σ : ℝ).toNNReal ∈ Ioo 0 (2 * π) := by
      rw [hΘσ, Real.toNNReal_coe]
      exact hg
    have hev : ∀ᶠ u in 𝓝[Iic (σ : ℝ)] (σ : ℝ), Away W τ θ u.toNNReal := by
      filter_upwards [hΘ, hcont.eventually (isOpen_Ioo.mem_nhds hval), self_mem_nhdsWithin]
        with u hu1 hu2 hu3
      have huσ : u.toNNReal ≤ σ := Real.toNNReal_le_iff_le_coe.2 hu3
      have he : coverStep W u.toNNReal τ θ = (Θ u : ℂ) := by
        rw [coverStep_comp hA huσ hστ (by simp), hcz, hu1]
      exact ⟨by rw [he, Complex.ofReal_im], by rw [gap, he, Complex.ofReal_re]; exact hu2⟩
    obtain ⟨l, hl, hsub⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' (show (σ : ℝ) - 1 < σ by linarith)).1 hev
    have hlt : l.toNNReal < σ := by
      have := (Real.toNNReal_lt_toNNReal_iff' (r := l) (p := (σ : ℝ))).2 ⟨hl, by exact_mod_cast hσ0⟩
      rwa [Real.toNNReal_coe] at this
    obtain ⟨u, hu, hlu⟩ := exists_lt_of_lt_csSup hne hlt
    have huσ : u ≤ σ := le_csSup hbdd hu
    have hu' : (u : ℝ) ∈ Ioc l (σ : ℝ) :=
      ⟨(Real.le_coe_toNNReal l).trans_lt (NNReal.coe_lt_coe.2 hlu), NNReal.coe_le_coe.2 huσ⟩
    have := hsub hu'
    simp only [mem_setOf_eq, Real.toNNReal_coe] at this
    exact hu.2 this
  have hends : gap W τ θ σ = 0 ∨ gap W τ θ σ = 2 * π := by
    rcases hat.2.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (hat.2.2.eq_or_lt.resolve_right fun h' => hnot ⟨h, h'⟩)
  rcases hends with h | h
  · exact Or.inr ⟨σ, hστ, hafter, hat.1, h⟩
  · exact Or.inl ⟨σ, hστ, hafter, hat.1, h⟩

lemma not_survives_of_exits {c : ℝ} (hc : c = 0 ∨ c = 2 * π) (h : Exits W τ θ c) :
    ¬Survives W τ θ := by
  intro hs
  obtain ⟨σ, hσ, -, -, hg⟩ := h
  have := (hs σ hσ).2
  rw [hg] at this
  rcases hc with rfl | rfl
  · exact this.1.false
  · exact this.2.false

/-- The two sides cannot exchange their order: the upper exit passes to every larger angle. -/
theorem upper_up (hA : AllGen W) (hθ₁ : θ₁ ∈ Icc (W τ) (W τ + 2 * π))
    (hθ₂ : θ₂ ∈ Icc (W τ) (W τ + 2 * π)) (h : θ₁ < θ₂) (he : Exits W τ θ₁ (2 * π)) :
    Exits W τ θ₂ (2 * π) := by
  obtain ⟨σ₁, hσ₁, ha₁, -, hg₁⟩ := he
  have hσ₁τ : σ₁ < τ := by
    refine lt_of_le_of_ne hσ₁ fun e => ?_
    rw [e, gap_self hA] at hg₁
    linarith [hθ₂.2]
  have hcl : σ₁ ∈ closure (Ioc σ₁ τ) := by
    rw [closure_Ioc hσ₁τ.ne]
    exact left_mem_Icc.2 hσ₁
  have key : ¬∀ u ∈ Ioc σ₁ τ, Away W τ θ₂ u := by
    intro ha₂
    have h1 := gap_lt hA h hσ₁ ha₁ ha₂
    haveI := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hc : Tendsto (fun u => gap W τ θ₂ u) (𝓝[Ioc σ₁ τ] σ₁) (𝓝 (gap W τ θ₂ σ₁)) :=
      ((Complex.continuous_re.tendsto _).comp
        (((continuousOn_coverStep hA τ (z := (θ₂ : ℂ)) (by simp)) σ₁ hσ₁).mono
          fun u hu => hu.2)).sub hA.cont.continuousWithinAt
    have h2 : gap W τ θ₂ σ₁ ≤ 2 * π :=
      le_of_tendsto hc (eventually_mem_nhdsWithin.mono fun u hu => (ha₂ u hu).2.2.le)
    linarith
  rcases trichotomy hA hθ₂ with hs | hu | ⟨σ₂, hσ₂, ha₂, hr, hg₂⟩
  · exact absurd (fun u hu => hs u hu.2) key
  · exact hu
  have h12 : σ₁ < σ₂ := by
    by_contra! hle
    exact key fun u hu => ha₂ u ⟨hle.trans_lt hu.1, hu.2⟩
  have h1 := gap_lt hA h hσ₂ (fun u hu => ha₁ u ⟨h12.trans hu.1, hu.2⟩) ha₂
  have h2 := (ha₁ σ₂ ⟨h12, hσ₂⟩).2.1
  linarith

/-- The lower exit passes to every smaller angle. -/
theorem lower_down (hA : AllGen W) (hθ₁ : θ₁ ∈ Icc (W τ) (W τ + 2 * π))
    (hθ₂ : θ₂ ∈ Icc (W τ) (W τ + 2 * π)) (h : θ₁ < θ₂) (he : Exits W τ θ₂ 0) :
    Exits W τ θ₁ 0 := by
  obtain ⟨σ₂, hσ₂, ha₂, -, hg₂⟩ := he
  have hσ₂τ : σ₂ < τ := by
    refine lt_of_le_of_ne hσ₂ fun e => ?_
    rw [e, gap_self hA] at hg₂
    linarith [hθ₁.1]
  have hcl : σ₂ ∈ closure (Ioc σ₂ τ) := by
    rw [closure_Ioc hσ₂τ.ne]
    exact left_mem_Icc.2 hσ₂
  have key : ¬∀ u ∈ Ioc σ₂ τ, Away W τ θ₁ u := by
    intro ha₁
    have h1 := gap_lt hA h hσ₂ ha₁ ha₂
    haveI := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hc : Tendsto (fun u => gap W τ θ₁ u) (𝓝[Ioc σ₂ τ] σ₂) (𝓝 (gap W τ θ₁ σ₂)) :=
      ((Complex.continuous_re.tendsto _).comp
        (((continuousOn_coverStep hA τ (z := (θ₁ : ℂ)) (by simp)) σ₂ hσ₂).mono
          fun u hu => hu.2)).sub hA.cont.continuousWithinAt
    have h2 : 0 ≤ gap W τ θ₁ σ₂ :=
      ge_of_tendsto hc (eventually_mem_nhdsWithin.mono fun u hu => (ha₁ u hu).2.1.le)
    linarith
  rcases trichotomy hA hθ₁ with hs | ⟨σ₁, hσ₁, ha₁, hr, hg₁⟩ | hl
  · exact absurd (fun u hu => hs u hu.2) key
  swap
  · exact hl
  have h21 : σ₂ < σ₁ := by
    by_contra! hle
    exact key fun u hu => ha₁ u ⟨hle.trans_lt hu.1, hu.2⟩
  have h1 := gap_lt hA h hσ₁ ha₁ (fun u hu => ha₂ u ⟨h21.trans hu.1, hu.2⟩)
  have h2 := (ha₂ σ₁ ⟨h21, hσ₁⟩).2.2
  linarith

/-- The base points of two surviving angles are in the order of the angles. -/
theorem base_lt (hA : AllGen W) (h : θ₁ < θ₂) (h1 : Survives W τ θ₁) (h2 : Survives W τ θ₂) :
    (radialCoverInv W τ θ₁).re < (radialCoverInv W τ θ₂).re := by
  have := gap_lt hA h (σ := 0) bot_le (fun u hu => h1 u hu.2) fun u hu => h2 u hu.2
  unfold gap at this
  rw [step_zero] at this
  linarith

/-- A surviving angle has its base point strictly between two lifts of the first driver. -/
theorem base_mem (h : Survives W τ θ) :
    (radialCoverInv W τ θ).im = 0 ∧ (radialCoverInv W τ θ).re ∈ Ioo (W 0) (W 0 + 2 * π) := by
  have h0 := h 0 bot_le
  rw [Away, gap, step_zero] at h0
  exact ⟨h0.1, by linarith [h0.2.1], by linarith [h0.2.2]⟩

/-- An angle that exits is the tip of the exit time, on the side of the exit. -/
theorem tip_of_exits (hA : AllGen W) {k : ℤ} (h : Exits W τ θ (2 * π * k)) :
    ∃ σ ≤ τ, radialCoverInv W τ θ = radialCoverTip W σ + 2 * π * k := by
  obtain ⟨σ, hσ, -, hr, hg⟩ := h
  refine ⟨σ, hσ, ?_⟩
  have hz : coverStep W σ τ θ = (W σ : ℂ) + 2 * π * k := by
    refine Complex.ext ?_ (by simpa using hr)
    unfold gap at hg
    simp
    linarith
  have ht : radialCoverTip W σ = coverStep W 0 σ (W σ) := by
    have := tip_step (W := W) 0 σ bot_le
    rwa [N23_1Fin.shiftW_zero, tsub_zero] at this
  rw [← step_zero, coverStep_comp hA (u := 0) bot_le hσ (by simp), hz, coverStep_deck hA, ht]

end IGBlueprint.Lib.N79_Boundary
