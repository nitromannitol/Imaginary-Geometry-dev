import IGBlueprint.Lib.PrintedHeightJumpTurns
import IGBlueprint.Lib.PrintedHeightJumpJump

/-! The gap of two lines is the height difference of the caption, for the three settings, with the
access of the chart to the receiving line as the premise on the two lines.

The premise `CaptionAccess` is not in the print; it stands for the hypothesis that the contact is
isolated. That an isolated contact has this access is proved in `captionAccess_of_isolated`. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.PrintedHeightJump
open IGBlueprint IGBlueprint.Lib.N27_2

/-- The gap of two lines is the height difference of the caption, in any domain. -/
theorem gap_of_access (k : ℝ) (O : Set ℂ) (M : ℂ → ℝ) (a b : Passage) (s t : ℝ) (e : Side)
    (hp : a.pairedAt b s t) (hacc : CaptionAccess O a b s t e)
    (hh : ∃ δ > 0, HeightOn M k O (traces a b t) a (Ioo s (s + δ)) e a.offset ∧
      HeightOn M k O (traces a b t) b (Ioo (t - δ) t) e b.offset) :
    GapIsJump O M k a b s t e := by
  intro F d hstr _ hgap C ψ₀ τ hcap
  -- continue the chart past `0`; the jump does not see the change
  obtain ⟨ψ, heq, ρ, hρ, hρ1, τa, hτa0, hchA, hcS, hiS⟩ := hacc C ψ₀ τ hcap
  suffices h : JumpAt M k ψ e d from h.congr (heq.mono subset_union_left)
  obtain ⟨hcomp, hchB₀, hτ0⟩ := hcap
  have hchB := hchB₀.congr heq
  obtain ⟨δ, hδ, hHa, hHb⟩ := hh
  obtain ⟨⟨da, hda, haI, hac, hai, hasec⟩, ⟨db, hdb, hbI, hbc, hbi, hbsec⟩, hab⟩ := hp
  obtain ⟨hF, hFa, N, hN, hmonoN, himN⟩ := hstr
  obtain ⟨m, n, ⟨hm, hn⟩, hd⟩ := hgap
  set S : Set ℂ := H ∪ ((↑) : ℝ → ℂ) '' Icc (-ρ) ρ with hSdef
  have hS0 : ∀ z ∈ S, 0 ≤ z.im := by
    rintro z (hz | ⟨x, _, rfl⟩)
    · exact le_of_lt hz
    · simp
  have hdiff : DifferentiableOn ℂ ψ H := hchB.2.1
  obtain ⟨Θ, hΘc, hΘa, hΘs⟩ := lift_strip (S := S) subset_union_left hS0 hdiff hcS hiS
  have realS : ∀ x : ℝ, x ∈ Icc (-ρ) ρ → (x : ℂ) ∈ S := fun x hx => Or.inr ⟨x, hx, rfl⟩
  -- the two time maps in the coordinate on the side `e`
  let α : ℝ → ℝ := fun ξ => τa (-(e.sign*ξ))
  let β : ℝ → ℝ := fun ξ => τ (e.sign*ξ)
  have hα0 : α 0 = s := by simp [α, hτa0]
  have hβ0 : β 0 = t := by simp [β, hτ0]
  have inA := range_receiving e hρ
  have inB := range_incoming e
  have cα : ContinuousOn α (Icc 0 ρ) :=
    hchA.2.2.2.2.2.1.comp (by fun_prop) inA
  have cβ : ContinuousOn β (Icc 0 ρ) :=
    hchB.2.2.2.2.2.1.comp (by fun_prop) (fun ξ hξ => inB ξ ⟨hξ.1, hξ.2.trans hρ1⟩)
  have mα : StrictMonoOn α (Icc 0 ρ) := by
    intro x hx y hy hxy
    have hm' := hchA.2.2.2.2.2.2.1
    have hx' := inA x hx
    have hy' := inA y hy
    cases e <;> simp only [α, Side.sign, neg_neg, neg_one_mul, one_mul] at *
    · exact hm' hx' hy' hxy
    · exact neg_lt_neg_iff.mp (hm' hy' hx' (neg_lt_neg hxy))
  have mβ : StrictAntiOn β (Icc 0 ρ) := by
    intro x hx y hy hxy
    have hm' := hchB.2.2.2.2.2.2.1
    have hx' := inB x ⟨hx.1, hx.2.trans hρ1⟩
    have hy' := inB y ⟨hy.1, hy.2.trans hρ1⟩
    cases e <;> simp only [β, Side.sign, neg_neg, neg_one_mul, one_mul] at *
    · exact hm' hy' hx' (neg_lt_neg hxy)
    · exact neg_lt_neg_iff.mp (hm' hx' hy' hxy)
  have vα : ∀ ξ ∈ Icc 0 ρ, ψ ((-(e.sign*ξ) : ℝ) : ℂ) = a.pos (α ξ) :=
    fun ξ hξ => hchA.2.2.2.2.2.2.2.2 _ (inA ξ hξ)
  have vβ : ∀ ξ ∈ Icc 0 ρ, ψ ((e.sign*ξ : ℝ) : ℂ) = b.pos (β ξ) :=
    fun ξ hξ => hchB.2.2.2.2.2.2.2.2 _ (inB ξ ⟨hξ.1, hξ.2.trans hρ1⟩)
  -- a small range of the coordinate
  have near : ∀ {g : ℝ → ℝ} {w : ℝ} {U : Set ℝ}, ContinuousOn g (Icc 0 ρ) →
      g 0 = w → U ∈ 𝓝 w → ∃ q > 0, q ≤ ρ ∧ ∀ ξ ∈ Icc 0 q, g ξ ∈ U := by
    intro g w U hg h0 hU
    have h1 := (hg 0 ⟨le_rfl, hρ.le⟩).preimage_mem_nhdsWithin (by rw [h0]; exact hU)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.mp h1
    refine ⟨min (ε/2) ρ, lt_min (half_pos hε) hρ, min_le_right _ _, fun ξ hξ => ?_⟩
    have hξε : ξ < ε := lt_of_le_of_lt (hξ.2.trans (min_le_left _ _)) (half_lt_self hε)
    refine h2 ⟨?_, hξ.1, hξ.2.trans (min_le_right _ _)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hξ.1]
    exact hξε
  obtain ⟨r0a, hr0a, hr0aρ, hα1⟩ := near cα hα0
    (Iio_mem_nhds (show s < s + min δ da by linarith [lt_min hδ hda]))
  obtain ⟨r0b, hr0b, hr0bρ, hβ1⟩ := near cβ hβ0
    (Ioi_mem_nhds (show t - min δ db < t by linarith [lt_min hδ hdb]))
  set r := min r0a r0b with hr
  have hr0 : 0 < r := lt_min hr0a hr0b
  have hrρ : r ≤ ρ := (min_le_left _ _).trans hr0aρ
  have subr : Icc 0 r ⊆ Icc 0 ρ := Icc_subset_Icc_right hrρ
  have αs : ∀ ξ ∈ Ioc 0 r, s < α ξ := fun ξ hξ => by
    rw [← hα0]; exact mα ⟨le_rfl, hρ.le⟩ (subr ⟨hξ.1.le, hξ.2⟩) hξ.1
  have βt : ∀ ξ ∈ Ioc 0 r, β ξ < t := fun ξ hξ => by
    rw [← hβ0]; exact mβ ⟨le_rfl, hρ.le⟩ (subr ⟨hξ.1.le, hξ.2⟩) hξ.1
  have αJ : ∀ ξ ∈ Icc 0 r, α ξ ∈ Icc (s-da) (s+da) := by
    intro ξ hξ
    have h1 : α 0 ≤ α ξ := mα.monotoneOn ⟨le_rfl, hρ.le⟩ (subr hξ) hξ.1
    have h2 : α ξ < s + min δ da := hα1 ξ ⟨hξ.1, hξ.2.trans (min_le_left _ _)⟩
    exact ⟨by linarith [hα0], by linarith [min_le_right δ da]⟩
  have βJ : ∀ ξ ∈ Icc 0 r, β ξ ∈ Icc (t-db) (t+db) := by
    intro ξ hξ
    have h1 : β ξ ≤ β 0 := mβ.antitoneOn ⟨le_rfl, hρ.le⟩ (subr hξ) hξ.1
    have h2 : t - min δ db < β ξ := hβ1 ξ ⟨hξ.1, hξ.2.trans (min_le_right _ _)⟩
    exact ⟨by linarith [min_le_right δ db], by linarith [hβ0]⟩
  -- the compact piece on which the chart is compared with the straightening
  set K : Set ℂ := Icc (-r) r ×ℂ Icc 0 r with hKdef
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have KS : K ⊆ S := by
    intro z hz
    obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.mp hz
    rcases h2.1.eq_or_lt with h0 | h0
    · refine Or.inr ⟨z.re, ⟨(neg_le_neg hrρ).trans h1.1, h1.2.trans hrρ⟩, ?_⟩
      exact Complex.ext (by simp) (by simpa using h0)
    · exact Or.inl h0
  have hL : PairLift K ψ (fun z w => Θ (z, w)) := by
    refine ⟨hΘc.mono ?_, fun z hz w hw hzw => ⟨?_, hΘs z (KS hz) w (KS hw) hzw⟩⟩
    · rintro p ⟨h1, h2, h3⟩
      exact ⟨KS h1, KS h2, Or.inl h3⟩
    have := hΘa (z, w) ⟨KS hz, KS hw, Or.inl hzw⟩
    rwa [diffQuot, if_neg hzw] at this
  have realK : ∀ x : ℝ, |x| ≤ r → (x : ℂ) ∈ K := by
    intro x hx
    rw [hKdef, Complex.mem_reProdIm, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨abs_le.mp hx, le_rfl, hr0.le⟩
  have absK : ∀ ξ ∈ Icc 0 r, |e.sign*ξ| ≤ r := by
    intro ξ hξ
    have h1 : |e.sign| = 1 := by cases e <;> simp [Side.sign]
    rw [abs_mul, h1, one_mul, abs_of_nonneg hξ.1]
    exact hξ.2
  -- the turns of the two lines
  obtain ⟨ja, hja⟩ := exists_turn hL a (α := fun η => τa (e.sign*η)) (neg_neg_of_pos hr0) hasec e
    (fun ξ hξ => by
      have h1 := absK (-ξ) ⟨neg_nonneg.mpr hξ.2, neg_le.mp hξ.1⟩
      rw [mul_neg, abs_neg] at h1
      exact realK _ h1)
    (fun ξ hξ => by
      have := αJ (-ξ) ⟨neg_nonneg.mpr hξ.2, neg_le.mp hξ.1⟩
      simpa [α, mul_neg] using this)
    (by
      have := (cα.mono subr).comp (f := fun η : ℝ => -η) (s := Icc (-r) 0) (by fun_prop)
        (fun ξ hξ => ⟨neg_nonneg.mpr hξ.2, neg_le.mp hξ.1⟩)
      exact this.congr (fun η _ => by simp [α, mul_neg]))
    (fun x hx y hy hxy => by
      have := mα (subr ⟨neg_nonneg.mpr hy.2, neg_le.mp hy.1⟩)
        (subr ⟨neg_nonneg.mpr hx.2, neg_le.mp hx.1⟩) (neg_lt_neg hxy)
      simpa [α, mul_neg] using this)
    (fun ξ hξ => by
      have := vα (-ξ) (subr ⟨neg_nonneg.mpr hξ.2, neg_le.mp hξ.1⟩)
      simpa [α, mul_neg] using this)
  obtain ⟨jb, hjb⟩ := exists_turn hL b (α := β) hr0 hbsec e
    (fun ξ hξ => realK _ (absK ξ hξ)) βJ (cβ.mono subr) (mβ.mono subr)
    (fun ξ hξ => vβ ξ (subr hξ))
  have turnA : ∀ x y : ℝ, e.sign*x ∈ Icc (-r) 0 → e.sign*y ∈ Icc (-r) 0 → e.sign*y < e.sign*x →
      a.arg (τa x) (τa y) = Θ ((x:ℂ), (y:ℂ)) + e.select 0 π + fullTurn * ja := by
    intro x y hx hy hxy
    simpa only [side_sq] using hja _ hx _ hy hxy
  have turnB : ∀ x y : ℝ, e.sign*x ∈ Icc 0 r → e.sign*y ∈ Icc 0 r → e.sign*y < e.sign*x →
      b.arg (τ x) (τ y) = Θ ((x:ℂ), (y:ℂ)) + e.select 0 π + fullTurn * jb := by
    intro x y hx hy hxy
    simpa only [β, side_sq] using hjb _ hx _ hy hxy
  have turns := turns_diff (K := K) (ψ := ψ) (Θ := Θ) (F := F) (e := e) (a := a) (b := b)
    (s := s) (t := t) (r := r) (τ := τ) (τa := τa) (m := m) (n := n) (ja := ja) (jb := jb)
    hK (hcS.mono KS) hL (hiS.mono KS) hr0 realK hF hFa hab hN hmonoN himN hm hn hτa0 hτ0
    (cα.mono subr) (cβ.mono subr) (mα.mono subr) (mβ.mono subr)
    (fun ξ hξ => vα ξ (subr hξ)) (fun ξ hξ => vβ ξ (subr hξ))
    (hac.mono (Icc_subset_Icc (by linarith) (αJ r ⟨hr0.le, le_rfl⟩).2))
    (hbc.mono (Icc_subset_Icc (βJ r ⟨hr0.le, le_rfl⟩).1 (by linarith)))
    turnA turnB
  have rangeA : ∀ ξ ∈ Ioc 0 r, α ξ ∈ Ioo s (s+δ) := by
    intro ξ hξ
    refine ⟨αs ξ hξ, ?_⟩
    have := hα1 ξ ⟨hξ.1.le, hξ.2.trans (min_le_left _ _)⟩
    simp only [mem_Iio] at this
    linarith [min_le_left δ da]
  have rangeB : ∀ ξ ∈ Ioc 0 r, β ξ ∈ Ioo (t-δ) t := by
    intro ξ hξ
    refine ⟨?_, βt ξ hξ⟩
    have := hβ1 ξ ⟨hξ.1.le, hξ.2.trans (min_le_right _ _)⟩
    simp only [mem_Ioi] at this
    linarith [min_le_left δ db]
  rw [hd, turns]
  exact jump_of_turns hcomp hchA hchB hρ hρ1 hr0 hrρ hΘc hΘa (mα.mono subr) (mβ.mono subr)
    rangeA rangeB turnA turnB hHa hHb

/-- `gap_is_jump_plane` with the access of the caption chart to the receiving line as the premise
on the two lines. -/
def gap_is_jump_plane_access : Prop :=
  ∀ (k : ℝ) (M : ℂ → ℝ) (a b : Passage) (s t : ℝ) (e : Side),
    flowing k → a.pairedAt b s t → CaptionAccess univ a b s t e →
    (∃ δ > 0, HeightOn M k univ (traces a b t) a (Ioo s (s + δ)) e a.offset ∧
      HeightOn M k univ (traces a b t) b (Ioo (t - δ) t) e b.offset) →
    GapIsJump univ M k a b s t e

/-- `gap_is_jump_domain` with the access premise. -/
def gap_is_jump_domain_access : Prop :=
  ∀ (k : ℝ) (O : Set ℂ) (M : ℂ → ℝ) (a b : Passage) (s t : ℝ) (e : Side),
    flowing k → IsOpen O → O ≠ univ → a.pos s ∈ O → a.pairedAt b s t →
    CaptionAccess O a b s t e →
    (∃ δ > 0, HeightOn M k O (traces a b t) a (Ioo s (s + δ)) e a.offset ∧
      HeightOn M k O (traces a b t) b (Ioo (t - δ) t) e b.offset) →
    GapIsJump O M k a b s t e

/-- `gap_is_jump_conic` with the access premise. -/
def gap_is_jump_conic_access : Prop :=
  ∀ (k α β : ℝ) (M Θ₀ : ℂ → ℝ) (V : Set ℂ) (a b : Passage) (s t : ℝ) (e : Side),
    flowing k → -chi k < α → a.pairedAt b s t → CaptionAccess univ a b s t e → a.pos s ≠ 0 →
    IsOpen V → a.pos s ∈ V → ContinuousOn Θ₀ V → (∀ z ∈ V, ArgOf (Θ₀ z) z) →
    (∃ δ > 0,
      HeightOn (fun z => M z - α * Θ₀ z - β * Real.log ‖z‖) k univ (traces a b t) a (Ioo s (s + δ)) e a.offset ∧
      HeightOn (fun z => M z - α * Θ₀ z - β * Real.log ‖z‖) k univ (traces a b t) b (Ioo (t - δ) t) e b.offset) →
    GapIsJump univ (fun z => M z - α * Θ₀ z - β * Real.log ‖z‖) k a b s t e

theorem gapIsJumpPlaneAccess : gap_is_jump_plane_access :=
  fun k M a b s t e _ hp hacc hh => gap_of_access k univ M a b s t e hp hacc hh

theorem gapIsJumpDomainAccess : gap_is_jump_domain_access :=
  fun k O M a b s t e _ _ _ _ hp hacc hh => gap_of_access k O M a b s t e hp hacc hh

theorem gapIsJumpConicAccess : gap_is_jump_conic_access :=
  fun k _ _ _ _ _ a b s t e _ _ hp hacc _ _ _ _ _ hh =>
    gap_of_access k univ _ a b s t e hp hacc hh

end IGBlueprint.PrintedHeightJump
