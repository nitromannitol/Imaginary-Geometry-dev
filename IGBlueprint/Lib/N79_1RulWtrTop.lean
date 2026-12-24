import IGBlueprint.Lib.N79_1RulWtrLas
import IGBlueprint.Lib.N79_1RulWtrThi
import IGBlueprint.Lib.N79_1RulPasTop
import IGBlueprint.Lib.N79_1RulWllTop
import IGBlueprint.Lib.N79_1RulCalTop

/-!
# Step 1b of 79.1, `TrackStep`: the assembly

`trackStep_of_thin`: `TrackStep` from `StayStep`, `CopyMeetStep` and `ThinStep`. `trackStep_of`: the last two follow from the
calibration `N79_1RulCal.calNear`. `trackStep`: `StayStep` follows from it too.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1RulWtr

open IGBlueprint N79_1Rul N79_1RulHld N79_1RulMov N79_1RulWll

/-- The straight half path. -/
theorem straight : ∃ X : HalfPath, X.valid ∧ Function.Injective X.η := by
  refine ⟨⟨fun t => ((t : ℝ) : ℂ) * Complex.I⟩, ⟨by fun_prop, by simp, fun t => by simp, ?_, dense_of fun a b ha hab => ?_⟩, fun s t h => ?_⟩
  · refine N24_5Ray.tendsto_pt_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
    refine (NNReal.tendsto_coe_atTop.2 tendsto_id).congr fun t => ?_
    simp
  · obtain ⟨r, hr⟩ := exists_between hab
    have h0 : 0 < r := ha.trans_lt hr.1
    exact ⟨r, hr, by simpa using h0⟩
  · have h1 := congrArg Complex.im h
    simp at h1; exact h1

variable {p : PairParameters} {I : AnnularCut} {second : Bool} {h : Fld I.window} {A L : Curve}

/-- What holds for the held line `A` and almost every field. -/
def Clean (p : PairParameters) (I : AnnularCut) (second : Bool) (A : Curve) (h : Fld I.window) : Prop :=
  Lines p I second h ∧ (∀ L, I.lineBefore p h second L → Walk I A second L ∧ Loose I A second L) ∧
    ∃ f g e e' s₀ s₀' H Y Y' ρ σ, N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ

/-- A line up to a level is an initial piece of the lines up to higher levels. -/
theorem high_of_comes (hc : Clean p I second A h) {n : ℕ} {D : Chamber} (hn : 1 / ((n : ℝ) + 1) < I.modulus)
    (hL : Comes p I second D n h L) : High I A second L := by
  intro l hl
  obtain ⟨h1, ⟨w, hw, hw'⟩, h2, -, -⟩ := hL
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) (sub_pos.2 hl))
  have a1 := hm.trans_le (min_le_left _ _)
  have a2 := hm.trans_le (min_le_right _ _)
  obtain ⟨M, hM, v, hv, hv'⟩ := hc.1.1 m (a1.trans hn)
  obtain ⟨b1, b2⟩ := hc.2.1 M hM
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, (value (L.run t)).re ≤ I.modulus - 1 / ((n : ℝ) + 1) := fun t ht => by
    rcases ht.2.lt_or_eq with h | rfl
    · exact (h2 t ⟨ht.1, h⟩).le
    · rw [show L.run 1 = pt w from hw]; exact hw'.le
  obtain ⟨r, hr, e⟩ : L.Prefix M := by
    refine (hc.1.2 L M h1 hM).resolve_right ?_
    rintro ⟨r, hr, e⟩
    have h3 := congrArg Curve.finish e
    rw [N60_4Fin.part_finish, hv] at h3
    have h4 := hlow r hr
    rw [h3] at h4
    have h5 : v.re ≤ _ := h4
    linarith
  refine ⟨M, r, ⟨lt_of_le_of_ne hr.1 fun h0 => ?_, hr.2⟩, b1, b2, ?_, e.symm⟩
  · have k1 := congrArg Curve.start e
    have k2 := congrArg Curve.finish e
    rw [N60_4Fin.part_start] at k1
    rw [N60_4Fin.part_finish, ← h0] at k2
    exact zero_ne_one (h1.1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (k1.symm.trans k2))
  · rw [show M.run 1 = pt v from hv]
    show l < v.re
    rw [hv']; linarith

/-- Two lines up to the same level are equal. -/
theorem comes_unique (hc : Clean p I second A h) {n : ℕ} {D : Chamber} {M : Curve} (hL : Comes p I second D n h L) (hM : Comes p I second D n h M) :
    L = M := by
  have key : ∀ {L M : Curve}, Comes p I second D n h L → Comes p I second D n h M → L.Prefix M → L = M := by
    rintro L M ⟨-, ⟨w, hw, hw'⟩, -⟩ ⟨-, -, h2, -⟩ ⟨r, hr, e⟩
    rcases hr.2.lt_or_eq with h | rfl
    · have h3 := congrArg Curve.finish e
      rw [N60_4Fin.part_finish, hw] at h3
      have h4 := h2 r ⟨hr.1, h⟩
      rw [h3] at h4
      exact absurd hw' h4.ne
    · rw [← e, N60_4Fin.part_all]
  exact (hc.1.2 L M hL.1 hM.1).elim (key hL hM) fun h => (key hM hL h).symm

/-- **The track for one field.** -/
theorem track_of_clean (hc : Clean p I second A h) (hI : I.marked) {D : Chamber} (hD : D ∈ complete I A second ∨ IsLast I A second D) {n : ℕ}
    (hn : 1 / ((n : ℝ) + 1) < I.modulus) : ∃ X : HalfPath, (X.valid ∧ Function.Injective X.η) ∧ ∃ c, Tracks p I second D n h X c := by
  by_cases hex : ∃ L, Comes p I second D n h L
  · obtain ⟨L, hL⟩ := hex
    have hH := high_of_comes hc hn hL
    have huq : ∀ M, Comes p I second D n h M → M = L := fun M hM => comes_unique hc hM hL
    obtain ⟨-, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := hc
    have hdm : D.marked := (hD.elim (fun h => h.1) fun h => h.1).2.1
    have hP : OnPath D L := by
      rcases hD with hD | hD
      · obtain ⟨M, r, hr, b1, b2, b3, b4⟩ := hH ρ S.two.ρM
        exact track_complete S hD hdm b1 b3 b2 hL.1.1 hr b4 hL.2.2.2.1 hL.2.2.2.2
      · exact track_last S hD hdm hI.2.2.2.1 hL.1.1 hH hL.2.2.2.1 hL.2.2.2.2
    obtain ⟨X, hX, hi, c, h0, h1⟩ := hP
    refine ⟨X, ⟨hX, hi⟩, c, fun M hM => ?_, fun hno => absurd ⟨L, hL⟩ hno⟩
    rw [huq M hM]; exact ⟨h0, h1⟩
  · obtain ⟨X, hX⟩ := straight
    exact ⟨X, hX, 0, fun L hL => absurd ⟨L, hL⟩ hex, fun _ => rfl⟩

/-- Almost every field is clean. -/
theorem clean_ae (hS : StayStep) (hMeet : CopyMeetStep) (hThin : ThinStep) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    ∀ᵐ h ∂onHeld p I second, Clean p I second (held second (I.experiment p h)) h := by
  filter_upwards [lines_ae hL hI hs second, hS p hp hL I hI hs hm second, hThin p hp hL I hI hs hm second,
    held_graph hI (hL I hI hs) (receiveStep I hI _), N79_1RulNul.copyStep_of_meet hMeet p hp hL I hI hs hm second,
    skipStep_of N79_1RulMrk.markStep N79_1RulMrk.skipSecondStep p hp hL I hI hs hm second] with h h1 h2 h3 h4 h5 h6
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := h4
  exact ⟨h1, fun L hL => ⟨⟨hL.1, hL.2.1, h2 L hL⟩, h3 L hL⟩,
    N79_1RulPas.exists_stage hs (arm_of hI.2.2.2.1 a1 a2 a3 a4 a5) ⟨h5, h6⟩⟩

/-- **`TrackStep`** from the place of the moving line, the contacts of the held line with its next copy, and thinness. -/
theorem trackStep_of_thin (hS : StayStep) (hMeet : CopyMeetStep) (hThin : ThinStep) : TrackStep := by
  intro p hp hL I hI hs hm second K hK
  have hprob : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hfin : IsFiniteMeasure (onHeld p I second) := by unfold onHeld; infer_instance
  have t1 := push (T := fun A => ∀ᵐ h ∂K A, Clean p I second A h) hK.1
    (N8_1Fin.given_ae hK (p := fun z => Clean p I second z.1 z.2) (clean_ae hS hMeet hThin hp hL hI hs hm))
  filter_upwards [t1] with A a1 D hD a w _ _ _ n hn
  have key : ∀ h : Fld I.window, ∃ X : HalfPath, (X.valid ∧ Function.Injective X.η) ∧ ∃ c, Clean p I second A h → Tracks p I second D n h X c := by
    intro h
    by_cases hc : Clean p I second A h
    · obtain ⟨X, hX, c, h1⟩ := track_of_clean hc hI hD hn
      exact ⟨X, hX, c, fun _ => h1⟩
    · obtain ⟨X, hX⟩ := straight
      exact ⟨X, hX, 0, fun h' => absurd h' hc⟩
  choose X hX c hc using key
  exact ⟨X, c, hX, a1.mono hc⟩

/-- **`TrackStep`** from `StayStep`. The contacts and thinness come from the calibration `calNear`. -/
theorem trackStep_of (h : StayStep) : TrackStep :=
  trackStep_of_thin h (N79_1RulStn.copyMeetStep_of_near N79_1RulCal.calNear) (thinStep_of_near N79_1RulCal.calNear)

/-- **`TrackStep`**. `StayStep` follows from the calibration too. -/
theorem trackStep : TrackStep := trackStep_of (N79_1RulStn.stayStep_of_near N79_1RulCal.calNear)

end IGBlueprint.Lib.N79_1RulWtr
