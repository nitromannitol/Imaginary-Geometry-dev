import IGBlueprint.Lib.N79_1DkfStubDefs
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N23_1CoverTip
import IGBlueprint.Lib.RepDisk
import IGBlueprint.Lib.N35_3TurnKernel
import IGBlueprint.Lib.N35_2Legal
import IGBlueprint.Lib.N79_1RecChart
import IGBlueprint.Lib.N79_1DiskCharts
import IGBlueprint.Lib.N79_1ChartClause
import IGBlueprint.Lib.N40_2CorGen
import IGBlueprint.Lib.N35_2FinCls
import IGBlueprint.Lib.N24_2FinClass
import IGBlueprint.Lib.Koebe
import IGBlueprint.S21Entrance
import IGBlueprint.Lib.N20_0RecordWord
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_2AssemblyRestart
import IGBlueprint.Lib.N24_5Closed
import IGBlueprint.Lib.N79_1DkfProjNull
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N21_1PairValidity
import IGBlueprint.Lib.N23_1FinFlow
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N26_1Posterior
import IGBlueprint.Lib.N21_1DiskMarginal
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N79_1RayMember
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N26_3FinStop
import IGBlueprint.Lib.N23_1FinGen
import IGBlueprint.Lib.N36_3Chord
import IGBlueprint.Lib.ChartFinC
import IGBlueprint.Lib.N28_1FinSide
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N27_1ShortTail
import IGBlueprint.Lib.N27_1CurveSplit
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N27_5ExitPullAC
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.S27ArrivalData
import IGBlueprint.Lib.N27_3Cuts
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N27_5FinFam
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N22_1LocalExistence
import IGBlueprint.Lib.N22_1ReverseAbsoluteExit
import IGBlueprint.Lib.N22_1AbsoluteExitUnique
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N27_5SitesBase
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N27_5BankTail
import IGBlueprint.Lib.N27_3K8
import IGBlueprint.Lib.N79_1RadialRay
import IGBlueprint.Lib.N79_1SubarcKit
import IGBlueprint.Lib.N63_1FinCvd
import IGBlueprint.Lib.N60_1FinRun
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N40_2CorNice
import IGBlueprint.Lib.N21_1
import IGBlueprint.Lib.N38_6FinGap
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N21_1PartsDefs
import IGBlueprint.Lib.N21_1RestartCore
import IGBlueprint.Lib.N29_1BankPush
import IGBlueprint.Lib.N29_2FieldIndex
import IGBlueprint.Lib.N34_2_Reciprocal
import IGBlueprint.Lib.N34_2_Restart
import IGBlueprint.Lib.N21_3CenterChart
import LQGMetric.Field.StandardBorelRange
import SupercriticalConformalCovariance.TV.DiskCovariance
import IGBlueprint.Lib.N28_4FinProp
import IGBlueprint.Lib.N28_2FinHelp
import IGBlueprint.Lib.N23_1Final
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N28_4FinContact
import IGBlueprint.Lib.N28_4FinTwin
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N28_4FinCoal
import IGBlueprint.Lib.N43_2FinCopy
import IGBlueprint.Lib.N43_1FinRay
import IGBlueprint.Lib.N27_3K7GCut
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N28_4FinGerm
import IGBlueprint.Lib.N25_1FinCut
import IGBlueprint.Lib.N43_1FinHalf
import IGBlueprint.Lib.N43_1FinGr
import IGBlueprint.Lib.N21_1PairWindowRestart
import IGBlueprint.Lib.N79_1FollowedRestart
import IGBlueprint.Lib.N79_1GapMoves
import IGBlueprint.Lib.N73_1FinKer
import IGBlueprint.S79GaussianData

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1StubEvent.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged (lines 122 to 1045); the definitions `refC`, `diskAngular`, `diskRay`, `DiskFollowed` are those of `GaLines79`. -/


set_option autoImplicit false


/-! ## followed_gap (node 79.1): the root over named parts

The definitions `diskAngular`, `diskRay`, `DiskFollowed`, `FollowedFor`, `refC` and the statement of `followed_gap` are
copied from the disk root of node 79.1, word for word. The parts are `StubFollowed`, `MergeFamilies`, `RayTurn`
and `StubGapAC` (the last is proved in `GapLaw.lean`, which is compiled alone). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines





/-- the clause of `DiskFollowed` at the time `t` -/
def FollowedAt (p : PairParameters) (s : ℝ) (Ω : Set ℂ) (Z : ℕ → ℂ) (r : Radial) (φ : DiskField) (t : ℝ≥0) : Prop :=
  ∀ N ∈ 𝓝 (radialTip r.W t), ∀ e : ℝ, 0 < e →
    ∃ (n : ℕ) (c : ℂ) (δ η ε β : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ 0 < a ∧ a < t ∧ (t : ℝ) < b ∧ t - e < a ∧ b < t + e ∧
      |(β : ℝ) - (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re| < e ∧
      (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
      (Curve.ofFun fun u => pt (radialTip r.W (a + (b - a) * u).toNNReal)).subarc
        (diskRay p s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Z n) φ)

/-- the line of the coupling of the word `a` follows the rays of every dense family -/
def FollowedFor (p : PairParameters) (L : CircleWord → Measure DiskPair) (a : CircleWord) : Prop :=
  ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ D \ {0} → ∀ Z : ℕ → ℂ, Ω ⊆ closure (range Z ∩ Ω) →
    ∀ᵐ y ∂L a, DiskFollowed p (a.strength p.q) Ω Z y.1 y.2


/-! ### The parts -/


/-- the word of a stub at the capacity time one: its driver and its force point -/
def stubWord (p : PairParameters) (a : PlaneRay) : CircleWord := a.initial p.ρ 1

/-- **Part 1: a typical stub.** For almost every configuration of the whole-plane coupling, the disk coupling at the word
of the stub at the capacity time one follows the rays of ONE dense family of the punctured disk, which may depend on the
configuration. (The plane statement at the helper points, the move of the rays by the chart of the stub, the restart of
the entrance pair.) -/
def StubFollowed (p : PairParameters) (L : CircleWord → Measure DiskPair) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), ∃ Z : ℕ → ℂ, D \ {0} ⊆ closure (range Z ∩ (D \ {0})) ∧
    ∀ᵐ y ∂L (stubWord p x.1),
      DiskFollowed p ((stubWord p x.1).strength p.q) (D \ {0}) Z y.1 y.2

/-- **Part 2: one family is enough.** A disk coupling which follows the rays of one dense family of the punctured disk
follows the rays of every dense family of every open set in it (the merging of the flow lines from nearby points). -/
def MergeFamilies (p : PairParameters) (L : CircleWord → Measure DiskPair) : Prop :=
  ∀ (w x : ℝ), x ∈ Ioo 0 (2 * π) → ∀ Z : ℕ → ℂ, D \ {0} ⊆ closure (range Z ∩ (D \ {0})) →
    (∀ᵐ y ∂L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ),
      DiskFollowed p ((CircleWord.reciprocal w (w + x - 2 * π) p.ρ).strength p.q) (D \ {0}) Z y.1 y.2) →
    FollowedFor p L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ)

/-- the word with driver `w` and gap `x` -/
def gapWord (p : PairParameters) (w x : ℝ) : CircleWord := CircleWord.reciprocal w (w + x - 2 * π) p.ρ

/-- the turn of the pair from the driver `w'` to the driver `w`: the radial path is turned, the field is turned and
shifted by the constant of the change of coordinates -/
def turnTo (p : PairParameters) (w w' x : ℝ) (y : DiskPair) : DiskPair :=
  (IGBlueprint.Lib.N35_3.turnRadial (gapWord p w x) (gapWord p w' x) (w - w') (fun i => i) y.1,
    IGBlueprint.Lib.N35_3.rotField (w - w') (-(w - w') * (2 + p.ρ) / (2 * Real.sqrt p.q)) y.2)

/-- **Part 3: the rays turn with the pair.** If the pairs of the driver `w'`, turned to the driver `w`, follow almost
surely every dense family, then the coupling of `w'` does. (Only the rotation of the rays: the rotation of
the law of the pair is `kernel_turn` below.) -/
def RayTurn (p : PairParameters) (L : CircleWord → Measure DiskPair) : Prop :=
  ∀ (w w' x : ℝ), x ∈ Ioo 0 (2 * π) →
    (∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ D \ {0} → ∀ Z : ℕ → ℂ, Ω ⊆ closure (range Z ∩ Ω) →
      ∀ᵐ y ∂L (gapWord p w' x), DiskFollowed p ((gapWord p w x).strength p.q) Ω Z
        (turnTo p w w' x y).1 (turnTo p w w' x y).2) →
    FollowedFor p L (gapWord p w' x)

/-- **Part 4: the gap of a typical stub** has all of Lebesgue measure. Proved: `FollowedGap.stub_gap_ac` in
`GapLaw.lean`. -/
def StubGapAC (p : Seed) : Prop :=
  ∀ S : Set ℝ, (∀ᵐ x ∂entrance p, x.1.X 1 ∈ S) → ∀ᵐ g ∂volume.restrict (Ioo 0 (2 * π)), g ∈ S

/-! ### The rotation of the law of the pair -/

section Turn
variable {p : PairParameters} {x : ℝ}

theorem gapWord_gap (p : PairParameters) (w x : ℝ) (i : (gapWord p w x).Idx) : (gapWord p w x).gap i = x := by
  let : Unique (gapWord p w x).Idx := inferInstanceAs (Unique (Fin 1))
  rw [Unique.eq_default i]
  change w + x - 2 * π + 2 * π * ((1 : ℤ) : ℝ) - w = x
  push_cast; ring

theorem gapWord_rho (p : PairParameters) (w x : ℝ) (i : (gapWord p w x).Idx) : (gapWord p w x).ρ i = p.ρ := by
  let : Unique (gapWord p w x).Idx := inferInstanceAs (Unique (Fin 1))
  rw [Unique.eq_default i]
  rfl


theorem gapWord_ordered (hx : x ∈ Icc 0 (2 * π)) (w : ℝ) : (gapWord p w x).ordered := by
  refine ⟨fun i j _ => ?_, fun i => ?_⟩
  · rw [gapWord_gap, gapWord_gap]
  · rw [gapWord_gap]; exact hx

theorem gapWord_legal (hρ : -2 < p.ρ) (hx : x ∈ Icc 0 (2 * π)) (w : ℝ) : (gapWord p w x).legal := by
  refine ⟨gapWord_ordered hx w, fun y _ => ?_⟩
  let : Unique (gapWord p w x).Idx := inferInstanceAs (Unique (Fin 1))
  have h : (gapWord p w x).ρ default = p.ρ := rfl
  constructor <;>
  · rw [Fintype.sum_unique, h]
    split_ifs <;> linarith

theorem gapWord_harmonic (p : PairParameters) (w x C : ℝ) (z : ℂ) :
    (gapWord p w x).harmonic p.q C z = C - (w + (p.ρ * (w + x - 2 * π)) / 2) / Real.sqrt p.q -
      2 / Real.sqrt p.q * (1 - z * cis (-w)).arg -
      p.ρ / Real.sqrt p.q * (1 - z * cis (-(w + x - 2 * π))).arg := by
  let : Unique (gapWord p w x).Idx := inferInstanceAs (Unique (Fin 1))
  have h : (gapWord p w x).ρ default = p.ρ := rfl
  have h' : (gapWord p w x).v default = w + x - 2 * π := rfl
  unfold CircleWord.harmonic
  rw [Fintype.sum_unique, Fintype.sum_unique, h, h']
  rfl

theorem gapWord_splits (p : PairParameters) (w w' x : ℝ) :
    IGBlueprint.Lib.N35_3.Splits (gapWord p w x) (gapWord p w' x) (w - w') (fun i => i) := by
  refine ⟨?_, fun i j h => h, fun i => ?_, fun j => ?_⟩
  · change w = w' + (w - w'); ring
  · exact (gapWord_gap p w x i).trans (gapWord_gap p w' x i).symm
  · let : Unique (gapWord p w x).Idx := inferInstanceAs (Unique (Fin 1))
    let : Unique (gapWord p w' x).Idx := inferInstanceAs (Unique (Fin 1))
    rw [Fintype.sum_unique]
    refine Eq.trans ?_ (ite_eq_left (Subsingleton.elim _ _)).symm
    rw [gapWord_rho]
    exact (gapWord_rho p w x _).symm

/-- every coupling with the properties of 21.1 is the chosen one at an unkilled word -/
theorem kernel_eq_diskK {q C : ℝ} (hq : 0 < q) {L : CircleWord → Measure DiskPair}
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody q 0 C L) {a : CircleWord} (ha : a.legal) :
    L a = diskK q 0 C a :=
  IGBlueprint.Lib.RepDisk.data_unique hq ha.1 (IGBlueprint.Lib.N35_2.legal_not_killed ha)
    (IGBlueprint.Lib.RepDisk.data_of_kernels hL ha.1)
    (IGBlueprint.Lib.RepDisk.data_of_kernels (IGBlueprint.Lib.RepDisk.diskKernels_diskK hq) ha.1)

/-- **The law of the pair turns with the driver.** -/
theorem kernel_turn (hp : p.good) {L : CircleWord → Measure DiskPair}
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (w w' : ℝ) (hx : x ∈ Icc 0 (2 * π)) :
    L (gapWord p w x) = (L (gapWord p w' x)).map (turnTo p w w' x) := by
  have hq : 0 < p.q := hp.1.1
  have ha := gapWord_legal (p := p) (neg_two_lt_rho hp) hx w
  have ha' := gapWord_legal (p := p) (neg_two_lt_rho hp) hx w'
  have hs := gapWord_splits p w w' x
  have hm : ∀ z, (gapWord p w x).harmonic p.q (refC p) z =
      (gapWord p w' x).harmonic p.q (refC p) (cis (-(w - w')) * z) +
        -(w - w') * (2 + p.ρ) / (2 * Real.sqrt p.q) := by
    intro z
    have e : ∀ t t' : ℝ, -(w - w') + t' = t → cis (-(w - w')) * z * cis t' = z * cis t := by
      intro t t' h
      rw [← h, IGBlueprint.Lib.N21_1.cis_add]; ring
    rw [gapWord_harmonic, gapWord_harmonic, e (-w) (-w') (by ring),
      e (-(w + x - 2 * π)) (-(w' + x - 2 * π)) (by ring)]
    have hs0 : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    field_simp
    ring
  have hr := IGBlueprint.Lib.N35_3.radial_turn35 (μ := 0 / Real.sqrt p.q) hq ha'.1 hs
  rw [kernel_eq_diskK hq hL ha, kernel_eq_diskK hq hL ha']
  exact IGBlueprint.Lib.N35_3.kernel_turn35 hq ha ha' hs hm hr

theorem measurable_turnTo (p : PairParameters) (w w' x : ℝ) : Measurable (turnTo p w w' x) :=
  ((IGBlueprint.Lib.N35_3.measurable_turnRadial _ _ _ _).comp measurable_fst).prodMk
    ((IGBlueprint.Lib.N35_3.measurable_rotField _ _).comp measurable_snd)

end Turn

/-! ### The root -/

/-- the word of a stub in the form of the statement -/
theorem stubWord_eq (p : PairParameters) (a : PlaneRay) :
    stubWord p a = CircleWord.reciprocal (a.w 1) (a.w 1 + (2 * π - a.X 1) - 2 * π) p.ρ := by
  have e : a.w 1 + (2 * π - a.X 1) - 2 * π = a.v 1 := by
    unfold PlaneRay.v; ring
  rw [e]; rfl

/-- the gap of the stub lies in the period, for almost every configuration -/
def StubGapInside (p : Seed) : Prop := ∀ᵐ x ∂entrance p, x.1.X 1 ∈ Ioo 0 (2 * π)

theorem followed_gap_of_parts (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (hstub : StubFollowed p L) (hmerge : MergeFamilies p L) (hturn : RayTurn p L)
    (hac : StubGapAC (planeSeed p)) (hin : StubGapInside (planeSeed p)) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 (2 * π)), ∀ w : ℝ,
      FollowedFor p L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ) := by
  have hrot : ∀ (w w' x : ℝ), x ∈ Ioo 0 (2 * π) → FollowedFor p L (gapWord p w x) →
      FollowedFor p L (gapWord p w' x) := by
    intro w w' x hx h
    refine hturn w w' x hx fun Ω hΩ hsub Z hZ => ?_
    have h' := h Ω hΩ hsub Z hZ
    rw [kernel_turn (x := x) hp hL w w' (Ioo_subset_Icc_self hx)] at h'
    exact ae_of_ae_map (measurable_turnTo p w w' x).aemeasurable h'
  set S : Set ℝ := {g | 2 * π - g ∈ Ioo 0 (2 * π) ∧
    FollowedFor p L (CircleWord.reciprocal 0 (0 + (2 * π - g) - 2 * π) p.ρ)} with hS
  have hae : ∀ᵐ x ∂entrance (planeSeed p), x.1.X 1 ∈ S := by
    filter_upwards [hstub, hin] with x hx hg
    obtain ⟨Z, hZ, hf⟩ := hx
    have hg' : 2 * π - x.1.X 1 ∈ Ioo 0 (2 * π) := ⟨by linarith [hg.2], by linarith [hg.1]⟩
    refine ⟨hg', ?_⟩
    rw [stubWord_eq] at hf
    exact hrot _ 0 _ hg' (hmerge _ _ hg' Z hZ hf)
  have hS' := hac S hae
  have hflip : MeasurePreserving (fun x : ℝ => 2 * π - x) (volume.restrict (Ioo 0 (2 * π)))
      (volume.restrict (Ioo 0 (2 * π))) := by
    have h := (Measure.measurePreserving_sub_left volume (2 * π)).restrict_preimage (measurableSet_Ioo (a := (0 : ℝ)) (b := 2 * π))
    rwa [preimage_const_sub_Ioo, sub_self, sub_zero] at h
  have hS'' := hflip.quasiMeasurePreserving.ae hS'
  filter_upwards [hS'', ae_restrict_mem measurableSet_Ioo] with x hx hxI w
  have h := hx.2
  rw [sub_sub_cancel] at h
  exact hrot 0 w x hxI h

end IGBlueprint.QLines


/-! ## The restart of the whole-plane coupling at capacity time one (a part of `StubFollowed`, node 79.1)

`stub_restart`: the inward path and the field in the chart of the stub have, given the record at capacity time one, the
law of the given disk coupling at the word of the record. `stub_ae_kernel`: a property which holds almost surely for the
whole-plane coupling holds for almost every record, almost surely for the disk coupling at its word. -/

section

namespace IGBlueprint.StubKit

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0

theorem word_gap (w x ρ : ℝ) (i : (CircleWord.reciprocal w (w + x - 2 * π) ρ).Idx) :
    (CircleWord.reciprocal w (w + x - 2 * π) ρ).gap i = x := by
  let : Unique (CircleWord.reciprocal w (w + x - 2 * π) ρ).Idx := inferInstanceAs (Unique (Fin 1))
  rw [Unique.eq_default i]
  change w + x - 2 * π + 2 * π * ((1 : ℤ) : ℝ) - w = x
  push_cast; ring

theorem word_legal {w x ρ : ℝ} (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    (CircleWord.reciprocal w (w + x - 2 * π) ρ).legal := by
  have ho : (CircleWord.reciprocal w (w + x - 2 * π) ρ).ordered := by
    refine ⟨fun i j _ => ?_, fun i => ?_⟩
    · rw [word_gap, word_gap]
    · rw [word_gap]; exact hx
  refine ⟨ho, fun y _ => ?_⟩
  let : Unique (CircleWord.reciprocal w (w + x - 2 * π) ρ).Idx := inferInstanceAs (Unique (Fin 1))
  have h : (CircleWord.reciprocal w (w + x - 2 * π) ρ).ρ default = ρ := rfl
  constructor <;>
  · rw [Fintype.sum_unique, h]
    split_ifs <;> linarith

theorem legal_of_record {ρ : ℝ} (hρ : -2 < ρ) {z : PlaneRecord} (hz : z ∈ legalPlaneRecord ρ) : z.2.2.legal := by
  obtain ⟨h1, h2⟩ := hz
  have e : IGBlueprint.Lib.RMk.headV z.2.2 = z.2.2.w + (planeMarks z).2 - 2 * π := by unfold planeMarks; ring
  rw [eq_reciprocal_of_mem h1, e]
  exact word_legal hρ h2

theorem plane_recordStop_const {P : Measure PlaneRay} (s : ℝ) : RecordStop P PlaneRay.past (fun _ => s) := by
  refine ⟨aemeasurable_const, fun t => ?_⟩
  by_cases h : s ≤ t
  · exact ⟨univ, @MeasurableSet.univ _ (observed _), ae_of_all _ fun r => by simp [h]⟩
  · exact ⟨∅, @MeasurableSet.empty _ (observed _), ae_of_all _ fun r => by simp [h]⟩

/-- every coupling with the properties of 21.1 is the chosen one at a legal word -/
theorem kernel_eq {q C : ℝ} (hq : 0 < q) {L : CircleWord → Measure DiskPair}
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody q 0 C L) {a : CircleWord} (ha : a.legal) :
    L a = IGBlueprint.diskK q 0 C a :=
  IGBlueprint.Lib.RepDisk.data_unique hq ha.1 (IGBlueprint.Lib.N35_2.legal_not_killed ha)
    (IGBlueprint.Lib.RepDisk.data_of_kernels hL ha.1)
    (IGBlueprint.Lib.RepDisk.data_of_kernels (IGBlueprint.Lib.RepDisk.diskKernels_diskK hq) ha.1)

theorem seed_C (q ρ : ℝ) : Seed.C ⟨q, ρ, 0⟩ = π * chi q / 2 - ρ * lam q / 2 := by
  unfold Seed.C Seed.σ lam InteractingSLE.sleLambda
  ring

/-- **The restart at capacity time one**, with the given disk couplings. -/
theorem stub_restart {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {L : CircleWord → Measure DiskPair}
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody q 0 (π * chi q / 2 - ρ * lam q / 2) L) :
    Given (entrance ⟨q, ρ, 0⟩) (fun x => x.1.record ρ 1)
      (fun x => (x.1.inward 1, x.1.rechart ⟨q, ρ, 0⟩ 1 x.2))
      (fun z => (L z.2.2).map (diskReduction (Seed.r ⟨q, ρ, 0⟩))) := by
  set p : Seed := ⟨q, ρ, 0⟩ with hp
  have hgood : p.good := ⟨hq, hρ⟩
  have hK : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hgood).2
  obtain ⟨-, -, hcan, L', hL', hR⟩ := hK
  have h := hR (fun _ => 1) (plane_recordStop_const 1)
  have hL'' : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody q 0 (π * chi q / 2 - ρ * lam q / 2) L' := by
    have e : p.b = 0 := rfl
    have h' := hL'
    rw [e, seed_C q ρ] at h'
    exact h'
  have hae : ∀ᵐ z ∂(entrance p).map (fun x => x.1.record ρ 1), z ∈ legalPlaneRecord ρ := by
    refine (ae_map_iff h.1 (measurableSet_legalPlaneRecord ρ)).2 (hcan.mono fun x hx => ?_)
    exact record_legalPlaneRecord (fun T => (hx.2 T).1) ρ 1
  have hKK : (fun z : PlaneRecord => (L' z.2.2).map (diskReduction p.r)) =ᵐ[(entrance p).map (fun x => x.1.record ρ 1)]
      (fun z => (L z.2.2).map (diskReduction p.r)) := by
    filter_upwards [hae] with z hz
    have hl := legal_of_record hρ hz
    rw [kernel_eq hq hL'' hl, kernel_eq hq hL hl]
  refine ⟨h.1, h.2.1, h.2.2.1.congr hKK, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [h.2.2.2.1, hKK] with z h1 h2
    rwa [← h2]
  · rw [h.2.2.2.2 A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    exact (ae_of_ae_map h.1 hKK).mono fun x hx => by
      show (L' (x.1.record ρ 1).2.2).map (diskReduction p.r) B = (L (x.1.record ρ 1).2.2).map (diskReduction p.r) B
      exact congrArg (fun μ : Measure _ => μ B) hx

/-- **From the whole-plane coupling to the disk couplings of the stubs.** A property of (record, inward path, rechart
field) with a null measurable set of failures, true almost surely for the whole-plane coupling, is true for almost every
record, almost surely for the disk coupling at the word of the record. -/
theorem stub_ae_kernel {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {L : CircleWord → Measure DiskPair}
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody q 0 (π * chi q / 2 - ρ * lam q / 2) L)
    {Bad : Set (PlaneRecord × (Radial × ModField punctured (Seed.r ⟨q, ρ, 0⟩)))}
    (hm : NullMeasurableSet Bad ((entrance ⟨q, ρ, 0⟩).map fun x =>
      (x.1.record ρ 1, (x.1.inward 1, x.1.rechart ⟨q, ρ, 0⟩ 1 x.2))))
    (h : ∀ᵐ x ∂entrance ⟨q, ρ, 0⟩, (x.1.record ρ 1, (x.1.inward 1, x.1.rechart ⟨q, ρ, 0⟩ 1 x.2)) ∉ Bad) :
    ∀ᵐ x ∂entrance ⟨q, ρ, 0⟩, (x.1.record ρ 1).2.2.legal ∧
      ∀ᵐ y ∂L (x.1.record ρ 1).2.2, (x.1.record ρ 1, diskReduction (Seed.r ⟨q, ρ, 0⟩) y) ∉ Bad := by
  let p : Seed := ⟨q, ρ, 0⟩
  have hgood : p.good := ⟨hq, hρ⟩
  have hcan : ∀ᵐ x ∂entrance p, x.1.canonical := (Classical.epsilon_spec (n21_2 p hgood).2).2.2.1
  have : IsProbabilityMeasure (entrance p) := IGBlueprint.Lib.N24_5.Closed.isProb_entrance hgood
  have hG := stub_restart hq hρ hL
  obtain ⟨κ, hκ, hκK, hlaw⟩ := IGBlueprint.Lib.N1_1.map_pair_eq_compProd hG
  have := hκ
  let F := fun x : PlanePair p => x.1.record ρ 1
  let G := fun x : PlanePair p => (x.1.inward 1, x.1.rechart p 1 x.2)
  have hFG : AEMeasurable (fun x => (F x, G x)) (entrance p) := hG.1.prodMk hG.2.1
  have hN : (entrance p).map (fun x => (F x, G x)) Bad = 0 := by
    exact (Measure.map_apply₀ hFG hm).trans (measure_eq_zero_iff_ae_notMem.2 h)
  obtain ⟨N, hN1, -, hN0⟩ := exists_measurable_superset_of_null hN
  have h1 : ∀ᵐ z ∂(entrance p).map F, ∀ᵐ w ∂κ z, (z, w) ∉ N := by
    have h2 : ∀ᵐ u ∂((entrance p).map F) ⊗ₘ κ, u ∉ N := by
      rw [← hlaw]
      exact measure_eq_zero_iff_ae_notMem.1 hN0
    exact Measure.ae_ae_of_ae_compProd h2
  have h3 : ∀ᵐ z ∂(entrance p).map F, ∀ᵐ y ∂L z.2.2, (z, diskReduction p.r y) ∉ Bad := by
    filter_upwards [h1, hκK] with z hz hzK
    rw [hzK] at hz
    exact (ae_of_ae_map (IGBlueprint.Lib.N21_2.measurable_diskReduction p).aemeasurable hz).mono
      fun y hy hyA => hy (hN1 hyA)
  filter_upwards [hcan, ae_of_ae_map hG.1 h3] with x hx h'
  exact ⟨legal_of_record hρ (record_legalPlaneRecord (fun T => (hx.2 T).1) ρ 1), h'⟩

end IGBlueprint.StubKit
end


/-! ## The root of `StubFollowed`: three parts -/

namespace IGBlueprint.QLines

open IGBlueprint.Lib.N20_0 (PlaneRecord)


/-- the failures of "followed" for the fixed family `Z`, read from the record, the inward path and the reduced field -/
def stubFail (p : PairParameters) (Z : ℕ → ℂ) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) :
    Set (PlaneRecord × (Radial × ModField punctured (planeSeed p).r)) :=
  {u | ¬DiskFollowed p (u.1.2.2.strength p.q) (D \ {0}) Z u.2.1 (ℓ (u.1.2.2, u.2.2))}

/-- the law of the record, the inward path and the rechart field at capacity time one -/
def stubLaw (p : PairParameters) :=
  (entrance (planeSeed p)).map fun x => (x.1.record p.ρ 1, (x.1.inward 1, x.1.rechart (planeSeed p) 1 x.2))

/-- **Part B (null measurability).** The family `Z` does not depend on the record. The supplier may use that `ℓ` is
measurable. -/
def StubNull (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) : Prop :=
  ∀ Z : ℕ → ℂ, NullMeasurableSet (stubFail p Z ℓ) (stubLaw p)

/-- **Part C (the plane).** There is ONE dense family of the punctured disk, the same for every stub, such that in the
chart of the stub the whole-plane pair follows the rays from its points. -/
def StubPlaneFollowed (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) : Prop :=
  ∃ Z : ℕ → ℂ, D \ {0} ⊆ closure (range Z ∩ (D \ {0})) ∧ ∀ᵐ x ∂entrance (planeSeed p),
    (x.1.record p.ρ 1, (x.1.inward 1, x.1.rechart (planeSeed p) 1 x.2)) ∉ stubFail p Z ℓ

/-- the pull back by the identity to a window of the punctured disk reads only the punctured disk -/
theorem pull_punctured (O : Window) (hO : points O ⊆ D \ {0}) (f : ℂ → ℝ) (hf : ContinuousOn f (points O))
    (φ : DiskField) : pullAdd O id f (restrictField punctured φ) = pullAdd O id f φ := by
  have hD : points dWin = D := IGBlueprint.Lib.N21_1Pair.points_diskWin
  have hP : points punctured = D \ {0} := (Metric.isOpen_ball.sdiff isClosed_singleton).interior_eq
  have hPD : punctured ≤ dWin := by
    show points punctured ⊆ points dWin
    rw [hD, hP]; exact sdiff_subset
  rw [← IGBlueprint.Lib.N21_2.pullAdd_id_restrict hPD,
    IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _)
      (fun z hz => hPD hz) continuousOn_const differentiableOn_id (injOn_id _)
      (fun z hz => by rw [hP]; exact hO hz) hf]
  apply IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on
  · intro z _; rfl
  · intro z _
    show (0 : ℝ) + f z = f z
    rw [zero_add]

/-- "followed" in the punctured disk reads only the field of the punctured disk -/
theorem diskFollowed_congr (p : PairParameters) (s : ℝ) (Z : ℕ → ℂ) (r : Radial) {φ φ' : DiskField}
    (h : restrictField punctured φ = restrictField punctured φ')
    (hf : DiskFollowed p s (D \ {0}) Z r φ) : DiskFollowed p s (D \ {0}) Z r φ' := by
  intro t ht htip N hN e he
  obtain ⟨n, c, δ, η, ε, β, a, b, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hf t ht htip N hN e he
  refine ⟨n, c, δ, η, ε, β, a, b, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
  have hsub : Metric.ball c (η : ℝ) ⊆ Metric.ball c (ε : ℝ) := Metric.ball_subset_ball (by exact_mod_cast h2.le)
  have hO : points (win (Metric.ball c (η : ℝ))) = Metric.ball c (η : ℝ) := Metric.isOpen_ball.interior_eq
  have hf' : ContinuousOn (fun ζ => s * ((β : ℝ) + Complex.arg (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I))))
      (points (win (Metric.ball c (η : ℝ)))) := by
    rw [hO]
    refine continuousOn_const.mul (continuousOn_const.add fun ζ hζ => ?_)
    refine (Complex.continuousAt_arg (Or.inl (h11 ζ (hsub hζ)))).comp_continuousWithinAt
      (f := fun ζ => ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)) ?_
    exact (continuous_id.mul continuous_const).continuousWithinAt
  have hOsub : points (win (Metric.ball c (η : ℝ))) ⊆ D \ {0} := by
    rw [hO]; exact fun ζ hζ => (h3 (hsub hζ)).2
  have hang : diskAngular s β (win (Metric.ball c (η : ℝ))) φ = diskAngular s β (win (Metric.ball c (η : ℝ))) φ' := by
    unfold diskAngular
    rw [← pull_punctured _ hOsub _ hf' φ, ← pull_punctured _ hOsub _ hf' φ', h]
  unfold diskRay at h12 ⊢
  rw [← hang]
  exact h12

/-- **The root of `StubFollowed`.** -/
theorem stubFollowed_of_parts (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : LiftRead p L ℓ)
    (hm : StubNull p ℓ) (hpl : StubPlaneFollowed p ℓ) : StubFollowed p L := by
  obtain ⟨Z, hZ, hpl⟩ := hpl
  have hm := hm Z
  unfold stubLaw planeSeed at hm
  unfold planeSeed at hpl
  have h := IGBlueprint.StubKit.stub_ae_kernel (q := p.q) (ρ := p.ρ) hp.1.1 (neg_two_lt_rho hp) hL
    (Bad := stubFail p Z ℓ) hm hpl
  unfold StubFollowed planeSeed
  refine h.mono fun x hx => ?_
  have e : (x.1.record p.ρ 1).2.2 = stubWord p x.1 := rfl
  rw [e] at hx
  refine ⟨Z, hZ, ?_⟩
  refine (hx.2.and (hℓ.2 _ hx.1)).mono fun y hy => ?_
  obtain ⟨hy, hl⟩ := hy
  have hf : DiskFollowed p ((stubWord p x.1).strength p.q) (D \ {0}) Z y.1
      (ℓ (stubWord p x.1, reduceField (planeSeed p).r (restrictField punctured y.2))) := not_not.1 hy
  exact diskFollowed_congr p ((stubWord p x.1).strength p.q) Z y.1
    (φ := ℓ (stubWord p x.1, reduceField (planeSeed p).r (restrictField punctured y.2))) (φ' := y.2) hl hf

/-- **The stub from one event.** `Bad` is an event of the pair (record of the stub, restarted pair with the field in its
reduced class). It is enough that `Bad` is null measurable, that the whole-plane coupling almost never meets it, and
that outside it the disk coupling at the word of the stub follows one dense family, which may depend on the stub. -/
def StubEvent (p : PairParameters) (L : CircleWord → Measure DiskPair) : Prop :=
  ∃ Bad : Set (PlaneRecord × (Radial × ModField punctured (planeSeed p).r)),
    NullMeasurableSet Bad (stubLaw p) ∧
    (∀ᵐ x ∂entrance (planeSeed p),
      (x.1.record p.ρ 1, (x.1.inward 1, x.1.rechart (planeSeed p) 1 x.2)) ∉ Bad) ∧
    ∀ᵐ x ∂entrance (planeSeed p), ∃ Z : ℕ → ℂ, D \ {0} ⊆ closure (range Z ∩ (D \ {0})) ∧
      ∀ᵐ y ∂L (stubWord p x.1),
        (x.1.record p.ρ 1, diskReduction (planeSeed p).r y) ∉ Bad →
          DiskFollowed p ((stubWord p x.1).strength p.q) (D \ {0}) Z y.1 y.2

theorem stubFollowed_of_event (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (h3 : StubEvent p L) : StubFollowed p L := by
  obtain ⟨Bad, hm, hpl, hd⟩ := h3
  unfold stubLaw planeSeed at hm
  unfold planeSeed at hpl
  have h := IGBlueprint.StubKit.stub_ae_kernel (q := p.q) (ρ := p.ρ) hp.1.1 (neg_two_lt_rho hp) hL
    (Bad := Bad) hm hpl
  unfold StubFollowed
  refine (h.and hd).mono fun x hx => ?_
  obtain ⟨⟨_, hk⟩, Z, hZ, hd⟩ := hx
  have e : (x.1.record p.ρ 1).2.2 = stubWord p x.1 := rfl
  rw [e] at hk
  refine ⟨Z, hZ, ?_⟩
  refine (hk.and hd).mono fun y hy => ?_
  exact hy.2 hy.1


/-! ### `StubEvent` from the chart of the outside of the past -/

section StubChart

open IGBlueprint.Lib.N79_1ChartClause IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1RadialRay



/-- the chart is a conformal map of the punctured disk which avoids `0` -/
def RecConf (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (D \ {0}) ∧ InjOn f (D \ {0}) ∧ ∀ u ∈ D \ {0}, f u ≠ 0











/-- **(a1)** the plane field in the coordinates of each piece -/
def StubRel (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), ∀ P : Piece, P.Ok (recChart (x.1.record p.ρ 1)) →
    ∃ φ' : DiskField, P.Rel (recChart (x.1.record p.ρ 1)) p.q ((x.1.record p.ρ 1).2.2.strength p.q)
        (stubField p ℓ (x.1.record p.ρ 1) (x.1.rechart (planeSeed p) 1 x.2)) φ'
/-- **(a2)** the chart change of the rays at a fixed record, for the disk field of the word of the record -/
def StubCharts (p : PairParameters) (L : CircleWord → Measure DiskPair)
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (w : ℕ → ℂ) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), ∀ᵐ y ∂L (stubWord p x.1), ∀ P : Piece, P.Ok (recChart (x.1.record p.ρ 1)) → ∀ φ' : DiskField,
    P.Rel (recChart (x.1.record p.ρ 1)) p.q ((x.1.record p.ρ 1).2.2.strength p.q)
      (stubField p ℓ (x.1.record p.ρ 1) (diskReduction (planeSeed p).r y).2) φ' →
    ChartsIn p.q ((x.1.record p.ρ 1).2.2.strength p.q) (P.G (recChart (x.1.record p.ρ 1))) (fun u => -(P.ℓ2 u).im)
      (diskPts (recChart (x.1.record p.ρ 1)) w) P.B φ'

/-- what the plane gives for one chart, record, path and reduced field -/
def StubGood (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (w : ℕ → ℂ)
    (f : ℂ → ℂ) (u : PlaneRecord × (Radial × ModField punctured (planeSeed p).r)) : Prop :=
  RecConf f ∧ ∀ t : ℝ≥0, 0 < t → radialTip u.2.1.W t ∈ D \ {0} →
    ∃ P : Piece, P.Ok f ∧ radialTip u.2.1.W t ∈ P.B ∧ ∃ φ' : DiskField,
      P.Rel f p.q (u.1.2.2.strength p.q) (stubField p ℓ u.1 u.2.2) φ' ∧
      ClauseAlong p.q (u.1.2.2.strength p.q) (P.G f '' P.B) (P.pts f w) (P.path f u.2.1) (P.angle u.2.1) φ' t

/-- **The chart can be read measurably from the record**, for the records of the plane samples. `PlaneRecord` has
the product σ-algebra, so `recChart` itself, which reads the whole past, is not measurable in the record. -/
def ChartVersion (p : PairParameters) (Φ : PlaneRecord × ℂ → ℂ) : Prop :=
  Measurable Φ ∧ ∀ᵐ x ∂entrance (planeSeed p), (fun u => Φ (x.1.record p.ρ 1, u)) = recChart (x.1.record p.ρ 1)

/-- **(c)** the failures, with the chart read measurably, are null measurable -/
def StubGoodNull (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField)
    (w : ℕ → ℂ) (Φ : PlaneRecord × ℂ → ℂ) : Prop :=
  NullMeasurableSet {u | ¬StubGood p ℓ w (fun v => Φ (u.1, v)) u} (stubLaw p)

/-- a holomorphic logarithm of a function without zeros on a disc -/
theorem exists_log_disc {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) (hg : DifferentiableOn ℂ g (Metric.ball c r))
    (h0 : ∀ z ∈ Metric.ball c r, g z ≠ 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball c r) ∧ ∀ z ∈ Metric.ball c r, Complex.exp (F z) = g z := by
  have hφ : DifferentiableOn ℂ (fun w => deriv g w / g w) (Metric.ball c r) :=
    (hg.deriv Metric.isOpen_ball).div hg h0
  have hc : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  obtain ⟨F, hF0, hF⟩ := hφ.isExactOn_ball.with_val_at c (Complex.log (g c))
  have hk : ∀ w ∈ Metric.ball c r, HasDerivAt (fun w => g w * Complex.exp (-F w)) 0 w := by
    intro w hw
    have h1 : HasDerivAt g (deriv g w) w := (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    refine (h1.mul ((hF w hw).neg.cexp)).congr_deriv ?_
    have := h0 w hw
    simp only [Pi.neg_apply]
    field_simp
    ring
  refine ⟨F, fun z hz => (hF z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  have hconst : g z * Complex.exp (-F z) = g c * Complex.exp (-F c) :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
      (fun w hw => (hk w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hk w hw).deriv) hz hc
  rw [hF0, Complex.exp_neg (Complex.log (g c)), Complex.exp_log (h0 c hc), mul_inv_cancel₀ (h0 c hc),
    Complex.exp_neg] at hconst
  exact ((mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 hconst).symm

/-- around every point of the punctured disk there is a piece -/
theorem exists_piece {f : ℂ → ℂ} (hz : RecConf f) {y : ℂ} (hy : y ∈ D \ {0}) :
    ∃ P : Piece, P.Ok f ∧ y ∈ P.B := by
  have hD0 : IsOpen (D \ {0}) := (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).sdiff isClosed_singleton
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hD0 y hy
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show y.re - e / 8 < y.re + e / 8 by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y.im - e / 8 < y.im + e / 8 by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show e / 4 < e / 2 by linarith)
  set c0 : ℂ := (p : ℂ) + (q : ℂ) * Complex.I with hc0
  have hyc : dist y c0 ≤ e / 4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : |(y - c0).re| ≤ e / 8 := by rw [abs_le]; simp [hc0]; constructor <;> linarith
    have e2 : |(y - c0).im| ≤ e / 8 := by rw [abs_le]; simp [hc0]; constructor <;> linarith
    linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have hsub : Metric.closedBall c0 r ⊆ D \ {0} := by
    intro v hv
    refine hball ?_
    rw [Metric.mem_closedBall] at hv
    rw [Metric.mem_ball]
    calc dist v y ≤ dist v c0 + dist c0 y := dist_triangle _ _ _
      _ < e := by rw [dist_comm c0 y]; linarith
  have hbs : Metric.ball c0 r ⊆ D \ {0} := Metric.ball_subset_closedBall.trans hsub
  obtain ⟨M, hM⟩ := (isCompact_closedBall c0 (r : ℝ)).exists_bound_of_continuousOn
    (hz.1.continuousOn.mono hsub)
  obtain ⟨R, hR⟩ := exists_nat_gt (max M 0)
  have hR0 : (0 : ℝ) < R := (le_max_right _ _).trans_lt hR
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  set G : ℂ → ℂ := fun u => f u / (R : ℂ) with hG
  have hGd : DifferentiableOn ℂ G (Metric.ball c0 r) := (hz.1.mono hbs).div_const _
  have hG0 : ∀ u ∈ Metric.ball c0 (r : ℝ), G u ≠ 0 := fun u hu => div_ne_zero (hz.2.2 u (hbs hu)) hRc
  have hGi : InjOn G (Metric.ball c0 r) := fun a ha b hb hab =>
    hz.2.1 (hbs ha) (hbs hb) ((div_left_inj' hRc).1 hab)
  have hGd0 : ∀ u ∈ Metric.ball c0 (r : ℝ), deriv G u ≠ 0 := fun u hu =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn Metric.isOpen_ball hGd hGi hu
  obtain ⟨ℓ1, h1d, h1e⟩ := exists_log_disc hr0 (g := fun u => u / G u)
    (differentiableOn_id.div hGd hG0) (fun u hu => div_ne_zero (hbs hu).2 (hG0 u hu))
  obtain ⟨ℓ2, h2d, h2e⟩ := exists_log_disc hr0 (g := deriv G) (hGd.deriv Metric.isOpen_ball) hGd0
  refine ⟨⟨R, c0, r, ℓ1, fun u => -ℓ2 u⟩, ⟨by exact_mod_cast hR0, ⟨p, q, by simp [hc0]⟩, hsub,
    fun u hu => ((hM u hu).trans (le_max_left _ _)).trans_lt hR, h1d, h2d.neg, h1e, fun u hu => ?_⟩, ?_⟩
  · rw [neg_neg]; exact (h2e u hu).symm
  · show y ∈ Metric.ball c0 (r : ℝ)
    rw [Metric.mem_ball]
    linarith

/-- the base points are dense in the punctured disk -/
theorem diskPts_dense {f : ℂ → ℂ} (hz : RecConf f) {w : ℕ → ℂ} (hw : DenseRange w) :
    D \ {0} ⊆ closure (range (diskPts f w) ∩ (D \ {0})) := by
  intro y hy
  have hD0 : IsOpen (D \ {0}) := (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).sdiff isClosed_singleton
  rw [mem_closure_iff]
  intro O hO hyO
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 (hO.inter hD0) y ⟨hyO, hy⟩
  have hbs : Metric.ball y e ⊆ D \ {0} := hball.trans inter_subset_right
  have han : AnalyticOnNhd ℂ (f) (Metric.ball y e) :=
    (hz.1.mono hbs).analyticOnNhd Metric.isOpen_ball
  have hopen : IsOpen (f '' Metric.ball y e) := by
    rcases han.is_constant_or_isOpen (convex_ball y e).isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have h1 : y + ((e / 2 : ℝ) : ℂ) ∈ Metric.ball y e := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      have h2 := hz.2.1 (hbs h1) (hbs (Metric.mem_ball_self he))
        ((hc _ h1).trans (hc _ (Metric.mem_ball_self he)).symm)
      have h3 : ((e / 2 : ℝ) : ℂ) = 0 := add_left_cancel (h2.trans (add_zero y).symm)
      have h4 : e / 2 = 0 := by exact_mod_cast h3
      linarith
    · exact h _ Subset.rfl Metric.isOpen_ball
  obtain ⟨n, hn⟩ := hw.exists_mem_open hopen ⟨_, y, Metric.mem_ball_self he, rfl⟩
  obtain ⟨v, hv, hvw⟩ := hn
  have hmem : w n ∈ f '' (D \ {0}) := ⟨v, hbs hv, hvw⟩
  have hinv : diskPts f w n = v := by
    unfold diskPts
    rw [if_pos hmem, ← hvw]
    exact hz.2.1.leftInvOn_invFunOn (hbs hv)
  exact ⟨v, (hball hv).1, ⟨n, hinv⟩, hbs hv⟩

/-- **(d)** the clause of the disk line at a time, from the clause of the plane path on a piece -/
theorem followedAt_of_piece {k s : ℝ} {W : Angle} (hA : IGBlueprint.Lib.N23_1Fin.AllGen W) {t : ℝ≥0} (ht : 0 < t)
    {f : ℂ → ℂ} (hz : RecConf f) {P : Piece} (hP : P.Ok f) (hy : radialTip W t ∈ P.B) (w : ℕ → ℂ)
    {r : Radial} (hr : r.W = W) {φ φ' : DiskField} (hrel : P.Rel f k s φ φ')
    (hch : ChartsIn k s (P.G f) (fun v => -(P.ℓ2 v).im) (diskPts f w) P.B φ')
    (hal : ClauseAlong k s (P.G f '' P.B) (P.pts f w) (P.path f r) (P.angle r) φ' t) :
    Clause k s (D \ {0}) (diskPts f w) W φ t := by
  subst hr
  obtain ⟨hR, -, hsub, hbd, h1d, h2d, h1e, h2e⟩ := hP
  have hBD : P.B ⊆ D \ {0} := Metric.ball_subset_closedBall.trans hsub
  have hBo : IsOpen P.B := Metric.isOpen_ball
  have hRr : (0 : ℝ) < P.R := by exact_mod_cast hR
  have hRc : (P.R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hGd : DifferentiableOn ℂ (P.G f) P.B := (hz.1.mono hBD).div_const _
  have hGi : InjOn (P.G f) P.B := fun a ha b hb hab => hz.2.1 (hBD ha) (hBD hb) ((div_left_inj' hRc).1 hab)
  set V : Set ℂ := P.G f '' P.B with hV
  set F : ℂ → ℂ := Function.invFunOn (P.G f) P.B with hF
  have hFG : ∀ u ∈ P.B, F (P.G f u) = u := fun u hu => hGi.leftInvOn_invFunOn hu
  have hGF : ∀ v ∈ V, P.G f (F v) = v := fun v hv => Function.invFunOn_eq hv
  have hVo : IsOpen V := by
    have han : AnalyticOnNhd ℂ (P.G f) P.B := hGd.analyticOnNhd hBo
    rcases han.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have he : (0 : ℝ) < P.r0 := Metric.nonempty_ball.1 ⟨_, hy⟩
      have h1 : P.c0 + (((P.r0 : ℝ) / 2 : ℝ) : ℂ) ∈ P.B := by
        show _ ∈ Metric.ball P.c0 (P.r0 : ℝ)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      have h0 : P.c0 ∈ P.B := Metric.mem_ball_self he
      have h2 := hGi h1 h0 ((hc _ h1).trans (hc _ h0).symm)
      have h3 : (((P.r0 : ℝ) / 2 : ℝ) : ℂ) = 0 := add_left_cancel (h2.trans (add_zero P.c0).symm)
      have h4 : (P.r0 : ℝ) / 2 = 0 := by exact_mod_cast h3
      linarith
    · exact h _ Subset.rfl hBo
  have hVD : V ⊆ D := by
    rintro _ ⟨u, hu, rfl⟩
    rw [D, Metric.mem_ball, dist_zero_right]
    show ‖f u / (P.R : ℂ)‖ < 1
    rw [norm_div, Complex.norm_natCast, div_lt_one hRr]
    exact hbd u (Metric.ball_subset_closedBall hu)
  have hV0 : (0 : ℂ) ∉ V := by
    rintro ⟨u, hu, h0⟩
    exact div_ne_zero (hz.2.2 u (hBD hu)) hRc h0
  have hFd : ContinuousOn F V := by
    rw [continuousOn_open_iff hVo]
    intro O hO
    have e : V ∩ F ⁻¹' O = P.G f '' (O ∩ P.B) := by
      ext v
      constructor
      · rintro ⟨hv, hvO⟩
        obtain ⟨u, hu, rfl⟩ := hv
        rw [mem_preimage, hFG u hu] at hvO
        exact ⟨u, ⟨hvO, hu⟩, rfl⟩
      · rintro ⟨u, ⟨huO, hu⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, by rw [mem_preimage, hFG u hu]; exact huO⟩
    rw [e]
    have han : AnalyticOnNhd ℂ (P.G f) P.B := hGd.analyticOnNhd hBo
    rcases han.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨c, hc⟩ | h
    · rcases (O ∩ P.B).eq_empty_or_nonempty with h0 | ⟨u, hu⟩
      · rw [h0, image_empty]; exact isOpen_empty
      · have e2 : V = {c} := by
          apply Subset.antisymm
          · rintro _ ⟨v, hv, rfl⟩; exact hc v hv
          · rintro _ rfl; exact ⟨u, hu.2, hc u hu.2⟩
        have e3 : P.G f '' (O ∩ P.B) = V := by
          rw [e2]
          apply Subset.antisymm
          · rintro _ ⟨v, hv, rfl⟩; exact hc v hv.2
          · rintro _ rfl; exact ⟨u, hu, hc u hu.2⟩
        rw [e3]; exact hVo
    · exact h _ inter_subset_right (hO.inter hBo)
  have htipc : Continuous (radialTip r.W) := by
    have h0 : IGBlueprint.Lib.RadSew.shiftW r.W 0 = r.W := funext fun u => by simp [IGBlueprint.Lib.RadSew.shiftW]
    have := hA.tip 0
    rwa [h0] at this
  have htip : ∀ᶠ t' in 𝓝 t, ContinuousAt (P.path f r) t' ∧
      P.path f r t' = (‖P.path f r t'‖ : ℂ) * Complex.exp ((P.angle r t' : ℂ) * Complex.I) ∧
      radialTip r.W (0 + t') = F (P.path f r t') ∧
      (IGBlueprint.Lib.N23_1.radialCoverTip r.W (0 + t')).re = P.angle r t' + (P.ℓ1 (radialTip r.W (0 + t'))).im := by
    have hev : ∀ᶠ t' in 𝓝 t, radialTip r.W t' ∈ P.B := htipc.continuousAt.preimage_mem_nhds (hBo.mem_nhds hy)
    filter_upwards [hev] with t' ht'
    rw [zero_add]
    refine ⟨?_, ?_, (hFG _ ht').symm, by unfold Piece.angle; ring⟩
    · exact (hGd.continuousOn.continuousAt (hBo.mem_nhds ht')).comp htipc.continuousAt
    · set u : ℂ := radialTip r.W t' with hu
      set c : ℂ := IGBlueprint.Lib.N23_1.radialCoverTip r.W t' with hc
      have h1 : Complex.exp (Complex.I * c) = u := IGBlueprint.Lib.N23_1.radialCoverTip_exp
        hA.cont (hA.gen0 t')
      have hu0 : u ≠ 0 := (hBD ht').2
      have hg0 : P.G f u ≠ 0 := div_ne_zero (hz.2.2 u (hBD ht')) hRc
      have h2 : P.G f u = u * Complex.exp (-(P.ℓ1 u)) := by
        rw [Complex.exp_neg, h1e u ht', inv_div, mul_div_cancel₀ _ hu0]
      have h3 : u * Complex.exp (-(P.ℓ1 u)) =
          (Real.exp (-c.im - (P.ℓ1 u).re) : ℂ) * Complex.exp (((c.re - (P.ℓ1 u).im : ℝ) : ℂ) * Complex.I) := by
        rw [← h1, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        apply Complex.ext <;> simp <;> ring
      have h4 : P.path f r t' = (Real.exp (-c.im - (P.ℓ1 u).re) : ℂ) *
          Complex.exp ((P.angle r t' : ℂ) * Complex.I) := by
        unfold Piece.path Piece.angle
        rw [← hu, ← hc, h2, h3]
      have h5 : ‖P.path f r t'‖ = Real.exp (-c.im - (P.ℓ1 u).re) := by
        rw [h4, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [h5]
      exact h4
  have h := clause_of_chart (k := k) (s := s) (W := r.W) hA (τ := 0) (s' := t) (t := t) (zero_add t) ht (Ω := P.B) hBo
    (fun u hu => hBD hu) hy (diskPts f w) (U := P.B) (V := V) hBo (fun u hu => (hBD hu).1) hVo hVD hV0
    (G := P.G f) (F := F) (mapsTo_image _ _) hFG hGF hGd hFd (ℓ1 := P.ℓ1) (ℓ2 := P.ℓ2) h1d.continuousOn h2d.continuousOn
    h1e h2e (γ := P.path f r) (θ' := P.angle r) hy rfl htip φ φ' hrel hch
    (by rw [inter_self]; exact hal)
  intro N hN e he
  obtain ⟨n, c, δ, η, ε, β, a, b, h0, h1, h2, h3, h4⟩ := h N hN e he
  exact ⟨n, c, δ, η, ε, β, a, b, h0, h1, h2, h3.trans (inter_subset_inter_right _ hBD), h4⟩

/-- the chart of the record of a canonical ray is conformal and avoids `0` -/
theorem recConf_record (ρ : ℝ) {a : PlaneRay} (h : a.canonical) : RecConf (recChart (a.record ρ 1)) := by
  have htr : recTrace (a.record ρ 1) = a.trace 1 := by
    show insert (0 : ℂ) ((fun s => a.η (min s 1)) '' Iic 1) = insert 0 (a.η '' Iic 1)
    congr 1
    exact image_congr fun s hs => by rw [min_eq_left (mem_Iic.1 hs)]
  have hf : recChart (a.record ρ 1) = (D \ {0}).indicator (localCoord (a.inv 1)) := by
    unfold recChart
    rw [htr]
    rfl
  have hrd : reciprocalDisk (a.trace 1) 1 (a.inv 1) := (((h.2 1).1.2.2.2 1 le_rfl).2.1).1
  obtain ⟨⟨⟨-, -, hbij, -, hdiff⟩, -⟩, hpole, -⟩ := hrd
  set f : SphereMap := a.inv 1 with hfd
  have hdisc : ∀ u ∈ D, pt u ∈ disc := fun u hu => ⟨u, hu, rfl⟩
  have h0D : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  have hne : ∀ u ∈ D \ {0}, f (pt u) ≠ pole := fun u hu h0 =>
    hu.2 (OnePoint.coe_injective (hbij.injOn (hdisc u hu.1) (hdisc 0 h0D) (h0.trans hpole.symm)))
  have hval : ∀ u ∈ D \ {0}, f (pt u) = pt (localCoord f u) := by
    intro u hu
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 (hne u hu)
    have : localCoord f u = v := by
      show value (f (pt u)) = v
      rw [← hv]
      rfl
    rw [this]
    exact hv.symm
  suffices H : RecConf (localCoord f) by
    have he : ∀ u ∈ D \ {0}, recChart (a.record ρ 1) u = localCoord f u := fun u hu => by
      rw [hf, indicator_of_mem hu]
    exact ⟨H.1.congr he, H.2.1.congr fun u hu => (he u hu).symm, fun u hu => (he u hu).symm ▸ H.2.2 u hu⟩
  unfold RecConf
  refine ⟨fun u hu => (hdiff u (hdisc u hu.1) (hne u hu)).differentiableWithinAt, fun u hu v hv huv => ?_,
    fun u hu h0 => ?_⟩
  · have h1 : f (pt u) = f (pt v) := by rw [hval u hu, hval v hv, huv]
    exact OnePoint.coe_injective (hbij.injOn (hdisc u hu.1) (hdisc v hv.1) h1)
  · have h1 : f (pt u) ∈ unboundedComp (a.trace 1) := hbij.mapsTo (hdisc u hu.1)
    refine connectedComponentIn_subset _ _ h1 ⟨0, mem_insert _ _, ?_⟩
    rw [hval u hu, h0]

/-- **The root of `StubEvent`.** -/
theorem stubEvent_of_parts (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : LiftRead p L ℓ)
    (hconf : ∀ᵐ x ∂entrance (planeSeed p), RecConf (recChart (x.1.record p.ρ 1)))
    (w : ℕ → ℂ) (hw : DenseRange w)
    (ha1 : StubRel p ℓ) (ha : StubCharts p L ℓ w) (hb : StubAlong p ℓ w) (Φ : PlaneRecord × ℂ → ℂ) (hΦ : ChartVersion p Φ)
    (hc : StubGoodNull p ℓ w Φ) : StubEvent p L := by
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  have hcan : ∀ᵐ x ∂entrance (planeSeed p), x.1.canonical := (Classical.epsilon_spec (n21_2 _ hgood).2).2.2.1
  refine ⟨{u | ¬StubGood p ℓ w (fun v => Φ (u.1, v)) u}, hc, ?_, ?_⟩
  · filter_upwards [hconf, ha1, hb, hΦ.2] with x h1 h2 h3 h4
    refine not_not.2 ?_
    show StubGood p ℓ w (fun v => Φ (x.1.record p.ρ 1, v)) _
    rw [h4]
    refine ⟨h1, fun t ht htip => ?_⟩
    obtain ⟨P, hP, hy⟩ := exists_piece h1 htip
    obtain ⟨φ', hrel⟩ := h2 P hP
    exact ⟨P, hP, hy, φ', hrel, h3 P hP φ' hrel t ht hy⟩
  · filter_upwards [hcan, hconf, hΦ.2, ha] with x hx h1 h4 h5
    refine ⟨diskPts (recChart (x.1.record p.ρ 1)) w, diskPts_dense h1 hw, ?_⟩
    have hleg : (stubWord p x.1).legal :=
      IGBlueprint.StubKit.legal_of_record (neg_two_lt_rho hp)
        (IGBlueprint.Lib.N20_0.record_legalPlaneRecord (fun T => (hx.2 T).1) p.ρ 1)
    have hgen : ∀ᵐ y ∂L (stubWord p x.1), IGBlueprint.Lib.N23_1Fin.AllGen y.1.W := by
      have hq : 0 < p.q := hp.1.1
      have h1 := (hL.2 _ hleg.1).1.1
      obtain ⟨ε, hε, hcl⟩ := IGBlueprint.Lib.N35_2Fin.exists_cls hleg
      have h2 : ∀ᵐ q ∂radial p.q (0 / Real.sqrt p.q) (stubWord p x.1), IGBlueprint.Lib.N23_1Fin.AllGen q.W := by
        filter_upwards [IGBlueprint.Lib.N24_2Fin.ae_rg (μ := 0 / Real.sqrt p.q) hq hε hcl,
          IGBlueprint.Lib.N21_1Pair.ae_radialValidityEvent (μ := 0 / Real.sqrt p.q) hq hleg.1] with q a b
        exact IGBlueprint.Lib.N40_2Cor.allGen_of_event a.good.life ⟨a.good.contW, a.good.contV⟩ b
      rw [← h1] at h2
      exact ae_of_ae_map measurable_fst.aemeasurable h2
    refine (hgen.and ((hℓ.2 _ hleg).and h5)).mono fun y hy hbad => ?_
    obtain ⟨hA, hlift, hch2⟩ := hy
    have hg : StubGood p ℓ w (fun v => Φ (x.1.record p.ρ 1, v))
        (x.1.record p.ρ 1, diskReduction (planeSeed p).r y) := not_not.1 hbad
    rw [h4] at hg
    refine diskFollowed_congr p _ _ _ hlift ?_
    intro t ht htip
    obtain ⟨P, hP, hyB, φ', hrel, hal⟩ := hg.2 t ht htip
    have hch := hch2 P hP φ' hrel
    exact followedAt_of_piece hA ht h1 hP hyB w rfl hrel hch hal

/-- **the measurable chart** -/
theorem stub_chartMeas (p : PairParameters) (hp : p.good) : ∃ Φ : PlaneRecord × ℂ → ℂ, ChartVersion p Φ := by
  obtain ⟨Φ, hΦm, hΦ⟩ := IGBlueprint.Lib.N79_1RecChart.exists_measurable_recChart
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  have hcan : ∀ᵐ x ∂entrance (planeSeed p), x.1.canonical := (Classical.epsilon_spec (n21_2 _ hgood).2).2.2.1
  refine ⟨Φ, hΦm, hcan.mono fun x hx => ?_⟩
  have htr : recTrace (x.1.record p.ρ 1) = x.1.trace 1 := by
    show insert (0 : ℂ) ((fun s => x.1.η (min s 1)) '' Iic 1) = insert 0 (x.1.η '' Iic 1)
    congr 1
    exact image_congr fun s hs => by rw [min_eq_left (mem_Iic.1 hs)]
  rw [hΦ p.ρ x.1 hx]
  unfold recChart
  rw [htr]
  rfl

/-- **piece (a1)** -/
theorem stub_rel (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : LiftRead p L ℓ) :
    StubRel p ℓ := by
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  have hcan : ∀ᵐ x ∂entrance (planeSeed p), x.1.canonical := (Classical.epsilon_spec (n21_2 _ hgood).2).2.2.1
  refine hcan.mono fun x hx P hP => ?_
  have hconf := recConf_record p.ρ hx
  obtain ⟨hR, -, hcl, hbd, h1, h2, e1, e2⟩ := hP
  exact IGBlueprint.Lib.N79_1DiskCharts.exists_rel_piece hconf.1 hconf.2.1 hconf.2.2 (chi p.q)
    ((x.1.record p.ρ 1).2.2.strength p.q) hR hcl hbd h1 h2 e1 e2 _

/-- **piece (a2)** -/
theorem stub_charts (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (hpg : PlaneGraph (.flow p.q 0 0))
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : LiftRead p L ℓ) :
    StubCharts p L ℓ (TopologicalSpace.denseSeq ℂ) := by
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  have hcan : ∀ᵐ x ∂entrance (planeSeed p), x.1.canonical := (Classical.epsilon_spec (n21_2 _ hgood).2).2.2.1
  have hflow : flowing p.q := hp.1
  refine hcan.mono fun x hx => ?_
  have hconf := recConf_record p.ρ hx
  have hleg : (stubWord p x.1).legal :=
    IGBlueprint.StubKit.legal_of_record (neg_two_lt_rho hp)
      (IGBlueprint.Lib.N20_0.record_legalPlaneRecord (fun T => (hx.2 T).1) p.ρ 1)
  have hsnd : (L (stubWord p x.1)).map Prod.snd = gffLaw dWin ((stubWord p x.1).harmonic p.q (refC p)) :=
    (hL.2 _ hleg.1).1.2
  have H := IGBlueprint.Lib.N79_1DiskCharts.ae_chartsIn_piece hflow hpg
    ((x.1.record p.ρ 1).2.2.strength p.q) hconf.1 hconf.2.1 hconf.2.2
    (diskPts (recChart (x.1.record p.ρ 1)) (TopologicalSpace.denseSeq ℂ))
    (M := (stubWord p x.1).harmonic p.q (refC p))
    (by rw [show points dWin = D from (show IsOpen D from Metric.isOpen_ball).interior_eq]
        exact IGBlueprint.Lib.N21_1.harmonic_harmonic (stubWord p x.1) p.q (refC p))
  rw [← hsnd] at H
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable H, hℓ.2 _ hleg] with y hy hlift P hP φ' hrel
  obtain ⟨hR, hc0, hcl, hbd, h1, h2, e1, e2⟩ := hP
  refine hy P.R P.c0 P.r0 P.ℓ1 P.ℓ2 hR hc0 hcl hbd h1 h2 e1 e2 φ' fun c η hc => ?_
  refine Eq.trans ?_ (hrel c η hc)
  have hVP : win (Metric.ball c η) ≤ punctured := fun w hw => by
    have h3 : w ∈ Metric.ball c η := by
      have e : points (win (Metric.ball c η)) = Metric.ball c η := Metric.isOpen_ball.interior_eq
      rwa [← e]
    have h4 : w ∈ D \ {0} := hcl (Metric.ball_subset_closedBall (hc h3))
    have e : points punctured = D \ {0} :=
      (IsOpen.sdiff (show IsOpen D from Metric.isOpen_ball) isClosed_singleton).interior_eq
    show w ∈ points punctured
    rw [e]; exact h4
  have hPd : punctured ≤ dWin := fun w hw => by
    have e : points punctured = D \ {0} :=
      (IsOpen.sdiff (show IsOpen D from Metric.isOpen_ball) isClosed_singleton).interior_eq
    have e' : points dWin = D := (show IsOpen D from Metric.isOpen_ball).interior_eq
    have h3 : w ∈ D \ {0} := by rwa [← e]
    show w ∈ points dWin
    rw [e']; exact h3.1
  rw [← IGBlueprint.Lib.N21_2.restrictField_trans hVP hPd, ← IGBlueprint.Lib.N21_2.restrictField_trans hVP hPd]
  exact congrArg (restrictField (win (Metric.ball c η))) hlift.symm


end StubChart

end IGBlueprint.QLines
