import IGBlueprint.Lib.N79_1StubDefs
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
import IGBlueprint.Lib.N79_1ProjNull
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

/-!
# The stub event of node 79.1

The coupling started by a stub of the plane line follows the rays: the root of `StubFollowed` over named parts, and
the parts of `StubEvent` read from the chart of the outside of the past.
-/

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



/-- the ray of the disk field from `z` up to its first exit from `V`: the function of `RayVersion`, angle `0` -/
def diskRay (p : PairParameters) (s β : ℝ) (V O U : Window) (z : ℂ) (φ : DiskField) : Curve :=
  (Classical.epsilon (AnnularCut.RayVersion p V O U z)
    (moveField (around O z) z 0 (diskAngular s β O φ))).map (translate z)

/-- near each of its points in `Ω` the radial path runs, for an arbitrarily short time, along a ray of the disk
field from a point of the family `Z` -/
def DiskFollowed (p : PairParameters) (s : ℝ) (Ω : Set ℂ) (Z : ℕ → ℂ) (r : Radial) (φ : DiskField) : Prop :=
  ∀ t : ℝ≥0, 0 < t → radialTip r.W t ∈ Ω → ∀ N ∈ 𝓝 (radialTip r.W t), ∀ e : ℝ, 0 < e →
    ∃ (n : ℕ) (c : ℂ) (δ η ε β : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ 0 < a ∧ a < t ∧ (t : ℝ) < b ∧ t - e < a ∧ b < t + e ∧
      |(β : ℝ) - (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re| < e ∧
      (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
      (Curve.ofFun fun u => pt (radialTip r.W (a + (b - a) * u).toNNReal)).subarc
        (diskRay p s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Z n) φ)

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

/-! ## Piece (c): the failures of `StubGood` are null measurable -/

noncomputable section Proof_GoodNullRoot

/-! Root of piece (c) of `StubEvent`: the failures of `StubGood`, with the chart read measurably, are null measurable. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical


namespace IGBlueprint.QLines.GoodNull

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N20_0 (PlaneRecord)
open IGBlueprint.Lib.N79_1ChartClause IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1RadialRay

/-- the countable code of a piece: scale, centre, radius and the two sheets of the logarithms -/
abbrev Code := ℕ × (ℚ × ℚ) × ℚ × ℤ × ℤ
abbrev Code.R (j : Code) : ℕ := j.1
def Code.c0 (j : Code) : ℂ := (j.2.1.1 : ℂ) + (j.2.1.2 : ℂ) * Complex.I
abbrev Code.r0 (j : Code) : ℚ := j.2.2.1
def Code.B (j : Code) : Set ℂ := Metric.ball j.c0 j.r0

/-- the piece has this code -/
def Has (f : ℂ → ℂ) (j : Code) (P : Piece) : Prop :=
  P.Ok f ∧ P.R = j.R ∧ P.c0 = j.c0 ∧ P.r0 = j.r0 ∧
    P.ℓ1 j.c0 = Complex.log (j.c0 / P.G f j.c0) + (j.2.2.2.1 : ℂ) * (2 * π * Complex.I) ∧
    P.ℓ2 j.c0 = -Complex.log (deriv (P.G f) j.c0) + (j.2.2.2.2 : ℂ) * (2 * π * Complex.I)

/-- index of a base point, rational centre, three radii and angle of a ray -/
abbrev Kappa := ℕ × (ℚ × ℚ) × ℚ × ℚ × ℚ × ℚ
def Kappa.c (κ : Kappa) : ℂ := (κ.2.1.1 : ℂ) + (κ.2.1.2 : ℂ) * Complex.I
abbrev Kappa.ε (κ : Kappa) : ℚ := κ.2.2.2.2.1

variable (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (w : ℕ → ℂ)
  (Φ : PlaneRecord × ℂ → ℂ)

abbrev Pt (p : PairParameters) := PlaneRecord × (Radial × ModField punctured (planeSeed p).r)

/-- the chart read from the point -/
def chart (u : Pt p) : ℂ → ℂ := fun v => Φ (u.1, v)

def str (u : Pt p) : ℝ := u.1.2.2.strength p.q

def PRel (u : Pt p) (P : Piece) (φ' : DiskField) : Prop :=
  P.Rel (chart p Φ u) p.q (str p u) (stubField p ℓ u.1 u.2.2) φ'

def okBit (j : Code) (u : Pt p) : Prop := ∃ P, Has (chart p Φ u) j P

def relBit (j : Code) (u : Pt p) : Prop := ∃ P, Has (chart p Φ u) j P ∧ ∃ φ', PRel p ℓ Φ u P φ'

/-- the clause of `ClauseAlong` for one index, with its two times between the rationals `a'` and `b'` -/
def Inner (u : Pt p) (P : Piece) (φ' : DiskField) (e : ℚ) (κ : Kappa) (a' b' : ℚ) (a b : ℝ) : Prop :=
  let n := κ.1
  let c := κ.c
  let δ := κ.2.2.1
  let η := κ.2.2.2.1
  let ε := κ.ε
  let β := κ.2.2.2.2.2
  let f := chart p Φ u
  δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ P.G f '' P.B ∧ P.pts f w n ∈ Metric.ball c δ ∧ 0 < a ∧ a < a' ∧ (b' : ℝ) < b ∧
    b - a < e ∧ radialTip u.2.1.W a.toNNReal ∈ P.B ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, radialTip u.2.1.W (a + (b - a) * σ).toNNReal ∈ P.B) ∧ |(β : ℝ) - P.angle u.2.1 a.toNNReal| < e ∧
    (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
    (Curve.ofFun fun s => pt (P.path f u.2.1 (a + (b - a) * s).toNNReal)).subarc
      (ray p.q (str p u) β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (P.pts f w n) φ')

def exBit (i : Code × ℚ × Kappa × ℚ × ℚ) (u : Pt p) : Prop :=
  ∃ P, Has (chart p Φ u) i.1 P ∧ ∃ φ' : DiskField, PRel p ℓ Φ u P φ' ∧ ∃ a b : ℝ,
    Inner p w Φ u P φ' i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 a b

/-- the countable form of the failure, at a time `t`, with the bits `o`, `r`, `E` -/
def FailAt (o r : Code → Prop) (E : Code × ℚ × Kappa × ℚ × ℚ → Prop) (z : PlaneRecord) (tip : ℂ) (t : ℝ≥0) : Prop :=
  0 < t ∧ tip ∈ D \ {0} ∧ ∀ j : Code, ¬(tip ∈ j.B ∧ o j ∧ r j ∧ ∀ e : ℚ, 0 < e → ∃ (κ : Kappa) (a' b' : ℚ),
    E (j, e, κ, a', b') ∧ (a' : ℝ) < t ∧ (t : ℝ) < b' ∧ ‖κ.c - Φ (z, tip) / (j.R : ℂ)‖ + κ.ε < e)

/-! ### The parts -/

/-- **(tip)** measurable versions of the tip and of its argument, and continuity of the tip, almost everywhere -/
def TipPart : Prop :=
  ∃ (T : Radial × ℝ≥0 → ℂ) (A : Radial × ℝ≥0 → ℝ), Measurable T ∧ Measurable A ∧
    ∀ᵐ u ∂stubLaw p, Continuous (fun t => radialTip u.2.1.W t) ∧
      ∀ t, T (u.2.1, t) = radialTip u.2.1.W t ∧ A (u.2.1, t) = (IGBlueprint.Lib.N23_1.radialCoverTip u.2.1.W t).re

/-- **(conf)** the chart read measurably is conformal, almost everywhere -/
def ConfPart : Prop := ∀ᵐ u ∂stubLaw p, RecConf (chart p Φ u)

/-- **(form)** the countable form, at a point with a conformal chart and a continuous tip -/
def FormPart : Prop :=
  ∀ u : Pt p, RecConf (chart p Φ u) → Continuous (fun t => radialTip u.2.1.W t) →
    (¬StubGood p ℓ w (chart p Φ u) u ↔ ∃ t : ℝ≥0, FailAt Φ (fun j => okBit p Φ j u) (fun j => relBit p ℓ Φ j u)
      (fun i => exBit p ℓ w Φ i u) u.1 (radialTip u.2.1.W t) t)

/-- **(ok)**, **(rel)**, **(ex)** the bits are null measurable -/
def OkPart : Prop := ∀ j, NullMeasurableSet {u | okBit p Φ j u} (stubLaw p)
def RelPart : Prop := ∀ j, NullMeasurableSet {u | relBit p ℓ Φ j u} (stubLaw p)
def ExPart : Prop := ∀ i, NullMeasurableSet {u | exBit p ℓ w Φ i u} (stubLaw p)

/-! ### Assembly -/

abbrev Idx := Code ⊕ Code ⊕ (Code × ℚ × Kappa × ℚ × ℚ)

theorem goodNull_of_parts [IsFiniteMeasure (stubLaw p)] (hΦ : Measurable Φ) (htip : TipPart p)
    (hconf : ConfPart p Φ) (hform : FormPart p ℓ w Φ) (hok : OkPart p Φ) (hrel : RelPart p ℓ Φ)
    (hex : ExPart p ℓ w Φ) : StubGoodNull p ℓ w Φ := by
  obtain ⟨T, A, hT, hA, htip⟩ := htip
  set bit : Idx → Set (Pt p) := Sum.elim (fun j => {u | okBit p Φ j u})
    (Sum.elim (fun j => {u | relBit p ℓ Φ j u}) (fun i => {u | exBit p ℓ w Φ i u})) with hbit
  have hbm : ∀ i, NullMeasurableSet (bit i) (stubLaw p) := by
    rintro (j | j | i)
    · exact hok j
    · exact hrel j
    · exact hex i
  set R : Set (((Idx → Bool) × Pt p) × ℝ≥0) := {x | FailAt Φ (fun j => x.1.1 (.inl j) = true)
    (fun j => x.1.1 (.inr (.inl j)) = true) (fun i => x.1.1 (.inr (.inr i)) = true) x.1.2.1 (T (x.1.2.2.1, x.2)) x.2}
    with hR
  have hRm : MeasurableSet R := by
    have hz : Measurable fun x : ((Idx → Bool) × Pt p) × ℝ≥0 => x.1.2.1 := measurable_fst.snd.fst
    have htm : Measurable fun x : ((Idx → Bool) × Pt p) × ℝ≥0 => T (x.1.2.2.1, x.2) :=
      hT.comp (measurable_fst.snd.snd.fst.prodMk measurable_snd)
    have hb : ∀ i : Idx, MeasurableSet {x : ((Idx → Bool) × Pt p) × ℝ≥0 | x.1.1 i = true} := fun i =>
      measurableSet_eq_fun (f := fun x : ((Idx → Bool) × Pt p) × ℝ≥0 => x.1.1 i) (g := fun _ => true)
        ((measurable_pi_apply i).comp measurable_fst.fst) measurable_const
    have ht : Measurable fun x : ((Idx → Bool) × Pt p) × ℝ≥0 => (x.2 : ℝ) := measurable_snd.coe_nnreal_real
    have hD : MeasurableSet (D \ {0}) := (Metric.isOpen_ball.measurableSet).diff (measurableSet_singleton 0)
    have hval : Measurable fun x : ((Idx → Bool) × Pt p) × ℝ≥0 => Φ (x.1.2.1, T (x.1.2.2.1, x.2)) :=
      hΦ.comp (hz.prodMk htm)
    refine MeasurableSet.inter (measurableSet_lt measurable_const ht)
      (MeasurableSet.inter (htm hD) ?_)
    refine measurableSet_setOf.2 (Measurable.forall fun j => Measurable.not ?_)
    refine (measurableSet_setOf.1 (htm Metric.isOpen_ball.measurableSet)).and
      ((measurableSet_setOf.1 (hb _)).and ((measurableSet_setOf.1 (hb _)).and ?_))
    refine Measurable.forall fun e => Measurable.imp measurable_const (Measurable.exists fun κ =>
      Measurable.exists fun a' => Measurable.exists fun b' => ?_)
    refine (measurableSet_setOf.1 (hb _)).and ((measurableSet_setOf.1 (measurableSet_lt measurable_const ht)).and
      ((measurableSet_setOf.1 (measurableSet_lt ht measurable_const)).and (measurableSet_setOf.1 ?_)))
    exact measurableSet_lt (((measurable_const.sub (hval.div_const _)).norm).add measurable_const) measurable_const
  have h := IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_bits (stubLaw p) bit hbm hRm
    (fun u i => decide (u ∈ bit i)) (fun u i => by simp)
  refine h.congr ?_
  filter_upwards [htip, hconf] with u hu hc
  refine propext ?_
  show (∃ y, ((fun i => decide (u ∈ bit i), u), y) ∈ R) ↔ ¬StubGood p ℓ w (chart p Φ u) u
  rw [hform u hc hu.1]
  refine exists_congr fun t => ?_
  simp only [hR, hbit, mem_setOf_eq, (hu.2 t).1, decide_eq_true_eq, Sum.elim_inl, Sum.elim_inr]

end IGBlueprint.QLines.GoodNull


end Proof_GoodNullRoot

noncomputable section Proof_GoodNullConf

/-! Parts (conf) and (ok) of piece (c). -/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical


namespace IGBlueprint.QLines.GoodNull

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N20_0 (PlaneRecord)

section Holo

variable {X : Type*} [MeasurableSpace X] {F : X × ℂ → ℂ} {U : Set ℂ}

theorem cauchy_iff (f : ℂ → ℂ) (hU : IsOpen U) : DifferentiableOn ℂ f U ↔
    ∀ a b r : ℚ, closedBall ((a : ℂ) + (b : ℂ) * Complex.I) r ⊆ U → ∀ v ∈ ball ((a : ℂ) + (b : ℂ) * Complex.I) (r : ℝ),
      (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C((a : ℂ) + (b : ℂ) * Complex.I, (r : ℝ)), (z - v)⁻¹ • f z) = f v := by
  constructor
  · intro h a b r hsub v hv
    exact DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      ((h.mono hsub).diffContOnCl_ball subset_rfl) hv
  · intro h w hw
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hU w hw
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show w.re - e / 8 < w.re + e / 8 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show w.im - e / 8 < w.im + e / 8 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show e / 4 < e / 2 by linarith)
    set c : ℂ := (a : ℂ) + (b : ℂ) * Complex.I with hc
    have hwc : dist w c ≤ e / 4 := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e1 : |(w - c).re| ≤ e / 8 := by rw [abs_le]; simp [hc]; constructor <;> linarith
      have e2 : |(w - c).im| ≤ e / 8 := by rw [abs_le]; simp [hc]; constructor <;> linarith
      linarith
    have hr0 : (0 : ℝ) < r := by linarith
    have hsub : closedBall c r ⊆ U := by
      intro v hv
      refine hball ?_
      rw [mem_closedBall] at hv
      rw [mem_ball]
      calc dist v w ≤ dist v c + dist c w := dist_triangle _ _ _
        _ < e := by rw [dist_comm c w]; linarith
    have hwb : w ∈ ball c (r : ℝ) := by rw [mem_ball]; linarith
    have heq : ∀ v ∈ ball c (r : ℝ), (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C(c, (r : ℝ)), (z - v)⁻¹ • f z) = f v :=
      h a b r hsub
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hint : CircleIntegrable f c r
    · have hp := hasFPowerSeriesOn_cauchy_integral (R := ⟨r, hr0.le⟩) (c := c) (f := f) hint
        (by exact hr0)
      have hd : DifferentiableOn ℂ (fun v => (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, (r : ℝ)), (z - v)⁻¹ • f z)
          (ball c (r : ℝ)) := hp.differentiableOn.mono fun v hv => by
        show edist v c < _
        rw [edist_nndist]
        refine ENNReal.coe_lt_coe.2 ?_
        exact NNReal.coe_lt_coe.1 hv
      refine (hd.congr fun v hv => (heq v hv).symm).differentiableAt (isOpen_ball.mem_nhds hwb)
    · have h0 : ∀ v ∈ ball c (r : ℝ), f v = 0 := by
        intro v hv
        have hni : ¬CircleIntegrable (fun z => (z - v)⁻¹ • f z) c r := by
          intro hi
          refine hint ?_
          have := hi.continuousOn_mul (g := fun z => z - v)
            (continuous_id.sub continuous_const).continuousOn
          refine this.congr fun θ _ => ?_
          have hne : circleMap c r θ - v ≠ 0 := by
            refine sub_ne_zero.2 fun e => ?_
            have := circleMap_mem_sphere c hr0.le θ
            rw [e, mem_sphere] at this
            rw [mem_ball] at hv
            linarith
          simp [hne]
        rw [← heq v hv, circleIntegral.integral_undef hni, smul_zero]
      exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hwb) h0)

theorem measurable_cauchy (hF : Measurable F) (c : ℂ) (r : ℝ) :
    Measurable fun q : X × ℂ => ∮ z in C(c, r), (z - q.2)⁻¹ • F (q.1, z) := by
  simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * π)))
    (f := fun w : (X × ℂ) × ℝ => deriv (circleMap c r) w.2 •
      ((circleMap c r w.2 - w.1.2)⁻¹ • F (w.1.1, circleMap c r w.2))) ?_).measurable
  have hc : Measurable fun w : (X × ℂ) × ℝ => circleMap c r w.2 := (continuous_circleMap c r).measurable.comp measurable_snd
  have hd : Measurable fun w : (X × ℂ) × ℝ => deriv (circleMap c r) w.2 := by
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 r).measurable.comp measurable_snd).mul_const _
  exact (hd.smul ((hc.sub measurable_fst.snd).inv.smul (hF.comp (measurable_fst.fst.prodMk hc)))).stronglyMeasurable

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem null_holo (hF : Measurable F) (hU : IsOpen U) :
    NullMeasurableSet {x | DifferentiableOn ℂ (fun v => F (x, v)) U} μ := by
  have e : {x | DifferentiableOn ℂ (fun v => F (x, v)) U} = ⋂ (a : ℚ) (b : ℚ) (r : ℚ)
      (_ : closedBall ((a : ℂ) + (b : ℂ) * Complex.I) r ⊆ U),
      {x | ∃ v, (x, v) ∈ {q : X × ℂ | q.2 ∈ ball ((a : ℂ) + (b : ℂ) * Complex.I) (r : ℝ) ∧
        ¬(2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C((a : ℂ) + (b : ℂ) * Complex.I, (r : ℝ)), (z - q.2)⁻¹ • F (q.1, z)) = F q}}ᶜ := by
    ext x
    simp only [mem_setOf_eq, cauchy_iff _ hU, mem_iInter, mem_compl_iff, not_exists, not_and, not_not]
  rw [e]
  refine NullMeasurableSet.iInter fun a => NullMeasurableSet.iInter fun b => NullMeasurableSet.iInter fun r =>
    NullMeasurableSet.iInter fun _ => (IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_fibre ?_ μ).compl
  refine (measurable_snd isOpen_ball.measurableSet).inter (MeasurableSet.compl ?_)
  exact measurableSet_eq_fun (((measurable_cauchy hF ((a : ℂ) + (b : ℂ) * Complex.I) (r : ℝ)).const_smul
    ((2 * π * Complex.I : ℂ)⁻¹)) :) hF

theorem null_inj (hF : Measurable F) (hU : MeasurableSet U) :
    NullMeasurableSet {x | InjOn (fun v => F (x, v)) U} μ := by
  have e : {x | InjOn (fun v => F (x, v)) U} = {x | ∃ v : ℂ × ℂ, (x, v) ∈
      {q : X × (ℂ × ℂ) | q.2.1 ∈ U ∧ q.2.2 ∈ U ∧ F (q.1, q.2.1) = F (q.1, q.2.2) ∧ q.2.1 ≠ q.2.2}}ᶜ := by
    ext x
    simp only [mem_setOf_eq, mem_compl_iff, not_exists, not_and, not_not]
    exact ⟨fun h v h1 h2 h3 => h h1 h2 h3, fun h a ha b hb hab => h (a, b) ha hb hab⟩
  rw [e]
  refine (IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_fibre ?_ μ).compl
  refine (measurable_snd.fst hU).inter ((measurable_snd.snd hU).inter (MeasurableSet.inter ?_ ?_))
  · exact measurableSet_eq_fun (hF.comp (measurable_fst.prodMk measurable_snd.fst))
      (hF.comp (measurable_fst.prodMk measurable_snd.snd))
  · exact (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).compl

/-- an event "for every `v` of a measurable set the measurable condition holds" is null measurable -/
theorem null_all {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {P : X → Y → Prop}
    (hP : MeasurableSet {q : X × Y | P q.1 q.2}) {V : Set Y} (hV : MeasurableSet V) :
    NullMeasurableSet {x | ∀ v ∈ V, P x v} μ := by
  have e : {x | ∀ v ∈ V, P x v} = {x | ∃ v, (x, v) ∈ {q : X × Y | q.2 ∈ V ∧ ¬P q.1 q.2}}ᶜ := by
    ext x
    simp only [mem_setOf_eq, mem_compl_iff, not_exists, not_and, not_not]
  rw [e]
  exact (IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_fibre ((measurable_snd hV).inter hP.compl) μ).compl

end Holo

variable (p : PairParameters) (Φ : PlaneRecord × ℂ → ℂ)

theorem isOpen_punct : IsOpen (D \ {0} : Set ℂ) :=
  (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).sdiff isClosed_singleton

theorem finite_stubLaw (hp : p.good) : IsFiniteMeasure (stubLaw p) := by
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  have : IsProbabilityMeasure (entrance (planeSeed p)) := IGBlueprint.Lib.N24_5.Closed.isProb_entrance hgood
  unfold stubLaw
  infer_instance

theorem confPart (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (hΦ : ChartVersion p Φ) : ConfPart p Φ := by
  have hfin := finite_stubLaw p hp
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  have hcan : ∀ᵐ x ∂entrance (planeSeed p), x.1.canonical := (Classical.epsilon_spec (n21_2 _ hgood).2).2.2.1
  have h1 : ∀ᵐ x ∂entrance (planeSeed p), RecConf (fun v => Φ (x.1.record p.ρ 1, v)) := by
    filter_upwards [hcan, hΦ.2] with x hx h
    rw [h]
    exact recConf_record p.ρ hx
  have hF : Measurable fun q : Pt p × ℂ => Φ (q.1.1, q.2) := hΦ.1.comp (measurable_fst.fst.prodMk measurable_snd)
  have hS : NullMeasurableSet {u : Pt p | RecConf (chart p Φ u)} (stubLaw p) := by
    refine NullMeasurableSet.inter (null_holo _ hF isOpen_punct)
      (NullMeasurableSet.inter (null_inj _ hF isOpen_punct.measurableSet) ?_)
    exact null_all (P := fun (u : Pt p) v => Φ (u.1, v) ≠ 0) _ (measurableSet_eq_fun hF measurable_const).compl
      isOpen_punct.measurableSet
  unfold ConfPart
  rw [ae_iff]
  change stubLaw p {u | RecConf (chart p Φ u)}ᶜ = 0
  have hS' := hS.compl
  unfold stubLaw at hS' ⊢
  set T := fun x : PlanePair (planeSeed p) =>
    (x.1.record p.ρ 1, (x.1.inward 1, x.1.rechart (planeSeed p) 1 x.2)) with hT
  have hG := IGBlueprint.StubKit.stub_restart (q := p.q) (ρ := p.ρ) hp.1.1 (neg_two_lt_rho hp) hL
  have hm : AEMeasurable T (entrance (planeSeed p)) := hG.1.prodMk hG.2.1
  rw [Measure.map_apply₀ hm hS']
  exact h1

theorem okPart (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (hΦ : ChartVersion p Φ) : OkPart p Φ := by
  have hfin := finite_stubLaw p hp
  intro j
  have hF : Measurable fun q : Pt p × ℂ => Φ (q.1.1, q.2) := hΦ.1.comp (measurable_fst.fst.prodMk measurable_snd)
  have hS : NullMeasurableSet {u : Pt p | ∀ v ∈ closedBall j.c0 (j.r0 : ℝ), ‖Φ (u.1, v)‖ < j.R} (stubLaw p) :=
    null_all (P := fun (u : Pt p) v => ‖Φ (u.1, v)‖ < j.R) _ (measurableSet_lt hF.norm measurable_const)
      isClosed_closedBall.measurableSet
  have h : NullMeasurableSet {u : Pt p | (0 < j.R ∧ closedBall j.c0 (j.r0 : ℝ) ⊆ D \ {0}) ∧
      ∀ v ∈ closedBall j.c0 (j.r0 : ℝ), ‖Φ (u.1, v)‖ < j.R} (stubLaw p) :=
    NullMeasurableSet.inter (MeasurableSet.const _).nullMeasurableSet hS
  refine h.congr ?_
  filter_upwards [confPart p Φ hp L hL hΦ] with u hu
  refine propext ⟨fun hh => ?_, fun hh => ?_⟩
  swap
  · obtain ⟨P, hP, hR, hc, hr, -, -⟩ := hh
    have := hP
    obtain ⟨h1, -, h3, h4, -⟩ := this
    rw [hR] at h1 h4
    rw [hc, hr] at h3 h4
    exact ⟨⟨h1, h3⟩, h4⟩
  obtain ⟨⟨hR, hsub⟩, hb⟩ := hh
  set f := chart p Φ u with hf
  have hRc : (j.R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set G : ℂ → ℂ := fun v => f v / (j.R : ℂ) with hG
  have hbs : ball j.c0 (j.r0 : ℝ) ⊆ D \ {0} := ball_subset_closedBall.trans hsub
  have hGd : DifferentiableOn ℂ G (ball j.c0 (j.r0 : ℝ)) := (hu.1.mono hbs).div_const _
  have hG0 : ∀ v ∈ ball j.c0 (j.r0 : ℝ), G v ≠ 0 := fun v hv => div_ne_zero (hu.2.2 v (hbs hv)) hRc
  have hGi : InjOn G (ball j.c0 (j.r0 : ℝ)) := fun a ha b hb hab => hu.2.1 (hbs ha) (hbs hb) ((div_left_inj' hRc).1 hab)
  have key : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ball j.c0 (j.r0 : ℝ)) → (∀ v ∈ ball j.c0 (j.r0 : ℝ), g v ≠ 0) →
      ∀ n : ℤ, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball j.c0 (j.r0 : ℝ)) ∧ (∀ v ∈ ball j.c0 (j.r0 : ℝ), Complex.exp (H v) = g v) ∧
        H j.c0 = Complex.log (g j.c0) + (n : ℂ) * (2 * π * Complex.I) := by
    intro g hg h0 n
    by_cases hr : (0 : ℝ) < j.r0
    · obtain ⟨H, hd, he⟩ := exists_log_disc hr hg h0
      have hc : j.c0 ∈ ball j.c0 (j.r0 : ℝ) := mem_ball_self hr
      have hex : Complex.exp (Complex.log (g j.c0) + (n : ℂ) * (2 * π * Complex.I) - H j.c0) = 1 := by
        rw [Complex.exp_sub, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
          Complex.exp_log (h0 _ hc), he _ hc, div_self (h0 _ hc)]
      refine ⟨fun v => H v + (Complex.log (g j.c0) + (n : ℂ) * (2 * π * Complex.I) - H j.c0), hd.add_const _,
        fun v hv => ?_, by ring⟩
      rw [Complex.exp_add, hex, mul_one, he v hv]
    · have hempty : ball j.c0 (j.r0 : ℝ) = ∅ := ball_eq_empty.2 (not_lt.1 hr)
      refine ⟨fun _ => Complex.log (g j.c0) + (n : ℂ) * (2 * π * Complex.I), differentiableOn_const _,
        fun v hv => ?_, rfl⟩
      rw [hempty] at hv
      exact hv.elim
  obtain ⟨ℓ1, h1d, h1e, h1c⟩ := key (fun v => v / G v) (differentiableOn_id.div hGd hG0)
    (fun v hv => div_ne_zero (hbs hv).2 (hG0 v hv)) j.2.2.2.1
  obtain ⟨ℓ2, h2d, h2e, h2c⟩ := key (deriv G) (hGd.deriv isOpen_ball)
    (fun v hv => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hGd hGi hv) (-j.2.2.2.2)
  refine ⟨⟨j.R, j.c0, j.r0, ℓ1, fun v => -ℓ2 v⟩, ⟨hR, ⟨j.2.1.1, j.2.1.2, rfl⟩, hsub, hb, h1d, h2d.neg, h1e,
    fun v hv => ?_⟩, rfl, rfl, rfl, h1c, ?_⟩
  · show deriv G v = Complex.exp (- -ℓ2 v)
    rw [neg_neg]
    exact (h2e v hv).symm
  · show -ℓ2 j.c0 = -Complex.log (deriv G j.c0) + (j.2.2.2.2 : ℂ) * (2 * π * Complex.I)
    rw [h2c]
    push_cast
    ring

end IGBlueprint.QLines.GoodNull


end Proof_GoodNullConf

noncomputable section Proof_GoodNullForm

/-! Part (form) of piece (c): `StubGood` through the countably many codes. -/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical


namespace IGBlueprint.QLines.GoodNull

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N20_0 (PlaneRecord)
open IGBlueprint.Lib.N79_1ChartClause IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1RadialRay

/-- two holomorphic logarithms of one function which agree at the centre agree on the disc -/
theorem log_unique {g ℓ m : ℂ → ℂ} {c : ℂ} {r : ℝ} (hℓ : DifferentiableOn ℂ ℓ (ball c r))
    (hm : DifferentiableOn ℂ m (ball c r)) (h1 : ∀ z ∈ ball c r, Complex.exp (ℓ z) = g z)
    (h2 : ∀ z ∈ ball c r, Complex.exp (m z) = g z) (h0 : ℓ c = m c) : EqOn ℓ m (ball c r) := by
  intro z hz
  have hc : c ∈ ball c r := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have he : ∀ w ∈ ball c r, Complex.exp (ℓ w - m w) = 1 := by
    intro w hw
    rw [Complex.exp_sub, h1 w hw, h2 w hw, div_self]
    rw [← h1 w hw]
    exact Complex.exp_ne_zero _
  have hd : ∀ w ∈ ball c r, HasDerivAt (fun w => ℓ w - m w) 0 w := by
    intro w hw
    have hf : HasDerivAt (fun w => ℓ w - m w) (deriv (fun w => ℓ w - m w) w) w :=
      (((hℓ.sub hm).differentiableAt (isOpen_ball.mem_nhds hw))).hasDerivAt
    have h3 : HasDerivAt (fun w => Complex.exp (ℓ w - m w)) 0 w :=
      (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) he)
    have h4 := hf.cexp.unique h3
    rw [he w hw, one_mul] at h4
    rwa [h4] at hf
  have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hd w hw).deriv) hz hc
  rw [h0, sub_self, sub_eq_zero] at this
  exact this

/-- what two pieces of one code have in common -/
structure Same (f : ℂ → ℂ) (P Q : Piece) : Prop where
  G : P.G f = Q.G f
  B : P.B = Q.B
  ℓ1 : EqOn P.ℓ1 Q.ℓ1 P.B
  ℓ2 : EqOn P.ℓ2 Q.ℓ2 P.B

theorem same_of_has {f : ℂ → ℂ} {j : Code} {P Q : Piece} (hP : Has f j P) (hQ : Has f j Q) : Same f P Q := by
  obtain ⟨hPok, hR, hc, hr, h1, h2⟩ := hP
  obtain ⟨hQok, hR', hc', hr', h1', h2'⟩ := hQ
  have hG : P.G f = Q.G f := by
    funext v
    simp only [Piece.G, hR, hR']
  have hPB : P.B = ball j.c0 j.r0 := by simp only [Piece.B, hc, hr]
  have hB : P.B = Q.B := by simp only [Piece.B, hc, hr, hc', hr']
  obtain ⟨-, -, -, -, d1, d2, e1, e2⟩ := hPok
  obtain ⟨-, -, -, -, d1', d2', e1', e2'⟩ := hQok
  rw [← hB] at d1' d2' e1' e2'
  rw [← hG] at e1' e2' h1' h2'
  refine ⟨hG, hB, ?_, ?_⟩
  · rw [hPB] at d1 d1' e1 e1' ⊢
    exact log_unique d1 d1' e1 e1' (h1.trans h1'.symm)
  · rw [hPB] at d2 d2' e2 e2' ⊢
    have := log_unique (g := deriv (P.G f)) (c := j.c0) (r := j.r0) d2.neg d2'.neg
      (fun z hz => (e2 z hz).symm) (fun z hz => (e2' z hz).symm)
      (show -P.ℓ2 j.c0 = -Q.ℓ2 j.c0 by rw [h2, h2'])
    exact fun z hz => neg_injective (this hz)

theorem pullAdd_congr_add {U V : Window} {f : ℂ → ℂ} {g g' : ℂ → ℝ} (h : Fld U) (hg : EqOn g g' (points V)) :
    pullAdd V f g h = pullAdd V f g' h := by
  have e : PullAdd (U := U) (V := V) f g h = PullAdd f g' h := by
    funext k
    have hi : ∀ φ : Test V, ∫ z, g z * φ z = ∫ z, g' z * φ z := by
      intro φ
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ points V
      · simp only [hg hz]
      · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
        simp only [this, mul_zero]
    exact propext (forall_congr' fun φ => exists_congr fun ψ => by rw [hi φ])
  unfold pullAdd
  rw [e]

theorem rel_congr {f : ℂ → ℂ} {P Q : Piece} (h : Same f P Q) {k s : ℝ} {φ φ' : DiskField}
    (hr : P.Rel f k s φ φ') : Q.Rel f k s φ φ' := by
  intro c η hsub
  rw [← h.B] at hsub
  rw [hr c η hsub, h.G]
  refine pullAdd_congr_add _ fun z hz => ?_
  have hz' : z ∈ P.B := hsub (interior_subset hz)
  simp only [h.ℓ1 hz', h.ℓ2 hz']

theorem interior_win {U : Set ℂ} (hU : IsOpen U) : points (win U) = U := hU.interior_eq

/-- `Rel` on the disc of the piece determines the plane field on the image of the disc -/
theorem rel_agree {f : ℂ → ℂ} (hf : RecConf f) {P : Piece} (hP : P.Ok f) {k s : ℝ} {φ φ' φ'' : DiskField}
    (h' : P.Rel f k s φ φ') (h'' : P.Rel f k s φ φ'') (σ : ℂ → ℂ) (hσ : σ = P.G f) :
    restrictField (win (σ '' P.B)) φ' = restrictField (win (σ '' P.B)) φ'' := by
  subst hσ
  have hP' := hP
  obtain ⟨hR, -, hsub, hbound, d1, d2, -, -⟩ := hP'
  have hRc : (P.R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set G := P.G f with hG
  have hBD : P.B ⊆ D \ {0} := ball_subset_closedBall.trans hsub
  have hGd : DifferentiableOn ℂ G P.B := (hf.1.mono hBD).div_const _
  have hGi : InjOn G P.B := fun a ha b hb hab => hf.2.1 (hBD ha) (hBD hb) ((div_left_inj' hRc).1 hab)
  have hBo : IsOpen P.B := isOpen_ball
  have hOo : IsOpen (G '' P.B) := SmallGammaGeodesics.CC.isOpen_image_conf hBo hGd hGi
  have hOD : G '' P.B ⊆ D := by
    rintro _ ⟨v, hv, rfl⟩
    have h1 : ‖f v‖ < P.R := hbound v (ball_subset_closedBall hv)
    show G v ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, hG, Piece.G, norm_div, Complex.norm_natCast]
    exact (div_lt_one (by exact_mod_cast hR)).2 h1
  have hDo : IsOpen (D : Set ℂ) := isOpen_ball
  have eV : points (win P.B) = P.B := interior_win hBo
  have eO : points (win (G '' P.B)) = G '' P.B := interior_win hOo
  have eD : points dWin = D := interior_win hDo
  have hOle : win (G '' P.B) ≤ dWin := by
    show interior (G '' P.B) ⊆ interior D
    exact interior_mono hOD
  set g : ℂ → ℝ := fun u => chi k * (P.ℓ2 u).im - s * (P.ℓ1 u).im with hg
  have hgc : ContinuousOn g (points (win P.B)) := by
    rw [eV]
    exact ((Complex.continuous_im.comp_continuousOn d2.continuousOn).const_smul (chi k)).sub
      ((Complex.continuous_im.comp_continuousOn d1.continuousOn).const_smul s)
  -- the pull back by the chart
  obtain ⟨Q, hQs, hQr, -, hQv⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := dWin) (V := win P.B) (f := G) (b := g)
    (by rw [eV]; exact hGd) (by rw [eV]; exact hGi) (by rw [eV, eD]; exact fun v hv => hOD ⟨v, hv, rfl⟩) hgc
  -- the pull back by the inverse chart
  set H := Function.invFunOn G P.B with hH
  have hHG : ∀ v ∈ P.B, H (G v) = v := fun v hv => hGi.leftInvOn_invFunOn hv
  have hGH : ∀ y ∈ G '' P.B, H y ∈ P.B ∧ G (H y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hd0 : ∀ v ∈ P.B, deriv G v ≠ 0 := fun v hv => QuantumZipper.CA.deriv_ne_zero_of_injOn hBo hGd hGi hv
  have hHd : ∀ y ∈ G '' P.B, HasDerivAt H (deriv G (H y))⁻¹ y := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := hy
    rw [hHG v hv]
    have hs : HasStrictDerivAt G (deriv G v) v := (hGd.analyticAt (hBo.mem_nhds hv)).hasStrictDerivAt
    refine (hs.to_local_left_inverse (hd0 v hv) (g := H) ?_).hasDerivAt
    exact Filter.eventually_of_mem (hBo.mem_nhds hv) hHG
  have hHdo : DifferentiableOn ℂ H (G '' P.B) := fun y hy => (hHd y hy).differentiableAt.differentiableWithinAt
  have hHi : InjOn H (G '' P.B) := fun a ha b hb hab => by
    rw [← (hGH a ha).2, ← (hGH b hb).2, hab]
  obtain ⟨Q', -, -, -, hQ'v⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := win P.B) (V := win (G '' P.B)) (f := H)
    (b := fun _ => 0) (by rw [eO]; exact hHdo) (by rw [eO]; exact hHi)
    (by rw [eO, eV]; exact fun y hy => (hGH y hy).1) continuousOn_const
  refine DFunLike.ext _ _ fun τ => ?_
  have key : Q (Q' τ) = asTest dWin τ := by
    have hτD : ∀ z, asTest dWin τ z = τ z := fun z => by
      rw [IGBlueprint.Lib.N4_7.asTest_apply hOle]
    ext y
    rw [hτD]
    by_cases hy : y ∈ G '' P.B
    · obtain ⟨v, hv, rfl⟩ := hy
      have h1 := hQv (Q' τ) v (by rw [eV]; exact hv)
      have h2 := hQ'v τ (G v) (by rw [eO]; exact ⟨v, hv, rfl⟩)
      rw [hHG v hv, (hHd (G v) ⟨v, hv, rfl⟩).deriv, hHG v hv, norm_inv, inv_pow] at h2
      have hn : ‖deriv G v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 v hv))
      have h3 : Q' τ v = τ (G v) * ‖deriv G v‖ ^ 2 := by
        rw [← h2, inv_mul_cancel_right₀ hn]
      rw [h3] at h1
      exact mul_right_cancel₀ hn h1
    · have h1 : Q (Q' τ) y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (by
        have := hQs (Q' τ) h
        rwa [eV] at this)
      have h2 : τ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (by
        have := τ.tsupport_subset h
        rwa [show ((win (G '' P.B) : TopologicalSpace.Opens ℂ) : Set ℂ) = G '' P.B from eO] at this)
      rw [h1, h2]
  have e1 := h' P.c0 P.r0 subset_rfl
  have e2 := h'' P.c0 P.r0 subset_rfl
  have e3 := congrArg (fun F : Fld (win P.B) => F (Q' τ)) (e1.symm.trans e2)
  change pullAdd (win P.B) G g φ' (Q' τ) = pullAdd (win P.B) G g φ'' (Q' τ) at e3
  rw [hQr φ' (Q' τ), hQr φ'' (Q' τ), key] at e3
  rw [IGBlueprint.Lib.N4_7.restrictField_apply hOle, IGBlueprint.Lib.N4_7.restrictField_apply hOle]
  exact add_right_cancel e3

/-- two plane fields which agree on a window give the same pull back to a smaller window -/
theorem pullAdd_id_congr {O W : Window} (hOW : O ≤ W) (hW : W ≤ dWin) {g : ℂ → ℝ} (hg : ContinuousOn g (points O))
    {h h' : DiskField} (e : restrictField W h = restrictField W h') : pullAdd O id g h = pullAdd O id g h' := by
  have hOD : O ≤ dWin := hOW.trans hW
  obtain ⟨Q, hQs, hQr, -, hQv⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := dWin) (V := O) (f := id) (b := g)
    differentiableOn_id (Function.injective_id.injOn) (fun z hz => hOD hz) hg
  have key : ∀ (k : DiskField) (τ : Test O), k (Q τ) = restrictField W k (asTest W τ) := by
    intro k τ
    rw [IGBlueprint.Lib.N4_7.restrictField_apply hW]
    congr 1
    ext z
    rw [IGBlueprint.Lib.N4_7.asTest_apply hW, IGBlueprint.Lib.N4_7.asTest_apply hOW]
    by_cases hz : z ∈ points O
    · have := hQv τ z hz
      simpa using this
    · have h1 : Q τ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (by simpa using hQs τ h)
      have h2 : τ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (τ.tsupport_subset h)
      rw [h1, h2]
  have e' : ∀ τ : Test O, pullAdd O id g h τ = pullAdd O id g h' τ := by
    intro τ
    rw [hQr h τ, hQr h' τ, key h τ, key h' τ, e]
  exact DFunLike.ext _ _ e'

theorem rel_rays {f : ℂ → ℂ} (hf : RecConf f) {P : Piece} (hP : P.Ok f) {k s : ℝ} {φ φ' φ'' : DiskField}
    (h' : P.Rel f k s φ φ') (h'' : P.Rel f k s φ φ'') {c : ℂ} {η ε β : ℝ} (hηε : η < ε)
    (hsub : ball c ε ⊆ P.G f '' P.B) (hhalf : ∀ ζ ∈ ball c ε, 0 < (ζ * Complex.exp (-(β : ℂ) * Complex.I)).re)
    (V U : Window) (z : ℂ) (k' : ℝ) :
    ray k' s β V (win (ball c η)) U z φ' = ray k' s β V (win (ball c η)) U z φ'' := by
  have hagree := rel_agree hf hP h' h'' (P.G f) rfl
  have hOε : ball c η ⊆ ball c ε := ball_subset_ball hηε.le
  have hOW : win (ball c η) ≤ win (P.G f '' P.B) := interior_mono (hOε.trans hsub)
  have hW : win (P.G f '' P.B) ≤ dWin := by
    refine interior_mono ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hR, -, -, hbound, -⟩ := hP
    have h1 : ‖f v‖ < P.R := hbound v (ball_subset_closedBall hv)
    show P.G f v ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Piece.G, norm_div, Complex.norm_natCast]
    exact (div_lt_one (by exact_mod_cast hR)).2 h1
  have hg : ContinuousOn (fun ζ => s * argAt β ζ) (points (win (ball c η))) := by
    rw [interior_win isOpen_ball]
    refine continuousOn_const.mul (continuousOn_const.add fun ζ hζ => ?_)
    refine ContinuousAt.continuousWithinAt ?_
    have h0 := hhalf ζ (hOε hζ)
    exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl h0))).comp
      (f := fun u : ℂ => u * Complex.exp (-(β : ℂ) * Complex.I)) (continuous_id.mul continuous_const).continuousAt
  unfold ray
  rw [pullAdd_id_congr hOW hW hg hagree]

theorem formPart (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (w : ℕ → ℂ)
    (Φ : PlaneRecord × ℂ → ℂ) : FormPart p ℓ w Φ := by
  intro u hf hcont
  set f := chart p Φ u with hfdef
  have main : ∀ t : ℝ≥0, radialTip u.2.1.W t ∈ D \ {0} →
      ((∃ P : Piece, P.Ok f ∧ radialTip u.2.1.W t ∈ P.B ∧ ∃ φ' : DiskField,
        P.Rel f p.q (u.1.2.2.strength p.q) (stubField p ℓ u.1 u.2.2) φ' ∧
        ClauseAlong p.q (u.1.2.2.strength p.q) (P.G f '' P.B) (P.pts f w) (P.path f u.2.1) (P.angle u.2.1) φ' t) ↔
      ∃ j : Code, radialTip u.2.1.W t ∈ j.B ∧ okBit p Φ j u ∧ relBit p ℓ Φ j u ∧ ∀ e : ℚ, 0 < e →
        ∃ (κ : Kappa) (a' b' : ℚ), exBit p ℓ w Φ (j, e, κ, a', b') u ∧ (a' : ℝ) < t ∧ (t : ℝ) < b' ∧
          ‖κ.c - Φ (u.1, radialTip u.2.1.W t) / (j.R : ℂ)‖ + κ.ε < e) := by
    intro t htip
    set x := radialTip u.2.1.W t with hx
    constructor
    · rintro ⟨P, hP, hxB, φ', hrel, hclause⟩
      have hP' := hP
      obtain ⟨hR, hrat, hsub, hbound, d1, d2, e1, e2⟩ := hP'
      have hr0 : (0 : ℝ) < P.r0 := lt_of_le_of_lt dist_nonneg hxB
      have hcB : P.c0 ∈ P.B := mem_ball_self hr0
      have hcD : P.c0 ∈ D \ {0} := hsub (ball_subset_closedBall hcB)
      have hRc : (P.R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      have hG0 : P.G f P.c0 ≠ 0 := div_ne_zero (hf.2.2 _ hcD) hRc
      obtain ⟨a0, b0, hab⟩ := hrat
      obtain ⟨n1, hn1⟩ := Complex.exp_eq_exp_iff_exists_int.1
        ((e1 _ hcB).trans (Complex.exp_log (div_ne_zero hcD.2 hG0)).symm)
      have hd0 : deriv (P.G f) P.c0 ≠ 0 := by
        rw [e2 _ hcB]
        exact Complex.exp_ne_zero _
      obtain ⟨n2, hn2⟩ := Complex.exp_eq_exp_iff_exists_int.1
        ((e2 _ hcB).symm.trans (Complex.exp_log hd0).symm)
      set j : Code := (P.R, (a0, b0), P.r0, n1, -n2) with hj
      have hjc : j.c0 = P.c0 := hab.symm
      have hHas : Has f j P := by
        refine ⟨hP, rfl, hjc.symm, rfl, ?_, ?_⟩
        · rw [hjc]; exact hn1
        · rw [hjc]
          show P.ℓ2 P.c0 = -Complex.log (deriv (P.G f) P.c0) + ((-n2 : ℤ) : ℂ) * (2 * π * Complex.I)
          rw [← neg_neg (P.ℓ2 P.c0), hn2]
          push_cast
          ring
      have hjB : j.B = P.B := by
        show ball j.c0 (j.r0 : ℝ) = ball P.c0 (P.r0 : ℝ)
        rw [hjc]
      refine ⟨j, by rw [hjB]; exact hxB, ⟨P, hHas⟩, ⟨P, hHas, φ', hrel⟩, fun e he => ?_⟩
      have he' : (0 : ℝ) < e := by exact_mod_cast he
      have hev : ∀ᶠ s in 𝓝 t, radialTip u.2.1.W s ∈ P.B :=
        hcont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hxB)
      obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 hev
      set e' : ℝ := min (e / 2) d with he'def
      have he'0 : 0 < e' := lt_min (half_pos he') hd
      have hγ : P.path f u.2.1 t = P.G f x := rfl
      obtain ⟨n, c, δ, η, ε, β, a, b, hcr, hδη, hηε, hsubN, hZ, ha0, hat, htb, hta, hbt, hang, hhalf, harc⟩ :=
        hclause (ball (P.G f x) (e / 2)) (ball_mem_nhds _ (half_pos he')) e' he'0
      obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn hat
      obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn htb
      obtain ⟨cx, cy, hc⟩ := hcr
      set κ : Kappa := (n, (cx, cy), δ, η, ε, β) with hκ
      have hκc : κ.c = c := hc.symm
      have hae : radialTip u.2.1.W a.toNNReal ∈ P.B := by
        refine hball ?_
        rw [NNReal.dist_eq, Real.coe_toNNReal a ha0.le, abs_sub_comm, abs_of_pos (sub_pos.2 hat)]
        have : e' ≤ d := min_le_right _ _
        linarith
      have h2e : e' ≤ e / 2 := min_le_left _ _
      have hε0 : (0 : ℝ) < ε := by
        have h1 : (0 : ℝ) < δ := lt_of_le_of_lt dist_nonneg hZ
        have h2 : (δ : ℝ) < η := by exact_mod_cast hδη
        have h3 : (η : ℝ) < ε := by exact_mod_cast hηε
        linarith
      have hsize : ‖c - P.G f x‖ + (ε : ℝ) < e := by
        have hcx : dist c (P.G f x) < e / 2 := (hsubN (mem_ball_self hε0)).1
        have hεe : (ε : ℝ) ≤ e / 2 := by
          refine le_of_forall_lt_imp_le_of_dense fun τ hτ => ?_
          rcases le_or_gt τ 0 with h0 | h0
          · linarith
          have hm : ∀ y : ℝ, |y| = τ → c + (y : ℂ) ∈ ball c (ε : ℝ) := fun y hy => by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, hy]
            exact hτ
          have h1 := (hsubN (hm τ (abs_of_pos h0))).1
          have h2 := (hsubN (hm (-τ) (by rw [abs_neg, abs_of_pos h0]))).1
          have h3 := dist_triangle_right (c + (τ : ℂ)) (c + ((-τ : ℝ) : ℂ)) (P.G f x)
          have h4 : dist (c + (τ : ℂ)) (c + ((-τ : ℝ) : ℂ)) = 2 * τ := by
            rw [dist_eq_norm, show c + (τ : ℂ) - (c + ((-τ : ℝ) : ℂ)) = ((2 * τ : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          rw [mem_ball] at h1 h2
          linarith
        rw [← dist_eq_norm]
        linarith
      refine ⟨κ, a', b', ⟨P, hHas, φ', hrel, a, b, ?_⟩, ha2, hb1, ?_⟩
      · have hpathB : ∀ σ ∈ Icc (0 : ℝ) 1, radialTip u.2.1.W (a + (b - a) * σ).toNNReal ∈ P.B := by
          intro σ hσ
          have hab : a ≤ b := by linarith
          have h1 : a ≤ a + (b - a) * σ := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hab) hσ.1)
          have h2 : a + (b - a) * σ ≤ b := by
            have := mul_le_of_le_one_right (sub_nonneg.2 hab) hσ.2
            linarith
          refine hball ?_
          rw [NNReal.dist_eq, Real.coe_toNNReal _ (ha0.le.trans h1)]
          have : e' ≤ d := min_le_right _ _
          rw [abs_sub_lt_iff]
          constructor <;> linarith
        refine ⟨hδη, hηε, ?_, ?_, ha0, ha1, hb2, by linarith, hae, hpathB, ?_, ?_, ?_⟩
        · rw [hκc]; exact fun v hv => (hsubN hv).2
        · rw [hκc]; exact hZ
        · exact lt_of_lt_of_le hang (by linarith)
        · rw [hκc]; exact hhalf
        · rw [hκc]; exact harc
      · rw [hκc]; exact hsize
    · rintro ⟨j, hxB, ⟨P, hP⟩, ⟨P1, hP1, φ', hrel1⟩, hall⟩
      have hPok := hP.1
      have hjB : P.B = j.B := by
        obtain ⟨-, -, hc, hr, -⟩ := hP
        show ball P.c0 (P.r0 : ℝ) = ball j.c0 (j.r0 : ℝ)
        rw [hc, hr]
      have hrel : P.Rel f p.q (u.1.2.2.strength p.q) (stubField p ℓ u.1 u.2.2) φ' :=
        rel_congr (same_of_has hP1 hP) hrel1
      refine ⟨P, hPok, by rw [hjB]; exact hxB, φ', hrel, fun N hN e he => ?_⟩
      have hγ : P.path f u.2.1 t = P.G f x := rfl
      rw [hγ] at hN
      obtain ⟨d, hd, hdN⟩ := Metric.mem_nhds_iff.1 hN
      obtain ⟨e1, he1, he2⟩ := exists_rat_btwn (show (0 : ℝ) < min d e from lt_min hd he)
      have he1d : (e1 : ℝ) < d := lt_of_lt_of_le he2 (min_le_left _ _)
      have he1e : (e1 : ℝ) < e := lt_of_lt_of_le he2 (min_le_right _ _)
      obtain ⟨κ, a', b', ⟨P2, hP2, φ2, hrel2, a, b, hin⟩, ha', hb', hsize⟩ := hall e1 (by exact_mod_cast he1)
      have hs := same_of_has hP2 hP
      have hpts : P2.pts f w = P.pts f w := by
        funext n
        unfold Piece.pts
        rw [hs.B]
        exact if_congr Iff.rfl (congrFun hs.G _) rfl
      have hpath : P2.path f u.2.1 = P.path f u.2.1 := by
        funext s
        exact congrFun hs.G (radialTip u.2.1.W s)
      obtain ⟨hδη, hηε, hsubG, hZ, ha0, ha1, hb2, hba, hae, -, hang, hhalf, harc⟩ := hin
      change Metric.ball κ.c (κ.ε : ℝ) ⊆ P2.G f '' P2.B at hsubG
      have hrel2' : P.Rel f p.q (u.1.2.2.strength p.q) (stubField p ℓ u.1 u.2.2) φ2 := rel_congr hs hrel2
      rw [hs.G, hs.B] at hsubG
      have hat : a < (t : ℝ) := ha1.trans ha'
      have htb : (t : ℝ) < b := hb'.trans hb2
      have hang' : P2.angle u.2.1 a.toNNReal = P.angle u.2.1 a.toNNReal := by
        simp only [Piece.angle, hs.ℓ1 hae]
      rw [hang'] at hang
      have hxG : P.G f x = Φ (u.1, x) / (j.R : ℂ) := by
        obtain ⟨-, hR, -⟩ := hP
        show Φ (u.1, x) / (P.R : ℂ) = _
        rw [hR]
      refine ⟨κ.1, κ.c, κ.2.2.1, κ.2.2.2.1, κ.ε, κ.2.2.2.2.2, a, b, ⟨κ.2.1.1, κ.2.1.2, rfl⟩, hδη, hηε,
        fun v hv => ⟨hdN ?_, hsubG hv⟩, ?_, ha0, hat, htb, by linarith, by linarith,
        lt_trans hang he1e, hhalf, ?_⟩
      · rw [← hxG, ← dist_eq_norm] at hsize
        rw [mem_ball] at hv ⊢
        calc dist v (P.G f x) ≤ dist v κ.c + dist κ.c (P.G f x) := dist_triangle _ _ _
          _ < d := by linarith
      · rw [← hpts]; exact hZ
      · have hηε' : ((κ.2.2.2.1 : ℚ) : ℝ) < ((κ.ε : ℚ) : ℝ) := by exact_mod_cast hηε
        rw [hpath, hpts] at harc
        dsimp only at harc hsubG hhalf hηε' ⊢
        rw [show str p u = u.1.2.2.strength p.q from rfl] at harc
        rwa [rel_rays hf hPok hrel2' hrel hηε' hsubG hhalf] at harc
  unfold StubGood FailAt
  rw [not_and, ]
  constructor
  · intro h
    have h' := h hf
    push_neg at h'
    obtain ⟨t, ht, htip, hno⟩ := h'
    refine ⟨t, ht, htip, fun j hj => ?_⟩
    obtain ⟨P, hP, hxB, φ', hrel, hcl⟩ := (main t htip).2 ⟨j, hj⟩
    exact hno P hP hxB φ' hrel hcl
  · rintro ⟨t, ht, htip, hno⟩ - h
    obtain ⟨j, hj⟩ := (main t htip).1 (h t ht htip)
    exact hno j hj

end IGBlueprint.QLines.GoodNull


end Proof_GoodNullForm

noncomputable section Proof_GoodNullTip

/-! Part (tip) of piece (c): a measurable set of radial paths of full measure, and measurable versions of the radial
tip and of the real part of its cover. -/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical


namespace IGBlueprint.QLines.GoodNull

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N20_0 (PlaneRecord)
open IGBlueprint.Lib.N21_1Pair (radialValidityEvent)

/-- the paths on which the radial facts hold, a measurable set -/
def radGood : Set Radial :=
  {r | r.life = ⊤ ∧ (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧ ∃ N, radialValidityEvent N r}

theorem measurableSet_radGood : MeasurableSet radGood := by
  have h := IGBlueprint.Lib.N20_1T.measurable_tuple
  have h1 : MeasurableSet {r : Radial | r.life = ⊤} := h.snd.snd.fst (measurableSet_singleton ⊤)
  have h2 : MeasurableSet {r : Radial | Continuous r.W ∧ ∀ i, Continuous (r.V i)} := by
    have h' := h.snd.snd.snd (measurableSet_singleton true)
    refine (congrArg MeasurableSet ?_).mp h'
    ext r
    exact decide_eq_true_iff
  have h3 : MeasurableSet {r : Radial | ∃ N, radialValidityEvent N r} := by
    rw [show {r : Radial | ∃ N, radialValidityEvent N r} = ⋃ N, {r | radialValidityEvent N r} by ext; simp]
    exact MeasurableSet.iUnion fun N =>
      measurableSet_setOfPred.2 (IGBlueprint.Lib.N21_1Pair.measurable_radialValidityEvent N)
  exact h1.inter (h2.inter h3)

theorem allGen_of_radGood {r : Radial} (h : r ∈ radGood) : IGBlueprint.Lib.N23_1Fin.AllGen r.W := by
  obtain ⟨hl, hc, N, hN⟩ := h
  exact IGBlueprint.Lib.N40_2Cor.allGen_of_event hl hc hN

theorem ae_radGood_word {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.legal) :
    ∀ᵐ r ∂radial q μ a, r ∈ radGood := by
  obtain ⟨ε, hε, hcl⟩ := IGBlueprint.Lib.N35_2Fin.exists_cls ha
  filter_upwards [IGBlueprint.Lib.N24_2Fin.ae_rg (μ := μ) hq hε hcl,
    IGBlueprint.Lib.N21_1Pair.ae_radialValidityEvent (μ := μ) hq ha.1] with r h1 h2
  exact ⟨h1.good.life, ⟨h1.good.contW, h1.good.contV⟩, _, h2⟩

theorem ae_stubLaw_radGood (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) : ∀ᵐ u ∂stubLaw p, u.2.1 ∈ radGood := by
  have hq : 0 < p.q := hp.1.1
  have hρ := neg_two_lt_rho hp
  set s : Seed := ⟨p.q, p.ρ, 0⟩ with hs
  have hgood : s.good := ⟨hq, hρ⟩
  have hcan : ∀ᵐ x ∂entrance s, x.1.canonical := (Classical.epsilon_spec (n21_2 s hgood).2).2.2.1
  have : IsProbabilityMeasure (entrance s) := IGBlueprint.Lib.N24_5.Closed.isProb_entrance hgood
  have hG := IGBlueprint.StubKit.stub_restart (q := p.q) (ρ := p.ρ) hq hρ hL
  obtain ⟨κ, hκ, hκK, hlaw⟩ := IGBlueprint.Lib.N1_1.map_pair_eq_compProd hG
  have := hκ
  change ∀ᵐ u ∂(entrance s).map (fun x => (x.1.record p.ρ 1, (x.1.inward 1, x.1.rechart s 1 x.2))), u.2.1 ∈ radGood
  have hM : MeasurableSet {u : PlaneRecord × (Radial × ModField punctured s.r) | u.2.1 ∈ radGood} :=
    measurable_snd.fst measurableSet_radGood
  rw [hlaw]
  refine (Measure.ae_compProd_iff hM).2 ?_
  have hleg : ∀ᵐ z ∂(entrance s).map (fun x => x.1.record p.ρ 1), z ∈ IGBlueprint.Lib.N20_0.legalPlaneRecord p.ρ :=
    (ae_map_iff hG.1 (IGBlueprint.Lib.N20_0.measurableSet_legalPlaneRecord p.ρ)).2 (hcan.mono fun x hx =>
      IGBlueprint.Lib.N20_0.record_legalPlaneRecord (fun T => (hx.2 T).1) p.ρ 1)
  filter_upwards [hκK, hleg] with z hz hzr
  have hzl := IGBlueprint.StubKit.legal_of_record hρ hzr
  rw [hz]
  refine (ae_map_iff (IGBlueprint.Lib.N21_2.measurable_diskReduction s).aemeasurable
    (measurable_fst measurableSet_radGood)).2 ?_
  have h1 := (hL.2 _ hzl.1).1.1
  have h2 := ae_radGood_word (μ := 0 / Real.sqrt p.q) hq hzl
  rw [← h1] at h2
  exact ae_of_ae_map measurable_fst.aemeasurable h2

/-- the time `t` rounded down to the step `2 ^ -n` -/
def tn (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n

theorem tendsto_tn (t : ℝ≥0) : Tendsto (fun n => tn n t) atTop (𝓝 t) := by
  refine NNReal.tendsto_coe.1 ?_
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (t : ℝ)) t.coe_nonneg).comp h2
  refine h.congr fun n => ?_
  show (⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ) / 2 ^ n = ((tn n t : ℝ≥0) : ℝ)
  unfold tn
  push_cast
  rfl

def tipT (v : Radial × ℝ≥0) : ℂ := limUnder atTop fun n => IGBlueprint.Lib.N20_1T.tipM (tn n v.2) v.1.W

theorem measurable_tipT : Measurable tipT := by
  refine (StronglyMeasurable.limUnder (l := atTop)
    (f := fun (n : ℕ) (v : Radial × ℝ≥0) => IGBlueprint.Lib.N20_1T.tipM (tn n v.2) v.1.W) fun n => ?_).measurable
  have hg : Measurable fun w : Radial × ℕ => IGBlueprint.Lib.N20_1T.tipM ((w.2 : ℝ≥0) / 2 ^ n) w.1.W := by
    refine measurable_from_prod_countable_left fun k => ?_
    exact Measurable.comp (g := IGBlueprint.Lib.N20_1T.tipM ((k : ℝ≥0) / 2 ^ n)) (f := fun r : Radial => r.W)
      (IGBlueprint.Lib.N20_1T.measurable_tipM _) IGBlueprint.Lib.N20_1T.measurable_W
  exact (hg.comp (measurable_fst.prodMk
    (Nat.measurable_floor.comp (measurable_snd.coe_nnreal_real.mul_const _)))).stronglyMeasurable

theorem tipT_eq {r : Radial} (hr : r ∈ radGood) (t : ℝ≥0) : tipT (r, t) = radialTip r.W t := by
  have hA := allGen_of_radGood hr
  have h0 : IGBlueprint.Lib.RadSew.shiftW r.W 0 = r.W := by
    funext s
    simp [IGBlueprint.Lib.RadSew.shiftW]
  have hgen : ∀ t, diskGenerated r.W t := fun t => h0 ▸ hA.gen 0 t
  have hc : Continuous (radialTip r.W) := h0 ▸ hA.tip 0
  refine Tendsto.limUnder_eq ?_
  have e : (fun n => IGBlueprint.Lib.N20_1T.tipM (tn n t) r.W) = fun n => radialTip r.W (tn n t) := by
    funext n
    exact IGBlueprint.Lib.N20_1T.tipM_eq hA.cont (hgen _)
  show Tendsto (fun n => IGBlueprint.Lib.N20_1T.tipM (tn n t) r.W) atTop _
  rw [e]
  exact (hc.tendsto t).comp (tendsto_tn t)

def coverA (v : Radial × ℝ≥0) : ℝ := limUnder atTop fun n : ℕ =>
  v.1.W 0 + ∑ k ∈ Finset.range n, Complex.arg (tipT (v.1, v.2 * (k + 1 : ℕ) / n) / tipT (v.1, v.2 * (k : ℕ) / n))

theorem measurable_coverA : Measurable coverA := by
  refine (StronglyMeasurable.limUnder (l := atTop)
    (f := fun (n : ℕ) (v : Radial × ℝ≥0) => v.1.W 0 + ∑ k ∈ Finset.range n,
      Complex.arg (tipT (v.1, v.2 * (k + 1 : ℕ) / n) / tipT (v.1, v.2 * (k : ℕ) / n))) fun n => ?_).measurable
  have hW : Measurable fun v : Radial × ℝ≥0 => v.1.W 0 :=
    (measurable_pi_apply 0).comp (IGBlueprint.Lib.N20_1T.measurable_W.comp measurable_fst)
  have ht : ∀ c : ℝ≥0, Measurable fun v : Radial × ℝ≥0 => tipT (v.1, v.2 * c / n) := fun c =>
    measurable_tipT.comp (measurable_fst.prodMk ((measurable_snd.mul_const _).div_const _))
  exact (hW.add (Finset.measurable_sum _ fun k _ =>
    Complex.measurable_arg.comp ((ht _).div (ht _)))).stronglyMeasurable

theorem coverA_eq {r : Radial} (hr : r ∈ radGood) (t : ℝ≥0) :
    coverA (r, t) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W t).re := by
  have hA := allGen_of_radGood hr
  have h0 : IGBlueprint.Lib.RadSew.shiftW r.W 0 = r.W := by
    funext s
    simp [IGBlueprint.Lib.RadSew.shiftW]
  have hgen : ∀ t, diskGenerated r.W t := fun t => h0 ▸ hA.gen 0 t
  have hcov := IGBlueprint.Lib.N23_1Fin.continuous_coverTip hA
  set θ := IGBlueprint.Lib.N23_1.radialCoverTip r.W with hθ
  have hexp : ∀ s, tipT (r, s) = Complex.exp (Complex.I * θ s) := fun s => by
    rw [tipT_eq hr, hθ, IGBlueprint.Lib.N23_1.radialCoverTip_exp hA.cont (hgen s)]
  have hθ0 : θ 0 = (r.W 0 : ℂ) := IGBlueprint.Lib.N23_1.radialCoverTip_zero hA.cont (hgen 0)
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  have hu := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous hcov.continuousOn
  obtain ⟨d, hd, hdu⟩ := Metric.uniformContinuousOn_iff.1 hu π Real.pi_pos
  have hsmall : ∀ᶠ n : ℕ in atTop, (t : ℝ) / n < d :=
    (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).eventually (Iio_mem_nhds hd)
  filter_upwards [hsmall, eventually_gt_atTop 0] with n hn hn0
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn0.ne'
  set x : ℕ → ℝ≥0 := fun k => t * (k : ℕ) / n with hx
  have hmem : ∀ k ≤ n, x k ∈ Icc 0 t := fun k hk => by
    refine ⟨bot_le, ?_⟩
    rw [hx]
    refine div_le_of_le_mul₀ bot_le bot_le ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) bot_le
  have hstep : ∀ k ∈ Finset.range n,
      Complex.arg (tipT (r, t * (k + 1 : ℕ) / n) / tipT (r, t * (k : ℕ) / n)) = (θ (x (k + 1))).re - (θ (x k)).re := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hdist : dist (x (k + 1)) (x k) < d := by
      have e : (x (k + 1) : ℝ) - (x k : ℝ) = (t : ℝ) / n := by
        simp only [hx, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one,
          NNReal.coe_add, NNReal.coe_one]
        ring
      rw [NNReal.dist_eq, e, abs_of_nonneg (by positivity)]
      exact hn
    have h1 := hdu _ (hmem _ hk) _ (hmem _ hk.le) hdist
    rw [dist_eq_norm] at h1
    have h2 : |(θ (x (k + 1)) - θ (x k)).re| < π := lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
    rw [abs_lt] at h2
    rw [hexp, hexp, ← Complex.exp_sub, ← mul_sub, ← Complex.log_im, Complex.log_exp]
    · rw [Complex.I_mul_im, Complex.sub_re]
    · rw [Complex.I_mul_im]
      exact h2.1
    · rw [Complex.I_mul_im]
      exact h2.2.le

  show (θ t).re = r.W 0 + ∑ k ∈ Finset.range n,
    Complex.arg (tipT (r, t * (k + 1 : ℕ) / n) / tipT (r, t * (k : ℕ) / n))
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun k => (θ (x k)).re)]
  have e0 : x 0 = 0 := by simp [hx]
  have e1 : x n = t := by
    rw [hx]
    exact mul_div_cancel_right₀ t hn'
  rw [e0, e1, hθ0, Complex.ofReal_re]
  ring

theorem tipPart (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) : TipPart p := by
  refine ⟨tipT, coverA, measurable_tipT, measurable_coverA, ?_⟩
  filter_upwards [ae_stubLaw_radGood p hp L hL] with u hu
  have hA := allGen_of_radGood hu
  have h0 : IGBlueprint.Lib.RadSew.shiftW u.2.1.W 0 = u.2.1.W := by
    funext s
    simp [IGBlueprint.Lib.RadSew.shiftW]
  exact ⟨h0 ▸ hA.tip 0, fun t => ⟨tipT_eq hu t, coverA_eq hu t⟩⟩

end IGBlueprint.QLines.GoodNull


end Proof_GoodNullTip

noncomputable section Proof_GoodNullRel

/-! Part (rel) of piece (c): on a measurable set of full measure the branches of a piece are Borel functions of the
chart, and `Rel` is one equation on the window of the code. -/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical


namespace IGBlueprint.QLines.GoodNull

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N20_0 (PlaneRecord)

/-! ### logarithms and derivatives as limits -/

def segPt (c v : ℂ) (n k : ℕ) : ℂ := c + ((k : ℝ) / n : ℝ) * (v - c)

def liftSum (h : ℂ → ℂ) (c v : ℂ) : ℂ :=
  limUnder atTop fun n => ∑ k ∈ Finset.range n, Complex.log (h (segPt c v n (k + 1)) / h (segPt c v n k))

def dlim (f : ℂ → ℂ) (w : ℂ) : ℂ := limUnder atTop fun n : ℕ => (f (w + (n : ℂ)⁻¹) - f w) * n

theorem segPt_mem {c v : ℂ} {r : ℝ} (hv : v ∈ ball c r) {n k : ℕ} (hk : k ≤ n) : segPt c v n k ∈ ball c r := by
  rw [mem_ball, dist_eq_norm] at hv ⊢
  have h1 : (k : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg _)
  have h0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
  rw [segPt, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) hv

theorem liftSum_eq {ℓ h : ℂ → ℂ} {c v : ℂ} {r : ℝ} (hℓ : ContinuousOn ℓ (ball c r))
    (he : ∀ z ∈ ball c r, Complex.exp (ℓ z) = h z) (hv : v ∈ ball c r) : liftSum h c v = ℓ v - ℓ c := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  set γ : ℝ → ℂ := fun s => c + (s : ℂ) * (v - c) with hγ
  have hγm : MapsTo γ (Icc 0 1) (ball c r) := fun s hs => by
    rw [mem_ball, dist_eq_norm, hγ]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    rw [mem_ball, dist_eq_norm] at hv
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hv
  have hγc : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hu := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    (hℓ.comp hγc.continuousOn hγm)
  obtain ⟨d, hd, hdu⟩ := Metric.uniformContinuousOn_iff.1 hu π Real.pi_pos
  have hsmall : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / n < d :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (Iio_mem_nhds hd)
  filter_upwards [hsmall, eventually_gt_atTop 0] with n hn hn0
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hmem : ∀ k ≤ n, (k : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg _)⟩
  have hstep : ∀ k ∈ Finset.range n, Complex.log (h (segPt c v n (k + 1)) / h (segPt c v n k)) =
      ℓ (segPt c v n (k + 1)) - ℓ (segPt c v n k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hdist : dist (((k + 1 : ℕ) : ℝ) / n) ((k : ℝ) / n) < d := by
      have e : ((k + 1 : ℕ) : ℝ) / n - (k : ℝ) / n = 1 / n := by push_cast; ring
      rw [Real.dist_eq, e, abs_of_nonneg (by positivity)]
      exact hn
    have h1 := hdu _ (hmem _ hk) _ (hmem _ hk.le) hdist
    rw [dist_eq_norm] at h1
    change ‖ℓ (segPt c v n (k + 1)) - ℓ (segPt c v n k)‖ < π at h1
    have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm _) h1
    rw [abs_lt] at h2
    rw [← he _ (segPt_mem hv hk), ← he _ (segPt_mem hv hk.le), ← Complex.exp_sub,
      Complex.log_exp h2.1 h2.2.le]
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun k => ℓ (segPt c v n k))]
  have e1 : segPt c v n n = v := by
    rw [segPt, div_self hn']
    push_cast
    ring
  have e0 : segPt c v n 0 = c := by
    simp [segPt]
  rw [e0, e1]

theorem dlim_eq {f : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℂ f w) : dlim f w = deriv f w := by
  refine Tendsto.limUnder_eq ?_
  have h1 := h.hasDerivAt.tendsto_slope_zero
  have h2 : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_ne_zero (by exact_mod_cast hn.ne')
  refine (h1.comp h2).congr fun n => ?_
  show ((n : ℂ)⁻¹)⁻¹ • (f (w + (n : ℂ)⁻¹) - f w) = _
  rw [inv_inv, smul_eq_mul, mul_comm]

section Meas

variable {Ω : Type} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ}

theorem measurable_liftSum (hF : ∀ w, Measurable fun ω => F ω w) (c v : ℂ) :
    Measurable fun ω => liftSum (F ω) c v := by
  refine (StronglyMeasurable.limUnder (l := atTop) (f := fun (n : ℕ) (ω : Ω) =>
    ∑ k ∈ Finset.range n, Complex.log (F ω (segPt c v n (k + 1)) / F ω (segPt c v n k))) fun n => ?_).measurable
  exact (Finset.measurable_sum _ fun k _ => Complex.measurable_log.comp ((hF _).div (hF _))).stronglyMeasurable

theorem measurable_dlim (hF : ∀ w, Measurable fun ω => F ω w) (w : ℂ) : Measurable fun ω => dlim (F ω) w := by
  refine (StronglyMeasurable.limUnder (l := atTop) (f := fun (n : ℕ) (ω : Ω) =>
    (F ω (w + (n : ℂ)⁻¹) - F ω w) * n) fun n => ?_).measurable
  exact (((hF _).sub (hF _)).mul_const _).stronglyMeasurable

end Meas

/-! ### the canonical branches of a code -/

def L1 (G : ℂ → ℂ) (j : Code) (v : ℂ) : ℂ :=
  Complex.log (j.c0 / G j.c0) + (j.2.2.2.1 : ℂ) * (2 * π * Complex.I) + liftSum (fun w => w / G w) j.c0 v

def L2 (G : ℂ → ℂ) (j : Code) (v : ℂ) : ℂ :=
  -Complex.log (dlim G j.c0) + (j.2.2.2.2 : ℂ) * (2 * π * Complex.I) - liftSum (dlim G) j.c0 v

def gfun (k s : ℝ) (G : ℂ → ℂ) (j : Code) (v : ℂ) : ℝ := chi k * (L2 G j v).im - s * (L1 G j v).im

theorem has_G {f : ℂ → ℂ} {j : Code} {P : Piece} (hP : Has f j P) : P.G f = fun w => f w / (j.R : ℂ) := by
  funext w
  simp only [Piece.G, hP.2.1]

theorem has_B {f : ℂ → ℂ} {j : Code} {P : Piece} (hP : Has f j P) : P.B = j.B := by
  obtain ⟨-, -, hc, hr, -⟩ := hP
  show ball P.c0 (P.r0 : ℝ) = ball j.c0 (j.r0 : ℝ)
  rw [hc, hr]

theorem has_L {f : ℂ → ℂ} {j : Code} {P : Piece} (hP : Has f j P) {v : ℂ} (hv : v ∈ j.B) :
    P.ℓ1 v = L1 (fun w => f w / (j.R : ℂ)) j v ∧ P.ℓ2 v = L2 (fun w => f w / (j.R : ℂ)) j v := by
  have hG := has_G hP
  have hB := has_B hP
  obtain ⟨hPok, -, -, -, h1, h2⟩ := hP
  obtain ⟨-, -, -, -, d1, d2, e1, e2⟩ := hPok
  rw [hB] at d1 d2 e1 e2
  rw [hG] at e1 e2 h1 h2
  set G : ℂ → ℂ := fun w => f w / (j.R : ℂ) with hGdef
  have hc : j.c0 ∈ j.B := mem_ball_self (lt_of_le_of_lt dist_nonneg hv)
  have hd0 : ∀ z ∈ j.B, deriv G z ≠ 0 := fun z hz => by
    rw [e2 z hz]
    exact Complex.exp_ne_zero _
  have hdl : ∀ z ∈ j.B, dlim G z = deriv G z := fun z hz =>
    dlim_eq (differentiableAt_of_deriv_ne_zero (hd0 z hz))
  have l1 := liftSum_eq (ℓ := P.ℓ1) (h := fun w => w / G w) (c := j.c0) (r := j.r0) (v := v)
    d1.continuousOn e1 hv
  have l2 := liftSum_eq (ℓ := fun z => -P.ℓ2 z) (h := dlim G) (c := j.c0) (r := j.r0) (v := v)
    d2.neg.continuousOn (fun z hz => by rw [hdl z hz]; exact (e2 z hz).symm) hv
  constructor
  · rw [L1, l1, ← h1]
    ring
  · rw [L2, l2, hdl _ hc, ← h2]
    ring

/-! ### restriction and pull back -/

theorem window_le {S T : Set ℂ} (h : S ⊆ T) : win S ≤ win T := interior_mono h

theorem restrict_restrict {S T : Set ℂ} (hS : IsOpen S) (hT : IsOpen T) (hST : S ⊆ T) (hTD : T ⊆ D) (φ : DiskField) :
    restrictField (win S) (restrictField (win T) φ) = restrictField (win S) φ := by
  have hDo : IsOpen (D : Set ℂ) := isOpen_ball
  have h1 : win S ≤ win T := window_le hST
  have h2 : win T ≤ dWin := window_le hTD
  refine DFunLike.ext _ _ fun τ => ?_
  rw [IGBlueprint.Lib.N4_7.restrictField_apply h1, IGBlueprint.Lib.N4_7.restrictField_apply h2,
    IGBlueprint.Lib.N4_7.restrictField_apply (h1.trans h2)]
  congr 1
  ext z
  rw [IGBlueprint.Lib.N4_7.asTest_apply h2, IGBlueprint.Lib.N4_7.asTest_apply h1,
    IGBlueprint.Lib.N4_7.asTest_apply (h1.trans h2)]

theorem restrict_pullAdd {S T : Set ℂ} (hS : IsOpen S) (hT : IsOpen T) (hST : S ⊆ T) {G : ℂ → ℂ} {g : ℂ → ℝ}
    (hd : DifferentiableOn ℂ G T) (hi : InjOn G T) (hm : MapsTo G T D) (hg : ContinuousOn g T) (h : DiskField) :
    restrictField (win S) (pullAdd (win T) G g h) = pullAdd (win S) G g h := by
  have eS : points (win S) = S := interior_win hS
  have eT : points (win T) = T := interior_win hT
  have eD : points dWin = D := interior_win isOpen_ball
  have h1 : win S ≤ win T := window_le hST
  obtain ⟨Q, hQs, hQr, -, hQv⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := dWin) (V := win T) (f := G)
    (b := g) (by rw [eT]; exact hd) (by rw [eT]; exact hi) (by rw [eT, eD]; exact hm) (by rw [eT]; exact hg)
  obtain ⟨Q', hQs', hQr', -, hQv'⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := dWin) (V := win S) (f := G)
    (b := g) (by rw [eS]; exact hd.mono hST) (by rw [eS]; exact hi.mono hST)
    (by rw [eS, eD]; exact hm.mono_left hST) (by rw [eS]; exact hg.mono hST)
  have hd0 : ∀ v ∈ T, deriv G v ≠ 0 := fun v hv => QuantumZipper.CA.deriv_ne_zero_of_injOn hT hd hi hv
  refine DFunLike.ext _ _ fun τ => ?_
  have hτ : ∀ z, asTest (win T) τ z = τ z := fun z => by rw [IGBlueprint.Lib.N4_7.asTest_apply h1]
  have hτ0 : ∀ z, z ∉ S → τ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hh => hz (by
      have := τ.tsupport_subset hh
      rwa [show ((win S : TopologicalSpace.Opens ℂ) : Set ℂ) = S from eS] at this)
  have key : Q (asTest (win T) τ) = Q' τ := by
    ext y
    by_cases hy : y ∈ G '' T
    · obtain ⟨v, hv, rfl⟩ := hy
      have hn : ‖deriv G v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 v hv))
      refine mul_right_cancel₀ hn ?_
      rw [hQv (asTest (win T) τ) v (by rw [eT]; exact hv), hτ]
      by_cases hvS : v ∈ S
      · rw [hQv' τ v (by rw [eS]; exact hvS)]
      · have h0 : Q' τ (G v) = 0 := image_eq_zero_of_notMem_tsupport fun hh => hvS (by
          obtain ⟨u, hu, e⟩ := hQs' τ hh
          rw [eS] at hu
          exact hi (hST hu) hv e ▸ hu)
        rw [h0, zero_mul, hτ0 v hvS]
    · have a : Q (asTest (win T) τ) y = 0 := image_eq_zero_of_notMem_tsupport fun hh => hy (by
        have := hQs (asTest (win T) τ) hh
        rwa [eT] at this)
      have b : Q' τ y = 0 := image_eq_zero_of_notMem_tsupport fun hh => hy (by
        have := hQs' τ hh
        rw [eS] at this
        exact image_mono hST this)
      rw [a, b]
  rw [IGBlueprint.Lib.N4_7.restrictField_apply h1, hQr, hQr', key]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [hτ])

/-! ### the measurable form of `relBit` -/

theorem measurable_strength (q : ℝ) : Measurable fun a : CircleWord => a.strength q := by
  have htot : Measurable fun a : CircleWord => a.total := by
    have h := IGBlueprint.Lib.N21_1Pair.measurable_wordSum (a := (id : CircleWord → CircleWord)) measurable_id
      (f := fun _ _ => (1 : ℝ)) (fun _ => measurable_const)
    refine (congrArg Measurable (funext fun a => ?_)).mp h
    simp [CircleWord.total]
  unfold CircleWord.strength
  exact measurable_const.add ((measurable_const.add htot).div_const _)

theorem rel_data (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : Measurable ℓ)
    (Φ : PlaneRecord × ℂ → ℂ) (hΦ : ChartVersion p Φ) (j : Code) (hBD : j.B ⊆ D \ {0}) :
    ∃ M : Set (Pt p), MeasurableSet M ∧ (∀ u ∈ M, RecConf (chart p Φ u) ∧ okBit p Φ j u ∧ u.2.1 ∈ radGood) ∧
      (∀ᵐ u ∂stubLaw p, RecConf (chart p Φ u) → okBit p Φ j u → u ∈ M) ∧
      ∃ Q : Set (Pt p × DiskField), MeasurableSet Q ∧ (∀ q ∈ Q, q.1 ∈ M) ∧
        ∀ u ∈ M, ∀ P, Has (chart p Φ u) j P → ∀ φ', ((u, φ') ∈ Q ↔ PRel p ℓ Φ u P φ') := by
  have hfin := finite_stubLaw p hp
  set E : Set (Pt p) := ({u | RecConf (chart p Φ u)} ∩ {u | okBit p Φ j u}) ∩ {u | u.2.1 ∈ radGood} with hE
  have hEm : NullMeasurableSet E (stubLaw p) := by
    refine NullMeasurableSet.inter (NullMeasurableSet.inter ?_ (okPart p Φ hp L hL hΦ j))
      (measurable_snd.fst measurableSet_radGood).nullMeasurableSet
    have h := confPart p Φ hp L hL hΦ
    exact (nullMeasurableSet_univ.congr (h.mono fun u hu => propext ⟨fun _ => hu, fun _ => trivial⟩))
  obtain ⟨M, hME, hM, hMae⟩ := hEm.exists_measurable_subset_ae_eq
  have hBo : IsOpen j.B := isOpen_ball
  have eV : points (win j.B) = j.B := interior_win hBo
  have hBD' : j.B ⊆ D := hBD.trans diff_subset
  have eD : points dWin = D := interior_win isOpen_ball
  set G : Pt p → ℂ → ℂ := fun u => if u ∈ M then fun v => Φ (u.1, v) / (j.R : ℂ) else id with hG
  set g : Pt p → ℂ → ℝ := fun u => if u ∈ M then gfun p.q (str p u) (fun v => Φ (u.1, v) / (j.R : ℂ)) j else 0
    with hg
  -- what a point of `M` carries
  have hM' : ∀ u ∈ M, ∃ P, Has (chart p Φ u) j P ∧ DifferentiableOn ℂ (G u) j.B ∧ InjOn (G u) j.B ∧
      MapsTo (G u) j.B D ∧ ContinuousOn (g u) j.B ∧ G u = P.G (chart p Φ u) ∧
      EqOn (g u) (fun v => chi p.q * (P.ℓ2 v).im - str p u * (P.ℓ1 v).im) j.B := by
    intro u hu
    obtain ⟨⟨hconf, P, hP⟩, -⟩ := hME hu
    have hGu : G u = P.G (chart p Φ u) := by
      rw [hG, has_G hP]
      exact if_pos hu
    have hgu : EqOn (g u) (fun v => chi p.q * (P.ℓ2 v).im - str p u * (P.ℓ1 v).im) j.B := by
      intro v hv
      have h := has_L hP hv
      simp only [hg, if_pos hu, gfun, h.1, h.2]
      rfl
    have hPB := has_B hP
    have hPok := hP.1
    obtain ⟨hR, -, hsub, hbound, d1, d2, -, -⟩ := hPok
    rw [hPB] at d1 d2
    have hRc : (P.R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    refine ⟨P, hP, ?_, ?_, ?_, ?_, hGu, hgu⟩
    · rw [hGu]
      exact (hconf.1.mono hBD).div_const _
    · rw [hGu]
      exact fun a ha b hb hab => hconf.2.1 (hBD ha) (hBD hb) ((div_left_inj' hRc).1 hab)
    · rw [hGu]
      intro v hv
      have hv' : v ∈ closedBall P.c0 (P.r0 : ℝ) := by
        rw [← hPB] at hv
        exact ball_subset_closedBall hv
      show P.G (chart p Φ u) v ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, Piece.G, norm_div, Complex.norm_natCast]
      exact (div_lt_one (by exact_mod_cast hR)).2 (hbound v hv')
    · refine ContinuousOn.congr ?_ hgu
      exact ((Complex.continuous_im.comp_continuousOn d2.continuousOn).const_smul (chi p.q)).sub
        ((Complex.continuous_im.comp_continuousOn d1.continuousOn).const_smul (str p u))
  have hGd : ∀ u, DifferentiableOn ℂ (G u) (points (win j.B)) := fun u => by
    rw [eV]
    by_cases hu : u ∈ M
    · obtain ⟨P, -, h, -⟩ := hM' u hu
      exact h
    · rw [hG]
      simp only [if_neg hu]
      exact differentiableOn_id
  have hGi : ∀ u, InjOn (G u) (points (win j.B)) := fun u => by
    rw [eV]
    by_cases hu : u ∈ M
    · obtain ⟨P, -, -, h, -⟩ := hM' u hu
      exact h
    · rw [hG]
      simp only [if_neg hu]
      exact Function.injective_id.injOn
  have hGm : ∀ u, MapsTo (G u) (points (win j.B)) (points dWin) := fun u => by
    rw [eV, eD]
    by_cases hu : u ∈ M
    · obtain ⟨P, -, -, -, h, -⟩ := hM' u hu
      exact h
    · rw [hG]
      simp only [if_neg hu]
      exact fun v hv => hBD' hv
  have hgc : ∀ u, ContinuousOn (g u) (points (win j.B)) := fun u => by
    rw [eV]
    by_cases hu : u ∈ M
    · obtain ⟨P, -, -, -, -, h, -⟩ := hM' u hu
      exact h
    · rw [hg]
      simp only [if_neg hu]
      exact continuousOn_const
  -- measurability of the family
  set F : Pt p → ℂ → ℂ := fun u v => Φ (u.1, v) / (j.R : ℂ) with hF
  have hFm : ∀ v, Measurable fun u => F u v := fun v =>
    (hΦ.1.comp (measurable_fst.prodMk measurable_const)).div_const _
  have hsm : Measurable fun u : Pt p => str p u :=
    (measurable_strength p.q).comp measurable_fst.snd.snd
  have hGmeas : ∀ z ∈ points (win j.B), Measurable fun u => G u z := by
    intro z _
    have e : (fun u => G u z) = fun u => if u ∈ M then F u z else z := by
      funext u
      simp only [hG]
      split_ifs <;> rfl
    rw [e]
    exact Measurable.ite hM (hFm z) measurable_const
  have hL1 : ∀ v, Measurable fun u => L1 (F u) j v := fun v =>
    ((Complex.measurable_log.comp (measurable_const.div (hFm _))).add_const _).add
      (measurable_liftSum (F := fun u w => w / F u w) (fun w => measurable_const.div (hFm w)) _ _)
  have hL2 : ∀ v, Measurable fun u => L2 (F u) j v := fun v =>
    ((Complex.measurable_log.comp (measurable_dlim hFm _)).neg.add_const _).sub
      (measurable_liftSum (F := fun u => dlim (F u)) (fun w => measurable_dlim hFm w) _ _)
  have hgmeas : ∀ z ∈ points (win j.B), Measurable fun u => g u z := by
    intro z _
    have e : (fun u => g u z) = fun u => if u ∈ M then gfun p.q (str p u) (F u) j z else 0 := by
      funext u
      simp only [hg]
      split_ifs <;> rfl
    rw [e]
    refine Measurable.ite hM ?_ measurable_const
    exact ((Complex.measurable_im.comp (hL2 z)).const_mul _).sub (hsm.mul (Complex.measurable_im.comp (hL1 z)))
  have hpull := IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (U := dWin) (V := win j.B) G g hGd hGi hGm
    hGmeas hgc hgmeas
  have hstub : Measurable fun u : Pt p => stubField p ℓ u.1 u.2.2 :=
    hℓ.comp (measurable_fst.snd.snd.prodMk measurable_snd.snd)
  set Q : Set (Pt p × DiskField) := {q | q.1 ∈ M ∧ restrictField (win j.B) (stubField p ℓ q.1.1 q.1.2.2) =
    pullAdd (win j.B) (G q.1) (g q.1) q.2} with hQ
  have hQm : MeasurableSet Q := by
    refine (measurable_fst hM).inter (IGBlueprint.Lib.N26_1.measurableSet_fld_eq ?_ ?_)
    · exact (IGBlueprint.Lib.N2_3R.measurable_restrictField (window_le hBD')).comp (hstub.comp measurable_fst)
    · exact hpull.comp (measurable_snd.prodMk measurable_fst)
  refine ⟨M, hM, fun u hu => ⟨(hME hu).1.1, (hME hu).1.2, (hME hu).2⟩, ?_, Q, hQm, fun q hq => hq.1,
    fun u hu P hP φ' => ⟨?_, ?_⟩⟩
  · filter_upwards [ae_stubLaw_radGood p hp L hL, hMae.mem_iff] with u hu hiff h1 h2
    exact hiff.2 ⟨⟨h1, h2⟩, hu⟩
  · rintro ⟨-, heq⟩
    obtain ⟨P1, hP1, hd, hi, hm, hc, hGu, hgu⟩ := hM' u hu
    refine rel_congr (same_of_has hP1 hP) (fun c η hsub => ?_)
    rw [has_B hP1] at hsub
    have h1 := congrArg (restrictField (win (ball c η))) heq
    change restrictField (win (ball c η)) (restrictField (win j.B) (stubField p ℓ u.1 u.2.2)) =
      restrictField (win (ball c η)) (pullAdd (win j.B) (G u) (g u) φ') at h1
    rw [restrict_restrict isOpen_ball hBo hsub hBD',
      restrict_pullAdd isOpen_ball hBo hsub hd hi hm hc] at h1
    rw [h1, ← hGu]
    refine pullAdd_congr_add _ fun z hz => ?_
    rw [interior_win isOpen_ball] at hz
    exact hgu (hsub hz)
  · intro hrel
    obtain ⟨P1, hP1, hd, hi, hm, hc, hGu, hgu⟩ := hM' u hu
    have hrel1 := rel_congr (same_of_has hP hP1) hrel
    refine ⟨hu, ?_⟩
    have h1 := hrel1 j.c0 j.r0 (by rw [has_B hP1]; exact subset_rfl)
    change restrictField (win j.B) (stubField p ℓ u.1 u.2.2) =
      pullAdd (win j.B) (P1.G (chart p Φ u)) _ φ' at h1
    show restrictField (win j.B) (stubField p ℓ u.1 u.2.2) = pullAdd (win j.B) (G u) (g u) φ'
    rw [h1, ← hGu]
    refine pullAdd_congr_add _ fun z hz => ?_
    rw [eV] at hz
    exact (hgu hz).symm

theorem relPart (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L)
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : Measurable ℓ)
    (Φ : PlaneRecord × ℂ → ℂ) (hΦ : ChartVersion p Φ) : RelPart p ℓ Φ := by
  have hfin := finite_stubLaw p hp
  intro j
  by_cases hBD : j.B ⊆ D \ {0}
  swap
  · have e : {u : Pt p | relBit p ℓ Φ j u} = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => hBD ?_
      obtain ⟨P, hP, -⟩ := hu
      rw [← has_B hP]
      exact ball_subset_closedBall.trans hP.1.2.2.1
    rw [e]
    exact MeasurableSet.empty.nullMeasurableSet
  obtain ⟨M, hM, hME, hae, Q, hQm, hQM, hQ⟩ := rel_data p hp L hL ℓ hℓ Φ hΦ j hBD
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  have hproj := IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_fibre hQm (stubLaw p)
  refine hproj.congr ?_
  filter_upwards [confPart p Φ hp L hL hΦ, hae] with u hconf hmem
  refine propext ⟨?_, ?_⟩
  · rintro ⟨φ', hφ⟩
    have hu : u ∈ M := hQM _ hφ
    obtain ⟨-, ⟨P, hP⟩, -⟩ := hME u hu
    exact ⟨P, hP, φ', (hQ u hu P hP φ').1 hφ⟩
  · rintro ⟨P, hP, φ', hrel⟩
    have hu : u ∈ M := hmem hconf ⟨P, hP⟩
    exact ⟨φ', (hQ u hu P hP φ').2 hrel⟩

end IGBlueprint.QLines.GoodNull


end Proof_GoodNullRel

noncomputable section Proof_GoodNullEx

/-! Part (ex) of piece (c): the existence of a ray clause for one index is null measurable. -/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.QLines.GoodNull

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N20_0 (PlaneRecord)
open IGBlueprint.Lib.N79_1RadialRay

local instance : BorelSpace Sph := ⟨rfl⟩
local instance : SecondCountableTopology Sph := IGBlueprint.Lib.CurveBorel.sph_secondCountable

theorem forall_ball_iff {h : unitInterval → ℂ} (hh : Continuous h) (c : ℂ) (r : ℝ) :
    (∀ σ, h σ ∈ ball c r) ↔ ∃ m : ℕ, ∀ k, dist (h (denseSeq unitInterval k)) c ≤ r - 1 / ((m : ℝ) + 1) := by
  constructor
  · intro H
    obtain ⟨σ0, -, hmax⟩ := (isCompact_univ (X := unitInterval)).exists_isMaxOn univ_nonempty
      (hh.dist (continuous_const (y := c))).continuousOn
    have h0 : dist (h σ0) c < r := mem_ball.1 (H σ0)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h0)
    refine ⟨m, fun k => ?_⟩
    have := hmax (mem_univ (denseSeq unitInterval k))
    simp only [mem_setOf_eq] at this
    linarith
  · rintro ⟨m, hm⟩ σ
    have hcl : IsClosed {σ : unitInterval | dist (h σ) c ≤ r - 1 / ((m : ℝ) + 1)} :=
      isClosed_le (hh.dist continuous_const) continuous_const
    have h1 : dist (h σ) c ≤ r - 1 / ((m : ℝ) + 1) :=
      (denseRange_denseSeq unitInterval).induction_on σ hcl hm
    have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact mem_ball.2 (by linarith)

theorem ball_subset_image_iff {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ G U)
    (hi : InjOn G U) {c0 c : ℂ} {r ε : ℝ} (hε : 0 < ε) (hsub : closedBall c0 r ⊆ U) :
    ball c ε ⊆ G '' ball c0 r ↔ c ∈ G '' ball c0 r ∧ ∀ v ∈ sphere c0 r, ε ≤ dist (G v) c := by
  constructor
  · intro H
    refine ⟨H (mem_ball_self hε), fun v hv => ?_⟩
    by_contra hlt
    obtain ⟨v', hv', e⟩ := H (mem_ball.2 (not_le.1 hlt))
    have := hi (hsub (ball_subset_closedBall hv')) (hsub (sphere_subset_closedBall hv)) e
    rw [this, mem_ball] at hv'
    rw [mem_sphere] at hv
    linarith
  · rintro ⟨hc, hs⟩
    have hbU : ball c0 r ⊆ U := ball_subset_closedBall.trans hsub
    have hW : IsOpen (G '' ball c0 r) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨z, hz, rfl⟩
      have han := hd.analyticAt (hU.mem_nhds (hbU hz))
      rw [← han.hasStrictDerivAt.map_nhds_eq (QuantumZipper.CA.deriv_ne_zero_of_injOn hU hd hi (hbU hz))]
      exact image_mem_map (isOpen_ball.mem_nhds hz)
    have hK : IsClosed (G '' closedBall c0 r) :=
      ((isCompact_closedBall c0 r).image_of_continuousOn (hd.continuousOn.mono hsub)).isClosed
    refine (convex_ball c ε).isPreconnected.subset_of_closure_inter_subset hW
      ⟨c, mem_ball_self hε, hc⟩ ?_
    rintro y ⟨hy, hyb⟩
    obtain ⟨v, hv, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hK hy
    rcases lt_or_eq_of_le (mem_closedBall.1 hv) with h | h
    · exact ⟨v, mem_ball.2 h, rfl⟩
    · exact absurd (mem_ball.1 hyb) (not_lt.2 (hs v (mem_sphere.2 h)))

theorem measurable_liftSum₂ {Ω : Type} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ}
    (hF : Measurable fun q : Ω × ℂ => F q.1 q.2) (c : ℂ) :
    Measurable fun q : Ω × ℂ => liftSum (F q.1) c q.2 := by
  refine (StronglyMeasurable.limUnder (l := atTop) (f := fun (n : ℕ) (q : Ω × ℂ) =>
    ∑ k ∈ Finset.range n, Complex.log (F q.1 (segPt c q.2 n (k + 1)) / F q.1 (segPt c q.2 n k))) fun n => ?_).measurable
  have h : ∀ n k, Measurable fun q : Ω × ℂ => F q.1 (segPt c q.2 n k) := fun n k => by
    have hs : Measurable fun q : Ω × ℂ => segPt c q.2 n k := by
      simp only [segPt]
      fun_prop
    exact hF.comp (measurable_fst.prodMk hs)
  exact (Finset.measurable_sum _ fun k _ => Complex.measurable_log.comp ((h _ _).div (h _ _))).stronglyMeasurable

theorem ofFun_eq_ofRaw (f : ℝ → Sph) (r : RawCurve) (h : ∀ σ : unitInterval, r σ = f σ) :
    Curve.ofFun f = Curve.ofRaw r := by
  unfold Curve.ofFun
  congr 1
  refine ContinuousMap.ext fun σ => ?_
  rw [h]
  exact Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u = f u) ⟨r, h⟩ σ

theorem measurable_rays (p : PairParameters) (hp : p.good) (hpg : PlaneGraph (.flow p.q 0 0)) (c : ℂ)
    (δ η ε β : ℝ) (z₀ : ℂ) (hz : z₀ ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (hD : ball c ε ⊆ D)
    (hβ : ∀ ζ ∈ ball c ε, 0 < (ζ * Complex.exp (-(β : ℂ) * Complex.I)).re) :
    Measurable fun q : Pt p × DiskField =>
      ray p.q (str p q.1) β (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z₀ q.2 := by
  have hq : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hex : ∃ F : Fld (around (win (ball c η)) z₀) → Curve, Measurable F ∧
      ∀ᵐ x ∂exitJoint (.flow p.q 0 0) (fun _ => 0) (around (win (ball c δ)) z₀) (around (win (ball c ε)) z₀),
        F (restrictField (around (win (ball c η)) z₀) x.2) = x.1.exitPath (around (win (ball c δ)) z₀) := by
    obtain ⟨F, hF, -, hae⟩ := IGBlueprint.Lib.N79_1.ray_member_of_planeGraph p.q hq hpg c z₀ hz h1 h2
    exact ⟨F, hF, hae⟩
  have hF := (Classical.epsilon_spec hex).1
  have hO : points (win (ball c η)) = ball c η := interior_win isOpen_ball
  have eD : points dWin = D := interior_win isOpen_ball
  have hηD : ball c η ⊆ D := (ball_subset_ball h2.le).trans hD
  have hcont : ContinuousOn (argAt β) (ball c η) := by
    have e : argAt β = fun ζ => β + Complex.arg (ζ * Complex.exp (-(β : ℂ) * Complex.I)) := rfl
    rw [e]
    refine continuousOn_const.add fun ζ hζ => ?_
    have h := hβ ζ (ball_subset_ball h2.le hζ)
    exact ((Complex.continuousAt_arg (Or.inl h)).comp (f := fun u => u * Complex.exp (-(β : ℂ) * Complex.I))
      (by fun_prop)).continuousWithinAt
  have hstr : Measurable fun u : Pt p => str p u := (measurable_strength p.q).comp measurable_fst.snd.snd
  have hpull := IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (U := dWin) (V := win (ball c η))
    (fun _ : Pt p => id) (fun u ζ => str p u * argAt β ζ) (fun _ => differentiableOn_id) (fun _ => injOn_id _)
    (fun _ v hv => by rw [hO] at hv; rw [eD]; exact hηD hv) (fun _ _ => measurable_const)
    (fun u => by rw [hO]; exact continuousOn_const.mul hcont) (fun _ _ => hstr.mul_const _)
  have hmv : Measurable (moveField (U := win (ball c η)) (around (win (ball c η)) z₀) z₀ 0) := by
    refine IGBlueprint.Lib.N25_1.measurable_moveField z₀ 0 fun v hv => ?_
    rw [IGBlueprint.Lib.N79_1.around_disc, IGBlueprint.Lib.N79_1.points_disc, mem_ball, dist_eq_norm] at hv
    rw [hO, mem_ball, dist_eq_norm]
    rwa [show v + z₀ - c = v - (c - z₀) by ring]
  have htr : Measurable fun a : Curve => a.map (translate z₀) :=
    IGBlueprint.Lib.N26_3Fin.measurable_mapCurve (IGBlueprint.Lib.N30_2Trace.continuous_translate z₀)
  have hsw : Measurable fun q : Pt p × DiskField => (q.2, q.1) := measurable_snd.prodMk measurable_fst
  have hmain : Measurable ((fun x : Fld dWin × Pt p =>
      pullAdd (win (ball c η)) id (fun ζ => str p x.2 * argAt β ζ) x.1) ∘ fun q : Pt p × DiskField => (q.2, q.1)) :=
    Measurable.comp hpull hsw
  have hall := Measurable.comp htr (Measurable.comp hF (Measurable.comp hmv hmain))
  refine Eq.subst (motive := Measurable) (funext fun q => ?_) hall
  simp only [Function.comp_apply]
  unfold ray
  trace_state
  rfl

theorem exPart (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (hpg : PlaneGraph (.flow p.q 0 0))
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : Measurable ℓ) (w : ℕ → ℂ)
    (Φ : PlaneRecord × ℂ → ℂ) (hΦ : ChartVersion p Φ) : ExPart p ℓ w Φ := by
  have hfin := finite_stubLaw p hp
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  rintro ⟨j, e, κ, a', b'⟩
  set C : Prop := κ.2.2.1 < κ.2.2.2.1 ∧ κ.2.2.2.1 < κ.ε ∧ ball κ.c (κ.ε : ℝ) ⊆ D ∧
    ∀ ζ ∈ ball κ.c (κ.ε : ℝ), 0 < (ζ * Complex.exp (-((κ.2.2.2.2.2 : ℝ) : ℂ) * Complex.I)).re with hCdef
  have hnec : ∀ u, exBit p ℓ w Φ (j, e, κ, a', b') u → j.B ⊆ D \ {0} ∧ C := by
    rintro u ⟨P, hP, φ', -, a, b, h1, h2, h3, -, -, -, -, -, -, -, -, h12, -⟩
    have hPB := has_B hP
    obtain ⟨⟨hR, -, hsub, hbound, -⟩, hPR, -⟩ := hP
    refine ⟨?_, h1, h2, ?_, h12⟩
    · rw [← hPB]
      exact ball_subset_closedBall.trans hsub
    · refine h3.trans ?_
      rintro _ ⟨v, hv, rfl⟩
      show P.G (chart p Φ u) v ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, Piece.G, norm_div, Complex.norm_natCast]
      exact (div_lt_one (by exact_mod_cast hR)).2 (hbound v (ball_subset_closedBall hv))
  by_cases hBC : j.B ⊆ D \ {0} ∧ C
  swap
  · have he : {u : Pt p | exBit p ℓ w Φ (j, e, κ, a', b') u} = ∅ :=
      eq_empty_of_forall_notMem fun u hu => hBC (hnec u hu)
    rw [he]
    exact MeasurableSet.empty.nullMeasurableSet
  obtain ⟨hBD, hδη, hηε, hDc, hβ⟩ := hBC
  have hδη' : (κ.2.2.1 : ℝ) < κ.2.2.2.1 := by exact_mod_cast hδη
  have hηε' : (κ.2.2.2.1 : ℝ) < (κ.ε : ℝ) := by exact_mod_cast hηε
  obtain ⟨M, hM, hME, hae, Q, hQm, hQM, hQ⟩ := rel_data p hp L hL ℓ hℓ Φ hΦ j hBD
  set G : Pt p → ℂ → ℂ := fun u v => Φ (u.1, v) / (j.R : ℂ) with hG
  have hΦm : Measurable fun q : Pt p × ℂ => Φ (q.1.1, q.2) := hΦ.1.comp (measurable_fst.fst.prodMk measurable_snd)
  have hGm : Measurable fun q : Pt p × ℂ => G q.1 q.2 := hΦm.div_const _
  have hfacts : ∀ u ∈ M, ∃ P, Has (chart p Φ u) j P ∧ 0 < j.R ∧ closedBall j.c0 (j.r0 : ℝ) ⊆ D \ {0} ∧
      DifferentiableOn ℂ (G u) (D \ {0}) ∧ InjOn (G u) (D \ {0}) := by
    intro u hu
    obtain ⟨hconf, ⟨P, hP⟩, -⟩ := hME u hu
    have hP' := hP
    obtain ⟨⟨hR, -, hsub, -⟩, hPR, hc, hr, -⟩ := hP'
    have hR' : 0 < j.R := hPR ▸ hR
    have hRc : (j.R : ℂ) ≠ 0 := by exact_mod_cast hR'.ne'
    refine ⟨P, hP, hR', ?_, hconf.1.div_const _, fun x hx y hy hxy =>
      hconf.2.1 hx hy ((div_left_inj' hRc).1 hxy)⟩
    rw [hc, hr] at hsub
    exact hsub
  -- the image condition
  set B1 : Set (Pt p) := {u | u ∈ M ∧ ball κ.c (κ.ε : ℝ) ⊆ G u '' j.B} with hB1
  have hB1m : NullMeasurableSet B1 (stubLaw p) := by
    by_cases hε : (0 : ℝ) < (κ.ε : ℝ)
    swap
    · have he : B1 = M := by
        ext u
        refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        rw [ball_eq_empty.2 (not_lt.1 hε)]
        exact empty_subset _
      rw [he]
      exact hM.nullMeasurableSet
    have h1 : NullMeasurableSet {u : Pt p | ∃ v, (u, v) ∈ {q : Pt p × ℂ | q.1 ∈ M ∧ q.2 ∈ j.B ∧ G q.1 q.2 = κ.c}}
        (stubLaw p) := by
      refine IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_fibre ?_ (stubLaw p)
      exact (measurable_fst hM).inter ((measurable_snd isOpen_ball.measurableSet).inter
        (measurableSet_eq_fun hGm measurable_const))
    have h2 : NullMeasurableSet {u : Pt p | ∀ v ∈ sphere j.c0 (j.r0 : ℝ), (κ.ε : ℝ) ≤ dist (G u v) κ.c}
        (stubLaw p) :=
      null_all (P := fun (u : Pt p) v => (κ.ε : ℝ) ≤ dist (G u v) κ.c) _
        (measurableSet_le measurable_const (hGm.dist measurable_const)) isClosed_sphere.measurableSet
    refine (hM.nullMeasurableSet.inter (h1.inter h2)).congr (Eventually.of_forall fun u => propext ?_)
    change (u ∈ M ∧ (∃ v, u ∈ M ∧ v ∈ j.B ∧ G u v = κ.c) ∧
      ∀ v ∈ sphere j.c0 (j.r0 : ℝ), (κ.ε : ℝ) ≤ dist (G u v) κ.c) ↔
      (u ∈ M ∧ ball κ.c (κ.ε : ℝ) ⊆ G u '' j.B)
    refine and_congr_right fun hu => ?_
    obtain ⟨-, -, -, hsub, hd, hi⟩ := hfacts u hu
    unfold Code.B
    rw [ball_subset_image_iff isOpen_punct hd hi hε hsub]
    exact and_congr_left' ⟨fun ⟨v, _, hv, h⟩ => ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ => ⟨v, hu, hv, h⟩⟩
  -- whether the base point lies in the piece
  set E1 : Set (Pt p) := {u | ∃ v, (u, v) ∈ {q : Pt p × ℂ | q.1 ∈ M ∧ q.2 ∈ j.B ∧ Φ (q.1.1, q.2) = w κ.1}} with hE1
  have hE1m : NullMeasurableSet E1 (stubLaw p) := by
    refine IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_fibre ?_ (stubLaw p)
    exact (measurable_fst hM).inter ((measurable_snd isOpen_ball.measurableSet).inter
      (measurableSet_eq_fun hΦm measurable_const))
  have hpts : ∀ u ∈ M, ∀ P, Has (chart p Φ u) j P →
      P.pts (chart p Φ u) w κ.1 = if u ∈ E1 then w κ.1 / (j.R : ℂ) else 0 := by
    intro u hu P hP
    have hBD' : P.B ⊆ D \ {0} := (has_B hP).symm ▸ hBD
    have hinj : InjOn (chart p Φ u) (D \ {0}) := (hME u hu).1.2.1
    have hE : u ∈ E1 ↔ ∃ v ∈ P.B, chart p Φ u v = w κ.1 := by
      rw [has_B hP]
      exact ⟨fun ⟨v, _, hv, h⟩ => ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ => ⟨v, hu, hv, h⟩⟩
    unfold Piece.pts diskPts
    by_cases h : u ∈ E1
    · obtain ⟨v, hv, hfv⟩ := hE.1 h
      have him : w κ.1 ∈ chart p Φ u '' (D \ {0}) := ⟨v, hBD' hv, hfv⟩
      have hinv : Function.invFunOn (chart p Φ u) (D \ {0}) (w κ.1) = v :=
        hinj (Function.invFunOn_mem him) (hBD' hv) ((Function.invFunOn_eq him).trans hfv.symm)
      rw [if_pos h, if_pos him, hinv, if_pos hv, has_G hP]
      exact congrArg (· / (j.R : ℂ)) hfv
    · rw [if_neg h]
      refine if_neg fun hmem => h (hE.2 ?_)
      by_cases him : w κ.1 ∈ chart p Φ u '' (D \ {0})
      · rw [if_pos him] at hmem
        exact ⟨_, hmem, Function.invFunOn_eq him⟩
      · rw [if_neg him] at hmem
        exact absurd rfl (hBD' hmem).2
  -- the tip stays in the piece
  set d : ℕ → unitInterval := denseSeq unitInterval with hd
  set tm : ℝ × ℝ → unitInterval → ℝ≥0 := fun ab σ => (ab.1 + (ab.2 - ab.1) * σ).toNNReal with htm
  set S : Set (Pt p × ℝ × ℝ) := {x | x.1 ∈ M ∧
    ∃ m : ℕ, ∀ k, dist (tipT (x.1.2.1, tm x.2 (d k))) j.c0 ≤ (j.r0 : ℝ) - 1 / ((m : ℝ) + 1)} with hS
  have htmm : ∀ σ : unitInterval, Measurable fun x : Pt p × ℝ × ℝ => tipT (x.1.2.1, tm x.2 σ) := fun σ =>
    measurable_tipT.comp (measurable_fst.snd.fst.prodMk (Measurable.real_toNNReal (by fun_prop)))
  have hSm : MeasurableSet S := by
    refine (measurable_fst hM).inter ?_
    have he : {x : Pt p × ℝ × ℝ | ∃ m : ℕ, ∀ k, dist (tipT (x.1.2.1, tm x.2 (d k))) j.c0 ≤
        (j.r0 : ℝ) - 1 / ((m : ℝ) + 1)} = ⋃ m : ℕ, ⋂ k : ℕ, {x | dist (tipT (x.1.2.1, tm x.2 (d k))) j.c0 ≤
        (j.r0 : ℝ) - 1 / ((m : ℝ) + 1)} := by
      ext x
      simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    refine (congrArg MeasurableSet he).mpr ?_
    exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun k =>
      measurableSet_le ((htmm (d k)).dist measurable_const) measurable_const
  have htipc : ∀ u ∈ M, ∀ ab : ℝ × ℝ, Continuous fun σ => tipT (u.2.1, tm ab σ) := by
    intro u hu ab
    have hr := (hME u hu).2.2
    have hA := allGen_of_radGood hr
    have h0 : IGBlueprint.Lib.RadSew.shiftW u.2.1.W 0 = u.2.1.W := by
      funext s
      simp [IGBlueprint.Lib.RadSew.shiftW]
    have hc : Continuous (radialTip u.2.1.W) := h0 ▸ hA.tip 0
    have e : (fun σ => tipT (u.2.1, tm ab σ)) = fun σ => radialTip u.2.1.W (tm ab σ) :=
      funext fun σ => tipT_eq hr _
    rw [e]
    exact hc.comp (continuous_real_toNNReal.comp (by fun_prop))
  have hSiff : ∀ u ∈ M, ∀ ab : ℝ × ℝ, ((u, ab) ∈ S ↔ ∀ σ, tipT (u.2.1, tm ab σ) ∈ j.B) := by
    intro u hu ab
    unfold Code.B
    rw [forall_ball_iff (htipc u hu ab)]
    exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
  -- the path as a curve
  have hrawc : ∀ x ∈ S, Continuous fun σ : unitInterval => pt (G x.1 (tipT (x.1.2.1, tm x.2 σ))) := by
    intro x hx
    have hu : x.1 ∈ M := hx.1
    obtain ⟨-, -, -, -, hdG, -⟩ := hfacts x.1 hu
    exact OnePoint.continuous_coe.comp (hdG.continuousOn.comp_continuous (htipc _ hu _)
      fun σ => hBD ((hSiff _ hu _).1 hx σ))
  set A : Pt p × ℝ × ℝ → Curve := fun x => if h : x ∈ S then Curve.ofRaw ⟨_, hrawc x h⟩ else default with hA
  have hAm : Measurable A := by
    rw [hA]
    refine Measurable.dite (f := fun z : S => Curve.ofRaw ⟨_, hrawc z.1 z.2⟩) ?_ measurable_const hSm
    refine (IGBlueprint.Lib.CurveBorel.continuous_ofRaw).measurable.comp (ContinuousMap.measurable_iff_eval.2 fun σ => ?_)
    have h1 : Measurable fun x : Pt p × ℝ × ℝ => pt (G x.1 (tipT (x.1.2.1, tm x.2 σ))) :=
      OnePoint.continuous_coe.measurable.comp (hGm.comp (measurable_fst.prodMk (htmm σ)))
    exact h1.comp measurable_subtype_coe
  -- the angle
  set Gv : Pt p × ℂ → ℂ := fun q => L1 (G q.1) j q.2 with hGv
  have hGvm : Measurable Gv := by
    have h1 : Measurable fun q : Pt p × ℂ => Complex.log (j.c0 / G q.1 j.c0) :=
      Complex.measurable_log.comp (measurable_const.div (hGm.comp (measurable_fst.prodMk measurable_const)))
    have h2 := measurable_liftSum₂ (F := fun (u : Pt p) v => v / G u v) (measurable_snd.div hGm) j.c0
    exact (h1.add_const _).add h2
  set ang : Pt p × ℝ → ℝ := fun x => coverA (x.1.2.1, x.2.toNNReal) -
    (Gv (x.1, tipT (x.1.2.1, x.2.toNNReal))).im with hang
  have hangm : Measurable ang := by
    have h1 : Measurable fun x : Pt p × ℝ => (x.1.2.1, x.2.toNNReal) :=
      measurable_fst.snd.fst.prodMk measurable_snd.real_toNNReal
    exact (measurable_coverA.comp h1).sub (Complex.measurable_im.comp
      (hGvm.comp (measurable_fst.prodMk (measurable_tipT.comp h1))))
  -- the projected set for a fixed base point
  let R : ℂ → Pt p × DiskField → Curve := fun z₀ q => ray p.q (str p q.1) (κ.2.2.2.2.2 : ℝ)
    (win (ball κ.c (κ.2.2.1 : ℝ))) (win (ball κ.c (κ.2.2.2.1 : ℝ))) (win (ball κ.c (κ.ε : ℝ))) z₀ q.2
  let T : ℂ → Set (Pt p × DiskField × ℝ × ℝ × ℝ × ℝ) := fun z₀ => {x |
    (x.1, x.2.1) ∈ Q ∧ 0 < x.2.2.1 ∧ x.2.2.1 < a' ∧ (b' : ℝ) < x.2.2.2.1 ∧ x.2.2.2.1 - x.2.2.1 < e ∧
    tipT (x.1.2.1, x.2.2.1.toNNReal) ∈ j.B ∧ (x.1, x.2.2.1, x.2.2.2.1) ∈ S ∧
    |(κ.2.2.2.2.2 : ℝ) - ang (x.1, x.2.2.1)| < e ∧ x.2.2.2.2.1 ∈ unitInterval ∧
    x.2.2.2.2.2 ∈ Icc x.2.2.2.2.1 1 ∧
    (R z₀ (x.1, x.2.1)).part x.2.2.2.2.1 x.2.2.2.2.2 = A (x.1, x.2.2.1, x.2.2.2.1)}
  set X : ℂ → Set (Pt p) := fun z₀ => {u | z₀ ∈ ball κ.c (κ.2.2.1 : ℝ) ∧ ∃ y, (u, y) ∈ T z₀} with hX
  have hXm : ∀ z₀, NullMeasurableSet (X z₀) (stubLaw p) := by
    intro z₀
    by_cases hz : z₀ ∈ ball κ.c (κ.2.2.1 : ℝ)
    swap
    · have he : X z₀ = ∅ := eq_empty_of_forall_notMem fun u hu => hz hu.1
      rw [he]
      exact MeasurableSet.empty.nullMeasurableSet
    have he : X z₀ = {u | ∃ y, (u, y) ∈ T z₀} := by
      ext u
      exact and_iff_right hz
    rw [he]
    refine IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_fibre ?_ (stubLaw p)
    have hR : Measurable (R z₀) := measurable_rays p hp hpg κ.c _ _ _ _ z₀ hz hδη' hηε' hDc hβ
    have hu : Measurable fun x : Pt p × DiskField × ℝ × ℝ × ℝ × ℝ => x.1 := measurable_fst
    have ha : Measurable fun x : Pt p × DiskField × ℝ × ℝ × ℝ × ℝ => x.2.2.1 := measurable_snd.snd.fst
    have hb : Measurable fun x : Pt p × DiskField × ℝ × ℝ × ℝ × ℝ => x.2.2.2.1 := measurable_snd.snd.snd.fst
    have hs : Measurable fun x : Pt p × DiskField × ℝ × ℝ × ℝ × ℝ => x.2.2.2.2.1 :=
      measurable_snd.snd.snd.snd.fst
    have ht : Measurable fun x : Pt p × DiskField × ℝ × ℝ × ℝ × ℝ => x.2.2.2.2.2 :=
      measurable_snd.snd.snd.snd.snd
    have huf : Measurable fun x : Pt p × DiskField × ℝ × ℝ × ℝ × ℝ => (x.1, x.2.1) := hu.prodMk measurable_snd.fst
    refine MeasurableSet.inter (huf hQm) (MeasurableSet.inter (measurableSet_lt measurable_const ha)
      (MeasurableSet.inter (measurableSet_lt ha measurable_const)
      (MeasurableSet.inter (measurableSet_lt measurable_const hb)
      (MeasurableSet.inter (measurableSet_lt (hb.sub ha) measurable_const)
      (MeasurableSet.inter ?_ (MeasurableSet.inter ((hu.prodMk (ha.prodMk hb)) hSm)
      (MeasurableSet.inter ?_ (MeasurableSet.inter (hs measurableSet_Icc)
      (MeasurableSet.inter ?_ ?_)))))))))
    · exact (measurable_tipT.comp (hu.snd.fst.prodMk ha.real_toNNReal)) isOpen_ball.measurableSet
    · exact measurableSet_lt (measurable_const.sub (hangm.comp (hu.prodMk ha))).norm measurable_const
    · exact (measurableSet_le hs ht).inter (measurableSet_le ht measurable_const)
    · exact measurableSet_eq_fun (IGBlueprint.Lib.CurveMeas.measurable_part.comp
        ((hR.comp huf).prodMk (hs.prodMk ht))) (hAm.comp (hu.prodMk (ha.prodMk hb)))
  -- on a point of `M` the clause is read from `T`
  have key : ∀ u ∈ M, ∀ P, Has (chart p Φ u) j P → ∀ (φ' : DiskField) (a b : ℝ),
      ((u, φ') ∈ Q ∧ Inner p w Φ u P φ' e κ a' b' a b) ↔
      (ball κ.c (κ.ε : ℝ) ⊆ G u '' j.B ∧ P.pts (chart p Φ u) w κ.1 ∈ ball κ.c (κ.2.2.1 : ℝ) ∧
        ∃ s t : ℝ, (u, φ', a, b, s, t) ∈ T (P.pts (chart p Φ u) w κ.1)) := by
    intro u hu P hP φ' a b
    have hr := (hME u hu).2.2
    have hPB := has_B hP
    have hPG : P.G (chart p Φ u) = G u := has_G hP
    have htip : ∀ t : ℝ≥0, radialTip u.2.1.W t = tipT (u.2.1, t) := fun t => (tipT_eq hr t).symm
    have hall : (∀ σ ∈ Icc (0 : ℝ) 1, radialTip u.2.1.W (a + (b - a) * σ).toNNReal ∈ P.B) ↔ (u, a, b) ∈ S := by
      rw [hSiff u hu (a, b), hPB]
      exact ⟨fun h σ => htip _ ▸ h σ σ.2, fun h σ hσ => (htip _).symm ▸ h ⟨σ, hσ⟩⟩
    have hang' : tipT (u.2.1, a.toNNReal) ∈ j.B → P.angle u.2.1 a.toNNReal = ang (u, a) := by
      intro h
      unfold Piece.angle
      rw [htip, (has_L hP h).1]
      simp only [hang, hGv, coverA_eq hr, hG]
      rfl
    have hpath : (u, a, b) ∈ S →
        (Curve.ofFun fun s => pt (P.path (chart p Φ u) u.2.1 (a + (b - a) * s).toNNReal)) = A (u, a, b) := by
      intro h
      simp only [hA, dif_pos h]
      refine ofFun_eq_ofRaw _ _ fun σ => ?_
      show pt (G u (tipT (u.2.1, tm (a, b) σ))) = _
      unfold Piece.path
      rw [hPG, htip]
    unfold Inner
    simp only [hPG]
    constructor
    · rintro ⟨hq, -, -, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, h13⟩
      have h9S := hall.1 h10
      rw [htip, hPB] at h9
      rw [hang' h9] at h11
      rw [hpath h9S] at h13
      obtain ⟨s, hs, t, ht, hst⟩ := h13
      rw [hPB] at h3
      exact ⟨h3, h4, s, t, hq, h5, h6, h7, h8, h9, h9S, h11, hs, ht, hst⟩
    · rintro ⟨h3, h4, s, t, hq, h5, h6, h7, h8, h9, h9S, h11, hs, ht, hst⟩
      rw [← hang' h9] at h11
      refine ⟨hq, hδη, hηε, hPB.symm ▸ h3, h4, h5, h6, h7, h8, (htip _).symm ▸ hPB.symm ▸ h9, hall.2 h9S,
        h11, hβ, ?_⟩
      rw [hpath h9S]
      exact ⟨s, hs, t, ht, hst⟩
  have hfinal : NullMeasurableSet (B1 ∩ (E1 ∩ X (w κ.1 / (j.R : ℂ)) ∪ E1ᶜ ∩ X 0)) (stubLaw p) :=
    hB1m.inter ((hE1m.inter (hXm _)).union (hE1m.compl.inter (hXm _)))
  refine hfinal.congr ?_
  filter_upwards [confPart p Φ hp L hL hΦ, hae] with u hconf hmem
  have hsplit : ∀ P : Piece, u ∈ M → Has (chart p Φ u) j P →
      (u ∈ E1 ∩ X (w κ.1 / (j.R : ℂ)) ∪ E1ᶜ ∩ X 0 ↔ u ∈ X (P.pts (chart p Φ u) w κ.1)) := by
    intro P hu hP
    rw [hpts u hu P hP]
    by_cases h : u ∈ E1
    · simp [h]
    · simp [h]
  refine propext ⟨?_, ?_⟩
  · rintro ⟨hB, hEX⟩
    have hu : u ∈ M := hB.1
    obtain ⟨P, hP, -⟩ := hfacts u hu
    obtain ⟨hz, ⟨φ', a, b, s, t⟩, hy⟩ := (hsplit P hu hP).1 hEX
    have hq : (u, φ') ∈ Q := hy.1
    have h := (key u hu P hP φ' a b).2 ⟨hB.2, hz, s, t, hy⟩
    exact ⟨P, hP, φ', (hQ u hu P hP φ').1 hq, a, b, h.2⟩
  · rintro ⟨P, hP, φ', hrel, a, b, hin⟩
    have hu : u ∈ M := hmem hconf ⟨P, hP⟩
    have h := (key u hu P hP φ' a b).1 ⟨(hQ u hu P hP φ').2 hrel, hin⟩
    obtain ⟨hb, hz, s, t, hy⟩ := h
    exact ⟨⟨hu, hb⟩, (hsplit P hu hP).2 ⟨hz, (φ', a, b, s, t), hy⟩⟩

end IGBlueprint.QLines.GoodNull


end Proof_GoodNullEx

namespace IGBlueprint.QLines

open IGBlueprint.Lib.N20_0 (PlaneRecord)

section StubChart

open IGBlueprint.Lib.N79_1ChartClause IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1RadialRay

/-- **piece (c)** -/
theorem stub_goodNull (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (hpg : PlaneGraph (.flow p.q 0 0))
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (hℓ : LiftRead p L ℓ)
    (Φ : PlaneRecord × ℂ → ℂ) (hΦ : ChartVersion p Φ) :
    StubGoodNull p ℓ (TopologicalSpace.denseSeq ℂ) Φ := by
  have hfin := IGBlueprint.QLines.GoodNull.finite_stubLaw p hp
  exact IGBlueprint.QLines.GoodNull.goodNull_of_parts p ℓ _ Φ hΦ.1
    (IGBlueprint.QLines.GoodNull.tipPart p hp L hL) (IGBlueprint.QLines.GoodNull.confPart p Φ hp L hL hΦ)
    (IGBlueprint.QLines.GoodNull.formPart p ℓ _ Φ) (IGBlueprint.QLines.GoodNull.okPart p Φ hp L hL hΦ)
    (IGBlueprint.QLines.GoodNull.relPart p hp L hL ℓ hℓ.1 Φ hΦ)
    (IGBlueprint.QLines.GoodNull.exPart p hp L hL hpg ℓ hℓ.1 _ Φ hΦ)


end StubChart

end IGBlueprint.QLines
