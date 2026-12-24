import IGBlueprint.Lib.N79_1DlvSur
import IGBlueprint.Lib.N79_1DlvRst
import IGBlueprint.Lib.N79_1DkrEnd
import IGBlueprint.Lib.N79_1DltEvt
import IGBlueprint.Lib.N79_1DltGeo

/-!
# Node 79.1, line 2 of a grown cut: the rest of line 2 of `I` is line 2 of `J`

`tail_all`: from `SideStep`, `DiskStep`, `ChordStep`, `TowerStep`, almost surely, where line 1 of both cuts lands in its receiver. The rest of line 1 is `remainderFull_first`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dlv

open IGBlueprint N79_1Rul
open IGBlueprint.Root79Tail (Grown Closes)
open IGBlueprint.Root79Transport (Good Reads GrownAt Continues)
open IGBlueprint.Lib.N79_1Dlt (Rd IsRd isRd_of_closes isRd_unique ex_code finiteCurves)

attribute [local instance] N22_1Fin.fldStd

variable {p : PairParameters} {I J : AnnularCut}

/-- Line 2 of `J` is the rest of line 2 of `I`. -/
def Tail (p : PairParameters) (I J : AnnularCut) (h : Fld I.window) (f : ℂ → ℂ) : Prop :=
  ∃ T₀ ∈ Ico (0 : ℝ) 1, (I.experiment p h).2.part T₀ 1 = (J.experiment p (restrictField J.window h)).2.map (read f) ∧
    (I.experiment p h).2.run T₀ = read f (J.start true)

/-- What is known almost surely given `J`. -/
structure Known (p : PairParameters) (I J : AnnularCut) (s : ℝ) (h : Fld I.window) : Prop where
  inI : (I.experiment p h).1.finish ∈ I.receive false → Lines p I h
  inJ : (J.experiment p (restrictField J.window h)).1.finish ∈ J.receive false → Lines p J (restrictField J.window h)
  grown : I.grownIn p h s J
  rest : ∀ A T, I.lineBefore p h false A → GrownAt I A T J → ∀ Φ, Reads I (A.part 0 T) J Φ →
    ∀ H, J.graphAt p (restrictField J.window h) false H → ∃ G, I.graphAt p h false G ∧ Continues I J Φ G H

theorem off_edge {X : Curve} (h : X.firstTime J.oneEdge = 1) : ∀ t ∈ Ico (0 : ℝ) 1, X.run t ∉ J.oneEdge := fun t ht hm => by
  have := N15_3G1Cut.firstTime_le (⟨ht.1, ht.2.le⟩ : t ∈ Icc (0 : ℝ) 1) hm
  rw [h] at this
  exact absurd ht.2 (not_lt.2 this)

/-- The lines 1 of one known field are in the situation `Rest`. -/
theorem rest_of_known (gI : Good p I) (mJ : J.marked) (sJ : J.separated) {s : ℝ} {h : Fld I.window} (k : Known p I J s h)
    (rI : (I.experiment p h).1.finish ∈ I.receive false) (rJ : (J.experiment p (restrictField J.window h)).1.finish ∈ J.receive false) :
    ∃ A T Φ Φc, Rest I J A (I.experiment p h).1 (J.experiment p (restrictField J.window h)).1 T Φ Φc := by
  have LI := k.inI rI
  have LJ := k.inJ rJ
  obtain ⟨A, hA, ho, -, -, -, -, T, hT, hst, Φ, hΦ⟩ := k.grown
  have g : Grown I J A T Φ := ⟨gI.1, gI.2.1, mJ, sJ, ho, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, hT, hst, hΦ⟩
  obtain ⟨Φc, hc⟩ := Root79Tail.phiBar I J A T Φ g
  obtain ⟨G, hG, ⟨T₀, hT₀, e⟩, lim⟩ := k.rest A T hA ⟨hT, hst, Φ, hΦ⟩ Φ hΦ _ LJ.one
  have eG : G = (I.experiment p h).1 := LI.uniq false _ _ hG LI.one
  rw [eG] at e lim
  refine ⟨A, T, Φ, Φc, g, hc, LI.pre false _ _ hA LI.one, ⟨T₀, hT₀, ?_⟩, ⟨_, LI.ord⟩, ⟨_, LJ.ord⟩, LI.one.2.2.2.2.1, LJ.one.2.2.2.2.1⟩
  exact rest_of_phys g hc hT₀ LI.one.1 LI.one.2.2.2.2.1 (off_edge LI.one.2.2.2.1) LI.thin1 LJ.one.1 LJ.one.2.2.2.2.1 (off_edge LJ.one.2.2.2.1) LJ.thin1
    LJ.one.2.2.1 e lim

theorem read_congr {f g : ℂ → ℂ} (mJ : 0 < J.modulus) (h : EqOn f g (Root79Tail.closedStrip J.modulus)) : EqOn (read f) (read g) (lid J) := by
  rw [lid_eq J mJ]
  rintro _ ⟨z, hz, rfl⟩
  exact congrArg pt (h hz)

theorem start_lid (mJ : 0 < J.modulus) : J.start true ∈ lid J := by
  rw [lid_eq J mJ]
  refine ⟨_, ?_, rfl⟩
  show ((((if true then J.force else J.driver) : ℝ) : ℂ) * Complex.I).re ∈ Icc 0 J.modulus
  simp [mJ.le]

theorem Tail.congr {f g : ℂ → ℂ} {h : Fld I.window} (mJ : 0 < J.modulus) (e : EqOn f g (Root79Tail.closedStrip J.modulus))
    (tr : (J.experiment p (restrictField J.window h)).2.trace ⊆ lid J) (H : Tail p I J h f) : Tail p I J h g := by
  obtain ⟨T₀, hT, h1, h2⟩ := H
  have h3 := read_congr mJ e
  exact ⟨T₀, hT, h1.trans (N79_1Dlt.map_congr' (h3.mono tr)), h2.trans (h3 (start_lid mJ))⟩

/-- The event that line 2 of `J`, read by `f`, is the rest of line 2 of `I`. -/
def event (p : PairParameters) (I J : AnnularCut) (f : ℂ → ℂ) : Set (Fld I.window) :=
  {h | (J.experiment p (restrictField J.window h)).2 ∈ finiteCurves ∧
    (I.experiment p h).2.part ((I.experiment p h).2.firstTime {read f (J.start true)}) 1 =
      (J.experiment p (restrictField J.window h)).2.map (fun q => pt (f (value q)))} ∩
    {h | (I.experiment p h).2.firstTime {read f (J.start true)} ∈ Ico (0 : ℝ) 1}

theorem tail_of_event {f : ℂ → ℂ} {h : Fld I.window} (e : h ∈ event p I J f) : Tail p I J h f := by
  obtain ⟨⟨-, h1⟩, h2⟩ := e
  refine ⟨_, h2, h1, ?_⟩
  have h3 : ¬ Disjoint (I.experiment p h).2.trace {read f (J.start true)} := fun hd => by
    have h4 : (I.experiment p h).2.firstTime {read f (J.start true)} = 1 :=
      N2_9.firstTime_eq_one fun u hu => disjoint_left.1 hd (N17_2Chart.rep_mem_trace _ u) hu
    have h5 : (I.experiment p h).2.firstTime {read f (J.start true)} < 1 := h2.2
    exact h5.ne h4
  exact N4_6ClosedHit.first_hits isClosed_singleton h3

theorem event_of_tail {f : ℂ → ℂ} {h : Fld I.window} (mJ : 0 < J.modulus) (hs : (I.experiment p h).2.Simple)
    (tr : (J.experiment p (restrictField J.window h)).2.trace ⊆ lid J) (H : Tail p I J h f) : h ∈ event p I J f := by
  obtain ⟨T₀, hT, h1, h2⟩ := H
  have h3 : (I.experiment p h).2.firstTime {read f (J.start true)} = T₀ := by
    rw [← h2]; exact N79_1RulMov.first_eq hs ⟨hT.1, hT.2.le⟩
  refine ⟨⟨fun h4 => pole_lid mJ (tr h4), ?_⟩, ?_⟩
  · rw [h3]; exact h1
  · show (I.experiment p h).2.firstTime {read f (J.start true)} ∈ Ico (0 : ℝ) 1
    rw [h3]; exact hT

theorem first_meas {Ω : Type} [MeasurableSpace Ω] {A : Ω → Curve} (hA : Measurable A) (x : Sph) : Measurable fun ω => (A ω).firstTime {x} := by
  exact (N2_9.measurable_firstTime (U := {x}) isClosed_singleton).comp hA

section
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

theorem pair_meas {Ω : Type} [MeasurableSpace Ω] {A C : Ω → Curve} (hA : Measurable A) (hC : Measurable C) (x : Sph) (f : Rd) :
    MeasurableSet ({ω | C ω ∈ finiteCurves ∧ (A ω).part ((A ω).firstTime {x}) 1 = (C ω).map (fun q => pt (f (value q)))} ∩
      {ω | (A ω).firstTime {x} ∈ Ico (0 : ℝ) 1}) := by
  have hT : Measurable fun ω => (A ω).firstTime {x} := first_meas hA x
  exact (N79_1Dlt.meas_image (N79_1Dlt.measurable_part' hA hT measurable_const) hC (measurable_const (a := f))).inter (hT measurableSet_Ico)
end

theorem event_meas (f : Rd) {μ : Measure (Fld I.window)} (h1 : AEMeasurable (I.experiment p) μ)
    (h2 : AEMeasurable (fun h => J.experiment p (restrictField J.window h)) μ) : NullMeasurableSet (event p I J f) μ :=
  ((measurable_snd.comp_aemeasurable h1).prodMk (measurable_snd.comp_aemeasurable h2)).nullMeasurableSet_preimage
    (pair_meas (A := fun x : Curve × Curve => x.1) (C := fun x => x.2) measurable_fst measurable_snd (read f (J.start true)) f)

/-- **The rest of line 2 of `I` is line 2 of `J`**, almost surely where line 1 of both cuts lands in its receiver. -/
theorem tail_all (hS : SideStep) (hD : DiskStep) (hC : ChordStep) (hW : TowerStep) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (I : AnnularCut) (gI : Good p I) (s : ℝ) (hs : s ∈ Ioo 0 I.modulus)
    (K : AnnularCut → Measure (Fld I.window)) (hK : Given (I.gaussian p) (I.unselectedGrowth p s) id K) :
    ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked → J.modulus = s →
      HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated →
      ∀ᵐ h ∂K J, (I.experiment p h).1.finish ∈ I.receive false → (J.experiment p (restrictField J.window h)).1.finish ∈ J.receive false →
        Lines p I h ∧ Lines p J (restrictField J.window h) ∧
          ∀ A T Φ Φc, Grown I J A T Φ → Closes I J Φ Φc → Tail p I J h Φc := by
  have lI := hL I gI.1 gI.2.1
  have mI : 0 < I.modulus := gI.1.2.2.2.1
  obtain ⟨K₁, hK₁⟩ := version_ex hp gI.1 lI
  have X₁ := moves_ae hp hL gI.1 gI.2.1 gI.2.2 hK₁
  have grows : I.grows p s (I.unselectedGrowth p s) := lI.2.2.2.2.2 s hs
  have : Nonempty AnnularCut := ⟨I⟩
  filter_upwards [hW p hp hL I gI s hs K hK K₁ hK₁ _ X₁, IGBlueprint.Root79Transport.fiber_given hK, IGBlueprint.Root79Transport.ae_given hK grows.2.1,
    IGBlueprint.Root79Transport.ae_given hK (lines_ae hp hL gI.1 gI.2.1 gI.2.2), IGBlueprint.Root79Transport.ae_given hK lI.1.1.ae_eq_mk,
    N79_1Dkf.remainderFull_first p hp hL I gI s hs K hK] with J tow feq fgrow fI fm rem
  intro hJ hJs hlaw sJ
  have mJ : 0 < J.modulus := hJ.2.2.2.1
  have fib : ∀ᵐ h ∂K J, I.grownIn p h s J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  by_cases hne : (K J) = 0
  · rw [hne, ae_zero]; exact Filter.eventually_bot
  have : (ae (K J)).NeBot := ae_neBot.2 hne
  have ho : J.outer = I.outer := by
    obtain ⟨h, A, -, hc⟩ := fib.exists
    exact hc.1
  have gJ : Good p J := ⟨hJ, sJ, by rw [ho]; exact gI.2.2⟩
  have lJ := hL J hJ sJ
  obtain ⟨K₂, hK₂⟩ := version_ex hp hJ lJ
  have X₂ := (moves_ae hp hL hJ sJ gJ.2.2 hK₂).and (frame_ae hp hL hJ sJ gJ.2.2)
  have fJ : ∀ᵐ h ∂K J, (J.experiment p (restrictField J.window h)).1.finish ∈ J.receive false → Lines p J (restrictField J.window h) := by
    have base := lines_ae hp hL hJ sJ gJ.2.2
    rw [← hlaw.2] at base
    exact ae_of_ae_map hlaw.1 base
  have known : ∀ᵐ h ∂K J, Known p I J s h := by
    filter_upwards [fI, fJ, fib, rem hJ hJs hlaw sJ] with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, fun A T hA hg Φ hΦ => (h4 A T hA hg Φ hΦ).2⟩
  by_cases hex : ∃ A T Φ Φc, Grown I J A T Φ ∧ Closes I J Φ Φc
  swap
  · filter_upwards [known] with h k r1 r2
    exact ⟨k.inI r1, k.inJ r2, fun A T Φ Φc g c => absurd ⟨A, T, Φ, Φc, g, c⟩ hex⟩
  obtain ⟨A₀, T₀, Φ₀, Φ₁, g₀, c₀⟩ := hex
  obtain ⟨f, hf⟩ := ex_code mJ.le c₀.cont
  have uni : ∀ A T Φ Φc, Grown I J A T Φ → Closes I J Φ Φc → EqOn f Φc (Root79Tail.closedStrip J.modulus) := fun A T Φ Φc g c w hw =>
    (hf hw).trans (isRd_unique gI.1 mJ (isRd_of_closes mJ g₀.reads c₀) (isRd_of_closes mJ g.reads c) hw)
  have eI : AEMeasurable (I.experiment p) (K J) := ⟨_, lI.1.1.measurable_mk, fm⟩
  have eJ : AEMeasurable (fun h => J.experiment p (restrictField J.window h)) (K J) := by
    have h1 := lJ.1.1
    rw [← hlaw.2] at h1
    exact h1.comp_aemeasurable hlaw.1
  have main := tow hJ hJs hlaw sJ K₂ hK₂ _ X₂ {h | Known p I J s h} (event p I J f) known (event_meas f eI eJ) (by
    intro B C mB mC pB law hN
    have : (ae (K₁ B)).NeBot := ae_neBot.2 pB.ne_zero
    obtain ⟨h₀, k₀, b₀, d₀, r₀, q₀⟩ := hN.exists
    obtain ⟨A, T, Φ, Φc, R⟩ := rest_of_known gI hJ sJ k₀ (b₀.symm ▸ r₀) (d₀.symm ▸ q₀)
    rw [b₀, d₀] at R
    have seen : ∀ᵐ h ∂K₁ B, Seen p I J B C h ∧ Lines p J (restrictField J.window h) := by
      filter_upwards [hN] with h h1
      obtain ⟨k, b, d, r, q⟩ := h1
      have LI := k.inI (b.symm ▸ r)
      have LJ := k.inJ (d.symm ▸ q)
      refine ⟨⟨?_, LI.two.2.2.2.2.1, LJ.two, LJ.thin2, fun L hL => d ▸ LJ.stay L hL⟩, LJ⟩
      have h2 : I.experiment p h = (B, (I.experiment p h).2) := Prod.ext b rfl
      exact h2 ▸ LI.ord
    filter_upwards [kernel_tail hS hD hC hp gI.2.2 R r₀ q₀ pB law mB mC.1 mC.2 (seen.mono fun h h1 => h1.1), seen] with h h1 h2
    have tr : (J.experiment p (restrictField J.window h)).2.trace ⊆ lid J := h2.1.graphJ.2.2.2.2.1
    refine event_of_tail mJ (h2.1.ordI.1 true).1 tr (Tail.congr mJ (uni A T Φ Φc R.grown R.closes).symm tr h1))
  filter_upwards [main, known] with h h1 k r1 r2
  have LJ := k.inJ r2
  exact ⟨k.inI r1, LJ, fun A T Φ Φc g c => Tail.congr mJ (uni A T Φ Φc g c) LJ.two.2.2.2.2.1 (tail_of_event (h1 r1 r2))⟩

end IGBlueprint.Lib.N79_1Dlv
