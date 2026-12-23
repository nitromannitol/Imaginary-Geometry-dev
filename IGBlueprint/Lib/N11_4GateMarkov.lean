import IGBlueprint.Lib.N11_4GateFin
import IGBlueprint.Rectangles
import IGBlueprint.Lib.N14_4ChartLaw
import IGBlueprint.Lib.N15_4FinStop
import IGBlueprint.Lib.N11_3FinMkvB
import IGBlueprint.Lib.N10_6Stop
import IGBlueprint.Lib.N7_3FinThin
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N5_2Ready
import IGBlueprint.Lib.N14_2FinReturn
import IGBlueprint.Lib.N6_4Retime
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N10_7Later
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N12_1FinRef

/-!
# Node 11.4, step S6: the domain Markov property at the two gates

The two clauses `markov₁`, `markov₂` of `Stroke.ValidW`. Laws only, no labels.

**Gate `w` (`markov₁`).** `gate_markov`: cut the chord of `d` at the first hit of the closed set
`Z`, on the chords which go on after that hit (`c.through Z ≠ c`). On the cuts in `A` (all ending
in `Z`) the law of (cut, rest) is the law of the cut times one kernel `L`, and `L u` is the law of
the chord in the slit data `gateData k d Z u`.

The restriction `c.through Z ≠ c` is needed: a ready word which is not legal (a force point of
weight `-3` on the right, `d.f` onto a disc with closure in `half`, `Z = d.f '' [2, 3]`) has with
positive probability a chord which ends at its threshold inside `Z`, and no ready word starts
there. For a legal word the restriction changes nothing, since `d.goal ∉ Z`.

**Gate near `G` (`markov₂`).** `prefix_markov`: the same for a prefix stop and a ready word.
`joint_rest`: if the laws of (cut, tail) depend measurably on a parameter `u`, then `condKernel`
is one kernel, jointly measurable in `(u, cut)`, which for almost every `u` is the slit law.

**Proof.** A word which is ready but not legal has stages of finite lifetime, so `restart_live`
does not apply; `prefix_core` of `Lib.N11_4GateFin` restarts before the lifetime. To write `L` as
a kernel of the cut `u = d.f ∘ y` one needs `y` back from `u`, measurably. The cuts are simple
curves from `0` whose interior points are dense in them; `d.f` is continuous on the closed
half-plane, injective on the open one, and its boundary values miss `d.region`. So equal images
give equal traces, hence equal curves, and a measurable map which is injective on a set carrying
the law has a measurable left inverse (Lusin–Souslin).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Gate

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N8_2Fin (Pre ae_stage)
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)

local notation "I" => unitInterval

/-- The law of the half-plane path cut at the first hit of the gate, read in the chart. -/
def gateCut (k : ℝ) (d : ChordData) (Z : Set Sph) : Measure Curve :=
  ((chordal k d.w).restrict (setStop (closure half ∩ d.f ⁻¹' Z)).live).map
    (setStop (closure half ∩ d.f ⁻¹' Z)).cut

/-- A measurable way from the cut chord back to the half-plane path. -/
def gateBack (k : ℝ) (d : ChordData) (Z : Set Sph) : Curve → Curve :=
  Classical.epsilon fun B : Curve → Curve => Measurable B ∧
    ∀ᵐ y ∂gateCut k d Z, B (mapOnTrace (closure half) d.f y) = y

/-- **The slit data after the cut chord `u`.** -/
def gateData (k : ℝ) (d : ChordData) (Z : Set Sph) (u : Curve) : ChordData :=
  ⟨segWord d.w (gateBack k d Z u), d.f ∘ segChart (gateBack k d Z u)⟩

/-- **The domain Markov property at the first hit of a gate.** -/
def GateMarkov : Prop :=
  ∀ (k : ℝ), ordinary k → ∀ (d : ChordData), d.good → d.w.ready →
    ∀ (Z : Set Sph), IsClosed Z → Z ⊆ half → d.launch ∉ Z → d.goal ∉ Z →
    ∃ L : Kernel Curve Curve, IsFiniteKernel L ∧
      (∀ A : Set Curve, MeasurableSet A → (∀ u ∈ A, u.finish ∈ Z) →
        ((d.law k).restrict ((fun c => c.through Z) ⁻¹' A ∩ {c | c.through Z ≠ c})).map
            (fun c => (c.through Z, c.after (c.through Z))) =
          (((d.law k).restrict ((fun c => c.through Z) ⁻¹' A ∩ {c | c.through Z ≠ c})).map fun c => c.through Z) ⊗ₘ L) ∧
      ∀ᵐ u ∂(((d.law k).restrict {c | (c.through Z).finish ∈ Z ∧ c.through Z ≠ c}).map fun c => c.through Z),
        L u = (gateData k d Z u).law k ∧ (gateData k d Z u).good ∧ (d.w.legal → (gateData k d Z u).w.legal) ∧
        (gateData k d Z u).w.ready ∧ (gateData k d Z u).launch = u.finish ∧
        (gateData k d Z u).goal = d.goal ∧
        ∀ (N : ℕ) (B : ℝ), d.bounded N B → (gateData k d Z u).bounded N B

/-- **The strong Markov property of a chordal law at a prefix stop.** -/
def PrefixMarkov : Prop :=
  ∀ (k : ℝ), ordinary k → ∀ (w : Word), w.ready → ∀ (S : PrefixStop), S.Valid → c0 ∉ S.hits →
    ∃ L : Kernel Curve Curve, IsFiniteKernel L ∧
      ((chordal k w).restrict S.live).map (fun c => (S.cut c, S.tail c)) =
        (((chordal k w).restrict S.live).map S.cut) ⊗ₘ L ∧
      ∀ᵐ y ∂(((chordal k w).restrict S.live).map S.cut),
        L y = chordIn (segChart y) k (segWord w y)

/-- **One kernel for a family of restarts**, jointly measurable in the parameter and the cut. -/
def JointRest : Prop :=
  ∀ (U : Type) [MeasurableSpace U] (k : ℝ), ordinary k → ∀ (w : U → Word)
    (S : U → PrefixStop) (κ : Kernel U (Curve × Curve)) [IsFiniteKernel κ] (μ : Measure U),
    (∀ᵐ u ∂μ, (w u).ready ∧ (S u).Valid ∧ c0 ∉ (S u).hits ∧
      κ u = ((chordal k (w u)).restrict (S u).live).map fun c => ((S u).cut c, (S u).tail c)) →
    ∀ᵐ u ∂μ,
      κ u = (((chordal k (w u)).restrict (S u).live).map (S u).cut) ⊗ₘ
        κ.condKernel.comap (Prod.mk u) measurable_prodMk_left ∧
      ∀ᵐ y ∂(((chordal k (w u)).restrict (S u).live).map (S u).cut),
        κ.condKernel (u, y) = chordIn (segChart y) k (segWord (w u) y)

/-! ### A measurable way back -/

/-- A measurable map between standard Borel spaces which is injective on a set carrying a
measure has a measurable left inverse for that measure. -/
theorem exists_back {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty X] {ν : Measure X} {Φ : X → Y} (hΦ : Measurable Φ)
    {G : Set X} (hG : InjOn Φ G) (hae : ∀ᵐ x ∂ν, x ∈ G) :
    ∃ B : Y → X, Measurable B ∧ ∀ᵐ x ∂ν, B (Φ x) = x := by
  have h0 : ν (toMeasurable ν Gᶜ) = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 hae
  set G0 : Set X := (toMeasurable ν Gᶜ)ᶜ with hG0
  have hG0m : MeasurableSet G0 := (measurableSet_toMeasurable _ _).compl
  have hsub : G0 ⊆ G := fun x hx => by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  haveI : StandardBorelSpace G0 := hG0m.standardBorel
  have hF : MeasurableEmbedding (fun x : G0 => Φ x) :=
    (hΦ.comp measurable_subtype_coe).measurableEmbedding
      fun a b e => Subtype.ext (hG (hsub a.2) (hsub b.2) e)
  obtain ⟨B, hB, hcomp⟩ := hF.exists_measurable_extend (g := ((↑) : G0 → X)) measurable_subtype_coe
    (fun _ => inferInstance : Y → Nonempty X)
  refine ⟨B, hB, ?_⟩
  have : ∀ᵐ x ∂ν, x ∈ G0 := compl_mem_ae_iff.2 h0
  filter_upwards [this] with x hx
  exact congrFun hcomp ⟨x, hx⟩

/-! ### Images of curves by a chart determine the curves -/

/-- Simple curves from the origin whose visits of the half-plane are dense in them, even after
one point is removed. -/
def Inner : Set Curve :=
  {c | c.Simple ∧ c.start = pt 0 ∧ ∀ z : Sph, c.trace ⊆ closure ((c.trace ∩ half) \ {z})}

theorem inner_closed {c : Curve} (hc : c ∈ Inner) : c.trace ⊆ closure half := fun _ hp =>
  closure_mono (sdiff_subset.trans inter_subset_right) (hc.2.2 pole hp)

/-- Simple curves with the same trace and the same start end at the same point. -/
theorem finish_of_trace {a b : Curve} (ha : a.Simple) (hb : b.Simple) (hst : a.start = b.start)
    (htr : a.trace = b.trace) : a.finish = b.finish := by
  have hai := IGBlueprint.Lib.N7_1C.injective_rep ha
  have hbi := IGBlueprint.Lib.N7_1C.injective_rep hb
  have hr : range a.rep = range b.rep := by
    rw [← IGBlueprint.Lib.N7_1C.trace_eq_range, ← IGBlueprint.Lib.N7_1C.trace_eq_range]; exact htr
  have hex : ∀ x, ∃ y, b.rep y = a.rep x := fun x => by
    have : a.rep x ∈ range b.rep := hr ▸ mem_range_self x
    exact this
  choose φ hφ using hex
  have hbe := (b.rep.continuous.isClosedEmbedding hbi).isEmbedding
  have hφc : Continuous φ := by
    refine hbe.continuous_iff.2 ?_
    rw [show b.rep ∘ φ = a.rep from funext hφ]
    exact a.rep.continuous
  have hφi : Function.Injective φ := fun x y e => hai (by rw [← hφ, ← hφ, e])
  have hφ0 : φ 0 = 0 :=
    hbi (by rw [hφ, IGBlueprint.Lib.N7_1C.rep_zero, IGBlueprint.Lib.N7_1C.rep_zero]; exact hst)
  have h1 : φ 1 = 1 := by
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x, φ x = 1 := by
      have : b.rep 1 ∈ range a.rep := hr.symm ▸ mem_range_self _
      obtain ⟨x, hx⟩ := this
      exact ⟨x, hbi (by rw [hφ, hx])⟩
    have hx1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 fun e => hne (by
      have e1 : (1 : I) = x := Subtype.ext e.symm
      exact (congrArg φ e1).trans hx)
    set ψ : ℝ → ℝ := fun t => (φ (projIcc 0 1 zero_le_one t) : ℝ) with hψ
    have hψc : Continuous ψ := continuous_subtype_val.comp (hφc.comp continuous_projIcc)
    have h0 : ψ 0 = 0 := by
      have e : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_of_mem _ ⟨le_rfl, zero_le_one⟩
      simp only [hψ, e, hφ0]; rfl
    have hxx : ψ x = 1 := by
      simp only [hψ, projIcc_val, hx]; rfl
    have hmem : (φ 1 : ℝ) ∈ Icc (ψ 0) (ψ x) := by rw [h0, hxx]; exact (φ 1).2
    obtain ⟨z, hz, e⟩ := intermediate_value_Icc x.2.1 hψc.continuousOn hmem
    have hzI : z ∈ I := ⟨hz.1, hz.2.trans x.2.2⟩
    have h2 : projIcc (0 : ℝ) 1 zero_le_one z = 1 := hφi (Subtype.ext e)
    rw [projIcc_of_mem _ hzI] at h2
    have h3 : z = 1 := congrArg Subtype.val h2
    linarith [hz.2]
  show a.run 1 = b.run 1
  rw [← IGBlueprint.Lib.N7_1C.rep_one, ← IGBlueprint.Lib.N7_1C.rep_one, ← hφ 1, h1]

theorem eq_of_trace {a b : Curve} (ha : a.Simple) (hb : b.Simple) (hst : a.start = b.start)
    (htr : a.trace = b.trace) : a = b :=
  IGBlueprint.Lib.N6_4.eq_of_trace ha hb htr hst (finish_of_trace ha hb hst htr)

/-- The domain of a good chord misses the boundary values of its chart. -/
theorem boundary_off {d : ChordData} (hd : d.good) {q : Sph} (hq : q ∈ closure half)
    (hqh : q ∉ half) (hqp : q ≠ pole) : d.f q ∉ d.region := by
  have hpole : pole ∉ d.region := fun h => by
    obtain ⟨z, -, hz⟩ := hd.2.2 h
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hqp
  have him : 0 ≤ z.im := IGBlueprint.Lib.N10_7.im_nonneg_of_mem_closure_half hq
  have h0 : z.im = 0 := by
    refine le_antisymm (not_lt.1 fun h => hqh ?_) him
    exact ⟨z, h, rfl⟩
  have e : (pt z : Sph) = realPt z.re := by
    unfold realPt
    exact congrArg pt (Complex.ext (by simp) (by simpa using h0))
  change d.f (pt z) ∉ d.region
  rw [e]
  by_cases h : d.f (realPt z.re) = pole
  · rw [h]; exact hpole
  · exact IGBlueprint.Lib.N14_2Fin.boundary_notMem hpole hd.2.1 h

theorem trace_sub_of_map {d : ChordData} (hd : d.good) {c c' : Curve} (hc : c ∈ Inner)
    (hc' : c' ∈ Inner) (h : c.map d.f = c'.map d.f) : c.trace ⊆ c'.trace := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hf : ContinuousOn d.f (closure half) := hd.2.1.2
  have hbij := hd.2.1.1.2.2.1
  have hz0 : ∃ z0 : Sph, ∀ z ∈ half, d.f z = d.f pole → z = z0 := by
    by_cases h : ∃ z ∈ half, d.f z = d.f pole
    · obtain ⟨z0, hz0, e⟩ := h
      exact ⟨z0, fun z hz e' => hbij.injOn hz hz0 (e'.trans e.symm)⟩
    · exact ⟨pt 0, fun z hz e => (h ⟨z, hz, e⟩).elim⟩
  obtain ⟨z0, hz0⟩ := hz0
  have himg : d.f '' c.trace = d.f '' c'.trace := by
    rw [← (IGBlueprint.Lib.N17_2Chart.map_eq hK (inner_closed hc) hf).trans rfl |> fun _ =>
      IGBlueprint.Lib.N19_2.trace_map_eq (inner_closed hc) hf,
      ← IGBlueprint.Lib.N19_2.trace_map_eq (inner_closed hc') hf, h]
  have hclosed : IsClosed c'.trace := (IGBlueprint.Lib.N19_2.isCompact_trace c').isClosed
  refine (hc.2.2 z0).trans (closure_minimal (fun z hz => ?_) hclosed)
  obtain ⟨⟨hzt, hzh⟩, hzne⟩ := hz
  obtain ⟨z', hz', e⟩ := himg ▸ mem_image_of_mem d.f hzt
  have hzr : d.f z ∈ d.region := mem_image_of_mem _ hzh
  by_cases hz'h : z' ∈ half
  · rw [hbij.injOn hzh hz'h e.symm]; exact hz'
  by_cases hz'p : z' = pole
  · rw [hz'p] at e
    exact (hzne (hz0 z hzh e.symm)).elim
  exact (boundary_off hd (inner_closed hc' hz') hz'h hz'p (e ▸ hzr)).elim

theorem map_injOn {d : ChordData} (hd : d.good) : InjOn (mapOnTrace (closure half) d.f) Inner := by
  intro c hc c' hc' h
  rw [mapOnTrace_apply (inner_closed hc), mapOnTrace_apply (inner_closed hc')] at h
  exact eq_of_trace hc.1 hc'.1 (hc.2.1.trans hc'.2.1.symm)
    (Subset.antisymm (trace_sub_of_map hd hc hc' h) (trace_sub_of_map hd hc' hc h.symm))

/-! ### The cuts of a stage -/

/-- The part of a trace in the half-plane, one point removed, is dense in it. -/
theorem dense_part {a : Stage} (hP : Pre a) {t : ℝ≥0} (ht : 0 < t) (htl : (t : ℝ≥0∞) < a.life) (z : Sph)
    {S : Set Sph} (hS : ∀ s < t, pt (a.η s) ∈ half → pt (a.η s) ∈ S) :
    ∀ s ≤ t, pt (a.η s) ∈ closure ((S ∩ half) \ {z}) := by
  intro s hs
  have hη : Continuous a.η := IGBlueprint.Lib.N2_5.continuous_eta_of_generated hP.gen
  set D : Set ℝ≥0 := Iio t ∩ a.η ⁻¹' QuantumZipper.H with hD
  have hDo : IsOpen D := isOpen_Iio.inter (QuantumZipper.isOpen_H.preimage hη)
  set T : Set ℝ≥0 := {s | pt (a.η s) ≠ z} with hT
  have hlt : ∀ q ∈ D, (q : ℝ≥0∞) < a.life := fun q hq =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (le_of_lt hq.1)) htl
  have hTd : D ⊆ closure (D ∩ T) := by
    by_cases h : ∃ p ∈ D, pt (a.η p) = z
    · obtain ⟨p, hpD, hp⟩ := h
      refine ((dense_compl_singleton p).open_subset_closure_inter hDo).trans (closure_mono ?_)
      rintro q ⟨hqD, hqp⟩
      refine ⟨hqD, fun e => hqp ?_⟩
      exact hP.inj (hlt q hqD) (hlt p hpD) (OnePoint.coe_injective (e.trans hp.symm))
    · refine Subset.trans ?_ subset_closure
      exact fun q hq => ⟨hq, fun e => h ⟨q, hq, e⟩⟩
  have h1 : s ∈ closure D := by
    have := IGBlueprint.Lib.N10_6.dense_interior hP.gen hP.cont hP.zero ht htl ⟨zero_le, hs⟩
    exact closure_mono (fun q hq => (⟨hq.1, hq.2⟩ : q ∈ D)) this
  have h2 : s ∈ closure (D ∩ T) := closure_minimal hTd isClosed_closure h1
  have hc : Continuous fun s => (pt (a.η s) : Sph) := OnePoint.continuous_coe.comp hη
  refine closure_mono ?_ (image_closure_subset_closure_image hc (mem_image_of_mem _ h2))
  rintro _ ⟨q, ⟨⟨hqt, hqH⟩, hqT⟩, rfl⟩
  have hh : (pt (a.η q) : Sph) ∈ half := ⟨a.η q, hqH, rfl⟩
  exact ⟨⟨hS q hqt hh, hh⟩, hqT⟩

theorem inner_segment {a : Stage} (hP : Pre a) {t : ℝ≥0} (ht : 0 < t) (htl : (t : ℝ≥0∞) < a.life) :
    a.segment t ∈ Inner := by
  have hη : Continuous a.η := IGBlueprint.Lib.N2_5.continuous_eta_of_generated hP.gen
  have hc : ContinuousOn (fun u : ℝ => (pt (a.η ((t : ℝ) * u).toNNReal) : Sph)) I :=
    (OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp (by fun_prop)))).continuousOn
  have hlt : ∀ u ∈ I, ((((t : ℝ) * u).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := fun u hu => by
    refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) htl
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right t.coe_nonneg hu.2
  refine ⟨?_, ?_, fun z p hp => ?_⟩
  · refine IGBlueprint.Lib.N11_3Fin.simple_ofFun hc fun u hu v hv e => ?_
    have h1 := hP.inj (hlt u hu) (hlt v hv) (OnePoint.coe_injective e)
    have ht' : (0 : ℝ) < t := ht
    rw [Real.toNNReal_eq_toNNReal_iff (mul_nonneg ht'.le hu.1) (mul_nonneg ht'.le hv.1)] at h1
    exact mul_left_cancel₀ ht'.ne' h1
  · unfold Stage.segment
    rw [IGBlueprint.Lib.N4_3Rep.start_ofFun hc]
    have h0 : a.η 0 = 0 := by
      obtain ⟨⟨h0, -, -⟩, -⟩ := hP.gen
      exact h0
    simp [h0]
  have htr := IGBlueprint.Lib.N4_6PrefixGeom.trace_segment_generated hP.gen t
  rw [htr] at hp ⊢
  obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := hp
  exact dense_part (S := pt '' a.track t) hP ht htl z
    (fun q hq _ => ⟨a.η q, ⟨q, ⟨zero_le, hq.le⟩, rfl⟩, rfl⟩) s hs.2

/-! ### The strong Markov property at a prefix stop -/

/-- **The strong Markov property of a chordal law at a prefix stop.** -/
theorem prefix_markov : PrefixMarkov := by
  intro k hk w hw S hS h0
  obtain ⟨L, hL, he, hae, -⟩ := prefix_core hk hw hS h0 (Q := fun _ => True)
    (Eventually.of_forall fun _ _ _ _ => trivial)
  exact ⟨L, hL, he, hae.mono fun y h => h.1⟩

/-- **One kernel for a family of restarts**, jointly measurable in the parameter and the cut. -/
theorem joint_rest : JointRest := by
  intro U _ k hk w S κ _ μ h
  filter_upwards [h] with u ⟨hw, hS, h0, he⟩
  obtain ⟨L, hL, heq, hae0, hGm⟩ := prefix_core hk hw hS h0 (Q := fun _ => True)
    (Eventually.of_forall fun _ _ _ _ => trivial)
  have hae := hae0.mono fun y h => h.1
  set ν := ((chordal k (w u)).restrict (S u).live).map (S u).cut with hν
  haveI := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  set cK := κ.condKernel.comap (Prod.mk u) measurable_prodMk_left with hcK
  have h1 : κ u = ν ⊗ₘ L := he.trans heq
  have hfst : (κ u).fst = ν := by
    rw [he, Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (hS.2.1.aemeasurable.prodMk hGm)]
    rfl
  have h2 : κ u = ν ⊗ₘ cK := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    conv_lhs => rw [← Kernel.disintegrate κ κ.condKernel]
    rw [Kernel.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht, Kernel.fst_apply]
    change ∫⁻ b in s, κ.condKernel (u, b) t ∂(κ u).fst = _
    rw [hfst]
    rfl
  refine ⟨h2, ?_⟩
  haveI := hL
  have e1 := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (ρ := κ u) L
    (by rw [hfst]; exact h1)
  have e2 := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (ρ := κ u) cK
    (by rw [hfst]; exact h2)
  rw [hfst] at e1 e2
  filter_upwards [e1, e2, hae] with y a b c
  change cK y = _
  rw [b, ← a, c]

/-! ### The first hit of a gate, for a chord in a chart -/

theorem good_congr {d e : ChordData} (hw : e.w = d.w) (h : EqOn e.f d.f (closure half)) (hd : d.good) :
    e.good := by
  have hh : EqOn e.f d.f half := h.mono subset_closure
  have hr : e.region = d.region := hh.image_eq
  obtain ⟨h1, ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩, h3⟩ := hd
  refine ⟨hw ▸ h1, ⟨⟨a1, hr ▸ a2, hr ▸ a3.congr hh.symm, a4.congr hh, fun z hz hp => ?_⟩, a6.congr h⟩,
    hr ▸ h3⟩
  have hn : {v : ℂ | pt v ∈ half} ∈ 𝓝 z := by
    have e1 : {v : ℂ | (pt v : Sph) ∈ half} = QuantumZipper.H := by
      ext v
      exact ⟨fun ⟨q, hq, eq⟩ => OnePoint.coe_injective eq ▸ hq, fun hv => ⟨v, hv, rfl⟩⟩
    rw [e1]
    refine QuantumZipper.isOpen_H.mem_nhds ?_
    have : z ∈ {v : ℂ | (pt v : Sph) ∈ half} := hz
    rwa [e1] at this
  have hev : localCoord e.f =ᶠ[𝓝 z] localCoord d.f := by
    filter_upwards [hn] with v hv
    simp only [localCoord, Function.comp_apply, hh hv]
  rw [hh hz] at hp
  exact (a5 z hz hp).congr_of_eventuallyEq hev

/-- A cut path is the path of a word stage at a positive time. -/
def StageOf (w : Word) (y : Curve) : Prop :=
  ∃ (c : Stage) (t : ℝ≥0), c ∈ GoodSt ∧ c ∈ IGBlueprint.Lib.StrongMarkov.wordM w ∧ 0 < t ∧
    segWord w y = c.reword w t ∧ y = c.segment t

/-- `GateMarkov`, together with the stage of which the cut path is the segment. -/
theorem gate_markov_stage : ∀ (k : ℝ), ordinary k → ∀ (d : ChordData), d.good → d.w.ready →
    ∀ (Z : Set Sph), IsClosed Z → Z ⊆ half → d.launch ∉ Z → d.goal ∉ Z →
    ∃ L : Kernel Curve Curve, IsFiniteKernel L ∧
      (∀ A : Set Curve, MeasurableSet A → (∀ u ∈ A, u.finish ∈ Z) →
        ((d.law k).restrict ((fun c => c.through Z) ⁻¹' A ∩ {c | c.through Z ≠ c})).map
            (fun c => (c.through Z, c.after (c.through Z))) =
          (((d.law k).restrict ((fun c => c.through Z) ⁻¹' A ∩ {c | c.through Z ≠ c})).map fun c => c.through Z) ⊗ₘ L) ∧
      ∀ᵐ u ∂(((d.law k).restrict {c | (c.through Z).finish ∈ Z ∧ c.through Z ≠ c}).map fun c => c.through Z),
        (L u = (gateData k d Z u).law k ∧ (gateData k d Z u).good ∧ (d.w.legal → (gateData k d Z u).w.legal) ∧
        (gateData k d Z u).w.ready ∧ (gateData k d Z u).launch = u.finish ∧
        (gateData k d Z u).goal = d.goal ∧
        ∀ (N : ℕ) (B : ℝ), d.bounded N B → (gateData k d Z u).bounded N B) ∧
        StageOf d.w (gateBack k d Z u) ∧ mapOnTrace (closure half) d.f (gateBack k d Z u) = u ∧
          (gateBack k d Z u).trace ⊆ closure half := by
  intro k hk d hd hr Z hZ _ h0 h1
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hf : ContinuousOn d.f (closure half) := hd.2.1.2
  set K := closure half ∩ d.f ⁻¹' Z with hKd
  have hKc : IsClosed K := hf.preimage_isClosed_of_isClosed isClosed_closure hZ
  set S := setStop K with hSd
  have hS : S.Valid := setStop_valid hKc
  have hc0 : c0 ∉ S.hits := by
    rintro ⟨t, ht⟩
    have h2 : c0.rep t = pt 0 := by rw [← IGBlueprint.Lib.N1_2.run_eq_rep]; exact c0_run t.2
    rw [h2] at ht
    exact h0 ht.2
  set F := mapOnTrace (closure half) d.f with hFd
  have hF : Measurable F := measurable_mapOnTrace hK hf
  have hmapF : ∀ c : Curve, c.trace ⊆ closure half → F c = c.map d.f := fun c hc => mapOnTrace_apply hc
  set μ0 := chordal k d.w with hμ0
  haveI := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_chordal hk.1 hr.1
  -- the facts on the cut
  set Q : Curve → Prop := fun y => y ∈ Inner ∧ (segWord d.w y).ready ∧ (d.w.legal → (segWord d.w y).legal) ∧
      MapsTo (segChart y) (closure half) (closure half) ∧ ContinuousOn (segChart y) (closure half) ∧
      (⟨segWord d.w y, d.f ∘ segChart y⟩ : ChordData).good ∧
      d.f (segChart y (pt 0)) = (y.map d.f).finish ∧ d.f (segChart y pole) = d.goal ∧
      (∀ (N : ℕ) (B : ℝ), d.bounded N B → (⟨segWord d.w y, d.f ∘ segChart y⟩ : ChordData).bounded N B) ∧
      StageOf d.w y with hQdef
  have hQ : ∀ᵐ a ∂stageLaw k d.w, Facts d.w a → Rat d.w a → a ∈ ES S →
      Q (S.cut a.path) := by
    have hus : ∀ᵐ a ∂stageLaw k d.w, d.w.legal → ∀ t, (a.reword d.w t).legal := by
      by_cases hl : d.w.legal
      · filter_upwards [IGBlueprint.Lib.N11_3Fin.ae_usable hk hl hr] with a ha _ t using ha.legal t
      · exact Eventually.of_forall fun _ h => (hl h).elim
    filter_upwards [hus, IGBlueprint.Lib.N10_6.ae_fine hk hr] with a hle hfine hFa hrat haE
    obtain ⟨htl, -, hseg, -⟩ := ES_spec hS haE
    have hpos : 0 < Tm S a := Tm_pos hS hc0 haE
    set τ := Tm S a with hτ
    obtain ⟨c, hc, hm, hsegc, hzip, hrew⟩ := exists_word_stage hFa hrat htl
    obtain ⟨hrew', heq⟩ := cut_reads hFa hrat hpos htl
    rw [hseg] at hrew' heq hsegc
    have hw : segWord d.w (S.cut a.path) = a.reword d.w τ := hrew'.symm
    rw [← hzip] at heq
    obtain ⟨m1, m2⟩ := IGBlueprint.Lib.N11_3Fin.zip_maps hc hpos
    have hin : S.cut a.path ∈ Inner := hseg ▸ inner_segment (Pre.of_facts hFa) hpos htl
    have haw : (d.after c τ).w = a.reword d.w τ :=
      (IGBlueprint.Lib.N11_3Fin.after_word hr.1 hc hm τ).trans hrew.symm
    have hready : (a.reword d.w τ).ready := hfine.ready τ htl
    have hag : (d.after c τ).good :=
      IGBlueprint.Lib.N11_3Fin.after_good hd hc hpos (haw.symm ▸ hready)
    obtain ⟨U, -, hchart⟩ := segChart_chord hc hpos
    rw [hsegc] at hchart
    have hfin : ((S.cut a.path).map d.f).finish = d.f (S.cut a.path).finish :=
      IGBlueprint.Lib.N7_3Base.curve_finish_map hK hf (inner_closed hin)
    have hstage : StageOf d.w (S.cut a.path) :=
      ⟨c, τ, hc, hm, hpos, hw.trans hrew, hsegc.symm⟩
    refine ⟨hin, hw ▸ hready, fun hl => hw ▸ hle hl τ, m1.congr heq.symm, m2.congr heq, ?_, ?_, ?_,
      fun N B hb => ?_, hstage⟩
    · refine good_congr (d := d.after c τ) ?_ ?_ hag
      · exact hw.trans haw.symm
      · intro q hq; exact congrArg d.f (heq hq)
    · rw [hfin, hchart.2.1]
    · rw [hchart.2.2]; rfl
    · have := IGBlueprint.Lib.N11_3Fin.after_lengths hr.1 hb hc hm τ
      intro s
      have h2 := this s
      rw [haw, ← hw] at h2
      exact h2
  obtain ⟨L0, hL0, heq, hae, hG⟩ := prefix_core hk hr hS hc0 (Q := Q) hQ
  haveI := hL0
  set ν := (μ0.restrict S.live).map S.cut with hνd
  -- the way back
  have hνin : ∀ᵐ y ∂ν, y ∈ Inner := hae.mono fun y h => h.2.1
  have hback : Measurable (gateBack k d Z) ∧ ∀ᵐ y ∂ν, gateBack k d Z (F y) = y :=
    Classical.epsilon_spec (p := fun B : Curve → Curve => Measurable B ∧ ∀ᵐ y ∂gateCut k d Z, B (F y) = y)
      (exists_back hF (map_injOn hd) hνin)
  obtain ⟨hB, hBF⟩ := hback
  set L : Kernel Curve Curve := (L0.comap (gateBack k d Z) hB).map F with hLd
  have hLfin : IsFiniteKernel L := by rw [hLd]; infer_instance
  -- the chords
  have htr := IGBlueprint.Lib.N11_3Fin.ae_trace_half hk hr
  have hlaw : d.law k = μ0.map F := by
    refine Measure.map_congr ?_
    filter_upwards [htr] with c hc
    exact (hmapF c hc).symm
  have hthr : Measurable fun c : Curve => c.through Z := IGBlueprint.Lib.N37_3.measurable_through hZ
  have hne : MeasurableSet {c : Curve | c.through Z ≠ c} :=
    (measurableSet_eq_fun hthr measurable_id).compl
  have hcut : ∀ c : Curve, c.trace ⊆ closure half → c ∈ S.hits → (S.cut c).trace ⊆ closure half ∧
      (F c).through Z = F (S.cut c) ∧ (F (S.cut c)).finish ∈ Z := by
    intro c hc hh
    have htrK : (c.through K).trace ⊆ closure half := by
      refine Subset.trans ?_ hc
      exact IGBlueprint.Lib.N30_1Subparts.trace_part_subset le_rfl
        (IGBlueprint.Lib.N15_4Fin.ft_mem K c).1 (IGBlueprint.Lib.N15_4Fin.ft_mem K c).2
    have htm := IGBlueprint.Lib.N11_3Fin.through_map hc hf hZ
    refine ⟨htrK, ?_, ?_⟩
    · rw [hmapF c hc]
      change (c.map d.f).through Z = F (c.through K)
      rw [hmapF _ htrK]
      exact htm.1
    · change (F (c.through K)).finish ∈ Z
      rw [hmapF _ htrK, IGBlueprint.Lib.N7_3Base.curve_finish_map hK hf htrK]
      have h2 := IGBlueprint.Lib.N15_4Fin.rep_ft hKc hh
      have h3 : (c.through K).finish = c.rep ⟨c.firstTime K, IGBlueprint.Lib.N15_4Fin.ft_mem K c⟩ := by
        unfold Curve.through
        rw [IGBlueprint.Lib.N31_6.finish_part, ← IGBlueprint.Lib.N1_2.run_eq_rep]
      rw [h3]
      exact h2.2
  -- a live chord is not its own cut
  have hpathM : ∀ᵐ a ∂stageLaw k d.w, a.path = Curve.ofRaw (PathMeasurable.raw a) := by
    filter_upwards [ae_Gd hk.1 hr.1] with a ha
    exact Gd.path ha
  have hchord : μ0 = (stageLaw k d.w).map fun a => Curve.ofRaw (PathMeasurable.raw a) :=
    Measure.map_congr hpathM
  have hpm : Measurable fun a => Curve.ofRaw (PathMeasurable.raw a) := PathMeasurable.measurable_path'
  have hstart : ∀ᵐ c ∂μ0, c.start = pt 0 := by
    have hm : MeasurableSet {c : Curve | c.start = pt 0} :=
      IGBlueprint.Lib.N4_3Start.measurableSet_start _
    rw [hchord]
    refine (ae_map_iff (p := fun c : Curve => c.start = pt 0) hpm.aemeasurable hm).2 ?_
    filter_upwards [hpathM, ae_Gd hk.1 hr.1] with a ha hGd
    rw [← ha, IGBlueprint.Lib.N4_3Start.path_start (Gd.gst hGd).1]
    simp [realPt]
  have hmoves : ∀ᵐ c ∂μ0, c ∈ S.live → F c ≠ F (S.cut c) := by
    have hm : MeasurableSet {c : Curve | c ∈ S.live → F c ≠ F (S.cut c)} := by
      refine measurableSet_setOf.2 ((measurableSet_setOf.1 (measurableSet_live hS)).imp ?_)
      exact measurableSet_setOf.1 (measurableSet_eq_fun hF (hF.comp hS.2.1)).compl
    have htr' : ∀ᵐ a ∂stageLaw k d.w, (Curve.ofRaw (PathMeasurable.raw a)).trace ⊆ closure half := by
      have htr0 : ∀ᵐ c ∂μ0, c.trace ⊆ closure half := htr
      rw [hchord] at htr0
      exact ae_of_ae_map hpm.aemeasurable htr0
    rw [hchord]
    refine (ae_map_iff (p := fun c : Curve => c ∈ S.live → F c ≠ F (S.cut c)) hpm.aemeasurable hm).2 ?_
    filter_upwards [hpathM, ae_Gd hk.1 hr.1, ae_stage hk hr, htr'] with a ha hGd hFa htra hlive e
    rw [← ha] at hlive e htra
    have hg := (Gd.gst hGd).1
    have hP := Pre.of_facts hFa
    have haE : a ∈ ES S := (live_iff_ES hS hc0 hGd).1 hlive
    obtain ⟨htl, -, hseg, -⟩ := ES_spec hS haE
    have hpos : 0 < Tm S a := Tm_pos hS hc0 haE
    set τ := Tm S a with hτ
    have hin : a.segment τ ∈ Inner := inner_segment hP hpos htl
    -- an interior time after the cut
    obtain ⟨u, htu, hul⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htl
    have htu' : τ < u := ENNReal.coe_lt_coe.1 htu
    obtain ⟨s0, hs0, hs0'⟩ := exists_between htu'
    have hη : Continuous a.η := IGBlueprint.Lib.N2_5.continuous_eta_of_generated hg
    have hcl : s0 ∈ closure (Iio u ∩ a.η ⁻¹' QuantumZipper.H) := by
      have := IGBlueprint.Lib.N10_6.dense_interior hg hP.cont hP.zero (bot_le.trans_lt htu') hul
        ⟨zero_le, hs0'.le⟩
      exact closure_mono (fun q hq => (⟨hq.1, hq.2⟩ : q ∈ Iio u ∩ a.η ⁻¹' QuantumZipper.H)) this
    obtain ⟨s, hsτ, hsu, hsH⟩ := mem_closure_iff.1 hcl (Ioi τ) isOpen_Ioi hs0
    have hsl : (s : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 (le_of_lt hsu)) hul
    have hsmem : (pt (a.η s) : Sph) ∈ a.path.trace := by
      rw [IGBlueprint.Lib.N9_2Path.trace_path hg]
      have h1 : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
      have h2 : (0 : ℝ) < 1 + s := by linarith
      refine ⟨(s : ℝ) / (1 + s), ⟨div_nonneg h1 h2.le, (div_le_one h2).2 (by linarith)⟩, ?_⟩
      have h3 : (s : ℝ) / (1 + s) < 1 := (div_lt_one h2).2 (by linarith)
      have h4 : (s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s)) = s := by
        field_simp
        ring
      simp only [Stage.fromTime, if_pos h3, h4, Real.toNNReal_coe]
    have hh : (pt (a.η s) : Sph) ∈ half := ⟨a.η s, hsH, rfl⟩
    have hmem : d.f (pt (a.η s)) ∈ d.f '' (a.segment τ).trace := by
      rw [← IGBlueprint.Lib.N19_2.trace_map_eq (inner_closed hin) hf, hseg,
        ← hmapF _ (hseg ▸ inner_closed hin), ← e, hmapF _ htra,
        IGBlueprint.Lib.N19_2.trace_map_eq htra hf]
      exact mem_image_of_mem _ hsmem
    obtain ⟨z, hz, ez⟩ := hmem
    have hzc : z ∈ closure half := inner_closed hin hz
    have htrs := IGBlueprint.Lib.N4_6PrefixGeom.trace_segment_generated hg τ
    rw [htrs] at hz
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hz
    have hzr : d.f (pt (a.η s)) ∈ d.region := mem_image_of_mem _ hh
    by_cases hzh : (pt (a.η v) : Sph) ∈ half
    · have e1 := hd.2.1.1.2.2.1.injOn hzh hh ez
      have e2 := hP.inj (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hv.2) htl) hsl (OnePoint.coe_injective e1)
      exact absurd (e2 ▸ hv.2) (not_le.2 hsτ)
    · exact boundary_off hd hzc hzh (OnePoint.coe_ne_infty _) (ez ▸ hzr)
  -- the tails stay in the closed half-plane
  have htail : ∀ᵐ c ∂μ0.restrict S.live, (S.tail c).trace ⊆ closure half := by
    have hm : MeasurableSet {p : Curve × Curve | ¬ p.2.trace ⊆ closure half} :=
      (IGBlueprint.Lib.N12_1Fin.measurableSet_sub.preimage measurable_snd).compl
    have hz : (ν ⊗ₘ L0) {p : Curve × Curve | ¬ p.2.trace ⊆ closure half} = 0 := by
      rw [Measure.compProd_apply hm, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hm)]
      filter_upwards [hae] with y hy
      obtain ⟨-, hr', -, m1, m2, -⟩ := hy.2
      have h2 : ∀ᵐ e ∂chordIn (segChart y) k (segWord d.w y), e.trace ⊆ closure half := by
        have htc := IGBlueprint.Lib.N11_3Fin.ae_trace_half hk hr'
        have hm' := IGBlueprint.Lib.N17_2Chart.aemeasurable_map hK m2 htc
        refine (ae_map_iff (p := fun e : Curve => e.trace ⊆ closure half) hm'
          IGBlueprint.Lib.N12_1Fin.measurableSet_sub).2 ?_
        filter_upwards [htc] with e he
        exact IGBlueprint.Lib.N17_2Comp.trace_map_subset hK he m2 m1 isClosed_closure
      rw [hy.1]
      exact ae_iff.1 h2
    have h2 : ∀ᵐ p ∂(μ0.restrict S.live).map (fun c => (S.cut c, S.tail c)), p.2.trace ⊆ closure half := by
      rw [heq]; exact ae_iff.2 hz
    exact ae_of_ae_map (hS.2.1.aemeasurable.prodMk hG) h2
  have hliveμ : ∀ᵐ c ∂μ0.restrict S.live, c ∈ S.live ∧ c.trace ⊆ closure half ∧ c.start = pt 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_live hS), ae_restrict_of_ae htr,
      ae_restrict_of_ae hstart] with c a b e
    exact ⟨a, b, e⟩
  have hBF' : ∀ A : Set Curve, ∀ᵐ u ∂(ν.restrict (F ⁻¹' A)).map F,
      (∀ᵐ u ∂ν, True) ∧ F (gateBack k d Z u) = u := by
    intro A
    have h2 : ∀ᵐ u ∂(ν.restrict (F ⁻¹' A)).map F, F (gateBack k d Z u) = u := by
      refine (ae_map_iff (p := fun u => F (gateBack k d Z u) = u) hF.aemeasurable
        (measurableSet_eq_fun (hF.comp hB) measurable_id)).2 ?_
      filter_upwards [ae_restrict_of_ae hBF] with y hy
      rw [hy]
    exact h2.mono fun u h => ⟨Eventually.of_forall fun _ => trivial, h⟩
  have hback : ∀ (A : Set Curve), 
      ((ν.restrict (F ⁻¹' A)).map F).map (gateBack k d Z) = ν.restrict (F ⁻¹' A) := by
    intro A
    rw [Measure.map_map hB hF]
    conv_rhs => rw [← Measure.map_id (μ := ν.restrict (F ⁻¹' A))]
    exact Measure.map_congr (ae_restrict_of_ae hBF)
  -- the marginal and the joint law on a set of cuts
  have hsplit : ∀ A : Set Curve, MeasurableSet A → (∀ u ∈ A, u.finish ∈ Z) →
      (d.law k).restrict ((fun c => c.through Z) ⁻¹' A ∩ {c | c.through Z ≠ c}) =
        ((μ0.restrict S.live).restrict ((F ∘ S.cut) ⁻¹' A)).map F := by
    intro A hA hAZ
    rw [hlaw, Measure.restrict_map hF ((hthr hA).inter hne)]
    congr 1
    rw [Measure.restrict_restrict ((hF.comp hS.2.1) hA)]
    refine Measure.restrict_congr_set ?_
    filter_upwards [htr, hmoves] with c hct hmv
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have htm := IGBlueprint.Lib.N11_3Fin.through_map hct hf hZ
      have h2 : ((c.map d.f).through Z).finish ∈ Z := by
        rw [← hmapF c hct]
        exact hAZ _ h.1
      obtain ⟨t, ht⟩ := htm.2.2 h2
      have hh : c ∈ S.hits := ⟨t, ht⟩
      have e := (hcut c hct hh).2.1
      have hlive : c ∈ S.live := by
        refine ⟨hh, fun e2 => h.2 ?_⟩
        show (F c).through Z = F c
        rw [e, show S.cut c = c from e2]
      refine ⟨?_, hlive⟩
      show F (S.cut c) ∈ A
      rw [← e]
      exact h.1
    · have e := (hcut c hct h.2.1).2.1
      refine ⟨?_, ?_⟩
      · show (F c).through Z ∈ A
        rw [e]
        exact h.1
      · show (F c).through Z ≠ F c
        rw [e]
        exact (hmv h.2).symm
  have hρ : ∀ A : Set Curve, MeasurableSet A →
      ((μ0.restrict S.live).restrict ((F ∘ S.cut) ⁻¹' A)).map S.cut = ν.restrict (F ⁻¹' A) := by
    intro A hA
    rw [hνd, Measure.restrict_map hS.2.1 (hF hA)]
    rfl
  refine ⟨L, hLfin, fun A hA hAZ => ?_, ?_⟩
  · haveI := hLfin
    set ρ := ν.restrict (F ⁻¹' A) with hρd
    set ν' := (μ0.restrict S.live).restrict ((F ∘ S.cut) ⁻¹' A) with hν'
    have hG' : AEMeasurable S.tail ν' := hG.restrict
    have hν'live : ∀ᵐ c ∂ν', c ∈ S.live ∧ c.trace ⊆ closure half ∧ c.start = pt 0 :=
      ae_restrict_of_ae hliveμ
    have hν'tail : ∀ᵐ c ∂ν', (S.tail c).trace ⊆ closure half := ae_restrict_of_ae htail
    have hν'fin : ∀ᵐ c ∂ν', (F (S.cut c)).finish ∈ Z :=
      (ae_restrict_mem ((hF.comp hS.2.1) hA)).mono fun c h => hAZ _ h
    set g : Curve → Curve × Curve := fun c => (c.through Z, c.after (c.through Z)) with hg
    set g' : Curve → Curve × Curve := fun x =>
      (x.through Z, x.part (IGBlueprint.Lib.N1_1.Lc (x.through Z) / IGBlueprint.Lib.N1_1.Lc x) 1) with hg'
    have hg'm : Measurable g' := by
      refine hthr.prodMk ?_
      exact IGBlueprint.Lib.N17_2Step.measurable_part
        ((IGBlueprint.Lib.N1_1.measurable_Lc.comp hthr).div IGBlueprint.Lib.N1_1.measurable_Lc)
        measurable_const
    have hLc : ∀ᵐ x ∂ν'.map F, 0 < IGBlueprint.Lib.N1_1.Lc x := by
      refine (ae_map_iff (p := fun x => 0 < IGBlueprint.Lib.N1_1.Lc x) hF.aemeasurable
        (measurableSet_lt measurable_const IGBlueprint.Lib.N1_1.measurable_Lc)).2 ?_
      filter_upwards [hν'live, hν'fin] with c hc hfin
      have e := (hcut c hc.2.1 hc.1.1).2.1
      have hst : (F c).rep 0 ∉ Z := by
        rw [IGBlueprint.Lib.N7_1C.rep_zero, hmapF c hc.2.1]
        change (c.map d.f).start ∉ Z
        rw [IGBlueprint.Lib.N6_4Fin.start_map_on hc.2.1 hf, hc.2.2]
        exact h0
      rw [← e] at hfin
      have h3 : ((F c).through Z).finish = (F c).rep ⟨(F c).firstTime Z,
          IGBlueprint.Lib.N15_4Fin.ft_mem Z (F c)⟩ := by
        unfold Curve.through
        rw [IGBlueprint.Lib.N31_6.finish_part, ← IGBlueprint.Lib.N1_2.run_eq_rep]
      rw [h3] at hfin
      exact IGBlueprint.Lib.N6_3.clock_pos_of_ne (u := ⟨(F c).firstTime Z,
        IGBlueprint.Lib.N15_4Fin.ft_mem Z (F c)⟩) fun e2 => hst (e2 ▸ hfin)
    have hgg' : g' =ᵐ[ν'.map F] g := by
      filter_upwards [hLc] with x hx
      refine Prod.ext rfl ?_
      have hτ := IGBlueprint.Lib.N15_4Fin.ft_mem Z x
      have e2 : IGBlueprint.Lib.N1_1.Lc (x.through Z) / IGBlueprint.Lib.N1_1.Lc x = x.firstTime Z := by
        unfold Curve.through
        rw [IGBlueprint.Lib.N1_1.Lc_part _ hτ, mul_div_assoc, div_self hx.ne', mul_one]
      show x.part (IGBlueprint.Lib.N1_1.Lc (x.through Z) / IGBlueprint.Lib.N1_1.Lc x) 1 =
        x.after (x.through Z)
      rw [e2]
      exact (after_part hx hτ).symm
    have hgm : AEMeasurable g (ν'.map F) := hg'm.aemeasurable.congr hgg'
    have hgF : ∀ᵐ c ∂ν', g (F c) = (F (S.cut c), F (S.tail c)) := by
      filter_upwards [hν'live, hν'tail] with c hc ht
      have hct := hc.2.1
      obtain ⟨-, e1, -⟩ := hcut c hct hc.1.1
      have htm := IGBlueprint.Lib.N11_3Fin.through_map hct hf hZ
      refine Prod.ext e1 ?_
      show (F c).after ((F c).through Z) = F (S.tail c)
      rw [hmapF c hct, hmapF _ ht]
      exact htm.2.1
    have e1 : ((d.law k).restrict ((fun c => c.through Z) ⁻¹' A ∩ {c | c.through Z ≠ c})).map g =
        (ρ ⊗ₘ L0).map (Prod.map F F) := by
      rw [hsplit A hA hAZ, ← hν', AEMeasurable.map_map_of_aemeasurable hgm hF.aemeasurable]
      have e2 : ν'.map (g ∘ F) = (ν'.map fun c => (S.cut c, S.tail c)).map (Prod.map F F) := by
        rw [AEMeasurable.map_map_of_aemeasurable (hF.prodMap hF).aemeasurable
          (hS.2.1.aemeasurable.prodMk hG')]
        exact Measure.map_congr hgF
      rw [e2]
      congr 1
      have e3 : ν' = (μ0.restrict S.live).restrict
          ((fun c => (S.cut c, S.tail c)) ⁻¹' ((F ⁻¹' A) ×ˢ univ)) := by
        rw [hν', prod_univ]; rfl
      rw [e3, ← Measure.restrict_map_of_aemeasurable (hS.2.1.aemeasurable.prodMk hG)
        ((hF hA).prod MeasurableSet.univ), heq, hρd]
      refine Measure.ext_prod fun {s t} hs ht => ?_
      rw [Measure.restrict_apply (hs.prod ht), prod_inter_prod, inter_univ,
        Measure.compProd_apply_prod (hs.inter (hF hA)) ht, Measure.compProd_apply_prod hs ht,
        Measure.restrict_restrict hs]
    have e4 : ((d.law k).restrict ((fun c => c.through Z) ⁻¹' A ∩ {c | c.through Z ≠ c})).map (fun c => c.through Z) =
        ρ.map F := by
      rw [hsplit A hA hAZ, ← hν', Measure.map_map hthr hF, hρd, ← hρ A hA, ← hν',
        Measure.map_map hF hS.2.1]
      refine Measure.map_congr (hν'live.mono fun c hc => ?_)
      exact (hcut c hc.2.1 hc.1.1).2.1
    rw [e1, e4]
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.map_apply (hF.prodMap hF) (hs.prod ht), Set.preimage_prod_map_prod,
      Measure.compProd_apply_prod (hF hs) (hF ht), Measure.compProd_apply_prod hs ht,
      setLIntegral_map hs (L.measurable_coe ht) hF]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_restrict_of_ae (s := F ⁻¹' A) hBF] with y hy
    rw [hLd, Kernel.map_apply' _ hF _ ht, Kernel.comap_apply, hy]
  · set A0 : Set Curve := {u | u.finish ∈ Z} with hA0
    have hA0m : MeasurableSet A0 := IGBlueprint.Lib.N11_3Fin.meas_finish hZ
    have e0 : {c : Curve | (c.through Z).finish ∈ Z ∧ c.through Z ≠ c} =
        (fun c => c.through Z) ⁻¹' A0 ∩ {c | c.through Z ≠ c} := rfl
    have e4 : ((d.law k).restrict {c | (c.through Z).finish ∈ Z ∧ c.through Z ≠ c}).map
        (fun c => c.through Z) = (ν.restrict (F ⁻¹' A0)).map F := by
      rw [e0, hsplit A0 hA0m (fun u h => h), Measure.map_map hthr hF, ← hρ A0 hA0m,
        Measure.map_map hF hS.2.1]
      refine Measure.map_congr ((ae_restrict_of_ae hliveμ).mono fun c hc => ?_)
      exact (hcut c hc.2.1 hc.1.1).2.1
    rw [e4]
    have h2 : ∀ᵐ u ∂(ν.restrict (F ⁻¹' A0)).map F,
        L0 (gateBack k d Z u) = chordIn (segChart (gateBack k d Z u)) k (segWord d.w (gateBack k d Z u)) ∧
        (gateBack k d Z u ∈ Inner ∧ (segWord d.w (gateBack k d Z u)).ready ∧
          (d.w.legal → (segWord d.w (gateBack k d Z u)).legal) ∧
          MapsTo (segChart (gateBack k d Z u)) (closure half) (closure half) ∧
          ContinuousOn (segChart (gateBack k d Z u)) (closure half) ∧
          (⟨segWord d.w (gateBack k d Z u), d.f ∘ segChart (gateBack k d Z u)⟩ : ChordData).good ∧
          d.f (segChart (gateBack k d Z u) (pt 0)) = ((gateBack k d Z u).map d.f).finish ∧
          d.f (segChart (gateBack k d Z u) pole) = d.goal ∧
          (∀ (N : ℕ) (B : ℝ), d.bounded N B →
            (⟨segWord d.w (gateBack k d Z u), d.f ∘ segChart (gateBack k d Z u)⟩ : ChordData).bounded N B) ∧
          StageOf d.w (gateBack k d Z u)) := by
      refine ae_of_ae_map (f := gateBack k d Z) hB.aemeasurable (p := fun y =>
        L0 y = chordIn (segChart y) k (segWord d.w y) ∧ (y ∈ Inner ∧ (segWord d.w y).ready ∧
          (d.w.legal → (segWord d.w y).legal) ∧
          MapsTo (segChart y) (closure half) (closure half) ∧ ContinuousOn (segChart y) (closure half) ∧
          (⟨segWord d.w y, d.f ∘ segChart y⟩ : ChordData).good ∧
          d.f (segChart y (pt 0)) = (y.map d.f).finish ∧ d.f (segChart y pole) = d.goal ∧
          (∀ (N : ℕ) (B : ℝ), d.bounded N B → (⟨segWord d.w y, d.f ∘ segChart y⟩ : ChordData).bounded N B) ∧
          StageOf d.w y)) ?_
      rw [hback A0]
      exact ae_restrict_of_ae hae
    filter_upwards [h2, hBF' A0] with u hu hFu
    obtain ⟨hlaw0, hin, hready, hleg, m1, m2, hgood, hlaunch, hgoal, hbd, hstage⟩ := hu
    set y := gateBack k d Z u with hy
    refine ⟨⟨?_, hgood, hleg, hready, ?_, hgoal, hbd⟩, hstage, hFu.2, inner_closed hin⟩
    · rw [hLd, Kernel.map_apply _ hF, Kernel.comap_apply, ← hy, hlaw0]
      show ((chordal k (segWord d.w y)).map (fun c => c.map (segChart y))).map F =
        (chordal k (segWord d.w y)).map (fun c => c.map (d.f ∘ segChart y))
      have htc := IGBlueprint.Lib.N11_3Fin.ae_trace_half hk hready
      rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable
        (IGBlueprint.Lib.N17_2Chart.aemeasurable_map hK m2 htc)]
      refine Measure.map_congr ?_
      filter_upwards [htc] with e he
      show F (e.map (segChart y)) = e.map (d.f ∘ segChart y)
      rw [hmapF _ (IGBlueprint.Lib.N17_2Comp.trace_map_subset hK he m2 m1 isClosed_closure)]
      exact IGBlueprint.Lib.N17_2Chart.map_map hK hK he m2 m1 hf
    · change d.f (segChart y (pt 0)) = u.finish
      rw [hlaunch, ← hmapF y (inner_closed hin), hFu.2]

/-- **The domain Markov property at the first hit of a gate.** -/
theorem gate_markov : GateMarkov := by
  intro k hk d hd hr Z hZ hZH h0 h1
  obtain ⟨L, h2, h3, h4⟩ := gate_markov_stage k hk d hd hr Z hZ hZH h0 h1
  exact ⟨L, h2, h3, h4.mono fun u h => h.1⟩

end IGBlueprint.Lib.N11_4Gate
