import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N6_4Retime
import IGBlueprint.Lib.N29_5PinOrder
import IGBlueprint.Lib.N34_3_SepTools
import IGBlueprint.Lib.N34_3_RoomData
import IGBlueprint.Lib.N62_7FinCrv

/-!
The conditional law of one curve of an ordered pair given the other is determined by the
laws and the independence of its pieces in the complementary lenses (`rigid`). A curve lying
between the two walls and sharing no arc with them is dense in the lenses, so the pieces
determine its trace, hence the curve.
-/

set_option linter.style.header false

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_0

open IGBlueprint IGBlueprint.Lib

/-! ### Lines -/

theorem proper_of_line {a : Passage} (h : a.line) : N29_1.ProperLine a.pos :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem proper_deck {f : ℝ → ℂ} (hf : N29_1.ProperLine f) (i : ℤ) :
    N29_1.ProperLine (deck i ∘ f) := by
  have hre : Complex.re ∘ (deck i ∘ f) = Complex.re ∘ f := by
    funext t
    simp [deck, Complex.mul_re, Complex.mul_im]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Continuous.comp (g := deck i) (by unfold deck; fun_prop) hf.cont
  · intro x y h
    exact hf.inj (add_right_cancel (b := (fullTurn * i * Complex.I : ℂ)) h)
  · rw [hre]; exact hf.lo
  · rw [hre]; exact hf.hi

theorem translate_zero_passage (a : Passage) : a.translate 0 = a := by
  have : deck 0 ∘ a.pos = a.pos := by funext t; simp [deck]
  unfold Passage.translate
  rw [this]

/-- A line staying on another one over a time interval runs along an arc of it. -/
theorem same_arc {a b : Passage} (ha : N29_1.ProperLine a.pos) (hb : N29_1.ProperLine b.pos)
    {t1 t2 : ℝ} (h12 : t1 < t2) (h : Icc t1 t2 ⊆ b.pos ⁻¹' range a.pos) :
    ∃ g : ℝ → ℝ, g t1 ≠ g t2 ∧ ∀ v w : ℝ, (v = t1 ∧ w = t2) ∨ (v = t2 ∧ w = t1) →
      b.piece v w = a.piece (g v) (g w) := by
  have hA : IsClosed (b.pos '' Icc t1 t2) := (isCompact_Icc.image hb.cont).isClosed
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hb.cont).isBounded.exists_norm_le
  obtain ⟨N1, hN1⟩ := eventually_atBot.1 (ha.lo.eventually (eventually_lt_atBot (-M)))
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (ha.hi.eventually (eventually_gt_atTop M))
  set K : Set ℝ := a.pos ⁻¹' (b.pos '' Icc t1 t2) with hKdef
  have hKsub : K ⊆ Icc N1 N2 := by
    intro s hs
    have hn := (Complex.abs_re_le_norm (a.pos s)).trans (hM _ hs)
    rw [abs_le] at hn
    constructor
    · by_contra hc
      have := hN1 s (not_le.1 hc).le
      simp only [Function.comp_apply] at this
      linarith
    · by_contra hc
      have := hN2 s (not_le.1 hc).le
      simp only [Function.comp_apply] at this
      linarith
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset (hA.preimage ha.cont) hKsub
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have he : IsClosedEmbedding (K.domRestrict a.pos) :=
    (ha.cont.comp continuous_subtype_val).isClosedEmbedding fun x y e => Subtype.ext (ha.inj e)
  set g : ℝ → ℝ := fun t => Function.invFun a.pos (b.pos t) with hgdef
  have hg : ∀ t ∈ Icc t1 t2, a.pos (g t) = b.pos t := fun t ht => Function.invFun_eq (h ht)
  have hgK : ∀ t ∈ Icc t1 t2, g t ∈ K := fun t ht => by
    show a.pos (g t) ∈ b.pos '' Icc t1 t2
    rw [hg t ht]
    exact mem_image_of_mem _ ht
  have hgc : ContinuousOn g (Icc t1 t2) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g' : Icc t1 t2 → K := fun t => ⟨g t, hgK t t.2⟩
    have hg' : Continuous g' := by
      rw [he.isInducing.continuous_iff]
      have e : K.domRestrict a.pos ∘ g' = (Icc t1 t2).domRestrict b.pos :=
        funext fun t => hg t t.2
      rw [e]
      exact hb.cont.comp continuous_subtype_val
    exact continuous_subtype_val.comp hg'
  have hgi : InjOn g (Icc t1 t2) := fun s hs t ht e =>
    hb.inj (by rw [← hg s hs, ← hg t ht, e])
  have h1m : t1 ∈ Icc t1 t2 := ⟨le_rfl, h12.le⟩
  have h2m : t2 ∈ Icc t1 t2 := ⟨h12.le, le_rfl⟩
  have hne : g t1 ≠ g t2 := fun e => h12.ne (hgi h1m h2m e)
  refine ⟨g, hne, fun v w hvw => ?_⟩
  have hv : v ∈ Icc t1 t2 := by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hw : w ∈ Icc t1 t2 := by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hvw' : g w - g v ≠ 0 := by
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sub_ne_zero.2 hne.symm
    · exact sub_ne_zero.2 hne
  have hwv : w - v ≠ 0 := by
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sub_ne_zero.2 h12.ne'
    · exact sub_ne_zero.2 h12.ne
  have hseg : ∀ x ∈ Icc (0 : ℝ) 1, v + (w - v) * x ∈ Icc t1 t2 := by
    intro x hx
    have := (convex_Icc t1 t2).add_smul_sub_mem hv hw hx
    simpa [smul_eq_mul, mul_comm] using this
  set φ : ℝ → ℝ := fun x => (g (v + (w - v) * x) - g v) / (g w - g v) with hφdef
  have h0 : φ 0 = 0 := by simp [hφdef]
  have h1 : φ 1 = 1 := by
    have : v + (w - v) * 1 = w := by ring
    simp only [hφdef, this]
    exact div_self hvw'
  have hφc : ContinuousOn φ (Icc 0 1) := by
    refine ContinuousOn.div_const (ContinuousOn.sub ?_ continuousOn_const) _
    exact hgc.comp (by fun_prop) hseg
  have hφi : InjOn φ (Icc 0 1) := by
    intro x hx y hy e
    have e1 := (div_left_inj' hvw').1 e
    have e2 := hgi (hseg x hx) (hseg y hy) (sub_left_inj.1 e1)
    exact mul_left_cancel₀ hwv (add_left_cancel e2)
  have hmono : StrictMonoOn φ (Icc 0 1) :=
    hφc.strictMonoOn_of_injOn_Icc zero_le_one (by rw [h0, h1]; exact zero_le_one) hφi
  have hclk : N62_7Fin.Clk φ := by
    refine ⟨hmono.monotoneOn, fun x hx => ?_, fun y hy => ?_⟩
    · have l := hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hx hx.1
      have r := hmono.monotoneOn hx (right_mem_Icc.2 zero_le_one) hx.2
      rw [h0] at l
      rw [h1] at r
      exact ⟨l, r⟩
    · have := intermediate_value_Icc zero_le_one hφc
      rw [h0, h1] at this
      exact this hy
  refine N62_7Fin.ofFun_reparam (g := fun u => pt (a.pos (g v + (g w - g v) * u))) ?_ hclk
    fun u hu => ?_
  · exact (OnePoint.continuous_coe.comp (ha.cont.comp (by fun_prop))).continuousOn
  · have e : g v + (g w - g v) * φ u = g (v + (w - v) * u) := by
      simp only [hφdef]
      field_simp
      ring
    show pt (a.pos (g v + (g w - g v) * φ u)) = pt (b.pos (v + (w - v) * u))
    rw [e, hg _ (hseg u hu)]

/-- A line with a time interval on a line `a` shares arcs with it, in both orders. -/
theorem shared_of_sub {a b : Passage} (ha : a.line) (hb : b.line) {t1 t2 : ℝ} (h12 : t1 < t2)
    (h : Icc t1 t2 ⊆ b.pos ⁻¹' range a.pos) : a.sharedAny b ∧ b.sharedAny a := by
  obtain ⟨g, hne, hg⟩ := same_arc (proper_of_line ha) (proper_of_line hb) h12 h
  have ia : ∀ s : ℝ, s ∈ a.I := fun s => by rw [ha.1]; trivial
  have ib : ∀ s : ℝ, s ∈ b.I := fun s => by rw [hb.1]; trivial
  have e12 := hg t1 t2 (Or.inl ⟨rfl, rfl⟩)
  have e21 := hg t2 t1 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨?_, t1, ib _, t2, ib _, g t1, ia _, g t2, ia _, h12, hne, e12⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨g t1, ia _, g t2, ia _, t1, ib _, t2, ib _, hlt, h12.ne, e12.symm⟩
  · exact ⟨g t2, ia _, g t1, ia _, t2, ib _, t1, ib _, hgt, h12.ne', e21.symm⟩

theorem dense_off {a b : Passage} (ha : N29_1.ProperLine a.pos) (hb : Continuous b.pos)
    (h : ∀ t1 t2 : ℝ, t1 < t2 → ¬Icc t1 t2 ⊆ b.pos ⁻¹' range a.pos) :
    Dense (b.pos ⁻¹' (range a.pos)ᶜ) ∧ IsOpen (b.pos ⁻¹' (range a.pos)ᶜ) := by
  have hc : IsClosed (range a.pos) := N34_3.isClosed_range_line ha
  refine ⟨?_, hc.isOpen_compl.preimage hb⟩
  rw [preimage_compl, ← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
  intro t ht
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ht)
  refine h t (t + ε / 2) (by linarith) fun s hs => hsub ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

theorem mem_side {a : Passage} (hc : IsClosed (range a.pos)) {l : Filter ℝ} [l.NeBot] {z : ℂ}
    (hz : z ∈ closure {w : ℂ | ∀ᶠ y : ℝ in l,
      w ∈ connectedComponentIn (range a.pos)ᶜ (y * Complex.I)})
    (hz' : z ∉ range a.pos) :
    ∀ᶠ y : ℝ in l, z ∈ connectedComponentIn (range a.pos)ᶜ (y * Complex.I) := by
  have ho : IsOpen (connectedComponentIn (range a.pos)ᶜ z) := hc.isOpen_compl.connectedComponentIn
  obtain ⟨w, hwz, hw⟩ := mem_closure_iff.1 hz _ ho (mem_connectedComponentIn hz')
  filter_upwards [hw] with y hy
  have e : connectedComponentIn (range a.pos)ᶜ (y * Complex.I)
      = connectedComponentIn (range a.pos)ᶜ z :=
    (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hwz).symm
  rw [e]
  exact mem_connectedComponentIn hz'

/-! ### The trace of a curve between two walls -/

/-- What the walls `a` and `c` ask of a line between them. -/
structure Betw (a c b : Passage) : Prop where
  line : b.line
  lo : range b.pos ⊆ closure a.above
  hi : range b.pos ⊆ closure c.below
  na : ¬a.sharedAny b
  nc : ¬b.sharedAny c

theorem packed_run {b : Passage} (hb : b.line) :
    ContinuousOn (N29_5.packedPath b.pos) unitInterval ∧
      InjOn (N29_5.packedPath b.pos) unitInterval :=
  N29_5.line_facts (proper_of_line hb)

theorem trace_packedLine {b : Passage} (hb : b.line) :
    b.packedLine.trace = N29_5.packedPath b.pos '' Icc 0 1 := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (packed_run hb).1
  rw [N29_5.packedLine_eq]
  exact hφ.trace

theorem simple_packedLine {b : Passage} (hb : b.line) : b.packedLine.Simple := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (packed_run hb).1
  rw [N29_5.packedLine_eq]
  exact hφ.simple (packed_run hb).2

theorem start_packed {b : Passage} (hb : b.line) : b.packedLine.start = pt (-1) := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (packed_run hb).1
  rw [N29_5.packedLine_eq, hφ.start, N29_5.packedPath, N29_5.phi_zero]

theorem finish_packed {b : Passage} (hb : b.line) : b.packedLine.finish = pt 1 := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (packed_run hb).1
  rw [N29_5.packedLine_eq, hφ.finish, N29_5.packedPath, N29_5.phi_one]

theorem path_logistic (f : ℝ → ℂ) (y : ℝ) :
    N29_5.packedPath f (N29_5.logistic y) = packed (f y) := by
  have h := N29_5.logistic_mem y
  rw [N29_5.packed_eq, N29_5.packedPath, N29_5.phi, if_neg (not_le.2 h.1),
    if_neg (not_le.2 h.2), N29_5.logit_logistic]

theorem trace_sub_lenses {a c b : Passage} (ha : a.line) (hc : c.line) (h : Betw a c b) :
    b.packedLine.trace ⊆ closure (⋃ U ∈ {U : Set ℂ | IsComp (a.gapRegion c) U},
      b.packedLine.trace ∩ closure (packed '' U)) := by
  have hb := h.line
  have pa := proper_of_line ha
  have pc := proper_of_line hc
  have pb := proper_of_line hb
  have ca : IsClosed (range a.pos) := N34_3.isClosed_range_line pa
  have cc : IsClosed (range c.pos) := N34_3.isClosed_range_line pc
  have d1 := dense_off pa pb.cont (b := b) fun t1 t2 h12 hs =>
    h.na (shared_of_sub ha hb h12 hs).1
  have d2 := dense_off pc pb.cont (b := b) fun t1 t2 h12 hs =>
    h.nc (shared_of_sub hc hb h12 hs).2
  have hD : Dense (b.pos ⁻¹' a.gapRegion c) := by
    refine (d1.1.inter_of_isOpen_right d2.1 d2.2).mono fun t ht => ?_
    exact ⟨mem_side (l := atTop) ca (h.lo (mem_range_self t)) ht.1,
      mem_side (l := atBot) cc (h.hi (mem_range_self t)) ht.2⟩
  set E := N29_5.logistic '' (b.pos ⁻¹' a.gapRegion c) with hE
  have hIoo : Ioo (0 : ℝ) 1 ⊆ closure E := by
    intro u hu
    refine image_closure_subset_closure_image N29_5.continuous_logistic
      ⟨N29_5.logit u, ?_, N29_5.logistic_logit hu⟩
    rw [hD.closure_eq]
    trivial
  have hIcc : Icc (0 : ℝ) 1 ⊆ closure E := by
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    exact closure_minimal hIoo isClosed_closure
  have hEI : closure E ⊆ Icc (0 : ℝ) 1 := by
    refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨t, -, rfl⟩
    exact Ioo_subset_Icc_self (N29_5.logistic_mem t)
  have himg : N29_5.packedPath b.pos '' E ⊆ ⋃ U ∈ {U : Set ℂ | IsComp (a.gapRegion c) U},
      b.packedLine.trace ∩ closure (packed '' U) := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine mem_biUnion (x := connectedComponentIn (a.gapRegion c) (b.pos t)) ⟨_, ht, rfl⟩ ⟨?_, ?_⟩
    · rw [trace_packedLine hb]
      exact mem_image_of_mem _ (Ioo_subset_Icc_self (N29_5.logistic_mem t))
    · rw [path_logistic]
      exact subset_closure (mem_image_of_mem _ (mem_connectedComponentIn ht))
  intro p hp
  rw [trace_packedLine hb] at hp
  have hcont : ContinuousOn (N29_5.packedPath b.pos) (closure E) := (packed_run hb).1.mono hEI
  exact closure_mono himg (hcont.image_closure (image_mono hIcc hp))

theorem continuousOn_run_curve (c : Curve) : ContinuousOn c.run unitInterval := by
  rw [continuousOn_iff_continuous_domRestrict]
  have e : unitInterval.domRestrict c.run = c.rep := funext fun u => N1_2.run_eq_rep c u
  rw [e]
  exact c.rep.continuous

theorem continuousOn_inverse {l : Lens} (hv : l.valid) :
    ContinuousOn (InverseOn l.chart (closure half)) (closure l.room) := by
  obtain ⟨-, -, hc, hbij, -⟩ := hv
  haveI : CompactSpace (closure half) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  let f : closure half → closure l.room := fun x => ⟨l.chart x, hbij.mapsTo x.2⟩
  have hf : Continuous f := (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _
  have hfb : Function.Bijective f := by
    constructor
    · intro x y e
      exact Subtype.ext (hbij.injOn x.2 y.2 (congrArg Subtype.val e))
    · intro y
      obtain ⟨x, hx, e⟩ := hbij.surjOn y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  let H := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hf
  rw [continuousOn_iff_continuous_domRestrict]
  have e : (closure l.room).domRestrict (InverseOn l.chart (closure half))
      = fun y => (H.symm y : Sph) := by
    funext y
    have hex : ∃ x, x ∈ closure half ∧ l.chart x = y := hbij.surjOn y.2
    have hs := Classical.epsilon_spec hex
    have h2 : l.chart (H.symm y) = y := congrArg Subtype.val (H.apply_symm_apply y)
    exact hbij.injOn hs.1 (H.symm y).2 (hs.2.trans h2.symm)
  rw [e]
  exact continuous_subtype_val.comp H.symm.continuous

theorem between_trace {l : Lens} (hv : l.valid) {q : Curve} (hq : l.crosses q) :
    (q.between l.entry l.exit).trace = l.chart '' (l.traversal q).trace := by
  set d := q.between l.entry l.exit with hd
  set g := InverseOn l.chart (closure half) with hg
  have hsub : ∀ u ∈ unitInterval, d.run u ∈ closure l.room := fun u hu => by
    have : d.run u ∈ d.trace := mem_image_of_mem _ hu
    rw [hd, hq.2.1] at this
    exact this.2
  have hF : ContinuousOn (g ∘ d.run) (Icc 0 1) :=
    (continuousOn_inverse hv).comp (continuousOn_run_curve d) hsub
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have ht : (l.traversal q).trace = (g ∘ d.run) '' Icc 0 1 := hφ.trace
  have hid : ∀ u ∈ unitInterval, l.chart (g (d.run u)) = d.run u := fun u hu =>
    (Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ l.chart x = d.run u)
      (hv.2.2.2.1.surjOn (hsub u hu))).2
  rw [ht, image_image]
  exact (image_congr fun u hu => hid u hu).symm

/-- The pieces in the lenses determine a curve between the walls. -/
theorem line_eq_of_pieces {a c b b' : Passage} (ha : a.line) (hc : c.line) (h : Betw a c b)
    (h' : Betw a c b')
    (hL : ∀ U, IsComp (a.gapRegion c) U → ∃ l : Lens, l.valid ∧ points l.dom = U ∧
      l.crosses b.packedLine ∧ l.crosses b'.packedLine ∧
      l.traversal b.packedLine = l.traversal b'.packedLine) :
    b.packedLine = b'.packedLine := by
  have key : ∀ U, IsComp (a.gapRegion c) U →
      b.packedLine.trace ∩ closure (packed '' U) = b'.packedLine.trace ∩ closure (packed '' U) := by
    intro U hU
    obtain ⟨l, hv, hp, hx, hx', he⟩ := hL U hU
    have hr : l.room = packed '' U := by unfold Lens.room; rw [hp]
    rw [← hr, ← hx.2.1, ← hx'.2.1, between_trace hv hx, between_trace hv hx', he]
  have sub : ∀ x y : Passage, Betw a c x →
      (∀ U, IsComp (a.gapRegion c) U →
        x.packedLine.trace ∩ closure (packed '' U) = y.packedLine.trace ∩ closure (packed '' U)) →
      y.line → x.packedLine.trace ⊆ y.packedLine.trace := by
    intro x y hx e hy
    refine (trace_sub_lenses ha hc hx).trans (closure_minimal ?_ ?_)
    · refine iUnion₂_subset fun U hU => ?_
      rw [e U hU]
      exact inter_subset_left
    · rw [trace_packedLine hy]
      exact (isCompact_Icc.image_of_continuousOn (packed_run hy).1).isClosed
  refine N6_4.eq_of_trace (simple_packedLine h.line) (simple_packedLine h'.line)
    (Subset.antisymm (sub b b' h key h'.line) (sub b' b h' (fun U hU => (key U hU).symm) h.line))
    ?_ ?_
  · rw [start_packed h.line, start_packed h'.line]
  · rw [finish_packed h.line, finish_packed h'.line]

theorem betw_of_ordered {a b : Passage} {A : DirectedPair} (h : orderedLifts a b A) :
    Betw a (a.translate 1) b := by
  have h0 := h.2.2 0
  simp only [translate_zero_passage, zero_add] at h0
  obtain ⟨hab, hbc, na, nc, -⟩ := h0
  exact ⟨h.2.1.1, hab.2.2.2, hbc.2.2.1, na, nc⟩

/-! ### Uniqueness of the conditional law -/

theorem rigid_law (p : PairParameters) (A : Curve) (M₁ M₂ : Measure Curve)
    [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂]
    (h₁ : pairComponents p A M₁) (h₂ : pairComponents p A M₂) : M₁ = M₂ := by
  set a := heldLift A with hadef
  set c := a.translate 1 with hcdef
  set part : Lens → Curve → Curve :=
    fun l B => l.traversal (relativeLift a B).packedLine with hpart
  obtain ⟨B0, hB0⟩ := h₁.2.2.2.exists
  have ha : a.line := hB0.1.1.1
  have hc : c.line := by
    have pc := proper_deck (proper_of_line ha) 1
    exact ⟨ha.1, pc.cont, pc.inj, pc.lo, pc.hi⟩
  have hgap : IsOpen (a.gapRegion c) :=
    (N34_3.isOpen_above (N34_3.isClosed_range_line (proper_of_line ha))).inter
      (N34_3.isOpen_below (N34_3.isClosed_range_line (proper_of_line hc)))
  set S : Set (Set ℂ) := {U | IsComp (a.gapRegion c) U} with hS
  have hSne : ∀ U ∈ S, IsOpen U ∧ U.Nonempty := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hgap.connectedComponentIn, z, mem_connectedComponentIn hz⟩
  have hSd : S.PairwiseDisjoint id := by
    rintro U ⟨z, hz, rfl⟩ V ⟨w, hw, rfl⟩ hne
    refine disjoint_left.2 fun y hyU hyV => hne ?_
    exact (connectedComponentIn_eq hyU).trans (connectedComponentIn_eq hyV).symm
  have hScount : S.Countable :=
    hSd.countable_of_isOpen (fun U hU => (hSne U hU).1) fun U hU => (hSne U hU).2
  haveI : Countable S := hScount.to_subtype
  have hex : ∀ U : S, ∃ l : Lens, (l.incident a c ∧ l.scaled) ∧ points l.dom = U.1 :=
    fun U => h₁.1 U.1 U.2
  choose l hl hdom using hex
  have hinj : Function.Injective fun U : S => (l U).dom := by
    intro U V e
    refine Subtype.ext ?_
    rw [← hdom U, ← hdom V]
    exact congrArg points e
  set g : S → Curve → Curve := fun U B => part (l U) B with hgdef
  have law₁ : ∀ U, HasLawOn M₁ (g U) (chordal p.q p.word) := fun U => h₁.2.1 (l U) (hl U)
  have law₂ : ∀ U, HasLawOn M₂ (g U) (chordal p.q p.word) := fun U => h₂.2.1 (l U) (hl U)
  have hmeas : ∀ U, AEMeasurable (g U) (M₁ + M₂) := fun U =>
    AEMeasurable.add_measure (law₁ U).1 (law₂ U).1
  set f : S → Curve → Curve := fun U => (hmeas U).mk (g U) with hfdef
  have hfm : ∀ U, Measurable (f U) := fun U => (hmeas U).measurable_mk
  set G : Curve → S → Curve := fun B U => f U B with hGdef
  have hG : Measurable G := measurable_pi_iff.2 hfm
  set good : Curve → Prop := fun B =>
    (orderedLifts a (relativeLift a B) (A, B) ∧
      ∀ U, (l U).crosses (relativeLift a B).packedLine) ∧ ∀ U, g U B = f U B with hgood
  have hfg : ∀ᵐ B ∂(M₁ + M₂), ∀ U, g U B = f U B :=
    ae_all_iff.2 fun U => (hmeas U).ae_eq_mk
  have hae : ∀ᵐ B ∂(M₁ + M₂), good B := by
    have h12 : ∀ᵐ B ∂(M₁ + M₂), orderedLifts a (relativeLift a B) (A, B) ∧
        ∀ U, (l U).crosses (relativeLift a B).packedLine := by
      refine ae_add_measure_iff.2 ⟨?_, ?_⟩
      · filter_upwards [h₁.2.2.2] with B hB using ⟨hB.1, fun U => hB.2.1 (l U) (hl U)⟩
      · filter_upwards [h₂.2.2.2] with B hB using ⟨hB.1, fun U => hB.2.1 (l U) (hl U)⟩
    filter_upwards [h12, hfg] with B h1 h2 using ⟨h1, h2⟩
  set T : Set Curve := (toMeasurable (M₁ + M₂) {B | ¬good B})ᶜ with hT
  have hTm : MeasurableSet T := (measurableSet_toMeasurable _ _).compl
  have hTn : (M₁ + M₂) Tᶜ = 0 := by
    rw [hT, compl_compl, measure_toMeasurable]
    exact ae_iff.1 hae
  have hTg : ∀ B ∈ T, good B := fun B hB => by
    by_contra hc'
    exact hB (subset_toMeasurable _ _ hc')
  have hGi : InjOn G T := by
    intro B hB B' hB' e
    have hg1 := hTg B hB
    have hg2 := hTg B' hB'
    have hline : (relativeLift a B).packedLine = (relativeLift a B').packedLine := by
      refine line_eq_of_pieces ha hc (betw_of_ordered hg1.1.1) (betw_of_ordered hg2.1.1)
        fun U hU => ⟨l ⟨U, hU⟩, (hl _).1.1, hdom _, hg1.1.2 _, hg2.1.2 _, ?_⟩
      show g ⟨U, hU⟩ B = g ⟨U, hU⟩ B'
      rw [hg1.2, hg2.2]
      exact congrFun e ⟨U, hU⟩
    exact hg1.1.1.2.1.2.symm.trans
      ((congrArg (fun q => q.map expPacked) hline).trans hg2.1.1.2.1.2)
  have hlaw : ∀ (M : Measure Curve) [IsProbabilityMeasure M],
      (∀ U, HasLawOn M (g U) (chordal p.q p.word)) → AcrossLenses M
        (fun l => l ∈ {l : Lens | l.incident a c ∧ l.scaled}) part →
      (∀ᵐ B ∂M, ∀ U, g U B = f U B) →
      M.map G = Measure.infinitePi fun _ : S => chordal p.q p.word := by
    intro M _ law hind hfgM
    have hi : iIndepFun g M := by
      rw [iIndepFun_iff_finset]
      intro F
      have hn := hind F.card (fun i => l (F.equivFin.symm i).1) (fun i => hl _)
        (fun i j e => F.equivFin.symm.injective (Subtype.ext (hinj e)))
      have := hn.precomp F.equivFin.injective
      simp only [Equiv.symm_apply_apply] at this
      exact this
    have hm := (iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun U => (law U).1).1 hi
    have e : G =ᵐ[M] fun B U => g U B := by
      filter_upwards [hfgM] with B hB
      exact funext fun U => (hB U).symm
    rw [Measure.map_congr e, hm]
    exact congrArg Measure.infinitePi (funext fun U => (law U).2)
  have e₁ := hlaw M₁ law₁ h₁.2.2.1 (ae_add_measure_iff.1 hfg).1
  have e₂ := hlaw M₂ law₂ h₂.2.2.1 (ae_add_measure_iff.1 hfg).2
  have n₁ : M₁ Tᶜ = 0 := by
    rw [Measure.add_apply] at hTn
    exact (add_eq_zero.1 hTn).1
  have n₂ : M₂ Tᶜ = 0 := by
    rw [Measure.add_apply] at hTn
    exact (add_eq_zero.1 hTn).2
  have key : ∀ (M : Measure Curve), M Tᶜ = 0 → ∀ s, MeasurableSet s →
      M s = M.map G (G '' (s ∩ T)) := by
    intro M hM s hs
    have hm : MeasurableSet (G '' (s ∩ T)) :=
      MeasurableSet.image_of_measurableSet_injOn (hs.inter hTm) hG (hGi.mono inter_subset_right)
    rw [Measure.map_apply hG hm]
    refine measure_congr (ae_eq_set.2 ⟨?_, ?_⟩)
    · have h1 : s \ G ⁻¹' (G '' (s ∩ T)) ⊆ Tᶜ := fun B hB hBT =>
        hB.2 (mem_image_of_mem G ⟨hB.1, hBT⟩)
      exact measure_mono_null h1 hM
    · have h2 : G ⁻¹' (G '' (s ∩ T)) \ s ⊆ Tᶜ := by
        intro B hB hBT
        obtain ⟨B', hB', e⟩ := hB.1
        exact hB.2 (hGi hB'.2 hBT e ▸ hB'.1)
      exact measure_mono_null h2 hM
  ext s hs
  rw [key M₁ n₁ s hs, key M₂ n₂ s hs, e₁, e₂]

end IGBlueprint.Lib.N77_0
