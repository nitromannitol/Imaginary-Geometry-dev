import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N78_ReadAngle
import IGBlueprint.Lib.N79_1DkfNstB
import IGBlueprint.Lib.N79_1DkfNstC
import IGBlueprint.Lib.N80_4MapAnalytic

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 1896 to 3206. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_FullFromStopped

/-! ## Piece 79.1 `Thin`: no line of a marked cut stays on the left edge during an interval of time -/
section ThinStatement
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root79Remainder
open IGBlueprint AnnularCut

def Thin (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ B, I.lineBefore p h false B → interior {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ I.base} = ∅

end IGBlueprint.Root79Remainder

end

end ThinStatement

section Piece
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.Lib

/-- The trace of `c` contains no interval of the real line. -/
def Clear (c : Curve) : Prop := ∀ l r : ℝ, l < r → ∃ u ∈ Ioo l r, realPt u ∉ c.trace

theorem clear_iff (c : Curve) : Clear c ↔
    ∀ l r : ℚ, (l : ℝ) < r → ∃ q : ℚ, (q : ℝ) ∈ Ioo (l : ℝ) r ∧ realPt q ∉ c.trace := by
  have hop : IsOpen {u : ℝ | realPt u ∉ c.trace} :=
    (isClosed_trace c).isOpen_compl.preimage (OnePoint.continuous_coe.comp continuous_ofReal)
  constructor
  · intro h l r hlr
    obtain ⟨u, hu, hun⟩ := h l r hlr
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_Ioo.inter hop) ⟨u, hu, hun⟩
    exact ⟨q, hq.1, hq.2⟩
  · intro h l r hlr
    obtain ⟨l', h1, h2⟩ := exists_rat_btwn hlr
    obtain ⟨r', h3, h4⟩ := exists_rat_btwn h2
    obtain ⟨q, hq, hqn⟩ := h l' r' h3
    exact ⟨q, ⟨h1.trans hq.1, hq.2.trans h4⟩, hqn⟩

theorem measurableSet_clear : MeasurableSet {c : Curve | Clear c} := by
  have h : {c : Curve | Clear c} = ⋂ l : ℚ, ⋂ r : ℚ, ⋂ _ : (l : ℝ) < r,
      ⋃ q : ℚ, ⋃ _ : (q : ℝ) ∈ Ioo (l : ℝ) r, {c : Curve | realPt q ∈ c.trace}ᶜ := by
    ext c
    simp only [mem_ofPred_eq, clear_iff, mem_iInter, mem_iUnion, mem_compl_iff, exists_prop]
  rw [h]
  exact .iInter fun _ => .iInter fun _ => .iInter fun _ => .iUnion fun _ => .iUnion fun _ =>
    (N15_3.measurableSet_mem_trace' _).compl

/-- The path of a stage with a ready word contains no interval of the line. -/
theorem stage_clear {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, Clear a.path := by
  filter_upwards [N7_2Fin.ae_facts hk hw] with a ha
  intro l r hlr
  obtain ⟨z, hz, hzn⟩ := N7_3Fin.path_thin ha.2.1 ha.1.1 ha.2.2.2.1 ha.2.2.1
    (l + (r - l) / 4) (r - (r - l) / 4) (by linarith)
  exact ⟨z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, hzn⟩

theorem graph_clear {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) :
    ∀ᵐ h ∂w.field k, (graphPath k w h).start = pt 0 ∧ Clear (graphPath k w h) := by
  have hk0 : 0 < k := hk.1
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have h1 : ∀ᵐ c ∂chordal k w, Clear c := by
    exact (ae_map_iff (PathMeasurable.aemeasurable_path hk0 hw.1) measurableSet_clear).2 (stage_clear hord hw)
  have h0 := N4_3Start.ae_start hk0 hw.1 (PathMeasurable.aemeasurable_path hk0 hw.1)
  have h2 : ∀ᵐ x ∂paired k w, x.1.start = pt 0 ∧ Clear x.1 := by
    refine ae_of_ae_map (μ := paired k w) measurable_fst.aemeasurable
      (p := fun c : Curve => c.start = pt 0 ∧ Clear c) ?_
    rw [N15_6.paired_fst hk0 hw.1]
    simpa only [realPt, Complex.ofReal_zero] using h0.and h1
  exact N5_2Fin.ae_graph hk0 hw.1 (Q := fun x => x.1.start = pt 0 ∧ Clear x.1) h2

/-- A boundary line starts at its root and contains no interval of the line. -/
theorem line_clear {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ)
    (hready : (b.word k x θ).ready) :
    ∀ᵐ g ∂b.law, (b.line k x θ g).start = pt (x : ℂ) ∧ Clear (b.line k x θ g) := by
  set w := b.word k x θ with hw
  have hprob := HalfDiscLine.prob_steps hb
  obtain ⟨η, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) (HalfDiscLine.gff_steps hb)
  obtain ⟨h', hT, -, hP⟩ := N5_2Fin.flow_path hk.1 hF
    (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have hh' : ∀ g, h' g = pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) g := fun g =>
    N5_2.translate_eq_pullAdd (hT g)
  have hlaw : HasLawOn b.law h' (w.field k) := by
    refine ⟨(measurable_snd.aemeasurable.comp_aemeasurable hP.1), ?_⟩
    rw [← N37_3.paired_snd hk.1 (show w.ordered from hready.1), ← hP.2,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP.1]
    rfl
  have hae := graph_clear hk hready
  rw [← hlaw.2] at hae
  filter_upwards [ae_of_ae_map hlaw.1 hae] with g hg
  have hline : b.line k x θ g = (graphPath k w (h' g)).map (translate x) := by
    rw [hh']
    rfl
  have hT' := N30_2Trace.continuous_translate (x : ℂ)
  refine ⟨?_, fun l r hlr => ?_⟩
  · rw [hline]
    refine (N6_3Fin.map_start_of hT' _).trans ?_
    rw [hg.1]
    exact congrArg pt (zero_add _)
  · obtain ⟨u, hu, hun⟩ := hg.2 (l - x) (r - x) (by linarith)
    refine ⟨u + x, ⟨by linarith [hu.1], by linarith [hu.2]⟩, fun h => hun ?_⟩
    rw [hline, N30_2Trace.trace_map _ hT'] at h
    obtain ⟨y, hy, e⟩ := h
    have e' : translate x (realPt u) = realPt (u + x) := by
      show pt ((u : ℂ) + (x : ℂ)) = pt ((u + x : ℝ) : ℂ)
      rw [Complex.ofReal_add]
    rwa [HalfDiscLine.translate_injective (x : ℂ) (e.trans e'.symm)] at hy

/-- The line in the half disc: no interval of the line, and it stays in the closed half disc. -/
theorem raw_clear (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.EdgeFacts p) (c ε x : ℚ)
    (hε : (0 : ℝ) < ε) (h2 : 2 * (ε : ℝ) < min π I.modulus) (hx : |(x : ℝ) - c| < ε)
    (hready : ((I.edgeSteps p c ε).word p.q (-(x : ℝ)) (AnnularCut.pathAngle p false)).ready) :
    ∀ᵐ h ∂I.gaussian p, Clear (I.rawLine p false c ε x h) ∧
      ∀ t ∈ unitInterval, (I.rawLine p false c ε x h).run t ∈ pt '' closedBall (-((c : ℝ) : ℂ)) ε := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hb := I.edgeSteps_spec p c hε
  have hx' : |(-(x : ℝ)) + (c : ℝ)| < ε := by
    rwa [show (-(x : ℝ)) + (c : ℝ) = -((x : ℝ) - c) by ring, abs_neg]
  have hmem : ∃ F, I.EdgeVersion p false c ε x F := by
    obtain ⟨F, hFm, hF⟩ := HalfDiscLine.exists_stopped_line_reader hk hb.1 (-(x : ℝ))
      (AnnularCut.pathAngle p false) c ε hready hx'
    exact ⟨F, hFm, hF⟩
  have hF := Classical.epsilon_spec hmem
  set F := Classical.epsilon (I.EdgeVersion p false c ε x) with hFd
  refine I.edge_ae p hI (m := c) (R := ε) (ρ := 2 * (ε : ℝ)) hε (by linarith) h2.le _ hb.1
    (G := ((I.edgeSteps p c ε).changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht htG => ?_)
    (Q := fun y => Clear (F y) ∧ ∀ t ∈ unitInterval, (F y).run t ∈ pt '' closedBall (-((c : ℝ) : ℂ)) ε) ?_
  · have h3 := abs_lt.1 ht
    rw [hb.2 t htG, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])]
  · filter_upwards [hF.2, line_clear hk hb.1 (-(x : ℝ)) (AnnularCut.pathAngle p false) hready] with h h1 h3
    rw [h1]
    set L := (I.edgeSteps p c ε).line p.q (-(x : ℝ)) (AnnularCut.pathAngle p false) h with hL
    set S : Set Sph := (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + ((c : ℝ) : ℂ)‖ < (ε : ℝ)})ᶜ with hS
    have hTI : L.firstTime S ∈ unitInterval :=
      ⟨le_csInf ⟨1, mem_insert _ _⟩ (by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]),
        csInf_le ⟨0, by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]⟩ (mem_insert _ _)⟩
    have h0 : (L.through S).run 0 = pt ((-(x : ℝ) : ℝ) : ℂ) := by
      have h4 := N1_1.part_run L hTI (s := 0) ⟨le_rfl, zero_le_one⟩
      rw [mul_zero] at h4
      exact h4.trans h3.1
    refine ⟨fun l r hlr => ?_, N79_1Edge.through_mem (C := L) (c := c) (ε := ε) (x := -(x : ℝ)) hx' h0⟩
    obtain ⟨u, hu, hun⟩ := h3.2 l r hlr
    exact ⟨u, hu, fun hm => hun (N30_1Subparts.trace_part_subset le_rfl hTI.1 hTI.2 hm)⟩

/-- The facts of a marked cut used for the lines from its left edge. -/
theorem edgeFacts (p : PairParameters) (I : AnnularCut) (hI : I.marked) : I.EdgeFacts p := by
  obtain ⟨-, hshift, him, -, -, hτh, hτper⟩ := IGBlueprint.QLines.cut_lift hI
  have hd : ∀ w : ℂ, deck 1 w = w + (2 * π : ℝ) * Complex.I := fun w => by
    simp [deck, fullTurn]
  refine AnnularCut.edgeFacts_of_marked p I hI
    (AnnularCut.rayFacts_of_marked p I hI (IGBlueprint.QLines.physicalMean_harmonic p hI)
      (AnnularCut.angle_of_harmonic p I him hτh))
    (AnnularCut.read_of_lift p I hI ⟨_, AnnularCut.regularMean_spec p hI⟩ (fun w hw => ?_)
      (fun w hw => ?_))
    (AnnularCut.regularMean_bounded p hI) (AnnularCut.regularMean_bank p hI)
  · rw [hd, hd]
    exact hshift w hw
  · rw [hd]
    exact hτper w hw

/-- A simple curve which follows the edge lines does not stay on the left edge during an interval. -/
theorem thin_of (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (B : Curve)
    (hB : I.lineBefore p h false B)
    (hraw : ∀ c ε x : ℚ, (0 : ℝ) < ε → 2 * (ε : ℝ) < min π I.modulus → |(x : ℝ) - c| < ε →
      ((I.edgeSteps p c ε).word p.q (-(x : ℝ)) (AnnularCut.pathAngle p false)).ready →
      Clear (I.rawLine p false c ε x h) ∧
        ∀ t ∈ unitInterval, (I.rawLine p false c ε x h).run t ∈ pt '' closedBall (-((c : ℝ) : ℂ)) ε) :
    interior {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ I.base} = ∅ := by
  obtain ⟨hsimple, -, -, -, hfol⟩ := hB
  by_contra hne
  obtain ⟨m, hm⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior m hm
  have hsub : ∀ t ∈ ball m δ, t ∈ Icc (0 : ℝ) 1 ∧ B.run t ∈ I.base := fun t ht =>
    interior_subset (s := {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ I.base}) (hball ht)
  -- a time strictly inside
  have hin : ∀ t ∈ ball m δ, t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    have h1 : ball m δ ⊆ interior (Icc (0 : ℝ) 1) :=
      interior_maximal (fun t ht => (hsub t ht).1) isOpen_ball
    rw [interior_Icc] at h1
    exact h1 ht
  have hm0 : m ∈ ball m δ := mem_ball_self hδ
  obtain ⟨c, ε, y, a, b, hε, h2, hy, hcase, hready, htb, hb1, hsubarc⟩ :=
    hfol.2 m ⟨(hin m hm0).1.le, (hin m hm0).2⟩ (hsub m hm0).2
  obtain ⟨ha0, ham, x, rfl⟩ : 0 < a ∧ a < m ∧ ∃ x : ℚ, y = x := by
    rcases hcase with ⟨h0, -⟩ | h
    · exact absurd h0 (hin m hm0).1.ne'
    · exact h
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨hclear, hK⟩ := hraw c ε x hε' h2 hy hready
  set R := I.rawLine p false c ε x h with hR
  set g : Sph → Sph := fun z => pt (-Complex.I * value z) with hg
  have hE : I.edgeLine p false c ε x h = R.map g := rfl
  have hRc : ContinuousOn (g ∘ R.run) unitInterval := by
    have h1 : ContinuousOn (fun t => value (R.run t)) unitInterval := by
      refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff).2 ?_
      refine (N1_2.continuousOn_run R).congr fun t ht => ?_
      obtain ⟨w, -, hw⟩ := hK t ht
      show pt (value (R.run t)) = R.run t
      rw [← hw]
      rfl
    exact OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul h1)
  have htr : (R.map g).trace = g '' R.trace := by
    show (Curve.ofFun (g ∘ R.run)).trace = _
    rw [N30_2Trace.trace_ofFun hRc, image_comp]
    rfl
  -- the trace of the edge line contains the piece of `B`
  have hBsub : ∀ t ∈ Icc a b, 0 ≤ a → a ≤ b → b ≤ 1 → B.run t ∈ (I.edgeLine p false c ε x h).trace := by
    intro t ht h0 hab hb
    obtain ⟨u, hu, v, hv, huv⟩ := hsubarc
    have h1 : B.run t ∈ (B.part a b).trace := by
      rw [N15_1.trace_part B h0 hab hb]
      exact ⟨t, ht, rfl⟩
    rw [← huv] at h1
    exact N30_1Subparts.trace_part_subset hu.1 hv.1 hv.2 h1
  -- two times of the piece
  set s1 := max (m - δ / 2) ((a + m) / 2) with hs1
  set s2 := min (m + δ / 2) ((m + b) / 2) with hs2
  have h1m : s1 < m := max_lt (by linarith) (by linarith)
  have hm2 : m < s2 := lt_min (by linarith) (by linarith)
  have h12 : s1 < s2 := h1m.trans hm2
  have hJ : ∀ t ∈ Icc s1 s2, t ∈ ball m δ ∧ t ∈ Icc a b := by
    intro t ht
    have h3 := (le_max_left _ _).trans ht.1
    have h4 := (le_max_right _ _).trans ht.1
    have h5 := ht.2.trans (min_le_left _ _)
    have h6 := ht.2.trans (min_le_right _ _)
    refine ⟨?_, by linarith, by linarith⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hbase : ∀ t ∈ Icc s1 s2, B.run t = pt (((value (B.run t)).im : ℂ) * Complex.I) := by
    intro t ht
    obtain ⟨z, hz, e⟩ := (hsub t (hJ t ht).1).2
    have hz' : z.re = 0 := hz
    rw [← e]
    show pt z = pt ((z.im : ℂ) * Complex.I)
    exact congrArg pt (Complex.ext (by simp [hz']) (by simp))
  set f : ℝ → ℝ := fun t => (value (B.run t)).im with hf
  have hmemI : ∀ t ∈ Icc s1 s2, t ∈ unitInterval := fun t ht => (hsub t (hJ t ht).1).1
  have hfc : ContinuousOn f (Icc s1 s2) := by
    have h3 : ContinuousOn (fun t => value (B.run t)) (Icc s1 s2) := by
      refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff).2 ?_
      refine ((N1_2.continuousOn_run B).mono hmemI).congr fun t ht => ?_
      show pt (value (B.run t)) = B.run t
      rw [hbase t ht]
      rfl
    exact Complex.continuous_im.comp_continuousOn h3
  have hreal : ∀ t ∈ Icc s1 s2, realPt (-f t) ∈ R.trace := by
    intro t ht
    have h3 := hBsub t (hJ t ht).2 ha0.le (by linarith) hb1.le
    rw [hE, htr] at h3
    obtain ⟨z, hz, e⟩ := h3
    obtain ⟨s, hs, hsz⟩ := hz
    obtain ⟨w, -, hw⟩ := hK s hs
    have hzw : z = pt w := by rw [← hsz, ← hw]
    have e1 : pt (-Complex.I * w) = pt ((f t : ℂ) * Complex.I) := by
      have h4 := e.trans (hbase t ht)
      rw [hzw] at h4
      exact h4
    have e2 : -Complex.I * w = (f t : ℂ) * Complex.I := OnePoint.coe_injective e1
    have e3 : w = ((-f t : ℝ) : ℂ) := by
      have h5 : Complex.I * (-w - (f t : ℂ)) = 0 := by linear_combination e2
      have h6 := (mul_eq_zero.1 h5).resolve_left Complex.I_ne_zero
      rw [Complex.ofReal_neg]
      linear_combination -h6
    refine ⟨s, hs, ?_⟩
    rw [hsz, hzw, e3]
    rfl
  have hne12 : f s1 ≠ f s2 := by
    intro e
    have h3 : B.run s1 = B.run s2 := by
      rw [hbase s1 (left_mem_Icc.2 h12.le), hbase s2 (right_mem_Icc.2 h12.le)]
      exact congrArg (fun v : ℝ => pt ((v : ℂ) * Complex.I)) e
    exact h12.ne (hsimple (hmemI _ (left_mem_Icc.2 h12.le)) (hmemI _ (right_mem_Icc.2 h12.le)) h3)
  have hbetween : uIcc (f s1) (f s2) ⊆ f '' Icc s1 s2 := by
    have h3 := intermediate_value_uIcc (a := s1) (b := s2) (f := f) (by rwa [uIcc_of_le h12.le])
    rwa [uIcc_of_le h12.le] at h3
  have hlt : min (-f s1) (-f s2) < max (-f s1) (-f s2) :=
    min_lt_max.2 fun e => hne12 (neg_injective e)
  obtain ⟨u, hu, hun⟩ := hclear _ _ hlt
  have h3 : -u ∈ uIcc (f s1) (f s2) := by
    rcases le_total (f s1) (f s2) with h | h
    · rw [uIcc_of_le h]
      rw [min_eq_right (neg_le_neg h), max_eq_left (neg_le_neg h)] at hu
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · rw [uIcc_of_ge h]
      rw [min_eq_left (neg_le_neg h), max_eq_right (neg_le_neg h)] at hu
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨t, ht, e⟩ := hbetween h3
  have h4 := hreal t ht
  rw [e, neg_neg] at h4
  exact hun h4

/-- **Piece 79.1 `Thin`.** For a good pair of parameters. -/
theorem thin (p : PairParameters) (hp : p.good) : IGBlueprint.Root79Remainder.Thin p := by
  intro I hI _
  have hE := edgeFacts p I hI
  have hall : ∀ᵐ h ∂I.gaussian p, ∀ c ε x : ℚ, (0 : ℝ) < ε → 2 * (ε : ℝ) < min π I.modulus →
      |(x : ℝ) - c| < ε → ((I.edgeSteps p c ε).word p.q (-(x : ℝ)) (AnnularCut.pathAngle p false)).ready →
      Clear (I.rawLine p false c ε x h) ∧
        ∀ t ∈ unitInterval, (I.rawLine p false c ε x h).run t ∈ pt '' closedBall (-((c : ℝ) : ℂ)) ε := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun x => ?_
    by_cases h : (0 : ℝ) < ε ∧ 2 * (ε : ℝ) < min π I.modulus ∧ |(x : ℝ) - c| < ε ∧
        ((I.edgeSteps p c ε).word p.q (-(x : ℝ)) (AnnularCut.pathAngle p false)).ready
    · exact (raw_clear p hp I hE c ε x h.1 h.2.1 h.2.2.1 h.2.2.2).mono fun _ hh _ _ _ _ => hh
    · exact Eventually.of_forall fun _ a b c d => absurd ⟨a, b, c, d⟩ h
  filter_upwards [hall] with h hh B hB
  exact thin_of p I h B hB hh

end IGBlueprint.Piece

end

end Piece

section RemainderPart
set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.QGrow
open IGBlueprint
open Metric Complex IGBlueprint.Lib.N79_1RingEdge

theorem cut_ringMap_val (I : AnnularCut) (hI : I.marked) : ∃ F : ℂ → ℂ, IGBlueprint.Lib.RingGrowth.RingMap
    (Function.invFunOn (localCoord I.outer.diskChart) (ball 0 1) '' (pt ⁻¹' I.fill)) I.modulus F ∧
    Function.invFunOn (localCoord I.outer.diskChart) (ball 0 1) '' (pt ⁻¹' I.fill) ⊆ ball 0 1 ∧
    ∀ z ∈ IGBlueprint.Lib.N30_1FinKoebe.Ann (Real.exp (-I.modulus)) 1,
      localCoord I.outer.diskChart (F z) = value (I.map (pt z)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts I hI
  have sI := strip_facts I hI
  set m := I.modulus with hmdef
  set D := localCoord I.outer.diskChart with hD
  set E := Function.invFunOn D (ball 0 1) with hE
  set X := pt ⁻¹' I.fill with hX
  set R : Set ℂ := IGBlueprint.Lib.N30_1FinKoebe.Ann (Real.exp (-m)) 1 with hR
  have hDb : BijOn D (ball 0 1) (D '' ball 0 1) := hDi.bijOn_image
  have hDo' : IsOpen (D '' ball 0 1) := hDo _ subset_rfl isOpen_ball
  have hEd : DifferentiableOn ℂ E (D '' ball 0 1) := IGBlueprint.Lib.RingGrowth.differentiableOn_inv isOpen_ball hDd hDb
  have hEm : MapsTo E (D '' ball 0 1) (ball 0 1) := hDb.surjOn.mapsTo_invFunOn
  have hDE : ∀ x ∈ D '' ball 0 1, D (E x) = x := fun x hx => hDb.surjOn.rightInvOn_invFunOn hx
  have hEi : InjOn E (D '' ball 0 1) := fun x hx y hy e => by rw [← hDE x hx, ← hDE y hy, e]
  have hEimg : E '' (D '' ball 0 1) = ball 0 1 := by
    apply Subset.antisymm (image_subset_iff.2 hEm)
    intro z hz
    exact ⟨D z, mem_image_of_mem _ hz, hDb.injOn.leftInvOn_invFunOn hz⟩
  have hKball : E '' X ⊆ ball 0 1 := image_subset_iff.2 fun x hx => hEm (hKs hx)
  set g : ℂ → Sph := fun z => I.map (pt z) with hg
  set G : ℂ → ℂ := fun z => value (g z) with hG
  have hrm : ∀ z ∈ R, pt z ∈ pt '' AnnularCut.ring m := fun z hz => ⟨z, hz, rfl⟩
  have hnp : ∀ z ∈ R, g z ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ (hext.1.2.2.1.mapsTo (hrm z hz)).1)
  have hgG : ∀ z ∈ R, g z = pt (G z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp z hz)
    show g z = pt (value (g z))
    rw [← hw]
    rfl
  have hgim : g '' R = pt '' (D '' ball 0 1 \ X) := by
    rw [hKimg, ← hext.1.2.2.1.image_eq, image_image]
    rfl
  have hGim : G '' R = D '' ball 0 1 \ X := by
    apply OnePoint.coe_injective.image_injective
    change _ = pt '' (D '' ball 0 1 \ X)
    rw [← hgim]
    change pt '' (G '' R) = g '' R
    rw [image_image]
    exact image_congr fun z hz => (hgG z hz).symm
  have hGi : InjOn G R := by
    intro a ha b hb e
    have h1 : g a = g b := by rw [hgG a ha, hgG b hb, e]
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn (hrm a ha) (hrm b hb) h1)
  have hGd : DifferentiableOn ℂ G R := fun z hz =>
    (hext.1.2.2.2.2 z (hrm z hz) (hnp z hz)).differentiableWithinAt
  have hGm : MapsTo G R (D '' ball 0 1) := fun z hz => (hGim ▸ mem_image_of_mem G hz : G z ∈ D '' ball 0 1 \ X).1
  have hFimg : (E ∘ G) '' R = ball 0 1 \ (E '' X) := by
    rw [image_comp, hGim, hEi.image_sdiff_subset hKs, hEimg]
  have hb : BijOn (E ∘ G) R (ball 0 1 \ (E '' X)) := by
    rw [← hFimg]
    exact InjOn.bijOn_image fun a ha b hb e => hGi ha hb (hEi (hGm ha) (hGm hb) e)
  have hXc : IsCompact (E '' X) := hKc.image_of_continuousOn (hEd.continuousOn.mono hKs)
  refine ⟨E ∘ G, ringMap_of hm hXc hKball (hEd.comp hGd hGm) hb fun z hz => ?_, hKball, fun z hz => hDE _ (hGm hz)⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ Real.exp_pos _)
  have hw0 : (log z + m).re = 0 := by
    rw [add_re, log_re, ofReal_re, hz, Real.log_exp]
    ring
  have hfill : g z ∈ I.stub.trace := by
    have := sI.edge _ hw0
    show I.map (pt z) ∈ I.stub.trace
    rwa [AnnularCut.logPoint, ← hmdef, add_sub_cancel_right, exp_log hz0] at this
  have hsub : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hzc : z ∈ closure R := by
    have hw : log z + m ∈ closure (strip m) := by
      have e : strip m = re ⁻¹' Ioo 0 m := rfl
      rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
      show (log z + m).re ∈ Icc 0 m
      rw [hw0]
      exact ⟨le_rfl, hm.le⟩
    have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    have h1 := image_closure_subset_closure_image hc (mem_image_of_mem (fun w : ℂ => exp (w - m)) hw)
    rw [add_sub_cancel_right, exp_log hz0] at h1
    refine closure_mono (image_subset_iff.2 fun w hw => ?_) h1
    refine ⟨?_, ?_⟩
    · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hw.1]
    · rw [norm_exp]; apply Real.exp_lt_one_iff.2; simp; linarith [hw.2]
  have hgc : ContinuousOn g (closure R) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (show g z ≠ pole from fun h =>
    pole_notin_outer I hI (hI.2.1 (h ▸ hsub hfill)))
  have hxX : x ∈ X := by
    show pt x ∈ I.fill
    rw [show pt x = g z from hx]
    exact hsub hfill
  have h1 : Tendsto g (𝓝[R] z) (𝓝 (pt x)) := by
    rw [show pt x = g z from hx]
    exact (hgc z hzc).mono subset_closure
  have h2 : Tendsto G (𝓝[R] z) (𝓝 x) := by
    have h3 : ContinuousAt value (pt x) := OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h3.tendsto.comp h1
  refine ⟨E x, mem_image_of_mem _ hxX, ?_⟩
  exact ((hEd.continuousOn.continuousAt (hDo'.mem_nhds (hKs hxX))).tendsto).comp h2

end IGBlueprint.QGrow

end

end RemainderPart

end Part_FullFromStopped

end
