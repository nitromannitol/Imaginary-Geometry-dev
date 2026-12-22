import IGBlueprint.Lib.N29_8NameUnique
import IGBlueprint.Lib.N29_8LensTurn
import IGBlueprint.Lib.N29_8ReadTimes
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N29_2TipLogRead
import IGBlueprint.Lib.N27_5BankStage
import IGBlueprint.Lib.N29_7Canonical
import IGBlueprint.Lib.N34_3_WideOrder
import IGBlueprint.Lib.N29_5Diamond
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N4_6PullCongr

/-! Node 29.8, names, piece four: a measurable version of the pulled field of the lens of a given
name. The chart reading gives the lift of the chart on the closed half plane; the constant of the
turn is read from the calibration at the points one and two. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_8

open IGBlueprint IGBlueprint.Lib

open private liftMap_diff from IGBlueprint.Lib.N29_8NameUnique
open private measurable_unpack from IGBlueprint.Lib.N34_3_WideOrder

private lemma closure_H_eq : closure H = {z : ℂ | 0 ≤ z.im} := by
  show closure {z : ℂ | 0 < z.im} = _
  exact Complex.closure_setOfPred_lt_im 0

private lemma pt_closure_half {z : ℂ} (hz : z ∈ closure H) : pt z ∈ closure half :=
  image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩

private lemma nat_mem (n : ℕ) (hn : n ≠ 0) : (n:ℂ) ∈ closure H \ {0} := by
  refine ⟨?_, ?_⟩
  · rw [closure_H_eq]
    simp
  · simpa using hn

private lemma one_mem : (1:ℂ) ∈ closure H \ {0} := by simpa using nat_mem 1 one_ne_zero

private lemma two_mem : (2:ℂ) ∈ closure H \ {0} := by simpa using nat_mem 2 two_ne_zero

/-- The two points one and two of the right ray read the turn of a calibrated lens. -/
private lemma calibrated_read {l : Lens} {a c : Passage} (ha : N34_3.ProperLine a)
    (hinc : l.incident a c) (hcal : l.calibrated a c) (hI : a.I = univ) :
    ∃ t1 t2 : ℝ, t1 ≠ t2 ∧ a.pos t1 = l.liftMap 1 ∧ a.pos t2 = l.liftMap 2 ∧
      a.arg (min t1 t2) (max t1 t2) = l.turn 1 2 := by
  obtain ⟨hv, -, hw⟩ := hinc
  have hmem : ∀ r : ℝ, 0 < r → l.chart (realPt r) ∈ packed '' range a.pos ∧
      l.chart (realPt r) ∈ (a.packedLine.between l.entry l.exit).openTrace := by
    intro r hr
    have h1 : l.chart (realPt r) ∈ (a.packedLine.between l.entry l.exit).openTrace := by
      rw [hw.2.2.1]
      refine ⟨realPt r, ⟨r, ?_, rfl⟩, rfl⟩
      show 0 < Side.right.sign * r
      simpa [Side.sign] using hr
    refine ⟨?_, h1⟩
    rw [← N34_3.packedLine_openTrace ha]
    set u := a.packedLine.firstTime {l.entry} with hu
    set v := a.packedLine.firstTime {l.exit} with hv'
    have hum := N4_1.firstTime_mem a.packedLine {l.entry}
    have hvm := N4_1.firstTime_mem a.packedLine {l.exit}
    have huv : u ≤ v := hw.1.2.2
    change l.chart (realPt r) ∈ (a.packedLine.part u v).openTrace at h1
    rcases huv.lt_or_eq with hlt | heq
    · rw [N4_5B.openTrace_part (N34_3.packedLine_simple ha) hum.1 hlt hvm.2] at h1
      obtain ⟨s, hs, he⟩ := h1
      refine ⟨u + (v - u) * s, ⟨?_, ?_⟩, he⟩
      · have := mul_pos (sub_pos.2 hlt) hs.1
        linarith [hum.1]
      · have := mul_lt_mul_of_pos_left hs.2 (sub_pos.2 hlt)
        linarith [hvm.2]
    · exfalso
      have hsub : (a.packedLine.part u v).openTrace ⊆ {a.packedLine.run u} := by
        have h2 : (a.packedLine.part u v).openTrace ⊆ (a.packedLine.part u v).trace :=
          image_mono (Ioo_subset_Icc_self : Ioo (0:ℝ) 1 ⊆ Icc 0 1)
        refine h2.trans ?_
        rw [N17_2Glue.part_eq]
        refine N17_2Comp.trace_ofRaw_subset isClosed_singleton fun s => ?_
        rw [N17_2Glue.partRaw_apply, ← heq, sub_self, zero_mul, add_zero]
        rfl
      -- the two banks would share their one point
      have h3 : l.chart (realPt 1) ∈ (a.packedLine.between l.entry l.exit).openTrace := by
        rw [hw.2.2.1]
        refine ⟨realPt 1, ⟨1, ?_, rfl⟩, rfl⟩
        show 0 < Side.right.sign * (1:ℝ)
        simp [Side.sign]
      have h4 : l.chart (realPt 2) ∈ (a.packedLine.between l.entry l.exit).openTrace := by
        rw [hw.2.2.1]
        refine ⟨realPt 2, ⟨2, ?_, rfl⟩, rfl⟩
        show 0 < Side.right.sign * (2:ℝ)
        simp [Side.sign]
      have e1 := hsub h3
      have e2 := hsub h4
      rw [mem_singleton_iff] at e1 e2
      have hin : ∀ s : ℝ, realPt s ∈ closure half := fun s =>
        pt_closure_half (by
          rw [closure_H_eq]
          simp)
      have h12 := hv.2.2.2.1.injOn (hin 1) (hin 2) (e1.trans e2.symm)
      have : (1:ℝ) = 2 := by exact_mod_cast OnePoint.coe_injective h12
      norm_num at this
  have hpos : ∀ r : ℝ, 0 < r → ∃ t : ℝ, l.chart (realPt r) = packed (a.pos t) ∧
      a.pos t = l.liftMap (r:ℂ) := by
    intro r hr
    obtain ⟨⟨_, ⟨t, rfl⟩, ht⟩, -⟩ := hmem r hr
    refine ⟨t, ht.symm, ?_⟩
    show a.pos t = unpack (l.chart (pt (r:ℂ)))
    change packed (a.pos t) = l.chart (pt (r:ℂ)) at ht
    rw [← ht, N29_5.unpack_packed]
  obtain ⟨t1, c1, p1⟩ := hpos 1 one_pos
  obtain ⟨t2, c2, p2⟩ := hpos 2 two_pos
  have p1' : a.pos t1 = l.liftMap 1 := by simpa using p1
  have p2' : a.pos t2 = l.liftMap 2 := by simpa using p2
  have hne : t1 ≠ t2 := by
    intro h
    have hin : ∀ s : ℝ, realPt s ∈ closure half := fun s =>
      pt_closure_half (by
        rw [closure_H_eq]
        simp)
    have h12 := hv.2.2.2.1.injOn (hin 1) (hin 2) (by rw [c1, c2, h])
    have : (1:ℝ) = 2 := by exact_mod_cast OnePoint.coe_injective h12
    norm_num at this
  refine ⟨t1, t2, hne, p1', p2', ?_⟩
  have h1r : (1:ℝ) ∈ Side.right.ray := by
    show 0 < Side.right.sign * (1:ℝ)
    simp [Side.sign]
  have h2r : (2:ℝ) ∈ Side.right.ray := by
    show 0 < Side.right.sign * (2:ℝ)
    simp [Side.sign]
  have hsel : Side.right.select π 0 = 0 := by simp [Side.select]
  have hI' : ∀ t, t ∈ a.I := fun t => by rw [hI]; exact mem_univ _
  have hsym : l.turn 2 1 = l.turn 1 2 :=
    (hv.2.2.2.2.2 2 two_mem 1 one_mem (by norm_num)).2
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, max_eq_right h.le,
      hcal.1 t1 (hI' _) t2 (hI' _) h 1 h1r 2 h2r p1.symm p2.symm, hsel, add_zero]
    norm_num
  · rw [min_eq_right h.le, max_eq_left h.le,
      hcal.1 t2 (hI' _) t1 (hI' _) h 2 h2r 1 h1r p2.symm p1.symm, hsel, add_zero]
    simpa using hsym

/-- The pulled field as one measurable function of the chart, the constant of the turn and the
field. The constant is not determined by the chart alone. -/
theorem exists_fieldMap (p : Seed) (θ : ℝ) :
    ∃ Ψ : SphereMap × ℝ × PlaneField → HField, Measurable Ψ ∧
      ∀ l : Lens, l.valid → InjOn l.project H → ∀ (F : SphereMap) (f : PlaneField),
        EqOn F l.chart (closure half) → Ψ (F, l.turn 1 2, f) = l.field p θ f := by
  classical
  let lm : SphereMap → ℂ → ℂ := fun F w => unpack (F (pt w))
  have hlmm : ∀ w : ℂ, Measurable fun F : SphereMap => lm F w := fun w =>
    measurable_unpack.comp (measurable_pi_apply (pt w))
  have hHc : H ⊆ closure H := subset_closure
  -- the charts and constants which some lens reads
  let G : Set (SphereMap × ℝ × PlaneField) := {q | ∃ l : Lens, l.valid ∧
    EqOn (lm q.1) l.liftMap (closure H) ∧ q.2.1 = l.turn 1 2 ∧ InjOn l.project H}
  let fG : G → ℂ → ℂ := fun q z => Complex.exp (lm q.1.1 z)
  let gG : G → ℂ → ℝ := fun q z => θ * p.σ - (p.A + p.σ) * (lm q.1.1 z).im -
    p.b * (lm q.1.1 z).re - p.σ * argRead (lm q.1.1) q.1.2.1 z
  have hGl : ∀ q : G, ∃ l : Lens, l.valid ∧ EqOn (lm q.1.1) l.liftMap (closure H) ∧
      q.1.2.1 = l.turn 1 2 ∧ InjOn l.project H := fun q => q.2
  have harg : ∀ (F : SphereMap) (c : ℝ) (l : Lens), l.valid →
      EqOn (lm F) l.liftMap (closure H) → c = l.turn 1 2 →
      ∀ z ∈ H, argRead (lm F) c z = l.argument z := by
    intro F c l hv heq hc z hz
    rw [argRead_congr (g := l.liftMap) (fun w hw => heq hw.1) c hz, hc, argRead_eq hv hz]
  have hfd : ∀ q : G, DifferentiableOn ℂ (fG q) (points hWin) := by
    intro q
    obtain ⟨l, hv, heq, -, -⟩ := hGl q
    have hd' := ((liftMap_diff hv).1).cexp
    exact hd'.congr fun z hz => congrArg Complex.exp (heq (hHc hz))
  have hfi : ∀ q : G, InjOn (fG q) (points hWin) := by
    intro q
    obtain ⟨l, -, heq, -, hinj⟩ := hGl q
    exact hinj.congr fun z hz => (congrArg Complex.exp (heq (hHc hz))).symm
  have hfm : ∀ z ∈ points hWin, Measurable fun q : G => fG q z := fun z _ =>
    Complex.measurable_exp.comp ((hlmm z).comp (measurable_fst.comp measurable_subtype_coe))
  have hgc : ∀ q : G, ContinuousOn (gG q) (points hWin) := by
    intro q
    obtain ⟨l, hv, heq, hc, -⟩ := hGl q
    have hlc : ContinuousOn (lm q.1.1) H :=
      ((liftMap_diff hv).1.continuousOn).congr fun z hz => heq (hHc hz)
    have hac : ContinuousOn (fun z => argRead (lm q.1.1) q.1.2.1 z) H :=
      (continuousOn_argument hv).congr fun z hz => harg _ _ l hv heq hc z hz
    exact ((continuousOn_const.sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hlc))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hlc))).sub
      (continuousOn_const.mul hac)
  have hgm : ∀ z ∈ points hWin, Measurable fun q : G => gG q z := by
    intro z hz
    have hF : Measurable fun q : G => q.1.1 := measurable_fst.comp measurable_subtype_coe
    have hz1 := (hlmm z).comp hF
    have ha : Measurable fun q : G => argRead (lm q.1.1) q.1.2.1 z :=
      measurable_argRead (X := G) (f := fun q => lm q.1.1) (c := fun q => q.1.2.1)
        (fun w _ => (hlmm w).comp hF)
        (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)) hz
    exact ((measurable_const.sub
      (measurable_const.mul (Complex.measurable_im.comp hz1))).sub
      (measurable_const.mul (Complex.measurable_re.comp hz1))).sub
      (measurable_const.mul ha)
  have hmaps : ∀ q : G, MapsTo (fG q) (points hWin) (points (⊤ : Window)) :=
    fun _ _ _ => trivial
  have hΨ := N29_2.measurable_pullAdd_chartFamily (U := (⊤ : Window)) (V := hWin) fG gG
    hfd hfi hmaps hfm hgc hgm
  have hΦ : Measurable fun q : G => pullAdd hWin (fG q) (gG q) q.1.2.2 :=
    hΨ.comp ((measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)).prodMk
      measurable_id)
  obtain ⟨Ψ, hΨm, hΨe⟩ := Measurable.exists_eq_measurable_comp
    (f := (Subtype.val : G → SphereMap × ℝ × PlaneField)) hΦ
  refine ⟨Ψ, hΨm, fun l hv hinj F f hF => ?_⟩
  have heq : EqOn (lm F) l.liftMap (closure H) := fun w hw => by
    show unpack (F (pt w)) = unpack (l.chart (pt w))
    rw [hF (pt_closure_half hw)]
  have hq : (F, l.turn 1 2, f) ∈ G := ⟨l, hv, heq, rfl, hinj⟩
  have hYq := congrFun hΨe ⟨_, hq⟩
  simp only [Function.comp_apply] at hYq
  rw [← hYq]
  show pullAdd hWin (fG ⟨_, hq⟩) (gG ⟨_, hq⟩) _ = pullAdd hWin l.project _ _
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => ?_) (fun z hz => ?_)
  · exact congrArg Complex.exp (heq (hHc hz))
  · show θ * p.σ - (p.A + p.σ) * (lm F z).im - p.b * (lm F z).re -
      p.σ * argRead (lm F) (l.turn 1 2) z = _
    rw [harg F _ l hv heq rfl z hz, heq (hHc hz)]

/-- N4. A measurable version of the pulled field, given the chart reading. -/
theorem names_field {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ))
    (_hb : ∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (γ x 0).ground
      ((γ x 0).companion (γ x 1))) (i : ℕ)
    (F : Ω → SphereMap) (hF : ∀ z ∈ closure half, Measurable fun x => F x z)
    (hFl : ∀ᵐ x ∂P, ∀ l, Tag p (θ 0) (γ x 0).ground i l →
      EqOn (F x) l.chart (closure half)) :
    ∃ Y : Ω → HField, Measurable Y ∧ ∀ᵐ x ∂P, ∀ l, Tag p (θ 0) (γ x 0).ground i l →
      Y x = l.field p (θ 1) ((γ x 0).groundField p (h x)) := by
  classical
  -- the sample of the first ray
  have hsample := hg.2.2.2.1 0
  obtain ⟨-, -, hs⟩ := hsample
  dsimp only at hs
  rw [if_pos (show (Background.plane p.r).U = ⊤ from rfl)] at hs
  obtain ⟨e, hlaw, hal⟩ := hs
  have he : AEMeasurable e P := hlaw.1.fst
  have h0 : ∀ᵐ z ∂entrance p,
      z.1.generated ∧ N29_1.LogProps z.1 ∧ Continuous z.1.tipLog := by
    refine ae_of_ae_map (p := fun a : PlaneRay =>
      a.generated ∧ N29_1.LogProps a ∧ Continuous a.tipLog)
      measurable_fst.aemeasurable ?_
    rw [N24_5.map_fst_entrance hp]
    filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1, N29_1.ae_logProps hp hk,
      N29_1.ae_continuous_tipLog hp hk] with a h1 h2 h3
    exact ⟨h1.1, h2, h3⟩
  rw [← hlaw.2] at h0
  have h1 := ae_of_ae_map hlaw.1 h0
  set e' := he.mk e with he'
  -- the ground line, read at rational times
  set f : Ω → ℝ → ℂ := fun x => Ray.logPath ⊤ (γ x 0).ground with hf
  have hline : ∀ᵐ x ∂P, N29_1.TipProps (e x) ∧ (e x).generated ∧ Continuous (e x).tipLog ∧
      (γ x 0).ground = ((e x).addIndex (-((e x).index 0))).sequence := by
    filter_upwards [h1, hal] with x hx hx'
    obtain ⟨j, -, hγ⟩ := hx'
    have htp : N29_1.TipProps (e x) := hx.2.1.toTipProps
    refine ⟨htp, hx.1, hx.2.2, ?_⟩
    set a := e x with ha
    change γ x 0 = (a.addIndex j).sequence at hγ
    have hclock (s : ℝ) : Ray.atClock ⊤ (γ x 0) s = (a.addIndex j).absolute s := by
      rw [hγ]
      exact N29_7.Cuts.atClock_sequence htp j s
    have hgi : (γ x 0).groundIndex = -(a.index 0 + j) := by
      change -((Ray.atClock ⊤ (γ x 0) 0).index 0) = _
      rw [hclock, N29_7.Cuts.index_absolute _ le_rfl, N26_1.index_addIndex]
    change Ray.addIndex (γ x 0) (γ x 0).groundIndex = _
    rw [hgi, hγ, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
    congr 2
    omega
  have hfe : ∀ᵐ x ∂P, ∀ t : ℝ, f x t = deck (-((e x).index 0)) ((e x).tipLog t) := by
    filter_upwards [hline] with x hx t
    show Ray.logPath ⊤ (γ x 0).ground t = _
    rw [hx.2.2.2, N29_1.logPath_sequence hx.1]
  have hq : ∀ q : ℚ, AEMeasurable (fun x => f x q) P := by
    intro q
    obtain ⟨M, hM, hM'⟩ := N29_2.exists_measurable_tipLog_at (q:ℝ)
    have hn : Measurable fun x => (e' x).index 0 :=
      (N27_5.measurable_planeIndex 0).comp he.measurable_mk
    refine ⟨fun x => M (e' x) + fullTurn * ((-((e' x).index 0) : ℤ) : ℂ) * Complex.I, ?_, ?_⟩
    · refine (hM.comp he.measurable_mk).add (Measurable.mul_const (Measurable.const_mul ?_ _) _)
      exact (measurable_from_top (f := fun n : ℤ => (n:ℂ))).comp hn.neg
    · filter_upwards [h1, hline, hfe, he.ae_eq_mk] with x hx hl ht heq
      have heq' : e' x = e x := heq.symm
      rw [ht, heq', hM' (e x) hx.1 (hx.2.1.ne q)]
      rfl
  have hsheet : ∀ᵐ x ∂P, N29_1.ProperLine (f x) ∧ (sheets p (θ 0) (γ x 0).ground 0).I = univ ∧
      (sheets p (θ 0) (γ x 0).ground 0).pos = f x ∧
      (sheets p (θ 0) (γ x 0).ground 0).arg = logSecants univ (f x) := by
    filter_upwards [h1, hline] with x hx hl
    have hil := N29_1.isLine_logLine hx.2.1 hx.2.2 (-((e x).index 0)) 0 p (θ 0)
    rw [← hl.2.2.2] at hil
    have hpos : (sheets p (θ 0) (γ x 0).ground 0).pos = f x := by
      funext t
      simp [sheets, Passage.logLine, deck, f]
    have hI : (sheets p (θ 0) (γ x 0).ground 0).I = univ := hil.1
    obtain ⟨-, c2, c3, c4, c5⟩ := hil
    change Continuous (sheets p (θ 0) (γ x 0).ground 0).pos at c2
    change Function.Injective (sheets p (θ 0) (γ x 0).ground 0).pos at c3
    rw [hpos] at c2 c3
    refine ⟨⟨c2, c3, ?_, ?_⟩, hI, hpos, ?_⟩
    · exact c4.congr fun t => congrArg Complex.re (congrFun hpos t)
    · exact c5.congr fun t => congrArg Complex.re (congrFun hpos t)
    · show logSecants (sheets p (θ 0) (γ x 0).ground 0).I
        (sheets p (θ 0) (γ x 0).ground 0).pos = _
      rw [hI, hpos]
  have hl : ∀ᵐ x ∂P, N29_1.ProperLine (f x) := hsheet.mono fun x hx => hx.1
  -- the chart reading on the closed half plane
  set lm : Ω → ℂ → ℂ := fun x w => unpack (F x (pt w)) with hlm
  have hlmm : ∀ w ∈ closure H, Measurable fun x => lm x w := by
    intro w hw
    have hFw : Measurable fun x => F x (pt w) := hF _ (pt_closure_half hw)
    exact measurable_unpack.comp hFw
  -- the two times and the constant of the turn
  obtain ⟨T1, hT1, hT1'⟩ := exists_time hl hq (hlmm 1 one_mem.1).aemeasurable
  obtain ⟨T2, hT2, hT2'⟩ := exists_time hl hq (hlmm 2 two_mem.1).aemeasurable
  set U1 := hT1.mk T1 with hU1
  set U2 := hT2.mk T2 with hU2
  let s : Ω → ℝ := fun x => min (U1 x) (U2 x)
  let t : Ω → ℝ := fun x => if U1 x = U2 x then s x + 1 else max (U1 x) (U2 x)
  have hsm : Measurable s := hT1.measurable_mk.min hT2.measurable_mk
  have htm : Measurable t :=
    Measurable.ite (measurableSet_eq_fun hT1.measurable_mk hT2.measurable_mk)
      (hsm.add_const 1) (hT1.measurable_mk.max hT2.measurable_mk)
  have hst : ∀ x, s x < t x := by
    intro x
    show min (U1 x) (U2 x) < if U1 x = U2 x then min (U1 x) (U2 x) + 1 else max (U1 x) (U2 x)
    split_ifs with h
    · linarith
    · exact min_lt_max.2 h
  have hc := aemeasurable_logSecants hl hq hsm.aemeasurable htm.aemeasurable hst
  set c := hc.mk _ with hcdef
  -- what a tagged lens gives
  have hstrip := ae_ground_strip (γ := γ) (h := h) hp hk hg hd
    (fun j => ae_sequence hp hk hg j)
  have hread : ∀ᵐ x ∂P, ∀ l, Tag p (θ 0) (γ x 0).ground i l →
      l.valid ∧ EqOn (lm x) l.liftMap (closure H) ∧ c x = l.turn 1 2 ∧
        InjOn l.project H := by
    filter_upwards [hsheet, hFl, hstrip, hT1', hT2', hT1.ae_eq_mk, hT2.ae_eq_mk,
      hc.ae_eq_mk] with x hx hFx hsx h1x h2x e1 e2 ec l htag
    have hinc := htag.1.1
    have hcal := htag.1.2
    have hv : l.valid := hinc.1
    have heq : EqOn (lm x) l.liftMap (closure H) := fun w hw => by
      show unpack (F x (pt w)) = unpack (l.chart (pt w))
      rw [hFx l htag (pt_closure_half hw)]
    have ha : N34_3.ProperLine (sheets p (θ 0) (γ x 0).ground 0) := by
      obtain ⟨hpl, -, hpos, -⟩ := hx
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hpos]
      exacts [hpl.cont, hpl.inj, hpl.lo, hpl.hi]
    obtain ⟨t1, t2, hne, q1, q2, harg⟩ := calibrated_read ha hinc hcal hx.2.1
    have k1 : U1 x = t1 := by
      have e1' : T1 x = U1 x := e1
      rw [← e1']
      refine h1x t1 ?_
      rw [← hx.2.2.1, q1, heq one_mem.1]
    have k2 : U2 x = t2 := by
      have e2' : T2 x = U2 x := e2
      rw [← e2']
      refine h2x t2 ?_
      rw [← hx.2.2.1, q2, heq two_mem.1]
    have hcx : c x = l.turn 1 2 := by
      have hs' : s x = min t1 t2 := by simp only [s, k1, k2]
      have ht' : t x = max t1 t2 := by simp only [t, k1, k2, if_neg hne]
      have ec' : logSecants univ (f x) (s x) (t x) = c x := ec
      rw [← ec', hs', ht', ← hx.2.2.2]
      exact harg
    refine ⟨hv, heq, hcx, ?_⟩
    obtain ⟨b, hs'⟩ := hsx
    have hsub : points l.dom ⊆
        (sheets p (θ 0) (γ x 0).ground 0).gapRegion (sheets p (θ 0) (γ x 0).ground 1) := by
      obtain ⟨z, -, hz⟩ := hinc.2.1
      rw [hz]
      exact connectedComponentIn_subset _ _
    rw [N29_5.gapRegion_eq (N29_5.deckPair_of_strip hs')] at hsub
    obtain ⟨-, hinj, hmaps, -⟩ := liftMap_diff hv
    exact (N29_5.exp_injOn_gap (N29_5.deckPair_of_strip hs')).comp hinj
      fun z hz => hsub (hmaps hz)
  -- the measurable chart, ground field and field map
  obtain ⟨Ψ, hΨm, hΨe⟩ := exists_fieldMap p (θ 1)
  let F' : Ω → SphereMap := fun x z => if z ∈ closure half then F x z else pt 0
  have hF' : Measurable F' := by
    refine measurable_pi_iff.2 fun z => ?_
    by_cases hz : z ∈ closure half
    · simpa only [F', if_pos hz] using hF z hz
    · simp only [F', if_neg hz]
      exact measurable_const
  obtain ⟨μ₀, hμ⟩ := N29_7.Canonical.exists_pair_law hp hk (θ 0)
  have hGF : AEMeasurable (fun x => (γ x 0).groundField p (h x)) P :=
    (hμ (N29_7.OneRay.of_conicPair hg)).1.snd
  set K := hGF.mk _ with hK
  refine ⟨fun x => Ψ (F' x, c x, K x),
    hΨm.comp (hF'.prodMk (hc.measurable_mk.prodMk hGF.measurable_mk)), ?_⟩
  filter_upwards [hread, hFl, hGF.ae_eq_mk] with x hx hFx hKx l htag
  obtain ⟨hv, -, hcx, hinj⟩ := hx l htag
  have hKx' : K x = (γ x 0).groundField p (h x) := hKx.symm
  have hFe : EqOn (F' x) l.chart (closure half) := fun z hz => by
    simp only [F', if_pos hz]
    exact hFx l htag hz
  show Ψ (F' x, c x, K x) = _
  rw [hcx, hKx']
  exact hΨe l hv hinj _ _ hFe

end IGBlueprint.Lib.N29_8
