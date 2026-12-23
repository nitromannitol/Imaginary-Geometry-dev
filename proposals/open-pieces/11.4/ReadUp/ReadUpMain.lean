import ReadUpGen
import RedrawnCover
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.StageLaw

/-!
# `ReadUp` for a chord of the half plane from `0` to infinity

`read_up_gen`: for every good legal `d₀` with launch `0` and goal infinity whose chords on the test have
their open trace in the region, the chord is read at the first hit of `w` of the first box, and the record
is the part of the chord between the two cuts.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Redrawn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Cut

noncomputable section

local notation "I" => unitInterval

theorem seg_flip_up (F : ℝ → Sph) (a b : ℝ) : seg (fun s => F (1 - s)) a b = seg F (1 - a) (1 - b) := by
  unfold seg
  congr 1
  funext y
  congr 1
  ring

theorem part_zero_up {F : ℝ → Sph} (hF : ContinuousOn F I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) {x : ℝ}
    (hx : x ∈ I) : (seg F a (a + (b - a) * x)).Prefix (seg F a b) := by
  have I0 : (0:ℝ) ∈ I := N11_3Fin.I0
  obtain ⟨φ, hmono, hcont, hmaps, p0, p1, hsur, hr⟩ :=
    IGBlueprint.Lib.N11_1FinFin.clock_exists (N11_3Fin.seg_cont hF ha hb)
  refine ⟨φ x, hmaps hx, ?_⟩
  have h := N11_3Fin.part_seg (G := fun s => F (a + (b - a) * s)) hmono hcont hmaps hr I0 hx
  rw [p0] at h
  refine h.trans ?_
  unfold seg
  congr 1
  funext y
  congr 1
  ring

/-- The cuts of a box along a path, once its two times are known. -/
theorem box_cuts_up {B : EndBox} (hB : B.valid) {H : ℝ → Sph} (hH : ContinuousOn H I) {α τ : ℝ}
    (hα : 0 < α) (hατ : α < τ) (hτ : τ < 1) (hv : H α ∈ B.v) (hw : H τ ∈ B.w)
    (hoffv : ∀ s ∈ I, α < s → H s ∉ B.v) (hoffw : ∀ s ∈ I, s < τ → H s ∉ B.w) :
    B.toW (seg H 0 1) = seg H 0 τ ∧ B.crossing (seg H 0 τ) = seg H α τ ∧
      B.crossing (seg H 0 1) = seg H α τ ∧ B.toV (seg H 0 1) = seg H 0 α ∧
      B.fromV (seg H 0 1) = seg H α 1 ∧ B.fromW (seg H 0 1) = seg H τ 1 := by
  have I0 : (0:ℝ) ∈ I := N11_3Fin.I0
  have I1 : (1:ℝ) ∈ I := N11_3Fin.I1
  have αI : α ∈ I := ⟨hα.le, (hατ.trans hτ).le⟩
  have τI : τ ∈ I := ⟨(hα.trans hατ).le, hτ.le⟩
  have τ0 : 0 < τ := hα.trans hατ
  have cw : IsClosed B.w := (isCompact_line hB 2).isClosed
  have cv : IsClosed B.v := (isCompact_line hB 0).isClosed
  set x : ℝ := (τ - α) / τ with hx
  have xI : x ∈ I := ⟨div_nonneg (by linarith) τ0.le, (div_le_one τ0).2 (by linarith)⟩
  have xe : τ + (0 - τ) * x = α := by
    rw [hx]; field_simp; ring
  have thw : ∀ b ∈ I, τ ≤ b → 0 < b → (seg H 0 b).through B.w = seg H 0 τ := by
    intro b bI hb b0
    have yI : τ / b ∈ I := ⟨div_nonneg τ0.le b0.le, (div_le_one b0).2 hb⟩
    have ye : 0 + (b - 0) * (τ / b) = τ := by field_simp; ring
    have h := N11_3Fin.seg_through_eq hH I0 bI cw yI (fun y hy h => by
      have h1 : y * b < τ := (lt_div_iff₀ b0).1 h
      have e : 0 + (b - 0) * y = y * b := by ring
      rw [e]
      exact hoffw _ ⟨mul_nonneg hy.1 b0.le, (h1.trans hτ).le⟩ h1) (by rw [ye]; exact hw)
    rw [ye] at h
    exact h
  have t1 : B.toW (seg H 0 1) = seg H 0 τ := thw 1 I1 hτ.le one_pos
  have t2 : B.toW (seg H 0 τ) = seg H 0 τ := thw τ τI le_rfl τ0
  have thv : (seg H τ 0).through B.v = seg H τ α := by
    have h := N11_3Fin.seg_through_eq hH τI I0 cv xI (fun y hy h => by
      have h1 : α < τ + (0 - τ) * y := by
        have : y * τ < τ - α := (lt_div_iff₀ τ0).1 h
        nlinarith
      exact hoffv _ (N11_3Fin.mid_mem τI I0 hy) h1) (by rw [xe]; exact hv)
    rw [xe] at h
    exact h
  have cr : ∀ c : Curve, B.toW c = seg H 0 τ → B.crossing c = seg H α τ := by
    intro c hc
    show ((B.toW c).rev.through B.v).rev = _
    rw [hc, N11_3Fin.seg_rev hH I0 τI, thv, N11_3Fin.seg_rev hH τI αI]
  have tv : B.toV (seg H 0 1) = seg H 0 α := by
    show ((B.toW (seg H 0 1)).rev.after (B.crossing (seg H 0 1)).rev).rev = _
    rw [t1, cr _ t1, N11_3Fin.seg_rev hH I0 τI, N11_3Fin.seg_rev hH αI τI]
    have h := N11_3Fin.seg_after hH τI I0 xI
    rw [xe] at h
    rw [h, N11_3Fin.seg_rev hH αI I0]
  refine ⟨t1, cr _ t2, cr _ t1, tv, ?_, ?_⟩
  · show (seg H 0 1).after (B.toV (seg H 0 1)) = _
    rw [tv]
    have h := N11_3Fin.seg_after hH I0 I1 αI
    rw [show (0:ℝ) + (1 - 0) * α = α by ring] at h
    exact h
  · show (seg H 0 1).after (B.toW (seg H 0 1)) = _
    rw [t1]
    have h := N11_3Fin.seg_after hH I0 I1 τI
    rw [show (0:ℝ) + (1 - 0) * τ = τ by ring] at h
    exact h

theorem zoom_seg_up {F : ℝ → Sph} (hF : ContinuousOn F I) (hFh : MapsTo F I (closure half)) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (e : End) (d t : ℝ) (ht : Real.exp (-(e.sign * d)) = Real.exp t) :
    zoomEnd e d (seg F a b) = seg (fun s => dilation (Real.exp t) (F s)) a b := by
  have h : zoomEnd e d (seg F a b) = (seg F a b).map (dilation (Real.exp (-(e.sign * d)))) := rfl
  rw [h, ht]
  exact N11_3Fin.seg_map hF ha hb hFh (N17_2Rev.continuous_dilation (Real.exp_pos t)).continuousOn

theorem dil_half_up (t : ℝ) : MapsTo (dilation (Real.exp t)) half half :=
  (extended_dil (Real.exp_pos t)).1.2.2.1.mapsTo

theorem dil_inj_up (t : ℝ) : Function.Injective (dilation (Real.exp t)) := by
  intro p q h
  have := congrArg (dilation (Real.exp (-t))) h
  rwa [dil_exp', dil_exp'] at this

theorem dil_zero_up (t : ℝ) : dilation (Real.exp t) (pt 0) = pt 0 := by
  change pt ((Real.exp t : ℂ) * 0) = pt 0
  rw [mul_zero]

theorem dil_pole_up (t : ℝ) : dilation (Real.exp t) pole = pole := rfl

/-- The pair of gates: the line `v` of each of the two boxes, moved to its height. -/
def gates_up (J₀ J₁ : Junction) (D₀ D₁ : ℝ) : PairOfCuts := fun e =>
  match e with
  | .bottom => (J₀.A.mid J₀.i).gate .bottom (h₀ J₀ D₀)
  | .top => (J₁.A.mid J₁.i).gate .top (h₁ J₁ D₁)

/-- The test: chords of the middle which fit the two labels at their heights. -/
def testE_up (J₀ J₁ : Junction) (D₀ D₁ : ℝ) : Set Curve :=
  {x | Middle x ∧ (J₀.A.mid J₀.i).fits J₀.e (h₀ J₀ D₀) false x ∧
    (J₁.A.mid J₁.i).fits J₁.e (h₁ J₁ D₁) false x}

/-- `ReadUpR` with the outer test at the second box: what follows the first `v` of that box follows its outer
tube. -/
def ReadUpF (k : ℝ) (J₀ J₁ : Junction) (d₀ : ChordData) (c : Side → Curve) (D₀ D₁ : ℝ) (Pc : Measure Curve)
    (E : Set Curve) (R : Curve → Curve) : Prop :=
  ∀ᵐ x ∂Pc, x ∈ E →
    let w := zoomEnd J₀.e (h₀ J₀ D₀) x
    let u := (box₀ J₀).box.toW w
    let μ := zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.fromW w)
    let z := zoomEnd J₁.e (h₁ J₁ D₁) μ
    (w ∈ (box₀ J₀).startEvent ∧ ∃ m, (xm k J₀ d₀ c D₀ D₁ u).Arc J₀ J₁ .redraw m ∧ m.Prefix μ ∧
      R x = (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join m) ∧
    (box₁ J₁).outer.follows (z.after (z.through (box₁ J₁).box.v))

theorem ReadUpF.toR {k : ℝ} {J₀ J₁ : Junction} {d₀ : ChordData} {c : Side → Curve} {D₀ D₁ : ℝ} {Pc : Measure Curve}
    {E : Set Curve} {R : Curve → Curve} (h : ReadUpF k J₀ J₁ d₀ c D₀ D₁ Pc E R) :
    ReadUpR k J₀ J₁ d₀ c D₀ D₁ Pc E R := by
  filter_upwards [h] with x hx hxE using (hx hxE).1

theorem read_up_full {k : ℝ} (hk : ordinary k) {J₀ J₁ : Junction} (ok₀ : J₀.OK) (ok₁ : J₁.OK)
    (hbot : J₀.e = .bottom) (htop : J₁.e = .top) {d₀ : ChordData} (hd₀ : d₀.good) (hl₀ : d₀.w.legal)
    (hla : d₀.launch = pt 0) (hgo : d₀.goal = pole) :
    ∃ Dmin : ℝ, ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ → ∀ c : Side → Curve,
      (∀ᵐ x ∂d₀.law k, x ∈ testE_up J₀ J₁ D₀ D₁ → x.openTrace ⊆ d₀.region) →
      ReadUpF k J₀ J₁ d₀ c D₀ D₁ (d₀.law k) (testE_up J₀ J₁ D₀ D₁)
        (fun x => x.betweenCuts (gates_up J₀ J₁ D₀ D₁)) := by
  have I0 : (0:ℝ) ∈ I := N11_3Fin.I0
  have I1 : (1:ℝ) ∈ I := N11_3Fin.I1
  have L0 : 0 < J₀.L := ok₀.pos
  have L1 : 0 < J₁.L := ok₁.pos
  obtain ⟨M₀, hM₀⟩ := family_level (ok₀.central.midCompact J₀.i).1
    (fun c hc => ⟨((ok₀.central.midCompact J₀.i).2 c hc).2.1, ((ok₀.central.midCompact J₀.i).2 c hc).1⟩) J₀.e
  obtain ⟨M₁, hM₁⟩ := family_level (ok₁.central.midCompact J₁.i).1
    (fun c hc => ⟨((ok₁.central.midCompact J₁.i).2 c hc).2.1, ((ok₁.central.midCompact J₁.i).2 c hc).1⟩) J₁.e
  refine ⟨2 * J₀.L + 2 * J₁.L + M₀ + M₁ + |(J₀.box .free).off| + |(J₁.box .free).off|, ?_⟩
  intro D₀ D₁ hD₀ hD₁ c hop
  set A₀ := J₀.A.mid J₀.i with hA₀
  set A₁ := J₁.A.mid J₁.i with hA₁
  have big₀ : 2 * J₀.L + 2 * J₁.L + M₀ + M₁ ≤ h₀ J₀ D₀ := by
    unfold h₀
    have := neg_abs_le (J₀.box .free).off
    have := abs_nonneg (J₁.box .free).off
    linarith
  have big₁ : 2 * J₀.L + 2 * J₁.L + M₀ + M₁ ≤ h₁ J₁ D₁ := by
    unfold h₁
    have := neg_abs_le (J₁.box .free).off
    have := abs_nonneg (J₀.box .free).off
    linarith
  set t₀ := h₀ J₀ D₀ with ht₀
  set t₁ := h₁ J₁ D₁ with ht₁
  have M0 : (0:ℝ) ≤ M₀ := Nat.cast_nonneg _
  have M1 : (0:ℝ) ≤ M₁ := Nat.cast_nonneg _
  have v₀ := ok₀.valid.1 J₀.i
  have v₁ := ok₁.valid.1 J₁.i
  rw [← hA₀] at v₀
  rw [← hA₁] at v₁
  obtain ⟨hB₀, harea₀, -, -, -, hmar₀, -⟩ := v₀
  obtain ⟨hB₁, harea₁, -, -, -, hmar₁, -⟩ := v₁
  have lab₀ := ok₀.models.midBox J₀.i
  have lab₁ := ok₁.models.midBox J₁.i
  rw [← hA₀] at lab₀
  rw [← hA₁] at lab₁
  set F₀ := J₀.mid J₀.i with hF₀
  set F₁ := J₁.mid J₁.i with hF₁
  have box₀e : F₀.box = A₀.B := lab₀.box
  have box₁e : F₁.box = A₁.B := lab₁.box
  have hE : F₀.box.valid := box₀e ▸ hB₀
  have hArcs : N11_3Fin.Arcs F₀.box.w {c | F₀.front c} := front_arcsR lab₀.valid
  -- the facts on the gate
  set d := dz J₀ d₀ D₀ with hd
  have dgood : d.good := good_zoom_up hd₀ _ _
  have h0 : d.launch ∉ F₀.box.w := by
    have e : d.launch = pt 0 := by
      change dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) d₀.launch = pt 0
      rw [hla, dil_zero_up]
    rw [e]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact pt0_off_up (hE.2.2 ⟨z, hz, h⟩)
  have hg : d.goal ∉ F₀.box.w := by
    have e : d.goal = pole := by
      change dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) d₀.goal = pole
      rw [hgo]
      rfl
    rw [e]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact pole_off_up (hE.2.2 ⟨z, hz, h⟩)
  have wsub : F₀.box.w ⊆ half := (line_subset_area _ _).trans hE.2.2
  obtain ⟨L, -, -, hL⟩ := gate_markov_stage k hk d dgood dgood.1 F₀.box.w (w_closed hE) wsub h0 hg
  set Q : Curve → Prop := fun u => (gateData k d F₀.box.w u).launch = u.finish ∧
    StageOf d.w (gateBack k d F₀.box.w u) ∧
    IGBlueprint.Lib.N14_4.mapOnTrace (closure half) d.f (gateBack k d F₀.box.w u) = u ∧
    (gateBack k d F₀.box.w u).trace ⊆ closure half with hQ
  have mW : Measurable F₀.box.toW := N11_3Fin.meas_toW hE
  have mstart : MeasurableSet F₀.startEvent := hArcs.meas.preimage mW
  have gateQ : ∀ᵐ u ∂((d.law k).restrict F₀.startEvent).map F₀.box.toW, Q u := by
    have hac : ((d.law k).restrict F₀.startEvent).map F₀.box.toW ≪
        ((d.law k).restrict {c | (c.through F₀.box.w).finish ∈ F₀.box.w ∧ c.through F₀.box.w ≠ c}).map
          (fun c => c.through F₀.box.w) := by
      refine Measure.absolutelyContinuous_of_le (Measure.map_mono ?_ mW)
      refine Measure.restrict_mono_ae ?_
      filter_upwards [N11_3Fin.ae_ends hk dgood (show d.w.legal from hl₀)] with c hc hs
      have hf : (F₀.box.toW c).finish ∈ F₀.box.w := hs.2.1
      refine ⟨hf, fun he => ?_⟩
      rw [show F₀.box.toW c = c from he, hc.2] at hf
      exact hg hf
    exact hac.ae_le (hL.mono fun u hu => ⟨hu.1.2.2.2.2.1, hu.2⟩)
  have dlaw : d.law k = (d₀.law k).map (zoomEnd J₀.e t₀) := zoom_law' hk hd₀ _ _
  have gate : ∀ᵐ x ∂d₀.law k, zoomEnd J₀.e t₀ x ∈ F₀.startEvent → Q (F₀.box.toW (zoomEnd J₀.e t₀ x)) := by
    have h := ae_of_ae_map mW.aemeasurable gateQ
    rw [ae_restrict_iff' mstart, dlaw] at h
    exact ae_of_ae_map (meas_zoom _ _).aemeasurable h
  -- the preimage of the chord
  have pre : ∀ᵐ x ∂d₀.law k, ∃ q : Curve, q.Simple ∧ halfChord q ∧ (∀ s, noRealInterval q s) ∧
      q.map d₀.f = x := by
    set μ := chordal k d₀.w with hμ
    set Φ := IGBlueprint.Lib.N14_4.mapOnTrace (closure half) d₀.f with hΦ
    have mΦ : Measurable Φ := IGBlueprint.Lib.N14_4.measurable_mapOnTrace isClosed_closure.isCompact hd₀.2.1.2
    have hc := ae_chord_up hk hl₀
    rw [← hμ] at hc
    have eq : (fun c => c.map d₀.f) =ᵐ[μ] Φ := by
      filter_upwards [hc] with q hq
      exact (IGBlueprint.Lib.N14_4.mapOnTrace_apply hq.2.1.2.2).symm
    have law : d₀.law k = μ.map Φ := by
      show μ.map (fun c => c.map d₀.f) = μ.map Φ
      exact Measure.map_congr eq
    haveI : IsProbabilityMeasure μ := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_chordal hk.1 hl₀.1
    set bad := {q : Curve | ¬ (q.Simple ∧ halfChord q ∧ ∀ s, noRealInterval q s)} with hbad
    have bad0 : μ bad = 0 := ae_iff.1 hc
    set A := (toMeasurable μ bad)ᶜ with hA
    have mA : MeasurableSet A := (measurableSet_toMeasurable _ _).compl
    have An : μ Aᶜ = 0 := by rw [hA, compl_compl, measure_toMeasurable, bad0]
    have Ag : ∀ q ∈ A, q.Simple ∧ halfChord q ∧ ∀ s, noRealInterval q s := fun q hq => by
      by_contra h
      exact hq (subset_toMeasurable _ _ h)
    have nm : NullMeasurableSet (Φ '' A) (μ.map Φ) := by
      letI : TopologicalSpace Curve := (inferInstance : MetricSpace Curve).toUniformSpace.toTopologicalSpace
      exact InteractingSLE.analyticSet_nullMeasurableSet (mA.analyticSet_image mΦ) _
    have im : ∀ᵐ x ∂μ.map Φ, x ∈ Φ '' A := by
      refine mem_ae_iff.2 ?_
      show (μ.map Φ) (Φ '' A)ᶜ = 0
      rw [Measure.map_apply₀ mΦ.aemeasurable nm.compl]
      refine measure_mono_null (fun q hq hqA => hq (mem_image_of_mem _ hqA)) An
    rw [law]
    filter_upwards [im] with x hx
    obtain ⟨q, hq, rfl⟩ := hx
    have g := Ag q hq
    exact ⟨q, g.1, g.2.1, g.2.2, IGBlueprint.Lib.N14_4.mapOnTrace_apply g.2.1.2.2 ▸ rfl⟩
  filter_upwards [pre, gate, hop] with x hpre hgate hopx hxE
  obtain ⟨q, qs, qh, qnr, qx⟩ := hpre
  obtain ⟨xm', fit₀, fit₁⟩ := hxE
  have hopen := hopx ⟨xm', fit₀, fit₁⟩
  obtain ⟨Gc, Ginj, xG, G0, G1, q1, qhalf⟩ := path_up hd₀ hla hgo qs qh qnr qx xm'.1 hopen
  set G : ℝ → Sph := d₀.f ∘ q.run with hG
  change G 0 = pt 0 at G0
  change G 1 = pole at G1
  have regsub : d₀.region ⊆ half := hd₀.2.2
  have Gin : ∀ s ∈ Ioo (0:ℝ) 1, G s ∈ half := fun s hs => regsub (mem_image_of_mem _ (qhalf s hs))
  have Gcl : MapsTo G I (closure half) := by
    have h := MapsTo.closure_of_continuousOn (s := Ioo (0:ℝ) 1) (t := half) (f := G) Gin
      (by rw [closure_Ioo zero_ne_one]; exact Gc)
    rwa [closure_Ioo zero_ne_one] at h
  -- the two zoomed paths
  set G₀ : ℝ → Sph := fun s => dilation (Real.exp t₀) (G s) with hG₀
  set G₁ : ℝ → Sph := fun s => dilation (Real.exp (-t₁)) (G s) with hG₁
  have dc : ∀ t : ℝ, Continuous (dilation (Real.exp t)) := fun t => N17_2Rev.continuous_dilation (Real.exp_pos t)
  have G₀c : ContinuousOn G₀ I := (dc t₀).comp_continuousOn Gc
  have G₁c : ContinuousOn G₁ I := (dc (-t₁)).comp_continuousOn Gc
  have G₀inj : InjOn G₀ I := fun a ha b hb h => Ginj ha hb (dil_inj_up _ h)
  have G₁inj : InjOn G₁ I := fun a ha b hb h => Ginj ha hb (dil_inj_up _ h)
  have G₀cl : MapsTo G₀ I (closure half) := fun s hs =>
    (dil_half_up t₀).closure (dc t₀) (Gcl hs)
  have G₁cl : MapsTo G₁ I (closure half) := fun s hs =>
    (dil_half_up (-t₁)).closure (dc (-t₁)) (Gcl hs)
  have ex₀ : Real.exp (-(J₀.e.sign * t₀)) = Real.exp t₀ := by
    rw [hbot]; congr 1; simp [End.sign]
  have ex₀' : Real.exp (-(J₀.e.sign * -t₀)) = Real.exp (-t₀) := by
    rw [hbot]; congr 1; simp [End.sign]
  have ex₁ : Real.exp (-(J₁.e.sign * t₁)) = Real.exp (-t₁) := by
    rw [htop]; congr 1; simp [End.sign]
  have Z₀ : ∀ a ∈ I, ∀ b ∈ I, zoomEnd J₀.e t₀ (seg G a b) = seg G₀ a b := fun a ha b hb =>
    zoom_seg_up Gc Gcl ha hb _ _ _ ex₀
  have Z₁ : ∀ a ∈ I, ∀ b ∈ I, zoomEnd J₁.e t₁ (seg G a b) = seg G₁ a b := fun a ha b hb =>
    zoom_seg_up Gc Gcl ha hb _ _ _ ex₁
  have Zi : ∀ a ∈ I, ∀ b ∈ I, zoomEnd J₀.e (-t₀) (seg G₀ a b) = seg G a b := by
    intro a ha b hb
    rw [zoom_seg_up G₀c G₀cl ha hb _ _ _ ex₀']
    congr 1
    funext s
    exact dil_exp' _ _
  set z₀ := zoomEnd J₀.e t₀ x with hz₀
  set z₁ := zoomEnd J₁.e t₁ x with hz₁
  have z₀e : z₀ = seg G₀ 0 1 := by rw [hz₀, xG, Z₀ 0 I0 1 I1]
  have z₁e : z₁ = seg G₁ 0 1 := by rw [hz₁, xG, Z₁ 0 I0 1 I1]
  have chord_of : ∀ (H : ℝ → Sph), ContinuousOn H I → InjOn H I → H 0 = pt 0 → H 1 = pole →
      MapsTo H I (closure half) → halfChord (seg H 0 1) ∧ (seg H 0 1).Simple := by
    intro H Hc Hi H0 H1 Hcl
    refine ⟨⟨?_, ?_, ?_⟩, simple_seg_up Hc Hi I0 I1 zero_ne_one⟩
    · rw [(N11_3Fin.seg_ends Hc I0 I1).1, H0]
    · rw [(N11_3Fin.seg_ends Hc I0 I1).2, H1]
    · rw [N11_3Fin.seg_trace Hc I0 I1]
      rintro _ ⟨s, hs, rfl⟩
      rw [uIcc_of_le zero_le_one] at hs
      exact Hcl hs
  have G₀0 : G₀ 0 = pt 0 := by simp only [hG₀, G0, dil_zero_up]
  have G₀1 : G₀ 1 = pole := by simp only [hG₀, G1, dil_pole_up]
  have G₁0 : G₁ 0 = pt 0 := by simp only [hG₁, G0, dil_zero_up]
  have G₁1 : G₁ 1 = pole := by simp only [hG₁, G1, dil_pole_up]
  have ch₀ := chord_of G₀ G₀c G₀inj G₀0 G₀1 G₀cl
  have ch₁ := chord_of G₁ G₁c G₁inj G₁0 G₁1 G₁cl
  rw [← z₀e] at ch₀
  rw [← z₁e] at ch₁
  have u₀ : A₀.uses J₀.e false z₀ := fit₀
  have u₁ : A₁.uses J₁.e false z₁ := fit₁
  have out₀ : J₀.e.outward z₀ = z₀ := by rw [hbot]; rfl
  have out₁ : J₁.e.outward z₁ = seg (fun s => G₁ (1 - s)) 0 1 := by
    rw [htop]
    show z₁.rev = _
    rw [z₁e, N11_3Fin.seg_rev G₁c I0 I1, seg_flip_up, sub_zero, sub_self]
  -- the times of the first box
  have pass₀ : A₀.B.passes (seg G₀ 0 1) := by
    have h := u₀.1
    rwa [out₀, z₀e] at h
  have p0 : (pt 0 : Sph) ∉ half := pt0_off_up
  have pp : pole ∉ half := pole_off_up
  obtain ⟨α, τ, α0, ατ, τ1, hαv, hτw, offv₀, offw₀⟩ :=
    cuts_up hB₀ G₀c G₀inj (G₀0 ▸ p0) (G₀1 ▸ pp) pass₀
  -- the times of the second box, read from infinity
  set H₁ : ℝ → Sph := fun s => G₁ (1 - s) with hH₁
  have flip : MapsTo (fun s : ℝ => 1 - s) I I := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have H₁c : ContinuousOn H₁ I := G₁c.comp (by fun_prop) flip
  have H₁inj : InjOn H₁ I := fun a ha b hb h => by
    have := G₁inj (flip ha) (flip hb) h
    linarith
  have pass₁ : A₁.B.passes (seg H₁ 0 1) := by
    have h := u₁.1
    rwa [out₁] at h
  have H₁0 : H₁ 0 = pole := by simp only [hH₁, sub_zero, G₁1]
  have H₁1 : H₁ 1 = pt 0 := by simp only [hH₁, sub_self, G₁0]
  obtain ⟨a₁, τ₁, a₁0, a₁τ, τ₁1, ha₁v, hτ₁w, offv₁, offw₁⟩ :=
    cuts_up hB₁ H₁c H₁inj (H₁0 ▸ pp) (H₁1 ▸ p0) pass₁
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 - a₁ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 1 - τ₁ := ⟨_, rfl⟩
  have T0 : 0 < T := by linarith
  have Tb : T < b := by linarith
  have b1 : b < 1 := by linarith
  have bI : b ∈ I := ⟨(T0.trans Tb).le, b1.le⟩
  have TI : T ∈ I := ⟨T0.le, (Tb.trans b1).le⟩
  have αI : α ∈ I := ⟨α0.le, (ατ.trans τ1).le⟩
  have τI : τ ∈ I := ⟨(α0.trans ατ).le, τ1.le⟩
  have hbv : G₁ b ∈ A₁.B.v := by rw [hb]; exact ha₁v
  have hTw : G₁ T ∈ A₁.B.w := by rw [hT]; exact hτ₁w
  have offb : ∀ s ∈ I, s < b → G₁ s ∉ A₁.B.v := fun s hs h hv => by
    refine offv₁ (1 - s) (flip hs) (by linarith) ?_
    simp only [hH₁, sub_sub_cancel]
    exact hv
  have offT : ∀ s ∈ I, T < s → G₁ s ∉ A₁.B.w := fun s hs h hw => by
    refine offw₁ (1 - s) (flip hs) (by linarith) ?_
    simp only [hH₁, sub_sub_cancel]
    exact hw
  obtain ⟨tW₀, crW₀, -, tV₀, fV₀, fW₀⟩ := box_cuts_up hB₀ G₀c α0 ατ τ1 hαv hτw offv₀ offw₀
  obtain ⟨tW₁, crW₁, -, tV₁, fV₁, fW₁⟩ := box_cuts_up hB₁ H₁c a₁0 a₁τ τ₁1 ha₁v hτ₁w offv₁ offw₁
  have tW₁' : A₁.B.toW (seg H₁ 0 1) = seg G₁ 1 T := by
    rw [tW₁, hH₁, seg_flip_up, sub_zero, ← hT]
  have crW₁' : A₁.B.crossing (seg G₁ 1 T) = seg G₁ b T := by
    rw [hH₁, seg_flip_up, seg_flip_up, sub_zero, ← hT, ← hb] at crW₁
    exact crW₁
  have fW₁' : A₁.B.fromW (seg H₁ 0 1) = seg G₁ T 0 := by
    rw [fW₁, hH₁, seg_flip_up, ← hT, sub_self]
  have fV₁' : A₁.B.fromV (seg H₁ 0 1) = seg G₁ b 0 := by
    rw [fV₁, hH₁, seg_flip_up, ← hb, sub_self]
  -- the levels
  have lev₀ : ∀ s ∈ I, G₀ s ∈ A₀.B.area → G s ≠ pole ∧ G s ≠ pt 0 ∧ -(J₀.L / 2) - t₀ ≤ level (G s) ∧
      level (G s) ≤ J₀.L / 2 - t₀ := fun s _ h => level_dil (s := t₀) (harea₀ h)
  have lev₁ : ∀ s ∈ I, G₁ s ∈ A₁.B.area → G s ≠ pole ∧ G s ≠ pt 0 ∧ -(J₁.L / 2) + t₁ ≤ level (G s) ∧
      level (G s) ≤ J₁.L / 2 + t₁ := fun s _ h => by
    have := level_dil (s := -t₁) (harea₁ h)
    simpa only [sub_neg_eq_add] using this
  have mar₀ := hmar₀ z₀ ch₀.1 ch₀.2
    u₀
  have early : ∀ s ∈ I, s ≤ τ → low (J₀.L - t₀) (G s) := by
    intro s hs h
    rcases le_or_gt s α with h1 | h1
    · have hsub := mar₀.1
      have e : End.bottom.outward z₀ = z₀ := rfl
      have e : ∀ c : Curve, J₀.e.outward c = c := fun c => by rw [hbot]; rfl
      rw [e, z₀e, tV₀, N11_3Fin.seg_trace G₀c I0 αI] at hsub
      have : G₀ s ∈ J₀.e.near (-J₀.L) := hsub ⟨s, mem_uIcc_of_le hs.1 h1, rfl⟩
      rw [hbot] at this
      have l : low (- -J₀.L) (G₀ s) := this
      rw [neg_neg] at l
      exact low_dil (s := t₀) l
    · have hac := pass₀
      have ac := hac.2.1
      have cr : A₀.B.crossing (seg G₀ 0 1) = seg G₀ α τ :=
        (box_cuts_up hB₀ G₀c α0 ατ τ1 hαv hτw offv₀ offw₀).2.2.1
      rw [cr] at ac
      have htr := ac.2.2.2.1
      rw [N11_3Fin.seg_trace G₀c αI τI] at htr
      have : G₀ s ∈ A₀.B.area := by
        obtain ⟨z, hz, e⟩ := htr ⟨s, mem_uIcc_of_le h1.le h, rfl⟩
        exact ⟨z, hz.1.1, e⟩
      have l := lev₀ s hs this
      exact Or.inr ⟨l.1, by linarith [l.2.2.2]⟩
  have high_b : G b ≠ pt 0 ∧ G b ≠ pole ∧ t₁ - J₁.L / 2 ≤ level (G b) := by
    have l := lev₁ b bI (line_subset_area _ _ hbv)
    exact ⟨l.2.1, l.1, by linarith [l.2.2.1]⟩
  have τT : τ < T := by
    by_contra h
    have l := lev₁ T TI (line_subset_area _ _ hTw)
    rcases early T TI (not_lt.1 h) with h0' | ⟨-, h0'⟩
    · exact l.2.1 h0'
    · linarith [l.2.2.1]
  have τb : τ < b := τT.trans Tb
  have αb : α < b := ατ.trans τb
  -- what the chord is on the boxes
  have front₀ : F₀.front (F₀.box.toW z₀) := by
    have h := stop_front (e := J₀.e) lab₀ ch₀.1 ch₀.2 u₀
    rwa [out₀] at h
  have front₁ : F₁.front (F₁.box.toW (seg H₁ 0 1)) := by
    have h := stop_front (e := J₁.e) lab₁ ch₁.1 ch₁.2 u₁
    rwa [out₁] at h
  have hwst : z₀ ∈ F₀.startEvent := front₀
  have ue : F₀.box.toW z₀ = seg G₀ 0 τ := by rw [box₀e, z₀e]; exact tW₀
  have Qu := hgate hwst
  rw [ue] at Qu
  have hfromW : F₀.box.fromW z₀ = seg G₀ τ 1 := by rw [box₀e, z₀e]; exact fW₀
  have hcross : F₀.box.crossing (seg G₀ 0 τ) = seg G₀ α τ := by rw [box₀e]; exact crW₀
  refine ⟨⟨hwst, seg G τ b, ?_⟩, ?hfollow⟩
  case hfollow =>
    change F₁.outer.follows ((zoomEnd J₁.e t₁ (zoomEnd J₀.e (-t₀) (F₀.box.fromW z₀))).after
      ((zoomEnd J₁.e t₁ (zoomEnd J₀.e (-t₀) (F₀.box.fromW z₀))).through F₁.box.v))
    rw [hfromW, Zi τ τI 1 I1, Z₁ τ τI 1 I1]
    have xI : (b - τ) / (1 - τ) ∈ I :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have e : τ + (1 - τ) * ((b - τ) / (1 - τ)) = b := by
      have : 1 - τ ≠ 0 := by linarith
      field_simp
      ring
    have th : (seg G₁ τ 1).through F₁.box.v = seg G₁ τ b := by
      have h := N11_3Fin.seg_through_eq (A := F₁.box.v) G₁c τI I1 (box₁e ▸ (isCompact_line hB₁ 0).isClosed) xI
        (fun r hr h => by
          have h1 : r * (1 - τ) < b - τ := (lt_div_iff₀ (by linarith)).1 h
          rw [box₁e]
          refine offb _ (N11_3Fin.mid_mem τI I1 hr) ?_
          nlinarith) (by rw [e, box₁e]; exact hbv)
      rw [e] at h
      exact h
    have af := N11_3Fin.seg_after G₁c τI I1 xI
    rw [e] at af
    rw [th, af, lab₁.outer]
    have h : A₁.broad.follows (A₁.B.toV (J₁.e.outward z₁)).rev := u₁.2.2
    rw [out₁, tV₁, hH₁, seg_flip_up, sub_zero, ← hb] at h
    rwa [show (seg G₁ 1 b).rev = seg G₁ b 1 from N11_3Fin.seg_rev G₁c I1 bI] at h
  change (xm k J₀ d₀ c D₀ D₁ (F₀.box.toW z₀)).Arc J₀ J₁ .redraw (seg G τ b) ∧
    (seg G τ b).Prefix (zoomEnd J₀.e (-t₀) (F₀.box.fromW z₀)) ∧
    x.betweenCuts (gates_up J₀ J₁ D₀ D₁) =
      (zoomEnd J₀.e (-t₀) (F₀.box.crossing (F₀.box.toW z₀))).join (seg G τ b)
  rw [ue, hfromW, hcross, Zi τ τI 1 I1, Zi α αI τ τI]
  set u := seg G₀ 0 τ with hu
  have eh₀ : (xm k J₀ d₀ c D₀ D₁ u).height₀ J₀ .redraw = t₀ := rfl
  have eh₁ : (xm k J₀ d₀ c D₀ D₁ u).height₁ J₁ .redraw = t₁ := rfl
  have past : (xm k J₀ d₀ c D₀ D₁ u).past J₀ .redraw = u := by
    show zoomEnd J₀.e t₀ (zoomEnd J₀.e (-t₀) u) = u
    exact zoom_neg_cancel _ _ _
  have cross : (xm k J₀ d₀ c D₀ D₁ u).cross J₀ .redraw = seg G₀ α τ := by
    show F₀.box.crossing ((xm k J₀ d₀ c D₀ D₁ u).past J₀ .redraw) = _
    rw [past, hcross]
  have m₀ : zoomEnd J₀.e t₀ (seg G τ b) = seg G₀ τ b := Z₀ τ τI b bI
  have m₁ : zoomEnd J₁.e t₁ (seg G τ b) = seg G₁ τ b := Z₁ τ τI b bI
  have m₁r : (seg G₁ τ b).rev = seg G₁ b τ := N11_3Fin.seg_rev G₁c τI bI
  have tr : ∀ (H : ℝ → Sph), ContinuousOn H I → ∀ p ∈ I, ∀ r ∈ I, p ≤ r → (seg H p r).trace = H '' Icc p r := by
    intro H Hc p hp r hr h
    rw [N11_3Fin.seg_trace Hc hp hr, uIcc_of_le h]
  refine ⟨?_, ?_, ?_⟩
  · refine
      { simple := simple_seg_up Gc Ginj τI bI τb.ne
        start := ?_, inside := ?_, finish := ?_, first := ?_, central₀ := ?_, central₁ := ?_,
        crossing₁ := ?_, center₀ := ?_, center₁ := ?_ }
    · rw [(N11_3Fin.seg_ends Gc τI bI).1]
      show G τ = dilation (Real.exp (-(J₀.e.sign * -t₀))) ((gateData k d F₀.box.w u).launch)
      rw [ex₀', Qu.1, (N11_3Fin.seg_ends G₀c I0 τI).2]
      exact (dil_exp' _ _).symm
    · obtain ⟨-, ⟨cs, t, csG, -, t0, -, ye⟩, ymap, ycl⟩ := Qu
      set y := gateBack k d F₀.box.w u with hy
      have dfc : ContinuousOn d.f (closure half) := dgood.2.1.2
      have ymap' : y.map d.f = u := by
        rw [← IGBlueprint.Lib.N14_4.mapOnTrace_apply ycl]
        exact ymap
      have utr : d.f '' y.trace = G₀ '' Icc 0 τ := by
        have h1 : (y.map d.f).trace = d.f '' y.trace := by
          show (Curve.ofFun (d.f ∘ y.run)).trace = _
          have yc : ContinuousOn (d.f ∘ y.run) I :=
            dfc.comp (N11_3Fin.run_cont y) fun s hs => ycl ⟨s, hs, rfl⟩
          rw [IGBlueprint.Lib.N5_2.trace_ofFun yc, image_comp]
          rfl
        rw [← h1, ymap', tr G₀ G₀c 0 I0 τ τI τI.1]
      have dfq : ∀ s, d.f (q.run s) = G₀ s := by
        intro s
        show dilation (Real.exp (-(J₀.e.sign * t₀))) (d₀.f (q.run s)) = _
        rw [ex₀]
        rfl
      have off : ∀ s ∈ Ioo τ 1, q.run s ∈ half \ y.trace := by
        intro s hs
        have s01 : s ∈ Ioo (0:ℝ) 1 := ⟨(α0.trans ατ).trans hs.1, hs.2⟩
        refine ⟨qhalf s s01, fun h => ?_⟩
        have : G₀ s ∈ G₀ '' Icc 0 τ := by
          rw [← utr, ← dfq]
          exact mem_image_of_mem _ h
        obtain ⟨r, hr, e⟩ := this
        have := G₀inj ⟨hr.1, hr.2.trans τ1.le⟩ (Ioo_subset_Icc_self s01) e
        linarith [hs.1, hr.2]
      have py : pole ∉ y.trace := by
        intro h
        have dp : d.f pole = pole := by
          show dilation (Real.exp (-(J₀.e.sign * t₀))) (d₀.f pole) = pole
          rw [show d₀.f pole = pole from hgo]
          rfl
        have : pole ∈ G₀ '' Icc 0 τ := by
          rw [← utr]
          exact ⟨pole, h, dp⟩
        obtain ⟨r, hr, e⟩ := this
        have := G₀inj ⟨hr.1, hr.2.trans τ1.le⟩ I1 (e.trans G₀1.symm)
        linarith [hr.2]
      obtain ⟨U, hU, hchart⟩ := IGBlueprint.Lib.StrongMarkov.segChart_chord csG t0
      rw [← ye] at hU hchart
      have yc : IsCompact y.trace := isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont y)
      obtain ⟨R, R0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, pt z ∈ y.trace → ‖z‖ ≤ R := by
        have hc : IsCompact ((fun z : ℂ => pt z) ⁻¹' y.trace) := by
          refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' yc ?_
          intro p hp
          have : p ≠ pole := fun h => py (h ▸ hp)
          obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 this
          exact ⟨z, rfl⟩
        obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
        refine ⟨max R 1, lt_max_of_lt_right one_pos, fun z hz => ?_⟩
        have := hR hz
        rw [mem_closedBall_zero_iff] at this
        exact this.trans (le_max_left _ _)
      set V : Set Sph := pt '' {z : ℂ | z ∈ QuantumZipper.H ∧ R < ‖z‖} with hV
      have Vsub : V ⊆ half \ y.trace := by
        rintro _ ⟨z, ⟨hz, hn⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, fun h => absurd (hR z h) (not_le.2 hn)⟩
      set N : Set Sph := ((fun z : ℂ => pt z) '' closedBall 0 R)ᶜ with hN
      have No : IsOpen N := by
        refine (IsCompact.isClosed ?_).isOpen_compl
        exact (isCompact_closedBall _ _).image OnePoint.continuous_coe
      have Np : pole ∈ N := by
        rintro ⟨z, -, hz⟩
        exact OnePoint.coe_ne_infty z hz
      have NV : ∀ p ∈ half, p ∈ N → p ∈ V := by
        rintro _ ⟨z, hz, rfl⟩ hn
        refine ⟨z, ⟨hz, ?_⟩, rfl⟩
        by_contra h
        exact hn ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
      have pU : pole ∈ closure U := by
        have ec : ContinuousOn (IGBlueprint.Lib.StrongMarkov.segChart y) (closure half) := hchart.1.2
        have img : IGBlueprint.Lib.StrongMarkov.segChart y '' half = U := hchart.1.1.2.2.1.image_eq
        have polecl : pole ∈ closure half := by
          have := Gcl I1
          rwa [G1] at this
        have h1 := ec.image_closure ⟨pole, polecl, hchart.2.2⟩
        rwa [img] at h1
      obtain ⟨p, pN, pU'⟩ := mem_closure_iff.1 pU N No Np
      obtain ⟨z0, z0mem, Ue⟩ := hU
      have Usub : U ⊆ half \ y.trace := Ue ▸ connectedComponentIn_subset _ _
      have pV : p ∈ V := NV p (Usub pU').1 pN
      have qc : ContinuousOn q.run I := N11_3Fin.run_cont q
      obtain ⟨s1, s1m, s1N⟩ : ∃ s1 ∈ Ioo τ 1, q.run s1 ∈ N := by
        have h1 : ∀ᶠ s in 𝓝[I] (1:ℝ), q.run s ∈ N := (qc 1 I1) (No.mem_nhds (by rw [q1]; exact Np))
        have h2 : 𝓝[Ioo τ 1] (1:ℝ) ≤ 𝓝[I] 1 :=
          nhdsWithin_mono _ fun s hs => ⟨(α0.trans ατ).le.trans hs.1.le, hs.2.le⟩
        have : (𝓝[Ioo τ 1] (1:ℝ)).NeBot := right_nhdsWithin_Ioo_neBot τ1
        obtain ⟨s, hs⟩ := ((h1.filter_mono h2).and self_mem_nhdsWithin).exists
        exact ⟨s, hs.2, hs.1⟩
      have q1V : q.run s1 ∈ V := NV _ (off s1 s1m).1 s1N
      have pre1 : IsPreconnected (q.run '' Ioo τ 1) :=
        isPreconnected_Ioo.image _ (qc.mono fun s hs => ⟨(α0.trans ατ).le.trans hs.1.le, hs.2.le⟩)
      have un : IsPreconnected (V ∪ q.run '' Ioo τ 1) :=
        IsPreconnected.union (q.run s1) q1V (mem_image_of_mem _ s1m) (far_preconnected_up R0) pre1
      have unsub : V ∪ q.run '' Ioo τ 1 ⊆ half \ y.trace := by
        refine union_subset Vsub ?_
        rintro _ ⟨s, hs, rfl⟩
        exact off s hs
      have inU : V ∪ q.run '' Ioo τ 1 ⊆ U := by
        have h1 := un.subset_connectedComponentIn (Or.inl pV) unsub
        have h2 : connectedComponentIn (half \ y.trace) p = U := by
          rw [Ue]
          exact (connectedComponentIn_eq (Ue ▸ pU')).symm
        rwa [h2] at h1
      have key : ∀ r ∈ Ioo τ b, G r ∈ (xm k J₀ d₀ c D₀ D₁ u).d.region := by
        intro r hr
        have qU : q.run r ∈ U := inU (Or.inr (mem_image_of_mem _ ⟨hr.1, hr.2.trans b1⟩))
        rw [← hchart.1.1.2.2.1.image_eq] at qU
        obtain ⟨w, hw, e⟩ := qU
        refine ⟨w, hw, ?_⟩
        show dilation (Real.exp (-(J₀.e.sign * -t₀))) (d.f (IGBlueprint.Lib.StrongMarkov.segChart y w)) = G r
        rw [ex₀', e, dfq]
        exact dil_exp' _ _
      obtain ⟨φ, -, -, -, φ0, φ1, hsur, hr⟩ :=
        IGBlueprint.Lib.N11_1FinFin.clock_exists (N11_3Fin.seg_cont Gc τI bI)
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨s', hs', rfl⟩ := hsur s (Ioo_subset_Icc_self hs)
      have s0 : 0 < s' := by
        refine lt_of_le_of_ne hs'.1 fun h => ?_
        rw [← h, φ0] at hs
        exact lt_irrefl _ hs.1
      have s1' : s' < 1 := by
        refine lt_of_le_of_ne hs'.2 fun h => ?_
        rw [h, φ1] at hs
        exact lt_irrefl _ hs.2
      have e : (seg G τ b).run (φ s') = G (τ + (b - τ) * s') := hr s' hs'
      rw [e]
      refine key _ ⟨?_, ?_⟩
      · nlinarith [mul_pos (sub_pos.2 τb) s0]
      · nlinarith [mul_pos (sub_pos.2 τb) (sub_pos.2 s1')]
    · rw [eh₁, m₁, (N11_3Fin.seg_ends G₁c τI bI).2]
      show G₁ b ∈ F₁.box.v
      rw [box₁e]
      exact hbv
    · rw [eh₁, m₁, (N11_3Fin.seg_ends G₁c τI bI).2, tr G₁ G₁c τ τI b bI τb.le]
      rintro p ⟨⟨s, hs, rfl⟩, hv⟩
      change G₁ s ∈ F₁.box.v at hv
      rw [box₁e] at hv
      rcases eq_or_lt_of_le hs.2 with h | h
      · rw [h]; rfl
      · exact absurd hv (offb s ⟨τI.1.trans hs.1, hs.2.trans b1.le⟩ h)
    · rw [eh₀, cross, m₀]
      have j : (seg G₀ α τ).join (seg G₀ τ b) = seg G₀ α b := by
        have hx : (τ - α) / (b - α) ∈ I :=
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
        refine N11_3Fin.seg_join G₀c αI bI hx ?_
        have : b - α ≠ 0 := by linarith
        field_simp
        ring
      rw [j]
      have mid := ok₀.central.midArc J₀.i z₀ ⟨ch₀.1, ch₀.2, u₀⟩
      have cp : centralPart (J₀.A.mid J₀.i) J₀.e z₀ = seg G₀ α 1 := by
        show A₀.B.fromV (J₀.e.outward z₀) = _
        rw [out₀, z₀e]
        exact fV₀
      rw [cp] at mid
      obtain ⟨y, yI, yK, yn, ym⟩ := (startIn_seg_up G₀c αI I1).1 mid
      obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = α + (1 - α) * y := ⟨_, rfl⟩
      rw [← hs₀] at yK yn
      have α1 : α < 1 := ατ.trans τ1
      have s0I : s₀ ∈ I := hs₀ ▸ N11_3Fin.mid_mem αI I1 yI
      have αs : α ≤ s₀ := by rw [hs₀]; nlinarith [mul_nonneg (sub_nonneg.2 α1.le) yI.1]
      have sb : s₀ ≤ b := by
        by_contra h
        have h1 := hM₀ _ yK
        rw [tr G₀ G₀c α αI s₀ s0I αs] at h1
        have h2 : G₀ b ∈ J₀.e.near (-(M₀:ℝ)) := h1 ⟨b, ⟨αb.le, (not_le.1 h).le⟩, rfl⟩
        rw [hbot] at h2
        have l : low (- -(M₀:ℝ)) (G₀ b) := h2
        rw [neg_neg] at l
        rcases low_dil (s := t₀) l with h3 | ⟨-, h3⟩
        · exact high_b.1 h3
        · linarith [high_b.2.2]
      have bα : 0 < b - α := by linarith
      have xI' : (s₀ - α) / (b - α) ∈ I :=
        ⟨div_nonneg (by linarith) bα.le, (div_le_one bα).2 (by linarith)⟩
      have xe' : α + (b - α) * ((s₀ - α) / (b - α)) = s₀ := by field_simp; ring
      refine (startIn_seg_up G₀c αI bI).2 ⟨_, xI', by rw [xe']; exact yK, by rw [xe']; exact yn, ?_⟩
      intro r hr
      obtain ⟨p, hp⟩ : ∃ p : ℝ, p = α + (b - α) * r := ⟨_, rfl⟩
      rw [← hp]
      have h1 : s₀ ≤ p := by rw [← xe', hp]; nlinarith [mul_le_mul_of_nonneg_left hr.1 bα.le]
      have h2 : p ≤ b := by rw [hp]; nlinarith [mul_le_mul_of_nonneg_left hr.2 bα.le]
      have a1 : 0 < 1 - α := by linarith
      have e : α + (1 - α) * ((p - α) / (1 - α)) = p := by field_simp; ring
      rw [← e]
      refine ym _ ⟨?_, ?_⟩
      · rw [le_div_iff₀ a1]
        nlinarith
      · rw [div_le_one a1]
        linarith
    · rw [eh₁, m₁, m₁r]
      have mid := ok₁.central.midArc J₁.i z₁ ⟨ch₁.1, ch₁.2, u₁⟩
      have cp : centralPart (J₁.A.mid J₁.i) J₁.e z₁ = seg G₁ b 0 := by
        show A₁.B.fromV (J₁.e.outward z₁) = _
        rw [out₁]
        exact fV₁'
      rw [cp] at mid
      obtain ⟨y, yI, yK, yn, ym⟩ := (startIn_seg_up G₁c bI I0).1 mid
      obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℝ, s₁ = b + (0 - b) * y := ⟨_, rfl⟩
      rw [← hs₁] at yK yn
      have b0 : 0 < b := T0.trans Tb
      have s1I : s₁ ∈ I := hs₁ ▸ N11_3Fin.mid_mem bI I0 yI
      have sb : s₁ ≤ b := by rw [hs₁]; nlinarith [mul_nonneg b0.le yI.1]
      have τs : τ ≤ s₁ := by
        by_contra h
        have h1 := hM₁ _ yK
        rw [N11_3Fin.seg_trace G₁c bI s1I, uIcc_of_ge sb] at h1
        have h2 : G₁ τ ∈ J₁.e.near (-(M₁:ℝ)) := h1 ⟨τ, ⟨(not_le.1 h).le, τb.le⟩, rfl⟩
        rw [htop] at h2
        have τ01 : τ ∈ Ioo (0:ℝ) 1 := ⟨α0.trans ατ, τ1⟩
        have hne0 : G τ ≠ pt 0 := fun h => p0 (h ▸ Gin τ τ01)
        have hne1 : G τ ≠ pole := fun h => pp (h ▸ Gin τ τ01)
        rcases early τ τI le_rfl with h3 | ⟨-, h3⟩
        · exact hne0 h3
        · exact level_near_top_up (s := t₁) (M := (M₁:ℝ)) hne0 hne1 (by linarith) h2
      have bτ : 0 < b - τ := by linarith
      have xI' : (b - s₁) / (b - τ) ∈ I :=
        ⟨div_nonneg (by linarith) bτ.le, (div_le_one bτ).2 (by linarith)⟩
      have xe' : b + (τ - b) * ((b - s₁) / (b - τ)) = s₁ := by field_simp; ring
      refine (startIn_seg_up G₁c bI τI).2 ⟨_, xI', by rw [xe']; exact yK, by rw [xe']; exact yn, ?_⟩
      intro r hr
      obtain ⟨p, hp⟩ : ∃ p : ℝ, p = b + (τ - b) * r := ⟨_, rfl⟩
      rw [← hp]
      have h1 : p ≤ s₁ := by rw [← xe', hp]; nlinarith [mul_le_mul_of_nonneg_left hr.1 bτ.le]
      have h2 : τ ≤ p := by rw [hp]; nlinarith [mul_le_mul_of_nonneg_left hr.2 bτ.le]
      have e : b + (0 - b) * ((b - p) / b) = p := by field_simp; ring
      rw [← e]
      refine ym _ ⟨?_, ?_⟩
      · rw [le_div_iff₀ b0]
        nlinarith
      · rw [div_le_one b0]
        linarith [(α0.trans ατ).trans_le h2]
    · rw [eh₁, m₁, m₁r]
      show (seg G₁ b τ).through F₁.box.w ∈ F₁.K
      have bτ : 0 < b - τ := by linarith
      have xI' : (b - T) / (b - τ) ∈ I :=
        ⟨div_nonneg (by linarith) bτ.le, (div_le_one bτ).2 (by linarith)⟩
      have xe' : b + (τ - b) * ((b - T) / (b - τ)) = T := by field_simp; ring
      have th : (seg G₁ b τ).through F₁.box.w = seg G₁ b T := by
        have h := N11_3Fin.seg_through_eq (A := F₁.box.w) G₁c bI τI (box₁e ▸ (isCompact_line hB₁ 2).isClosed) xI'
          (fun r hr h => by
            have h1 : r * (b - τ) < b - T := (lt_div_iff₀ bτ).1 h
            rw [box₁e]
            refine offT _ (N11_3Fin.mid_mem bI τI hr) ?_
            nlinarith) (by rw [xe', box₁e]; exact hTw)
        rw [xe'] at h
        exact h
      rw [th]
      have h := front₁.2.2.1
      rw [box₁e, tW₁', crW₁'] at h
      exact h
    · rw [eh₀, m₀]
      have c0 := pass₀.2.2.1.2
      rw [fW₀, tr G₀ G₀c τ τI 1 I1 τ1.le] at c0
      show Disjoint (seg G₀ τ b).trace (interior (F₀.box.F '' _))
      rw [box₀e, tr G₀ G₀c τ τI b bI τb.le]
      exact c0.mono (image_mono (Icc_subset_Icc_right b1.le)) interior_subset
    · rw [eh₁, m₁, m₁r]
      have c1 := pass₁.2.2.1.2
      rw [fW₁', N11_3Fin.seg_trace G₁c TI I0, uIcc_of_ge TI.1] at c1
      show Disjoint (F₁.box.fromW (seg G₁ b τ)).trace (F₁.box.F '' _)
      have bτ : 0 < b - τ := by linarith
      have xI' : (b - T) / (b - τ) ∈ I :=
        ⟨div_nonneg (by linarith) bτ.le, (div_le_one bτ).2 (by linarith)⟩
      have xe' : b + (τ - b) * ((b - T) / (b - τ)) = T := by field_simp; ring
      have th : (seg G₁ b τ).through A₁.B.w = seg G₁ b T := by
        have h := N11_3Fin.seg_through_eq (A := A₁.B.w) G₁c bI τI (isCompact_line hB₁ 2).isClosed xI'
          (fun r hr h => by
            have h1 : r * (b - τ) < b - T := (lt_div_iff₀ bτ).1 h
            refine offT _ (N11_3Fin.mid_mem bI τI hr) ?_
            nlinarith) (by rw [xe']; exact hTw)
        rw [xe'] at h
        exact h
      have fw : A₁.B.fromW (seg G₁ b τ) = seg G₁ T τ := by
        show (seg G₁ b τ).after ((seg G₁ b τ).through A₁.B.w) = _
        rw [th]
        have h := N11_3Fin.seg_after G₁c bI τI xI'
        rw [xe'] at h
        exact h
      rw [box₁e, fw, N11_3Fin.seg_trace G₁c TI τI, uIcc_of_ge τT.le]
      exact c1.mono_left (image_mono (Icc_subset_Icc_left τI.1))
  · have hx : (b - τ) / (1 - τ) ∈ I :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have e : τ + (1 - τ) * ((b - τ) / (1 - τ)) = b := by
      have : 1 - τ ≠ 0 := by linarith
      field_simp
      ring
    have h := part_zero_up Gc τI I1 hx
    rwa [e] at h
  · have j : (seg G α τ).join (seg G τ b) = seg G α b := by
      have hx : (τ - α) / (b - α) ∈ I :=
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
      refine N11_3Fin.seg_join Gc αI bI hx ?_
      have : b - α ≠ 0 := by linarith
      field_simp
      ring
    rw [j]
    have cut₀ : x.cutTo .bottom (gates_up J₀ J₁ D₀ D₁ .bottom) = seg G 0 α := by
      set V := gates_up J₀ J₁ D₀ D₁ .bottom with hV
      have Ve : V = dilation (Real.exp (-t₀)) '' A₀.B.v := by
        show dilation (Real.exp (End.bottom.sign * t₀)) '' A₀.B.v = _
        congr 2
        simp [End.sign]
      have Vc : IsClosed V := Ve ▸ isClosed_dil (isCompact_line hB₀ 0) _
      have mem : ∀ p, p ∈ V ↔ dilation (Real.exp t₀) p ∈ A₀.B.v := fun p => Ve ▸ mem_dil_image
      have α1 : 1 - α ∈ I := ⟨by linarith [αI.2], by linarith⟩
      have e1 : 1 + (0 - 1) * (1 - α) = α := by ring
      have th : (seg G 1 0).through V = seg G 1 α := by
        have h := N11_3Fin.seg_through_eq (A := V) Gc I1 I0 Vc α1 (fun r hr h => by
          rw [mem]
          exact offv₀ _ (N11_3Fin.mid_mem I1 I0 hr) (by nlinarith)) (by
          rw [e1, mem]; exact hαv)
        rw [e1] at h
        exact h
      show ((x.rev.after (x.rev.through V))).rev = _
      rw [xG, N11_3Fin.seg_rev Gc I0 I1, th]
      have h := N11_3Fin.seg_after Gc I1 I0 α1
      rw [e1] at h
      rw [h, N11_3Fin.seg_rev Gc αI I0]
    have cut₁ : x.cutTo .top (gates_up J₀ J₁ D₀ D₁ .top) = seg G 1 b := by
      set V := gates_up J₀ J₁ D₀ D₁ .top with hV
      have Ve : V = dilation (Real.exp t₁) '' A₁.B.v := by
        show dilation (Real.exp (End.top.sign * t₁)) '' A₁.B.v = _
        congr 2
        simp [End.sign]
      have Vc : IsClosed V := Ve ▸ isClosed_dil (isCompact_line hB₁ 0) _
      have mem : ∀ p, p ∈ V ↔ dilation (Real.exp (-t₁)) p ∈ A₁.B.v := fun p => by
        rw [Ve]
        have h := mem_dil_image (s := -t₁) (S := A₁.B.v) (p := p)
        rwa [neg_neg] at h
      have e1 : 0 + (1 - 0) * b = b := by ring
      have th : (seg G 0 1).through V = seg G 0 b := by
        have h := N11_3Fin.seg_through_eq (A := V) Gc I0 I1 Vc bI (fun r hr h => by
          rw [mem]
          have e : 0 + (1 - 0) * r = r := by ring
          rw [e]
          exact offb r hr h) (by rw [e1, mem]; exact hbv)
        rw [e1] at h
        exact h
      have xr : x.rev.rev = seg G 0 1 := by
        rw [xG, N11_3Fin.seg_rev Gc I0 I1, N11_3Fin.seg_rev Gc I1 I0]
      show (((x.rev).rev.after ((x.rev).rev.through V))).rev = _
      rw [xr, th]
      have h := N11_3Fin.seg_after Gc I0 I1 bI
      rw [e1] at h
      rw [h, N11_3Fin.seg_rev Gc bI I1]
    show x.between (x.cutTo .bottom (gates_up J₀ J₁ D₀ D₁ .bottom)).finish
      (x.cutTo .top (gates_up J₀ J₁ D₀ D₁ .top)).finish = _
    rw [cut₀, cut₁, (N11_3Fin.seg_ends Gc I0 αI).2, (N11_3Fin.seg_ends Gc I1 bI).2]
    obtain ⟨φ, hmono, hcont, hmaps, φ0, φ1, -, hr⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists Gc
    have xo : x = Curve.ofFun G := by rw [xG, N11_3Fin.seg_all]
    have xs : x.Simple := xm'.2.1
    have run : ∀ s ∈ I, x.run (φ s) = G s := fun s hs => by
      rw [xo]
      exact hr s hs
    have fα : x.firstTime {G α} = φ α := by
      rw [← run α αI]
      exact IGBlueprint.Lib.N15_8Fin.firstTime_run xs (hmaps αI)
    have fb : x.firstTime {G b} = φ b := by
      rw [← run b bI]
      exact IGBlueprint.Lib.N15_8Fin.firstTime_run xs (hmaps bI)
    show x.part (x.firstTime {G α}) (x.firstTime {G b}) = _
    rw [fα, fb, xo]
    exact N11_3Fin.part_seg hmono hcont hmaps hr αI bI

theorem read_up_gen {k : ℝ} (hk : ordinary k) {J₀ J₁ : Junction} (ok₀ : J₀.OK) (ok₁ : J₁.OK)
    (hbot : J₀.e = .bottom) (htop : J₁.e = .top) {d₀ : ChordData} (hd₀ : d₀.good) (hl₀ : d₀.w.legal)
    (hla : d₀.launch = pt 0) (hgo : d₀.goal = pole) :
    ∃ Dmin : ℝ, ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ → ∀ c : Side → Curve,
      (∀ᵐ x ∂d₀.law k, x ∈ testE_up J₀ J₁ D₀ D₁ → x.openTrace ⊆ d₀.region) →
      ReadUpR k J₀ J₁ d₀ c D₀ D₁ (d₀.law k) (testE_up J₀ J₁ D₀ D₁)
        (fun x => x.betweenCuts (gates_up J₀ J₁ D₀ D₁)) := by
  obtain ⟨Dmin, h⟩ := read_up_full hk ok₀ ok₁ hbot htop hd₀ hl₀ hla hgo
  exact ⟨Dmin, fun D₀ D₁ h0 h1 c hop => (h D₀ D₁ h0 h1 c hop).toR⟩

/-- `ReadUp` for the base chord of the protected word: its region is the half plane, so nothing is left to
assume on the chords. -/
theorem read_up_base {k : ℝ} (hk : ordinary k) {J₀ J₁ : Junction} (ok₀ : J₀.OK) (ok₁ : J₁.OK)
    (hbot : J₀.e = .bottom) (htop : J₁.e = .top) (p : Profile) (hg : (base k p).good)
    (hl : (p.protectedWord k).legal) :
    ∃ Dmin : ℝ, ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ → ∀ c : Side → Curve,
      ReadUpR k J₀ J₁ (base k p) c D₀ D₁ (p.reference k) (testE_up J₀ J₁ D₀ D₁)
        (fun x => x.betweenCuts (gates_up J₀ J₁ D₀ D₁)) := by
  obtain ⟨Dmin, h⟩ := read_up_gen hk ok₀ ok₁ hbot htop hg hl rfl rfl
  refine ⟨Dmin, fun D₀ D₁ h0 h1 c => ?_⟩
  rw [← base_law k p]
  refine h D₀ D₁ h0 h1 c (Eventually.of_forall fun x hx => ?_)
  show x.openTrace ⊆ id '' half
  rw [image_id]
  exact hx.1.2.2

/-- `ReadUp` for the redrawn chord between usable shields, in the words of `RedrawPieces`. -/
theorem read_up_redraw {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) {J₀ J₁ : Junction}
    (ok₀ : J₀.OK) (ok₁ : J₁.OK) (hbot : J₀.e = .bottom) (htop : J₁.e = .top) {S : Shields} (hS : usable S) :
    ∃ Dmin : ℝ, ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ → ∀ (A : Scheme) (C : Copy A) (L D : ℝ) (out : Bool),
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ → ∀ c : Side → Curve,
      (∀ᵐ x ∂p.redraw k S, x ∈ C.mTest L D out false → x.openTrace ⊆ (redrawData k p S).region) →
      ReadUpR k J₀ J₁ (redrawData k p S) c D₀ D₁ (p.redraw k S) (C.mTest L D out false)
        (C.middle L D out) := by
  obtain ⟨hg, hl, hla, hgo⟩ := redraw_good hk hp hS
  obtain ⟨Dmin, h⟩ := read_up_gen hk ok₀ ok₁ hbot htop hg hl hla hgo
  refine ⟨Dmin, fun D₀ D₁ h0 h1 A C L D out l0 l1 e0 e1 c hop => ?_⟩
  have hE : C.mTest L D out false = testE_up J₀ J₁ D₀ D₁ := by
    ext x
    constructor
    · rintro ⟨m, f⟩
      refine ⟨m, ?_, ?_⟩
      · rw [hbot, ← l0, ← e0]; exact f .bottom
      · rw [htop, ← l1, ← e1]; exact f .top
    · rintro ⟨m, f0, f1⟩
      refine ⟨m, fun e => ?_⟩
      cases e
      · rw [hbot, ← l0, ← e0] at f0; exact f0
      · rw [htop, ← l1, ← e1] at f1; exact f1
  have hR : C.middle L D out = fun x => x.betweenCuts (gates_up J₀ J₁ D₀ D₁) := by
    have : C.mCut L D out = gates_up J₀ J₁ D₀ D₁ := by
      funext e
      cases e
      · show (C.label out .bottom).gate .bottom (C.height L D out .bottom) = _
        rw [l0, e0]; rfl
      · show (C.label out .top).gate .top (C.height L D out .top) = _
        rw [l1, e1]; rfl
    funext x
    show x.betweenCuts (C.mCut L D out) = _
    rw [this]
  rw [hE, hR, ← redrawData_law]
  rw [hE, ← redrawData_law] at hop
  exact h D₀ D₁ h0 h1 c hop

end

end IGBlueprint.R11w.Redrawn

#print axioms IGBlueprint.R11w.Redrawn.read_up_gen
#print axioms IGBlueprint.R11w.Redrawn.read_up_base
#print axioms IGBlueprint.R11w.Redrawn.read_up_redraw
