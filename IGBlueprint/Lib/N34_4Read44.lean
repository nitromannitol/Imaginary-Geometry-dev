import IGBlueprint.Lib.N34_4ContDefs
import IGBlueprint.Lib.N34_4Read44Arg
import IGBlueprint.Lib.N34_4RecordOfCap
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N8_2ArcCompose

/-!
# Node 34.4: the visible slot read is a measurable partial function

For a fixed code the relation `vrel44` is the graph of a measurable partial function. The witnesses
(the chart on the half disk of radius four and the three times) form a Borel set over the data, and
they are determined by the data, so the projection to the data is a measurable embedding.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4 IGBlueprint.N27_4CapBoundary

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N24_5.sph_borel'

/-! ### The witnesses -/

/-- The chart read on the closed half disk of radius four, extended by zero. -/
def gext44 (g : C(closedHalf 4, ℂ)) (z : ℂ) : ℂ := if h : z ∈ closedHalf 4 then g ⟨z, h⟩ else 0

/-- The radial retraction onto a closed disk. -/
def proj44 (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) : closedBall c r :=
  ⟨c + ((r / max r ‖z - c‖ : ℝ) : ℂ) * (z - c), by
    have hm : 0 < max r ‖z - c‖ := hr.trans_le (le_max_left _ _)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hr.le hm.le), div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le⟩

theorem continuous_proj44 (c : ℂ) {r : ℝ} (hr : 0 < r) : Continuous (proj44 c hr) := by
  refine Continuous.subtype_mk (continuous_const.add ((Complex.continuous_ofReal.comp
    (continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
      fun z => (hr.trans_le (le_max_left _ _)).ne')).mul
        (continuous_id.sub continuous_const))) _

theorem proj44_of_mem {c : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ closedBall c r) :
    (proj44 c hr z : ℂ) = z := by
  rw [mem_closedBall, dist_eq_norm] at hz
  show c + ((r / max r ‖z - c‖ : ℝ) : ℂ) * (z - c) = z
  rw [max_eq_left hz, div_self hr.ne', Complex.ofReal_one, one_mul, add_sub_cancel]

/-- The visible coordinate, extended continuously to the plane. -/
def phi44 {c : ℂ} {r : ℝ} (hr : 0 < r) (φ : C(closedBall c r, ℂ)) (z : ℂ) : ℂ :=
  φ (proj44 c hr z)

theorem continuous_phi44 {c : ℂ} {r : ℝ} (hr : 0 < r) (φ : C(closedBall c r, ℂ)) :
    Continuous (phi44 hr φ) :=
  φ.continuous.comp (continuous_proj44 c hr)

theorem phi44_eq {c : ℂ} {r : ℝ} (hr : 0 < r) (φ : C(closedBall c r, ℂ)) {z : ℂ}
    (hz : z ∈ closedBall c r) : phi44 hr φ z = ext44 (closedBall c r) φ z := by
  unfold phi44 ext44
  rw [dif_pos hz]
  exact congrArg φ (Subtype.ext (proj44_of_mem hr hz))

theorem continuousOn_gext44 (g : C(closedHalf 4, ℂ)) : ContinuousOn (gext44 g) (closedHalf 4) := by
  rw [continuousOn_iff_continuous_restrict]
  refine g.continuous.congr fun z => ?_
  show g z = gext44 g z
  unfold gext44
  rw [dif_pos z.2]

/-- The part of the unit circle in the closed half disk of radius one. -/
def arc44 : Set ℂ := closedHalf 1 ∩ sphere 0 1

theorem isCompact_arc44 : IsCompact arc44 := (isCompact_closedHalf 1).inter_right isClosed_sphere

theorem arc44_nonempty : arc44.Nonempty :=
  ⟨Complex.I, ⟨by simp, by simp⟩, by simp⟩

/-- The real segment of one side of the chart. -/
def side44 (s : Side) (ρ : ℝ) : Set ℂ := Complex.ofReal '' (s.ray ∩ Icc (-ρ) ρ)

theorem side44_subset (s : Side) {ρ R : ℝ} (h : ρ ≤ R) : side44 s ρ ⊆ closedHalf R := by
  rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
  exact real_mem_closedHalf44 ((abs_le.2 hx).trans h)

theorem side44_ne_zero {s : Side} {ρ : ℝ} {x : ℂ} (hx : x ∈ side44 s ρ) : x ≠ 0 := by
  obtain ⟨t, ⟨ht, -⟩, rfl⟩ := hx
  intro h
  rw [Complex.ofReal_eq_zero] at h
  change 0 < s.sign * t at ht
  rw [h, mul_zero] at ht
  exact lt_irrefl _ ht

theorem zero_mem_closedHalf44 {s : ℝ} (hs : 0 ≤ s) : (0 : ℂ) ∈ closedHalf s := ⟨by simp, by simpa⟩

theorem closedHalf_mono44 {s t : ℝ} (h : s ≤ t) : closedHalf s ⊆ closedHalf t :=
  fun _ hz => ⟨hz.1, hz.2.trans h⟩

theorem halfDisk_sub44 (s : ℝ) : halfDisk s ⊆ closedHalf s :=
  fun _ hz => ⟨le_of_lt hz.1, (mem_ball_zero_iff.1 hz.2).le⟩

/-- The data of a slot read: the coordinate and the two visible curves. -/
abbrev Data44 (cM : ℂ) (rM : ℝ) := C(closedBall cM rM, ℂ) × Curve × Curve

/-- The witnesses: the chart and the three times. -/
abbrev Wit44 := C(closedHalf 4, ℂ) × ℝ × ℝ × ℝ

/-- The clauses of `vrel44` as conditions on the data and the witnesses. -/
structure Slot44 (F : Policy44) (e : Side) (i : ℕ) (uq q : ℝ) {cM : ℂ} {rM : ℝ} (hr : 0 < rM)
    (cP : ℂ) (rP : ℝ) (x : Data44 cM rM) (g : C(closedHalf 4, ℂ)) (old inc fin : ℝ) : Prop where
  ta : x.2.1 ∈ tameSet44
  tb : x.2.2 ∈ tameSet44
  num : 0 < old ∧ old ≤ uq ∧ old < 1 ∧ q < inc ∧ 0 < inc ∧ inc < fin ∧ fin < 1
  injM : InjOn (phi44 hr x.1) (closedBall cM rM)
  difM : DifferentiableOn ℂ (phi44 hr x.1) (ball cM rM)
  sub : closedBall cP rP ⊆ phi44 hr x.1 '' ball cM rM
  mapM : MapsTo (gext44 g) (closedHalf 4) (ball cM rM)
  mapP : MapsTo (phi44 hr x.1 ∘ gext44 g) (closedHalf 4) (ball cP rP)
  inj : InjOn (gext44 g) (closedHalf 4)
  dif : DifferentiableOn ℂ (gext44 g) (halfDisk 4)
  base_a : gext44 g 0 = pos44 x.2.1 old
  base_b : gext44 g 0 = pos44 x.2.2 inc
  first : ∀ s ∈ Ico q inc, pos44 x.2.2 s ∉ pos44 x.2.1 '' Icc 0 uq
  front : ∀ y ∈ side44 e.opp 4, gext44 g y ∈ pos44 x.2.1 '' Icc old uq
  back : ∀ y ∈ side44 e 4, gext44 g y ∈ pos44 x.2.2 '' Icc 0 inc
  off : Disjoint (gext44 g '' halfDisk 4) (pos44 x.2.1 '' Icc 0 1 ∪ pos44 x.2.2 '' Icc 0 inc)
  code : EqOn (phi44 hr x.1 ∘ gext44 g)
    (F i (phi44 hr x.1 '' (closedBall cM rM ∩
        (pos44 x.2.1 '' Icc 0 uq ∪ pos44 x.2.2 '' Icc 0 inc)) ∩ closedBall cP rP)
      (phi44 hr x.1 (pos44 x.2.2 inc))) (halfDisk 4)
  up : MapsTo (gext44 g) (closedHalf 2) IGBlueprint.H
  ahead : ∃ u : ℚ, old < u ∧ (u : ℝ) < 1 ∧
    ∀ y ∈ side44 e.opp 2, gext44 g y ∈ pos44 x.2.1 '' Icc old u
  exit : ∀ t ∈ Ico inc fin,
    pos44 x.2.2 t ∈ gext44 g '' closedHalf 1 ∧ pos44 x.2.2 t ∉ gext44 g '' arc44
  last : pos44 x.2.2 fin ∈ gext44 g '' arc44

/-! ### The outputs -/

/-- The segment of the slot read from the witnesses. -/
def segOut44 (g : C(closedHalf 4, ℂ)) (c : Curve) (inc fin : ℝ) : Curve :=
  haveI : Nonempty (closedHalf 1) := ⟨⟨0, zero_mem_closedHalf44 zero_le_one⟩⟩
  decodeCurve fun n => pt (chartInv44 (closedHalf 1) (TopologicalSpace.denseSeq (closedHalf 1))
    (gext44 g) (pos44 c (inc + (decodeTime n : ℝ) * (fin - inc))))

/-- The argument of the chart read from the witnesses. -/
def argOut44 (k : ℝ) (e : Side) (g : C(closedHalf 4, ℂ)) (c : Curve) (inc : ℝ) (z : ℂ) : ℝ :=
  -chi k * argForm44 e (gext44 g) c inc z

/-- The field of the slot read from the witnesses. -/
def fldOut44 (k β : ℝ) (e : Side) {W : Window} (g : C(closedHalf 4, ℂ)) (c : Curve) (inc : ℝ)
    (w : Fld W) : Fld (hCap 2) :=
  pullAdd (hCap 2) (gext44 g) (argOut44 k e g c inc) (shift w (β * chi k))

theorem segment_eq44 (V : Sector) (b : Passage) (R : RecordCap) (hR : R.chart = V) (hr : V.r = 2)
    (g : C(closedHalf 4, ℂ)) (c : Curve) (hb : b.pos = pos44 c) (hc : Fin44 c)
    (hi1 : R.incoming < R.finish) (hi2 : R.finish < 1)
    (hf : EqOn V.f (gext44 g) (closedHalf 2)) (hinj : InjOn (gext44 g) (closedHalf 4))
    (hmem : ∀ t ∈ Icc R.incoming R.finish, pos44 c t ∈ gext44 g '' closedHalf 1) :
    R.segment b = segOut44 g c R.incoming R.finish := by
  set inc := R.incoming with hinc
  set fin := R.finish with hfin
  have h12 : closedHalf 1 ⊆ closedHalf 2 := closedHalf_mono44 (by norm_num)
  have h14 : closedHalf 1 ⊆ closedHalf 4 := closedHalf_mono44 (by norm_num)
  have h24 : closedHalf 2 ⊆ closedHalf 4 := closedHalf_mono44 (by norm_num)
  haveI : CompactSpace (closedHalf 1) := isCompact_iff_compactSpace.1 (isCompact_closedHalf 1)
  haveI : Nonempty (closedHalf 1) := ⟨⟨0, zero_mem_closedHalf44 zero_le_one⟩⟩
  have hcont : ContinuousOn (gext44 g) (closedHalf 1) := (continuousOn_gext44 g).mono h14
  have hemb : IsClosedEmbedding ((closedHalf 1).restrict (gext44 g)) :=
    hcont.restrict.isClosedEmbedding (hinj.mono h14).injective
  have hτ : ∀ u : unitInterval, inc + (u : ℝ) * (fin - inc) ∈ Icc inc fin := by
    intro u
    have h0 := u.2.1
    have h1 := u.2.2
    have hd : 0 ≤ fin - inc := by linarith
    have h2 : (u : ℝ) * (fin - inc) ≤ 1 * (fin - inc) := mul_le_mul_of_nonneg_right h1 hd
    exact ⟨by nlinarith, by linarith⟩
  have h0 : ∀ u : unitInterval, ∃ w : closedHalf 1,
      (closedHalf 1).restrict (gext44 g) w = pos44 c (inc + (u : ℝ) * (fin - inc)) := fun u => by
    obtain ⟨w, hw, e⟩ := hmem _ (hτ u)
    exact ⟨⟨w, hw⟩, e⟩
  choose w hw using h0
  have hbc : Continuous fun u : unitInterval => pos44 c (inc + (u : ℝ) * (fin - inc)) := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    have h1 : ContinuousAt (pos44 c) (inc + (u : ℝ) * (fin - inc)) :=
      continuousAt_pos44 (hc.ne ((hτ u).2.trans_lt hi2))
    exact h1.comp (f := fun u : unitInterval => inc + (u : ℝ) * (fin - inc))
      (by fun_prop : Continuous fun u : unitInterval => inc + (u : ℝ) * (fin - inc)).continuousAt
  have hwc : Continuous w := by
    refine hemb.isInducing.continuous_iff.2 ?_
    have he : (closedHalf 1).restrict (gext44 g) ∘ w
        = fun u : unitInterval => pos44 c (inc + (u : ℝ) * (fin - inc)) := funext hw
    rw [he]
    exact hbc
  have hpt : Continuous pt := OnePoint.continuous_coe
  let ρ : RawCurve := ⟨fun u => pt (w u), hpt.comp (continuous_subtype_val.comp hwc)⟩
  have hinv : ∀ u : unitInterval,
      V.inv (b.pos (inc + (u : ℝ) * (fin - inc))) = (w u : ℂ) := by
    intro u
    have hwu : V.f (w u) = b.pos (inc + (u : ℝ) * (fin - inc)) := by
      rw [hb, hf (h12 (w u).2)]
      exact hw u
    have hmemw : (w u : ℂ) ∈ closure (halfDisk V.r) := by
      rw [hr, closure_halfDisk_eq two_pos]
      exact h12 (w u).2
    have hsp : V.inv (b.pos (inc + (u : ℝ) * (fin - inc))) ∈ closure (halfDisk V.r) ∧
        V.f (V.inv (b.pos (inc + (u : ℝ) * (fin - inc))))
          = b.pos (inc + (u : ℝ) * (fin - inc)) :=
      Classical.epsilon_spec (p := fun z => z ∈ closure (halfDisk V.r) ∧
        V.f z = b.pos (inc + (u : ℝ) * (fin - inc))) ⟨_, hmemw, hwu⟩
    obtain ⟨h1, h2⟩ := hsp
    rw [hr, closure_halfDisk_eq two_pos] at h1
    refine hinj (h24 h1) (h14 (w u).2) ?_
    rw [← hf h1, h2, ← hwu, hf (h12 (w u).2)]
  have hseg : R.segment b = Curve.ofRaw ρ := by
    show Curve.ofFun (fun t => pt (R.chart.inv (b.pos (inc + t * (fin - inc))))) = Curve.ofRaw ρ
    rw [hR]
    unfold Curve.ofFun
    congr 1
    have hex : ∃ p : RawCurve, ∀ u : unitInterval,
        p u = pt (V.inv (b.pos (inc + (u : ℝ) * (fin - inc)))) :=
      ⟨ρ, fun u => by rw [hinv u]; rfl⟩
    refine ContinuousMap.ext fun u => ?_
    rw [Classical.epsilon_spec hex u, hinv u]
    rfl
  rw [hseg, ← decodeCurve_eq ρ]
  unfold segOut44
  congr 1
  funext n
  show pt (w (decodeTime n)) = _
  have h1 := chartInv44_apply (M := closedHalf 1)
    (TopologicalSpace.denseRange_denseSeq (closedHalf 1)) hcont (hinj.mono h14)
    (w (decodeTime n)).2
  have h2 : gext44 g (w (decodeTime n))
      = pos44 c (inc + (decodeTime n : ℝ) * (fin - inc)) := hw (decodeTime n)
  rw [h2] at h1
  rw [h1]

/-! ### The witnesses give the slot, and conversely -/

theorem vrel_of_slot44 {F : Policy44} {e : Side} {i : ℕ} {uq q k α β : ℝ} {cM : ℂ} {rM : ℝ}
    {hr : 0 < rM} {cP : ℂ} {rP : ℝ} (hrP : 0 < rP) {W : Window}
    (hMW : closedBall cM rM ⊆ points W) {x : Data44 cM rM} {g : C(closedHalf 4, ℂ)}
    {old inc fin : ℝ} (h : Slot44 F e i uq q hr cP rP x g old inc fin) :
    (∃ a' : ℂ → ℝ, ContinuousOn a' (halfDisk 2) ∧
      EqOn (argForm44 e (gext44 g) x.2.2 inc) a' (halfDisk 2)) ∧
    ∀ w : Fld W, vrel44 F (ext44 (closedBall cM rM) x.1) e k β W (closedBall cM rM)
      (closedBall cP rP) i uq q (IGBlueprint.boundaryPassage k α x.2.1)
      (IGBlueprint.boundaryPassage k β x.2.2) w
      (segOut44 g x.2.2 inc fin, fldOut44 k β e g x.2.2 inc w) := by
  set f := gext44 g with hfdef
  obtain ⟨hold, holduq, hold1, hqinc, hinc0, hincfin, hfin1⟩ := h.num
  have hinc1 : inc < 1 := hincfin.trans hfin1
  obtain ⟨hfa, hia, hma, him0a⟩ := h.ta
  obtain ⟨hfb, hib, hmb, him0b⟩ := h.tb
  set A := pos44 x.2.1 with hA
  set B := pos44 x.2.2 with hB
  have h24 : closedHalf 2 ⊆ closedHalf 4 := closedHalf_mono44 (by norm_num)
  have h12 : closedHalf 1 ⊆ closedHalf 2 := closedHalf_mono44 (by norm_num)
  have h24' : halfDisk 2 ⊆ halfDisk 4 :=
    inter_subset_inter_right _ (ball_subset_ball (by norm_num))
  have hcl2 : closure (halfDisk 2) = closedHalf 2 := closure_halfDisk_eq two_pos
  have hcl4 : closure (halfDisk 4) = closedHalf 4 := closure_halfDisk_eq (by norm_num)
  have hfc4 : ContinuousOn f (closedHalf 4) := continuousOn_gext44 g
  have hfc : ContinuousOn f (closedHalf 2) := hfc4.mono h24
  have hfi : InjOn f (closedHalf 2) := h.inj.mono h24
  have hfd : DifferentiableOn ℂ f (halfDisk 2) := h.dif.mono h24'
  -- the argument of the derivative
  have hop : IsOpen (halfDisk 4) := N26_2.isOpen_halfDisk 4
  have hsub4 : halfDisk 4 ⊆ closedHalf 4 := halfDisk_sub44 4
  have hqc : ContinuousOn (deriv f) (halfDisk 2) := (h.dif.deriv hop).continuousOn.mono h24'
  have hne : ∀ z ∈ halfDisk 2, deriv f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn hop h.dif (h.inj.mono hsub4) (h24' hz)
  have hI : Complex.I ∈ halfDisk 2 :=
    ⟨show 0 < Complex.I.im by norm_num, mem_ball_zero_iff.2 (by norm_num)⟩
  have hconv : Convex ℝ (halfDisk 2) := (convex_halfSpace_im_gt 0).inter (convex_ball 0 2)
  have hθ : ArgOf (deriv f Complex.I).arg (deriv f Complex.I) :=
    ⟨hne _ hI, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  obtain ⟨α₀, hα, hαa, -⟩ :=
    IGBlueprint.N27_4LandingAngle.exists_lift (hconv.starConvex hI) hI hqc hne hθ
  have hlift : Lift (halfDisk 2) f α₀ := ⟨hα, hαa⟩
  obtain ⟨L, hL, hLt⟩ := exists_pairLift_matching_arg (f := f) (α := α₀)
    (hcl2 ▸ hfc) (hcl2 ▸ hfi) hfd hlift
  -- the two banks
  have hAc : ∀ u : ℝ, u < 1 → ContinuousOn A (Icc 0 u) := fun u hu =>
    (continuousOn_pos44 hfa).mono fun t ht => ht.2.trans_lt hu
  have hAi : ∀ u : ℝ, u < 1 → InjOn A (Icc 0 u) := fun u hu =>
    hia.mono (show Icc 0 u ⊆ Ico 0 1 from fun t ht => ⟨ht.1, ht.2.trans_lt hu⟩)
  have hBc : ContinuousOn B (Icc 0 inc) :=
    (continuousOn_pos44 hfb).mono fun t ht => ht.2.trans_lt hinc1
  have hBi : InjOn B (Icc 0 inc) :=
    hib.mono (show Icc 0 inc ⊆ Ico 0 1 from fun t ht => ⟨ht.1, ht.2.trans_lt hinc1⟩)
  have hzero : f 0 = A old := h.base_a
  have hzero' : f 0 = B inc := h.base_b
  obtain ⟨u, hu1, hu2, hufront⟩ := h.ahead
  -- rays of the receiver
  have htx : Tendsto A (𝓝[>] old) (𝓝 (f 0)) := by
    rw [hzero]
    exact (continuousAt_pos44 (hfa.ne hold1)).tendsto.mono_left nhdsWithin_le_nhds
  have hmx : ∀ᶠ t in 𝓝[>] old, ∃ y ∈ e.opp.ray ∩ Icc (-2 : ℝ) 2, f y = A t := by
    have hold_u : old ∈ Icc (0 : ℝ) u := ⟨hold.le, hu1.le⟩
    have hsubu : ∀ r ∈ Ioc (0 : ℝ) 1,
        f ((e.opp.sign * (2 * r) : ℝ) : ℂ) ∈ A '' Icc 0 u := by
      intro r hr'
      have hmem : ((e.opp.sign * (2 * r) : ℝ) : ℂ) ∈ side44 e.opp 2 := by
        refine mem_image_of_mem _ ⟨sign_mem_ray44 _ (by linarith [hr'.1]), abs_le.1 ?_⟩
        rw [abs_sign_mul44 _ (by linarith [hr'.1])]
        linarith [hr'.2]
      exact image_mono (Icc_subset_Icc_left hold.le) (hufront _ hmem)
    obtain ⟨t1, ht1, hne1, hhit⟩ := ray_hits44 hfc hfi e.opp (hAc u hu2) (hAi u hu2) hold_u
      hzero hsubu
    have hlt : old < t1 := by
      obtain ⟨y, hy, hyt⟩ := hhit t1 right_mem_uIcc hne1
      have hy' : (y : ℂ) ∈ side44 e.opp 2 := mem_image_of_mem _ hy
      obtain ⟨s, hs, hse⟩ := hufront _ hy'
      have h1 : s = t1 := hAi u hu2 ⟨hold.le.trans hs.1, hs.2⟩ ht1 (hse.trans hyt)
      exact lt_of_le_of_ne (h1 ▸ hs.1) hne1.symm
    filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
    refine hhit t ?_ ht.1.ne'
    rw [uIcc_of_le hlt.le]
    exact ⟨ht.1.le, ht.2.le⟩
  have hty : Tendsto B (𝓝[<] inc) (𝓝 (f 0)) := by
    rw [hzero']
    exact (continuousAt_pos44 (hfb.ne hinc1)).tendsto.mono_left nhdsWithin_le_nhds
  have hback2 : ∀ r ∈ Ioc (0 : ℝ) 1, f ((e.sign * (2 * r) : ℝ) : ℂ) ∈ B '' Icc 0 inc := by
    intro r hr'
    refine h.back _ (mem_image_of_mem _ ⟨sign_mem_ray44 _ (by linarith [hr'.1]), abs_le.1 ?_⟩)
    rw [abs_sign_mul44 _ (by linarith [hr'.1])]
    linarith [hr'.2]
  have hmy : ∀ᶠ t in 𝓝[<] inc, ∃ y ∈ e.ray ∩ Icc (-2 : ℝ) 2, f y = B t := by
    have hinc_mem : inc ∈ Icc (0 : ℝ) inc := ⟨hinc0.le, le_rfl⟩
    obtain ⟨t1, ht1, hne1, hhit⟩ := ray_hits44 hfc hfi e hBc hBi hinc_mem hzero' hback2
    have hlt : t1 < inc := lt_of_le_of_ne ht1.2 hne1
    filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
    refine hhit t ?_ ht.2.ne
    rw [uIcc_of_ge hlt.le]
    exact ⟨ht.1.le, ht.2.le⟩
  have hfc' : ContinuousOn f (closure (halfDisk 4)) := hcl4 ▸ hfc4
  have hfi' : InjOn f (closure (halfDisk 4)) := hcl4 ▸ h.inj
  obtain ⟨xr, hx0, hx⟩ := ray_param44 hfc' hfi' htx hmx
  obtain ⟨y, hy0, hy⟩ := ray_param44 hfc' hfi' hty hmy
  -- calibration of the turn
  set a := IGBlueprint.boundaryPassage k α x.2.1 with haP
  set b := IGBlueprint.boundaryPassage k β x.2.2 with hbP
  have hapos : a.pos = A := rfl
  have hbpos : b.pos = B := rfl
  let V₀ : Sector := ⟨2, f, L⟩
  have hreal : V₀.realizes e a b old inc xr y :=
    ⟨two_pos, hcl2.symm ▸ hfc, hcl2.symm ▸ hfi, hfd, hL, hzero, hzero', hx0, hy0, hx, hy⟩
  have hrun : InjOn x.2.2.run (Ico 0 1) := fun s hs t ht hst => hib hs ht (congrArg value hst)
  have hloc : b.localArc inc :=
    (boundaryPassage_spec (k := k) (θ := β) hfb hrun him0b
      (fun t ht => le_of_lt (hmb ht))).2.2 inc ⟨hinc0, hinc1⟩
  obtain ⟨n, hn⟩ := exists_calibrated_shift hloc hreal
  set V : Sector := shiftSector V₀ n with hV
  set α' : ℂ → ℝ := fun z => α₀ z + (n : ℝ) * fullTurn with hα'
  have hW : V₀.withLift α₀ := ⟨hlift, hLt⟩
  have hW' : V.withLift α' := withLift_shiftSector hW n
  have hPL : PairLift (closure (halfDisk 2)) f V.turn := pairLift_shiftSector hL n
  have hVf : V.f = f := rfl
  have hVr : V.r = 2 := rfl
  have hray : ∀ r ∈ Ioc (0 : ℝ) 1, V.f ((e.sign * r : ℝ) : ℂ) ∈ B '' Ico 0 inc := by
    intro r hr'
    have hmem : ((e.sign * r : ℝ) : ℂ) ∈ side44 e 4 := by
      refine mem_image_of_mem _ ⟨sign_mem_ray44 _ hr'.1, abs_le.1 ?_⟩
      rw [abs_sign_mul44 _ hr'.1.le]
      linarith [hr'.2]
    obtain ⟨s, hs, hse⟩ := h.back _ hmem
    refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun hsi => ?_⟩, hse⟩
    refine side44_ne_zero hmem (h.inj (side44_subset e le_rfl hmem)
      (zero_mem_closedHalf44 (by norm_num)) ?_)
    exact hse.symm.trans ((congrArg B hsi).trans hzero'.symm)
  have harg : ∀ z ∈ halfDisk 2, α' z = argForm44 e f x.2.2 inc z :=
    argForm44_eq (k := k) (θ := β) h.tb e V α' hVr hfc hfi hfd (hcl2 ▸ hPL) hW' hzero'
      ⟨hinc0, hinc1⟩ hy0 hy hn hray
  refine ⟨⟨α', hW'.1.1, fun z hz => (harg z hz).symm⟩, fun w => ?_⟩
  -- the record
  set R : RecordCap := ⟨V, α', old, inc, fin⟩ with hR
  have hgate : ∀ {c : Passage}, ContinuousOn c.pos (Ico 0 1) → InjOn c.pos (Ico 0 1) →
      MapsTo c.pos (Ioo 0 1) IGBlueprint.H → ∀ s, 0 < s → s < 1 → c.gateArc s := by
    intro c _ hci hcm s hs0 hs1
    have h1 : Icc 0 s ⊆ Ico 0 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hs1⟩
    exact ⟨hs0, hs1, hci.mono h1, fun t ht => hcm ⟨ht.1, ht.2.trans_lt hs1⟩⟩
  have hga : ∀ s, 0 < s → s < 1 → a.gateArc s :=
    hgate ((continuousOn_pos44 hfa).mono fun t ht => ht.2) hia hma
  have hgb : ∀ s, 0 < s → s < 1 → b.gateArc s :=
    hgate ((continuousOn_pos44 hfb).mono fun t ht => ht.2) hib hmb
  have hu0 : (0 : ℝ) < u := hold.trans hu1
  have hexit : ∀ t ∈ Ico inc fin, B t ∈ f '' (closure IGBlueprint.H ∩ ball 0 1) := by
    intro t ht
    obtain ⟨⟨z, hz, hzt⟩, hnot⟩ := h.exit t ht
    refine ⟨z, ⟨?_, ?_⟩, hzt⟩
    · rw [show IGBlueprint.H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
      exact hz.1
    · rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne hz.2 fun h1 => hnot ⟨z, ⟨hz, ?_⟩, hzt⟩
      rwa [mem_sphere_zero_iff_norm]
  have hlast : B fin ∈ f '' (closure IGBlueprint.H ∩ circle) := by
    obtain ⟨z, hz, hzt⟩ := h.last
    refine ⟨z, ⟨?_, hz.2⟩, hzt⟩
    rw [show IGBlueprint.H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
    exact hz.1.1
  have hvalid : R.valid e a b := by
    refine ⟨rfl, hW', hga old hold hold1, hgb fin (hinc0.trans hincfin) hfin1,
      ⟨hinc0, hincfin⟩, ⟨xr, y, ?_, hn⟩, hcl2.symm ▸ h.up, ⟨u, hu1, hga u hu0 hu2, ?_, ?_⟩,
      ?_, hexit, hlast⟩
    · exact ⟨two_pos, hcl2.symm ▸ hfc, hcl2.symm ▸ hfi, hfd, hPL, hzero, hzero', hx0, hy0,
        hx, hy⟩
    · refine h.off.mono (image_mono h24') (union_subset_union_left _ ?_)
      exact image_mono (Icc_subset_Icc_right hu2.le)
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨s, hs, hse⟩ := hufront z hz
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun hso => ?_, hs.2⟩, hse⟩
      refine side44_ne_zero hz (h.inj (side44_subset e.opp (by norm_num) hz)
        (zero_mem_closedHalf44 (by norm_num)) ?_)
      rw [← hfdef]
      exact hse.symm.trans (by rw [← hso, hzero])
    · rintro _ ⟨z, hz, rfl⟩
      have hz4 : z ∈ side44 e 4 := by
        obtain ⟨s, hs, rfl⟩ := hz
        exact ⟨s, ⟨hs.1, Icc_subset_Icc (by norm_num) (by norm_num) hs.2⟩, rfl⟩
      obtain ⟨s, hs, hse⟩ := h.back z hz4
      refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun hsi => ?_⟩, hse⟩
      refine side44_ne_zero hz4 (h.inj (side44_subset e le_rfl hz4)
        (zero_mem_closedHalf44 (by norm_num)) ?_)
      rw [← hfdef]
      exact hse.symm.trans (by rw [hsi, hzero'])
  -- the outputs
  have hmemB : ∀ t ∈ Icc inc fin, B t ∈ f '' closedHalf 1 := by
    intro t ht
    rcases ht.2.lt_or_eq with h1 | h1
    · exact (h.exit t ⟨ht.1, h1⟩).1
    · rw [h1]
      exact image_mono inter_subset_left h.last
  have hseg : R.segment b = segOut44 g x.2.2 inc fin :=
    segment_eq44 V b R rfl hVr g x.2.2 hbpos hfb hincfin hfin1 (fun _ _ => rfl) h.inj hmemB
  have hfld : coordField (hCap 2) R.chart.f R.arg (chi k) (shift w (β * chi k))
      = fldOut44 k β e g x.2.2 inc w := by
    unfold coordField fldOut44
    refine N8_2Arc.pullAdd_congr (fun _ _ => rfl) (fun z hz => ?_) _
    rw [BankTest.points_hCap] at hz
    show -chi k * α' z = argOut44 k e g x.2.2 inc z
    unfold argOut44
    rw [harg z hz]
  -- the clauses
  have h0M : f 0 ∈ closedBall cM rM :=
    ball_subset_closedBall (h.mapM (zero_mem_closedHalf44 (by norm_num)))
  have hBM : B inc ∈ closedBall cM rM := hzero' ▸ h0M
  have himg : ∀ S : Set ℂ, S ⊆ closedBall cM rM →
      ext44 (closedBall cM rM) x.1 '' S = phi44 hr x.1 '' S := fun S hS =>
    image_congr fun z hz => (phi44_eq hr x.1 (hS hz)).symm
  have hfM : ∀ z ∈ closedHalf 4, f z ∈ closedBall cM rM := fun z hz =>
    ball_subset_closedBall (h.mapM hz)
  have hint : interior (closedBall cM rM) = ball cM rM := interior_closedBall cM hr.ne'
  have hintP : interior (closedBall cP rP) = ball cP rP := interior_closedBall cP hrP.ne'
  refine ⟨tame44_iff_mem.2 h.ta, tame44_iff_mem.2 h.tb, R, f, hvalid, holduq, hqinc, h.first,
    hMW, ?_, ?_, ?_, ?_, fun _ _ => rfl, hfc', hfi', h.dif, ?_, ?_, ?_, h.off, ?_, ?_⟩
  · intro s hs t ht hst
    refine h.injM hs ht ?_
    rw [phi44_eq hr x.1 hs, phi44_eq hr x.1 ht]
    exact hst
  · rw [hint]
    refine h.difM.congr fun z hz => ?_
    exact (phi44_eq hr x.1 (ball_subset_closedBall hz)).symm
  · rw [hint, himg _ ball_subset_closedBall]
    exact h.sub
  · intro z hz
    rw [hcl4] at hz
    rw [hintP]
    show ext44 (closedBall cM rM) x.1 (f z) ∈ ball cP rP
    rw [← phi44_eq hr x.1 (hfM z hz)]
    exact h.mapP hz
  · rw [hcl4, hint]
    exact h.mapM
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, hs, hse⟩ := h.front z hz
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun hso => ?_, hs.2⟩, hse⟩
    refine side44_ne_zero hz (h.inj (side44_subset e.opp le_rfl hz)
      (zero_mem_closedHalf44 (by norm_num)) ?_)
    rw [← hfdef]
    exact hse.symm.trans (by rw [← hso, hzero])
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, hs, hse⟩ := h.back z hz
    refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun hsi => ?_⟩, hse⟩
    refine side44_ne_zero hz (h.inj (side44_subset e le_rfl hz)
      (zero_mem_closedHalf44 (by norm_num)) ?_)
    rw [← hfdef]
    exact hse.symm.trans (by rw [hsi, hzero'])
  · intro z hz
    have hz4 : z ∈ closedHalf 4 := halfDisk_sub44 4 hz
    show ext44 (closedBall cM rM) x.1 (f z) = F i (ext44 (closedBall cM rM) x.1 ''
      (closedBall cM rM ∩ (A '' Icc 0 uq ∪ B '' Icc 0 inc)) ∩ closedBall cP rP)
      (ext44 (closedBall cM rM) x.1 (B inc)) z
    rw [himg _ inter_subset_left, ← phi44_eq hr x.1 hBM, ← phi44_eq hr x.1 (hfM z hz4)]
    exact h.code hz
  · rw [hseg, hfld]

theorem slot_of_vrel44 {F : Policy44} {e : Side} {i : ℕ} {uq q k α β : ℝ} {cM : ℂ} {rM : ℝ}
    (hr : 0 < rM) {cP : ℂ} {rP : ℝ} (hrP : 0 < rP) {W : Window} {x : Data44 cM rM} {w : Fld W}
    {o : Curve × Fld (hCap 2)}
    (h : vrel44 F (ext44 (closedBall cM rM) x.1) e k β W (closedBall cM rM) (closedBall cP rP) i
      uq q (IGBlueprint.boundaryPassage k α x.2.1) (IGBlueprint.boundaryPassage k β x.2.2) w o) :
    ∃ (g : C(closedHalf 4, ℂ)) (old inc fin : ℝ), Slot44 F e i uq q hr cP rP x g old inc fin ∧
      o = (segOut44 g x.2.2 inc fin, fldOut44 k β e g x.2.2 inc w) := by
  obtain ⟨hTa, hTb, R, f, hvalid, holduq, hqinc, hfirst, -, hinjM, hdifM, hsub, hmapP, heq,
    hfc, hfi, hfd, hfM, hfront, hback, hoff, hcode, ho⟩ := h
  have ha := tame44_iff_mem.1 hTa
  have hb := tame44_iff_mem.1 hTb
  obtain ⟨hVr, hW, hgold, hgfin, hinc, ⟨xr, y, hreal, hcal⟩, hup, ⟨u, hu1, hgu, -, huf⟩, hrayb,
    hexit, hlast⟩ := hvalid
  obtain ⟨-, hVc, hVi, hVd, hVL, ha0, hb0, -, hy0, -, hy⟩ := hreal
  have hapos : (IGBlueprint.boundaryPassage k α x.2.1).pos = pos44 x.2.1 := rfl
  have hbpos : (IGBlueprint.boundaryPassage k β x.2.2).pos = pos44 x.2.2 := rfl
  have hcl2 : closure (halfDisk 2) = closedHalf 2 := closure_halfDisk_eq two_pos
  have hcl4 : closure (halfDisk 4) = closedHalf 4 := closure_halfDisk_eq (by norm_num)
  have h24 : closedHalf 2 ⊆ closedHalf 4 := closedHalf_mono44 (by norm_num)
  have h12 : closedHalf 1 ⊆ closedHalf 2 := closedHalf_mono44 (by norm_num)
  have h24' : halfDisk 2 ⊆ halfDisk 4 :=
    inter_subset_inter_right _ (ball_subset_ball (by norm_num))
  rw [hcl4] at hfc hfi hfM hmapP
  rw [hcl2] at heq hup
  rw [hVr, hcl2] at hVc hVi hVL
  rw [hVr] at hVd
  set g : C(closedHalf 4, ℂ) := ⟨(closedHalf 4).restrict f, hfc.restrict⟩ with hg
  have hgf : EqOn (gext44 g) f (closedHalf 4) := by
    intro z hz
    unfold gext44
    rw [dif_pos hz]
    rfl
  have hgfd : EqOn (gext44 g) f (halfDisk 4) := hgf.mono (halfDisk_sub44 4)
  have hgV : EqOn R.chart.f (gext44 g) (closedHalf 2) := fun z hz => by
    rw [hgf (h24 hz), heq hz]
  have hint : interior (closedBall cM rM) = ball cM rM := interior_closedBall cM hr.ne'
  have hintP : interior (closedBall cP rP) = ball cP rP := interior_closedBall cP hrP.ne'
  rw [hint] at hdifM hsub hfM
  rw [hintP] at hmapP
  have hfMc : ∀ z ∈ closedHalf 4, f z ∈ closedBall cM rM := fun z hz =>
    ball_subset_closedBall (hfM hz)
  have himg : ∀ S : Set ℂ, S ⊆ closedBall cM rM →
      ext44 (closedBall cM rM) x.1 '' S = phi44 hr x.1 '' S := fun S hS =>
    image_congr fun z hz => (phi44_eq hr x.1 (hS hz)).symm
  have hold0 : 0 < R.old := hgold.1
  have hold1 : R.old < 1 := hgold.2.1
  have hfin1 : R.finish < 1 := hgfin.2.1
  have hinc1 : R.incoming < 1 := hinc.2.trans hfin1
  have h04 : (0 : ℂ) ∈ closedHalf 4 := zero_mem_closedHalf44 (by norm_num)
  have h02 : (0 : ℂ) ∈ closedHalf 2 := zero_mem_closedHalf44 (by norm_num)
  have hbase_a : gext44 g 0 = pos44 x.2.1 R.old := by rw [← hgV h02, ha0, hapos]
  have hbase_b : gext44 g 0 = pos44 x.2.2 R.incoming := by rw [← hgV h02, hb0, hbpos]
  have hBM : pos44 x.2.2 R.incoming ∈ closedBall cM rM := by
    rw [← hbase_b, hgf h04]
    exact hfMc 0 h04
  have hmemg : ∀ S : Set ℂ, S ⊆ closedHalf 2 → R.chart.f '' S = gext44 g '' S := fun S hS =>
    image_congr fun z hz => hgV (hS hz)
  have hE1 : ∀ z : ℂ, z ∈ closure IGBlueprint.H → ‖z‖ ≤ 1 → z ∈ closedHalf 1 := by
    intro z hz hn
    rw [show IGBlueprint.H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im] at hz
    exact ⟨hz, hn⟩
  have harc2 : arc44 ⊆ closedHalf 2 := inter_subset_left.trans h12
  have hlast' : pos44 x.2.2 R.finish ∈ gext44 g '' arc44 := by
    obtain ⟨z, ⟨hz, hc⟩, hzt⟩ := hlast
    have hz1 : z ∈ closedHalf 1 := hE1 z hz (le_of_eq (mem_sphere_zero_iff_norm.1 hc))
    exact ⟨z, ⟨hz1, hc⟩, by rw [← hgV (h12 hz1), hzt, hbpos]⟩
  have hexit' : ∀ t ∈ Ico R.incoming R.finish,
      pos44 x.2.2 t ∈ gext44 g '' closedHalf 1 ∧ pos44 x.2.2 t ∉ gext44 g '' arc44 := by
    intro t ht
    obtain ⟨z, ⟨hz, hn⟩, hzt⟩ := hexit t ht
    rw [mem_ball_zero_iff] at hn
    have hz1 : z ∈ closedHalf 1 := hE1 z hz hn.le
    have hz' : gext44 g z = pos44 x.2.2 t := by rw [← hgV (h12 hz1), hzt, hbpos]
    refine ⟨⟨z, hz1, hz'⟩, fun ⟨z', hz', h'⟩ => ?_⟩
    have h1 : z' = z := by
      refine hfi (h24 (harc2 hz')) (h24 (h12 hz1)) ?_
      rw [← hgf (h24 (harc2 hz')), ← hgf (h24 (h12 hz1)), h']
      exact (‹gext44 g z = pos44 x.2.2 t›).symm
    rw [h1] at hz'
    exact hn.ne (mem_sphere_zero_iff_norm.1 hz'.2)
  refine ⟨g, R.old, R.incoming, R.finish, ⟨ha, hb, ⟨hold0, holduq, hold1, hqinc, hinc.1, hinc.2,
    hfin1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbase_a, hbase_b, hfirst, ?_, ?_, ?_, ?_, ?_, ?_,
    hexit', hlast'⟩, ?_⟩
  · intro s hs t ht hst
    refine hinjM hs ht ?_
    rw [← phi44_eq hr x.1 hs, ← phi44_eq hr x.1 ht]
    exact hst
  · exact hdifM.congr fun z hz => phi44_eq hr x.1 (ball_subset_closedBall hz)
  · rwa [himg _ ball_subset_closedBall] at hsub
  · exact fun z hz => by
      rw [hgf hz]
      exact hfM hz
  · intro z hz
    show phi44 hr x.1 (gext44 g z) ∈ ball cP rP
    rw [hgf hz, phi44_eq hr x.1 (hfMc z hz)]
    exact hmapP hz
  · exact hfi.congr hgf.symm
  · exact hfd.congr hgfd
  · intro z hz
    have hz4 : z ∈ closedHalf 4 := side44_subset e.opp le_rfl hz
    rw [hgf hz4]
    obtain ⟨s, hs, hse⟩ := hfront (mem_image_of_mem f hz)
    exact ⟨s, ⟨hs.1.le, hs.2⟩, hse⟩
  · intro z hz
    have hz4 : z ∈ closedHalf 4 := side44_subset e le_rfl hz
    rw [hgf hz4]
    obtain ⟨s, hs, hse⟩ := hback (mem_image_of_mem f hz)
    exact ⟨s, ⟨hs.1, hs.2.le⟩, hse⟩
  · rw [image_congr hgfd]
    exact hoff
  · intro z hz
    have hz4 : z ∈ closedHalf 4 := halfDisk_sub44 4 hz
    have h1 := hcode hz
    change ext44 (closedBall cM rM) x.1 (f z) = F i (ext44 (closedBall cM rM) x.1 ''
      (closedBall cM rM ∩ (pos44 x.2.1 '' Icc 0 uq ∪ pos44 x.2.2 '' Icc 0 R.incoming)) ∩
        closedBall cP rP) (ext44 (closedBall cM rM) x.1 (pos44 x.2.2 R.incoming)) z at h1
    rw [himg _ inter_subset_left, ← phi44_eq hr x.1 hBM, ← phi44_eq hr x.1 (hfMc z hz4)] at h1
    show phi44 hr x.1 (gext44 g z) = _
    rw [hgf hz4]
    exact h1
  · intro z hz
    rw [← hgV hz]
    exact hup hz
  · obtain ⟨u', hu', hu'1⟩ := exists_rat_btwn (max_lt hgu.2.1 hold1)
    have huu : u < u' := (le_max_left _ _).trans_lt hu'
    refine ⟨u', hu1.trans huu, hu'1, fun z hz => ?_⟩
    have hz2 : z ∈ closedHalf 2 := side44_subset e.opp le_rfl hz
    rw [← hgV hz2]
    obtain ⟨s, hs, hse⟩ := huf (mem_image_of_mem _ hz)
    exact ⟨s, ⟨hs.1.le, hs.2.trans huu.le⟩, hse⟩
  · have hturnL : PairLift (closedHalf 2) (gext44 g) R.chart.turn := by
      refine ⟨hVL.1, fun s hs t ht hst => ?_⟩
      have h1 := hVL.2 s hs t ht hst
      rwa [hgV hs, hgV ht] at h1
    set V' : Sector := ⟨2, gext44 g, R.chart.turn⟩ with hV'
    have hopen : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
    have hW' : V'.withLift R.arg := by
      have hW1 := hW.1
      rw [hVr] at hW1
      refine ⟨⟨hW1.1, fun z hz => ?_⟩, fun z hz => ?_⟩
      · have h1 : gext44 g =ᶠ[𝓝 z] R.chart.f :=
          Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun t ht =>
            (hgV (halfDisk_sub44 2 ht)).symm
        show ArgOf (R.arg z) (deriv (gext44 g) z)
        rw [h1.deriv_eq]
        exact hW1.2 z hz
      · have h2 := hW.2
        rw [hVr] at h2
        exact h2 z hz
    have hy' : ∀ᶠ v in 𝓝[<] R.incoming, y v ∈ e.ray ∧ V'.f (y v) = pos44 x.2.2 v := by
      have h2 : ∀ᶠ v in 𝓝[<] R.incoming, |y v| < 1 := by
        have h3 := hy0.abs
        rw [abs_zero] at h3
        exact h3.eventually (eventually_lt_nhds zero_lt_one)
      filter_upwards [hy, h2] with v hv hv2
      refine ⟨hv.1, ?_⟩
      show gext44 g (y v) = _
      rw [← hgV (real_mem_closedHalf44 (by linarith)), hv.2, hbpos]
    have hray : ∀ r ∈ Ioc (0 : ℝ) 1,
        V'.f ((e.sign * r : ℝ) : ℂ) ∈ pos44 x.2.2 '' Ico 0 R.incoming := by
      intro r hr'
      have hmem : ((e.sign * r : ℝ) : ℂ) ∈ side44 e 2 := by
        refine mem_image_of_mem _ ⟨sign_mem_ray44 _ hr'.1, abs_le.1 ?_⟩
        rw [abs_sign_mul44 _ hr'.1.le]
        linarith [hr'.2]
      show gext44 g _ ∈ _
      rw [← hgV (side44_subset e le_rfl hmem)]
      exact hrayb (mem_image_of_mem _ hmem)
    have harg : ∀ z ∈ halfDisk 2, R.arg z = argForm44 e (gext44 g) x.2.2 R.incoming z :=
      argForm44_eq (k := k) (θ := β) hb e V' R.arg rfl
        ((continuousOn_gext44 g).mono h24)
        ((hfi.mono h24).congr (hgf.mono h24).symm)
        ((hfd.mono h24').congr (hgfd.mono h24')) hturnL hW' hbase_b ⟨hinc.1, hinc1⟩ hy0 hy'
        hcal hray
    have hmemB : ∀ t ∈ Icc R.incoming R.finish, pos44 x.2.2 t ∈ gext44 g '' closedHalf 1 := by
      intro t ht
      rcases ht.2.lt_or_eq with h1 | h1
      · exact (hexit' t ⟨ht.1, h1⟩).1
      · rw [h1]
        exact image_mono inter_subset_left hlast'
    have hseg : R.segment (IGBlueprint.boundaryPassage k β x.2.2)
        = segOut44 g x.2.2 R.incoming R.finish :=
      segment_eq44 R.chart _ R rfl hVr g x.2.2 hbpos hb.1 hinc.2 hfin1 hgV
        ((hfi.congr hgf.symm)) hmemB
    have hfld : coordField (hCap 2) R.chart.f R.arg (chi k) (shift w (β * chi k))
        = fldOut44 k β e g x.2.2 R.incoming w := by
      unfold coordField fldOut44
      refine N8_2Arc.pullAdd_congr (fun z hz => ?_) (fun z hz => ?_) _
      · rw [BankTest.points_hCap] at hz
        exact hgV (halfDisk_sub44 2 hz)
      · rw [BankTest.points_hCap] at hz
        show -chi k * R.arg z = argOut44 k e g x.2.2 R.incoming z
        unfold argOut44
        rw [harg z hz]
    rw [ho, hseg, hfld]

/-! ### The witnesses are determined by the data -/

theorem slot_unique44 {F : Policy44} {e : Side} {i : ℕ} {uq q : ℝ} {cM : ℂ} {rM : ℝ}
    {hr : 0 < rM} {cP : ℂ} {rP : ℝ} {x : Data44 cM rM} {g g' : C(closedHalf 4, ℂ)}
    {old inc fin old' inc' fin' : ℝ} (h : Slot44 F e i uq q hr cP rP x g old inc fin)
    (h' : Slot44 F e i uq q hr cP rP x g' old' inc' fin') :
    g = g' ∧ old = old' ∧ inc = inc' ∧ fin = fin' := by
  obtain ⟨hold, holduq, hold1, hqinc, hinc0, hincfin, hfin1⟩ := h.num
  obtain ⟨hold', holduq', hold1', hqinc', hinc0', hincfin', hfin1'⟩ := h'.num
  have hmem : ∀ {g : C(closedHalf 4, ℂ)} {old inc fin : ℝ},
      Slot44 F e i uq q hr cP rP x g old inc fin → 0 < old → old ≤ uq →
      pos44 x.2.2 inc ∈ pos44 x.2.1 '' Icc 0 uq := by
    intro g old inc fin h h0 h1
    exact ⟨old, ⟨h0.le, h1⟩, by rw [← h.base_a, h.base_b]⟩
  have hinc : inc = inc' := by
    rcases lt_trichotomy inc inc' with h1 | h1 | h1
    · exact absurd (hmem h hold holduq) (h'.first inc ⟨hqinc.le, h1⟩)
    · exact h1
    · exact absurd (hmem h' hold' holduq') (h.first inc' ⟨hqinc'.le, h1⟩)
  subst hinc
  have holdeq : old = old' :=
    h.ta.2.1 ⟨hold.le, hold1⟩ ⟨hold'.le, hold1'⟩ (by rw [← h.base_a, h.base_b, ← h'.base_b,
      h'.base_a])
  have h04 : (0 : ℂ) ∈ closedHalf 4 := zero_mem_closedHalf44 (by norm_num)
  have hD : EqOn (gext44 g) (gext44 g') (halfDisk 4) := by
    intro z hz
    have hz4 : z ∈ closedHalf 4 := halfDisk_sub44 4 hz
    refine h.injM (ball_subset_closedBall (h.mapM hz4)) (ball_subset_closedBall (h'.mapM hz4)) ?_
    exact (h.code hz).trans (h'.code hz).symm
  have hE : EqOn (gext44 g) (gext44 g') (closedHalf 4) :=
    hD.of_subset_closure (continuousOn_gext44 g) (continuousOn_gext44 g') (halfDisk_sub44 4)
      (closure_halfDisk_eq (by norm_num : (0 : ℝ) < 4)).ge
  have hg : g = g' := by
    refine ContinuousMap.ext fun z => ?_
    have h1 := hE z.2
    unfold gext44 at h1
    rwa [dif_pos z.2, dif_pos z.2] at h1
  subst hg
  have harc4 : arc44 ⊆ closedHalf 4 :=
    inter_subset_left.trans (closedHalf_mono44 (by norm_num))
  have h14 : closedHalf 1 ⊆ closedHalf 4 := closedHalf_mono44 (by norm_num)
  have hfin : fin = fin' := by
    have key : ∀ {o o' s t : ℝ}, Slot44 F e i uq q hr cP rP x g o inc s →
        Slot44 F e i uq q hr cP rP x g o' inc t → inc < s → s < t → False := by
      intro o o' s t h1 h2 h3 h4
      exact (h2.exit s ⟨h3.le, h4⟩).2 h1.last
    rcases lt_trichotomy fin fin' with h1 | h1 | h1
    · exact (key h h' hincfin h1).elim
    · exact h1
    · exact (key h' h hincfin' h1).elim
  exact ⟨rfl, holdeq, rfl, hfin⟩

/-! ### Measurability of the clauses -/

theorem iInf_dense_le44 {X : Type*} [TopologicalSpace X] [CompactSpace X] {h : X → ℝ}
    (hc : Continuous h) (h0 : ∀ x, 0 ≤ h x) {s : ℕ → X} (hs : DenseRange s) :
    (⨅ n, h (s n)) ≤ 0 ↔ ∃ x, h x ≤ 0 := by
  haveI : Nonempty X := ⟨s 0⟩
  have hbdd : BddBelow (range fun n => h (s n)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 _⟩
  have hle : ∀ x, (⨅ n, h (s n)) ≤ h x := by
    intro x
    have hcl : IsClosed {x | (⨅ n, h (s n)) ≤ h x} := isClosed_le continuous_const hc
    exact hcl.closure_subset_iff.2 (range_subset_iff.2 fun n => ciInf_le hbdd n) (hs x)
  constructor
  · intro h1
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    exact ⟨x, (le_ciInf fun n => hx (mem_univ (s n))).trans h1⟩
  · rintro ⟨x, hx⟩
    exact (hle x).trans hx

set_option maxHeartbeats 2000000 in
theorem measurableSet_slot44 {F : Policy44} (hF : Borel44 F) (hFc : Cont44 F) (e : Side) (i : ℕ)
    (uq q : ℝ) {cM : ℂ} {rM : ℝ} (hr : 0 < rM) {cP : ℂ} {rP : ℝ} (hrP : 0 < rP) :
    MeasurableSet {p : Data44 cM rM × Wit44 |
      Slot44 F e i uq q hr cP rP p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
  haveI : CompactSpace (closedBall cM rM) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  haveI : CompactSpace (closedHalf 4) := isCompact_iff_compactSpace.1 (isCompact_closedHalf 4)
  haveI : Nonempty (closedBall cM rM) := ⟨⟨cM, mem_closedBall_self hr.le⟩⟩
  haveI : Nonempty (closedHalf 4) := ⟨⟨0, zero_mem_closedHalf44 (by norm_num)⟩⟩
  -- the basic clauses
  set S0 : Set (Data44 cM rM × Wit44) := {p | p.1.2.1 ∈ tameSet44 ∧ p.1.2.2 ∈ tameSet44 ∧
    (0 < p.2.2.1 ∧ p.2.2.1 ≤ uq ∧ p.2.2.1 < 1 ∧ q < p.2.2.2.1 ∧ 0 < p.2.2.2.1 ∧
      p.2.2.2.1 < p.2.2.2.2 ∧ p.2.2.2.2 < 1)} with hS0
  have mca : Measurable fun p : Data44 cM rM × Wit44 => p.1.2.1 :=
    measurable_fst.snd.fst
  have mcb : Measurable fun p : Data44 cM rM × Wit44 => p.1.2.2 :=
    measurable_fst.snd.snd
  have mold : Measurable fun p : Data44 cM rM × Wit44 => p.2.2.1 := measurable_snd.snd.fst
  have minc : Measurable fun p : Data44 cM rM × Wit44 => p.2.2.2.1 := measurable_snd.snd.snd.fst
  have mfin : Measurable fun p : Data44 cM rM × Wit44 => p.2.2.2.2 := measurable_snd.snd.snd.snd
  have hS0m : MeasurableSet S0 := by
    refine (mca measurableSet_tame44).inter ((mcb measurableSet_tame44).inter ?_)
    exact (measurableSet_lt measurable_const mold).inter
      ((measurableSet_le mold measurable_const).inter
        ((measurableSet_lt mold measurable_const).inter
          ((measurableSet_lt measurable_const minc).inter
            ((measurableSet_lt measurable_const minc).inter
              ((measurableSet_lt minc mfin).inter
                (measurableSet_lt mfin measurable_const))))))
  -- measurable ingredients on the basic set
  have hx1 : Measurable fun ω : S0 => ω.1.1.1 := measurable_fst.comp (measurable_fst.comp
    measurable_subtype_coe)
  have hg : Measurable fun ω : S0 => ω.1.2.1 := measurable_fst.comp (measurable_snd.comp
    measurable_subtype_coe)
  have hca : Measurable fun ω : S0 => ω.1.1.2.1 := mca.comp measurable_subtype_coe
  have hcb : Measurable fun ω : S0 => ω.1.1.2.2 := mcb.comp measurable_subtype_coe
  have hold : Measurable fun ω : S0 => ω.1.2.2.1 := mold.comp measurable_subtype_coe
  have hinc : Measurable fun ω : S0 => ω.1.2.2.2.1 := minc.comp measurable_subtype_coe
  have hfin : Measurable fun ω : S0 => ω.1.2.2.2.2 := mfin.comp measurable_subtype_coe
  have mf : ∀ z, Measurable fun ω : S0 => gext44 ω.1.2.1 z := by
    intro z
    unfold gext44
    by_cases hz : z ∈ closedHalf 4
    · simp only [dif_pos hz]
      exact (continuous_eval_const (⟨z, hz⟩ : closedHalf 4)).measurable.comp hg
    · simp only [dif_neg hz]
      exact measurable_const
  have mphi : ∀ z : S0 → ℂ, Measurable z →
      Measurable fun ω : S0 => phi44 hr ω.1.1.1 (z ω) := by
    intro z hz
    exact continuous_eval.measurable.comp (hx1.prodMk
      ((continuous_proj44 cM hr).measurable.comp hz))
  have mA : ∀ t : S0 → ℝ, Measurable t → Measurable fun ω : S0 => pos44 ω.1.1.2.1 (t ω) :=
    fun t ht => measurable_pos44 hca ht
  have mB : ∀ t : S0 → ℝ, Measurable t → Measurable fun ω : S0 => pos44 ω.1.1.2.2 (t ω) :=
    fun t ht => measurable_pos44 hcb ht
  have cf : ∀ ω : S0, ContinuousOn (gext44 ω.1.2.1) (closedHalf 4) := fun ω =>
    continuousOn_gext44 _
  have cphi : ∀ ω : S0, Continuous (phi44 hr ω.1.1.1) := fun ω => continuous_phi44 hr _
  have cphif : ∀ ω : S0, ContinuousOn (fun z => phi44 hr ω.1.1.1 (gext44 ω.1.2.1 z))
      (closedHalf 4) := fun ω => (cphi ω).comp_continuousOn (cf ω)
  have h14 : closedHalf 1 ⊆ closedHalf 4 := closedHalf_mono44 (by norm_num)
  have h24 : closedHalf 2 ⊆ closedHalf 4 := closedHalf_mono44 (by norm_num)
  have harc4 : arc44 ⊆ closedHalf 4 := inter_subset_left.trans h14
  have hta : ∀ ω : S0, Fin44 ω.1.1.2.1 := fun ω => ω.2.1.1
  have htb : ∀ ω : S0, Fin44 ω.1.1.2.2 := fun ω => ω.2.2.1.1
  have huq : ∀ ω : S0, (0 : ℝ) ≤ uq := fun ω => (ω.2.2.2.1.trans_le ω.2.2.2.2.1).le
  have hsmall : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  -- injectivity
  have injm : ∀ (K : Set ℂ) (_ : IsCompact K) (f : S0 → ℂ → ℂ), (∀ ω, ContinuousOn (f ω) K) →
      (∀ z ∈ K, Measurable fun ω => f ω z) → MeasurableSet {ω : S0 | InjOn (f ω) K} := by
    intro K hK f hfc hfm
    have he : {ω : S0 | InjOn (f ω) K} = ⋂ n : ℕ,
        {ω : S0 | ∀ p ∈ (K ×ˢ K) ∩ {p : ℂ × ℂ | 1 / ((n : ℝ) + 1) ≤ ‖p.1 - p.2‖},
          0 < dist (f ω p.1) (f ω p.2)} := by
      ext ω
      simp only [mem_setOf_eq, mem_iInter]
      constructor
      · rintro h n p ⟨⟨hp1, hp2⟩, hp⟩
        refine dist_pos.2 fun heq => ?_
        rw [mem_setOf_eq, h hp1 hp2 heq, sub_self, norm_zero] at hp
        exact absurd hp (not_le.2 (hsmall n))
      · intro h s hs t ht heq
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (sub_ne_zero.2 hne))
        exact (dist_pos.1 (h n (s, t) ⟨⟨hs, ht⟩, hn.le⟩)) heq
    rw [he]
    refine MeasurableSet.iInter fun n => meas_forall_pos44 ((hK.prod hK).inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)) (fun ω => ?_)
      fun p hp => (hfm _ hp.1.1).dist (hfm _ hp.1.2)
    have h1 : ContinuousOn (fun p : ℂ × ℂ => f ω p.1)
        ((K ×ˢ K) ∩ {p : ℂ × ℂ | 1 / ((n : ℝ) + 1) ≤ ‖p.1 - p.2‖}) :=
      ContinuousOn.comp (g := f ω) (f := Prod.fst) (t := K) (hfc ω) continuousOn_fst
        fun p hp => hp.1.1
    have h2 : ContinuousOn (fun p : ℂ × ℂ => f ω p.2)
        ((K ×ˢ K) ∩ {p : ℂ × ℂ | 1 / ((n : ℝ) + 1) ≤ ‖p.1 - p.2‖}) :=
      ContinuousOn.comp (g := f ω) (f := Prod.snd) (t := K) (hfc ω) continuousOn_snd
        fun p hp => hp.1.2
    exact fun p hp => (h1 p hp).dist (h2 p hp)
  have m1 : MeasurableSet {ω : S0 | InjOn (phi44 hr ω.1.1.1) (closedBall cM rM)} :=
    injm _ (isCompact_closedBall _ _) _ (fun ω => (cphi ω).continuousOn)
      fun z _ => mphi _ measurable_const
  -- holomorphy of the coordinate
  have m2 : MeasurableSet {ω : S0 | DifferentiableOn ℂ (phi44 hr ω.1.1.1) (ball cM rM)} := by
    have hcl : IsClosed {φ : C(closedBall cM rM, ℂ) |
        DifferentiableOn ℂ (phi44 hr φ) (ball cM rM)} := by
      refine IsSeqClosed.isClosed fun φs φ hmem hlim => ?_
      have hu : TendstoUniformly (fun n z => phi44 hr (φs n) z) (phi44 hr φ) atTop :=
        (ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim).comp (proj44 cM hr)
      exact (hu.tendstoUniformlyOn.tendstoLocallyUniformlyOn).differentiableOn
        (Eventually.of_forall hmem) isOpen_ball
    exact hx1 hcl.measurableSet
  -- the disk of the code
  have m3 : MeasurableSet {ω : S0 | closedBall cP rP ⊆ phi44 hr ω.1.1.1 '' ball cM rM ∧
      InjOn (phi44 hr ω.1.1.1) (closedBall cM rM)} := by
    have hPne : (closedBall cP rP).Nonempty := nonempty_closedBall.2 hrP.le
    let z := TopologicalSpace.denseSeq (closedBall cM rM)
    have hz := TopologicalSpace.denseRange_denseSeq (closedBall cM rM)
    have he : {ω : S0 | closedBall cP rP ⊆ phi44 hr ω.1.1.1 '' ball cM rM ∧
        InjOn (phi44 hr ω.1.1.1) (closedBall cM rM)}
        = {ω : S0 | InjOn (phi44 hr ω.1.1.1) (closedBall cM rM)} ∩
          ({ω : S0 | ∀ p ∈ closedBall cP rP,
              infDist p (phi44 hr ω.1.1.1 '' closedBall cM rM) ≤ (fun _ => (0 : ℝ)) p} ∩
            {ω : S0 | ∀ s ∈ sphere cM rM,
              0 < infDist (phi44 hr ω.1.1.1 s) (closedBall cP rP)}) := by
      ext ω
      simp only [mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨hsub, hinj⟩
        refine ⟨hinj, fun p hp => ?_, fun s hs => ?_⟩
        · exact (infDist_zero_of_mem (image_mono ball_subset_closedBall (hsub hp))).le
        · refine (isClosed_closedBall.notMem_iff_infDist_pos hPne).1 fun hmem => ?_
          obtain ⟨m, hm, hme⟩ := hsub hmem
          have h1 := hinj (ball_subset_closedBall hm) (sphere_subset_closedBall hs) hme
          rw [h1] at hm
          exact (mem_ball.1 hm).ne (mem_sphere.1 hs)
      · rintro ⟨hinj, h1, h2⟩
        refine ⟨fun p hp => ?_, hinj⟩
        have hcl : IsClosed (phi44 hr ω.1.1.1 '' closedBall cM rM) :=
          ((isCompact_closedBall cM rM).image (cphi ω)).isClosed
        have hne : (phi44 hr ω.1.1.1 '' closedBall cM rM).Nonempty :=
          (nonempty_closedBall.2 hr.le).image _
        obtain ⟨m, hm, hme⟩ := (hcl.mem_iff_infDist_zero hne).2
          (le_antisymm (h1 p hp) infDist_nonneg)
        refine ⟨m, ?_, hme⟩
        rcases (mem_closedBall.1 hm).lt_or_eq with h3 | h3
        · exact mem_ball.2 h3
        · have h4 := h2 m (mem_sphere.2 h3)
          rw [hme, infDist_zero_of_mem hp] at h4
          exact absurd h4 (lt_irrefl _)
    rw [he]
    refine m1.inter ((meas_forall_le44 (fun ω => (continuous_infDist_pt _).continuousOn)
      (fun _ => continuousOn_const) (fun p _ => ?_) fun _ _ => measurable_const).inter ?_)
    · have h1 : (fun ω : S0 => infDist p (phi44 hr ω.1.1.1 '' closedBall cM rM))
          = fun ω : S0 => ⨅ n, dist p (phi44 hr ω.1.1.1 (z n)) :=
        funext fun ω => infDist_image_eq_iInf44 (cphi ω).continuousOn hz p
      rw [h1]
      exact Measurable.iInf fun n => measurable_const.dist (mphi _ measurable_const)
    · exact meas_forall_pos44 (isCompact_sphere _ _)
        (fun ω => ((continuous_infDist_pt _).comp (cphi ω)).continuousOn)
        fun s _ => (continuous_infDist_pt _).measurable.comp (mphi _ measurable_const)
  -- the range of the chart
  have m4 : MeasurableSet {ω : S0 | MapsTo (gext44 ω.1.2.1) (closedHalf 4) (ball cM rM)} := by
    have he : {ω : S0 | MapsTo (gext44 ω.1.2.1) (closedHalf 4) (ball cM rM)}
        = {ω : S0 | ∀ z ∈ closedHalf 4, 0 < rM - dist (gext44 ω.1.2.1 z) cM} := by
      ext ω
      simp only [mem_setOf_eq, MapsTo, mem_ball, sub_pos]
    rw [he]
    exact meas_forall_pos44 (isCompact_closedHalf 4)
      (fun ω => continuousOn_const.sub (fun z hz => (cf ω z hz).dist continuousWithinAt_const))
      fun z _ => measurable_const.sub ((mf z).dist measurable_const)
  have m5 : MeasurableSet {ω : S0 |
      MapsTo (phi44 hr ω.1.1.1 ∘ gext44 ω.1.2.1) (closedHalf 4) (ball cP rP)} := by
    have he : {ω : S0 | MapsTo (phi44 hr ω.1.1.1 ∘ gext44 ω.1.2.1) (closedHalf 4) (ball cP rP)}
        = {ω : S0 | ∀ z ∈ closedHalf 4,
            0 < rP - dist (phi44 hr ω.1.1.1 (gext44 ω.1.2.1 z)) cP} := by
      ext ω
      simp only [mem_setOf_eq, MapsTo, mem_ball, sub_pos, Function.comp_apply]
    rw [he]
    exact meas_forall_pos44 (isCompact_closedHalf 4)
      (fun ω => continuousOn_const.sub
        (fun z hz => (cphif ω z hz).dist continuousWithinAt_const))
      fun z _ => measurable_const.sub ((mphi _ (mf z)).dist measurable_const)
  have m6 : MeasurableSet {ω : S0 | InjOn (gext44 ω.1.2.1) (closedHalf 4)} :=
    injm _ (isCompact_closedHalf 4) _ cf fun z _ => mf z
  have m7 : MeasurableSet {ω : S0 | DifferentiableOn ℂ (gext44 ω.1.2.1) (halfDisk 4)} := by
    have hcl : IsClosed {g : C(closedHalf 4, ℂ) |
        DifferentiableOn ℂ (gext44 g) (halfDisk 4)} := by
      refine IsSeqClosed.isClosed fun gs g hmem hlim => ?_
      have hu : TendstoUniformlyOn (fun n => gext44 (gs n)) (gext44 g) atTop (closedHalf 4) := by
        have h1 := ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim
        rw [Metric.tendstoUniformly_iff] at h1
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [h1 ε hε] with n hn z hz
        unfold gext44
        rw [dif_pos hz, dif_pos hz]
        exact hn ⟨z, hz⟩
      exact ((hu.mono (halfDisk_sub44 4)).tendstoLocallyUniformlyOn).differentiableOn
        (Eventually.of_forall hmem) (N26_2.isOpen_halfDisk 4)
    exact hg hcl.measurableSet
  have m8 : MeasurableSet {ω : S0 | gext44 ω.1.2.1 0 = pos44 ω.1.1.2.1 ω.1.2.2.1} :=
    measurableSet_eq_fun (mf 0) (mA _ hold)
  have m9 : MeasurableSet {ω : S0 | gext44 ω.1.2.1 0 = pos44 ω.1.1.2.2 ω.1.2.2.2.1} :=
    measurableSet_eq_fun (mf 0) (mB _ hinc)
  -- the landing is the first meeting after `q`
  have m10 : MeasurableSet {ω : S0 | ∀ s ∈ Ico q ω.1.2.2.2.1,
      pos44 ω.1.1.2.2 s ∉ pos44 ω.1.1.2.1 '' Icc 0 uq} := by
    have he : {ω : S0 | ∀ s ∈ Ico q ω.1.2.2.2.1,
          pos44 ω.1.1.2.2 s ∉ pos44 ω.1.1.2.1 '' Icc 0 uq}
        = ⋂ n : ℕ, {ω : S0 | ∀ τ ∈ Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1)),
            0 < gap44 ω.1.1.2.1 0 uq (pos44 ω.1.1.2.2 (q + τ * (ω.1.2.2.2.1 - q)))} := by
      ext ω
      simp only [mem_setOf_eq, mem_iInter]
      have hqi : q < ω.1.2.2.2.1 := ω.2.2.2.2.2.2.1
      have hd : 0 < ω.1.2.2.2.1 - q := sub_pos.2 hqi
      constructor
      · intro h n τ hτ
        rw [gap44_pos (hta ω) (huq ω)]
        have h1 : τ < 1 := hτ.2.trans_lt (sub_lt_self _ (hsmall n))
        refine h _ ⟨le_add_of_nonneg_right (mul_nonneg hτ.1 hd.le), ?_⟩
        have h2 := mul_lt_mul_of_pos_right h1 hd
        linarith
      · intro h s hs
        set τ := (s - q) / (ω.1.2.2.2.1 - q) with hτ
        have hτ0 : 0 ≤ τ := div_nonneg (sub_nonneg.2 hs.1) hd.le
        have hτ1 : τ < 1 := (div_lt_one hd).2 (by linarith [hs.2])
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hτ1)
        have h1 := h n τ ⟨hτ0, by linarith⟩
        rw [gap44_pos (hta ω) (huq ω)] at h1
        have h2 : q + τ * (ω.1.2.2.2.1 - q) = s := by
          rw [hτ, div_mul_cancel₀ _ hd.ne']
          ring
        rwa [h2] at h1
    rw [he]
    refine MeasurableSet.iInter fun n => meas_forall_pos44 isCompact_Icc (fun ω => ?_)
      fun τ _ => measurable_gap44 hca measurable_const measurable_const
        (mB _ (measurable_const.add (measurable_const.mul (hinc.sub measurable_const))))
    refine (continuous_gap44 _ _ _).comp_continuousOn (ContinuousOn.comp
      (g := pos44 ω.1.1.2.2) (f := fun τ => q + τ * (ω.1.2.2.2.1 - q)) (t := Iio 1)
      (continuousOn_pos44 (htb ω)) (continuous_const.add
        (continuous_id.mul continuous_const)).continuousOn fun τ hτ => ?_)
    have hqi : q < ω.1.2.2.2.1 := ω.2.2.2.2.2.2.1
    have hi1 : ω.1.2.2.2.1 < 1 := ω.2.2.2.2.2.2.2.2.1.trans ω.2.2.2.2.2.2.2.2.2
    have h1 : τ ≤ 1 := hτ.2.trans (sub_le_self _ (hsmall n).le)
    have h2 := mul_le_mul_of_nonneg_right h1 (sub_pos.2 hqi).le
    show q + τ * (ω.1.2.2.2.1 - q) < 1
    linarith
  -- clauses on the two sides
  have sidem : ∀ (s : Side) (ρ : ℝ), ρ ≤ 4 → ∀ (c : S0 → Curve) (l u : S0 → ℝ),
      Measurable c → Measurable l → Measurable u → (∀ ω, Fin44 (c ω)) → (∀ ω, l ω ≤ u ω) →
      MeasurableSet {ω : S0 | ∀ z ∈ side44 s ρ,
        gext44 ω.1.2.1 z ∈ pos44 (c ω) '' Icc (l ω) (u ω)} := by
    intro s ρ hρ c l u hc hl hu hfin' hlu
    have he : {ω : S0 | ∀ z ∈ side44 s ρ, gext44 ω.1.2.1 z ∈ pos44 (c ω) '' Icc (l ω) (u ω)}
        = {ω : S0 | ∀ z ∈ side44 s ρ,
            gap44 (c ω) (l ω) (u ω) (gext44 ω.1.2.1 z) ≤ (fun _ => (0 : ℝ)) z} := by
      ext ω
      simp only [mem_setOf_eq, gap44_le_zero (hfin' ω) (hlu ω)]
    rw [he]
    exact meas_forall_le44
      (fun ω => (continuous_gap44 _ _ _).comp_continuousOn
        ((cf ω).mono (side44_subset s hρ)))
      (fun _ => continuousOn_const)
      (fun z _ => measurable_gap44 hc hl hu (mf z)) fun _ _ => measurable_const
  have m11 : MeasurableSet {ω : S0 | ∀ z ∈ side44 e.opp 4,
      gext44 ω.1.2.1 z ∈ pos44 ω.1.1.2.1 '' Icc ω.1.2.2.1 uq} :=
    sidem e.opp 4 le_rfl _ _ _ hca hold measurable_const hta fun ω => ω.2.2.2.2.1
  have m12 : MeasurableSet {ω : S0 | ∀ z ∈ side44 e 4,
      gext44 ω.1.2.1 z ∈ pos44 ω.1.1.2.2 '' Icc 0 ω.1.2.2.2.1} :=
    sidem e 4 le_rfl _ _ _ hcb measurable_const hinc htb fun ω => ω.2.2.2.2.2.2.2.1.le
  have m13 : MeasurableSet {ω : S0 | Disjoint (gext44 ω.1.2.1 '' halfDisk 4)
      (pos44 ω.1.1.2.1 '' Icc 0 1 ∪ pos44 ω.1.1.2.2 '' Icc 0 ω.1.2.2.2.1)} := by
    let K : ℕ → Set ℂ := fun n =>
      {z | 1 / ((n : ℝ) + 1) ≤ z.im} ∩ closedBall 0 (4 - 1 / ((n : ℝ) + 1))
    have hKc : ∀ n, IsCompact (K n) := fun n =>
      (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
    have hKs : ∀ n, K n ⊆ halfDisk 4 := fun n z hz =>
      ⟨(hsmall n).trans_le hz.1, mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 hz.2).trans_lt (sub_lt_self _ (hsmall n)))⟩
    have hKe : ∀ z ∈ halfDisk 4, ∃ n, z ∈ K n := by
      intro z hz
      have h1 : 0 < min z.im (4 - ‖z‖) :=
        lt_min hz.1 (sub_pos.2 (mem_ball_zero_iff.1 hz.2))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
      have h2 := min_le_left z.im (4 - ‖z‖)
      have h3 := min_le_right z.im (4 - ‖z‖)
      refine ⟨n, (hn.le.trans h2 : 1 / ((n : ℝ) + 1) ≤ z.im), mem_closedBall_zero_iff.2 ?_⟩
      linarith
    have hinc01 : ∀ ω : S0, (0 : ℝ) ≤ ω.1.2.2.2.1 := fun ω => ω.2.2.2.2.2.2.2.1.le
    have he : {ω : S0 | Disjoint (gext44 ω.1.2.1 '' halfDisk 4)
          (pos44 ω.1.1.2.1 '' Icc 0 1 ∪ pos44 ω.1.1.2.2 '' Icc 0 ω.1.2.2.2.1)}
        = ⋂ n : ℕ, ({ω : S0 | ∀ z ∈ K n, 0 < gap44 ω.1.1.2.1 0 1 (gext44 ω.1.2.1 z)} ∩
            {ω : S0 | ∀ z ∈ K n,
              0 < gap44 ω.1.1.2.2 0 ω.1.2.2.2.1 (gext44 ω.1.2.1 z)}) := by
      ext ω
      simp only [mem_setOf_eq, mem_iInter, mem_inter_iff, gap44_pos (hta ω) zero_le_one,
        gap44_pos (htb ω) (hinc01 ω)]
      constructor
      · intro h n
        exact ⟨fun z hz hmem => h.le_bot ⟨mem_image_of_mem _ (hKs n hz), Or.inl hmem⟩,
          fun z hz hmem => h.le_bot ⟨mem_image_of_mem _ (hKs n hz), Or.inr hmem⟩⟩
      · intro h
        refine disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ hmem
        obtain ⟨n, hn⟩ := hKe z hz
        rcases hmem with hmem | hmem
        · exact (h n).1 z hn hmem
        · exact (h n).2 z hn hmem
    rw [he]
    have hK4 : ∀ n, K n ⊆ closedHalf 4 := fun n => (hKs n).trans (halfDisk_sub44 4)
    refine MeasurableSet.iInter fun n => MeasurableSet.inter ?_ ?_
    · exact meas_forall_pos44 (hKc n)
        (fun ω => (continuous_gap44 _ _ _).comp_continuousOn ((cf ω).mono (hK4 n)))
        fun z _ => measurable_gap44 hca measurable_const measurable_const (mf z)
    · exact meas_forall_pos44 (hKc n)
        (fun ω => (continuous_gap44 _ _ _).comp_continuousOn ((cf ω).mono (hK4 n)))
        fun z _ => measurable_gap44 hcb measurable_const hinc (mf z)
  -- the code
  have m14 : MeasurableSet {ω : S0 | EqOn (phi44 hr ω.1.1.1 ∘ gext44 ω.1.2.1)
      (F i (phi44 hr ω.1.1.1 '' (closedBall cM rM ∩
          (pos44 ω.1.1.2.1 '' Icc 0 uq ∪ pos44 ω.1.1.2.2 '' Icc 0 ω.1.2.2.2.1)) ∩
            closedBall cP rP) (phi44 hr ω.1.1.1 (pos44 ω.1.1.2.2 ω.1.2.2.2.1)))
      (halfDisk 4)} := by
    let K : S0 → Set ℂ := fun ω => phi44 hr ω.1.1.1 '' (closedBall cM rM ∩
      (pos44 ω.1.1.2.1 '' Icc 0 uq ∪ pos44 ω.1.1.2.2 '' Icc 0 ω.1.2.2.2.1)) ∩ closedBall cP rP
    have hKc : ∀ ω, IsCompact (K ω) := fun ω =>
      (((isCompact_closedBall cM rM).inter_right
        ((isClosed_arc44 _ _ _).union (isClosed_arc44 _ _ _))).image (cphi ω)).inter_right
        isClosed_closedBall
    have hKm : ∀ L : Set ℂ, IsCompact L → MeasurableSet {ω | (K ω ∩ L).Nonempty} := by
      intro L hL
      set T := closedBall cP rP ∩ L with hT
      have hTc : IsClosed T := isClosed_closedBall.inter hL.isClosed
      rcases T.eq_empty_or_nonempty with hTe | hTne
      · have he : {ω | (K ω ∩ L).Nonempty} = ∅ := by
          refine eq_empty_of_forall_notMem fun ω => ?_
          rintro ⟨z, ⟨-, h2⟩, h3⟩
          exact (eq_empty_iff_forall_notMem.1 hTe) z ⟨h2, h3⟩
        rw [he]
        exact MeasurableSet.empty
      let z := TopologicalSpace.denseSeq (closedBall cM rM)
      have hz := TopologicalSpace.denseRange_denseSeq (closedBall cM rM)
      let H' : S0 → closedBall cM rM → ℝ := fun ω m =>
        min (gap44 ω.1.1.2.1 0 uq m) (gap44 ω.1.1.2.2 0 ω.1.2.2.2.1 m)
          + infDist (phi44 hr ω.1.1.1 m) T
      have he : {ω | (K ω ∩ L).Nonempty} = {ω | (⨅ n, H' ω (z n)) ≤ 0} := by
        ext ω
        have hH0 : ∀ m, 0 ≤ H' ω m := fun m =>
          add_nonneg (le_min (gap44_nonneg _ _ _ _) (gap44_nonneg _ _ _ _)) infDist_nonneg
        have hHc : Continuous (H' ω) :=
          (((continuous_gap44 _ _ _).comp continuous_subtype_val).min
            ((continuous_gap44 _ _ _).comp continuous_subtype_val)).add
            ((continuous_infDist_pt _).comp ((cphi ω).comp continuous_subtype_val))
        have hiff : ∀ m : closedBall cM rM, H' ω m ≤ 0 ↔
            ((m : ℂ) ∈ pos44 ω.1.1.2.1 '' Icc 0 uq ∨
              (m : ℂ) ∈ pos44 ω.1.1.2.2 '' Icc 0 ω.1.2.2.2.1) ∧ phi44 hr ω.1.1.1 m ∈ T := by
          intro m
          have hinc0 : (0 : ℝ) ≤ ω.1.2.2.2.1 := ω.2.2.2.2.2.2.2.1.le
          rw [← gap44_le_zero (hta ω) (huq ω), ← gap44_le_zero (htb ω) hinc0,
            hTc.mem_iff_infDist_zero hTne]
          have h1 := le_min (gap44_nonneg ω.1.1.2.1 0 uq m)
            (gap44_nonneg ω.1.1.2.2 0 ω.1.2.2.2.1 m)
          have h2 : 0 ≤ infDist (phi44 hr ω.1.1.1 m) T := infDist_nonneg
          constructor
          · intro h
            have h3 : min (gap44 ω.1.1.2.1 0 uq m) (gap44 ω.1.1.2.2 0 ω.1.2.2.2.1 m) ≤ 0 := by
              have : H' ω m = min (gap44 ω.1.1.2.1 0 uq m) (gap44 ω.1.1.2.2 0 ω.1.2.2.2.1 m)
                + infDist (phi44 hr ω.1.1.1 m) T := rfl
              linarith
            refine ⟨min_le_iff.1 h3, le_antisymm ?_ h2⟩
            have : H' ω m = min (gap44 ω.1.1.2.1 0 uq m) (gap44 ω.1.1.2.2 0 ω.1.2.2.2.1 m)
              + infDist (phi44 hr ω.1.1.1 m) T := rfl
            linarith
          · rintro ⟨h3, h4⟩
            have h5 := min_le_iff.2 h3
            show min (gap44 ω.1.1.2.1 0 uq m) (gap44 ω.1.1.2.2 0 ω.1.2.2.2.1 m)
              + infDist (phi44 hr ω.1.1.1 m) T ≤ 0
            linarith
        rw [mem_setOf_eq, mem_setOf_eq, iInf_dense_le44 hHc hH0 hz]
        constructor
        · rintro ⟨w, ⟨⟨m, ⟨hm, harcs⟩, hme⟩, h2⟩, h3⟩
          refine ⟨⟨m, hm⟩, (hiff _).2 ⟨harcs, ?_⟩⟩
          show phi44 hr ω.1.1.1 m ∈ T
          rw [hme]
          exact ⟨h2, h3⟩
        · rintro ⟨m, hm⟩
          obtain ⟨harcs, hmT⟩ := (hiff m).1 hm
          exact ⟨_, ⟨⟨m, ⟨m.2, harcs⟩, rfl⟩, hmT.1⟩, hmT.2⟩
      rw [he]
      refine measurableSet_le (Measurable.iInf fun n => ?_) measurable_const
      refine ((measurable_gap44 hca measurable_const measurable_const measurable_const).min
        (measurable_gap44 hcb measurable_const hinc measurable_const)).add
        ((continuous_infDist_pt _).measurable.comp (mphi _ measurable_const))
    change MeasurableSet {ω : S0 | EqOn (phi44 hr ω.1.1.1 ∘ gext44 ω.1.2.1)
      (F i (K ω) (phi44 hr ω.1.1.1 (pos44 ω.1.1.2.2 ω.1.2.2.2.1))) (halfDisk 4)}
    have hFm := hF K hKc hKm i
    clear_value K
    clear hKm hKc
    have htip : Measurable fun ω : S0 => phi44 hr ω.1.1.1 (pos44 ω.1.1.2.2 ω.1.2.2.2.1) :=
      mphi _ (mB _ hinc)
    have hFz : ∀ z : ℂ, Measurable fun ω : S0 =>
        F i (K ω) (phi44 hr ω.1.1.1 (pos44 ω.1.1.2.2 ω.1.2.2.2.1)) z := by
      intro z
      have h1 : Measurable fun ω : S0 =>
          ((ω, phi44 hr ω.1.1.1 (pos44 ω.1.1.2.2 ω.1.2.2.2.1), z) : S0 × ℂ × ℂ) :=
        measurable_id.prodMk (htip.prodMk measurable_const)
      exact Measurable.comp (g := fun p : S0 × ℂ × ℂ => F i (K p.1) p.2.1 p.2.2) hFm h1
    have he : {ω : S0 | EqOn (phi44 hr ω.1.1.1 ∘ gext44 ω.1.2.1)
          (F i (K ω) (phi44 hr ω.1.1.1 (pos44 ω.1.1.2.2 ω.1.2.2.2.1))) (halfDisk 4)}
        = {ω : S0 | ∀ z ∈ halfDisk 4, dist (phi44 hr ω.1.1.1 (gext44 ω.1.2.1 z))
            (F i (K ω) (phi44 hr ω.1.1.1 (pos44 ω.1.1.2.2 ω.1.2.2.2.1)) z)
              ≤ (fun _ => (0 : ℝ)) z} := by
      ext ω
      simp only [mem_setOf_eq, dist_le_zero, EqOn, Function.comp_apply]
    rw [he]
    exact meas_forall_le44
      (fun ω z hz => ((cphif ω).mono (halfDisk_sub44 4) z hz).dist (hFc i _ _ z hz))
      (fun _ => continuousOn_const)
      (fun z _ => (mphi _ (mf z)).dist (hFz z)) fun _ _ => measurable_const
  have m15 : MeasurableSet {ω : S0 | MapsTo (gext44 ω.1.2.1) (closedHalf 2) IGBlueprint.H} := by
    have he : {ω : S0 | MapsTo (gext44 ω.1.2.1) (closedHalf 2) IGBlueprint.H}
        = {ω : S0 | ∀ z ∈ closedHalf 2, 0 < (gext44 ω.1.2.1 z).im} := rfl
    rw [he]
    exact meas_forall_pos44 (isCompact_closedHalf 2)
      (fun ω => Complex.continuous_im.comp_continuousOn ((cf ω).mono h24))
      fun z _ => Complex.measurable_im.comp (mf z)
  have m16 : MeasurableSet {ω : S0 | ∃ u : ℚ, ω.1.2.2.1 < u ∧ (u : ℝ) < 1 ∧
      ∀ z ∈ side44 e.opp 2, gext44 ω.1.2.1 z ∈ pos44 ω.1.1.2.1 '' Icc ω.1.2.2.1 u} := by
    have he : {ω : S0 | ∃ u : ℚ, ω.1.2.2.1 < u ∧ (u : ℝ) < 1 ∧
          ∀ z ∈ side44 e.opp 2, gext44 ω.1.2.1 z ∈ pos44 ω.1.1.2.1 '' Icc ω.1.2.2.1 u}
        = ⋃ u : ℚ, {ω : S0 | ω.1.2.2.1 < u ∧ (u : ℝ) < 1 ∧
            ∀ z ∈ side44 e.opp 2, gext44 ω.1.2.1 z
              ∈ pos44 ω.1.1.2.1 '' Icc ω.1.2.2.1 (max ω.1.2.2.1 u)} := by
      ext ω
      simp only [mem_setOf_eq, mem_iUnion]
      refine exists_congr fun u => and_congr_right fun h1 => ?_
      rw [max_eq_right h1.le]
    rw [he]
    refine MeasurableSet.iUnion fun u => (measurableSet_lt hold measurable_const).inter
      ((MeasurableSet.const _).inter ?_)
    exact sidem e.opp 2 (by norm_num) _ _ _ hca hold (hold.max measurable_const) hta
      fun ω => le_max_left _ _
  -- the exit of the incoming curve
  have dm : ∀ (E : Set ℂ) (_ : IsCompact E) (_ : E.Nonempty) (_ : E ⊆ closedHalf 4)
      (t : S0 → ℝ), Measurable t → Measurable fun ω : S0 =>
        infDist (pos44 ω.1.1.2.2 (t ω)) (gext44 ω.1.2.1 '' E) := by
    intro E hE hEne hE4 t ht
    haveI : CompactSpace E := isCompact_iff_compactSpace.1 hE
    haveI : Nonempty E := hEne.to_subtype
    have h1 : (fun ω : S0 => infDist (pos44 ω.1.1.2.2 (t ω)) (gext44 ω.1.2.1 '' E))
        = fun ω : S0 => ⨅ n, dist (pos44 ω.1.1.2.2 (t ω))
            (gext44 ω.1.2.1 (TopologicalSpace.denseSeq E n)) :=
      funext fun ω => infDist_image_eq_iInf44 ((cf ω).mono hE4)
        (TopologicalSpace.denseRange_denseSeq E) _
    rw [h1]
    exact Measurable.iInf fun n => (mB _ ht).dist (mf _)
  have hE1ne : (closedHalf 1).Nonempty := ⟨0, zero_mem_closedHalf44 zero_le_one⟩
  have imcl : ∀ (ω : S0) (E : Set ℂ), IsCompact E → E ⊆ closedHalf 4 → E.Nonempty → ∀ z,
      z ∈ gext44 ω.1.2.1 '' E ↔ infDist z (gext44 ω.1.2.1 '' E) = 0 := by
    intro ω E hE hE4 hEne z
    exact (hE.image_of_continuousOn ((cf ω).mono hE4)).isClosed.mem_iff_infDist_zero
      (hEne.image _)
  have m17 : MeasurableSet {ω : S0 | ∀ t ∈ Ico ω.1.2.2.2.1 ω.1.2.2.2.2,
      pos44 ω.1.1.2.2 t ∈ gext44 ω.1.2.1 '' closedHalf 1 ∧
        pos44 ω.1.1.2.2 t ∉ gext44 ω.1.2.1 '' arc44} := by
    have hlt : ∀ ω : S0, ω.1.2.2.2.1 < ω.1.2.2.2.2 := fun ω => ω.2.2.2.2.2.2.2.2.1
    have hfin1 : ∀ ω : S0, ω.1.2.2.2.2 < 1 := fun ω => ω.2.2.2.2.2.2.2.2.2
    have hτ : ∀ (ω : S0) (τ : ℝ), 0 ≤ τ → τ < 1 →
        ω.1.2.2.2.1 + τ * (ω.1.2.2.2.2 - ω.1.2.2.2.1) ∈ Ico ω.1.2.2.2.1 ω.1.2.2.2.2 := by
      intro ω τ h0 h1
      have hd : 0 < ω.1.2.2.2.2 - ω.1.2.2.2.1 := sub_pos.2 (hlt ω)
      refine ⟨le_add_of_nonneg_right (mul_nonneg h0 hd.le), ?_⟩
      have h2 := mul_lt_mul_of_pos_right h1 hd
      linarith
    have hcont : ∀ (ω : S0) (S : Set ℝ), S ⊆ Icc 0 1 → ContinuousOn
        (fun τ => pos44 ω.1.1.2.2 (ω.1.2.2.2.1 + τ * (ω.1.2.2.2.2 - ω.1.2.2.2.1))) S := by
      intro ω S hS
      refine ContinuousOn.comp (g := pos44 ω.1.1.2.2)
        (f := fun τ => ω.1.2.2.2.1 + τ * (ω.1.2.2.2.2 - ω.1.2.2.2.1)) (t := Iio 1)
        (continuousOn_pos44 (htb ω)) (continuous_const.add
          (continuous_id.mul continuous_const)).continuousOn fun τ hτ' => ?_
      have h2 := mul_le_mul_of_nonneg_right (hS hτ').2 (sub_pos.2 (hlt ω)).le
      have h3 := hfin1 ω
      show ω.1.2.2.2.1 + τ * (ω.1.2.2.2.2 - ω.1.2.2.2.1) < 1
      linarith
    have mτ : ∀ τ : ℝ, Measurable fun ω : S0 =>
        ω.1.2.2.2.1 + τ * (ω.1.2.2.2.2 - ω.1.2.2.2.1) := fun τ =>
      hinc.add (measurable_const.mul (hfin.sub hinc))
    have he : {ω : S0 | ∀ t ∈ Ico ω.1.2.2.2.1 ω.1.2.2.2.2,
          pos44 ω.1.1.2.2 t ∈ gext44 ω.1.2.1 '' closedHalf 1 ∧
            pos44 ω.1.1.2.2 t ∉ gext44 ω.1.2.1 '' arc44}
        = {ω : S0 | ∀ τ ∈ Ico (0 : ℝ) 1, infDist (pos44 ω.1.1.2.2 (ω.1.2.2.2.1
              + τ * (ω.1.2.2.2.2 - ω.1.2.2.2.1))) (gext44 ω.1.2.1 '' closedHalf 1)
              ≤ (fun _ => (0 : ℝ)) τ} ∩
          ⋂ n : ℕ, {ω : S0 | ∀ τ ∈ Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1)),
            0 < infDist (pos44 ω.1.1.2.2 (ω.1.2.2.2.1
              + τ * (ω.1.2.2.2.2 - ω.1.2.2.2.1))) (gext44 ω.1.2.1 '' arc44)} := by
      ext ω
      simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
      have i1 := imcl ω _ (isCompact_closedHalf 1) h14 hE1ne
      have i2 := imcl ω _ isCompact_arc44 harc4 arc44_nonempty
      constructor
      · intro h
        refine ⟨fun τ hτ' => ?_, fun n τ hτ' => ?_⟩
        · exact ((i1 _).1 (h _ (hτ ω τ hτ'.1 hτ'.2)).1).le
        · have h1 : τ < 1 := hτ'.2.trans_lt (sub_lt_self _ (hsmall n))
          refine lt_of_le_of_ne infDist_nonneg fun h0 => ?_
          exact (h _ (hτ ω τ hτ'.1 h1)).2 ((i2 _).2 h0.symm)
      · rintro ⟨h1, h2⟩ t ht
        have hd : 0 < ω.1.2.2.2.2 - ω.1.2.2.2.1 := sub_pos.2 (hlt ω)
        set τ := (t - ω.1.2.2.2.1) / (ω.1.2.2.2.2 - ω.1.2.2.2.1) with hτ'
        have hτ0 : 0 ≤ τ := div_nonneg (sub_nonneg.2 ht.1) hd.le
        have hτ1 : τ < 1 := (div_lt_one hd).2 (by linarith [ht.2])
        have hτt : ω.1.2.2.2.1 + τ * (ω.1.2.2.2.2 - ω.1.2.2.2.1) = t := by
          rw [hτ', div_mul_cancel₀ _ hd.ne']
          ring
        constructor
        · have h3 := h1 τ ⟨hτ0, hτ1⟩
          rw [hτt] at h3
          exact (i1 _).2 (le_antisymm h3 infDist_nonneg)
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hτ1)
          have h3 := h2 n τ ⟨hτ0, by linarith⟩
          rw [hτt] at h3
          intro h4
          rw [(i2 _).1 h4] at h3
          exact lt_irrefl _ h3
    rw [he]
    refine (meas_forall_le44 (fun ω => (continuous_infDist_pt _).comp_continuousOn
        (hcont ω _ Ico_subset_Icc_self)) (fun _ => continuousOn_const)
      (fun τ _ => dm _ (isCompact_closedHalf 1) hE1ne h14 _ (mτ τ))
      fun _ _ => measurable_const).inter (MeasurableSet.iInter fun n => ?_)
    refine meas_forall_pos44 isCompact_Icc (fun ω => (continuous_infDist_pt _).comp_continuousOn
      (hcont ω _ (Icc_subset_Icc_right (sub_le_self _ (hsmall n).le))))
      fun τ _ => dm _ isCompact_arc44 arc44_nonempty harc4 _ (mτ τ)
  have m18 : MeasurableSet {ω : S0 |
      pos44 ω.1.1.2.2 ω.1.2.2.2.2 ∈ gext44 ω.1.2.1 '' arc44} := by
    have he : {ω : S0 | pos44 ω.1.1.2.2 ω.1.2.2.2.2 ∈ gext44 ω.1.2.1 '' arc44}
        = {ω : S0 | infDist (pos44 ω.1.1.2.2 ω.1.2.2.2.2) (gext44 ω.1.2.1 '' arc44) = 0} := by
      ext ω
      exact imcl ω _ isCompact_arc44 harc4 arc44_nonempty _
    rw [he]
    exact measurableSet_eq_fun (dm _ isCompact_arc44 arc44_nonempty harc4 _ hfin)
      measurable_const
  -- assembly
  have hS : {p : Data44 cM rM × Wit44 |
        Slot44 F e i uq q hr cP rP p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2}
      = Subtype.val '' {ω : S0 |
          Slot44 F e i uq q hr cP rP ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2.1 ω.1.2.2.2.2} := by
    ext p
    constructor
    · intro h
      exact ⟨⟨p, h.ta, h.tb, h.num⟩, h, rfl⟩
    · rintro ⟨ω, h, rfl⟩
      exact h
  rw [hS]
  refine MeasurableSet.subtype_image hS0m ?_
  have hE : {ω : S0 |
        Slot44 F e i uq q hr cP rP ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2.1 ω.1.2.2.2.2}
      = {ω : S0 | InjOn (phi44 hr ω.1.1.1) (closedBall cM rM)} ∩
        {ω : S0 | DifferentiableOn ℂ (phi44 hr ω.1.1.1) (ball cM rM)} ∩
        {ω : S0 | closedBall cP rP ⊆ phi44 hr ω.1.1.1 '' ball cM rM ∧
          InjOn (phi44 hr ω.1.1.1) (closedBall cM rM)} ∩
        {ω : S0 | MapsTo (gext44 ω.1.2.1) (closedHalf 4) (ball cM rM)} ∩
        {ω : S0 | MapsTo (phi44 hr ω.1.1.1 ∘ gext44 ω.1.2.1) (closedHalf 4) (ball cP rP)} ∩
        {ω : S0 | InjOn (gext44 ω.1.2.1) (closedHalf 4)} ∩
        {ω : S0 | DifferentiableOn ℂ (gext44 ω.1.2.1) (halfDisk 4)} ∩
        {ω : S0 | gext44 ω.1.2.1 0 = pos44 ω.1.1.2.1 ω.1.2.2.1} ∩
        {ω : S0 | gext44 ω.1.2.1 0 = pos44 ω.1.1.2.2 ω.1.2.2.2.1} ∩
        {ω : S0 | ∀ s ∈ Ico q ω.1.2.2.2.1,
          pos44 ω.1.1.2.2 s ∉ pos44 ω.1.1.2.1 '' Icc 0 uq} ∩
        {ω : S0 | ∀ z ∈ side44 e.opp 4,
          gext44 ω.1.2.1 z ∈ pos44 ω.1.1.2.1 '' Icc ω.1.2.2.1 uq} ∩
        {ω : S0 | ∀ z ∈ side44 e 4,
          gext44 ω.1.2.1 z ∈ pos44 ω.1.1.2.2 '' Icc 0 ω.1.2.2.2.1} ∩
        {ω : S0 | Disjoint (gext44 ω.1.2.1 '' halfDisk 4)
          (pos44 ω.1.1.2.1 '' Icc 0 1 ∪ pos44 ω.1.1.2.2 '' Icc 0 ω.1.2.2.2.1)} ∩
        {ω : S0 | EqOn (phi44 hr ω.1.1.1 ∘ gext44 ω.1.2.1)
          (F i (phi44 hr ω.1.1.1 '' (closedBall cM rM ∩
              (pos44 ω.1.1.2.1 '' Icc 0 uq ∪ pos44 ω.1.1.2.2 '' Icc 0 ω.1.2.2.2.1)) ∩
                closedBall cP rP) (phi44 hr ω.1.1.1 (pos44 ω.1.1.2.2 ω.1.2.2.2.1)))
          (halfDisk 4)} ∩
        {ω : S0 | MapsTo (gext44 ω.1.2.1) (closedHalf 2) IGBlueprint.H} ∩
        {ω : S0 | ∃ u : ℚ, ω.1.2.2.1 < u ∧ (u : ℝ) < 1 ∧
          ∀ z ∈ side44 e.opp 2, gext44 ω.1.2.1 z ∈ pos44 ω.1.1.2.1 '' Icc ω.1.2.2.1 u} ∩
        {ω : S0 | ∀ t ∈ Ico ω.1.2.2.2.1 ω.1.2.2.2.2,
          pos44 ω.1.1.2.2 t ∈ gext44 ω.1.2.1 '' closedHalf 1 ∧
            pos44 ω.1.1.2.2 t ∉ gext44 ω.1.2.1 '' arc44} ∩
        {ω : S0 | pos44 ω.1.1.2.2 ω.1.2.2.2.2 ∈ gext44 ω.1.2.1 '' arc44} := by
    ext ω
    simp only [mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.injM, h.difM⟩, h.sub, h.injM⟩, h.mapM⟩, h.mapP⟩, h.inj⟩, h.dif⟩,
        h.base_a⟩, h.base_b⟩, h.first⟩, h.front⟩, h.back⟩, h.off⟩, h.code⟩, h.up⟩, h.ahead⟩,
        h.exit⟩, h.last⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3, -⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
        h12⟩, h13⟩, h14'⟩, h15⟩, h16⟩, h17⟩, h18⟩
      exact ⟨ω.2.1, ω.2.2.1, ω.2.2.2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
        h14', h15, h16, h17, h18⟩
  rw [hE]
  exact ((((((((((((((((m1.inter m2).inter m3).inter m4).inter m5).inter m6).inter m7).inter
    m8).inter m9).inter m10).inter m11).inter m12).inter m13).inter m14).inter m15).inter
    m16).inter m17).inter m18

/-! ### The read -/

set_option maxHeartbeats 1000000 in
/-- For a fixed code the visible relation is the graph of a measurable partial function. -/
theorem read44 (k α β : ℝ) (e : Side) {F : Policy44} (hf : Borel44 F)
    (hFc : Cont44 F) (W : Window)
    {Ψ : Fld W → Curve × Curve} (hΨ : Measurable Ψ) {M P : Set ℂ} (hM : Box44 M) (hP : Box44 P)
    (i : ℕ) (uq q : ℚ) :
    ∃ (ok : Set (C(M, ℂ) × Fld W)) (obs : C(M, ℂ) × Fld W → Curve × Fld (hCap 2)),
      MeasurableSet ok ∧ Measurable obs ∧
      ∀ (φ : C(M, ℂ)) (w : Fld W) (o : Curve × Fld (hCap 2)),
        vrel44 F (ext44 M φ) e k β W M P i uq q (boundaryPassage k α (Ψ w).1)
          (boundaryPassage k β (Ψ w).2) w o ↔ (φ, w) ∈ ok ∧ obs (φ, w) = o := by
  obtain ⟨u1, v1, rM, hrMq, rfl⟩ := hM
  obtain ⟨u2, v2, rP, hrPq, rfl⟩ := hP
  set cM : ℂ := ⟨u1, v1⟩
  set cP : ℂ := ⟨u2, v2⟩
  have hr : (0 : ℝ) < rM := Rat.cast_pos.2 hrMq
  have hrP : (0 : ℝ) < rP := Rat.cast_pos.2 hrPq
  haveI : Nonempty (Fld (hCap 2)) := ⟨0⟩
  have d0 : Curve × Fld (hCap 2) :=
    (Curve.ofFun fun _ => pole, Classical.arbitrary _)
  by_cases hMW : closedBall cM (rM : ℝ) ⊆ points W
  swap
  · refine ⟨∅, fun _ => d0, MeasurableSet.empty, measurable_const, fun φ w o => ?_⟩
    refine ⟨fun h => absurd ?_ hMW, fun h => absurd h.1 (notMem_empty _)⟩
    obtain ⟨-, -, R, f, -, -, -, -, h5, -⟩ := h
    exact h5
  haveI : CompactSpace (closedBall cM (rM : ℝ)) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  haveI : CompactSpace (closedHalf 4) := isCompact_iff_compactSpace.1 (isCompact_closedHalf 4)
  set T : Set (Data44 cM rM × Wit44) := {p |
    Slot44 F e i uq q hr cP rP p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} with hT
  have hTm : MeasurableSet T := measurableSet_slot44 hf hFc e i uq q hr hrP
  haveI : StandardBorelSpace T := hTm.standardBorel
  set pr : T → Data44 cM rM := fun t => t.1.1 with hpr
  have hprm : Measurable pr := measurable_fst.comp measurable_subtype_coe
  have hpri : Function.Injective pr := by
    intro t t' h
    have h1 := t.2
    have h2 := t'.2
    change t.1.1 = t'.1.1 at h
    change Slot44 F e i uq q hr cP rP t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2 at h1
    change Slot44 F e i uq q hr cP rP t'.1.1 t'.1.2.1 t'.1.2.2.1 t'.1.2.2.2.1 t'.1.2.2.2.2 at h2
    rw [← h] at h2
    obtain ⟨e1, e2, e3, e4⟩ := slot_unique44 h1 h2
    refine Subtype.ext (Prod.ext h (Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))))
  have hemb : MeasurableEmbedding pr := hprm.measurableEmbedding hpri
  -- the outputs on the witnesses
  have hg : Measurable fun t : T => t.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)
  have hcb : Measurable fun t : T => t.1.1.2.2 :=
    measurable_fst.snd.snd.comp measurable_subtype_coe
  have hinc : Measurable fun t : T => t.1.2.2.2.1 :=
    measurable_snd.snd.snd.fst.comp measurable_subtype_coe
  have hfin : Measurable fun t : T => t.1.2.2.2.2 :=
    measurable_snd.snd.snd.snd.comp measurable_subtype_coe
  have mf : ∀ z, Measurable fun t : T => gext44 t.1.2.1 z := by
    intro z
    unfold gext44
    by_cases hz : z ∈ closedHalf 4
    · simp only [dif_pos hz]
      exact (continuous_eval_const (⟨z, hz⟩ : closedHalf 4)).measurable.comp hg
    · simp only [dif_neg hz]
      exact measurable_const
  have mseg : Measurable fun t : T => segOut44 t.1.2.1 t.1.1.2.2 t.1.2.2.2.1 t.1.2.2.2.2 := by
    haveI : Nonempty (closedHalf 1) := ⟨⟨0, zero_mem_closedHalf44 zero_le_one⟩⟩
    have hpt : Measurable pt := (OnePoint.continuous_coe : Continuous pt).measurable
    have h1 : Measurable fun (t : T) (n : ℕ) => pt (chartInv44 (closedHalf 1)
        (TopologicalSpace.denseSeq (closedHalf 1)) (gext44 t.1.2.1)
        (pos44 t.1.1.2.2 (t.1.2.2.2.1 + (decodeTime n : ℝ) * (t.1.2.2.2.2 - t.1.2.2.2.1)))) := by
      refine measurable_pi_iff.2 fun n => hpt.comp ?_
      exact measurable_chartInv44 (g := fun t : T => gext44 t.1.2.1) _ (fun z _ => mf z)
        (measurable_pos44 hcb (hinc.add (measurable_const.mul (hfin.sub hinc))))
    exact measurable_decodeCurve.comp h1
  have hslot : ∀ t : T, ∃ a' : ℂ → ℝ, ContinuousOn a' (halfDisk 2) ∧
      EqOn (argForm44 e (gext44 t.1.2.1) t.1.1.2.2 t.1.2.2.2.1) a' (halfDisk 2) := fun t =>
    (vrel_of_slot44 (k := k) (α := α) (β := β) hrP hMW t.2).1
  have h24' : halfDisk 2 ⊆ halfDisk 4 :=
    inter_subset_inter_right _ (ball_subset_ball (by norm_num))
  have hp2 : points (hCap 2) = halfDisk 2 := BankTest.points_hCap 2
  have mfld : Measurable fun p : Fld W × T => pullAdd (hCap 2) (gext44 p.2.1.2.1)
      (argOut44 k e p.2.1.2.1 p.2.1.1.2.2 p.2.1.2.2.2.1) p.1 := by
    refine N29_2.measurable_pullAdd_chartFamily (Ω := T) (U := W) (V := hCap 2)
      (fun t => gext44 t.1.2.1) (fun t => argOut44 k e t.1.2.1 t.1.1.2.2 t.1.2.2.2.1)
      (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun z _ => mf z) (fun t => ?_) fun z _ => ?_
    · rw [hp2]
      exact t.2.dif.mono h24'
    · rw [hp2]
      exact t.2.inj.mono ((halfDisk_sub44 2).trans (closedHalf_mono44 (by norm_num)))
    · rw [hp2]
      intro z hz
      refine hMW (ball_subset_closedBall (t.2.mapM ?_))
      exact closedHalf_mono44 (by norm_num) (halfDisk_sub44 2 hz)
    · rw [hp2]
      obtain ⟨a', ha', he⟩ := hslot t
      have h2 : ContinuousOn (fun z => -chi k * a' z) (halfDisk 2) := continuousOn_const.mul ha'
      refine h2.congr fun z hz => ?_
      show -chi k * _ = -chi k * a' z
      rw [he hz]
    · exact measurable_const.mul (measurable_argForm44 e mf hcb hinc z)
  have mout : Measurable fun p : T × Fld W =>
      (segOut44 p.1.1.2.1 p.1.1.1.2.2 p.1.1.2.2.2.1 p.1.1.2.2.2.2,
        fldOut44 k β e p.1.1.2.1 p.1.1.1.2.2 p.1.1.2.2.2.1 p.2) := by
    refine (mseg.comp measurable_fst).prodMk ?_
    have h2 : Measurable fun p : T × Fld W => ((shift p.2 (β * chi k), p.1) : Fld W × T) :=
      (N25_2.measurable_shiftMap.comp
        (measurable_snd.prodMk measurable_const)).prodMk measurable_fst
    exact Measurable.comp (g := fun p : Fld W × T => pullAdd (hCap 2) (gext44 p.2.1.2.1)
      (argOut44 k e p.2.1.2.1 p.2.1.1.2.2 p.2.1.2.2.2.1) p.1) mfld h2
  have hemb2 : MeasurableEmbedding (Prod.map pr (id : Fld W → Fld W)) :=
    hemb.prodMap MeasurableEmbedding.id
  obtain ⟨obs, hobs, hobse⟩ := hemb2.exists_measurable_extend mout fun _ => ⟨d0⟩
  have hmap : Measurable fun p : C(closedBall cM (rM : ℝ), ℂ) × Fld W =>
      ((p.1, (Ψ p.2).1, (Ψ p.2).2) : Data44 cM rM) :=
    measurable_fst.prodMk (((hΨ.comp measurable_snd).fst).prodMk ((hΨ.comp measurable_snd).snd))
  refine ⟨(fun p => (p.1, (Ψ p.2).1, (Ψ p.2).2)) ⁻¹' range pr,
    fun p => obs ((p.1, (Ψ p.2).1, (Ψ p.2).2), p.2),
    hmap hemb.measurableSet_range, hobs.comp (hmap.prodMk measurable_snd), fun φ w o => ?_⟩
  have hout : ∀ t : T, obs (pr t, w) = (segOut44 t.1.2.1 t.1.1.2.2 t.1.2.2.2.1 t.1.2.2.2.2,
      fldOut44 k β e t.1.2.1 t.1.1.2.2 t.1.2.2.2.1 w) := fun t => congrFun hobse (t, w)
  constructor
  · intro h
    obtain ⟨g, old, inc, fin, hs, ho⟩ := slot_of_vrel44 (x := (φ, (Ψ w).1, (Ψ w).2)) hr hrP h
    set t : T := ⟨((φ, (Ψ w).1, (Ψ w).2), g, old, inc, fin), hs⟩ with ht
    refine ⟨⟨t, rfl⟩, ?_⟩
    show obs (pr t, w) = o
    rw [hout t, ho]
  · rintro ⟨⟨t, ht⟩, ho⟩
    change pr t = (φ, (Ψ w).1, (Ψ w).2) at ht
    change obs ((φ, (Ψ w).1, (Ψ w).2), w) = o at ho
    have hs := t.2
    change Slot44 F e i uq q hr cP rP (pr t) t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2 at hs
    rw [ht] at hs
    have h1 := (vrel_of_slot44 (k := k) (α := α) (β := β) hrP hMW hs).2 w
    have h2 := hout t
    rw [ht] at h2
    have h3 : t.1.1 = (φ, (Ψ w).1, (Ψ w).2) := ht
    rw [h3] at h2
    rw [← ho, h2]
    exact h1

end IGBlueprint.Lib.N34_4
