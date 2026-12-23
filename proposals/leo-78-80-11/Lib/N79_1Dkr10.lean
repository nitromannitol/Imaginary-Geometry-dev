import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 9703 to 11160. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_S4clean
set_option autoImplicit false

/-! ## Block Q: the lines in the strip (igx-s4). Paper: board2/s4/q-lines.md -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines
open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3

/-- the data of `RefPath`, with the line joined after the stub read up to each of its times: it is the glued ray -/
def RefRuns (I : AnnularCut) (x : ℝ) (r : Radial) (A : Curve) : Prop :=
  ∃ τ : ℝ≥0, 0 < τ ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 τ) ∧ InjOn Pt (Icc 0 τ) ∧
    (∀ u ≤ τ, (Pt u).re ∈ Icc 0 x ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re)) ∧
    (∀ u ≤ τ, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re) ∧
    Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧ (A = Curve.ofFun fun s => pt (Pt (s.toNNReal * τ))) ∧
    ∀ u ∈ Ioc 0 τ, I.stub.join ((Curve.ofFun fun s => pt (Pt (s.toNNReal * u))).map (I.logPoint ∘ value)) =
      (gluedRay I r).prefixTo (I.time + u)

/-- the glued ray, read back in the strip and stopped at the level `x`, read at every time -/
theorem ref_curve_runs (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ r ∂radial p.q 0 (refWord p I),
      (G r).Simple ∧ (G r).start = I.start false ∧ (G r).finish ∈ I.strip ∧ (G r).trace ⊆ I.strip ∪ I.base ∧
      (G r).finish ∈ level x ∧ (G r).firstTime (level x) = 1 ∧
      (∃ t > I.time, I.stub.join ((G r).map (I.logPoint ∘ value)) = (gluedRay I r).prefixTo t) ∧
      RefRuns I x r (G r) := by
  have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hρ : -2 < p.ρ := by
    have := div_pos hr0 hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have hxw : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := (ref_ordered p I hp hI hs ht).2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  obtain ⟨hg, hst, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨α, hα, hanti, hαper, hαd, -, hlim⟩ := ref_edge I hI ht
  obtain ⟨hd, h1, hper, hinj, himg, hcpt, hmod, harg, hargOf⟩ := ref_read I hI ht
  have hUa := (IGBlueprint.Lib.N20_0.continuous_of_generated hg).1
  have hW0 : ∀ᵐ r ∂radial p.q 0 (refWord p I), r.W 0 = (refRay I).w I.time :=
    (IGBlueprint.Lib.N21_2Fin.ae_recip (q := p.q) (μ := 0) hρ hxw).mono fun r h => h.2.2.2.2.1
  have hb : ∀ᵐ r ∂radial p.q 0 (refWord p I), (gluedRay I r).generated ∧
      (∀ t ≤ I.time, (gluedRay I r).η t = (refRay I).η t) ∧ ((gluedRay I r).inward I.time).W = r.W := by
    have h := IGBlueprint.Lib.N79_1RefTail.ae_allGen_reciprocal (μ := 0) (w := (refRay I).w I.time)
      (v := refForce I) hp.1.1 hρ hxw
    refine (h.and hW0).mono fun r hr => ?_
    obtain ⟨hr, h0⟩ := hr
    have hU : Continuous (glued I r) := by
      unfold glued
      refine Continuous.if_le hUa (continuous_const.sub ((hr.cont.comp (continuous_real_toNNReal.comp
        (continuous_id.sub continuous_const))).sub continuous_const)) continuous_id continuous_const ?_
      rintro t rfl
      simp
    have heq : EqOn (refRay I).U (glued I r) (Iic I.time) := fun t h => (if_pos (show t ≤ I.time from h)).symm
    have hat : glued I r I.time = (refRay I).U I.time := if_pos le_rfl
    have hform : ∀ t, I.time ≤ t →
        glued I r t = glued I r I.time - (r.W (t - I.time).toNNReal - r.W 0) := by
      intro t htt
      rcases htt.eq_or_lt with rfl | htt
      · simp
      · rw [hat]; exact if_neg (not_le.2 htt)
    obtain ⟨g1, g2, -⟩ := IGBlueprint.Lib.N79_1Glue.generated_glue hU hg heq
      (IGBlueprint.Lib.N79_1RefTail.glue_tail hr hform) (X := fun _ => 0)
      (fun _ => ⟨le_rfl, by positivity⟩)
    refine ⟨g1, g2, funext fun u => ?_⟩
    have hwT : (gluedRay I r).w I.time = (refRay I).w I.time := by
      change -fracTurn (glued I r I.time) = -fracTurn ((refRay I).U I.time)
      rw [hat]
    have hu : (0 : ℝ) ≤ (u : ℝ) := u.2
    change (gluedRay I r).w I.time - (glued I r (I.time + u) - glued I r I.time) = r.W u
    rw [hwT, hform (I.time + u) (by linarith), add_sub_cancel_left, Real.toNNReal_coe, h0]
    ring
  have htip : ∀ᵐ r ∂radial p.q 0 (refWord p I), IGBlueprint.Lib.N23_1Fin.AllGen r.W ∧
      Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧
      Function.Injective (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧
      (∀ t : ℝ≥0, Complex.exp (Complex.I * IGBlueprint.Lib.N23_1.radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = α I.driver := by
    have h := IGBlueprint.Lib.N79_1RefTail.ae_tip_reciprocal (μ := 0) (w := (refRay I).w I.time)
      (v := refForce I) hp.1 hρ hxw
    refine (h.and hW0).mono fun r hr => ?_
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := hr
    exact ⟨a1, a2, a3, a4, a5, a6.trans hαd.symm⟩
  obtain ⟨G, hG, hae⟩ := IGBlueprint.Lib.N79_1RefCurve.ref_curve_path hg hx
    (rfl : I.openStrip = {w : ℂ | w.re ∈ Ioo 0 I.modulus}) hd h1 hper hinj himg hcpt hα hanti hαper harg hargOf
    hlim hmod (logPoint_cont I hI) (logPoint_domain I hI hg hst) (fun w _ => rfl) htip
  refine ⟨G, hG, (hae.and (htip.and hb)).mono fun r hr => ?_⟩
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, hcont, τ, hτ, Pt, hPc, hPi, hPu, hGe, hrun⟩, ⟨-, hcov, -, hexp, -⟩, g1, g2, g3⟩ := hr
  obtain ⟨t, htt, he⟩ := hcont (gluedRay I r) g1 g2 g3
  rw [← hst] at he
  refine ⟨r1, r2, r3, r4, r5, r6, ⟨t, htt, he⟩, τ, hτ, Pt, hPc, hPi, fun u hu => ⟨(hPu u hu).1, (hPu u hu).2.1⟩, ?_, hcov,
    hGe, fun u hu => by rw [hst]; exact hrun (gluedRay I r) g1 g2 g3 u hu.1 hu.2⟩
  intro u hu h1
  refine lt_of_le_of_ne (hPu u hu).1.1 fun h0 => ?_
  have h2 := ((hPu u hu).2.2 h0.symm).1
  rw [← hexp u, Complex.norm_exp] at h1
  simp [Complex.mul_re, h2] at h1

end IGBlueprint.QLines

end

end Part_S4clean

section Part_CutStopModulus
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### Root of CutStop: the named parts and the proof of the theorem from them -/
namespace IGBlueprint.CutRoute
open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N23_1 (radialCoverTip)

/-- the arc of the lifted line `Pt` up to the time `u` -/
def arcOf (Pt : ℝ≥0 → ℂ) (u : ℝ≥0) : Curve := Curve.ofFun fun s => pt (Pt (s.toNNReal * u))

/-- the part of `CutAt` that speaks of the arc and the new cut only -/
def Grown (I : AnnularCut) (A : Curve) (s : ℝ) (J : AnnularCut) : Prop :=
  J.outer = I.outer ∧ J.marked ∧ J.modulus = s ∧ J.time > I.time ∧
    I.stub.StrictPrefix J.stub ∧ J.stub = I.stub.join (A.map (I.logPoint ∘ value)) ∧ I.grownAlong A J

def LineData (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

/-- PART 1: the radial reference read back in the strip up to the level `x` (s4, `ref_line`, with small additions) -/
def LineAt (p : PairParameters) (I : AnnularCut) (x : ℝ) : Prop :=
  IsFiniteMeasure (radial p.q 0 (refWord p I)) ∧
  ∀ᵐ r ∂radial p.q 0 (refWord p I), ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ≥0∞) < r.life ∧ ∃ Pt : ℝ≥0 → ℂ,
    ContinuousOn Pt (Icc 0 T) ∧ InjOn Pt (Icc 0 T) ∧ Pt 0 = (I.driver : ℂ) * Complex.I ∧ (Pt T).re = x ∧
    (∀ u ≤ T, (Pt u).re ∈ Icc 0 x ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (radialCoverTip r.W u).re)) ∧
    (∀ u ≤ T, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re) ∧
    Continuous (radialCoverTip r.W) ∧ Continuous r.W ∧ (∀ u ≤ T, diskGenerated r.W u) ∧
    Driven I (arcOf Pt T)

/-- PART 2: the chart of the strip is continuous, and the value and the argument of the reference ray name one point -/
def StripChart (I : AnnularCut) : Prop :=
  ContinuousOn (stubMap I) I.openStrip ∧ ContinuousOn (refArg I) I.openStrip ∧
    InjOn (fun w => (stubMap I w, refArg I w)) I.openStrip

/-- PART 3: along a driven simple line the modulus of the grown cut falls continuously and strictly -/
def ModulusAlong (I : AnnularCut) : Prop := ∀ A : Curve, LineData I A → Driven I A →
  ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 1) ∧ StrictAntiOn m (Icc 0 1) ∧ m 0 = I.modulus ∧
    ∀ v ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo 0 I.modulus, ((∃ J, Grown I (A.part 0 v) s J) ↔ m v = s)

/-- PART 4: a line which comes near enough to the outer edge passes every modulus -/
def ReachAll (I : AnnularCut) : Prop := ∀ s ∈ Ioo 0 I.modulus, ∃ x ∈ Ioo 0 I.modulus, ∀ A : Curve,
  LineData I A → Driven I A → (∃ t ∈ unitInterval, x ≤ (value (A.run t)).re) →
    ∃ v ∈ Ioo (0 : ℝ) 1, ∃ J, Grown I (A.part 0 v) s J

/-- PART 5: "`J` is grown along `A` to the modulus `s`" is an analytic relation (res-w7's `GrowthAnalytic`) -/
def GrowthAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
    (Q : Set ((((AnnularCut × ℝ) × Curve) × AnnularCut) × Y)), MeasurableSet Q ∧
    ∀ (I J : AnnularCut) (s : ℝ) (A : Curve), I.marked → LineData I A →
      (I.growthCut A s J ↔ ∃ y, ((((I, s), A), J), y) ∈ Q)

/-! ### The chart of the strip (PART 2, proved) -/
section StripProof
open Real
open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3
open scoped Topology

/-- the tip clause of `marked`, as `refRay` uses it -/
def TipRead (I : AnnularCut) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ ReadsTip I e

theorem cut_fill {I : AnnularCut} {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) : I.fill = (e.domain I.time)ᶜ := by
  unfold AnnularCut.fill
  rw [hs, IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo hg]
  rfl

/-- What the lemmas of the strip ask of a marked cut. -/
theorem cut_data {I : AnnularCut} (hI : I.marked) {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) :
    reciprocalDisk (e.trace I.time) I.time (e.inv I.time) ∧
      Extended I.map (pt '' ringSet I.modulus) (I.outer.region ∩ e.domain I.time) ∧
      (e.domain I.time)ᶜ ⊆ I.outer.region ∧ ((e.domain I.time)ᶜ).Nonempty ∧
      I.region = I.outer.region ∩ e.domain I.time ∧ IsOpen I.outer.region ∧
      IsPreconnected I.outer.region ∧ pole ∉ I.outer.region ∧
      Extended I.outer.diskChart disc I.outer.region ∧
      I.outer.diskChart (pt 0) ∉ I.outer.region ∩ e.domain I.time ∧
      Tendsto (stripDisk I.modulus I.map I.outer.diskChart)
        (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 1) := by
  have hfill := cut_fill hg hs
  have hreg : I.region = I.outer.region ∩ e.domain I.time := by
    unfold AnnularCut.region
    rw [hfill, sdiff_eq, compl_compl]
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  have h0 : pt 0 ∈ (e.domain I.time)ᶜ := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact hfill ▸ h
  refine ⟨((hg I.time).2.2.2 I.time le_rfl).2.1.1, hreg ▸ hI.2.2.2.2.1, hfill ▸ hI.2.1,
    ⟨_, h0⟩, hreg, hc.1.2.1.1, hc.1.2.1.2.isPreconnected,
    pole_not_mem_region ho.1 _, hc, ?_, hI.2.2.2.2.2.2.2.2.1⟩
  rw [ho.2.2.1]
  exact fun h => h0 h.2

/-- The exterior chart of the stub read on the strip. -/
theorem ref_strip {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    DifferentiableOn ℂ (stubMap I) (strip I.modulus) ∧ (∀ w ∈ strip I.modulus, stubMap I w ≠ 0) ∧
      (∀ w ∈ strip I.modulus, ‖stubMap I w‖ < 1) ∧
      (∀ w ∈ strip I.modulus, stubMap I (w + (2 * π : ℝ) * Complex.I) = stubMap I w) ∧
      (∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus, stubMap I w = stubMap I w' →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) ∧
      (∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ strip I.modulus, stubMap I w = ζ) ∧
      (∀ ε > 0, ∃ r < 1, ∀ w ∈ strip I.modulus, ε ≤ w.re → ‖stubMap I w‖ ≤ r) ∧
      (∀ y : ℝ, Tendsto (fun w => ‖stubMap I w‖)
        (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 1)) ∧
      Tendsto (stubMap I) (𝓝[strip I.modulus] ((I.driver : ℂ) * Complex.I))
        (𝓝 (cis ((refRay I).w I.time))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨hf, hF, hK, hKne, hreg, hO, hOc, hpole, hc, -, h1⟩ := cut_data hI he.1 he.2.1
  obtain ⟨hGd, hG0, hGlt, hGper, hGinj, hGmod, hGann, hGr⟩ := exterior_read hm hf hF hO hOc hpole hK
    hKne hc h1 (fun w => (refRay I).jCoord I.time (logMap I.modulus I.map w)) rfl
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨-, hLpt, -, -, -⟩ := logMap_props hF hV
  have heq : EqOn (stubMap I) (fun w => (refRay I).jCoord I.time (logMap I.modulus I.map w))
      (strip I.modulus) := fun w hw => by
    show value ((refRay I).j I.time (I.logPoint w)) =
      value ((refRay I).j I.time (pt (logMap I.modulus I.map w)))
    rw [hLpt w hw]
    rfl
  have hsh {w : ℂ} (hw : w ∈ strip I.modulus) : w + (2 * π : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  refine ⟨hGd.congr heq, fun w hw => by rw [heq hw]; exact hG0 w hw,
    fun w hw => by rw [heq hw]; exact hGlt w hw,
    fun w hw => by rw [heq (hsh hw), heq hw]; exact hGper w hw,
    fun w hw w' hw' h => hGinj w hw w' hw' (by
      have h' := h
      rw [heq hw, heq hw'] at h'
      exact h'), ?_, ?_,
    fun y => (hGmod y).congr' (eventually_nhdsWithin_of_forall fun w hw => by beta_reduce; rw [heq hw]),
    he.2.2⟩
  · obtain ⟨r0, hr0, h⟩ := hGann
    refine ⟨r0, hr0, fun ζ h1 h2 => ?_⟩
    obtain ⟨w, hw, hwz⟩ := h ζ h1 h2
    exact ⟨w, hw, (heq hw).trans hwz⟩
  · intro ε hε
    obtain ⟨r, hr, h⟩ := hGr ε hε
    exact ⟨r, hr, fun w hw hwe => by rw [heq hw]; exact h w hw hwe⟩

/-- The angles of the exterior chart of the stub along the strip. -/
theorem ref_data {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    ∃ α : ℝ → ℝ, Continuous α ∧ StrictAnti α ∧ (∀ y, α (y + 2 * π) = α y - 2 * π) ∧
      α I.driver = (refRay I).w I.time ∧ refForce I = α I.force ∧
      (∀ y : ℝ, Tendsto (stubMap I) (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (cis (α y)))) ∧
      (ContinuousOn (refArg I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, ArgOf (refArg I w) (stubMap I w)) ∧
        InnerProductSpace.HarmonicOnNhd (refArg I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, refArg I (w + (2 * π : ℝ) * Complex.I) = refArg I w - 2 * π) ∧
        ∀ y : ℝ, Tendsto (refArg I) (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (α y))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hFd, h0, hlt, hper, hinj, -, -, hmod, htip⟩ := ref_strip hI ht
  obtain ⟨α, hαc, hαa, hαp, hαd, hαF, haex, ha⟩ := arg_data hm (F := stubMap I) hFd h0 hlt hper
    hinj hmod (driver := I.driver) (wt := (refRay I).w I.time) htip
  have hasp : ContinuousOn (refArg I) (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, ArgOf (refArg I w) (stubMap I w)) ∧
      Tendsto (refArg I) (𝓝[strip I.modulus] ((I.driver : ℂ) * Complex.I))
        (𝓝 ((refRay I).w I.time)) := Classical.epsilon_spec haex
  obtain ⟨hah, hap, hal, -⟩ := ha (refArg I) hasp.1 hasp.2.1 hasp.2.2
  have := neBot_left hm I.force
  exact ⟨α, hαc, hαa, hαp, hαd, (hal I.force).limUnder_eq, hαF, ⟨hasp.1, hasp.2.1, hah, hap, hal⟩⟩

/-- PART 2 is true of every marked cut. -/
theorem stripChart_marked (I : AnnularCut) (hI : I.marked) : StripChart I := by
  have ht : TipRead I := hI.2.2.2.2.2.2.2.1
  obtain ⟨hd, -, -, -, hinj, -, -, -, -⟩ := ref_strip hI ht
  obtain ⟨-, -, -, -, -, -, -, ⟨hac, -, -, hap, -⟩⟩ := ref_data hI ht
  refine ⟨hd.continuousOn, hac, fun w hw w' hw' h => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨j, hj⟩ := hinj w hw w' hw' h1
  have hmem : ∀ (w : ℂ), w ∈ I.openStrip → ∀ k : ℤ, w + (k * (2 * π) : ℝ) * Complex.I ∈ I.openStrip := by
    intro w hw k
    have e : (w + (k * (2 * π) : ℝ) * Complex.I).re = w.re := by simp
    show (w + (k * (2 * π) : ℝ) * Complex.I).re ∈ Ioo 0 I.modulus
    rw [e]; exact hw
  have hper : ∀ k : ℤ, refArg I (w + (k * (2 * π) : ℝ) * Complex.I) = refArg I w - k * (2 * π) := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      have e : w + ((((n : ℤ) + 1 : ℤ) : ℝ) * (2 * π) : ℝ) * Complex.I
          = (w + ((((n : ℤ)) : ℝ) * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I := by
        push_cast; ring
      rw [e, hap _ (hmem w hw _), ih]
      push_cast; ring
    | pred n ih =>
      have e : (w + ((((-(n : ℤ) - 1 : ℤ)) : ℝ) * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I
          = w + ((((-(n : ℤ) : ℤ)) : ℝ) * (2 * π) : ℝ) * Complex.I := by
        push_cast; ring
      have h' := hap _ (hmem w hw (-(n : ℤ) - 1))
      rw [e, ih] at h'
      push_cast at h' ⊢
      linarith
  have h3 : refArg I w - j * (2 * π) = refArg I w := by
    rw [← hper j, ← hj]; exact h2.symm
  have h4 : (j : ℝ) * (2 * π) = 0 := by linarith
  rw [hj, h4]; simp

end StripProof

/-! ### Arcs of an injective lifted line -/
lemma arc_facts {Pt : ℝ≥0 → ℂ} {T u : ℝ≥0} (hc : ContinuousOn Pt (Icc 0 T)) (hinj : InjOn Pt (Icc 0 T))
    (hu : 0 < u) (huT : u ≤ T) :
    (arcOf Pt u).Simple ∧ (arcOf Pt u).start = pt (Pt 0) ∧ (arcOf Pt u).finish = pt (Pt u) ∧
      (arcOf Pt u).trace = (fun w => pt (Pt w)) '' Icc 0 u ∧
      ∃ c : ℝ → ℝ≥0, (∀ w ∈ Ioo (0 : ℝ) 1, c w ∈ Ioo 0 u ∧ (arcOf Pt u).part 0 w = arcOf Pt (c w)) ∧
        StrictMonoOn c (Ioo 0 1) ∧ ∀ u' ∈ Ioo 0 u, ∃ w ∈ Ioo (0 : ℝ) 1, c w = u' := by
  have hmaps : MapsTo (fun v : ℝ => v.toNNReal * u) unitInterval (Icc 0 T) := fun v hv => by
    refine ⟨zero_le, le_trans ?_ huT⟩
    exact mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hv.2)
  set g : ℝ → Sph := fun v => pt (Pt (v.toNNReal * u)) with hg
  have hgc : ContinuousOn g unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn
      (hc.comp (continuous_real_toNNReal.mul continuous_const).continuousOn hmaps)
  have hgi : InjOn g unitInterval := by
    intro a ha b hb h
    have h1 : a.toNNReal * u = b.toNNReal * u := hinj (hmaps ha) (hmaps hb) (OnePoint.coe_injective h)
    have h2 := mul_right_cancel₀ hu.ne' h1
    have h3 := congrArg (fun z : ℝ≥0 => (z : ℝ)) h2
    simpa [Real.coe_toNNReal a ha.1, Real.coe_toNNReal b hb.1] using h3
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_5.run_param hgc hgi
  have harc : arcOf Pt u = Curve.ofFun g := rfl
  have hφ0 : φ 0 = 0 := by
    refine le_antisymm ?_ unitInterval.nonneg'
    have h := φ.monotone (unitInterval.nonneg' (t := φ.symm 0))
    rwa [φ.apply_symm_apply] at h
  have hφ1 : φ 1 = 1 := by
    refine le_antisymm unitInterval.le_one' ?_
    have h := φ.monotone (unitInterval.le_one' (t := φ.symm 1))
    rwa [φ.apply_symm_apply] at h
  have hrun : ∀ t : unitInterval, (arcOf Pt u).run t = g (φ t) := fun t => by rw [harc]; exact hφ t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb h
    rw [hrun ⟨a, ha⟩, hrun ⟨b, hb⟩] at h
    have h1 := hgi (φ ⟨a, ha⟩).2 (φ ⟨b, hb⟩).2 h
    exact congrArg Subtype.val (φ.injective (Subtype.ext h1))
  · have h := hrun 0
    rw [hφ0] at h
    simpa [Curve.start, hg] using h
  · have h := hrun 1
    rw [hφ1] at h
    simpa [Curve.finish, hg] using h
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hrun ⟨t, ht⟩]
      set a : ℝ := (φ ⟨t, ht⟩ : ℝ) with ha
      have haI : a ∈ unitInterval := (φ ⟨t, ht⟩).2
      exact ⟨a.toNNReal * u, ⟨zero_le, mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 haI.2)⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hwu : ((w / u : ℝ≥0) : ℝ) ∈ unitInterval :=
        ⟨NNReal.coe_nonneg _, by exact_mod_cast div_le_one_of_le₀ hw.2 zero_le⟩
      set t := φ.symm ⟨_, hwu⟩ with ht
      refine ⟨(t : ℝ), t.2, ?_⟩
      rw [hrun t, ht, φ.apply_symm_apply]
      simp only [hg, Real.toNNReal_coe]
      rw [div_mul_cancel₀ w hu.ne']
  · set c : ℝ → ℝ≥0 := fun w => (φ (projIcc 0 1 zero_le_one w) : ℝ).toNNReal * u with hcdef
    have hcw : ∀ w (hw : w ∈ Ioo (0 : ℝ) 1), c w = (φ ⟨w, Ioo_subset_Icc_self hw⟩ : ℝ).toNNReal * u := by
      intro w hw
      simp only [hcdef]
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hw)]
    have hpos : ∀ w (hw : w ∈ Ioo (0 : ℝ) 1), (φ ⟨w, Ioo_subset_Icc_self hw⟩ : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      intro w hw
      have h0 : (0 : unitInterval) < ⟨w, Ioo_subset_Icc_self hw⟩ := hw.1
      have h1 : (⟨w, Ioo_subset_Icc_self hw⟩ : unitInterval) < 1 := hw.2
      have h0' := φ.strictMono h0
      have h1' := φ.strictMono h1
      rw [hφ0] at h0'
      rw [hφ1] at h1'
      exact ⟨h0', h1'⟩
    refine ⟨c, fun w hw => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hcw w hw]
      have h := hpos w hw
      refine ⟨mul_pos (Real.toNNReal_pos.2 h.1) hu, ?_⟩
      exact mul_lt_of_lt_one_left hu (Real.toNNReal_lt_one.2 h.2)
    · have hrs : (0 : unitInterval) < ⟨w, Ioo_subset_Icc_self hw⟩ := hw.1
      have h := IGBlueprint.Lib.N27_5.part_ofFun_param hgc hφ hrs
      rw [harc]
      refine h.trans (IGBlueprint.Lib.N1_2.ofFun_congr fun t ht => ?_)
      have h0 : ((φ 0 : unitInterval) : ℝ) = 0 := by rw [hφ0]; rfl
      simp only [hg, h0, zero_add, sub_zero]
      rw [hcw w hw, Real.toNNReal_mul (hpos w hw).1.le]
      congr 2
      ring
    · intro a ha b hb hab
      rw [hcw a ha, hcw b hb]
      have h : φ ⟨a, Ioo_subset_Icc_self ha⟩ < φ ⟨b, Ioo_subset_Icc_self hb⟩ := φ.strictMono hab
      exact mul_lt_mul_of_pos_right ((Real.toNNReal_lt_toNNReal_iff (hpos b hb).1).2 h) hu
    · intro u' hu'
      have hv : ((u' / u : ℝ≥0) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨by exact_mod_cast div_pos hu'.1 hu, ?_⟩
        exact_mod_cast (div_lt_one hu).2 hu'.2
      set t := φ.symm ⟨_, Ioo_subset_Icc_self hv⟩ with ht
      have ht0 : (0 : unitInterval) < t := by
        have h : φ 0 < φ t := by
          rw [hφ0, ht, φ.apply_symm_apply]
          exact hv.1
        exact φ.lt_iff_lt.1 h
      have ht1 : t < 1 := by
        have h : φ t < φ 1 := by
          rw [hφ1, ht, φ.apply_symm_apply]
          exact hv.2
        exact φ.lt_iff_lt.1 h
      have htm : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
      refine ⟨t, htm, ?_⟩
      rw [hcw _ htm]
      have e : (⟨(t : ℝ), Ioo_subset_Icc_self htm⟩ : unitInterval) = t := Subtype.ext rfl
      rw [e, ht, φ.apply_symm_apply]
      simp only [Real.toNNReal_coe]
      rw [div_mul_cancel₀ u' hu.ne']

/-! ### The tip is inside the disk at a dense set of times -/
lemma tip_dense {W : Angle} {a b : ℝ≥0} (hab : a < b) (hgen : ∀ u ≤ b, diskGenerated W u)
    (hc : ContinuousOn (radialTip W) (Icc 0 b)) : ∃ u ∈ Ioo a b, ‖radialTip W u‖ < 1 := by
  by_contra h
  push Not at h
  have hb : 1 ≤ ‖radialTip W b‖ := by
    have hsub : Ioo a b ⊆ Icc 0 b := fun u hu => ⟨zero_le, hu.2.le⟩
    have hmem : b ∈ closure (Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact right_mem_Icc.2 hab.le
    have hcw : ContinuousWithinAt (fun u => ‖radialTip W u‖) (Ioo a b) b :=
      ((hc b ⟨zero_le, le_rfl⟩).mono hsub).norm
    have : (𝓝[Ioo a b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun u hu => h u hu)
  have himg : D \ radialTip W '' Icc 0 b = D \ radialTip W '' Icc 0 a := by
    ext z
    refine and_congr_right fun hz => not_congr ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u, ⟨hu.1, ?_⟩, rfl⟩
      by_contra hau
      rw [not_le] at hau
      have h1 : 1 ≤ ‖radialTip W u‖ := by
        rcases hu.2.lt_or_eq with h2 | h2
        · exact h u ⟨hau, h2⟩
        · rw [h2]; exact hb
      have h3 : ‖radialTip W u‖ < 1 := by simpa [D] using hz
      exact absurd h1 (not_le.2 h3)
    · exact fun hz' => image_mono (Icc_subset_Icc_right hab.le) hz'
  have e : radialDomain W b = radialDomain W a := by
    rw [(hgen b le_rfl).2.2.2.2.2, (hgen a hab.le).2.2.2.2.2, himg]
  exact IGBlueprint.Lib.N36_3.radialDomain_ne (hgen a hab.le) (hgen b le_rfl) hab e

lemma Icc_subset_closure_of_dense {P : ℝ≥0 → Prop} {t : ℝ≥0} (ht : 0 < t)
    (h : ∀ a b : ℝ≥0, a < b → b ≤ t → ∃ u ∈ Ioo a b, P u) : Icc 0 t ⊆ closure {u | u ∈ Icc 0 t ∧ P u} := by
  have h1 : Ioo 0 t ⊆ closure {u | u ∈ Icc 0 t ∧ P u} := by
    intro y hy
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨c, hc, hcV⟩ := exists_Ico_subset_of_mem_nhds hV ⟨t, hy.2⟩
    obtain ⟨u, hu, hPu⟩ := h y (min c t) (lt_min hc hy.2) (min_le_right _ _)
    exact ⟨u, hcV ⟨hu.1.le, hu.2.trans_le (min_le_left _ _)⟩,
      ⟨zero_le, hu.2.le.trans (min_le_right _ _)⟩, hPu⟩
  calc Icc 0 t = closure (Ioo 0 t) := (closure_Ioo ht.ne).symm
    _ ⊆ _ := closure_minimal h1 isClosed_closure

/-! ### The driver up to a time, read from its rational values -/
def extW (z : ℚ≥0 → ℝ) (v : ℝ≥0) : ℝ := liminf (fun n : ℕ => z ((⌊(v : ℝ) * n⌋₊ : ℚ≥0) / n)) atTop

lemma measurable_extW : Measurable extW :=
  Measurable.of_eval fun _ => Measurable.liminf fun _ => measurable_pi_apply _

lemma extW_eq {W : ℝ≥0 → ℝ} (hW : Continuous W) (t : ℝ≥0) :
    extW (fun q => W (min t q)) = fun v => W (min t v) := by
  funext v
  have h : Tendsto (fun n : ℕ => (((⌊(v : ℝ) * n⌋₊ : ℚ≥0) / n : ℚ≥0) : ℝ≥0)) atTop (𝓝 v) := by
    rw [← NNReal.tendsto_coe]
    have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) v.coe_nonneg).comp tendsto_natCast_atTop_atTop
    refine h1.congr fun n => ?_
    simp
  exact Tendsto.liminf_eq (((hW.comp (continuous_const.min continuous_id)).tendsto v).comp h)

/-! ### The arc as a continuous map, and the rational parameters -/
abbrev Ipar := unitInterval

def curveOf (g : C(Ipar, ℂ)) : Curve :=
  Curve.ofRaw ((⟨fun z => pt z, OnePoint.continuous_coe⟩ : C(ℂ, Sph)).comp g)

attribute [-instance] IGBlueprint.curveTopology in
lemma measurable_ofRaw16 : Measurable (Curve.ofRaw : RawCurve → Curve) := by
  let _ : MetricSpace Sph := IGBlueprint.Lib.CurveBorel.sphMetric
  borelize RawCurve
  exact IGBlueprint.Lib.CurveBorel.continuous_ofRaw.measurable

lemma measurable_curveOf : Measurable curveOf := by
  exact measurable_ofRaw16.comp (ContinuousMap.continuous_postcomp _).measurable

lemma curveOf_eq_arcOf {Pt : ℝ≥0 → ℂ} {u : ℝ≥0} {g : C(Ipar, ℂ)}
    (hg : ∀ s : Ipar, g s = Pt ((s : ℝ).toNNReal * u)) : curveOf g = arcOf Pt u := by
  set G : RawCurve := (⟨fun z => pt z, OnePoint.continuous_coe⟩ : C(ℂ, Sph)).comp g with hG
  have h1 : ∀ s : Ipar, G s = pt (Pt ((s : ℝ).toNNReal * u)) := fun s => by
    rw [hG]; exact congrArg (fun z => pt z) (hg s)
  have h2 := Classical.epsilon_spec (p := fun q : RawCurve => ∀ s : Ipar, q s = pt (Pt ((s : ℝ).toNNReal * u)))
    ⟨G, h1⟩
  unfold curveOf arcOf Curve.ofFun
  rw [← hG]
  congr 1
  ext s
  rw [h2 s, h1 s]

abbrev QPar := {s : ℚ // (s : ℝ) ∈ unitInterval}

def qpar (s : QPar) : Ipar := ⟨(s.1 : ℝ), s.2⟩

lemma dense_qpar : DenseRange qpar := by
  refine Metric.denseRange_iff.2 fun x e he => ?_
  have h : max 0 ((x : ℝ) - e) < min 1 ((x : ℝ) + e) := by
    refine max_lt (lt_min zero_lt_one ?_) (lt_min ?_ ?_)
    · linarith [x.2.1]
    · linarith [x.2.2]
    · linarith
  obtain ⟨s, h1, h2⟩ := exists_rat_btwn h
  have hs : (s : ℝ) ∈ unitInterval :=
    ⟨(le_max_left _ _).trans h1.le, h2.le.trans (min_le_left _ _)⟩
  refine ⟨⟨s, hs⟩, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
  have h3 := (le_max_right _ _).trans_lt h1
  have h4 := h2.trans_le (min_le_right _ _)
  change (x : ℝ) - s < e ∧ (s : ℝ) - x < e
  constructor <;> linarith

end IGBlueprint.CutRoute

end

end Part_CutStopModulus

end
