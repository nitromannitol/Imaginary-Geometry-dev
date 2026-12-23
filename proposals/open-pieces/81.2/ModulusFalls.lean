import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N7_3FinWallB
import IGBlueprint.Lib.N79_1Falls
import IGBlueprint.Lib.N27_3FinCode
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N79_1Retrace
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.WindSwapBase
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N47_3FinCrv






/-! ## Block Q: a growth cut is determined by (cut, line, level) (igc-c3)

Above this line: `board2/x2/Joint3.lean` (f8b9fec27be3), data sections (same definitions; the part already in `S77OrderedData` left out, `∂ R` spaced). `Driven` is the clause of
`board2/s4/QLinesRoot.lean`. Open pieces: `modulus_falls`, `tip_one`, `force_one`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.QGrow

open IGBlueprint

def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

/-- what `lineBefore` says of the curve alone -/
def LineData (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

/-- the cut after the piece `B` has the stub of `I` continued by `B` -/
def stubAfter (I : AnnularCut) (B : Curve) : Curve := I.stub.join (B.map (I.logPoint ∘ value))



/-- the two arm conditions of `grownAlong`, for the force mark `F` -/
def Arms (I J : AnnularCut) (B : Curve) (Φ : ℂ → ℂ) (F : ℝ) : Prop :=
  (∀ y ∈ Icc J.driver F, ∃ z, pt z ∈ (I.pieces B true).1.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y * Complex.I)) (𝓝 z)) ∧
    ∀ y ∈ Icc F (J.driver + fullTurn), ∃ z, pt z ∈ (I.pieces B true).2.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y * Complex.I)) (𝓝 z)


open Metric Complex IGBlueprint.Lib.N79_1RingEdge

/-- The trace of the stub of a marked cut. -/
theorem stub_facts (I : AnnularCut) (hI : I.marked) : ∃ S : Set ℂ, I.stub.trace = pt '' S ∧ (0 : ℂ) ∈ S := by
  obtain ⟨e, hg, he⟩ := hI.2.2.2.2.2.2.2.1
  have hgeo := hg I.time
  refine ⟨e.trace I.time, ?_, mem_insert _ _⟩
  rw [he.1, IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo hgeo, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw,
    IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw]
  rfl

theorem pole_notin_outer (I : AnnularCut) (hI : I.marked) : pole ∉ I.outer.region := by
  intro h
  have h1 := connectedComponentIn_subset _ _ h
  apply h1
  left
  have hf := hI.1.1
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, hf⟩

/-- The disk chart of the outer region in coordinates. -/
theorem chart_facts (I : AnnularCut) (hI : I.marked) :
    DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) ∧ InjOn (localCoord I.outer.diskChart) (ball 0 1) ∧
      localCoord I.outer.diskChart 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z)) ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region ∧
      (∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (localCoord I.outer.diskChart '' s)) := by
  have hg := hI.1
  have hu : IsUniformization I.outer.diskChart disc I.outer.region := hg.2.2.2.1.1
  have h0 : I.outer.diskChart (pt 0) = pt 0 := hg.2.2.1
  have hd : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => ⟨z, hz, rfl⟩
  have hm : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ hu.2.2.1.mapsTo (hd z hz))
  have hv : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hm z hz)
    show _ = pt (value (I.outer.diskChart (pt z)))
    rw [← hw]
    rfl
  have hdiff : DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) := fun z hz =>
    (hu.2.2.2.2 z (hd z hz) (hm z hz)).differentiableWithinAt
  have hinj : InjOn (localCoord I.outer.diskChart) (ball 0 1) := by
    intro a ha b hb e
    have h1 : I.outer.diskChart (pt a) = I.outer.diskChart (pt b) := by rw [hv a ha, hv b hb, e]
    exact OnePoint.coe_injective (hu.2.2.1.injOn (hd a ha) (hd b hb) h1)
  have himg : pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region := by
    rw [image_image, ← hu.2.2.1.image_eq]
    show _ = I.outer.diskChart '' (pt '' ball 0 1)
    rw [image_image]
    exact image_congr fun z hz => (hv z hz).symm
  refine ⟨hdiff, hinj, ?_, hv, himg, ?_⟩
  · show value (I.outer.diskChart (pt 0)) = 0
    rw [h0]
    rfl
  · intro s hs hso
    have han : AnalyticOnNhd ℂ (localCoord I.outer.diskChart) (ball 0 1) := hdiff.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have a : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have b : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      exact absurd (hinj a b ((hc 0 a).trans (hc _ b).symm)) (by norm_num)
    · exact h s hs hso

/-- The hole of a marked cut. -/
theorem hole_facts (I : AnnularCut) (hI : I.marked) :
    IsCompact (pt ⁻¹' I.fill) ∧ pt ⁻¹' I.fill ⊆ localCoord I.outer.diskChart '' ball 0 1 ∧ (pt ⁻¹' I.fill).Nonempty ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) = I.region := by
  obtain ⟨-, -, -, -, himg, -⟩ := chart_facts I hI
  have hfill := hI.2.1
  have hfc := hI.2.2.1
  have hpole : pole ∉ I.fill := fun h => pole_notin_outer I hI (hfill h)
  obtain ⟨S, hS, h0S⟩ := stub_facts I hI
  have hsub : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  refine ⟨?_, ?_, ⟨0, hsub (hS ▸ mem_image_of_mem _ h0S)⟩, ?_⟩
  · refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun p hp => ?_
    exact OnePoint.ne_infty_iff_exists.1 fun h => hpole ((show p = pole from h) ▸ hp)
  · intro z hz
    have := hfill hz
    rw [← himg] at this
    obtain ⟨w, hw, e⟩ := this
    exact OnePoint.coe_injective e ▸ hw
  · show _ = I.outer.region \ I.fill
    rw [← himg]
    ext p
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨mem_image_of_mem _ h1, h2⟩
    · rintro ⟨⟨z, hz, rfl⟩, h2⟩
      exact ⟨z, ⟨hz, h2⟩, rfl⟩

/-- A point of the fill in the closure of the region lies on the stub. -/
theorem fill_closure (I : AnnularCut) (hI : I.marked) {x : ℂ} (hx : pt x ∈ I.fill)
    (hc : x ∈ closure (pt ⁻¹' I.region)) : pt x ∈ I.stub.trace := by
  by_contra h
  have hcl : IsClosed (pt ⁻¹' I.stub.trace) := ((IGBlueprint.Lib.N27_3Fin.isCompact_trace I.stub).isClosed).preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x h
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hc ε hε
  have hyb : y ∈ ball x ε := by rwa [mem_ball, dist_comm]
  have hy2 : pt y ∈ connectedComponentIn I.stub.traceᶜ pole := by
    by_contra h'
    exact hy.2 h'
  have hsub : pt '' ball x ε ⊆ I.stub.traceᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hb hw
  have h1 : pt '' ball x ε ⊆ connectedComponentIn I.stub.traceᶜ (pt y) :=
    (((convex_ball x ε).isPreconnected).image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hyb) hsub
  rw [← connectedComponentIn_eq hy2] at h1
  exact hx (h1 (mem_image_of_mem _ (mem_ball_self hε)))

/-- The map of the strip coordinate of a marked cut. -/
structure StripFacts (I : AnnularCut) : Prop where
  cont : ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus}
  mem : ∀ w ∈ strip I.modulus, I.logPoint w ∈ I.region
  edge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace
  fin : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.logPoint w ≠ pole
  diff : DifferentiableOn ℂ (fun w => value (I.logPoint w)) (strip I.modulus)
  inj : ∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus,
    (value (I.logPoint w) = value (I.logPoint w') ↔ ∃ n : ℤ, w' = w + n * τ)
  per : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w
  surj : ∀ p ∈ I.region, ∃ w ∈ strip I.modulus, I.logPoint w = p

theorem strip_facts (I : AnnularCut) (hI : I.marked) : StripFacts I := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hfit := hI.2.2.2.2.2.2.2.2
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts I hI
  set m := I.modulus with hmdef
  set g : ℂ → Sph := fun z => I.map (pt z) with hgdef
  have hring : AnnularCut.ring m = IGBlueprint.Lib.N79_1RingEdge.ring m := rfl
  have hrm : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, pt z ∈ pt '' AnnularCut.ring m := fun z hz => ⟨z, hz, rfl⟩
  have hreg : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ∈ I.region := fun z hz => hext.1.2.2.1.mapsTo (hrm z hz)
  have hnp : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ (hreg z hz).1)
  have hgc : ContinuousOn g (closure (IGBlueprint.Lib.N79_1RingEdge.ring m)) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have hgi : InjOn g (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro a ha b hb e
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn (hrm a ha) (hrm b hb) e)
  have hgim : g '' IGBlueprint.Lib.N79_1RingEdge.ring m
      = pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) := by
    rw [hKimg, ← hext.1.2.2.1.image_eq, hring, image_image]
  set G : ℂ → ℂ := fun z => value (g z) with hGdef
  have hgG : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z = pt (G z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp z hz)
    show g z = pt (value (g z))
    rw [← hw]
    rfl
  have hro : IsOpen (IGBlueprint.Lib.N79_1RingEdge.ring m) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hGd : DifferentiableOn ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := fun z hz =>
    (hext.1.2.2.2.2 z (hrm z hz) (hnp z hz)).differentiableWithinAt
  have hrne : ∃ a ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, ∃ b ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, a ≠ b := by
    set r : ℝ := Real.exp (-(m / 2)) with hr
    have h1 : Real.exp (-m) < r := Real.exp_lt_exp.2 (by linarith)
    have h2 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h0 : 0 < r := Real.exp_pos _
    have hn : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg h0.le]
    refine ⟨r, ⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩, -r,
      ⟨by rw [norm_neg, hn]; exact h1, by rw [norm_neg, hn]; exact h2⟩, fun e => ?_⟩
    have := congrArg re e
    simp at this
    linarith
  have hgo : ∀ s ⊆ IGBlueprint.Lib.N79_1RingEdge.ring m, IsOpen s → IsOpen (g '' s) := by
    intro s hs hso
    have e : g '' s = pt '' (G '' s) := by
      rw [image_image]; exact image_congr fun z hz => hgG z (hs hz)
    rw [e]
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    have han : AnalyticOnNhd ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := hGd.analyticOnNhd hro
    rcases han.is_constant_or_isOpen (isPreconnected_annulus (Real.exp_pos _).le) with ⟨c, hc⟩ | h
    · obtain ⟨a, ha, b, hb, hab⟩ := hrne
      exact absurd (hgi ha hb (by rw [hgG a ha, hgG b hb, hc a ha, hc b hb])) hab
    · exact h s hs hso
  -- the outer edge
  have hcl : ∀ w : ℂ, w.re ∈ Icc 0 m → w ∈ closure (strip m) := by
    intro w hw
    have e : strip m = re ⁻¹' Ioo 0 m := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
    exact hw
  have hexp : ∀ w ∈ strip m, exp (w - m) ∈ IGBlueprint.Lib.N79_1RingEdge.ring m := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hw.1]
    · rw [norm_exp]; apply Real.exp_lt_one_iff.2; simp; linarith [hw.2]
  have hexpc : ∀ w : ℂ, w.re ∈ Icc 0 m → exp (w - m) ∈ closure (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro w hw
    have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    have h1 := image_closure_subset_closure_image hc (mem_image_of_mem (fun w : ℂ => exp (w - m)) (hcl w hw))
    exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hexp w hw) h1
  have hout : ∀ ρ < (1 : ℝ), ∀ r < (1 : ℝ), ∃ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, r < ‖z‖ ∧
      g z ∈ pt '' (localCoord I.outer.diskChart '' {ζ : ℂ | ρ < ‖ζ‖ ∧ ‖ζ‖ < 1}) := by
    intro ρ hρ r hr
    have hne : (𝓝[strip m] (m : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      exact hcl _ (by simp [hm.le])
    have h1 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), ρ < ‖I.diskLog w‖ :=
      (hfit.1.norm).eventually (lt_mem_nhds (by rwa [norm_one]))
    have h2 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), r < ‖exp (w - m)‖ := by
      have hc : Continuous fun w : ℂ => ‖exp (w - m)‖ :=
        (continuous_exp.comp (continuous_id.sub continuous_const)).norm
      refine nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds ?_))
      simpa using hr
    obtain ⟨w, ⟨a, b⟩, hw⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have hz := hexp w hw
    refine ⟨_, hz, b, ?_⟩
    have hp : g (exp (w - m)) ∈ I.outer.region := (hreg _ hz).1
    rw [← hDimg] at hp
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, e⟩ := hp
    have hch : I.outer.diskChart (pt ζ) = g (exp (w - m)) := (hDv ζ hζ).trans e
    have hinv : InverseOn I.outer.diskChart disc (g (exp (w - m))) = pt ζ := by
      have hex : ∃ x, x ∈ disc ∧ I.outer.diskChart x = g (exp (w - m)) := ⟨pt ζ, ⟨ζ, hζ, rfl⟩, hch⟩
      have h3 := Classical.epsilon_spec hex
      exact (hI.1.2.2.2.1.1.2.2.1).injOn h3.1 ⟨ζ, hζ, rfl⟩ (h3.2.trans hch.symm)
    have hlog : I.diskLog w = ζ := by
      have e1 : pt (value (I.logPoint w)) = g (exp (w - m)) := (hgG _ hz).symm
      show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = ζ
      rw [e1, hinv]
      rfl
    rw [hlog] at a
    exact ⟨_, ⟨ζ, ⟨a, by simpa using hζ⟩, rfl⟩, e⟩
  have hinner : ∀ z : ℂ, ‖z‖ = Real.exp (-m) → g z ∈ I.stub.trace := by
    intro z hz
    obtain ⟨x, hx, e, hc⟩ := inner_to_hole hm (g := g) (D := localCoord I.outer.diskChart) (K := pt ⁻¹' I.fill)
      hDd.continuousOn hDi hDo hKc hKs hKn hgc hgi hgim hgo hout hz
    rw [e]
    refine fill_closure I hI hx (closure_mono ?_ hc)
    intro y hy
    show pt y ∈ I.region
    rw [← hKimg]
    exact mem_image_of_mem _ hy
  have hlp : ∀ w, I.logPoint w = g (exp (w - m)) := fun w => rfl
  have hedge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace := by
    intro w hw
    rw [hlp]
    refine hinner _ ?_
    rw [norm_exp]
    simp [hw]
  have hfin : ∀ w : ℂ, w.re ∈ Ico 0 m → I.logPoint w ≠ pole := by
    intro w hw h
    rcases hw.1.lt_or_eq with h0 | h0
    · exact hnp _ (hexp w ⟨h0, hw.2⟩) h
    · obtain ⟨S, hS, -⟩ := stub_facts I hI
      have := hedge w h0.symm
      rw [h, hS] at this
      obtain ⟨z, -, e⟩ := this
      exact OnePoint.coe_ne_infty z e
  have htau : ∀ n : ℤ, exp ((n : ℂ) * τ) = 1 := fun n => by
    rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]; exact exp_int_mul_two_pi_mul_I n
  have hper : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w := by
    intro w n
    rw [hlp, hlp, show w + n * τ - m = (w - m) + n * τ by ring, exp_add, htau, mul_one]
  refine ⟨?_, fun w hw => hreg _ (hexp w hw), hedge, hfin, ?_, ?_, hper, ?_⟩
  · have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    exact hgc.comp hc.continuousOn hexpc
  · have hc : Differentiable ℂ fun w : ℂ => exp (w - m) := (differentiable_id.sub_const _).cexp
    exact hGd.comp hc.differentiableOn hexp
  · intro w hw w' hw'
    constructor
    · intro e
      have h1 : g (exp (w - m)) = g (exp (w' - m)) := by
        rw [hgG _ (hexp w hw), hgG _ (hexp w' hw')]
        exact congrArg pt e
      have h2 := hgi (hexp w hw) (hexp w' hw') h1
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2.symm
      refine ⟨n, ?_⟩
      rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]
      linear_combination hn
    · rintro ⟨n, rfl⟩
      rw [hper]
  · intro p hp
    have : p ∈ g '' IGBlueprint.Lib.N79_1RingEdge.ring m := by
      rw [hgim, hKimg]; exact hp
    obtain ⟨z, hz, rfl⟩ := this
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    refine ⟨log z + m, ⟨?_, ?_⟩, ?_⟩
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_lt_log (Real.exp_pos _) hz.1
      rw [Real.log_exp] at this
      linarith
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_neg ((Real.exp_pos _).trans hz.1) hz.2
      linarith
    · rw [hlp, add_sub_cancel_right, exp_log hz0]

/-- The new strip read in the old one satisfies the hypotheses of the uniqueness lemmas. -/
theorem read_facts (I J : AnnularCut) (Φ : ℂ → ℂ) (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer)
    (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) :
    Read I.modulus J.modulus (fun w => value (I.logPoint w)) (fun w => value (J.logPoint w)) Φ := by
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  refine ⟨hI.2.2.2.1, hJ.2.2.2.1, sI.diff, sJ.diff, sI.inj, sJ.inj, hc, fun w hw => (hv w hw).1,
    fun w hw => by show value (I.logPoint (Φ w)) = value (J.logPoint w); rw [(hv w hw).2], ?_, ?_⟩
  · intro w hw h
    have hr := sI.mem w hw
    have hne : I.logPoint w ≠ pole := sI.fin w ⟨hw.1.le, hw.2⟩
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have hz0 : z = 0 := by
      have : value (I.logPoint w) = z := by rw [← hz]; rfl
      exact this.symm.trans h
    obtain ⟨S, hS, h0S⟩ := stub_facts I hI
    have h0 : pt 0 ∈ I.stub.trace := hS ▸ mem_image_of_mem _ h0S
    apply hr.2
    intro h'
    have : pt 0 = I.logPoint w := by rw [← hz, hz0]; rfl
    rw [← this] at h'
    exact connectedComponentIn_subset _ _ h' h0
  · obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts J hJ
    obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts J hJ
    have hsub : pt ⁻¹' J.fill ⊆ localCoord J.outer.diskChart '' ball 0 1 := hKs
    -- a circle near the boundary misses the hole
    have hcont : ContinuousOn (localCoord J.outer.diskChart) (ball 0 1) := hDd.continuousOn
    obtain ⟨r, hr0, hr1, hrK⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        ∀ ζ : ℂ, ‖ζ‖ = r → localCoord J.outer.diskChart ζ ∉ pt ⁻¹' J.fill := by
      have hU : ∀ r : Ioo (0 : ℝ) 1, IsOpen (localCoord J.outer.diskChart '' ball 0 r.1) := fun r =>
        hDo _ (ball_subset_ball r.2.2.le) isOpen_ball
      have hcov : pt ⁻¹' J.fill ⊆ ⋃ r : Ioo (0 : ℝ) 1, localCoord J.outer.diskChart '' ball 0 r.1 := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := hsub hy
        rw [mem_ball_zero_iff] at hz
        have h0 := norm_nonneg z
        refine mem_iUnion.2 ⟨⟨(‖z‖ + 1) / 2, by linarith, by linarith⟩, z, ?_, rfl⟩
        rw [mem_ball_zero_iff]
        show ‖z‖ < (‖z‖ + 1) / 2
        linarith
      haveI : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
      obtain ⟨r0, hr0⟩ := hKc.elim_directed_cover _ hU hcov (Monotone.directed_le fun a b h =>
        image_mono (ball_subset_ball (Subtype.coe_le_coe.2 h)))
      have h1 := r0.2.1
      have h2 := r0.2.2
      refine ⟨(r0.1 + 1) / 2, by linarith, by linarith, fun ζ hζ h => ?_⟩
      obtain ⟨z, hz, e⟩ := hr0 h
      rw [mem_ball_zero_iff] at hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
      have hζ1 : ζ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hζ]; linarith
      rw [hDi hz1 hζ1 e, hζ] at hz
      linarith
    have hnl := no_log_loop hDd hDi hD0 hr0 hr1 (S := (fun w => value (J.logPoint w)) '' strip J.modulus) (by
      intro θ
      have hz : (r : ℂ) * exp (θ * Complex.I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
        exact hr1
      have hzr : ‖(r : ℂ) * exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
      have hreg : pt (localCoord J.outer.diskChart (r * exp (θ * Complex.I))) ∈ J.region := by
        rw [← hKimg]
        exact mem_image_of_mem _ ⟨mem_image_of_mem _ hz, hrK _ hzr⟩
      obtain ⟨w, hw, e⟩ := sJ.surj _ hreg
      exact ⟨w, hw, by show value (J.logPoint w) = _; rw [e]; rfl⟩)
    exact hnl

theorem trace_map' (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) : (c.map g).trace = g '' c.trace := by
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace c) subset_rfl hg, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
  refine Eq.trans ?_ (congrArg (g '' ·) (IGBlueprint.Lib.N15_3G1Cut.trace_eq_range c).symm)
  exact range_comp g c.rep

theorem finish_map' (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) : (c.map g).finish = g c.finish := by
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace c) subset_rfl hg, IGBlueprint.Lib.N4_3Rep.finish_ofRaw,
    IGBlueprint.Lib.N17_2Chart.comp_apply]
  exact congrArg g (IGBlueprint.Lib.N17_2Chart.run_coe c 1).symm

theorem contOn_atInf {f : ℂ → ℂ} (hf : Continuous f) {S : Set Sph} (hS : ∀ p ∈ S, ∃ z, p = pt z) :
    ContinuousOn (atInfinity f) S := by
  intro p hp
  obtain ⟨z, rfl⟩ := hS p hp
  have : ContinuousAt (atInfinity f) (pt z) :=
    OnePoint.continuousAt_coe.2 (by exact (OnePoint.continuous_coe.comp hf).continuousAt)
  exact this.continuousWithinAt

/-- The segment of the inner edge of a marked cut, as a curve. -/
theorem edge_line (a b : ℝ) :
    (((linePiece a b).map (atInfinity (fun z => z * Complex.I))).trace
        ⊆ pt '' ((fun s : ℝ => (s : ℂ) * Complex.I) '' uIcc a b)) ∧
      ((linePiece a b).map (atInfinity (fun z => z * Complex.I))).finish = pt (b * Complex.I) := by
  have hS : ∀ p ∈ (linePiece a b).trace, ∃ z, p = pt z := by
    intro p hp
    rw [IGBlueprint.Lib.N7_4.linePiece_trace] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact ⟨_, rfl⟩
  have hc := contOn_atInf (f := fun z => z * Complex.I) (continuous_id.mul continuous_const) hS
  refine ⟨?_, ?_⟩
  · rw [trace_map' _ _ hc, IGBlueprint.Lib.N7_4.linePiece_trace]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨_, ⟨a + t * (b - a), ?_, rfl⟩, rfl⟩
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨t, ht, rfl⟩
  · rw [finish_map' _ _ hc, IGBlueprint.Lib.N7_4.linePiece_finish]
    rfl

/-- The arc of the line in the strip, and the data common to the two readings. -/
theorem line_facts (I J : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (hs : J.stub = stubAfter I (A.part 0 T)) :
    ContinuousOn (fun u => value ((A.part 0 T).run u)) (Icc 0 1) ∧
      InjOn (fun u => value ((A.part 0 T).run u)) (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 T).run u = pt (value ((A.part 0 T).run u))) ∧
      value ((A.part 0 T).run 0) = I.driver * Complex.I ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (value ((A.part 0 T).run u)).re ∈ Ico 0 I.modulus) ∧
      value ((A.part 0 T).run 1) = value (A.part 0 T).finish ∧
      (A.part 0 T).start = pt (I.driver * Complex.I) ∧
      J.stub.trace = I.stub.trace ∪ (fun u => I.logPoint (value ((A.part 0 T).run u))) '' Icc 0 1 ∧
      ContinuousOn (I.logPoint ∘ value) (A.part 0 T).trace ∧
      I.stub.finish = ((A.part 0 T).map (I.logPoint ∘ value)).start := by
  set B := A.part 0 T with hB
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hBs : B.Simple := IGBlueprint.Lib.N4_5B.simple_part hA.1 le_rfl hT.1 hT.2.le
  have hBstart : B.start = pt (I.driver * Complex.I) := by
    rw [hB, IGBlueprint.Lib.N31_6.start_part]
    exact hA.2.1.trans (by rfl)
  have hBt : B.trace = A.run '' Icc 0 T := IGBlueprint.Lib.N15_1.trace_part A le_rfl hT.1.le hT.2.le
  have hstr : ∀ p ∈ B.trace, ∃ z : ℂ, p = pt z ∧ z.re ∈ Ico 0 I.modulus := by
    intro p hp
    rw [hBt] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    have : A.run u ∈ A.trace := ⟨u, ⟨hu.1, hu.2.trans hT.2.le⟩, rfl⟩
    rcases hA.2.2.2 this with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · exact ⟨z, e.symm, hz.1.le, hz.2⟩
    · exact ⟨z, e.symm, by rw [hz]; exact ⟨le_rfl, hm⟩⟩
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, B.run u = pt z ∧ z.re ∈ Ico 0 I.modulus := fun u hu =>
    hstr _ ⟨u, hu, rfl⟩
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, B.run u = pt (value (B.run u)) := by
    intro u hu
    obtain ⟨z, e, -⟩ := hrun u hu
    rw [e]; rfl
  have hfin1 : value (B.run 1) = value B.finish := rfl
  have sI := strip_facts I hI
  have hK : IsCompact B.trace := (IGBlueprint.Lib.N27_3Fin.isCompact_trace B)
  have hfc : ContinuousOn (I.logPoint ∘ value) B.trace := by
    refine sI.cont.comp (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨z, rfl, -⟩ := hstr p hp
      exact (OnePoint.continuousAt_coe.2 (by exact continuousAt_id)).continuousWithinAt
    · obtain ⟨z, rfl, hz⟩ := hstr p hp
      exact Ico_subset_Icc_self hz
  have hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start := by
    rw [IGBlueprint.Lib.N27_4.start_map_eq hK subset_rfl hfc, hBstart]
    exact hI.2.2.2.2.2.1.symm
  refine ⟨?_, ?_, hpt, ?_, ?_, hfin1, hBstart, ?_, hfc, hjoin⟩
  · have h1 : ContinuousOn (fun u => B.run u) (Icc 0 1) := (IGBlueprint.Lib.N17_2Window.continuous_run B).continuousOn
    intro u hu
    have h2 : ContinuousAt value (B.run u) := by
      rw [hpt u hu]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt (h1 u hu)
  · intro a ha b hb e
    refine hBs ha hb ?_
    rw [hpt a ha, hpt b hb]
    exact congrArg pt e
  · show value B.start = _
    rw [hBstart]; rfl
  · intro u hu
    obtain ⟨z, e, hz⟩ := hrun u hu
    rw [e]; exact hz
  · rw [hs, stubAfter, IGBlueprint.Lib.N42_1JoinGeometry.trace_join hjoin, trace_map' B _ hfc]
    congr 1
    rw [Curve.trace, image_image]
    rfl

/-- PIECE 2. The tip of the new stub is read at one height of the inner edge of the new strip only. -/
theorem tip_one (I J : AnnularCut) (A : Curve) (T : ℝ) (Φ : ℂ → ℂ) (y y' : ℝ) (hI : I.marked) (hA : LineData I A)
    (hD : Driven I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hJ : J.marked) (ho : J.outer = I.outer)
    (hs : J.stub = stubAfter I (A.part 0 T)) (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)))
    (hy : Tendsto Φ (𝓝[J.openStrip] (y * Complex.I)) (𝓝 (value (A.part 0 T).finish)))
    (hy' : Tendsto Φ (𝓝[J.openStrip] (y' * Complex.I)) (𝓝 (value (A.part 0 T).finish))) : y = y' := by
  have h := read_facts I J Φ hI hJ ho hc hv
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  obtain ⟨αc, αi, hpt, h0, hre, h1, -, htr, -, -⟩ := line_facts I J A T hI hA hT hs
  set α : ℝ → ℂ := fun u => value ((A.part 0 T).run u) with hα
  have contQ : ContinuousOn (fun w => value (I.logPoint w)) {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
    intro w hw
    have h2 : ContinuousAt value (I.logPoint w) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt ((sI.cont.mono fun a ha => Ico_subset_Icc_self ha) w hw)
  have contP : ∀ y : ℝ, Tendsto (fun w => value (J.logPoint w)) (𝓝[strip J.modulus] (y * Complex.I))
      (𝓝 (value (J.logPoint (y * Complex.I)))) := by
    intro y
    have hre0 : ((y : ℂ) * Complex.I).re = 0 := by simp
    have h2 : ContinuousAt value (J.logPoint (y * Complex.I)) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sJ.fin _ ⟨hre0.ge, by rw [hre0]; exact h.posJ⟩)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    have h3 := sJ.cont (y * Complex.I) ⟨hre0.ge, by rw [hre0]; exact h.posJ.le⟩
    exact h2.tendsto.comp (h3.mono fun a ha => Ioo_subset_Icc_self ha)
  refine h.height_unique contQ contP (T := (fun p => value p) '' J.stub.trace) (fun y => ?_) (fun w hw h' => ?_)
    αc αi (by rw [hα]; show (value ((A.part 0 T).run 0)).re = 0; rw [h0]; simp) hre (fun z hz h' => ?_)
    (fun u hu n h' => ?_) (by rw [hα]; show Tendsto Φ _ (𝓝 (value ((A.part 0 T).run 1))); rw [h1]; exact hy)
    (by rw [hα]; show Tendsto Φ _ (𝓝 (value ((A.part 0 T).run 1))); rw [h1]; exact hy')
  · exact mem_image_of_mem _ (sJ.edge _ (by simp))
  · obtain ⟨p, hp, e⟩ := h'
    have hr := sJ.mem w hw
    obtain ⟨S, hS, -⟩ := stub_facts J hJ
    rw [hS] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (sJ.fin w ⟨hw.1.le, hw.2⟩)
    have hxz : z = x := by
      have e' : z = value (J.logPoint w) := e
      rw [e', ← hx]; rfl
    refine hr.2 fun h'' => ?_
    have : J.logPoint w ∈ J.stub.trace := by
      rw [← hx, hS]
      exact ⟨z, hz, by rw [hxz]; rfl⟩
    exact connectedComponentIn_subset _ _ h'' this
  · obtain ⟨p, hp, e⟩ := h'
    have hfin := sI.fin z ⟨hz.1.le, hz.2⟩
    have hr := sI.mem z hz
    obtain ⟨S, hS, -⟩ := stub_facts J hJ
    have hzJ : I.logPoint z ∈ J.stub.trace := by
      rw [hS] at hp ⊢
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨x', hx'⟩ := OnePoint.ne_infty_iff_exists.1 hfin
      have : x = x' := by
        have e' : x = value (I.logPoint z) := e
        rw [e', ← hx']; rfl
      exact ⟨x, hx, by rw [this]; exact hx'⟩
    have hznI : I.logPoint z ∉ I.stub.trace := fun h'' =>
      hr.2 fun h3 => connectedComponentIn_subset _ _ h3 h''
    rw [htr] at hzJ
    rcases hzJ with h'' | ⟨u, hu, e2⟩
    · exact absurd h'' hznI
    have e3 : I.logPoint (α u) = I.logPoint z := e2
    rcases (hre u hu).1.lt_or_eq with hpos | hzero
    · obtain ⟨n, hn⟩ := (sI.inj (α u) ⟨hpos, (hre u hu).2⟩ z hz).1 (congrArg value e3)
      exact ⟨u, hu, n, hn⟩
    · exact absurd (e3 ▸ sI.edge _ hzero.symm) hznI
  · obtain ⟨w, hw, e⟩ := h'
    have hzw : J.logPoint w = I.logPoint (α u) := by
      rw [← (hv w hw).2, e, sI.per]
    have hr := sJ.mem w hw
    refine hr.2 fun h3 => connectedComponentIn_subset _ _ h3 ?_
    rw [hzw, htr]
    exact Or.inr ⟨u, hu, rfl⟩

/-- A representative of the stub joined with a line, and the parameters of the line in it. -/
theorem joined_moves (I : AnnularCut) (B : Curve) (hfc : ContinuousOn (I.logPoint ∘ value) B.trace)
    (hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start) :
    ∃ j : RawCurve, Curve.ofRaw j = stubAfter I B ∧ ∀ u : unitInterval, ∃ σ : unitInterval,
      j σ = I.logPoint (value (B.run u)) ∧
      j '' Iic σ = I.stub.trace ∪ (fun t => I.logPoint (value (B.run t))) '' Icc (0 : ℝ) u := by
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  set g : Sph → Sph := I.logPoint ∘ value with hg
  set b : Curve := B.map g with hb
  have hab : I.stub.finish = b.start := hjoin
  set q := IGBlueprint.Lib.N17_2Chart.comp g B.rep hfc
    (fun u => IGBlueprint.Lib.N17_2Chart.rep_mem_trace B u) with hq
  have hbq : b = Curve.ofRaw q := IGBlueprint.Lib.N17_2Chart.map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace B) subset_rfl hfc
  have hmc : matchCost q b.rep = 0 :=
    IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (hbq.symm.trans (IGBlueprint.Lib.CurveMeas.ofRaw_rep b).symm)
  set j := IGBlueprint.Lib.WindSwap.pj hab with hj
  have hgα : ∀ u : unitInterval, q u = I.logPoint (α u) := by
    intro u
    show I.logPoint (value (B.rep u)) = I.logPoint (value (B.run u))
    rw [IGBlueprint.Lib.N17_2Chart.run_coe]
  have hqr : ∀ u : unitInterval, q '' Iic u = (fun t => I.logPoint (α t)) '' Icc (0 : ℝ) u := by
    intro u
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, ⟨v.2.1, hv⟩, (hgα v).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht.1, ht.2.trans u.2.2⟩, ht.2, hgα _⟩
  have hmove : ∀ u : unitInterval, ∃ σ : unitInterval, j σ = I.logPoint (α u) ∧
      j '' Iic σ = I.stub.trace ∪ (fun t => I.logPoint (α t)) '' Icc (0 : ℝ) u := by
    intro u
    obtain ⟨s, e1, e2⟩ := IGBlueprint.Lib.N26_1.exists_match_prefix_image hmc u
    have hb1 : ∀ w : unitInterval, b.run w = b.rep w := fun w => IGBlueprint.Lib.N17_2Chart.run_coe b w
    have s0 := s.2.1
    have s1 := s.2.2
    let σ : unitInterval := ⟨(1 + (s : ℝ)) / 2, by linarith, by linarith⟩
    have hup : ∀ w : unitInterval, ∀ v : unitInterval, (v : ℝ) = (1 + (w : ℝ)) / 2 → j v = b.rep w := by
      intro w v hv
      show IGBlueprint.Lib.WindSwap.gj I.stub b v = _
      unfold IGBlueprint.Lib.WindSwap.gj
      rcases w.2.1.lt_or_eq with h0 | h0
      · rw [if_neg (by rw [hv]; linarith), show 2 * (v : ℝ) - 1 = w by rw [hv]; ring, hb1]
      · rw [if_pos (by rw [hv, ← h0]; norm_num), show 2 * (v : ℝ) = 1 by rw [hv, ← h0]; norm_num]
        have h5 : I.stub.run 1 = b.run 0 := hab
        have h6 : b.run 0 = b.rep w := by
          have : w = 0 := Subtype.ext h0.symm
          rw [this]
          exact hb1 0
        exact h5.trans h6
    refine ⟨σ, ?_, ?_⟩
    · rw [hup s σ rfl, ← e1, hgα]
    · rw [← hqr, e2]
      apply Subset.antisymm
      · rintro _ ⟨v, hv, rfl⟩
        have hv' : (v : ℝ) ≤ (1 + (s : ℝ)) / 2 := hv
        by_cases h2 : (v : ℝ) ≤ 1 / 2
        · refine Or.inl ⟨2 * v, ⟨by linarith [v.2.1], by linarith⟩, ?_⟩
          show _ = IGBlueprint.Lib.WindSwap.gj I.stub b v
          unfold IGBlueprint.Lib.WindSwap.gj
          rw [if_pos h2]
        · push Not at h2
          have hw : 2 * (v : ℝ) - 1 ∈ unitInterval := ⟨by linarith, by linarith [v.2.2]⟩
          refine Or.inr ⟨⟨_, hw⟩, ?_, (hup ⟨_, hw⟩ v (by push_cast; ring)).symm⟩
          show 2 * (v : ℝ) - 1 ≤ s
          linarith
      · rintro p (⟨t, ht, rfl⟩ | ⟨w, hw, rfl⟩)
        · refine ⟨⟨t / 2, by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
          · show t / 2 ≤ (1 + (s : ℝ)) / 2
            linarith [ht.2]
          · show IGBlueprint.Lib.WindSwap.gj I.stub b (t / 2) = _
            unfold IGBlueprint.Lib.WindSwap.gj
            rw [if_pos (by linarith [ht.2]), show 2 * (t / 2) = t by ring]
        · have hw' : (w : ℝ) ≤ s := hw
          have w0 := w.2.1
          have w1 := w.2.2
          refine ⟨⟨(1 + (w : ℝ)) / 2, by linarith, by linarith⟩, ?_, hup w _ rfl⟩
          show (1 + (w : ℝ)) / 2 ≤ (1 + (s : ℝ)) / 2
          linarith
  refine ⟨j, ?_, hmove⟩
  exact (IGBlueprint.Lib.WindSwap.join_eq hab).symm

/-- PIECE 3. The arm conditions hold for one force mark only. -/
theorem force_one (I J : AnnularCut) (A : Curve) (T : ℝ) (Φ : ℂ → ℂ) (F F' : ℝ) (hI : I.marked) (hsep : I.separated)
    (hA : LineData I A) (hD : Driven I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hJ : J.marked) (ho : J.outer = I.outer)
    (hs : J.stub = stubAfter I (A.part 0 T)) (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)))
    (hd : Tendsto Φ (𝓝[J.openStrip] (J.driver * Complex.I)) (𝓝 (value (A.part 0 T).finish)))
    (hF : F ∈ Icc J.driver (J.driver + fullTurn)) (hF' : F' ∈ Icc J.driver (J.driver + fullTurn))
    (h : Arms I J (A.part 0 T) Φ F) (h' : Arms I J (A.part 0 T) Φ F') : F = F' := by
  have hR := read_facts I J Φ hI hJ ho hc hv
  have sI := strip_facts I hI
  obtain ⟨αc, αi, hpt, h0, hre, h1, hBstart, htr, hfc, hjoin⟩ := line_facts I J A T hI hA hT hs
  set B := A.part 0 T with hB
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  have hdf : I.driver ≤ I.force := by
    have := hI.2.2.2.2.2.2.1.1
    linarith
  have hfd : I.force ≤ I.driver + fullTurn := by
    have := hI.2.2.2.2.2.2.1.2
    linarith
  have hBS : ∀ p ∈ B.trace, ∃ z, p = pt z := by
    rintro p ⟨u, hu, rfl⟩
    exact ⟨_, hpt u hu⟩
  have hval : ∀ z : ℂ, pt z ∈ B.trace → ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    rintro z ⟨u, hu, e⟩
    refine ⟨u, hu, ?_⟩
    show z = value (B.run u)
    rw [e]; rfl
  -- the two arms
  have arm1 : ∀ z : ℂ, pt z ∈ (I.pieces B true).1.trace →
      (∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force I.driver
    have hj : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = B.start := by
      rw [hfl, hBstart]
    have e : (I.pieces B true).1.trace
        = ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).trace ∪ B.trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_ge hdf] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · exact Or.inr (hval z hz)
  have arm2 : ∀ z : ℂ, pt z ∈ (I.pieces B true).2.trace →
      (∃ s ∈ Icc I.force (I.driver + 2 * π), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u + τ := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force (I.driver + fullTurn)
    have hdc : ContinuousOn (atInfinity (deck 1)) B.trace :=
      contOn_atInf (f := deck 1) (continuous_id.add continuous_const) hBS
    have hdk : ∀ w : ℂ, deck 1 w = w + τ := by
      intro w
      simp [deck, fullTurn, τ]
    have hj : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish
        = (AnnularCut.liftShift B 1).start := by
      rw [hfl]
      show _ = (B.map (atInfinity (deck 1))).start
      rw [IGBlueprint.Lib.N27_4.start_map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace B) subset_rfl hdc, hBstart]
      show _ = pt (deck 1 (I.driver * Complex.I))
      rw [hdk]
      congr 1
      simp [fullTurn, τ]
      ring
    have e : (I.pieces B true).2.trace
        = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).trace
          ∪ (AnnularCut.liftShift B 1).trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_le hfd] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · have e2 : (AnnularCut.liftShift B 1).trace = atInfinity (deck 1) '' B.trace := trace_map' B _ hdc
      rw [e2] at hz
      obtain ⟨p, hp, e'⟩ := hz
      obtain ⟨w, rfl⟩ := hBS p hp
      obtain ⟨u, hu, e3⟩ := hval w hp
      have : deck 1 w = z := OnePoint.coe_injective e'
      exact Or.inr ⟨u, hu, by rw [← this, hdk, e3]⟩
  have contQ : ContinuousOn (fun w => value (I.logPoint w)) {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
    intro w hw
    have h2 : ContinuousAt value (I.logPoint w) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt ((sI.cont.mono fun a ha => Ico_subset_Icc_self ha) w hw)
  -- two different force marks give a retraced interval
  have key : ∀ F F' : ℝ, F < F' → J.driver ≤ F → F' ≤ J.driver + fullTurn → Arms I J B Φ F → Arms I J B Φ F' →
      False := by
    intro F F' hlt hF hF' h h'
    have hne : ∀ y : ℝ, (𝓝[J.openStrip] ((y : ℂ) * Complex.I)).NeBot := by
      intro y
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have e : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
      rw [e, Complex.closure_preimage_re, closure_Ioo hR.posJ.ne]
      exact ⟨by simp, by simpa using hR.posJ.le⟩
    have both : ∀ y ∈ Icc F F', ∃ z, Tendsto Φ (𝓝[strip J.modulus] (y * Complex.I)) (𝓝 z) ∧
        ((∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u) ∧
        ((∃ s ∈ Icc I.force (I.driver + 2 * π), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u + τ) := by
      intro y hy
      obtain ⟨z1, m1, t1⟩ := h'.1 y ⟨hF.trans hy.1, hy.2⟩
      obtain ⟨z2, m2, t2⟩ := h.2 y ⟨hy.1, hy.2.trans hF'⟩
      haveI := hne y
      have e : z1 = z2 := tendsto_nhds_unique t1 t2
      exact ⟨z1, t1, arm1 z1 m1, arm2 z1 (e ▸ m2)⟩
    choose! φ hφ using both
    have φc : ContinuousOn φ (Icc F F') := hR.continuousOn_edge fun y hy => (hφ y hy).1
    obtain ⟨u1, u2, hu, hsub, hr⟩ := retrace_interval αc αi (d := I.driver) (f := I.force) hlt φc
      (fun c c' hcc hsub b hb => hR.edge_not_const hcc (fun y hy => (hφ y (hsub hy)).1) hb)
      (fun y hy => (hφ y hy).2.1) (fun y hy => (hφ y hy).2.2)
    -- the parameters of the line carried to the joined stub
    obtain ⟨j, hjs, hmove⟩ := joined_moves I B hfc hjoin
    obtain ⟨e, heg, he⟩ := hJ.2.2.2.2.2.2.2.1
    have hjr : Curve.ofRaw j = e.prefixTo J.time := by rw [hjs, ← he.1, hs]
    have hu1 : u1 ∈ Icc (0 : ℝ) 1 := hsub ⟨le_rfl, hu.le⟩
    have hconst : ∀ u ∈ Icc u1 u2, I.logPoint (α u) = I.logPoint (α u1) := by
      intro u huu
      have huI := hsub huu
      obtain ⟨σ1, v1, i1⟩ := hmove ⟨u1, hu1⟩
      obtain ⟨σ, v, i⟩ := hmove ⟨u, huI⟩
      have heq : j '' Iic σ = j '' Iic σ1 := by
        rw [i, i1]
        apply Subset.antisymm
        · refine union_subset subset_union_left ?_
          rintro _ ⟨t, ht, rfl⟩
          rcases le_or_gt t u1 with h3 | h3
          · exact Or.inr ⟨t, ⟨ht.1, h3⟩, rfl⟩
          · have ht2 : t ∈ Icc u1 u2 := ⟨h3.le, le_trans ht.2 huu.2⟩
            rcases hr t ht2 with h4 | ⟨v, hv, n, h4⟩
            · exact Or.inl (sI.edge _ h4)
            · refine Or.inr ⟨v, hv, ?_⟩
              show I.logPoint (α v) = I.logPoint (α t)
              rw [h4, sI.per]
        · exact union_subset_union subset_rfl (image_mono (Icc_subset_Icc le_rfl huu.1))
      have := IGBlueprint.Lib.N79_1RingEdge.no_retrace heg hjr heq
      rw [v1, v] at this
      exact this.symm
    refine hR.q_not_const_arc contQ hu (αc.mono hsub) (αi.mono hsub) (fun u huu => hre u (hsub huu))
      (b := value (I.logPoint (α u1))) fun u huu => ?_
    show value (I.logPoint (α u)) = value (I.logPoint (α u1))
    rw [hconst u huu]
  rcases lt_trichotomy F F' with hlt | hlt | hlt
  · exact (key F F' hlt hF.1 hF'.2 h h').elim
  · exact hlt
  · exact (key F' F hlt hF'.1 hF.2 h' h).elim

/-- The ring map of a marked cut in the disk coordinates of its outer region. -/
theorem cut_ringMap (I : AnnularCut) (hI : I.marked) : ∃ F : ℂ → ℂ, IGBlueprint.Lib.RingGrowth.RingMap
    (Function.invFunOn (localCoord I.outer.diskChart) (ball 0 1) '' (pt ⁻¹' I.fill)) I.modulus F ∧
    Function.invFunOn (localCoord I.outer.diskChart) (ball 0 1) '' (pt ⁻¹' I.fill) ⊆ ball 0 1 := by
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
  refine ⟨E ∘ G, ringMap_of hm hXc hKball (hEd.comp hGd hGm) hb fun z hz => ?_, hKball⟩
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

/-- PIECE 1. A longer piece of the line makes the modulus strictly smaller (strict growth of the hull of a generated ray,
strict monotonicity of the modulus of a ring). -/
theorem modulus_falls (I J J' : AnnularCut) (A : Curve) (T T' : ℝ) (hI : I.marked) (hA : LineData I A)
    (hD : Driven I A) (h0 : 0 < T) (hTT : T < T') (h1 : T' < 1) (hJ : J.marked) (hJ' : J'.marked)
    (ho : J.outer = I.outer) (ho' : J'.outer = I.outer) (hs : J.stub = stubAfter I (A.part 0 T))
    (hs' : J'.stub = stubAfter I (A.part 0 T')) : J'.modulus < J.modulus := by
  have hT : T ∈ Ioo (0 : ℝ) 1 := ⟨h0, hTT.trans h1⟩
  have hT' : T' ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans hTT, h1⟩
  have hR := read_facts I I id hI hI rfl continuousOn_id (fun w hw => ⟨hw, rfl⟩)
  have sI := strip_facts I hI
  obtain ⟨-, -, -, -, -, -, -, htr, -, -⟩ := line_facts I J A T hI hA hT hs
  obtain ⟨αc, αi, -, -, hre, -, -, htr', hfc, hjoin⟩ := line_facts I J' A T' hI hA hT' hs'
  set B := A.part 0 T with hB
  set B' := A.part 0 T' with hB'
  set α : ℝ → ℂ := fun u => value (B'.run u) with hα
  -- the parameter of the shorter line in the longer one
  have hBt : ∀ t : ℝ, 0 < t → t < 1 → (A.part 0 t).trace = A.run '' Icc 0 t := fun t ht ht1 =>
    IGBlueprint.Lib.N15_1.trace_part A le_rfl ht.le ht1.le
  set q := IGBlueprint.Lib.N4_5B.partP A 0 T' with hq
  have hbq : B' = Curve.ofRaw q := IGBlueprint.Lib.N4_5B.part_eq A 0 T'
  have hmc : matchCost q B'.rep = 0 :=
    IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (hbq.symm.trans (IGBlueprint.Lib.CurveMeas.ofRaw_rep B').symm)
  have hT0 : 0 < T' := hT'.1
  have hu0 : T / T' ∈ unitInterval := ⟨(div_pos h0 hT0).le, (div_le_one hT0).2 hTT.le⟩
  obtain ⟨s, -, e2⟩ := IGBlueprint.Lib.N26_1.exists_match_prefix_image hmc ⟨_, hu0⟩
  have hqv : ∀ v : unitInterval, q v = A.run (T' * v) := by
    intro v
    show A.run (0 + (T' - 0) * v) = _
    rw [zero_add, sub_zero]
  have hqi : q '' Iic ⟨_, hu0⟩ = A.run '' Icc 0 T := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : (v : ℝ) ≤ T / T' := hv
      rw [le_div_iff₀ hT0] at hv'
      exact ⟨T' * v, ⟨mul_nonneg hT0.le v.2.1, by linarith⟩, (hqv v).symm⟩
    · rintro ⟨t, ht, rfl⟩
      have hv : t / T' ∈ unitInterval := ⟨div_nonneg ht.1 hT0.le, (div_le_one hT0).2 (ht.2.trans hTT.le)⟩
      refine ⟨⟨_, hv⟩, show t / T' ≤ T / T' from div_le_div_of_nonneg_right ht.2 hT0.le, ?_⟩
      rw [hqv]
      exact congrArg _ (mul_div_cancel₀ t hT0.ne')
  have hαs : α '' Icc (0 : ℝ) s = value '' (A.run '' Icc 0 T) := by
    rw [← hqi, e2, image_image]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, ht.1, ht.2.trans s.2.2⟩, ht.2, ?_⟩
      show value (B'.rep _) = value (B'.run t)
      rw [← IGBlueprint.Lib.N17_2Chart.run_coe]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v, ⟨v.2.1, hv⟩, ?_⟩
      show value (B'.run v) = value (B'.rep v)
      rw [IGBlueprint.Lib.N17_2Chart.run_coe]
  have hBα : (fun u => value (B.run u)) '' Icc (0 : ℝ) 1 = α '' Icc (0 : ℝ) s := by
    rw [hαs, ← hBt T hT.1 hT.2, ← hB]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨B.run t, ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
  have hJt : J.stub.trace = I.stub.trace ∪ (fun t => I.logPoint (α t)) '' Icc (0 : ℝ) s := by
    rw [htr, ← image_image I.logPoint (fun u => value (B.run u)), hBα, image_image]
  -- the stubs and the fills
  have hmono : ∀ S S' : Set Sph, S ⊆ S' → (connectedComponentIn Sᶜ pole)ᶜ ⊆ (connectedComponentIn S'ᶜ pole)ᶜ :=
    fun S S' h => compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 h))
  have hsubT : J.stub.trace ⊆ J'.stub.trace := by
    rw [hJt, htr']
    exact union_subset_union subset_rfl (image_mono (Icc_subset_Icc le_rfl s.2.2))
  have hfsub : J.fill ⊆ J'.fill := hmono _ _ hsubT
  -- the ring maps
  obtain ⟨F, hF, -⟩ := cut_ringMap J hJ
  obtain ⟨F', hF', hsub'⟩ := cut_ringMap J' hJ'
  rw [ho] at hF
  rw [ho'] at hF' hsub'
  refine smaller_modulus hF hF' (image_mono (preimage_mono hfsub)) (fun hK => ?_) hsub'
  have hfsub' : J'.fill ⊆ J.fill := by
    obtain ⟨-, hDi, -, -, himg, hDo⟩ := chart_facts I hI
    set D := localCoord I.outer.diskChart with hD'
    set E := Function.invFunOn D (ball 0 1) with hE
    have hDb : BijOn D (ball 0 1) (D '' ball 0 1) := hDi.bijOn_image
    have hDE : ∀ x ∈ D '' ball 0 1, D (E x) = x := fun x hx => hDb.surjOn.rightInvOn_invFunOn hx
    have hXs : pt ⁻¹' J.fill ⊆ D '' ball 0 1 := by
      have := (hole_facts J hJ).2.1
      rwa [ho] at this
    have hXs' : pt ⁻¹' J'.fill ⊆ D '' ball 0 1 := by
      have := (hole_facts J' hJ').2.1
      rwa [ho'] at this
    intro p hp
    have hp' : p ∈ I.outer.region := ho' ▸ hJ'.2.1 hp
    rw [← himg] at hp'
    obtain ⟨x, -, rfl⟩ := hp'
    obtain ⟨y, hy, e⟩ := hK (mem_image_of_mem E (show x ∈ pt ⁻¹' J'.fill from hp))
    have : y = x := by
      rw [← hDE y (hXs hy), ← hDE x (hXs' hp), e]
    exact this ▸ hy
  have hfill : J.fill = J'.fill := Subset.antisymm hfsub hfsub'
  -- the line adds nothing: it is constant after the parameter
  obtain ⟨j, hjs, hmove⟩ := joined_moves I B' hfc hjoin
  obtain ⟨e, heg, he⟩ := hJ'.2.2.2.2.2.2.2.1
  have hjr : Curve.ofRaw j = e.prefixTo J'.time := by rw [hjs, ← he.1, hs']
  have hs1 : (s : ℝ) < 1 := by
    refine lt_of_le_of_ne s.2.2 fun h => ?_
    have h2 : α 1 ∈ α '' Icc (0 : ℝ) s := by rw [h]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [hαs] at h2
    obtain ⟨p, ⟨t, ht, rfl⟩, e'⟩ := h2
    have h3 : B'.run 1 = A.run T' := by
      have h4 : B'.finish = A.run T' := by
        rw [hbq, IGBlueprint.Lib.N4_3Rep.finish_ofRaw, hqv]
        simp
      exact h4
    have hstr : ∀ x ∈ Icc (0 : ℝ) 1, A.run x ∈ A.trace := fun x hx => ⟨x, hx, rfl⟩
    have hfin : ∀ x ∈ Icc (0 : ℝ) T', ∃ z, A.run x = pt z := by
      intro x hx
      have hm : A.run x ∈ B'.trace := by
        show A.run x ∈ (A.part 0 T').trace
        rw [hBt T' hT'.1 hT'.2]
        exact ⟨x, hx, rfl⟩
      obtain ⟨u, hu, e3⟩ := hm
      exact ⟨_, e3.symm.trans ((line_facts I J' A T' hI hA hT' hs').2.2.1 u hu)⟩
    obtain ⟨z1, hz1⟩ := hfin t ⟨ht.1, ht.2.trans hTT.le⟩
    obtain ⟨z2, hz2⟩ := hfin T' ⟨hT0.le, le_rfl⟩
    have h5 : A.run t = A.run T' := by
      have : z1 = z2 := by
        have e4 : value (A.run t) = value (B'.run 1) := e'
        rw [h3, hz1, hz2] at e4
        exact e4
      rw [hz1, hz2, this]
    have h6 : t = T' := hA.1 (show t ∈ unitInterval from ⟨ht.1, ht.2.trans hT.2.le⟩)
      (show T' ∈ unitInterval from ⟨hT0.le, hT'.2.le⟩) h5
    linarith [ht.2]
  have hconst : ∀ u ∈ Icc (s : ℝ) 1, I.logPoint (α u) = I.logPoint (α s) := by
    intro u hu
    have s0 := s.2.1
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨s0.trans hu.1, hu.2⟩
    obtain ⟨σ1, v1, i1⟩ := hmove s
    obtain ⟨σ, v, i⟩ := hmove ⟨u, huI⟩
    have hf1 : (connectedComponentIn (j '' Iic σ1)ᶜ pole)ᶜ = J.fill := by
      rw [i1]
      exact (congrArg (fun S : Set Sph => (connectedComponentIn Sᶜ pole)ᶜ) hJt).symm
    have hf2 : (connectedComponentIn (j '' Iic σ)ᶜ pole)ᶜ = J.fill := by
      refine Subset.antisymm ?_ ?_
      · rw [hfill]
        refine hmono _ _ ?_
        rw [i, htr']
        exact union_subset_union subset_rfl (image_mono (Icc_subset_Icc le_rfl hu.2))
      · rw [← hf1]
        refine hmono _ _ ?_
        rw [i1, i]
        exact union_subset_union subset_rfl (image_mono (Icc_subset_Icc le_rfl hu.1))
    have := (IGBlueprint.Lib.N79_1RingEdge.same_hull heg hjr
      (compl_injective (hf2.trans hf1.symm))).2
    rw [v1, v] at this
    exact this
  have contQ : ContinuousOn (fun w => value (I.logPoint w)) {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
    intro w hw
    have h2 : ContinuousAt value (I.logPoint w) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt ((sI.cont.mono fun a ha => Ico_subset_Icc_self ha) w hw)
  have hsub1 : Icc (s : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc s.2.1 le_rfl
  exact hR.q_not_const_arc contQ hs1 (αc.mono hsub1) (αi.mono hsub1) (fun u hu => hre u (hsub1 hu))
    (b := value (I.logPoint (α s))) fun u hu => congrArg value (hconst u hu)

/-- A generated ray's prefix fixes its time. -/
theorem time_det (e e' : PlaneRay) (s s' : ℝ) (hg : e.generated) (hg' : e'.generated)
    (heq : e.prefixTo s = e'.prefixTo s') : s = s' := by
  have htr : e.trace s = e'.trace s' := by
    rw [← IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (hg s), ← IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (hg' s'), heq]
  exact IGBlueprint.Lib.N26_1.reciprocalDisk_time_unique (mem_insert 0 _) ((hg s).2.2.2 s le_rfl).2.1.1
    (htr ▸ ((hg' s').2.2.2 s' le_rfl).2.1.1)

/-- The reading of the new strip in the old one is fixed by its limit at the outer edge. -/
theorem phi_unique (I J : AnnularCut) (hI : I.marked) (hJm : 0 < J.modulus) (Φ Φ' : ℂ → ℂ)
    (hc : ContinuousOn Φ J.openStrip) (hc' : ContinuousOn Φ' J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hv' : ∀ w ∈ J.openStrip, Φ' w ∈ I.openStrip ∧ I.logPoint (Φ' w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)))
    (hm' : Tendsto Φ' (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))) : EqOn Φ Φ' J.openStrip := by
  have hS : IsPreconnected J.openStrip :=
    ((convex_Ioo (0 : ℝ) J.modulus).linear_preimage Complex.reLm).isPreconnected
  have hne : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
    rw [this, Complex.closure_preimage_re, closure_Ioo hJm.ne]
    exact ⟨hJm.le, le_rfl⟩
  have hring : ∀ z ∈ I.openStrip, pt (Complex.exp (z - I.modulus)) ∈ pt '' AnnularCut.ring I.modulus := by
    intro z hz
    have h0 : z.re ∈ Ioo 0 I.modulus := hz
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [Complex.norm_exp]
      apply Real.exp_lt_exp.2
      simp; linarith [h0.1]
    · rw [Complex.norm_exp, Real.exp_lt_one_iff]
      simp; linarith [h0.2]
  have hg : ∀ w ∈ J.openStrip, ∃ n : ℤ, (Φ w - Φ' w).im / (2 * π) = n ∧ Φ w - Φ' w = n * (2 * π * Complex.I) := by
    intro w hw
    have h := (hv w hw).2.trans (hv' w hw).2.symm
    have h1 := hI.2.2.2.2.1.1.2.2.1.injOn (hring _ (hv w hw).1) (hring _ (hv' w hw).1) h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h1)
    have e : Φ w - Φ' w = n * (2 * π * Complex.I) := by linear_combination hn
    refine ⟨n, ?_, e⟩
    rw [e]
    simp [Real.pi_ne_zero]
  have hgc : ContinuousOn (fun w => (Φ w - Φ' w).im / (2 * π)) J.openStrip :=
    (Complex.continuous_im.comp_continuousOn (hc.sub hc')).div_const _
  have key : ∀ a ∈ J.openStrip, ∀ b ∈ J.openStrip, ¬ (Φ a - Φ' a).im / (2 * π) < (Φ b - Φ' b).im / (2 * π) := by
    intro a ha b hb hlt
    obtain ⟨na, ea, -⟩ := hg a ha
    obtain ⟨nb, eb, -⟩ := hg b hb
    have hn : na < nb := by rw [ea, eb] at hlt; exact_mod_cast hlt
    have h1 : (na : ℝ) + 1 / 2 ∈ Icc ((Φ a - Φ' a).im / (2 * π)) ((Φ b - Φ' b).im / (2 * π)) := by
      rw [ea, eb]
      have : (na : ℝ) + 1 ≤ nb := by exact_mod_cast hn
      constructor <;> linarith
    obtain ⟨c, hc1, e⟩ := hS.intermediate_value ha hb hgc h1
    obtain ⟨n, en, -⟩ := hg c hc1
    simp only at e
    rw [en] at e
    have : (2 : ℤ) * n = 2 * na + 1 := by
      have : (2 : ℝ) * n = 2 * na + 1 := by rw [e]; ring
      exact_mod_cast this
    omega
  intro w hw
  obtain ⟨n, en, hn⟩ := hg w hw
  have hlim : Tendsto (fun z => Φ z - Φ' z) (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) := by
    simpa using hm.sub hm'
  have hev : (fun z => Φ z - Φ' z) =ᶠ[𝓝[J.openStrip] (J.modulus : ℂ)] fun _ => Φ w - Φ' w := by
    refine eventually_nhdsWithin_of_forall fun z hz => ?_
    obtain ⟨m, em, hzm⟩ := hg z hz
    have : m = n := by
      have : (Φ z - Φ' z).im / (2 * π) = (Φ w - Φ' w).im / (2 * π) :=
        le_antisymm (not_lt.1 (key w hw z hz)) (not_lt.1 (key z hz w hw))
      rw [em, en] at this
      exact_mod_cast this
    show Φ z - Φ' z = Φ w - Φ' w
    rw [hzm, hn, this]
  exact sub_eq_zero.1 (tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds).symm

/-- One side of `growth_det`: `A` is a prefix of `A'`. -/
theorem growth_det_prefix (I J J' : AnnularCut) (u : ℝ) (A A' : Curve) (hI : I.marked) (hsep : I.separated)
    (hA : LineData I A) (hA' : LineData I A') (hD' : Driven I A') (hc : A.Prefix A')
    (hJ : I.growthCut A u J) (hJ' : I.growthCut A' u J') : J = J' := by
  obtain ⟨τ, hτ, he⟩ := hc
  obtain ⟨ho, hm, hmod, -, -, T, hT, hstub, hg⟩ := hJ
  obtain ⟨ho', hm', hmod', -, -, T', hT', hstub', hg'⟩ := hJ'
  have hτ0 : 0 < τ := by
    refine hτ.1.lt_of_ne fun h => ?_
    have h1 : A.finish = A'.start := by
      rw [← he, IGBlueprint.Lib.N47_3Fin.run_part_one, ← h]
      rfl
    obtain ⟨w, hw, e⟩ := hA.2.2.1
    rw [h1, hA'.2.1] at e
    have : w = (I.driver : ℂ) * Complex.I := OnePoint.coe_injective e
    rw [this] at hw
    simp [AnnularCut.openStrip] at hw
  have hpp : A.part 0 T = A'.part 0 (τ * T) := by
    rw [← he]
    exact IGBlueprint.Lib.N1_1.part_part A' hτ ⟨hT.1.le, hT.2.le⟩
  rw [hpp] at hstub hg
  have hT1 : τ * T ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hτ0 hT.1, by nlinarith [hτ.2, hT.2, hT.1]⟩
  have hTT : τ * T = T' := by
    rcases lt_trichotomy (τ * T) T' with h | h | h
    · have := modulus_falls I J J' A' _ _ hI hA' hD' hT1.1 h hT'.2 hm hm' ho ho' hstub hstub'
      rw [hmod, hmod'] at this
      exact absurd this (lt_irrefl u)
    · exact h
    · have := modulus_falls I J' J A' _ _ hI hA' hD' hT'.1 h hT1.2 hm' hm ho' ho hstub' hstub
      rw [hmod, hmod'] at this
      exact absurd this (lt_irrefl u)
  rw [hTT] at hstub hg
  have hstubs : J.stub = J'.stub := hstub.trans hstub'.symm
  have htime : J.time = J'.time := by
    obtain ⟨e, he1, he2⟩ := hm.2.2.2.2.2.2.2.1
    obtain ⟨e', he1', he2'⟩ := hm'.2.2.2.2.2.2.2.1
    exact time_det e e' _ _ he1 he1' (he2.1.symm.trans (hstubs.trans he2'.1))
  have hf := hm.2.2.2.2.2.2.1
  have hf' := hm'.2.2.2.2.2.2.1
  have hJm : 0 < J.modulus := hm.2.2.2.1
  have houter : J.outer = J'.outer := ho.trans ho'.symm
  have hmods : J.modulus = J'.modulus := hmod.trans hmod'.symm
  obtain ⟨o, st, t, md, d, f⟩ := J
  obtain ⟨o', st', t', md', d', f'⟩ := J'
  dsimp only at houter hstubs htime hmods
  subst houter hstubs htime hmods
  obtain ⟨Φ, c1, v1, m1, d1, a1, b1⟩ := hg
  obtain ⟨Φ', c2, v2, m2, d2, a2, b2⟩ := hg'
  have hEq := phi_unique I ⟨o, st, t, md, d, f⟩ hI hJm Φ Φ' c1 c2 v1 v2 m1 m2
  have tr : ∀ (x : ℂ) (l : Filter ℂ), Tendsto Φ' (𝓝[AnnularCut.openStrip ⟨o, st, t, md, d, f⟩] x) l →
      Tendsto Φ (𝓝[AnnularCut.openStrip ⟨o, st, t, md, d, f⟩] x) l := fun x l h =>
    h.congr' (eventually_nhdsWithin_of_forall fun z hz => (hEq hz).symm)
  have hdd : d = d' := tip_one I ⟨o, st, t, md, d, f⟩ A' T' Φ d d' hI hA' hD' hT' hm ho hstub c1 v1 m1 d1
    (tr _ _ d2)
  subst hdd
  have hff : f = f' := by
    refine force_one I ⟨o, st, t, md, d, f⟩ A' T' Φ f f' hI hsep hA' hD' hT' hm ho hstub c1 v1 m1 d1
      ⟨by show d ≤ f; linarith [hf.1], by show f ≤ d + fullTurn; linarith [hf.2]⟩
      ⟨by show d ≤ f'; linarith [hf'.1], by show f' ≤ d + fullTurn; linarith [hf'.2]⟩ ⟨a1, b1⟩ ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨z, hz, h⟩ := a2 y hy
      exact ⟨z, hz, tr _ _ h⟩
    · intro y hy
      obtain ⟨z, hz, h⟩ := b2 y hy
      exact ⟨z, hz, tr _ _ h⟩
  subst hff
  rfl

/-- **A growth cut is determined by the cut, the line and the level.** The lines are comparable by `lines_nested` (c1). -/
theorem growth_det (p : PairParameters) (I J J' : AnnularCut) (h : Fld I.window) (u : ℝ) (A A' : Curve) (hI : I.marked)
    (hsep : I.separated) (hA : I.lineBefore p h false A) (hA' : I.lineBefore p h false A')
    (hD : Driven I A) (hD' : Driven I A') (hc : A.Prefix A' ∨ A'.Prefix A)
    (hJ : I.growthCut A u J) (hJ' : I.growthCut A' u J') : J = J' := by
  have d : LineData I A := ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩
  have d' : LineData I A' := ⟨hA'.1, hA'.2.1, hA'.2.2.1, hA'.2.2.2.1⟩
  rcases hc with hc | hc
  · exact growth_det_prefix I J J' u A A' hI hsep d d' hD' hc hJ hJ'
  · exact (growth_det_prefix I J' J u A' A hI hsep d' d hD hc hJ' hJ).symm

end IGBlueprint.QGrow

/-! 79.1, `Transport` in the form of ig-max (`ig-Q-groupL.md` section 2), from named pieces (igx-s2, 23 Dec).
`GrowSome`   some measurable growth exists at level `s`. Supplier: piece `Grow` (s3, x1) and Measurability (c3).
`Fiber`      under `K J` the field grows `I` to `J` itself. PROVED below.
`Order`      two levels `u < s` are two times `T < T'` on one stopped line. PROVED below from `Nested` and
             `DrivenLines` (s4), with `modulus_falls` of GrowthEdgeRoot.
`Remainder`  (a), LOCALITY. NO SUPPLIER: what is left of the line of `I` after the stub of `J` is a line of `J`
             in the restricted field. The line may be followed a little further than asked: where it touches
             the stub it ends on the left edge of `J`, and `lineBefore` wants an end inside the strip.
`GrowGrow`   (c), deterministic: a growth of a growth is a growth. Supplier: s2 (boundary values of the maps).
`CrossCarries` (b), the first half. Supplier: s2; needs (a) for the full lines and, after a collision, the piece
             of the second line in the closed pocket. Not split yet. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root79Transport
open IGBlueprint AnnularCut

/-- A curve of the strip of `I`, seen in the plane. -/
def phys (I : AnnularCut) (A : Curve) : Curve := A.map (I.logPoint ∘ value)

/-- `J` is grown from `I` along `A` up to the time `T`. -/
def GrownAt (I : AnnularCut) (A : Curve) (T : ℝ) (J : AnnularCut) : Prop :=
  T ∈ Ioo (0 : ℝ) 1 ∧ J.stub = I.stub.join (phys I (A.part 0 T)) ∧ I.grownAlong (A.part 0 T) J

/-- The premises under which `Transport` speaks about `J`. -/
def Fit (p : PairParameters) (I : AnnularCut) (s : ℝ) (K : AnnularCut → Measure (Fld I.window))
    (J : AnnularCut) : Prop :=
  J.marked → J.modulus = s → HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated

def Good (p : PairParameters) (I : AnnularCut) : Prop :=
  I.marked ∧ I.separated ∧ I.outer.matched p

/-- The statement, as ig-max words it. -/
def Transport (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → ∀ s ∈ Ioo 0 I.modulus,
    ∀ K : AnnularCut → Measure (Fld I.window), Given (I.gaussian p) (I.unselectedGrowth p s) id K →
      ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked → J.modulus = s →
        HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated →
        (∀ᵐ h ∂K J, (I.crossing (I.experiment p h) ↔
          J.crossing (J.experiment p (restrictField J.window h)))) ∧
        ∀ᵐ h ∂K J, ∀ u ∈ Ioo 0 s, ∀ J', I.grownIn p h u J' →
          J.grownIn p (restrictField J.window h) u J'

/-! ### Pieces -/

def Nested (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ A A', I.lineBefore p h false A → I.lineBefore p h false A' → A.Prefix A' ∨ A'.Prefix A

/-- Piece `DrivenLines` (s4): a stopped line continues the generated ray of the stub. -/
def DrivenLines (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p, ∀ A, I.lineBefore p h false A → IGBlueprint.QGrow.Driven I A

def GrowSome (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∃ F, I.grows p s F

def Fiber (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus,
    ∀ K : AnnularCut → Measure (Fld I.window), Given (I.gaussian p) (I.unselectedGrowth p s) id K →
      I.grows p s (I.unselectedGrowth p s) →
      ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), ∀ᵐ h ∂K J, I.grownIn p h s J

def Order (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ u s : ℝ, 0 < u → u < s → s < I.modulus →
    ∀ J J', I.grownIn p h s J → I.grownIn p h u J' →
      ∃ (A : Curve) (T T' : ℝ), I.lineBefore p h false A ∧ T < T' ∧ GrownAt I A T J ∧ GrownAt I A T' J'

def Remainder (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus,
    ∀ K : AnnularCut → Measure (Fld I.window), Given (I.gaussian p) (I.unselectedGrowth p s) id K →
      ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked → J.modulus = s →
        HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated →
        ∀ᵐ h ∂K J, ∀ A T, I.lineBefore p h false A → GrownAt I A T J → ∀ T₁ ∈ Ioo T 1,
          ∃ T₂ ∈ Ico T₁ 1, ∃ B : Curve, J.lineBefore p (restrictField J.window h) false B ∧
            phys J B = phys I (A.part T T₂) ∧
            interior {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ J.base} = ∅

def GrowGrow : Prop :=
  ∀ (I J J' : AnnularCut) (A B : Curve) (T T' T₂ : ℝ),
    I.marked → J.marked → J'.marked → J.outer = I.outer → J'.outer = I.outer →
    GrownAt I A T J → GrownAt I A T' J' → T < T' → T' < T₂ → T₂ < 1 →
    A.Simple → A.start = I.start false → A.trace ⊆ I.strip ∪ I.base →
    B.Simple → B.start = J.start false → B.trace ⊆ J.strip ∪ J.base →
    interior {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ J.base} = ∅ →
    phys J B = phys I (A.part T T₂) →
      J.time < J'.time ∧ J.stub.StrictPrefix J'.stub ∧
        ∃ T'' : ℝ, GrownAt J B T'' J'

def CrossCarries (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus,
    ∀ K : AnnularCut → Measure (Fld I.window), Given (I.gaussian p) (I.unselectedGrowth p s) id K →
      ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked → J.modulus = s →
        HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated →
        ∀ᵐ h ∂K J, (I.crossing (I.experiment p h) ↔
          J.crossing (J.experiment p (restrictField J.window h)))

/-! ### The derivation -/

/-- An almost sure fact about the field is almost sure under almost every conditional law. -/
theorem ae_given {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    {F : Ω → X} {K : X → Measure Ω} (hK : Given P F id K) {Q : Ω → Prop} (h : ∀ᵐ ω ∂P, Q ω) :
    ∀ᵐ x ∂P.map F, ∀ᵐ ω ∂K x, Q ω := by
  obtain ⟨hF, -, hKm, -, joint⟩ := hK
  set N := toMeasurable P {ω | ¬ Q ω} with hN
  have Nm : MeasurableSet N := measurableSet_toMeasurable _ _
  have N0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h
  have km : AEMeasurable (fun x => K x N) (P.map F) :=
    (Measure.measurable_coe Nm).comp_aemeasurable hKm
  have z : ∫⁻ x, K x N ∂P.map F = 0 := by
    rw [lintegral_map' km hF]
    have := joint univ N MeasurableSet.univ Nm
    simp only [mem_univ, true_and, id_eq, preimage_univ, Measure.restrict_univ] at this
    rw [← this]
    exact N0
  filter_upwards [(lintegral_eq_zero_iff' km).1 z] with x hx
  refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) hx)
  exact subset_toMeasurable _ _ hω

/-! ### `Order` and `Fiber`, proved -/

open Metric in
open IGBlueprint.Lib.N30_1FinKoebe (Ann) in
open IGBlueprint.QGrow IGBlueprint.Lib.RingGrowth IGBlueprint.Lib.N79_1RingEdge in
/-- A larger hole has a modulus which is not larger (the first half of `smaller_modulus`). -/
theorem le_modulus {A B : Set ℂ} {a b : ℝ} {f g : ℂ → ℂ} (hf : RingMap A a f) (hg : RingMap B b g)
    (hAB : A ⊆ B) : b ≤ a := by
  set U := Ann (Real.exp (-a)) 1 with hU
  set V := Ann (Real.exp (-b)) 1 with hV
  set h : ℂ → ℂ := Function.invFunOn f U ∘ g with hh
  have hsub : ball (0 : ℂ) 1 \ B ⊆ ball 0 1 \ A := sdiff_subset_sdiff_right hAB
  have hmem : ∀ z ∈ V, g z ∈ ball (0 : ℂ) 1 \ A := fun z hz => hsub (hg.bij.mapsTo hz)
  have hfh : ∀ z ∈ V, f (h z) = g z := fun z hz => hf.bij.surjOn.rightInvOn_invFunOn (hmem z hz)
  have hmaps : MapsTo h V U := fun z hz => hf.bij.surjOn.mapsTo_invFunOn (hmem z hz)
  have hdiff : DifferentiableOn ℂ h V :=
    (differentiableOn_inv (isOpen_ann _ _) hf.diff hf.bij).comp hg.diff hmem
  have hout : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ V, ρ < ‖z‖ → 1 - ε < ‖h z‖ := by
    intro ε hε
    obtain ⟨r, hr, hr'⟩ := hf.back (1 - ε) (by linarith)
    obtain ⟨ρ, hρ, hρ'⟩ := hg.out (1 - r) (by linarith)
    refine ⟨ρ, hρ, fun z hz hzρ => hr' _ (hmaps hz) ?_⟩
    rw [hfh z hz]
    have := hρ' z hz hzρ
    linarith
  have hexp : ∀ c : ℝ, 0 < c → Real.exp (-c) < 1 := fun c hc => Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨hle, heq⟩ := goalGrow _ _ h (Real.exp_pos (-b)) (hexp b hg.pos) (Real.exp_pos (-a)) hdiff hmaps hout
  have := Real.exp_le_exp.1 hle
  linarith

/-- Cuts with the same outer observation and stub have the same modulus. -/
theorem same_modulus {J J' : AnnularCut} (hJ : J.marked) (hJ' : J'.marked) (ho : J.outer = J'.outer)
    (hs : J.stub = J'.stub) : J.modulus = J'.modulus := by
  obtain ⟨F, hF, -⟩ := IGBlueprint.QGrow.cut_ringMap J hJ
  obtain ⟨F', hF', -⟩ := IGBlueprint.QGrow.cut_ringMap J' hJ'
  have hfill : J.fill = J'.fill := by unfold AnnularCut.fill; rw [hs]
  rw [← ho, ← hfill] at hF'
  exact le_antisymm (le_modulus hF' hF subset_rfl) (le_modulus hF hF' subset_rfl)

/-- A time on a stopped line is a time on every longer one. -/
theorem shorten (I : AnnularCut) (A A' : Curve) (hA : IGBlueprint.QGrow.LineData I A)
    (hA' : IGBlueprint.QGrow.LineData I A') (hc : A.Prefix A') (T : ℝ) (hT : T ∈ Ioo (0 : ℝ) 1) :
    ∃ T₂ ∈ Ioo (0 : ℝ) 1, A.part 0 T = A'.part 0 T₂ := by
  obtain ⟨τ, hτ, he⟩ := hc
  have hτ0 : 0 < τ := by
    refine hτ.1.lt_of_ne fun h => ?_
    have h1 : A.finish = A'.start := by
      rw [← he, IGBlueprint.Lib.N47_3Fin.run_part_one, ← h]
      rfl
    obtain ⟨w, hw, e⟩ := hA.2.2.1
    rw [h1, hA'.2.1] at e
    have : w = (I.driver : ℂ) * Complex.I := OnePoint.coe_injective e
    rw [this] at hw
    simp [AnnularCut.openStrip] at hw
  refine ⟨τ * T, ⟨mul_pos hτ0 hT.1, by nlinarith [hτ.2, hT.2, hT.1]⟩, ?_⟩
  rw [← he]
  exact IGBlueprint.Lib.N1_1.part_part A' hτ ⟨hT.1.le, hT.2.le⟩

theorem order (p : PairParameters) (hn : Nested p) (hd : DrivenLines p) : Order p := by
  intro I good
  filter_upwards [hn I good.1 good.2.1, hd I good.1 good.2.1] with h nest drive
  intro u s _ hus _ J J' hJ hJ'
  obtain ⟨A0, hA0, ho, hm, hmod, -, -, T0, hT0, hst, hg⟩ := hJ
  obtain ⟨A1, hA1, ho', hm', hmod', -, -, T1, hT1, hst', hg'⟩ := hJ'
  have ld : ∀ A, I.lineBefore p h false A → IGBlueprint.QGrow.LineData I A :=
    fun A hA => ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩
  have key : ∀ (A : Curve) (T T' : ℝ), I.lineBefore p h false A → GrownAt I A T J → GrownAt I A T' J' →
      T < T' := by
    intro A T T' hA g g'
    rcases lt_trichotomy T' T with c | c | c
    · have := IGBlueprint.QGrow.modulus_falls I J' J A T' T good.1 (ld A hA) (drive A hA) g'.1.1 c
        g.1.2 hm' hm ho' ho g'.2.1 g.2.1
      rw [hmod, hmod'] at this
      exact absurd this (not_lt.2 hus.le)
    · have hs : J.stub = J'.stub := by rw [g.2.1, g'.2.1, c]
      have := same_modulus hm hm' (ho.trans ho'.symm) hs
      rw [hmod, hmod'] at this
      exact absurd this hus.ne'
    · exact c
  rcases nest A0 A1 hA0 hA1 with c | c
  · obtain ⟨T, hT, e⟩ := shorten I A0 A1 (ld _ hA0) (ld _ hA1) c T0 hT0
    have g : GrownAt I A1 T J := by
      refine ⟨hT, ?_, ?_⟩
      · rw [← e]; exact hst
      · rw [← e]; exact hg
    have g' : GrownAt I A1 T1 J' := ⟨hT1, hst', hg'⟩
    exact ⟨A1, T, T1, hA1, key A1 T T1 hA1 g g', g, g'⟩
  · obtain ⟨T, hT, e⟩ := shorten I A1 A0 (ld _ hA1) (ld _ hA0) c T1 hT1
    have g' : GrownAt I A0 T J' := by
      refine ⟨hT, ?_, ?_⟩
      · rw [← e]; exact hst'
      · rw [← e]; exact hg'
    have g : GrownAt I A0 T0 J := ⟨hT0, hst, hg⟩
    exact ⟨A0, T0, T, hA0, key A0 T0 T hA0 g g', g, g'⟩

theorem separated_of_injective {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (f : X → Y) (hm : Measurable f) (hf : Function.Injective f) : MeasurableSpace.CountablySeparated X := by
  obtain ⟨S, hS, hsep⟩ := exists_seq_separating Y MeasurableSet.empty (univ : Set Y)
  refine ⟨⟨range fun n => f ⁻¹' S n, countable_range _, ?_, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact hm (hS n)
  · intro x _ y _ h
    exact hf (hsep (f x) trivial (f y) trivial fun n => h _ ⟨n, rfl⟩)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
instance outer_separated : MeasurableSpace.CountablySeparated OuterObservation := by
  haveI : StandardBorelSpace DirectedPair := inferInstanceAs (StandardBorelSpace (Curve × Curve))
  haveI : StandardBorelSpace ((Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  haveI : StandardBorelSpace ((Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  haveI : StandardBorelSpace (Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  haveI : StandardBorelSpace ((Bool → ℝ × ℝ) × Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  exact separated_of_injective (fun M : OuterObservation =>
    (M.paths,M.receiverEnds,M.jumps,M.offsets,M.seeds,M.spots))
    (Measurable.of_comap_le le_rfl)
    (fun M N h => by
      cases M; cases N
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
instance cut_separated : MeasurableSpace.CountablySeparated AnnularCut := by
  haveI : StandardBorelSpace (Curve × ℝ × ℝ × ℝ × ℝ) := inferInstance
  obtain ⟨S, hS, hsep⟩ := exists_seq_separating OuterObservation MeasurableSet.empty (univ : Set OuterObservation)
  obtain ⟨T, hT, hsep'⟩ := exists_seq_separating (Curve × ℝ × ℝ × ℝ × ℝ) MeasurableSet.empty univ
  let f : AnnularCut → OuterObservation := fun I => I.outer
  let g : AnnularCut → Curve × ℝ × ℝ × ℝ × ℝ := fun I => (I.stub,I.time,I.modulus,I.driver,I.force)
  have hfg : Measurable fun I : AnnularCut => (I.outer,I.stub,I.time,I.modulus,I.driver,I.force) :=
    Measurable.of_comap_le le_rfl
  have hf : Measurable f := measurable_fst.comp hfg
  have hg : Measurable g := measurable_snd.comp hfg
  refine ⟨⟨range (fun n => f ⁻¹' S n) ∪ range (fun n => g ⁻¹' T n),
    (countable_range _).union (countable_range _), ?_, ?_⟩⟩
  · rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact hf (hS n)
    · exact hg (hT n)
  · intro I _ J _ h
    have h1 : f I = f J := hsep (f I) trivial (f J) trivial fun n => h _ (Or.inl ⟨n, rfl⟩)
    have h2 : g I = g J := hsep' (g I) trivial (g J) trivial fun n => h _ (Or.inr ⟨n, rfl⟩)
    cases I; cases J
    simp only [f, g, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h2
    subst h1
    rfl

/-- `Given` puts the conditional law on the fiber. -/
theorem fiber_given {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [Nonempty X] {P : Measure Ω} {F : Ω → X}
    {K : X → Measure Ω} (hK : Given P F id K) : ∀ᵐ x ∂P.map F, ∀ᵐ ω ∂K x, F ω = x := by
  have hF : AEMeasurable F P := hK.1
  obtain ⟨S, hS, hsep⟩ := exists_seq_separating X MeasurableSet.empty (univ : Set X)
  set G := hF.mk F with hG
  have Gm : Measurable G := hF.measurable_mk
  have hKm := hK.2.2.1
  have joint := hK.2.2.2.2
  have one : ∀ C : Set X, MeasurableSet C → ∀ᵐ x ∂P.map F, x ∈ C → K x (G ⁻¹' Cᶜ) = 0 := by
    intro C Cm
    have Bm : MeasurableSet (G ⁻¹' Cᶜ) := Gm Cm.compl
    have z : ∫⁻ x in C, K x (G ⁻¹' Cᶜ) ∂P.map F = 0 := by
      have km : AEMeasurable (fun x => K x (G ⁻¹' Cᶜ)) (P.map F) :=
        (Measure.measurable_coe Bm).comp_aemeasurable hKm
      rw [Measure.restrict_map_of_aemeasurable hF Cm,
        lintegral_map' (by rw [← Measure.restrict_map_of_aemeasurable hF Cm]; exact km.restrict) hF.restrict, ← joint C (G ⁻¹' Cᶜ) Cm Bm]
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hF.ae_eq_mk)
      intro e
      apply hω.2
      have e' : F ω = G ω := e
      show G ω ∈ C
      rw [← e']
      exact hω.1
    have km : AEMeasurable (fun x => K x (G ⁻¹' Cᶜ)) ((P.map F).restrict C) :=
      ((Measure.measurable_coe Bm).comp_aemeasurable hKm).restrict
    exact (ae_restrict_iff' Cm).1 ((lintegral_eq_zero_iff' km).1 z)
  have all : ∀ᵐ x ∂P.map F, ∀ n,
      (x ∈ S n → K x (G ⁻¹' (S n)ᶜ) = 0) ∧ (x ∈ (S n)ᶜ → K x (G ⁻¹' (S n)ᶜᶜ) = 0) :=
    ae_all_iff.2 fun n => (one (S n) (hS n)).and (one (S n)ᶜ (hS n).compl)
  have same : ∀ᵐ x ∂P.map F, ∀ᵐ ω ∂K x, F ω = G ω :=
    ae_given hK hF.ae_eq_mk
  filter_upwards [all, same] with x hx hs
  have : ∀ᵐ ω ∂K x, ∀ n, (G ω ∈ S n ↔ x ∈ S n) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases c : x ∈ S n
    · refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) ((hx n).1 c))
      exact fun g => hω (iff_of_true g c)
    · refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) ((hx n).2 c))
      rw [compl_compl]
      show G ω ∈ S n
      by_contra g
      exact hω (iff_of_false g c)
  filter_upwards [this, hs] with ω h1 h2
  rw [h2]
  exact hsep (G ω) trivial x trivial h1

theorem fiber (p : PairParameters) : Fiber p := by
  intro I _ s _ K hK grows
  haveI : Nonempty AnnularCut := ⟨I⟩
  filter_upwards [fiber_given hK, ae_given hK grows.2.1] with J h1 h2
  filter_upwards [h1, h2] with h e g
  rwa [e] at g

theorem transport (p : PairParameters) (hg : GrowSome p) (hn : Nested p) (hd : DrivenLines p)
    (hr : Remainder p) (hgg : GrowGrow) (hc : CrossCarries p) : Transport p := by
  intro I hm hs hmm s hsI K hK
  have good : Good p I := ⟨hm, hs, hmm⟩
  have grows : I.grows p s (I.unselectedGrowth p s) := by
    letI : Nonempty AnnularCut := ⟨I⟩
    exact Classical.epsilon_spec (hg I good.1 good.2.1 s hsI)
  filter_upwards [fiber p I good s hsI K hK grows, ae_given hK (order p hn hd I good), hr I good s hsI K hK,
    hc I good s hsI K hK] with J fib ord rem cross
  intro hJm hJs hlaw hsep
  refine ⟨cross hJm hJs hlaw hsep, ?_⟩
  filter_upwards [fib, ord, rem hJm hJs hlaw hsep] with h h1 h2 h3
  intro u hu J' hJ'
  obtain ⟨A, T, T', hA, hTT, g1, g2⟩ := h2 u s hu.1 hu.2 hsI.2 J J' h1 hJ'
  have hT' : T' < 1 := g2.1.2
  obtain ⟨T₂, hT₂, B, hB, hphys, hint⟩ :=
    h3 A T hA g1 ((T'+1)/2) ⟨by linarith, by linarith⟩
  obtain ⟨-, -, hJout, -, -, -, -, -⟩ := h1
  obtain ⟨-, -, hJ'out, hJ'm, hJ'mod, -, -, -⟩ := hJ'
  obtain ⟨htime, hpre, T'', g3⟩ := hgg I J J' A B T T' T₂ hm hJm hJ'm hJout hJ'out g1 g2 hTT
    (lt_of_lt_of_le (by linarith) hT₂.1) hT₂.2 hA.1 hA.2.1 hA.2.2.2.1 hB.1 hB.2.1 hB.2.2.2.1
    hint hphys
  exact ⟨B, hB, hJ'out.trans hJout.symm, hJ'm, hJ'mod, htime, hpre, T'', g3⟩

end IGBlueprint.Root79Transport

#print axioms IGBlueprint.Root79Transport.transport
