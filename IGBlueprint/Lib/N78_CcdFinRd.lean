import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N78_DiskLift
import IGBlueprint.Lib.N78_EdgeAngle
import IGBlueprint.Lib.N77_1FinMixAna

/-!
# `CutCoding` of node 78.1: the coded maps of a marked cut

`Rd I L`: `L` is `logPoint` on the closed strip, in the coordinates `(re / modulus, im)`. `Ze I ζ`: `ζ` is the disk lift on the open strip.
Both exist for a marked cut (`rd_ex`, `ze_ex`), and together with `marked` they are a projection of a Borel set as soon as `marked` is (`read_ana`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open TopologicalSpace (denseSeq denseRange_denseSeq)
open IGBlueprint.Piece IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing
open IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
open IGBlueprint.Lib.N77_1Fin (Ana)

namespace IGBlueprint.Lib.N78_CcdFin

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- Codes of `logPoint`. -/
abbrev Lgp := C(unitInterval × ℝ, Sph)

scoped instance : MeasurableSpace Lgp := borel Lgp
scoped instance : BorelSpace Lgp := ⟨rfl⟩

theorem lgp_std : StandardBorelSpace Lgp := by
  have : CompleteSpace Sph := complete_of_compact
  infer_instance

def zz (s : ℝ) (p : unitInterval × ℝ) : ℂ := (((p.1 : ℝ) * s : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I

def Rd (I : AnnularCut) (L : Lgp) : Prop := ∀ p, L p = I.logPoint (zz I.modulus p)

def Ze (I : AnnularCut) (ζ : PhiC) : Prop := (∀ p, ζ p = I.diskLift (wOf I.modulus p))

theorem zz_cont (s : ℝ) : Continuous (zz s) := by unfold zz; fun_prop

theorem zz_cl {s : ℝ} (hs : 0 < s) (p : unitInterval × ℝ) : zz s p ∈ closure (N79_1Edge.strip s) := by
  have h : N79_1Edge.strip s = Complex.re ⁻¹' Ioo 0 s := rfl
  rw [h, Complex.closure_preimage_re, closure_Ioo hs.ne]
  have h1 := p.1.2.1; have h2 := p.1.2.2
  show (zz s p).re ∈ Icc 0 s
  have : (zz s p).re = p.1 * s := by simp [zz]
  rw [this]
  exact ⟨by positivity, by nlinarith⟩

/-- `logPoint` is continuous on the closed strip. -/
theorem lp_cont {I : AnnularCut} (h : I.marked) : ContinuousOn I.logPoint (closure (N79_1Edge.strip I.modulus)) := by
  have h1 : ContinuousOn I.map (closure (pt '' ann (Real.exp (-I.modulus)))) := h.2.2.2.2.1.2
  have hc : Continuous fun z : ℂ => pt (Complex.exp (z - (I.modulus : ℂ))) := GACross.continuous_pt.comp (by fun_prop)
  exact h1.comp hc.continuousOn fun w hw => map_mem_closure (f := fun z : ℂ => pt (Complex.exp (z - (I.modulus : ℂ)))) hc hw fun v hv => mem_image_of_mem pt (exp_mem_ann hv)

theorem rd_ex {I : AnnularCut} (h : I.marked) : ∃ L, Rd I L :=
  ⟨⟨fun p => I.logPoint (zz I.modulus p), (lp_cont h).comp_continuous (zz_cont _) fun p => zz_cl h.2.2.2.1 p⟩, fun _ => rfl⟩

theorem ze_ex {I : AnnularCut} (h : I.marked) : ∃ ζ, Ze I ζ :=
  ⟨⟨fun p => I.diskLift (wOf I.modulus p), (N78_Member.diskLift_spec I h).1.continuousOn.comp_continuous (continuous_wOf _)
    fun p => wOf_mem h.2.2.2.1 p⟩, fun _ => rfl⟩

/-- The codes of the two maps read `logPoint` and the disk coordinate. -/
theorem gr_spec {I : AnnularCut} (h : I.marked) {f : Maps} {κ : Code} (hG : (I, f, κ) ∈ Gr) {w : ℂ} (hw : w ∈ N79_1Edge.strip I.modulus) :
    I.logPoint w = logCode f κ I.modulus w ∧ I.diskLog w = kfun κ I.modulus (Complex.exp (w - (I.modulus : ℂ))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h8⟩ := h
  obtain ⟨f', κ', hG', hv, -⟩ := ring_forward' I h1 h2 h3 h4 h5 h6 h8
  obtain ⟨hp, hf, hk⟩ := hG
  obtain ⟨-, hf', hk'⟩ := hG'
  change pole ∈ cut ga gb I at hp
  obtain rfl : f = f' := diskGood_unique hp hf hf'
  obtain rfl : κ = κ' := annGood_unique hk hk'
  have e1 : I.logPoint w = logCode f κ I.modulus w := hv _ (exp_mem_ann hw)
  refine ⟨e1, ?_⟩
  obtain ⟨g, hg, hg'⟩ := chart_data h1
  obtain rfl : f = g := diskGood_unique hp hf hg
  set k := kfun κ I.modulus (Complex.exp (w - (I.modulus : ℂ))) with hk0
  have hkb : k ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hk.maps _).1
  have e2 : f (clamp k) = I.outer.diskChart (pt k) := by
    rw [hg', clamp_of_mem (ball_subset_closedBall hkb)]
  have e3 : pt (value (I.logPoint w)) = I.outer.diskChart (pt k) := by
    rw [e1, ← e2]
    show pt (fval f k) = _
    rw [pt_fval hp hf hkb]
  show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = k
  rw [e3, inverse_disc h1.2.2.2.1 hkb]
  rfl

/-- The disk lift is the lift which tends to `0` at the outer edge at height `0`. -/
theorem ze_iff {I : AnnularCut} (h : I.marked) (ζ : PhiC) : Ze I ζ ↔
    (∀ p, Complex.exp (ζ p) = I.diskLog (wOf I.modulus p)) ∧ Near I.modulus ζ I.modulus 0 := by
  have hs := h.2.2.2.1
  obtain ⟨a1, a2, a3⟩ := N78_Member.diskLift_spec I h
  constructor
  · intro hz
    exact ⟨fun p => by rw [hz p]; exact a2 _ (wOf_mem hs p), (near_iff hs hz _ _).1 a3⟩
  · rintro ⟨h1, h2⟩
    set φ : ℂ → ℂ := fun w => ζ (qOf I.modulus w) with hφ
    have e : ∀ p, ζ p = φ (wOf I.modulus p) := fun p => by rw [hφ]; simp only; rw [qOf_wOf hs]
    have h3 := (near_iff hs e _ _).2 h2
    have hc : ContinuousOn (fun w => φ w - I.diskLift w) (N79_1Edge.strip I.modulus) :=
      (ζ.continuous.comp_continuousOn (continuousOn_qOf hs)).sub a1.continuousOn
    have h4 : ∀ w ∈ N79_1Edge.strip I.modulus, Complex.exp (φ w - I.diskLift w) = 1 := by
      intro w hw
      have b1 := h1 (qOf I.modulus w)
      rw [wOf_qOf hs hw] at b1
      have b2 := a2 w hw
      rw [Complex.exp_sub, show Complex.exp (φ w) = I.diskLog w from b1, b2, div_self]
      rw [← b2]; exact Complex.exp_ne_zero _
    have h5 : Tendsto (fun w => φ w - I.diskLift w) (𝓝[N79_1Edge.strip I.modulus] (I.modulus : ℂ)) (𝓝 0) := by
      simpa using h3.sub a3
    intro p
    have hw := wOf_mem hs p
    have hc' : IsPreconnected (N79_1Edge.strip I.modulus) := (N78_Member.convex_openStrip I).isPreconnected
    have hne : (𝓝[N79_1Edge.strip I.modulus] (I.modulus : ℂ)).NeBot := neBot_strip hs (by simp [hs.le])
    have h6 : Tendsto (fun w => φ w - I.diskLift w) (𝓝[N79_1Edge.strip I.modulus] (I.modulus : ℂ)) (𝓝 (φ (wOf I.modulus p) - I.diskLift (wOf I.modulus p))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact N78_Member.const_of_exp_eq_one (N78_Member.isOpen_openStrip I) hc' hc h4 hw hv
    rw [e]
    exact sub_eq_zero.1 (tendsto_nhds_unique h6 h5)

/-- The angle at a height of the outer edge, read from the coded lift. -/
theorem edge_iff {I : AnnularCut} (h : I.marked) {ζ : PhiC} (hz : Ze I ζ) (y : ℝ) (P : ℝ → Prop) :
    P (I.edgeAngle y) ↔ ∃ c : ℂ, Near I.modulus ζ ((I.modulus : ℂ) + y * Complex.I) c ∧ P c.im := by
  have hs := h.2.2.2.1
  have hne : (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)).NeBot := neBot_strip hs (by simp [hs.le])
  have key : ∀ c, Near I.modulus ζ ((I.modulus : ℂ) + y * Complex.I) c → I.edgeAngle y = c.im := fun c hc => by
    have := (near_iff hs hz _ _).2 hc
    exact congrArg Complex.im (Tendsto.limUnder_eq this)
  constructor
  · intro hP
    obtain ⟨c, hc⟩ := AnnularCut.exists_edge_limit I h y
    have hc' := (near_iff hs hz _ _).1 hc
    exact ⟨c, hc', by rwa [← key c hc']⟩
  · rintro ⟨c, hc, hP⟩
    rwa [key c hc]

/-- The open strip in the closed one. -/
def inj (p : Dom2) : unitInterval × ℝ := (⟨p.1, Ioo_subset_Icc_self p.1.2⟩, p.2)

theorem inj_dense : DenseRange fun n => inj (denseSeq Dom2 n) := by
  have hc : Continuous inj := by unfold inj; fun_prop
  refine DenseRange.comp (g := inj) ?_ (denseRange_denseSeq _) hc
  intro p
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have h1 : (p.1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact p.1.2
  obtain ⟨u, hu, hu'⟩ := Metric.mem_closure_iff.1 h1 ε hε
  refine ⟨_, ⟨(⟨u, hu⟩, p.2), rfl⟩, ?_⟩
  rw [Prod.dist_eq]
  exact max_lt hu' (by simpa [inj] using hε)

theorem zz_inj (s : ℝ) (p : Dom2) : zz s (inj p) = wOf s p := rfl

/-- The Borel relation behind `read_ana`. -/
def Rel (q : (AnnularCut × Lgp × PhiC) × Maps × Code) : Prop :=
  (q.1.1, q.2.1, q.2.2) ∈ Gr ∧ (∀ n : ℕ, q.1.2.1 (inj (denseSeq Dom2 n)) = logCode q.2.1 q.2.2 q.1.1.modulus (wOf q.1.1.modulus (denseSeq Dom2 n))) ∧
    (∀ n : ℕ, Complex.exp (q.1.2.2 (denseSeq Dom2 n)) =
      kfun q.2.2 q.1.1.modulus (Complex.exp (wOf q.1.1.modulus (denseSeq Dom2 n) - (q.1.1.modulus : ℂ)))) ∧
    Near q.1.1.modulus q.1.2.2 q.1.1.modulus 0

theorem rel_meas : MeasurableSet {q | Rel q} := by
  have := maps_standard
  have := code_standard
  have := lgp_std
  have mI : Measurable fun q : (AnnularCut × Lgp × PhiC) × Maps × Code => q.1.1 := measurable_fst.fst
  have mL : Measurable fun q : (AnnularCut × Lgp × PhiC) × Maps × Code => q.1.2.1 := measurable_fst.snd.fst
  have mζ : Measurable fun q : (AnnularCut × Lgp × PhiC) × Maps × Code => q.1.2.2 := measurable_fst.snd.snd
  have mf : Measurable fun q : (AnnularCut × Lgp × PhiC) × Maps × Code => q.2.1 := measurable_snd.fst
  have mk : Measurable fun q : (AnnularCut × Lgp × PhiC) × Maps × Code => q.2.2 := measurable_snd.snd
  have ms : Measurable fun q : (AnnularCut × Lgp × PhiC) × Maps × Code => q.1.1.modulus := measurable_gs.comp mI
  have mw : ∀ p : Dom2, Measurable fun q : (AnnularCut × Lgp × PhiC) × Maps × Code => wOf q.1.1.modulus p := fun p => by
    have h : Continuous fun s : ℝ => wOf s p := by unfold wOf; fun_prop
    exact h.measurable.comp ms
  have h1 : MeasurableSet {q : (AnnularCut × Lgp × PhiC) × Maps × Code | (q.1.1, q.2.1, q.2.2) ∈ Gr} := (mI.prodMk (mf.prodMk mk)) measurableSet_Gr
  have h2 : MeasurableSet (⋂ n : ℕ, {q : (AnnularCut × Lgp × PhiC) × Maps × Code | q.1.2.1 (inj (denseSeq Dom2 n)) =
      logCode q.2.1 q.2.2 q.1.1.modulus (wOf q.1.1.modulus (denseSeq Dom2 n))}) := .iInter fun n =>
    measurableSet_eq_fun ((ContinuousEvalConst.continuous_eval_const _).measurable.comp mL) (measurable_logCode mf mk ms (mw _))
  have h3 : MeasurableSet (⋂ n : ℕ, {q : (AnnularCut × Lgp × PhiC) × Maps × Code | Complex.exp (q.1.2.2 (denseSeq Dom2 n)) =
      kfun q.2.2 q.1.1.modulus (Complex.exp (wOf q.1.1.modulus (denseSeq Dom2 n) - (q.1.1.modulus : ℂ)))}) := .iInter fun n =>
    measurableSet_eq_fun (Complex.measurable_exp.comp ((ContinuousEvalConst.continuous_eval_const _).measurable.comp mζ))
      (measurable_kfun mk ms (Complex.measurable_exp.comp ((mw _).sub (Complex.measurable_ofReal.comp ms))))
  have h4 := measurableSet_Near ms mζ (Complex.measurable_ofReal.comp ms) (measurable_const (a := (0 : ℂ)))
  refine (h1.inter (h2.inter (h3.inter h4))).congr ?_
  ext q
  simp only [mem_inter_iff, mem_iInter]
  exact Iff.rfl

theorem rel_iff {I : AnnularCut} (h : I.marked) (L : Lgp) (ζ : PhiC) : (Rd I L ∧ Ze I ζ) ↔ ∃ y : Maps × Code, Rel ((I, L, ζ), y) := by
  have hs := h.2.2.2.1
  constructor
  · rintro ⟨hL, hz⟩
    obtain ⟨f, κ, hG, -⟩ := ring_forward' I h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2
    obtain ⟨z1, z2⟩ := (ze_iff h ζ).1 hz
    refine ⟨(f, κ), hG, fun n => ?_, fun n => ?_, z2⟩
    · show L _ = _
      rw [hL, zz_inj]; exact (gr_spec h hG (wOf_mem hs _)).1
    · exact (z1 _).trans (gr_spec h hG (wOf_mem hs _)).2
  · rintro ⟨⟨f, κ⟩, hG, h1, h2, h3⟩
    change ∀ n : ℕ, L _ = logCode f κ I.modulus _ at h1
    change ∀ n : ℕ, Complex.exp (ζ _) = kfun κ I.modulus _ at h2
    constructor
    · have hc : Continuous fun p => I.logPoint (zz I.modulus p) := (lp_cont h).comp_continuous (zz_cont _) fun p => zz_cl hs p
      have := inj_dense.equalizer L.continuous hc (funext fun n => ?_)
      · exact fun p => congrFun this p
      · show L _ = _
        rw [h1]; exact (gr_spec h hG (wOf_mem hs _)).1.symm
    · refine (ze_iff h ζ).2 ⟨?_, h3⟩
      have hd := (N78_Member.diskLift_spec I h)
      have hc : Continuous fun p => Complex.exp (I.diskLift (wOf I.modulus p)) :=
        Complex.continuous_exp.comp (hd.1.continuousOn.comp_continuous (continuous_wOf _) fun p => wOf_mem hs p)
      have := (denseRange_denseSeq Dom2).equalizer (Complex.continuous_exp.comp ζ.continuous) hc (funext fun n => ?_)
      · intro p; exact (congrFun this p).trans (hd.2.1 _ (wOf_mem hs p))
      · show Complex.exp (ζ _) = Complex.exp _
        rw [h2, hd.2.1 _ (wOf_mem hs _)]; exact (gr_spec h hG (wOf_mem hs _)).2.symm

/-- **A marked cut with its two codes is a projection of a Borel set.** -/
theorem read_ana (hM : Ana fun I : AnnularCut => I.marked) : Ana fun z : AnnularCut × Lgp × PhiC => z.1.marked ∧ Rd z.1 z.2.1 ∧ Ze z.1 z.2.2 := by
  have := maps_standard
  have := code_standard
  have h1 : Ana fun z : AnnularCut × Lgp × PhiC => ∃ y : Maps × Code, Rel (z, y) := .ex (.of_meas (measurableSet_setOfPred.1 rel_meas))
  refine ((hM.comp measurable_fst).and h1).congr fun z => ?_
  exact and_congr_right fun h => (rel_iff h z.2.1 z.2.2).symm

/-! ### `marked` -/

theorem marked_ana (hR : ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Set (AnnularCut × Y)), MeasurableSet Q ∧
    ∀ I : AnnularCut, I.outer.good → I.fill ⊆ I.outer.region → IsCompact I.fill → 0 < I.modulus →
      Extended I.map (pt '' AnnularCut.ring I.modulus) I.region → I.logPoint (I.driver*Complex.I) = I.stub.finish →
      I.force-I.driver ∈ Icc 0 fullTurn → I.fits →
      ((∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ I.readsTip e) ↔ ∃ y, (I, y) ∈ Q)) :
    Ana fun I : AnnularCut => I.marked := by
  obtain ⟨Y, i1, i2, Q, hQ, hQ'⟩ := hR
  obtain ⟨Y', i1', i2', Q', hQm, hQ''⟩ := mapAnalytic
  have a1 : Ana fun I : AnnularCut => ∃ y, (I, y) ∈ Q := ⟨Y, i1, i2, _, measurableSet_setOfPred.1 hQ, fun _ => Iff.rfl⟩
  have a2 : Ana fun I : AnnularCut => ∃ y, (I, y) ∈ Q' := ⟨Y', i1', i2', _, measurableSet_setOfPred.1 hQm, fun _ => Iff.rfl⟩
  refine (a2.and a1).congr fun I => ?_
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (hQ'' I).2 h
    exact ⟨h1, h2, h3, h4, h5, h6, h7, (hQ' I h1 h2 h3 h4 h5 h6 h7 h8).2 h', h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h', h8⟩
    exact ⟨(hQ'' I).1 ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, (hQ' I h1 h2 h3 h4 h5 h6 h7 h8).1 h'⟩

end IGBlueprint.Lib.N78_CcdFin
