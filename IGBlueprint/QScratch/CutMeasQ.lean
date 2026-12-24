import IGBlueprint.QScratch.MapAnalyticQ

/-! # The chosen maps of an annular cut are measurable in the cut

`AnnularCut.map`, `diskLift` and `diskTurn` are choices. There are one Borel set of cuts which contains every marked
cut and jointly measurable functions of (cut, point of the strip) which are, on that set, the covering `logPoint` of
the region, the disc coordinate `diskLog`, its logarithm `diskLift` and, wherever a continuous argument of the
derivative normalised at the outer edge exists, `diskTurn`. The disc map and the ring map of a cut of the set are
coded by one point of a Polish space (`N80_4MapAnalytic`), and the code is unique. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_1CutMeas

noncomputable section

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- The codes of the cuts: the outer data are simple enough, the stub starts at `0`, and the two maps are those of
the cut. -/
def Codes : Set (AnnularCut × Maps × Code) :=
  {q | q ∈ Gr ∧ q.1 ∈ Simple ∧ q.1.stub.start = pt 0 ∧ CondF q.1 q.2.1 q.2.2}

theorem measurableSet_Codes : MeasurableSet Codes := by
  have mx : Measurable fun q : AnnularCut × Maps × Code => q.1 := measurable_fst
  have mf : Measurable fun q : AnnularCut × Maps × Code => q.2.1 := measurable_snd.fst
  have mk : Measurable fun q : AnnularCut × Maps × Code => q.2.2 := measurable_snd.snd
  have h1 : MeasurableSet {q : AnnularCut × Maps × Code | q.1 ∈ Simple} := mx measurableSet_Simple
  have h2 : MeasurableSet {q : AnnularCut × Maps × Code | q.1.stub.start = pt 0} :=
    measurableSet_eq_fun (measurable_run (measurable_gc.comp mx) measurable_const) measurable_const
  exact measurableSet_Gr.inter (h1.inter (h2.inter (measurableSet_CondF mx mf mk)))

theorem codes_unique {x : AnnularCut} {y y' : Maps × Code} (h : (x, y) ∈ Codes) (h' : (x, y') ∈ Codes) :
    y = y' := by
  obtain ⟨⟨hp, hdk, han⟩, -⟩ := h
  obtain ⟨⟨-, hdk', han'⟩, -⟩ := h'
  have hf : y.1 = y'.1 := diskGood_unique hp hdk hdk'
  change AnnGood gc gs x y.1 y.2 at han
  change AnnGood gc gs x y'.1 y'.2 at han'
  rw [← hf] at han'
  exact Prod.ext hf (annGood_unique han han')

/-- The set of cuts is Borel and the code is a Borel function of the cut. -/
theorem exists_code : ∃ (G : Set AnnularCut) (y : AnnularCut → Maps × Code),
    MeasurableSet G ∧ Measurable y ∧ (∀ x ∈ G, (x, y x) ∈ Codes) ∧ ∀ x z, (x, z) ∈ Codes → x ∈ G := by
  have := maps_standard
  have := code_standard
  have : StandardBorelSpace Codes := measurableSet_Codes.standardBorel
  have hm : Measurable fun q : Codes => q.1.1 := measurable_fst.comp measurable_subtype_coe
  have hinj : Function.Injective fun q : Codes => q.1.1 := by
    rintro ⟨⟨x, y⟩, h⟩ ⟨⟨x', y'⟩, h'⟩ (e : x = x')
    subst e
    obtain rfl := codes_unique h h'
    rfl
  have emb := hm.measurableEmbedding hinj
  have : Nonempty (Maps × Code) :=
    ⟨(ContinuousMap.const _ (pt 0), ContinuousMap.const _ 0)⟩
  obtain ⟨y, hy, hye⟩ := emb.exists_measurable_extend (g := fun q : Codes => q.1.2)
    (measurable_snd.comp measurable_subtype_coe) (fun _ => this)
  refine ⟨range fun q : Codes => q.1.1, y, emb.measurableSet_range, hy, ?_,
    fun x z h => ⟨⟨(x, z), h⟩, rfl⟩⟩
  rintro _ ⟨q, rfl⟩
  have : y q.1.1 = q.1.2 := congrFun hye q
  show (q.1.1, y q.1.1) ∈ Codes
  rw [this]
  exact q.2

theorem code_of_marked {x : AnnularCut} (h : x.marked) : ∃ z, (x, z) ∈ Codes := by
  obtain ⟨hgood, hfill, hfc, hs, hext, htip, hforce, ⟨e, he, hstub, -⟩, hfit⟩ := h
  obtain ⟨f, κ, hG, -, huc, htip', -, hdisj⟩ := ring_forward' x hgood hfill hfc hs hext htip hfit
  have h0 : x.stub.start = pt 0 := by rw [hstub]; exact prefix_start e he _
  exact ⟨(f, κ), hG, ((good_iff x).1 hgood).1, h0,
    (disjoint_iff_far x).1 hdisj, (uc_iff hs).1 huc, htip', hforce⟩

/-- What a code says about its cut. -/
theorem facts {x : AnnularCut} {f : Maps} {κ : Code} (h : (x, f, κ) ∈ Codes) :
    x.outer.good ∧ x.fill ⊆ x.outer.region ∧ 0 < x.modulus ∧
      Extended x.map (pt '' AnnularCut.ring x.modulus) x.region ∧ x.fits ∧
      DifferentiableOn ℂ (fun w => kfun κ x.modulus (Complex.exp (w - (x.modulus : ℂ)))) (strip x.modulus) ∧
      ∀ w ∈ strip x.modulus, x.logPoint w = logCode f κ x.modulus w ∧
        x.diskLog w = kfun κ x.modulus (Complex.exp (w - (x.modulus : ℂ))) ∧
        x.diskLog w ≠ 0 := by
  obtain ⟨hG, hS, h0, hfar, huck, htip, -⟩ := h
  have hG' := hG
  obtain ⟨hp, hdk, han⟩ := hG'
  change pole ∈ cut ga gb x at hp
  change DiskGood ga gb x f at hdk
  change AnnGood gc gs x f κ at han
  have hs : 0 < x.modulus := han.pos
  have hgood : x.outer.good := (good_iff x).2 ⟨hS, chart_of_code x f hp hdk⟩
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf0 : f (clamp 0) = x.stub.start := by rw [h0, hdk.zero]
  have hst : x.stub.start ∈ x.outer.region := by
    show x.stub.start ∈ region ga gb x
    rw [← image_disc hp hdk, ← hf0]
    refine ⟨_, mem_image_of_mem _ h0b, ?_⟩
    exact pt_fval hp hdk h0b
  obtain ⟨hfill, -, -, hext, -, hfit, hmap⟩ := ring_marked_pre x f κ hG hgood hst
    ((disjoint_iff_far x).2 hfar) ((uc_iff hs).2 huck) htip
  refine ⟨hgood, hfill, hs, hext, hfit, ?_, fun w hw => ?_⟩
  · exact (han.holo).comp ((differentiable_id.sub_const _).cexp).differentiableOn
      fun w hw => exp_mem_ann hw
  set u := kfun κ x.modulus (Complex.exp (w - (x.modulus : ℂ))) with hu
  have hlog : x.logPoint w = f (clamp u) := hmap _ (exp_mem_ann hw)
  have hu1 : ‖u‖ < 1 := (han.maps _).1
  have hub : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hu1
  have hucl : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hub
  obtain ⟨f₀, hf₀, hf₀e⟩ := chart_data hgood
  obtain rfl : f₀ = f := diskGood_unique hp hf₀ hdk
  have hchart : x.outer.diskChart (pt u) = x.logPoint w := by
    rw [hlog, hf₀e (clamp u), clamp_of_mem hucl]
  have hpt : pt (value (x.logPoint w)) = x.logPoint w := by
    rw [hlog]
    exact pt_fval hp hdk hub
  have hdisc : pt u ∈ disc := mem_image_of_mem pt hub
  have hinj : InjOn x.outer.diskChart disc := hgood.2.2.2.1.1.2.2.1.injOn
  have hD : x.diskLog w = u := by
    show value (InverseOn x.outer.diskChart disc (pt (value (x.logPoint w)))) = u
    rw [hpt]
    have h3 : ∃ z, z ∈ disc ∧ x.outer.diskChart z = x.logPoint w := ⟨_, hdisc, hchart⟩
    have h4 := Classical.epsilon_spec h3
    have : InverseOn x.outer.diskChart disc (x.logPoint w) = pt u :=
      hinj h4.1 hdisc (h4.2.trans hchart.symm)
    rw [this]
    rfl
  refine ⟨hlog, hD, fun hz => ?_⟩
  have hu0 : u = 0 := hD.symm.trans hz
  have hreg : x.logPoint w ∈ x.region :=
    hext.1.2.2.1.mapsTo (mem_image_of_mem pt (exp_mem_ann hw))
  have h5 : x.logPoint w = x.stub.start := by rw [hlog, hu0, hf0]
  refine hreg.2 ?_
  rw [h5]
  intro hc
  exact connectedComponentIn_subset _ _ hc ⟨0, unitInterval.zero_mem, rfl⟩

theorem measurable_Lsum_fam {X : Type*} [MeasurableSpace X] {F : X → ℂ → ℂ} {s : X → ℝ} {w : X → ℂ}
    (hF : Measurable fun p : X × ℂ => F p.1 p.2) (hs : Measurable s) (hw : Measurable w) (m : ℕ) :
    Measurable fun x => Lsum (F x) (s x) (w x) m := by
  have hb : Measurable fun x => (N79_1Edge.base (s x) m : ℂ) := by
    refine Complex.measurable_ofReal.comp ?_
    unfold N79_1Edge.base
    exact hs.mul_const _
  have hF' : ∀ g : X → ℂ, Measurable g → Measurable fun x => F x (g x) :=
    fun g hg => hF.comp (measurable_id.prodMk hg)
  unfold Lsum
  refine (Complex.measurable_log.comp (hF' _ hb)).add (Finset.measurable_sum _ fun j _ => ?_)
  refine Complex.measurable_log.comp ((hF' _ ?_).div (hF' _ ?_))
  · exact hb.add ((hw.sub hb).const_mul _)
  · exact hb.add ((hw.sub hb).const_mul _)

theorem measurable_limLsum {X : Type*} [MeasurableSpace X] {F : X → ℂ → ℂ} {s : X → ℝ} {w : X → ℂ}
    (hF : Measurable fun p : X × ℂ => F p.1 p.2) (hs : Measurable s) (hw : Measurable w) :
    Measurable fun x => limUnder atTop fun m : ℕ => Lsum (F x) (s x) (w x) m :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun m x => Lsum (F x) (s x) (w x) m)
    fun m => (measurable_Lsum_fam hF hs hw m).stronglyMeasurable).measurable

/-- The derivative as a limit of difference quotients. -/
def dquot (F : ℂ → ℂ) (v : ℂ) : ℂ :=
  limUnder atTop fun k : ℕ => ((k : ℂ) + 1) * (F (v + ((k : ℂ) + 1)⁻¹) - F v)

theorem dquot_eq {F : ℂ → ℂ} {v : ℂ} (h : DifferentiableAt ℂ F v) : dquot F v = deriv F v := by
  have h0 : Tendsto (fun k : ℕ => ((k : ℂ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
      rw [Complex.ofReal_zero] at h2
      refine h2.congr fun k => ?_
      simp [one_div]
    · exact inv_ne_zero (Nat.cast_add_one_ne_zero k)
  have h2 := h.hasDerivAt.tendsto_slope_zero.comp h0
  refine Tendsto.limUnder_eq (h2.congr fun k => ?_)
  simp

theorem measurable_dquot {X : Type*} [MeasurableSpace X] {F : X → ℂ → ℂ}
    (hF : Measurable fun p : X × ℂ => F p.1 p.2) : Measurable fun p : X × ℂ => dquot (F p.1) p.2 := by
  refine (StronglyMeasurable.limUnder (l := atTop)
    (f := fun (k : ℕ) (p : X × ℂ) => ((k : ℂ) + 1) * (F p.1 (p.2 + ((k : ℂ) + 1)⁻¹) - F p.1 p.2))
    fun k => Measurable.stronglyMeasurable ?_).measurable
  exact ((hF.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hF).const_mul _

section
variable (y : AnnularCut → Maps × Code)

/-- The disc coordinate read from the code. -/
def Dc (p : AnnularCut × ℂ) : ℂ :=
  kfun (y p.1).2 p.1.modulus (Complex.exp (p.2 - (p.1.modulus : ℂ)))

/-- The direction of the derivative of the logarithm of the disc coordinate. -/
def Uc (p : AnnularCut × ℂ) : ℂ :=
  (dquot (fun v => Dc y (p.1, v)) p.2 / Dc y p) /
    (‖dquot (fun v => Dc y (p.1, v)) p.2 / Dc y p‖ : ℂ)

def Lc (p : AnnularCut × ℂ) : ℂ :=
  limUnder atTop fun m : ℕ => Lsum (fun v => Dc y (p.1, v)) p.1.modulus p.2 m

def Tc (p : AnnularCut × ℂ) : ℝ :=
  (limUnder atTop fun m : ℕ => Lsum (fun v => Uc y (p.1, v)) p.1.modulus p.2 m).im

variable {y}

theorem measurable_modulus : Measurable fun p : AnnularCut × ℂ => p.1.modulus :=
  measurable_gs.comp measurable_fst

theorem measurable_Dc (hy : Measurable y) : Measurable (Dc y) := by
  have hmy : Measurable fun p : AnnularCut × ℂ => y p.1 := hy.comp measurable_fst
  exact measurable_kfun hmy.snd measurable_modulus
    (Complex.measurable_exp.comp
      (measurable_snd.sub (Complex.measurable_ofReal.comp measurable_modulus)))

theorem shift {E : AnnularCut × ℂ → ℂ} (hE : Measurable E) :
    Measurable fun q : (AnnularCut × ℂ) × ℂ => E (q.1.1, q.2) :=
  hE.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

theorem measurable_Uc (hy : Measurable y) : Measurable (Uc y) := by
  have hq : Measurable fun p : AnnularCut × ℂ => dquot (fun v => Dc y (p.1, v)) p.2 :=
    measurable_dquot (F := fun x v => Dc y (x, v)) (measurable_Dc hy)
  have h : Measurable fun p : AnnularCut × ℂ => dquot (fun v => Dc y (p.1, v)) p.2 / Dc y p :=
    hq.div (measurable_Dc hy)
  exact h.div (Complex.measurable_ofReal.comp h.norm)

theorem measurable_Lc (hy : Measurable y) : Measurable (Lc y) :=
  measurable_limLsum (F := fun (p : AnnularCut × ℂ) v => Dc y (p.1, v))
    (s := fun p => p.1.modulus) (w := fun p => p.2)
    (shift (measurable_Dc hy)) measurable_modulus measurable_snd

theorem measurable_Tc (hy : Measurable y) : Measurable (Tc y) :=
  Complex.measurable_im.comp
    (measurable_limLsum (F := fun (p : AnnularCut × ℂ) v => Uc y (p.1, v))
      (s := fun p => p.1.modulus) (w := fun p => p.2)
      (shift (measurable_Uc hy)) measurable_modulus measurable_snd)

end

/-- **The chosen maps of a cut are measurable in the cut.** -/
theorem cut_measurable : ∃ (G : Set AnnularCut) (P : AnnularCut × ℂ → Sph) (D L : AnnularCut × ℂ → ℂ)
    (T : AnnularCut × ℂ → ℝ),
    MeasurableSet G ∧ Measurable P ∧ Measurable D ∧ Measurable L ∧ Measurable T ∧
    (∀ I : AnnularCut, I.marked → I ∈ G) ∧
    ∀ I ∈ G, I.outer.good ∧ I.fill ⊆ I.outer.region ∧ 0 < I.modulus ∧
      Extended I.map (pt '' AnnularCut.ring I.modulus) I.region ∧ I.fits ∧
      ∀ w ∈ I.openStrip, P (I, w) = I.logPoint w ∧ D (I, w) = I.diskLog w ∧ L (I, w) = I.diskLift w ∧
        ∀ a : ℂ → ℝ, Lift I.openStrip I.diskLift a →
          Tendsto a (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) → T (I, w) = I.diskTurn w := by
  obtain ⟨G, y, hG, hy, hyG, hGy⟩ := exists_code
  have hPm : Measurable fun p : AnnularCut × ℂ => logCode (y p.1).1 (y p.1).2 p.1.modulus p.2 := by
    have hmy : Measurable fun p : AnnularCut × ℂ => y p.1 := hy.comp measurable_fst
    exact measurable_logCode hmy.fst hmy.snd measurable_modulus measurable_snd
  refine ⟨G, _, Dc y, Lc y, Tc y, hG, hPm, measurable_Dc hy, measurable_Lc hy, measurable_Tc hy, fun I hI => ?_, fun I hI => ?_⟩
  · obtain ⟨z, hz⟩ := code_of_marked hI
    exact hGy I z hz
  obtain ⟨hgood, hfill, hs, hext, hfit, hd, hw⟩ := facts (hyG I hI)
  refine ⟨hgood, hfill, hs, hext, hfit, fun w hwI => ?_⟩
  change w ∈ strip I.modulus at hwI
  have hDe : ∀ v ∈ strip I.modulus, Dc y (I, v) = I.diskLog v := fun v hv => ((hw v hv).2.1).symm
  have hDd : DifferentiableOn ℂ (fun v => Dc y (I, v)) (strip I.modulus) := hd
  have hD0 : ∀ v ∈ strip I.modulus, Dc y (I, v) ≠ 0 := fun v hv => by
    rw [hDe v hv]; exact (hw v hv).2.2
  have h1 : Tendsto (fun v => Dc y (I, v)) (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 1) := by
    have : Tendsto I.diskLog (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 1) := hfit.1
    exact this.congr' (eventually_nhdsWithin_of_forall fun v hv => (hDe v hv).symm)
  have hlift : I.diskLift = N79_1Edge.lift (fun v => Dc y (I, v)) I.modulus := by
    unfold AnnularCut.diskLift N79_1Edge.lift
    congr 1
    funext ζ
    refine propext (and_congr_right fun _ => and_congr_left fun _ => ?_)
    exact forall₂_congr fun v hv => by simp only [hDe v hv]
  obtain ⟨hld, hle, hl0⟩ := lift_spec hs hDd hD0 h1
  rw [← hlift] at hld hle hl0
  have hLe : Lc y (I, w) = I.diskLift w := by
    refine Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq ?_)
    exact eventually_Lsum hs hD0 hld.continuousOn hle hl0 hwI
  refine ⟨((hw w hwI).1).symm, hDe w hwI, hLe, fun a ha ha0 => ?_⟩
  have turn : ∀ b : ℂ → ℝ, Lift I.openStrip I.diskLift b →
      Tendsto b (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) → Tc y (I, w) = b w := by
    intro b hb hb0
    have hg : ∀ v ∈ strip I.modulus,
        dquot (fun u => Dc y (I, u)) v / Dc y (I, v) = deriv I.diskLift v := by
      intro v hv
      have ho := N79_1Edge.isOpen_strip I.modulus
      have h2 : HasDerivAt (fun u => Complex.exp (I.diskLift u))
          (Complex.exp (I.diskLift v) * deriv I.diskLift v) v :=
        (hld.differentiableAt (ho.mem_nhds hv)).hasDerivAt.cexp
      have h3 : (fun u => Complex.exp (I.diskLift u)) =ᶠ[𝓝 v] fun u => Dc y (I, u) :=
        mem_of_superset (ho.mem_nhds hv) fun u hu => hle u hu
      rw [dquot_eq (hDd.differentiableAt (ho.mem_nhds hv)),
        (h2.congr_of_eventuallyEq h3.symm).deriv, hle v hv, mul_comm, mul_div_assoc,
        div_self (hD0 v hv), mul_one]
    have hUe : ∀ v ∈ strip I.modulus, Complex.exp ((b v : ℂ) * Complex.I) = Uc y (I, v) := by
      intro v hv
      obtain ⟨hne, he⟩ := hb.2 v hv
      have hn : (‖deriv I.diskLift v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
      show cis (b v) = (dquot (fun u => Dc y (I, u)) v / Dc y (I, v)) /
        (‖dquot (fun u => Dc y (I, u)) v / Dc y (I, v)‖ : ℂ)
      rw [hg v hv, eq_div_iff hn, mul_comm]
      exact he.symm
    have h0 : ∀ v ∈ strip I.modulus, Uc y (I, v) ≠ 0 := fun v hv => by
      rw [← hUe v hv]; exact Complex.exp_ne_zero _
    have hc : ContinuousOn (fun v => (b v : ℂ) * Complex.I) (strip I.modulus) :=
      (Complex.continuous_ofReal.comp_continuousOn hb.1).mul continuousOn_const
    have hc0 : Tendsto (fun v => (b v : ℂ) * Complex.I) (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) := by
      have := ((Complex.continuous_ofReal.tendsto 0).comp hb0).mul_const Complex.I
      rwa [Complex.ofReal_zero, zero_mul] at this
    have h4 : (limUnder atTop fun m : ℕ => Lsum (fun v => Uc y (I, v)) I.modulus w m) =
        (b w : ℂ) * Complex.I :=
      Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq (eventually_Lsum hs h0 hc hUe hc0 hwI))
    show (limUnder atTop fun m : ℕ => Lsum (fun v => Uc y (I, v)) I.modulus w m).im = b w
    rw [h4]
    simp
  have hspec : Lift I.openStrip I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (p := fun b : ℂ → ℝ => Lift I.openStrip I.diskLift b ∧
      Tendsto b (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0)) ⟨a, ha, ha0⟩
  exact turn _ hspec.1 hspec.2

end

end IGBlueprint.Lib.N78_1CutMeas
