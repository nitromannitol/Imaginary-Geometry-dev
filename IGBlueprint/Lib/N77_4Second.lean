import IGBlueprint.Lib.N77_4Edge
import IGBlueprint.Lib.N77_4Arc
import IGBlueprint.Lib.N29_1X
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N77_4Band
import IGBlueprint.Lib.N77_4DeformCover
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N6_3OpeningSegment
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.S78AnnulusData

/-! Node 77.4, second half: `commonVariable` is constant and every `matchPair` of ribbons has positive mass. The
definitions of `ribbonFull`, `matchPair`, `matchSupport` and the annulus records are those of `S78AnnulusData` in the
wording of the joint round (observed fields, `fits`); the older records do not give the edge limits used here. -/

section Second
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N77_4Second
open scoped Topology
open IGBlueprint IGBlueprint.AnnularCut
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

abbrev Cell := Ribbon × Ribbon

def cellSet (I : AnnularCut) (k : Cell) : Set DirectedPair :=
  {x | lands I k.1 false x.1 ∧ lands I k.2 true x.2}

/-- One ribbon changes, the other stays. -/
def Step (I : AnnularCut) (k k' : Cell) : Prop :=
  matchPair I k.1 k.2 ∧ matchPair I k'.1 k'.2 ∧ (k.1 = k'.1 ∨ k.2 = k'.2)

/-! ## Near pieces (proved): a path in the closed strip close to a model lies in the ribbon up to its flanks -/

theorem run_cont (c : Curve) : Continuous c.run := by
  have : c.run = Set.IccExtend zero_le_one c.rep := by
    funext t
    unfold Curve.run
    split_ifs with h h'
    · rw [Set.IccExtend_of_mem _ _ h]
    · rw [Set.IccExtend_of_le_left _ _ h'.le]; rfl
    · have : 1 ≤ t := by
        by_contra h1; exact h ⟨not_lt.1 h', (not_le.1 h1).le⟩
      rw [Set.IccExtend_of_right_le _ _ this]; rfl
  rw [this]
  exact c.rep.continuous.comp continuous_projIcc

theorem close_reps (X M : Curve) {δ : ℝ} (h : X.fd M < δ) :
    ∃ e : unitInterval ≃o unitInterval, ∀ u, sdist (X.rep u) (M.rep (e u)) < δ := by
  have h1 : matchCost X.rep M.rep < δ := by
    rwa [← IGBlueprint.Lib.CurveBorel.dist_ofRaw, IGBlueprint.Lib.CurveMeas.ofRaw_rep, IGBlueprint.Lib.CurveMeas.ofRaw_rep,
      IGBlueprint.Lib.CurveBorel.dist_eq_fd]
  obtain ⟨e, he⟩ := IGBlueprint.Lib.CurveBorel.exists_mc_lt h1
  exact ⟨e, fun u => (IGBlueprint.Lib.CurveBorel.le_mc _ _ e u).trans_lt he⟩

/-- At an end point on a strip edge: nearby points of the closed strip lie in the inner disk or on a flank. -/
theorem end_near (B : Ribbon) (m : ℝ) (hopen : IsOpen B.inner) (hio : B.inner ⊆ B.outer)
    (hfl : closure B.inner \ B.endFlanks ⊆ B.outer) (hos : B.outer ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m})
    (p : ℂ) {ε0 : ℝ} (hε0 : 0 < ε0) (F : Filter ℝ) [F.NeBot]
    (hsec : ∀ᶠ t in F, connectedComponentIn
      (sBall (pt p) ε0 \ (pt '' {z : ℂ | z.re = 0} ∪ pt '' {z : ℂ | z.re = m})) (B.model.run t) ⊆ B.inner)
    (hlim : Filter.Tendsto B.model.run F (𝓝 (pt p))) (hmod : ∀ᶠ t in F, B.model.run t ∈ B.inner) :
    ∃ η > 0, ∀ y ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}), sdist (pt p) y < η →
      y ∈ B.inner ∪ B.endFlanks := by
  set S : Set ℂ := {z : ℂ | z.re ∈ Ioo 0 m} with hS
  have hpi : Function.Injective pt := OnePoint.coe_injective
  have hcpt : Continuous pt := OnePoint.continuous_coe
  have h1 : ∀ᶠ z in 𝓝 p, sdist (pt p) (pt z) < ε0 := by
    have : Filter.Tendsto (fun z => Real.pi/2 * dist (pt p) (pt z)) (𝓝 p)
        (𝓝 (Real.pi/2 * dist (pt p) (pt p))) :=
      (tendsto_const_nhds.dist (hcpt.tendsto p)).const_mul _
    rw [dist_self, mul_zero] at this
    filter_upwards [this.eventually (gt_mem_nhds hε0)] with z hz
    exact (IGBlueprint.Lib.CurveBorel.sdist_le_dist _ _).trans_lt hz
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hVc : IsPreconnected (pt '' (Metric.ball p ρ ∩ S)) := by
    refine (Convex.isPreconnected ?_).image _ hcpt.continuousOn
    exact (convex_ball p ρ).inter ((convex_Ioo (0 : ℝ) m).linear_preimage Complex.reLm)
  have hU : IsOpen (pt '' Metric.ball p ρ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  obtain ⟨η, hη, hηs⟩ := Metric.isOpen_iff.1 hU (pt p) (mem_image_of_mem _ (Metric.mem_ball_self hρ))
  have hVR : pt '' (Metric.ball p ρ ∩ S) ⊆
      sBall (pt p) ε0 \ (pt '' {z : ℂ | z.re = 0} ∪ pt '' {z : ℂ | z.re = m}) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hρs z hz.1, ?_⟩
    rintro (⟨w, hw, e⟩ | ⟨w, hw, e⟩) <;> obtain rfl := hpi e
    · exact hz.2.1.ne' hw
    · exact hz.2.2.ne hw
  obtain ⟨t, ht1, ht2, ht3⟩ := (hsec.and (hmod.and (hlim.eventually
    (hU.mem_nhds (mem_image_of_mem _ (Metric.mem_ball_self hρ)))))).exists
  have htV : B.model.run t ∈ pt '' (Metric.ball p ρ ∩ S) := by
    obtain ⟨z, hz, e⟩ := ht3
    obtain ⟨w, hw, e'⟩ := hos (hio ht2)
    obtain rfl := hpi (e'.trans e.symm)
    exact ⟨w, ⟨hz, hw⟩, e'⟩
  have hVin : pt '' (Metric.ball p ρ ∩ S) ⊆ B.inner :=
    (hVc.subset_connectedComponentIn htV hVR).trans ht1
  refine ⟨η, hη, fun y hy hd => ?_⟩
  have hyU : y ∈ pt '' Metric.ball p ρ := by
    refine hηs ?_
    rw [Metric.mem_ball, dist_comm]
    exact (IGBlueprint.Lib.CurveBorel.dist_le_sdist _ _).trans_lt hd
  by_cases hyS : y ∈ pt '' S
  · obtain ⟨z, hz, e⟩ := hyU
    obtain ⟨w, hw, e'⟩ := hyS
    obtain rfl := hpi (e'.trans e.symm)
    exact .inl (hVin ⟨w, ⟨hz, hw⟩, e'⟩)
  · have hcl : y ∈ closure B.inner := by
      refine closure_mono (?_ : pt '' Metric.ball p ρ ∩ pt '' S ⊆ B.inner) (hU.inter_closure ⟨hyU, hy⟩)
      rw [← image_inter hpi]
      exact hVin
    refine .inr ?_
    by_contra hf
    exact hyS (hos (hfl ⟨hcl, hf⟩))

theorem near_path (B : Ribbon) (m : ℝ) (hv : B.valid)
    (hf : sectorFull B (pt '' {z : ℂ | z.re = 0} ∪ pt '' {z : ℂ | z.re = m}))
    (hos : B.outer ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m}) (a b : ℂ) (ha : B.entry = pt a) (hb : B.exit = pt b) :
    ∃ ε > 0, ∀ Y : Curve, Y.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) → B.model.fd Y < ε →
      Y.openTrace ⊆ B.inner ∪ B.endFlanks := by
  obtain ⟨hopen, _, ε0, hε0, hs0, hs1⟩ := hf
  obtain ⟨_, hio, hfl, _, _, hst, hfi, hot⟩ := hv
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, B.model.run t ∈ B.inner := fun t ht => hot ⟨t, ht, rfl⟩
  have h0 : Filter.Tendsto B.model.run (𝓝[>] 0) (𝓝 (pt a)) := by
    rw [← ha, ← hst]; exact ((run_cont B.model).tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Filter.Tendsto B.model.run (𝓝[<] 1) (𝓝 (pt b)) := by
    rw [← hb, ← hfi]; exact ((run_cont B.model).tendsto 1).mono_left nhdsWithin_le_nhds
  have m0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), B.model.run t ∈ B.inner := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hin t ht
  have m1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), B.model.run t ∈ B.inner := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using hin t ht
  rw [ha] at hs0; rw [hb] at hs1
  obtain ⟨ηa, hηa, Ha⟩ := end_near B m hopen hio hfl hos a hε0 (𝓝[>] 0) hs0 h0 m0
  obtain ⟨ηb, hηb, Hb⟩ := end_near B m hopen hio hfl hos b hε0 (𝓝[<] 1) hs1 h1 m1
  have hπ := Real.pi_pos
  set ca := ηa/Real.pi with hca
  set cb := ηb/Real.pi with hcb
  have hca0 : 0 < ca := div_pos hηa hπ
  have hcb0 : 0 < cb := div_pos hηb hπ
  set T : Set ℝ := Icc 0 1 ∩ {t | ca ≤ dist (pt a) (B.model.run t) ∧ cb ≤ dist (pt b) (B.model.run t)} with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right
    ((isClosed_le continuous_const (continuous_const.dist (run_cont _))).inter
      (isClosed_le continuous_const (continuous_const.dist (run_cont _))))
  have hK : IsCompact (B.model.run '' T) := hTc.image (run_cont _)
  have hKin : B.model.run '' T ⊆ B.inner := by
    rintro _ ⟨t, ⟨ht, hta, htb⟩, rfl⟩
    refine hin t ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
    · rintro rfl
      have : B.model.run 0 = pt a := hst.trans ha
      rw [this, dist_self] at hta
      exact absurd hta (not_le.2 hca0)
    · rintro rfl
      have : B.model.run 1 = pt b := hfi.trans hb
      rw [this, dist_self] at htb
      exact absurd htb (not_le.2 hcb0)
  obtain ⟨r, hr, hrK⟩ := hK.exists_thickening_subset_open hopen hKin
  refine ⟨min r (min ca cb), lt_min hr (lt_min hca0 hcb0), fun Y htr hd => ?_⟩
  have hd' : Y.fd B.model < min r (min ca cb) := by
    rw [← IGBlueprint.Lib.CurveBorel.dist_eq_fd, dist_comm, IGBlueprint.Lib.CurveBorel.dist_eq_fd]
    exact hd
  obtain ⟨e, he⟩ := close_reps Y B.model hd'
  rintro y ⟨u, hu, rfl⟩
  have huI : u ∈ unitInterval := Ioo_subset_Icc_self hu
  have hyc := htr ⟨u, huI, rfl⟩
  by_cases ha' : sdist (pt a) (Y.run u) < ηa
  · exact Ha _ hyc ha'
  by_cases hb' : sdist (pt b) (Y.run u) < ηb
  · exact Hb _ hyc hb'
  refine .inl (hrK ?_)
  set t := e ⟨u, huI⟩
  have hyt : dist (Y.run u) (B.model.run t) < min r (min ca cb) := by
    have h2 : Y.run u = Y.rep ⟨u, huI⟩ := by unfold Curve.run; rw [dif_pos huI]
    have h3 : B.model.run t = B.model.rep t := by unfold Curve.run; rw [dif_pos t.2]
    rw [h2, h3]
    exact (IGBlueprint.Lib.CurveBorel.dist_le_sdist _ _).trans_lt (he _)
  have far : ∀ (p : Sph) (η : ℝ), ¬ sdist p (Y.run u) < η → 2*(η/Real.pi) ≤ dist p (Y.run u) := by
    intro p η h
    have h2 := (not_lt.1 h).trans (IGBlueprint.Lib.CurveBorel.sdist_le_dist p (Y.run u))
    rw [show 2*(η/Real.pi) = (2*η)/Real.pi by ring, div_le_iff₀ hπ]
    nlinarith
  refine Metric.mem_thickening_iff.2 ⟨B.model.run t, ⟨t, ⟨t.2, ?_, ?_⟩, rfl⟩,
    hyt.trans_le (min_le_left _ _)⟩
  · have h2 := far (pt a) ηa ha'
    have h3 := dist_triangle (pt a) (B.model.run t) (Y.run u)
    rw [dist_comm (B.model.run t)] at h3
    have h4 := hyt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [← hca] at h2
    linarith
  · have h2 := far (pt b) ηb hb'
    have h3 := dist_triangle (pt b) (B.model.run t) (Y.run u)
    rw [dist_comm (B.model.run t)] at h3
    have h4 := hyt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [← hcb] at h2
    linarith

theorem near_land (I : AnnularCut) (B : Ribbon) (s : Bool) (hv : B.valid)
    (hf : ribbonFull B (I.base ∪ I.oneEdge)) (hos : B.outer ⊆ I.strip)
    (hstart : B.model.start = I.start s) (hfin : B.model.finish ∈ I.oneEdge) :
    ∃ ε > 0, ∀ X : Curve, B.model.fd X < ε → X.start = I.start s → X.trace ⊆ closure I.strip →
      X.finish ∈ I.receive s → X.firstTime I.oneEdge = 1 → lands I B s X := by
  have he : B.entry = I.start s := by
    obtain ⟨_, _, _, _, _, hst, _, _⟩ := hv
    exact hst.symm.trans hstart
  have hx : B.exit ∈ I.oneEdge := by
    obtain ⟨_, _, _, _, _, _, hfi, _⟩ := hv
    exact hfi ▸ hfin
  obtain ⟨b, _, hb⟩ := hx
  obtain ⟨ε, hε, H⟩ := near_path B I.modulus hv hf.2.1 hos _ b he hb.symm
  exact ⟨ε, hε, fun X hd hs ht hr h1 =>
    ⟨hs.trans he.symm, H X ht hd, hr, fun _ h => h.1, h1⟩⟩

/-! ## Open pieces -/

section Deform
open IGBlueprint.Lib.N77_4 (Ribbons Good Serves turn)

noncomputable def cellOf (k : Ribbons) : Cell :=
  (⟨k.V, k.U, k.A, k.a.start, k.a.finish, k.E, k.a⟩,
    ⟨k.W, k.Z, k.B, k.a'.start, k.a'.finish, k.E', k.a'⟩)

theorem atInfinity_deck (j : ℤ) : atInfinity (deck j) = OnePoint.map (fun w : ℂ => w + turn j) :=
  congrArg OnePoint.map (funext fun w => IGBlueprint.Lib.N77_4.deck_eq j w)

/-- The statement of `deformation`, word for word. -/
theorem deformation_proved (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (hr : ∀ s, IsPreconnected (I.receive s)) : ∃ level : Curve → Curve → ℕ,
    (∀ X Y, I.crossing (X,Y) → 0 < level X Y →
      ∃ X', I.crossing (X',Y) ∧ ∃ δ > 0, ∀ X'', X'.fd X'' < δ → I.crossing (X'',Y) →
        ∃ Y', I.crossing (X'',Y') ∧ ∃ η > 0, ∀ Y'', Y'.fd Y'' < η → I.crossing (X'',Y'') →
          level X'' Y'' < level X Y) ∧
    ∃ C : Set Cell, C.Countable ∧ (∀ k ∈ C, matchPair I k.1 k.2) ∧
      ∀ X Y, I.crossing (X,Y) → level X Y = 0 →
        ∃ k ∈ C, lands I k.1 false X ∧ I.crossing (X, k.2.model) := by
  set F : IGBlueprint.Lib.N77_4.Frame := ⟨I.modulus, I.driver, I.force⟩ with hF
  have hm : 0 < F.modulus := hI.2.2.2.1
  have hsF : F.force - F.driver ∈ Ioo 0 fullTurn := hs
  refine ⟨IGBlueprint.Lib.N77_4.level,
    IGBlueprint.Lib.N77_4.deform_xing F hm hs I.receive, ?_⟩
  obtain ⟨C, cC, good, serve⟩ := IGBlueprint.Lib.N77_4.cover F hm hsF I.receive
  refine ⟨cellOf '' C, cC.image _, ?_, fun X Y h hl => ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    have G := good k hk
    obtain ⟨sa, sa', -, -, -, -⟩ := IGBlueprint.Lib.N77_4.walls_of_xing hm hsF G.xing
    have valid : ∀ {a : Curve} {A : SphereMap} {V U E : Set Sph},
        IGBlueprint.Lib.N77_4Band.Tube I.modulus a A V U E → a.Simple →
        (⟨V, U, A, a.start, a.finish, E, a⟩ : Ribbon).valid ∧
          ribbonFull ⟨V, U, A, a.start, a.finish, E, a⟩ (I.base ∪ I.oneEdge) := by
      intro a A V U E T s
      refine ⟨⟨⟨T.ext, T.zero, T.inf⟩, T.sub, T.cl, T.front, s, rfl, rfl, T.model⟩,
        ⟨T.isOpen, T.ends, T.chord⟩, ⟨T.isOpen, T.onWalls, T.sector⟩, T.flank⟩
    obtain ⟨v1, f1⟩ := valid G.first sa
    obtain ⟨v2, f2⟩ := valid G.second sa'
    refine ⟨v1, v2, f1, f2, G.strip, fun j => ?_, fun j hj => ?_, G.xing⟩
    · rw [atInfinity_deck]
      exact G.apart j
    · rw [atInfinity_deck]
      exact G.self j hj
  · obtain ⟨k, hk, hstart, htrace, hx⟩ := serve X Y h hl
    refine ⟨cellOf k, ⟨k, hk, rfl⟩, ⟨hstart, htrace, hx.2.1, ?_, ?_⟩, hx⟩
    · rintro z hz
      exact hz.1
    · obtain ⟨-, -, pX, -, W, -⟩ := IGBlueprint.Lib.N77_4.walls_of_xing hm hsF hx
      refine le_antisymm (csInf_le ?_ (mem_insert _ _))
        (le_csInf (insert_nonempty _ _) ?_)
      · refine ⟨0, ?_⟩
        rintro t (rfl | ⟨ht, -⟩)
        exacts [zero_le_one, ht.1]
      · rintro t (rfl | ⟨ht, hin⟩)
        · exact le_rfl
        by_contra hlt
        push Not at hlt
        obtain ⟨z, hz, e⟩ := hin
        rw [IGBlueprint.Lib.N77_4.run_eq_pt pX ht] at e
        have lt := W.ult t ⟨ht.1, hlt⟩
        rw [← OnePoint.coe_injective e] at lt
        exact absurd (show z.re = I.modulus from hz) lt.ne

end Deform

/-- IG.tex 34986-35135, the deterministic content of the multiplicity argument. `level` is the largest
multiplicity of a bad point. First clause: push the first path with the second held, then the second with the
first held, and the level drops, stably. Second clause: at level zero the pair fits into countably many
disjoint ribbons. -/
theorem deformation (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (hr : ∀ s, IsPreconnected (I.receive s)) : ∃ level : Curve → Curve → ℕ,
    (∀ X Y, I.crossing (X,Y) → 0 < level X Y →
      ∃ X', I.crossing (X',Y) ∧ ∃ δ > 0, ∀ X'', X'.fd X'' < δ → I.crossing (X'',Y) →
        ∃ Y', I.crossing (X'',Y') ∧ ∃ η > 0, ∀ Y'', Y'.fd Y'' < η → I.crossing (X'',Y'') →
          level X'' Y'' < level X Y) ∧
    ∃ C : Set Cell, C.Countable ∧ (∀ k ∈ C, matchPair I k.1 k.2) ∧
      ∀ X Y, I.crossing (X,Y) → level X Y = 0 →
        ∃ k ∈ C, lands I k.1 false X ∧ I.crossing (X, k.2.model) :=
  deformation_proved I hI hs hr

/-- A crossing path close to the model of the first ribbon lands in it. -/
theorem near_first (I : AnnularCut) (B C : Ribbon) (h : matchPair I B C) :
    ∃ ε > 0, ∀ X Y : Curve, I.crossing (X,Y) → B.model.fd X < ε → lands I B false X := by
  obtain ⟨hvB, _, hfB, _, hou, _, _, hcr⟩ := h
  have h1 := hcr.1.1 false
  simp only [Bool.false_eq_true, if_false] at h1
  obtain ⟨ε, hε, H⟩ := near_land I B false hvB hfB (subset_union_left.trans hou) h1.2.1 h1.2.2.1
  refine ⟨ε, hε, fun X Y hXY hd => ?_⟩
  have h2 := hXY.1.1 false
  simp only [Bool.false_eq_true, if_false] at h2
  exact H X hd h2.2.1 h2.2.2.2.1 hXY.2.1 h2.2.2.2.2.1

theorem near_second (I : AnnularCut) (B C : Ribbon) (h : matchPair I B C) :
    ∃ ε > 0, ∀ X Y : Curve, I.crossing (X,Y) → C.model.fd Y < ε → lands I C true Y := by
  obtain ⟨_, hvC, _, hfC, hou, _, _, hcr⟩ := h
  have h1 := hcr.1.1 true
  simp only [if_true] at h1
  obtain ⟨ε, hε, H⟩ := near_land I C true hvC hfC (subset_union_right.trans hou) h1.2.1 h1.2.2.1
  refine ⟨ε, hε, fun X Y hXY hd => ?_⟩
  have h2 := hXY.1.1 true
  simp only [if_true] at h2
  exact H Y hd h2.2.1 h2.2.2.2.1 hXY.2.2 h2.2.2.2.2.1

/-! ## Proved: a path landing in a ribbon crosses the other model (IG.tex 35091-35140) -/

open IGBlueprint.Lib.N29_1

theorem at_re {f : ℝ → ℂ} (hf : ProperLine f) (x : ℝ) : ∃ t, (f t).re = x := by
  obtain ⟨t₁, h₁⟩ := (hf.lo.eventually (eventually_lt_atBot x)).exists
  obtain ⟨t₂, h₂⟩ := (hf.hi.eventually (eventually_gt_atTop x)).exists
  obtain ⟨t, ht⟩ := intermediate_value_univ t₁ t₂ (Complex.continuous_re.comp hf.cont)
    ⟨le_of_lt h₁, le_of_lt h₂⟩
  exact ⟨t, ht⟩

theorem lines_lower {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hd : ∀ t u, f t ≠ g u) (M a b : ℝ)
    (hfr : ∀ t, M < (f t).re → (f t).im = a) (hgr : ∀ t, M < (g t).re → (g t).im = b) (hab : a < b) :
    downSet f ⊆ downSet g ∧ upSet g ⊆ upSet f ∧ range f ⊆ downSet g ∧ range g ⊆ upSet f := by
  obtain ⟨t0, ht0⟩ := at_re hf (M+1)
  obtain ⟨u0, hu0⟩ := at_re hg (M+1)
  have ha : (f t0).im = a := hfr t0 (by rw [ht0]; linarith)
  have hb : (g u0).im = b := hgr u0 (by rw [hu0]; linarith)
  have hq : g u0 ∈ upSet f := by
    refine hf.mem_upSet_of_ray fun t ht ⟨v, hv⟩ => ?_
    have hre : (f v).re = M+1 := by rw [hv]; simp [hu0]
    have him := hfr v (by rw [hre]; linarith)
    rw [hv] at him
    simp [hb] at him
    linarith
  have hp : f t0 ∈ downSet g := by
    refine hg.mem_downSet_of_ray fun t ht ⟨v, hv⟩ => ?_
    have hre : (g v).re = M+1 := by rw [hv]; simp [ht0]
    have him := hgr v (by rw [hre]; linarith)
    rw [hv] at him
    simp [ha] at him
    linarith
  obtain ⟨hUf, hDf, hdf, hcf, -, hPDf, ⟨Y1, hY1⟩, ⟨Z1, hZ1⟩⟩ := hf.sides
  obtain ⟨hUg, hDg, hdg, hcg, hPUg, -, ⟨Y2, hY2⟩, ⟨Z2, hZ2⟩⟩ := hg.sides
  have hfg : range f ⊆ (range g)ᶜ := by rintro z ⟨t, rfl⟩ ⟨u, hu⟩; exact hd t u hu.symm
  have hgf : range g ⊆ (range f)ᶜ := by rintro z ⟨u, rfl⟩ ⟨t, ht⟩; exact hd t u ht
  have h1 : range g ⊆ upSet f :=
    (isPreconnected_range hg.cont).subset_left_of_subset_union hUf hDf hdf (hcf ▸ hgf) ⟨g u0, ⟨u0, rfl⟩, hq⟩
  have h2 : range f ⊆ downSet g :=
    (isPreconnected_range hf.cont).subset_right_of_subset_union hUg hDg hdg (hcg ▸ hfg) ⟨f t0, ⟨t0, rfl⟩, hp⟩
  refine ⟨?_, ?_, h2, h1⟩
  · refine hPDf.subset_right_of_subset_union hUg hDg hdg ?_ ?_
    · rw [hcg]
      rintro z hz ⟨u, rfl⟩
      exact Set.disjoint_left.1 hdf (h1 ⟨u, rfl⟩) hz
    · exact ⟨((min Z1 Z2 : ℝ) : ℂ) * Complex.I, hZ1 _ (min_le_left _ _), hZ2 _ (min_le_right _ _)⟩
  · refine hPUg.subset_left_of_subset_union hUf hDf hdf ?_ ?_
    · rw [hcf]
      rintro z hz ⟨t, rfl⟩
      exact Set.disjoint_left.1 hdg hz (h2 ⟨t, rfl⟩)
    · exact ⟨((max Y1 Y2 : ℝ) : ℂ) * Complex.I, hY2 _ (le_max_right _ _), hY1 _ (le_max_left _ _)⟩

theorem heights_ne {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hd : ∀ t u, f t ≠ g u) (M a b : ℝ)
    (hfr : ∀ t, M < (f t).re → (f t).im = a) (hgr : ∀ t, M < (g t).re → (g t).im = b) : a ≠ b := by
  intro h
  obtain ⟨t0, ht0⟩ := at_re hf (M+1)
  obtain ⟨u0, hu0⟩ := at_re hg (M+1)
  have ha : (f t0).im = a := hfr t0 (by rw [ht0]; linarith)
  have hb : (g u0).im = b := hgr u0 (by rw [hu0]; linarith)
  exact hd t0 u0 (Complex.ext (by rw [ht0, hu0]) (by rw [ha, hb, h]))

theorem lt_of_below {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hd : ∀ t u, f t ≠ g u) (M a b : ℝ)
    (hfr : ∀ t, M < (f t).re → (f t).im = a) (hgr : ∀ t, M < (g t).re → (g t).im = b)
    (hs : range f ⊆ downSet g) : a < b := by
  rcases lt_trichotomy a b with h | h | h
  · exact h
  · exact (heights_ne hf hg hd M a b hfr hgr h).elim
  · have H := lines_lower hg hf (fun u t => (hd t u).symm) M b a hgr hfr h
    obtain ⟨t0, -⟩ := at_re hf 0
    exact (Set.disjoint_left.1 hg.sides.2.2.1 (H.2.2.2 ⟨t0, rfl⟩) (hs ⟨t0, rfl⟩)).elim

theorem lt_of_above {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hd : ∀ t u, f t ≠ g u) (M a b : ℝ)
    (hfr : ∀ t, M < (f t).re → (f t).im = a) (hgr : ∀ t, M < (g t).re → (g t).im = b)
    (hs : range g ⊆ upSet f) : a < b := by
  rcases lt_trichotomy a b with h | h | h
  · exact h
  · exact (heights_ne hf hg hd M a b hfr hgr h).elim
  · have H := lines_lower hg hf (fun u t => (hd t u).symm) M b a hgr hfr h
    obtain ⟨u0, -⟩ := at_re hg 0
    exact (Set.disjoint_left.1 hf.sides.2.2.1 (hs ⟨u0, rfl⟩) (H.2.2.1 ⟨u0, rfl⟩)).elim

theorem below_of_closure {g : ℝ → ℂ} (hg : ProperLine g) {K : Set ℂ} (h : K ⊆ closure (downSet g))
    (hd : Disjoint K (range g)) : K ⊆ downSet g := by
  intro z hz
  have h1 : z ∈ upSet g ∪ downSet g := by
    rw [hg.sides.2.2.2.1]; exact Set.disjoint_left.1 hd hz
  refine h1.resolve_left fun hu => ?_
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (h hz) _ hg.sides.1 hu
  exact Set.disjoint_left.1 hg.sides.2.2.1 hy hy'

theorem above_of_closure {g : ℝ → ℂ} (hg : ProperLine g) {K : Set ℂ} (h : K ⊆ closure (upSet g))
    (hd : Disjoint K (range g)) : K ⊆ upSet g := by
  intro z hz
  have h1 : z ∈ upSet g ∪ downSet g := by
    rw [hg.sides.2.2.2.1]; exact Set.disjoint_left.1 hd hz
  refine h1.resolve_right fun hu => ?_
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (h hz) _ hg.sides.2.1 hu
  exact Set.disjoint_left.1 hg.sides.2.2.1 hy' hy

theorem deck_re (k : ℤ) (w : ℂ) : (deck k w).re = w.re := by simp [deck]
theorem deck_im (k : ℤ) (w : ℂ) : (deck k w).im = w.im + fullTurn * k := by simp [deck]
theorem deck_zero (w : ℂ) : deck 0 w = w := by simp [deck]
theorem deck_add (j k : ℤ) (w : ℂ) : deck j (deck k w) = deck (j+k) w := by
  simp [deck]; ring

theorem proper_deck {f : ℝ → ℂ} (hf : ProperLine f) (k : ℤ) : ProperLine (deck k ∘ f) := by
  have h : Complex.re ∘ (deck k ∘ f) = Complex.re ∘ f := by
    funext t; simp [Function.comp, deck_re]
  refine ⟨?_, ?_, by rw [h]; exact hf.lo, by rw [h]; exact hf.hi⟩
  · show Continuous fun t => f t + fullTurn * k * Complex.I
    exact hf.cont.add continuous_const
  · exact fun x y hxy => hf.inj (add_right_cancel hxy)

theorem not_shared (a b : Passage) (ha : Continuous a.pos) (hb : Continuous b.pos) (hd : ∀ t u, a.pos t ≠ b.pos u) :
    ¬a.sharedAny b := by
  rintro ⟨s, _, u, _, t, _, v, _, _, _, he⟩
  have key : ∀ c : Passage, Continuous c.pos → ∀ x y, (c.piece x y).start = pt (c.pos x) := by
    intro c hc x y
    unfold Passage.piece
    rw [IGBlueprint.Lib.N4_3Rep.start_ofFun]
    · simp
    · exact (OnePoint.continuous_coe.comp
        (hc.comp (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
  have h := congrArg Curve.start he
  rw [key a ha, key b hb] at h
  exact hd s t (OnePoint.coe_injective h)

/-- The properties of a path of a crossing pair which lands in the ribbon `B`. -/
def Strand (I : AnnularCut) (B : Ribbon) (s : Bool) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start s ∧ A.finish ∈ I.oneEdge ∧ A.firstTime I.oneEdge = 1 ∧
    (∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ A.openTrace) ∧
    A.openTrace ⊆ B.inner ∪ B.endFlanks

/-- What the proof uses of one ribbon of a matched pair. -/
def Fit (I : AnnularCut) (B : Ribbon) : Prop :=
  B.valid ∧ ribbonFull B (I.base ∪ I.oneEdge) ∧ B.outer ⊆ I.strip

def height (I : AnnularCut) (s : Bool) : ℝ := if s then I.force else I.driver

def lineOf (I : AnnularCut) (A : Curve) : ℝ → ℂ := (I.extendedLine A).pos

theorem strand_point {I : AnnularCut} {B : Ribbon} {s : Bool} {A : Curve} (hB : Fit I B) (h : Strand I B s A)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ z, A.run t = pt z ∧ 0 ≤ z.re ∧ z.re < I.modulus ∧ (0 < z.re → pt z ∈ B.inner) := by
  have hmem : A.run t ∈ A.openTrace := ⟨t, ht, rfl⟩
  have hne : A.run t ∉ I.oneEdge := by
    intro hc
    have h1 : A.firstTime I.oneEdge ≤ t := by
      refine csInf_le ⟨0, ?_⟩ (Or.inr ⟨⟨ht.1.le, ht.2.le⟩, hc⟩)
      rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.1
    rw [h.2.2.2.1] at h1
    exact absurd h1 (not_le.2 ht.2)
  rcases h.2.2.2.2.2 hmem with hi | hf
  · obtain ⟨z, hz, he⟩ := hB.2.2 (hB.1.2.1 hi)
    refine ⟨z, he.symm, hz.1.le, hz.2, fun _ => ?_⟩
    rw [show pt z = A.run t from he]; exact hi
  · rcases hB.2.1.2.1.2.1 hf with ⟨z, hz, he⟩ | ho
    · have hz0 : z.re = 0 := hz
      refine ⟨z, he.symm, by rw [hz0], ?_, fun hc => absurd hz0 (ne_of_gt hc)⟩
      have hm : I.base ∪ I.oneEdge = I.base ∪ I.oneEdge := rfl
      rcases lt_or_ge 0 I.modulus with hm' | hm'
      · rw [hz0]; exact hm'
      · exfalso
        exact hne (he ▸ ⟨z, by
          show z.re = I.modulus
          have h0 : (0:ℝ) ≤ I.modulus := by
            obtain ⟨w, hw, -⟩ := h.2.2.1
            have : ∀ x ∈ I.strip, 0 < I.modulus := by
              rintro x ⟨y, hy, -⟩; exact lt_trans hy.1 hy.2
            by_contra hcon
            have hemp : I.strip = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => hcon (this x hx).le
            have : B.outer.Nonempty := hB.1.1.1.1.2.1.2.nonempty
            obtain ⟨x, hx⟩ := this
            exact (hemp ▸ hB.2.2 hx : x ∈ (∅ : Set Sph))
          rw [hz0]; exact le_antisymm h0 hm', rfl⟩)
    · exact absurd ho hne

theorem modulus_pos {I : AnnularCut} {B : Ribbon} (hB : Fit I B) : 0 < I.modulus := by
  have h2 : IsRegion B.outer := hB.1.1.1.1.2.1
  obtain ⟨x, hx⟩ := h2.2.nonempty
  obtain ⟨y, hy, -⟩ := hB.2.2 hx
  exact lt_trans hy.1 hy.2

theorem strand_line {I : AnnularCut} {B : Ribbon} {s : Bool} {A : Curve} (hB : Fit I B) (h : Strand I B s A) :
    ∃ w : ℂ, w.re = I.modulus ∧ A.run 1 = pt w ∧ A.run 0 = pt ((height I s : ℂ) * Complex.I) ∧
      ProperLine (lineOf I A) ∧
      (∀ t < 0, lineOf I A t = (height I s : ℂ) * Complex.I + t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, A.run t = pt (lineOf I A t)) ∧
      (∀ t, 1 < t → lineOf I A t = w + ((t-1 : ℝ) : ℂ)) := by
  have hm := modulus_pos hB
  obtain ⟨w, hw, hwe⟩ := h.2.2.1
  have hwm : w.re = I.modulus := hw
  have h1 : A.run 1 = pt w := hwe.symm
  have h0 : A.run 0 = pt ((height I s : ℂ) * Complex.I) := h.2.1
  set w0 : ℂ := (height I s : ℂ) * Complex.I with hw0
  have hw0r : w0.re = 0 := by simp [hw0]
  have hfin : ∀ t, ∃ z, A.run t = pt z := by
    intro t
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · obtain ⟨z, hz, -⟩ := strand_point hB h t ht
      exact ⟨z, hz⟩
    · by_cases ht0 : t ≤ 0
      · refine ⟨w0, ?_⟩
        rw [← h0]
        unfold Curve.run
        rcases eq_or_lt_of_le ht0 with rfl | hlt
        · rfl
        · rw [dif_neg (fun hc : t ∈ unitInterval => absurd hc.1 (not_le.2 hlt)), if_pos hlt,
            dif_pos (show (0:ℝ) ∈ unitInterval from ⟨le_refl _, zero_le_one⟩)]
          rfl
      · have ht1 : 1 ≤ t := by
          by_contra hc
          exact ht ⟨not_le.1 ht0, not_le.1 hc⟩
        refine ⟨w, ?_⟩
        rw [← h1]
        unfold Curve.run
        rcases eq_or_lt_of_le ht1 with rfl | hlt
        · rfl
        · rw [dif_neg (fun hc : t ∈ unitInterval => absurd hc.2 (not_le.2 hlt)),
            if_neg (not_lt.2 (le_of_lt (lt_trans one_pos hlt))),
            dif_pos (show (1:ℝ) ∈ unitInterval from ⟨zero_le_one, le_refl _⟩)]
          rfl
  have hval : Continuous fun t => value (A.run t) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨z, hz⟩ := hfin t
    have hc : ContinuousAt value (A.run t) := by
      rw [hz]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact hc.comp (IGBlueprint.Lib.N17_2Window.continuous_run A).continuousAt
  have hmid : ∀ t ∈ Icc (0:ℝ) 1, lineOf I A t = value (A.run t) := by
    intro t ht
    show (if t < 0 then value A.start+t else if t ≤ 1 then value (A.run t) else value A.finish+(t-1 : ℝ)) = _
    rw [if_neg (not_lt.2 ht.1), if_pos ht.2]
  have hleft : ∀ t < 0, lineOf I A t = w0 + t := by
    intro t ht
    show (if t < 0 then value A.start+t else if t ≤ 1 then value (A.run t) else value A.finish+(t-1 : ℝ)) = _
    rw [if_pos ht, show A.start = pt w0 from h0]
    rfl
  have hright : ∀ t, 1 < t → lineOf I A t = w + ((t-1 : ℝ) : ℂ) := by
    intro t ht
    show (if t < 0 then value A.start+t else if t ≤ 1 then value (A.run t) else value A.finish+(t-1 : ℝ)) = _
    rw [if_neg (not_lt.2 (le_of_lt (lt_trans one_pos ht))), if_neg (not_le.2 ht), show A.finish = pt w from h1]
    rfl
  have hrun : ∀ t ∈ Icc (0:ℝ) 1, A.run t = pt (lineOf I A t) := by
    intro t ht
    obtain ⟨z, hz⟩ := hfin t
    rw [hmid t ht, hz]; rfl
  have hre : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (lineOf I A t).re ∧ (lineOf I A t).re ≤ I.modulus ∧
      (t = 0 → (lineOf I A t).re = 0) ∧ (t = 1 → (lineOf I A t).re = I.modulus) ∧
      (0 < t → t < 1 → (lineOf I A t).re < I.modulus) := by
    intro t ht
    have e0 : t = 0 → lineOf I A t = w0 := by
      rintro rfl; rw [hmid _ ht, h0]; rfl
    have e1 : t = 1 → lineOf I A t = w := by
      rintro rfl; rw [hmid _ ht, h1]; rfl
    have ei : 0 < t → t < 1 → 0 ≤ (lineOf I A t).re ∧ (lineOf I A t).re < I.modulus := by
      intro a b
      obtain ⟨z, hz, c, d, -⟩ := strand_point hB h t ⟨a, b⟩
      have : lineOf I A t = z := by rw [hmid t ht, hz]; rfl
      rw [this]; exact ⟨c, d⟩
    have all : 0 ≤ (lineOf I A t).re ∧ (lineOf I A t).re ≤ I.modulus := by
      rcases eq_or_lt_of_le ht.1 with a | a
      · rw [e0 a.symm, hw0r]; exact ⟨le_refl _, hm.le⟩
      rcases eq_or_lt_of_le ht.2 with b | b
      · rw [e1 b, hwm]; exact ⟨hm.le, le_refl _⟩
      exact ⟨(ei a b).1, (ei a b).2.le⟩
    exact ⟨all.1, all.2, fun a => by rw [e0 a, hw0r], fun a => by rw [e1 a, hwm], fun a b => (ei a b).2⟩
  have hL : ∀ t < 0, (lineOf I A t).re = t := by
    intro t ht; rw [hleft t ht]; simp [hw0r]
  have hR : ∀ t, 1 < t → (lineOf I A t).re = I.modulus + (t-1) := by
    intro t ht; rw [hright t ht, Complex.add_re, Complex.ofReal_re, hwm]
  have hcont : Continuous (lineOf I A) := by
    have e : lineOf I A = fun t : ℝ => if t ≤ 0 then w0 + (t:ℂ) else
        if t ≤ 1 then value (A.run t) else w + ((t-1 : ℝ) : ℂ) := by
      funext t
      by_cases a : t ≤ 0
      · rw [if_pos a]
        rcases eq_or_lt_of_le a with rfl | b
        · rw [hmid 0 ⟨le_refl _, zero_le_one⟩, h0]
          simp [value, pt]
        · exact hleft t b
      · rw [if_neg a]
        by_cases b : t ≤ 1
        · rw [if_pos b]; exact hmid t ⟨(not_le.1 a).le, b⟩
        · rw [if_neg b]; exact hright t (not_le.1 b)
    rw [e]
    refine Continuous.if_le (by fun_prop) (Continuous.if_le hval (by fun_prop) continuous_id continuous_const
      fun x hx => ?_) continuous_id continuous_const fun x hx => ?_
    · subst hx; rw [h1]; simp [value, pt]
    · subst hx; rw [if_pos zero_le_one, h0]; simp [value, pt]
  have hinj : Function.Injective (lineOf I A) := by
    have cls : ∀ t, (t < 0 ∧ (lineOf I A t).re < 0) ∨ (t ∈ Icc (0:ℝ) 1 ∧ 0 ≤ (lineOf I A t).re ∧ (lineOf I A t).re ≤ I.modulus) ∨
        (1 < t ∧ I.modulus < (lineOf I A t).re) := by
      intro t
      rcases lt_or_ge t 0 with a | a
      · exact Or.inl ⟨a, by rw [hL t a]; exact a⟩
      rcases le_or_gt t 1 with b | b
      · exact Or.inr (Or.inl ⟨⟨a, b⟩, (hre t ⟨a, b⟩).1, (hre t ⟨a, b⟩).2.1⟩)
      · exact Or.inr (Or.inr ⟨b, by rw [hR t b]; linarith⟩)
    intro x y hxy
    have he : (lineOf I A x).re = (lineOf I A y).re := by rw [hxy]
    rcases cls x with ⟨a, a'⟩ | ⟨a, a', a''⟩ | ⟨a, a'⟩ <;> rcases cls y with ⟨b, b'⟩ | ⟨b, b', b''⟩ | ⟨b, b'⟩ <;>
      try (exfalso; linarith)
    · rw [hL x a, hL y b] at he; exact he
    · refine h.1 a b ?_
      rw [hrun x a, hrun y b, hxy]
    · rw [hR x a, hR y b] at he; linarith
  have hlo : Tendsto (Complex.re ∘ lineOf I A) atBot atBot := by
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
    exact (hL t ht).symm
  have hhi : Tendsto (Complex.re ∘ lineOf I A) atTop atTop := by
    have : Tendsto (fun t : ℝ => (I.modulus - 1) + t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    show _ = (lineOf I A t).re
    rw [hR t ht]; ring
  exact ⟨w, hwm, h1, h0, ⟨hcont, hinj, hlo, hhi⟩, hleft, hrun, hright⟩

theorem right_height {I : AnnularCut} {B : Ribbon} {s : Bool} {A : Curve} (hB : Fit I B) (h : Strand I B s A)
    (w : ℂ) (hw : w.re = I.modulus) (h1 : A.run 1 = pt w) (k : ℤ) :
    ∀ t, I.modulus < (deck k (lineOf I A t)).re → (deck k (lineOf I A t)).im = w.im + fullTurn * k := by
  intro t ht
  obtain ⟨w', hw', h1', h0, -, hl, hr, hR⟩ := strand_line hB h
  have e : w' = w := OnePoint.coe_injective (h1'.symm.trans h1)
  rw [deck_re] at ht
  rw [deck_im]
  have hm := modulus_pos hB
  have ht1 : 1 < t := by
    by_contra hc
    have hc' := not_lt.1 hc
    rcases lt_or_ge t 0 with a | a
    · rw [hl t a] at ht
      simp at ht
      linarith
    · have hp := hr t ⟨a, hc'⟩
      rcases eq_or_lt_of_le hc' with b | b
      · subst b
        have : lineOf I A 1 = w' := OnePoint.coe_injective (hp.symm.trans h1')
        rw [this, hw'] at ht; exact lt_irrefl _ ht
      rcases eq_or_lt_of_le a with c | c
      · subst c
        have : lineOf I A 0 = (height I s : ℂ) * Complex.I := OnePoint.coe_injective (hp.symm.trans h0)
        rw [this] at ht
        simp at ht
        linarith
      · obtain ⟨z, hz, -, d, -⟩ := strand_point hB h t ⟨c, b⟩
        have : lineOf I A t = z := OnePoint.coe_injective (hp.symm.trans hz)
        rw [this] at ht; linarith
  rw [hR t ht1, e]
  simp

/-- A half disk about a flank point of the outer edge lies in the outer disk of the ribbon. -/
theorem flank_disk {I : AnnularCut} {B : Ribbon} (hB : Fit I B) (w : ℂ) (hw : w.re = I.modulus)
    (hfl : pt w ∈ B.endFlanks) : ∃ r > 0, ∀ z ∈ Metric.ball w r, z.re < I.modulus → pt z ∈ B.outer := by
  have hm := modulus_pos hB
  have hext : Extended B.chart half B.outer := hB.1.1.1
  have hopen : IsOpen B.outer := hext.1.2.1.1
  have hcp : IsCompact (B.chart '' closure half) := isClosed_closure.isCompact.image_of_continuousOn hext.2
  have hsub : closure B.outer ⊆ B.chart '' closure half := by
    refine closure_minimal ?_ hcp.isClosed
    rw [← hext.1.2.2.1.image_eq]
    exact image_mono subset_closure
  have hfr := hB.1.2.2.2.1 hfl
  obtain ⟨u, hu, hue⟩ := hsub (frontier_subset_closure hfr)
  have hun : u ∉ half := by
    intro hc
    refine hfr.2 ?_
    rw [hopen.interior_eq, ← hue]
    exact hext.1.2.2.1.mapsTo hc
  obtain ⟨δ, hδ, hev⟩ := hB.2.1.2.2 u ⟨hu, hun⟩ (hue ▸ hfl)
  rw [hue] at hev
  have hball : ∀ᶠ z in 𝓝 w, sdist (pt w) (pt z) < δ := by
    have hc : Tendsto (fun z => pt z) (𝓝 w) (𝓝 (pt w)) := OnePoint.continuous_coe.tendsto w
    have := (Metric.tendsto_nhds.1 hc) (δ / Real.pi) (div_pos hδ Real.pi_pos)
    filter_upwards [this] with z hz
    refine lt_of_le_of_lt (IGBlueprint.Lib.CurveBorel.sdist_le_dist _ _) ?_
    rw [dist_comm]
    have h2 : Real.pi / 2 * dist (pt z) (pt w) ≤ Real.pi / 2 * (δ / Real.pi) :=
      mul_le_mul_of_nonneg_left hz.le (by positivity)
    have h3 : Real.pi / 2 * (δ / Real.pi) = δ / 2 := by
      field_simp
    linarith
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 hball
  set r' := min r I.modulus with hr'
  have hr'0 : 0 < r' := lt_min hr hm
  refine ⟨r', hr'0, fun z hz hzm => ?_⟩
  set D : Set ℂ := Metric.ball w r' ∩ {y | y.re < I.modulus} with hD
  have hDc : IsPreconnected ((fun y => pt y) '' D) :=
    ((convex_ball w r').inter (convex_halfSpace_re_lt I.modulus)).isPreconnected.image _
      OnePoint.continuous_coe.continuousOn
  have hDs : (fun y => pt y) '' D ⊆ sBall (pt w) δ \ (I.base ∪ I.oneEdge) := by
    rintro _ ⟨y, ⟨hy, hym⟩, rfl⟩
    have hym' : y.re < I.modulus := hym
    have hyp : 0 < y.re := by
      have h1 := Complex.abs_re_le_norm (y - w)
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have h2 : |y.re - w.re| < I.modulus := by
        rw [← Complex.sub_re]; exact lt_of_le_of_lt h1 (lt_of_lt_of_le hy (min_le_right _ _))
      rw [hw] at h2
      have := (abs_lt.1 h2).1
      linarith
    refine ⟨hrb y (Metric.ball_subset_ball (min_le_left _ _) hy), ?_⟩
    rintro (⟨v, hv, he⟩ | ⟨v, hv, he⟩)
    · have : v = y := OnePoint.coe_injective he
      subst this
      exact (ne_of_gt hyp) hv
    · have : v = y := OnePoint.coe_injective he
      subst this
      exact (ne_of_lt hym') hv
  have hne : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
  have htend : Tendsto B.chart (𝓝[half] u) (𝓝 (pt w)) := by
    rw [← hue]
    exact (hext.2 u hu).mono subset_closure
  have hop : IsOpen ((fun y => pt y) '' Metric.ball w r') :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := ((hev.and (htend.eventually (hop.mem_nhds
    ⟨w, Metric.mem_ball_self hr'0, rfl⟩))).and self_mem_nhdsWithin).exists
  obtain ⟨y, hy, hye⟩ := hx2
  have hxo : B.chart x ∈ B.outer := hext.1.2.2.1.mapsTo hx3
  have hym : y.re < I.modulus := by
    obtain ⟨v, hv, he⟩ := hB.2.2 hxo
    have : v = y := OnePoint.coe_injective (he.trans hye.symm)
    exact this ▸ hv.2
  have hxD : B.chart x ∈ (fun y => pt y) '' D := ⟨y, ⟨hy, hym⟩, hye⟩
  exact hx1 (hDc.subset_connectedComponentIn hxD hDs ⟨z, ⟨hz, hzm⟩, rfl⟩)

theorem finish_flank {I : AnnularCut} {B : Ribbon} {s : Bool} {A : Curve} (hB : Fit I B) (h : Strand I B s A) :
    A.finish ∈ B.endFlanks := by
  have hm := modulus_pos hB
  obtain ⟨w, hw, h1⟩ := h.2.2.1
  have h1' : A.run 1 = pt w := h1.symm
  have hcl : A.run 1 ∈ closure B.inner := by
    have hop : IsOpen ((fun y => pt y) '' {y : ℂ | 0 < y.re}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_re)
    have hmem : A.run 1 ∈ (fun y => pt y) '' {y : ℂ | 0 < y.re} :=
      ⟨w, show 0 < w.re by rw [show w.re = I.modulus from hw]; exact hm, h1'.symm⟩
    have htend : Tendsto A.run (𝓝[<] 1) (𝓝 (A.run 1)) :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run A).tendsto 1).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    have hpos : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    filter_upwards [htend.eventually (hop.mem_nhds hmem), self_mem_nhdsWithin, hpos] with t ht ht1 ht0
    obtain ⟨y, hy, hye⟩ := ht
    obtain ⟨z, hz, -, -, hin⟩ := strand_point hB h t ⟨ht0, ht1⟩
    have : y = z := OnePoint.coe_injective (hye.trans hz)
    rw [hz]
    exact hin (this ▸ hy)
  by_contra hc
  obtain ⟨y, hy, hye⟩ := hB.2.2 (hB.1.2.2.1 ⟨hcl, hc⟩)
  have : y = w := OnePoint.coe_injective (hye.trans h1')
  rw [this] at hy
  exact (ne_of_lt hy.2) hw

theorem strands_disjoint {I : AnnularCut} (hs : I.separated) {B C : Ribbon} (hB : Fit I B) (hC : Fit I C)
    (hdis : ∀ k : ℤ, Disjoint B.outer (atInfinity (deck k) '' C.outer)) {s e : Bool} (hse : s ≠ e) {A D : Curve}
    (hA : Strand I B s A) (hD : Strand I C e D) (hDm : D.openTrace ⊆ C.inner) (k : ℤ) :
    ∀ t u, lineOf I A t ≠ deck k (lineOf I D u) := by
  intro t u heq
  have hm := modulus_pos hB
  obtain ⟨w, hw, h1, h0, -, hl, hr, hR⟩ := strand_line hB hA
  obtain ⟨v, hv, g1, g0, -, gl, gr, gR⟩ := strand_line hC hD
  have hh : height I s ≠ height I e + fullTurn * k := by
    intro hc
    have hsep : I.force - I.driver ∈ Ioo 0 fullTurn := hs
    have hT : 0 < fullTurn := lt_trans hsep.1 hsep.2
    have key : ∀ n : ℤ, I.force - I.driver ≠ fullTurn * n := by
      intro n hn
      rw [hn] at hsep
      have a : (0:ℝ) < n := pos_of_mul_pos_right hsep.1 hT.le
      have b : (n:ℝ) < 1 := by
        by_contra hb
        have := mul_le_mul_of_nonneg_left (not_lt.1 hb) hT.le
        linarith [hsep.2]
      have a' : 0 < n := by exact_mod_cast a
      have b' : n < 1 := by exact_mod_cast b
      omega
    cases s <;> cases e <;> simp [height] at hc hse
    · exact key (-k) (by push_cast; linarith)
    · exact key k (by linarith)
  have hflank : w = deck k v → False := by
    intro hwv
    have fa : pt w ∈ B.endFlanks := h1 ▸ finish_flank hB hA
    have fd : pt v ∈ C.endFlanks := g1 ▸ finish_flank hC hD
    obtain ⟨r1, hr1, H1⟩ := flank_disk hB w hw fa
    obtain ⟨r2, hr2, H2⟩ := flank_disk hC v hv fd
    set d := min (min r1 r2) I.modulus / 2 with hd
    have hd0 : 0 < d := by
      have : 0 < min (min r1 r2) I.modulus := lt_min (lt_min hr1 hr2) hm
      positivity
    have hd1 : d < r1 := by
      have := le_trans (min_le_left (min r1 r2) I.modulus) (min_le_left _ _)
      linarith
    have hd2 : d < r2 := by
      have := le_trans (min_le_left (min r1 r2) I.modulus) (min_le_right _ _)
      linarith
    have m1 : pt (w - (d:ℂ)) ∈ B.outer := by
      refine H1 _ ?_ ?_
      · rw [Metric.mem_ball, dist_eq_norm]
        simpa [abs_of_pos hd0] using hd1
      · simp [hw, hd0]
    have m2 : pt (v - (d:ℂ)) ∈ C.outer := by
      refine H2 _ ?_ ?_
      · rw [Metric.mem_ball, dist_eq_norm]
        simpa [abs_of_pos hd0] using hd2
      · simp [hv, hd0]
    refine Set.disjoint_left.1 (hdis k) m1 ⟨_, m2, ?_⟩
    show pt (deck k (v - (d:ℂ))) = pt (w - (d:ℂ))
    congr 1
    rw [hwv]; simp [deck]; ring
  have hre : (lineOf I A t).re = (lineOf I D u).re := by rw [heq, deck_re]
  -- position of a point of a line
  have posA : ∀ t, (t < 0 ∧ (lineOf I A t).re < 0) ∨ (t = 0) ∨ (t ∈ Ioo (0:ℝ) 1 ∧ 0 ≤ (lineOf I A t).re ∧ (lineOf I A t).re < I.modulus) ∨
      (t = 1) ∨ (1 < t ∧ I.modulus < (lineOf I A t).re) := by
    intro t
    rcases lt_trichotomy t 0 with a | a | a
    · refine Or.inl ⟨a, ?_⟩
      rw [hl t a]; simpa using a
    · exact Or.inr (Or.inl a)
    rcases lt_trichotomy t 1 with b | b | b
    · obtain ⟨z, hz, c, d, -⟩ := strand_point hB hA t ⟨a, b⟩
      have : lineOf I A t = z := OnePoint.coe_injective ((hr t ⟨a.le, b.le⟩).symm.trans hz)
      exact Or.inr (Or.inr (Or.inl ⟨⟨a, b⟩, this ▸ c, this ▸ d⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl b)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨b, ?_⟩)))
      rw [hR t b]; simp [hw]; linarith
  have posD : ∀ t, (t < 0 ∧ (lineOf I D t).re < 0) ∨ (t = 0) ∨ (t ∈ Ioo (0:ℝ) 1 ∧ 0 ≤ (lineOf I D t).re ∧ (lineOf I D t).re < I.modulus) ∨
      (t = 1) ∨ (1 < t ∧ I.modulus < (lineOf I D t).re) := by
    intro t
    rcases lt_trichotomy t 0 with a | a | a
    · refine Or.inl ⟨a, ?_⟩
      rw [gl t a]; simpa using a
    · exact Or.inr (Or.inl a)
    rcases lt_trichotomy t 1 with b | b | b
    · obtain ⟨z, hz, c, d, -⟩ := strand_point hC hD t ⟨a, b⟩
      have : lineOf I D t = z := OnePoint.coe_injective ((gr t ⟨a.le, b.le⟩).symm.trans hz)
      exact Or.inr (Or.inr (Or.inl ⟨⟨a, b⟩, this ▸ c, this ▸ d⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl b)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨b, ?_⟩)))
      rw [gR t b]; simp [hv]; linarith
  have z0A : lineOf I A 0 = (height I s : ℂ) * Complex.I :=
    OnePoint.coe_injective ((hr 0 ⟨le_refl _, zero_le_one⟩).symm.trans h0)
  have z0D : lineOf I D 0 = (height I e : ℂ) * Complex.I :=
    OnePoint.coe_injective ((gr 0 ⟨le_refl _, zero_le_one⟩).symm.trans g0)
  have z1A : lineOf I A 1 = w := OnePoint.coe_injective ((hr 1 ⟨zero_le_one, le_refl _⟩).symm.trans h1)
  have z1D : lineOf I D 1 = v := OnePoint.coe_injective ((gr 1 ⟨zero_le_one, le_refl _⟩).symm.trans g1)
  have r0A : (lineOf I A 0).re = 0 := by rw [z0A]; simp
  have r0D : (lineOf I D 0).re = 0 := by rw [z0D]; simp
  have r1A : (lineOf I A 1).re = I.modulus := by rw [z1A, hw]
  have r1D : (lineOf I D 1).re = I.modulus := by rw [z1D, hv]
  have starts : lineOf I A 0 = deck k (lineOf I D 0) → False := by
    intro hc
    rw [z0A, z0D] at hc
    have := congrArg Complex.im hc
    rw [deck_im] at this
    simp at this
    exact hh this
  have ends : lineOf I A 1 = deck k (lineOf I D 1) → False := by
    intro hc
    rw [z1A, z1D] at hc
    exact hflank hc
  have valS : ∀ e' : Bool, value (I.start e') = (height I e' : ℂ) * Complex.I := by
    intro e'; rfl
  rcases posA t with ⟨a, a'⟩ | a | ⟨a, a', a''⟩ | a | ⟨a, a'⟩
  · rcases posD u with ⟨b, b'⟩ | b | ⟨b, b', b''⟩ | b | ⟨b, b'⟩
    · rw [hl t a, gl u b] at heq
      have h1' := congrArg Complex.re heq
      have h2' := congrArg Complex.im heq
      rw [deck_im] at h2'
      simp at h2'
      exact hh h2'
    · subst b; linarith
    · linarith
    · subst b; linarith
    · linarith
  · subst a
    rcases posD u with ⟨b, b'⟩ | b | ⟨b, b', b''⟩ | b | ⟨b, b'⟩
    · linarith
    · subst b; exact starts heq
    · obtain ⟨z, hz, -⟩ := strand_point hC hD u b
      have hzu : lineOf I D u = z := OnePoint.coe_injective ((gr u ⟨b.1.le, b.2.le⟩).symm.trans hz)
      refine hD.2.2.2.2.1 (-k) s ⟨u, b, ?_⟩
      rw [hz, valS, ← z0A, heq, hzu, deck_add, neg_add_cancel, deck_zero]
    · subst b; linarith
    · linarith
  · rcases posD u with ⟨b, b'⟩ | b | ⟨b, b', b''⟩ | b | ⟨b, b'⟩
    · linarith
    · subst b
      obtain ⟨z, hz, -⟩ := strand_point hB hA t a
      have hzt : lineOf I A t = z := OnePoint.coe_injective ((hr t ⟨a.1.le, a.2.le⟩).symm.trans hz)
      refine hA.2.2.2.2.1 k e ⟨t, a, ?_⟩
      rw [hz, valS, ← z0D, ← heq, hzt]
    · obtain ⟨z, hz, -, -, hin⟩ := strand_point hB hA t a
      have hzt : lineOf I A t = z := OnePoint.coe_injective ((hr t ⟨a.1.le, a.2.le⟩).symm.trans hz)
      have hDin : D.run u ∈ C.inner := hDm ⟨u, b, rfl⟩
      obtain ⟨y, hy, hye⟩ := hC.2.2 (hC.1.2.1 hDin)
      have hyu : lineOf I D u = y := OnePoint.coe_injective ((gr u ⟨b.1.le, b.2.le⟩).symm.trans hye.symm)
      have hz0 : 0 < z.re := by rw [← hzt, hre, hyu]; exact hy.1
      refine Set.disjoint_left.1 (hdis k) (hB.1.2.1 (hin hz0)) ⟨D.run u, hC.1.2.1 hDin, ?_⟩
      rw [← hye]
      show pt (deck k y) = pt z
      rw [← hyu, ← heq, hzt]
    · subst b; linarith
    · linarith
  · subst a
    rcases posD u with ⟨b, b'⟩ | b | ⟨b, b', b''⟩ | b | ⟨b, b'⟩
    · linarith
    · subst b; linarith
    · linarith
    · subst b; exact ends heq
    · linarith
  · rcases posD u with ⟨b, b'⟩ | b | ⟨b, b', b''⟩ | b | ⟨b, b'⟩
    · linarith
    · subst b; linarith
    · linarith
    · subst b; linarith
    · rw [hR t a, gR u b] at heq
      have h1' := congrArg Complex.re heq
      have h2' := congrArg Complex.im heq
      rw [deck_re] at h1'
      rw [deck_im] at h2'
      simp [hw, hv] at h1' h2'
      refine hflank (Complex.ext ?_ ?_)
      · rw [deck_re, hw, hv]
      · rw [deck_im]; exact h2'

/-- Two disjoint lines with right ends in one turn, one above the other, are ordered lifts. -/
theorem lifts_of_heights {I : AnnularCut} {A D : Curve}
    (hf : ProperLine (lineOf I A)) (hg : ProperLine (lineOf I D)) (a b : ℝ)
    (hfr : ∀ k : ℤ, ∀ t, I.modulus < (deck k (lineOf I A t)).re → (deck k (lineOf I A t)).im = a + fullTurn * k)
    (hgr : ∀ k : ℤ, ∀ t, I.modulus < (deck k (lineOf I D t)).re → (deck k (lineOf I D t)).im = b + fullTurn * k)
    (hd : ∀ k : ℤ, ∀ t u, lineOf I A t ≠ deck k (lineOf I D u)) (hab : a < b) (hba : b < a + fullTurn) (j : ℤ) :
    let C := (I.extendedLine A).translate j
    let E := (I.extendedLine D).translate j
    C.lower E ∧ E.lower ((I.extendedLine A).translate (j+1)) ∧
      ¬ C.sharedAny E ∧ ¬ E.sharedAny ((I.extendedLine A).translate (j+1)) := by
  intro C E
  have h1 : ∀ t u, deck j (lineOf I A t) ≠ deck j (lineOf I D u) := by
    intro t u h
    have h' := congrArg (deck (-j)) h
    rw [deck_add, deck_add, neg_add_cancel, deck_zero, deck_zero] at h'
    exact hd 0 t u (by rw [deck_zero]; exact h')
  have h2 : ∀ u t, deck j (lineOf I D u) ≠ deck (j+1) (lineOf I A t) := by
    intro u t h
    have h' := congrArg (deck (-(j+1))) h
    rw [deck_add, deck_add, neg_add_cancel, deck_zero] at h'
    refine hd (-1) t u ?_
    rw [← h']; congr 1; ring
  have L1 := lines_lower (proper_deck hf j) (proper_deck hg j) h1 I.modulus _ _ (hfr j) (hgr j)
    (by linarith)
  have L2 := lines_lower (proper_deck hg j) (proper_deck hf (j+1)) h2 I.modulus _ _ (hgr j) (hfr (j+1))
    (by push_cast; linarith)
  exact ⟨⟨L1.1, L1.2.1, L1.2.2.1.trans subset_closure, L1.2.2.2.trans subset_closure⟩,
    ⟨L2.1, L2.2.1, L2.2.2.1.trans subset_closure, L2.2.2.2.trans subset_closure⟩,
    not_shared C E (proper_deck hf j).cont (proper_deck hg j).cont h1,
    not_shared E _ (proper_deck hg j).cont (proper_deck hf (j+1)).cont h2⟩

theorem strand_of_ordered {I : AnnularCut} {B : Ribbon} {x : DirectedPair} (h : I.ordered x) (s : Bool)
    (hsub : (if s then x.2 else x.1).openTrace ⊆ B.inner ∪ B.endFlanks) :
    Strand I B s (if s then x.2 else x.1) := by
  have h' := h.1 s
  exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2, hsub⟩

/-- The two models of a matched pair: heights of the right ends. -/
theorem model_heights {I : AnnularCut} (hs : I.separated) {B C : Ribbon} (hB : Fit I B) (hC : Fit I C)
    (hdis : ∀ k : ℤ, Disjoint B.outer (atInfinity (deck k) '' C.outer)) (hord : I.ordered (B.model, C.model))
    (SB : Strand I B false B.model) (SC : Strand I C true C.model) (hCm : C.model.openTrace ⊆ C.inner)
    (b c : ℂ) (hb : b.re = I.modulus) (hc : c.re = I.modulus) (hb1 : B.model.run 1 = pt b) (hc1 : C.model.run 1 = pt c) :
    b.im < c.im ∧ c.im < b.im + fullTurn ∧
      range (deck 0 ∘ lineOf I B.model) ⊆ downSet (deck 0 ∘ lineOf I C.model) ∧
      range (deck 1 ∘ lineOf I B.model) ⊆ upSet (deck 0 ∘ lineOf I C.model) := by
  obtain ⟨_, _, _, _, hfB, -⟩ := strand_line hB SB
  obtain ⟨_, _, _, _, hfC, -⟩ := strand_line hC SC
  have d := strands_disjoint hs hB hC hdis (by decide : false ≠ true) SB SC hCm
  have H := hord.2.2 0
  have h0 : range (deck 0 ∘ lineOf I B.model) ⊆ downSet (deck 0 ∘ lineOf I C.model) := by
    refine below_of_closure (proper_deck hfC 0) H.1.2.2.1 (Set.disjoint_left.2 ?_)
    rintro z ⟨t, rfl⟩ ⟨u, hu⟩
    refine d 0 t u ?_
    simpa [Function.comp, deck_zero] using hu.symm
  have h1 : range (deck 1 ∘ lineOf I B.model) ⊆ upSet (deck 0 ∘ lineOf I C.model) := by
    refine above_of_closure (proper_deck hfC 0) H.2.1.2.2.2 (Set.disjoint_left.2 ?_)
    rintro z ⟨t, rfl⟩ ⟨u, hu⟩
    refine d (-1) t u ?_
    have h' := congrArg (deck (-1)) hu
    simp only [Function.comp] at h'
    rw [deck_add, deck_add, neg_add_cancel, deck_zero] at h'
    rw [← h']; congr 1
  have m := I.modulus
  refine ⟨?_, ?_, h0, h1⟩
  · have := lt_of_below (proper_deck hfB 0) (proper_deck hfC 0)
      (fun t u h => d 0 t u (by simpa [Function.comp, deck_zero] using h)) I.modulus _ _
      (right_height hB SB b hb hb1 0) (right_height hC SC c hc hc1 0) h0
    simpa using this
  · have := lt_of_above (proper_deck hfC 0) (proper_deck hfB 1)
      (fun u t h => by
        refine d (-1) t u ?_
        have h' := congrArg (deck (-1)) h
        simp only [Function.comp] at h'
        rw [deck_add, deck_add, neg_add_cancel, deck_zero] at h'
        rw [← h']; congr 1)
      I.modulus _ _ (right_height hC SC c hc hc1 0) (right_height hB SB b hb hb1 1) h1
    simpa using this

/-- A crossing path which lands in the first ribbon still crosses with the model of the other ribbon. -/
theorem cross_first (I : AnnularCut) (hI : I.marked) (hs : I.separated) (B C : Ribbon) (h : matchPair I B C)
    (X Y : Curve) (hX : lands I B false X) (hXY : I.crossing (X,Y)) : I.crossing (X, C.model) := by
  obtain ⟨hvB, hvC, hfB, hfC, hou, hdis, -, hcr⟩ := h
  have FB : Fit I B := ⟨hvB, hfB, subset_union_left.trans hou⟩
  have FC : Fit I C := ⟨hvC, hfC, subset_union_right.trans hou⟩
  have hCm : C.model.openTrace ⊆ C.inner := hvC.2.2.2.2.2.2.2
  have SX : Strand I B false X := strand_of_ordered hXY.1 false hX.2.1
  have SB : Strand I B false B.model :=
    strand_of_ordered hcr.1 false (hvB.2.2.2.2.2.2.2.trans subset_union_left)
  have SC : Strand I C true C.model := strand_of_ordered hcr.1 true (hCm.trans subset_union_left)
  obtain ⟨x, hx, hx1, -, hfX, hlX, -⟩ := strand_line FB SX
  obtain ⟨b, hb, hb1, -, hfBm, hlB, -⟩ := strand_line FB SB
  obtain ⟨c, hc, hc1, -, hfCm, -⟩ := strand_line FC SC
  have dX := strands_disjoint hs FB FC hdis (by decide : false ≠ true) SX SC hCm
  have dB := strands_disjoint hs FB FC hdis (by decide : false ≠ true) SB SC hCm
  obtain ⟨bc, cb, h0, h1⟩ := model_heights hs FB FC hdis hcr.1 SB SC hCm b c hb hc hb1 hc1
  have shared : lineOf I X (-1) = lineOf I B.model (-1) := by
    rw [hlX (-1) (by norm_num), hlB (-1) (by norm_num)]
  have g := proper_deck hfCm 0
  have X0 : range (deck 0 ∘ lineOf I X) ⊆ downSet (deck 0 ∘ lineOf I C.model) := by
    refine (isPreconnected_range (proper_deck hfX 0).cont).subset_right_of_subset_union
      g.sides.1 g.sides.2.1 g.sides.2.2.1 ?_
      ⟨_, ⟨-1, rfl⟩, ?_⟩
    · rw [g.sides.2.2.2.1]
      rintro z ⟨t, rfl⟩ ⟨u, hu⟩
      refine dX 0 t u ?_
      simpa [Function.comp, deck_zero] using hu.symm
    · have := h0 ⟨-1, rfl⟩
      simpa only [Function.comp, shared] using this
  have X1 : range (deck 1 ∘ lineOf I X) ⊆ upSet (deck 0 ∘ lineOf I C.model) := by
    refine (isPreconnected_range (proper_deck hfX 1).cont).subset_left_of_subset_union
      g.sides.1 g.sides.2.1 g.sides.2.2.1 ?_
      ⟨_, ⟨-1, rfl⟩, ?_⟩
    · rw [g.sides.2.2.2.1]
      rintro z ⟨t, rfl⟩ ⟨u, hu⟩
      refine dX (-1) t u ?_
      have h' := congrArg (deck (-1)) hu
      simp only [Function.comp] at h'
      rw [deck_add, deck_add, neg_add_cancel, deck_zero] at h'
      rw [← h']; congr 1
    · have := h1 ⟨-1, rfl⟩
      simpa only [Function.comp, shared] using this
  have xc : x.im < c.im := by
    have := lt_of_below (proper_deck hfX 0) g
      (fun t u h => dX 0 t u (by simpa [Function.comp, deck_zero] using h)) I.modulus _ _
      (right_height FB SX x hx hx1 0) (right_height FC SC c hc hc1 0) X0
    simpa using this
  have cx : c.im < x.im + fullTurn := by
    have := lt_of_above g (proper_deck hfX 1)
      (fun u t h => by
        refine dX (-1) t u ?_
        have h' := congrArg (deck (-1)) h
        simp only [Function.comp] at h'
        rw [deck_add, deck_add, neg_add_cancel, deck_zero] at h'
        rw [← h']; congr 1)
      I.modulus _ _ (right_height FC SC c hc hc1 0) (right_height FB SX x hx hx1 1) X1
    simpa using this
  refine ⟨⟨fun s => ?_, hXY.1.2.1,
    fun j => lifts_of_heights hfX hfCm x.im c.im (right_height FB SX x hx hx1) (right_height FC SC c hc hc1)
      dX xc cx j⟩, hXY.2.1, hcr.2.2⟩
  cases s
  · exact hXY.1.1 false
  · exact hcr.1.1 true

theorem cross_second (I : AnnularCut) (hI : I.marked) (hs : I.separated) (B C : Ribbon) (h : matchPair I B C)
    (X Y : Curve) (hY : lands I C true Y) (hXY : I.crossing (X,Y)) : I.crossing (B.model, Y) := by
  obtain ⟨hvB, hvC, hfB, hfC, hou, hdis, -, hcr⟩ := h
  have FB : Fit I B := ⟨hvB, hfB, subset_union_left.trans hou⟩
  have FC : Fit I C := ⟨hvC, hfC, subset_union_right.trans hou⟩
  have hdis' : ∀ k : ℤ, Disjoint C.outer (atInfinity (deck k) '' B.outer) := by
    intro k
    refine Set.disjoint_left.2 ?_
    rintro z hz ⟨y, hy, rfl⟩
    refine Set.disjoint_left.1 (hdis (-k)) hy ⟨_, hz, ?_⟩
    obtain ⟨w, -, rfl⟩ := FB.2.2 hy
    show pt (deck (-k) (deck k w)) = pt w
    rw [deck_add, neg_add_cancel, deck_zero]
  have hCm : C.model.openTrace ⊆ C.inner := hvC.2.2.2.2.2.2.2
  have hBm : B.model.openTrace ⊆ B.inner := hvB.2.2.2.2.2.2.2
  have SY : Strand I C true Y := strand_of_ordered hXY.1 true hY.2.1
  have SB : Strand I B false B.model := strand_of_ordered hcr.1 false (hBm.trans subset_union_left)
  have SC : Strand I C true C.model := strand_of_ordered hcr.1 true (hCm.trans subset_union_left)
  obtain ⟨y, hy, hy1, -, hfY, hlY, -⟩ := strand_line FC SY
  obtain ⟨b, hb, hb1, -, hfBm, -⟩ := strand_line FB SB
  obtain ⟨c, hc, hc1, -, hfCm, hlC, -⟩ := strand_line FC SC
  have flip : ∀ D : Curve, (∀ k : ℤ, ∀ t u, lineOf I D t ≠ deck k (lineOf I B.model u)) →
      ∀ k : ℤ, ∀ t u, lineOf I B.model t ≠ deck k (lineOf I D u) := by
    intro D d k t u h
    refine d (-k) u t ?_
    rw [h, deck_add, neg_add_cancel, deck_zero]
  have dY := flip Y (strands_disjoint hs FC FB hdis' (by decide : true ≠ false) SY SB hBm)
  have dC := flip C.model (strands_disjoint hs FC FB hdis' (by decide : true ≠ false) SC SB hBm)
  obtain ⟨bc, cb, -, -⟩ := model_heights hs FB FC hdis hcr.1 SB SC hCm b c hb hc hb1 hc1
  have lifts := fun j => lifts_of_heights hfBm hfCm b.im c.im (right_height FB SB b hb hb1)
    (right_height FC SC c hc hc1) dC bc cb j
  have shared : lineOf I Y (-1) = lineOf I C.model (-1) := by
    rw [hlY (-1) (by norm_num), hlC (-1) (by norm_num)]
  have g0 := proper_deck hfBm 0
  have g1 := proper_deck hfBm 1
  have dis0 : ∀ u t, deck 0 (lineOf I B.model u) ≠ lineOf I Y t := by
    intro u t h
    rw [deck_zero] at h
    exact dY 0 u t (by rw [deck_zero]; exact h)
  have dis1 : ∀ t u, lineOf I Y t ≠ deck 1 (lineOf I B.model u) := by
    intro t u h
    refine dY (-1) u t ?_
    rw [h, deck_add, neg_add_cancel, deck_zero]
  have C0 : range (deck 0 ∘ lineOf I C.model) ⊆ upSet (deck 0 ∘ lineOf I B.model) := by
    have L := lines_lower g0 (proper_deck hfCm 0) (fun t u h => dC 0 t u (by simpa [Function.comp, deck_zero] using h))
      I.modulus _ _ (right_height FB SB b hb hb1 0) (right_height FC SC c hc hc1 0) (by simpa using bc)
    exact L.2.2.2
  have C1 : range (deck 0 ∘ lineOf I C.model) ⊆ downSet (deck 1 ∘ lineOf I B.model) := by
    have L := lines_lower (proper_deck hfCm 0) g1 (fun u t h => by
        refine dC (-1) t u ?_
        have h' := congrArg (deck (-1)) h
        simp only [Function.comp] at h'
        rw [deck_add, deck_add, neg_add_cancel, deck_zero] at h'
        rw [← h']; congr 1)
      I.modulus _ _ (right_height FC SC c hc hc1 0) (right_height FB SB b hb hb1 1) (by simpa using cb)
    exact L.2.2.1
  have Y0 : range (deck 0 ∘ lineOf I Y) ⊆ upSet (deck 0 ∘ lineOf I B.model) := by
    refine (isPreconnected_range (proper_deck hfY 0).cont).subset_left_of_subset_union
      g0.sides.1 g0.sides.2.1 g0.sides.2.2.1 ?_ ⟨_, ⟨-1, rfl⟩, ?_⟩
    · rw [g0.sides.2.2.2.1]
      rintro z ⟨t, rfl⟩ ⟨u, hu⟩
      refine dis0 u t ?_
      simpa [Function.comp, deck_zero] using hu
    · have := C0 ⟨-1, rfl⟩
      simpa only [Function.comp, shared] using this
  have Y1 : range (deck 0 ∘ lineOf I Y) ⊆ downSet (deck 1 ∘ lineOf I B.model) := by
    refine (isPreconnected_range (proper_deck hfY 0).cont).subset_right_of_subset_union
      g1.sides.1 g1.sides.2.1 g1.sides.2.2.1 ?_ ⟨_, ⟨-1, rfl⟩, ?_⟩
    · rw [g1.sides.2.2.2.1]
      rintro z ⟨t, rfl⟩ ⟨u, hu⟩
      refine dis1 t u ?_
      simp only [Function.comp, deck_zero] at hu
      exact hu.symm
    · have := C1 ⟨-1, rfl⟩
      simpa only [Function.comp, shared] using this
  have by' : b.im < y.im := by
    have := lt_of_above g0 (proper_deck hfY 0) (fun u t h => dis0 u t (by simpa [Function.comp, deck_zero] using h))
      I.modulus _ _ (right_height FB SB b hb hb1 0) (right_height FC SY y hy hy1 0) Y0
    simpa using this
  have yb : y.im < b.im + fullTurn := by
    have := lt_of_below (proper_deck hfY 0) g1 (fun t u h => dis1 t u (by simpa [Function.comp, deck_zero] using h))
      I.modulus _ _ (right_height FC SY y hy hy1 0) (right_height FB SB b hb hb1 1) Y1
    simpa using this
  refine ⟨⟨fun s => ?_, hcr.1.2.1,
    fun j => lifts_of_heights hfBm hfY b.im y.im (right_height FB SB b hb hb1) (right_height FC SY y hy hy1)
      dY by' yb j⟩, hcr.2.1, hXY.2.2⟩
  cases s
  · exact hcr.1.1 false
  · exact hXY.1.1 true

/-! ## Connectivity of the matched cells -/

/-- Two ribbons about one model arc contain a third one. -/
theorem narrow_ribbon (B1 B2 : Ribbon) (R : Region) (h1 : B1.valid) (h2 : B2.valid) (f1 : ribbonFull B1 R)
    (f2 : ribbonFull B2 R) (hm : B1.model = B2.model) :
    ∃ B : Ribbon, B.valid ∧ ribbonFull B R ∧ B.outer ⊆ B1.outer ∧ B.outer ⊆ B2.outer ∧ B.model = B1.model := by
  obtain ⟨c1, s1, l1, k1, m1, a1, b1, o1⟩ := h1
  obtain ⟨c2, s2, l2, k2, m2, a2, b2, o2⟩ := h2
  obtain ⟨⟨p1, e1, q1⟩, ⟨-, r1, t1⟩, u1⟩ := f1
  obtain ⟨⟨p2, e2, q2⟩, ⟨-, r2, t2⟩, u2⟩ := f2
  have hx : B2.entry = B1.entry := by rw [← a2, ← hm, a1]
  have hy : B2.exit = B1.exit := by rw [← b2, ← hm, b1]
  have D1 : Lib.N77_4Narrow.Disk R B1.entry B1.exit B1.model B1.outer B1.inner B1.endFlanks B1.chart :=
    ⟨c1, s1, l1, k1, p1, o1, e1, q1, r1, t1, u1⟩
  have D2 : Lib.N77_4Narrow.Disk R B1.entry B1.exit B1.model B2.outer B2.inner B2.endFlanks B2.chart := by
    rw [hm, ← hx, ← hy]; exact ⟨c2, s2, l2, k2, p2, o2, e2, q2, r2, t2, u2⟩
  obtain ⟨U, N, E, f, D, hU, -⟩ := Lib.N77_4Narrow.narrow m1 a1 b1 D1 D2
  exact ⟨⟨N, U, f, B1.entry, B1.exit, E, B1.model⟩,
    ⟨D.chart, D.sub, D.clos, D.flanks, m1, a1, b1, D.arc⟩,
    ⟨⟨D.opn, D.ends, D.chord⟩, ⟨D.opn, D.onR, D.sector⟩, D.flank⟩, hU.trans inter_subset_left,
    hU.trans inter_subset_right, rfl⟩

/-- Two ribbons about one first model contain a narrower one which fits every partner of either. -/
theorem narrow_first (I : AnnularCut) (hI : I.marked) (hs : I.separated) (B1 B2 C1 C2 : Ribbon)
    (h1 : matchPair I B1 C1) (h2 : matchPair I B2 C2) (hm : B1.model = B2.model) :
    ∃ B : Ribbon, (∀ C, matchPair I B1 C → matchPair I B C) ∧ (∀ C, matchPair I B2 C → matchPair I B C) := by
  obtain ⟨v1, -, f1, -⟩ := h1
  obtain ⟨v2, -, f2, -⟩ := h2
  obtain ⟨B, v, f, s1, s2, e⟩ := narrow_ribbon B1 B2 _ v1 v2 f1 f2 hm
  have key : ∀ B' : Ribbon, B.outer ⊆ B'.outer → B.model = B'.model → ∀ C, matchPair I B' C → matchPair I B C := by
    intro B' hs' he C ⟨_, vC, _, fC, hstr, hd, hself, hcr⟩
    refine ⟨v, vC, f, fC, union_subset (hs'.trans (subset_union_left.trans hstr)) (subset_union_right.trans hstr),
      fun j => (hd j).mono_left hs', fun j hj => ⟨(hself j hj).1.mono hs' (image_mono hs'), (hself j hj).2⟩, ?_⟩
    rw [he]; exact hcr
  exact ⟨B, key B1 s1 e, key B2 s2 (e.trans hm)⟩

theorem narrow_second (I : AnnularCut) (hI : I.marked) (hs : I.separated) (B1 B2 C1 C2 : Ribbon)
    (h1 : matchPair I B1 C1) (h2 : matchPair I B2 C2) (hm : C1.model = C2.model) :
    ∃ C : Ribbon, (∀ B, matchPair I B C1 → matchPair I B C) ∧ (∀ B, matchPair I B C2 → matchPair I B C) := by
  obtain ⟨-, v1, -, f1, -⟩ := h1
  obtain ⟨-, v2, -, f2, -⟩ := h2
  obtain ⟨C, v, f, s1, s2, e⟩ := narrow_ribbon C1 C2 _ v1 v2 f1 f2 hm
  have key : ∀ C' : Ribbon, C.outer ⊆ C'.outer → C.model = C'.model → ∀ B, matchPair I B C' → matchPair I B C := by
    intro C' hs' he B ⟨vB, _, fB, _, hstr, hd, hself, hcr⟩
    refine ⟨vB, v, fB, f, union_subset (subset_union_left.trans hstr) (hs'.trans (subset_union_right.trans hstr)),
      fun j => (hd j).mono_right (image_mono hs'), fun j hj => ⟨(hself j hj).1, (hself j hj).2.mono hs' (image_mono hs')⟩, ?_⟩
    rw [he]; exact hcr
  exact ⟨C, key C1 s1 e, key C2 s2 (e.trans hm)⟩

/-- A pair of arcs which are the models of some matched cell. -/
def Arcs (I : AnnularCut) (m : Curve × Curve) : Prop :=
  ∃ k : Cell, matchPair I k.1 k.2 ∧ (k.1.model, k.2.model) = m

/-- A crossing pair whose arcs stay in the open strip between their ends. A crossing arc may touch the base, and then
no ribbon contains it. -/
def Good (I : AnnularCut) (m : Curve × Curve) : Prop :=
  I.crossing m ∧ m.1.openTrace ⊆ I.strip ∧ m.2.openTrace ⊆ I.strip ∧
    ∀ j : ℤ, Disjoint m.1.openTrace (atInfinity (deck j) '' m.2.openTrace)

theorem good_of_arcs (I : AnnularCut) (m : Curve × Curve) (h : Arcs I m) : Good I m := by
  obtain ⟨k, ⟨hB, hC, -, -, hsub, hdis, -, hcr⟩, rfl⟩ := h
  have h1 : k.1.model.openTrace ⊆ k.1.outer := hB.2.2.2.2.2.2.2.trans hB.2.1
  have h2 : k.2.model.openTrace ⊆ k.2.outer := hC.2.2.2.2.2.2.2.trans hC.2.1
  exact ⟨hcr, h1.trans (subset_union_left.trans hsub), h2.trans (subset_union_right.trans hsub),
    fun j => (hdis j).mono h1 (image_mono h2)⟩

section Tubes
open IGBlueprint.Lib.N77_4Band IGBlueprint.Lib.N29_1

private theorem pt_finish_trace (c : Curve) : c.finish ∈ c.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- A point of a line strictly inside the strip is a point of the open trace. -/
private theorem line_inside {M y0 y1 : ℝ} {c : Curve} (hM : 0 < M) (hc : IGBlueprint.Lib.N77_4Band.Cross M y0 y1 c) {z : ℂ}
    (hz : z ∈ range (IGBlueprint.Lib.N77_4Band.lineOf c)) (h : z.re ∈ Ioo 0 M) : pt z ∈ c.openTrace := by
  obtain ⟨t, ht, e⟩ := (line_of hM hc).mem_trace hz h.1.le h.2.le
  rcases eq_or_lt_of_le ht.1 with k | k
  · rw [← k, show c.run 0 = c.start from rfl, hc.start] at e
    have := congrArg Complex.re (OnePoint.coe_injective e)
    simp at this
    linarith [h.1]
  rcases eq_or_lt_of_le ht.2 with k' | k'
  · rw [k', show c.run 1 = c.finish from rfl, hc.finish] at e
    have := congrArg Complex.re (OnePoint.coe_injective e)
    simp at this
    linarith [h.2]
  exact ⟨t, ⟨k, k'⟩, e⟩

/-- Two extended lines with the first weakly below the second have ordered right ends. -/
private theorem end_lt {M a0 a1 b0 b1 : ℝ} {f g : ℝ → ℂ} (hf : IGBlueprint.Lib.N77_4Band.Wall M a0 a1 f) (hg : IGBlueprint.Lib.N77_4Band.Wall M b0 b1 g)
    (hsub : range f ⊆ closure (downSet g))
    (hf' : ∀ t : ℝ, 1 < t → f t = (M : ℂ) + a1 * Complex.I + ((t - 1 : ℝ) : ℂ))
    (hg' : ∀ t : ℝ, 1 < t → g t = (M : ℂ) + b1 * Complex.I + ((t - 1 : ℝ) : ℂ))
    (a b : Passage) (ha : a.pos = f) (hb : b.pos = g) (ia : a.I = univ) (ib : b.I = univ)
    (hs : ¬ a.sharedAny b) : a1 < b1 := by
  rcases lt_trichotomy a1 b1 with h | h | h
  · exact h
  · refine absurd ?_ hs
    refine ⟨2, ia ▸ mem_univ _, 3, ia ▸ mem_univ _, 2, ib ▸ mem_univ _, 3, ib ▸ mem_univ _,
      by norm_num, by norm_num, ?_⟩
    refine IGBlueprint.Lib.N77_4Narrow.ofFun_congr fun u hu => ?_
    have k : 1 < 2 + (3 - 2) * u := by linarith [hu.1]
    show pt (a.pos (2 + (3 - 2) * u)) = pt (b.pos (2 + (3 - 2) * u))
    rw [ha, hb, hf' _ k, hg' _ k, h]
  · set z : ℂ := ((M + 1 : ℝ) : ℂ) + a1 * Complex.I with hz
    have zre : M ≤ z.re := by simp [hz]
    have zim : z.im = a1 := by simp [hz]
    have zf : z ∈ range f := (hf.right z zre).2 zim
    have zu : z ∈ upSet g := hg.up_right zre (by rw [zim]; exact h)
    obtain ⟨w, hwu, hwd⟩ := mem_closure_iff.1 (hsub zf) _ hg.open_up zu
    exact absurd (hg.disj.le_bot ⟨hwu, hwd⟩) id

end Tubes

open IGBlueprint.Lib.N77_4Band IGBlueprint.Lib.N29_1 in
/-- PIECE (i): every such pair carries matched ribbons (thin Jordan neighbourhoods of the arcs, with flanks on the
base and on the outer edge). -/
theorem arcs_of_good (I : AnnularCut) (hI : I.marked) (hs : I.separated) (m : Curve × Curve)
    (h : Good I m) : Arcs I m := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hcr : I.crossing m := h.1
  have odis := h.2.2.2
  have o1 := h.2.1
  have o2 := h.2.2.1
  obtain ⟨hends, -, hord⟩ := hcr.1
  obtain ⟨s1, b1, ⟨w1, hw1, e1⟩, -⟩ := hends false
  obtain ⟨s2, b2, ⟨w2, hw2, e2⟩, -⟩ := hends true
  replace s1 : m.1.Simple := s1
  replace s2 : m.2.Simple := s2
  replace b1 : m.1.start = pt (I.driver * Complex.I) := b1
  replace b2 : m.2.start = pt (I.force * Complex.I) := b2
  replace e1 : m.1.finish = pt w1 := e1.symm
  replace e2 : m.2.finish = pt w2 := e2.symm
  have wform : ∀ w : ℂ, w.re = I.modulus → w = (I.modulus : ℂ) + (w.im : ℂ) * Complex.I := by
    intro w hw
    apply Complex.ext <;> simp [hw]
  set x1 := w1.im with hx1
  set y1 := w2.im with hy1
  have CX : IGBlueprint.Lib.N77_4Band.Cross I.modulus I.driver x1 m.1 :=
    ⟨s1, b1, by rw [e1]; exact congrArg pt (wform w1 hw1), o1⟩
  have CY : IGBlueprint.Lib.N77_4Band.Cross I.modulus I.force y1 m.2 :=
    ⟨s2, b2, by rw [e2]; exact congrArg pt (wform w2 hw2), o2⟩
  have T0 : 0 < fullTurn := by unfold fullTurn; positivity
  have h0 : I.driver < I.force := by linarith [hs.1]
  have h0' : I.force < I.driver + fullTurn := by linarith [hs.2]
  have LX := line_of hM CX
  have LY := line_of hM CY
  have WX := LX.wall hM
  have WY := LY.wall hM
  have WX' := WX.shift fullTurn
  have tail : ∀ {y0 y : ℝ} {c : Curve}, IGBlueprint.Lib.N77_4Band.Cross I.modulus y0 y c → ∀ t : ℝ, 1 < t →
      IGBlueprint.Lib.N77_4Band.lineOf c t = (I.modulus : ℂ) + y * Complex.I + ((t - 1 : ℝ) : ℂ) := by
    intro y0 y c hc t ht
    unfold IGBlueprint.Lib.N77_4Band.lineOf
    rw [if_neg (by linarith), if_neg (not_le.2 ht), hc.finish]
    rfl
  have tail' : ∀ t : ℝ, 1 < t → IGBlueprint.Lib.N77_4Band.lineOf m.1 t + (fullTurn : ℂ) * Complex.I =
      (I.modulus : ℂ) + ((x1 + fullTurn : ℝ) : ℂ) * Complex.I + ((t - 1 : ℝ) : ℂ) := by
    intro t ht
    rw [tail CX t ht]; push_cast; ring
  have hj := hord 0
  have C0 : ((I.extendedLine m.1).translate 0).pos = IGBlueprint.Lib.N77_4Band.lineOf m.1 := by
    funext t
    show deck 0 (IGBlueprint.Lib.N77_4Band.lineOf m.1 t) = IGBlueprint.Lib.N77_4Band.lineOf m.1 t
    simp [deck]
  have D0 : ((I.extendedLine m.2).translate 0).pos = IGBlueprint.Lib.N77_4Band.lineOf m.2 := by
    funext t
    show deck 0 (IGBlueprint.Lib.N77_4Band.lineOf m.2 t) = IGBlueprint.Lib.N77_4Band.lineOf m.2 t
    simp [deck]
  have C1 : ((I.extendedLine m.1).translate (0 + 1)).pos =
      fun t => IGBlueprint.Lib.N77_4Band.lineOf m.1 t + (fullTurn : ℂ) * Complex.I := by
    funext t
    show deck (0 + 1) (IGBlueprint.Lib.N77_4Band.lineOf m.1 t) = _
    simp [deck]
  have h1 : x1 < y1 :=
    end_lt WX WY (by rw [← C0, ← D0]; exact hj.1.2.2.1) (tail CX) (tail CY) _ _ C0 D0 rfl rfl
      hj.2.2.1
  have h1' : y1 < x1 + fullTurn :=
    end_lt WY WX' (by rw [← D0, ← C1]; exact hj.2.1.2.2.1) (tail CY) tail' _ _ D0 C1 rfl rfl
      hj.2.2.2
  have d1 : Disjoint (range (IGBlueprint.Lib.N77_4Band.lineOf m.1)) (range (IGBlueprint.Lib.N77_4Band.lineOf m.2)) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    by_cases a : z.re ≤ 0
    · have p := (WX.left z a).1 hz
      have q := (WY.left z a).1 hz'
      linarith
    by_cases b : I.modulus ≤ z.re
    · have p := (WX.right z b).1 hz
      have q := (WY.right z b).1 hz'
      linarith
    have k : z.re ∈ Ioo 0 I.modulus := ⟨not_le.1 a, not_le.1 b⟩
    refine disjoint_left.1 (odis 0) (line_inside hM CX hz k) ⟨pt z, line_inside hM CY hz' k, ?_⟩
    show pt (deck 0 z) = pt z
    simp [deck]
  have d2 : Disjoint (range (IGBlueprint.Lib.N77_4Band.lineOf m.2))
      (range (fun t => IGBlueprint.Lib.N77_4Band.lineOf m.1 t + (fullTurn : ℂ) * Complex.I)) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    by_cases a : z.re ≤ 0
    · have p := (WY.left z a).1 hz
      have q := (WX'.left z a).1 hz'
      linarith
    by_cases b : I.modulus ≤ z.re
    · have p := (WY.right z b).1 hz
      have q := (WX'.right z b).1 hz'
      linarith
    have k : z.re ∈ Ioo 0 I.modulus := ⟨not_le.1 a, not_le.1 b⟩
    obtain ⟨t, ht⟩ := hz'
    have k' : (IGBlueprint.Lib.N77_4Band.lineOf m.1 t).re = z.re := by rw [← ht]; simp
    have hX : pt (IGBlueprint.Lib.N77_4Band.lineOf m.1 t) ∈ m.1.openTrace :=
      line_inside hM CX (mem_range_self t) (k' ▸ k)
    refine disjoint_left.1 (odis (-1)) hX ⟨pt z, line_inside hM CY hz k, ?_⟩
    show pt (deck (-1) z) = pt (IGBlueprint.Lib.N77_4Band.lineOf m.1 t)
    rw [← ht]
    congr 1
    simp [deck]
  obtain ⟨F, V, U, E, G, W, Z, E', tX, tY, sub, cross, self⟩ :=
    two_tubes (T := fullTurn) hM CX CY h0 h1 h0' h1' d1 d2
  have valid : ∀ (F : SphereMap) (V U E : Set Sph) (a : Curve), a.Simple → IGBlueprint.Lib.N77_4Band.Tube I.modulus a F V U E →
      (⟨V, U, F, a.start, a.finish, E, a⟩ : Ribbon).valid ∧
        ribbonFull ⟨V, U, F, a.start, a.finish, E, a⟩ (I.base ∪ I.oneEdge) := by
    intro F V U E a ha t
    exact ⟨⟨⟨t.ext, t.zero, t.inf⟩, t.sub, t.cl, t.front, ha, rfl, rfl, t.model⟩,
      ⟨t.isOpen, t.ends, t.chord⟩, ⟨t.isOpen, t.onWalls, t.sector⟩, t.flank⟩
  obtain ⟨vX, fX⟩ := valid F V U E m.1 s1 tX
  obtain ⟨vY, fY⟩ := valid G W Z E' m.2 s2 tY
  exact ⟨(⟨V, U, F, m.1.start, m.1.finish, E, m.1⟩, ⟨W, Z, G, m.2.start, m.2.finish, E', m.2⟩),
    ⟨vX, vY, fX, fY, sub, cross, self, h.1⟩, rfl⟩

/-- PIECE (ii), IG.tex 35143-35168: second arcs are joined by a chain in which consecutive arcs have a common first
partner. With `L(c)` the open side below `c`: take crossings `q = c_0 < c_1 < .. < c_N < D q` and
`r_k` = filled component of `L q ∩ (L q' ∪ D^-k L c_k)`; then `D^-1 r_k < r_(k+1) ≤ r_k`, and the partner lies in that
band. Its end exists because the allowed pairs of ends are convex (`receive` connected). Then the same from `q'`. -/
theorem good_chain_of_planar (hP : IGBlueprint.Lib.N77_4Chain.Planar)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (hr : ∀ s, IsPreconnected (I.receive s)) (m m' : Curve × Curve) (hm : Good I m) (hm' : Good I m') :
    ∃ (N : ℕ) (r s : ℕ → Curve), r 0 = m.2 ∧ r N = m'.2 ∧
      ∀ k < N, Good I (s k, r k) ∧ Good I (s k, r (k+1)) := by
  obtain ⟨hg, hsub, -, hmod, hmap, -, -, ⟨e, he, hr0⟩, h1, -, hE⟩ := hI
  have hstub : I.stub = e.prefixTo I.time := by first | exact hr0.1 | exact hr0
  obtain ⟨hf1, -, h00, hφ, -, -, -, -, hdis, -⟩ := hg
  have h0W : pt 0 ∉ I.region := by
    intro h
    refine h.2 ?_
    intro h'
    have h2 : pt 0 ∈ I.stub.trace := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [hstub]
      exact IGBlueprint.Lib.N27_1.PrefixState.start_prefixTo he I.time
    exact connectedComponentIn_subset _ _ h' h2
  have hpole : pole ∉ I.outer.region := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hf1⟩)
  obtain ⟨hd, h0, hper⟩ := IGBlueprint.Lib.N77_4Chain.coord_props (m := I.modulus) I.map I.outer.diskChart
    I.region I.outer.region hmap hφ sdiff_subset h00 h0W hpole I.diskLog (fun _ => rfl)
  obtain ⟨N, r, s, h0', hN, h⟩ := IGBlueprint.Lib.N77_4Chain.good_chain_core hP I.modulus I.driver I.force
    hmod hs I.diskLog hd h0 hper h1 hE I.outer.offsets I.outer.receivers hdis I.receive (fun _ => rfl) hr
    m m' hm hm'
  exact ⟨N, r, s, h0', hN, fun k hk => ⟨(h k hk).1, (h k hk).2.1⟩⟩

/-- The same words without the planar hypothesis: c5's `arcBetween` supplies it. -/
theorem good_chain
    (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (hr : ∀ s, IsPreconnected (I.receive s)) (m m' : Curve × Curve) (hm : Good I m) (hm' : Good I m') :
    ∃ (N : ℕ) (r s : ℕ → Curve), r 0 = m.2 ∧ r N = m'.2 ∧
      ∀ k < N, Good I (s k, r k) ∧ Good I (s k, r (k+1)) :=
  good_chain_of_planar IGBlueprint.Lib.N77_4Between.arcBetween I hI hs hr m m' hm hm'

/-- IG.tex 35143-35168 on arcs alone: any two pairs of model arcs are joined by changing one arc at a time. -/
theorem arcs_connected (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (hr : ∀ s, IsPreconnected (I.receive s)) (m m' : Curve × Curve) (hm : Arcs I m) (hm' : Arcs I m') :
    Relation.ReflTransGen (fun a b => Arcs I a ∧ Arcs I b ∧ (a.1 = b.1 ∨ a.2 = b.2)) m m' := by
  obtain ⟨N, r, s, h0, hN, hstep⟩ :=
    good_chain I hI hs hr m m' (good_of_arcs I m hm) (good_of_arcs I m' hm')
  have A := arcs_of_good I hI hs
  have key : ∀ k, k ≤ N → ∃ x, Arcs I (x, r k) ∧
      Relation.ReflTransGen (fun a b => Arcs I a ∧ Arcs I b ∧ (a.1 = b.1 ∨ a.2 = b.2)) m (x, r k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨m.1, ?_⟩
      rw [h0]
      exact ⟨hm, .refl⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, hx, path⟩ := ih (Nat.le_of_succ_le hk)
      have a := A _ (hstep k hk).1
      have b := A _ (hstep k hk).2
      exact ⟨s k, b, (path.tail ⟨hx, a, Or.inr rfl⟩).tail ⟨a, b, Or.inl rfl⟩⟩
  obtain ⟨x, hx, path⟩ := key N le_rfl
  exact path.tail ⟨hx, hm', Or.inr hN⟩

/-- IG.tex 35143-35170: model crossings deform into one another, one ribbon at a time. -/
theorem connected (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (hr : ∀ s, IsPreconnected (I.receive s)) (k k' : Cell)
    (hk : matchPair I k.1 k.2) (hk' : matchPair I k'.1 k'.2) :
    Relation.ReflTransGen (Step I) k k' := by
  have same : ∀ k k' : Cell, matchPair I k.1 k.2 → matchPair I k'.1 k'.2 →
      k.1.model = k'.1.model ∨ k.2.model = k'.2.model → Relation.ReflTransGen (Step I) k k' := by
    intro k k' h h' e
    rcases e with e | e
    · obtain ⟨B, h1, h2⟩ := narrow_first I hI hs k.1 k'.1 k.2 k'.2 h h' e
      have a : matchPair I B k.2 := h1 _ h
      have b : matchPair I B k'.2 := h2 _ h'
      have s1 : Step I k (B, k.2) := ⟨h, a, Or.inr rfl⟩
      have s2 : Step I (B, k.2) (B, k'.2) := ⟨a, b, Or.inl rfl⟩
      have s3 : Step I (B, k'.2) k' := ⟨b, h', Or.inr rfl⟩
      exact ((Relation.ReflTransGen.single s1).tail s2).tail s3
    · obtain ⟨C, h1, h2⟩ := narrow_second I hI hs k.1 k'.1 k.2 k'.2 h h' e
      have a : matchPair I k.1 C := h1 _ h
      have b : matchPair I k'.1 C := h2 _ h'
      have s1 : Step I k (k.1, C) := ⟨h, a, Or.inl rfl⟩
      have s2 : Step I (k.1, C) (k'.1, C) := ⟨a, b, Or.inr rfl⟩
      have s3 : Step I (k'.1, C) k' := ⟨b, h', Or.inl rfl⟩
      exact ((Relation.ReflTransGen.single s1).tail s2).tail s3
  have H := arcs_connected I hI hs hr (k.1.model, k.2.model) (k'.1.model, k'.2.model)
    ⟨k, hk, rfl⟩ ⟨k', hk', rfl⟩
  have key : ∀ m', Relation.ReflTransGen (fun a b => Arcs I a ∧ Arcs I b ∧ (a.1 = b.1 ∨ a.2 = b.2))
      (k.1.model, k.2.model) m' → ∀ k' : Cell, matchPair I k'.1 k'.2 → (k'.1.model, k'.2.model) = m' →
      Relation.ReflTransGen (Step I) k k' := by
    intro m' hm'
    induction hm' with
    | refl =>
      intro k' h' e
      exact same k k' hk h' (Or.inl (congrArg Prod.fst e).symm)
    | tail _ hbc ih =>
      intro k' h' e
      obtain ⟨⟨j, hj, ej⟩, _, share⟩ := hbc
      refine (ih j hj ej).trans (same j k' hj h' ?_)
      rcases share with sh | sh
      · exact Or.inl (((congrArg Prod.fst ej).trans sh).trans (congrArg Prod.fst e).symm)
      · exact Or.inr (((congrArg Prod.snd ej).trans sh).trans (congrArg Prod.snd e).symm)
  exact key _ H k' hk' rfl

/-! ## Proved: positivity of every cell, constancy and the assembly -/

theorem disintegrate (P : Measure DirectedPair) [IsFiniteMeasure P] (F G : DirectedPair → Curve)
    (hF : Measurable F) (hG : Measurable G) (K : Curve → Measure Curve) (h : Given P F G K) :
    ∃ κ : Kernel Curve Curve, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map F, κ x = K x) ∧
      P.map (fun w => (F w, G w)) = (P.map F) ⊗ₘ κ := by
  classical
  obtain ⟨_, _, hKm, hKp, hrect⟩ := h
  set K1 := hKm.mk K with hK1
  have hE : MeasurableSet {x : Curve | K1 x univ = 1} :=
    (Measure.measurable_coe .univ).comp hKm.measurable_mk (measurableSet_singleton 1)
  let κ : Kernel Curve Curve := ⟨fun x => if K1 x univ = 1 then K1 x else Measure.dirac default,
    Measurable.ite hE hKm.measurable_mk measurable_const⟩
  have hκ : IsMarkovKernel κ := ⟨fun x => by
    by_cases h1 : K1 x univ = 1
    · have : κ x = K1 x := if_pos h1
      rw [this]; exact ⟨h1⟩
    · have : κ x = Measure.dirac default := if_neg h1
      rw [this]; infer_instance⟩
  have hae : ∀ᵐ x ∂P.map F, κ x = K x := by
    filter_upwards [hKm.ae_eq_mk, hKp] with x h1 h2
    have h3 : K1 x univ = 1 := by
      rw [show K1 x = K x from h1.symm]; exact h2.measure_univ
    show (if K1 x univ = 1 then K1 x else Measure.dirac default) = K x
    rw [if_pos h3]; exact h1.symm
  refine ⟨κ, hκ, hae, ?_⟩
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply (hF.prodMk hG) (hA.prod hB), Measure.compProd_apply_prod hA hB]
  show P {w | F w ∈ A ∧ G w ∈ B} = ∫⁻ x in A, κ x B ∂P.map F
  rw [hrect A B hA hB, setLIntegral_map hA (κ.measurable_coe hB) hF]
  refine setLIntegral_congr_fun_ae (hF hA) ?_
  filter_upwards [ae_of_ae_map hF.aemeasurable hae] with w hw _
  rw [hw]

theorem model_mass (μ : Measure Curve) (A : Curve) (h : supportAt μ A) {ε : ℝ} (hε : 0 < ε) :
    0 < μ (Metric.ball A ε) := by
  obtain ⟨T, _, hT, h0⟩ := h ε hε
  refine h0.trans_le (measure_mono fun X hX => ?_)
  rw [Metric.mem_ball, dist_comm]
  exact hT hX

theorem univ_ne (μ : Measure Curve) (A : Curve) (h : supportAt μ A) : μ ≠ 0 := by
  intro h0
  have := model_mass μ A h one_pos
  rw [h0] at this
  simp at this

/-- A positive cell gives mass to first paths near the first model, and to second paths near the second. -/
theorem marginal_pos (P : Measure DirectedPair) (I : AnnularCut) (M : Bool → Ribbon → Measure Curve)
    (hM : matchSupport P I M) (k : Cell) (hk : matchPair I k.1 k.2) (hpos : Positive P (cellSet I k))
    {ε : ℝ} (hε : 0 < ε) :
    0 < P (Metric.ball k.1.model ε ×ˢ univ) ∧ 0 < P (univ ×ˢ Metric.ball k.2.model ε) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hM.2.2 k.1 k.2 hk
  have h := h5 hpos
  have hne : ∀ E : Set DirectedPair, (M false k.1).prod (M true k.2) E ≠ 0 → 0 < P E := by
    intro E hE
    refine pos_iff_ne_zero.2 fun h0 => hE (h.2 ?_)
    exact le_antisymm ((Measure.restrict_le_self E).trans h0.le) zero_le
  have u1 : (M false k.1) univ ≠ 0 := Measure.measure_univ_ne_zero.2 (univ_ne _ _ h3)
  have u2 : (M true k.2) univ ≠ 0 := Measure.measure_univ_ne_zero.2 (univ_ne _ _ h4)
  refine ⟨hne _ ?_, hne _ ?_⟩
  · rw [Measure.prod_prod]
    exact mul_ne_zero (model_mass _ _ h3 hε).ne' u2
  · rw [Measure.prod_prod]
    exact mul_ne_zero u1 (model_mass _ _ h4 hε).ne'

theorem full_set (P : Measure DirectedPair) (I : AnnularCut) (hx : ∀ᵐ x ∂P, I.crossing x) :
    ∃ G : Set DirectedPair, MeasurableSet G ∧ (∀ x ∈ G, I.crossing x) ∧ ∀ᵐ x ∂P, x ∈ G := by
  refine ⟨(toMeasurable P {x | ¬ I.crossing x})ᶜ, (measurableSet_toMeasurable _ _).compl, fun x h => ?_, ?_⟩
  · by_contra h0
    exact h (subset_toMeasurable _ _ h0)
  · rw [ae_iff]
    have : {x : DirectedPair | ¬x ∈ (toMeasurable P {x | ¬ I.crossing x})ᶜ}
        = toMeasurable P {x | ¬ I.crossing x} := by
      ext x; simp
    rw [this, measure_toMeasurable]
    exact ae_iff.1 hx

/-- IG.tex 34945-35135: a common event of positive mass reaches some pair of disjoint ribbons. All the
probability of the argument is here; the topology is in `deformation`, `near` and `cross`.
(A countable cover of all crossings by cells alone is FALSE: paths which touch lie in no pair of disjoint ribbons.) -/
theorem reaches (P : Measure DirectedPair) (I : AnnularCut) (M : Bool → Ribbon → Measure Curve)
    (hP : IsProbabilityMeasure P) (hI : I.marked) (hs : I.separated) (hr : ∀ s, IsPreconnected (I.receive s))
    (hx : ∀ᵐ x ∂P, I.crossing x) (hM : matchSupport P I M)
    (f g : Curve → ℝ) (hf : Measurable f) (hg : Measurable g) (hfg : ∀ᵐ x ∂P, f x.1 = g x.2)
    (S : Set ℝ) (hS : MeasurableSet S) (hpos : 0 < P {x | f x.1 ∈ S}) :
    ∃ k : Cell, matchPair I k.1 k.2 ∧ Positive P ({x | f x.1 ∈ S} ∩ cellSet I k) := by
  classical
  obtain ⟨level, hlow, C, hC, hCm, hfit⟩ := deformation I hI hs hr
  obtain ⟨K1, hK1, hK1s⟩ := hM.1
  obtain ⟨κ1, _, hae1, hdis1⟩ := disintegrate P Prod.snd Prod.fst measurable_snd measurable_fst K1 hK1
  obtain ⟨K2, hK2, hK2s⟩ := hM.2.1
  obtain ⟨κ2, _, hae2, hdis2⟩ := disintegrate P Prod.fst Prod.snd measurable_fst measurable_snd K2 hK2
  have hdis2' : P = (P.map Prod.fst) ⊗ₘ κ2 := by
    rw [← hdis2]; exact Measure.map_id.symm
  have R1 : ∀ W : Set DirectedPair, MeasurableSet W → (∀ᵐ x ∂P, x ∈ W) →
      ∀ᵐ Y ∂P.map Prod.snd, ∀ᵐ X ∂κ1 Y, (X, Y) ∈ W := by
    intro W hW h
    have hsw : MeasurableSet (Prod.swap ⁻¹' W : Set (Curve × Curve)) := measurable_swap hW
    have : ∀ᵐ z ∂(P.map Prod.snd) ⊗ₘ κ1, z ∈ Prod.swap ⁻¹' W := by
      rw [← hdis1]
      refine (ae_map_iff (measurable_snd.prodMk measurable_fst).aemeasurable hsw).2 ?_
      filter_upwards [h] with x hx using hx
    exact (Measure.ae_compProd_iff hsw).1 this
  have R2 : ∀ W : Set DirectedPair, MeasurableSet W → (∀ᵐ x ∂P, x ∈ W) →
      ∀ᵐ X ∂P.map Prod.fst, ∀ᵐ Y ∂κ2 X, (X, Y) ∈ W := by
    intro W hW h
    rw [hdis2'] at h
    exact (Measure.ae_compProd_iff hW).1 h
  have s1 : ∀ᵐ Y ∂P.map Prod.snd, ∀ X, I.crossing (X,Y) → supportAt (κ1 Y) X := by
    filter_upwards [hae1, hK1s] with Y h1 h2 X hX
    rw [h1]; exact h2 X hX
  have s2 : ∀ᵐ X ∂P.map Prod.fst, ∀ Y, I.crossing (X,Y) → supportAt (κ2 X) Y := by
    filter_upwards [hae2, hK2s] with X h1 h2 Y hY
    rw [h1]; exact h2 Y hY
  have pick : ∀ (μ : Measure Curve) (A : Curve), supportAt μ A → ∀ ε > 0, ∀ Q : Curve → Prop,
      (∀ᵐ B ∂μ, Q B) → ∃ B, A.fd B < ε ∧ Q B := by
    intro μ A h ε hε Q hQ
    by_contra h0
    push Not at h0
    refine (model_mass μ A h hε).ne' (measure_mono_null (fun B hB => ?_) (ae_iff.1 hQ))
    rw [Metric.mem_ball, dist_comm] at hB
    exact h0 B hB
  have transfer : ∀ (F : DirectedPair → Curve), Measurable F → ∀ Q : Curve → Prop,
      (∀ᵐ A ∂P.map F, Q A) → ∃ H : Set Curve, MeasurableSet H ∧ (∀ A ∈ H, Q A) ∧ ∀ᵐ x ∂P, F x ∈ H := by
    intro F hF Q hQ
    refine ⟨(toMeasurable (P.map F) {A | ¬ Q A})ᶜ, (measurableSet_toMeasurable _ _).compl, fun A h => ?_, ?_⟩
    · by_contra h0
      exact h (subset_toMeasurable _ _ h0)
    · refine ae_of_ae_map hF.aemeasurable (compl_mem_ae_iff.2 ?_)
      rw [measure_toMeasurable]; exact ae_iff.1 hQ
  obtain ⟨G0, hG0, hG0c, hG0ae⟩ := full_set P I hx
  set G : Set DirectedPair := G0 ∩ {x | f x.1 = g x.2} with hGdef
  have hG : MeasurableSet G :=
    hG0.inter (measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd))
  have hGae : ∀ᵐ x ∂P, x ∈ G := by
    filter_upwards [hG0ae, hfg] with x h1 h2 using ⟨h1, h2⟩
  set E : Set DirectedPair := G ∩ {x | f x.1 ∈ S} with hEdef
  have hE : P E ≠ 0 := by
    have : P E = P {x | f x.1 ∈ S} := by
      refine measure_congr ?_
      filter_upwards [hGae] with x h
      exact propext ⟨fun a => a.2, fun a => ⟨h, a⟩⟩
    rw [this]; exact hpos.ne'
  set L : ℕ → Set DirectedPair := fun n => E ∩ {x | level x.1 x.2 = n} with hLdef
  have hex : ∃ n, P (L n) ≠ 0 := by
    by_contra h
    push Not at h
    refine hE (measure_mono_null (fun x hx => ?_) (measure_iUnion_null h))
    exact mem_iUnion.2 ⟨level x.1 x.2, hx, rfl⟩
  have hm : Nat.find hex = 0 := by
    by_contra hm0
    set m := Nat.find hex with hmdef
    have hlt : P (E ∩ {x | level x.1 x.2 < m}) = 0 := by
      have h : ∀ n : Fin m, P (L n) = 0 := fun n => by
        by_contra h
        exact Nat.find_min hex n.2 h
      refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null h)
      exact mem_iUnion.2 ⟨⟨level x.1 x.2, hx.2⟩, hx.1, rfl⟩
    set T := toMeasurable P (E ∩ {x | level x.1 x.2 < m}) with hTdef
    have hT : MeasurableSet T := measurableSet_toMeasurable _ _
    have hTae : ∀ᵐ x ∂P, x ∈ Tᶜ := compl_mem_ae_iff.2 (by rw [measure_toMeasurable]; exact hlt)
    obtain ⟨H, hH, hHQ, hHae⟩ := transfer Prod.fst measurable_fst
      (fun X => (∀ Y, I.crossing (X,Y) → supportAt (κ2 X) Y) ∧ ∀ᵐ Y ∂κ2 X, (X,Y) ∈ G ∧ (X,Y) ∈ Tᶜ)
      (by filter_upwards [s2, R2 G hG hGae, R2 _ hT.compl hTae] with X a b c using ⟨a, b.and c⟩)
    have h3 := ae_of_ae_map measurable_snd.aemeasurable
      (R1 (G ∩ Prod.fst ⁻¹' H) (hG.inter (measurable_fst hH))
        (by filter_upwards [hGae, hHae] with x a b using ⟨a, b⟩))
    have hnull : ∀ᵐ x ∂P, x ∉ L m := by
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable s1, h3] with x h1 h3 hxL
      obtain ⟨⟨hxG, hxS⟩, hlev⟩ := hxL
      have hlev' : level x.1 x.2 = m := hlev
      obtain ⟨X', hX', δ, hδ, hl⟩ := hlow x.1 x.2 (hG0c _ hxG.1) (by rw [hlev']; omega)
      obtain ⟨X'', hd, hG'', hH''⟩ := pick _ _ (h1 X' hX') δ hδ _ h3
      obtain ⟨hQs, hQ⟩ := hHQ X'' hH''
      obtain ⟨Y', hY', η, hη, hl2⟩ := hl X'' hd (hG0c _ hG''.1)
      obtain ⟨Y'', hd2, hgG, hnT⟩ := pick _ _ (hQs Y' hY') η hη _ hQ
      refine hnT (subset_toMeasurable _ _ ⟨⟨hgG, ?_⟩, ?_⟩)
      · have a : f X'' = g x.2 := hG''.2
        have b : f x.1 = g x.2 := hxG.2
        show f X'' ∈ S
        rw [a, ← b]; exact hxS
      · show level X'' Y'' < m
        rw [← hlev']
        exact hl2 Y'' hd2 (hG0c _ hgG.1)
    exact Nat.find_spec hex (measure_eq_zero_iff_ae_notMem.2 hnull)
  have h0 : P (L 0) ≠ 0 := hm ▸ Nat.find_spec hex
  have hcell : ∃ k ∈ C, P (L 0 ∩ {x | lands I k.1 false x.1 ∧ I.crossing (x.1, k.2.model)}) ≠ 0 := by
    by_contra h
    push Not at h
    refine h0 (measure_mono_null (fun x hxL => ?_) ((measure_biUnion_null_iff hC).2 h))
    obtain ⟨k, hk, hkx⟩ := hfit x.1 x.2 (hG0c _ hxL.1.1.1) hxL.2
    exact mem_biUnion hk ⟨hxL, hkx⟩
  obtain ⟨k, hk, hkpos⟩ := hcell
  have hmk := hCm k hk
  obtain ⟨ε, hε, hn1⟩ := near_first I k.1 k.2 hmk
  obtain ⟨δ, hδ, hn2⟩ := near_second I k.1 k.2 hmk
  set T : Set DirectedPair := E ∩ (Metric.ball k.1.model ε ×ˢ Metric.ball k.2.model δ) with hTdef
  have hT : MeasurableSet T :=
    (hG.inter ((hf.comp measurable_fst) hS)).inter
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  refine ⟨k, hmk, T, hT, ?_, pos_iff_ne_zero.2 fun hT0 => hkpos ?_⟩
  · rintro ⟨X, Y⟩ ⟨⟨hxG, hxS⟩, h1, h2⟩
    rw [Metric.mem_ball, dist_comm] at h1 h2
    exact ⟨hxS, hn1 X Y (hG0c _ hxG.1) h1, hn2 X Y (hG0c _ hxG.1) h2⟩
  have hTae : ∀ᵐ x ∂P, x ∈ Tᶜ := compl_mem_ae_iff.2 hT0
  obtain ⟨H, hH, hHQ, hHae⟩ := transfer Prod.snd measurable_snd
    (fun Y => (∀ X, I.crossing (X,Y) → supportAt (κ1 Y) X) ∧ ∀ᵐ X ∂κ1 Y, (X,Y) ∈ G ∧ (X,Y) ∈ Tᶜ)
    (by filter_upwards [s1, R1 G hG hGae, R1 _ hT.compl hTae] with Y a b c using ⟨a, b.and c⟩)
  have h3 := ae_of_ae_map measurable_fst.aemeasurable
    (R2 (G ∩ Prod.snd ⁻¹' H) (hG.inter (measurable_snd hH))
      (by filter_upwards [hGae, hHae] with x a b using ⟨a, b⟩))
  have hnull : ∀ᵐ x ∂P, x ∉ L 0 ∩ {x | lands I k.1 false x.1 ∧ I.crossing (x.1, k.2.model)} := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable s2, h3] with x h2 h3 hxL
    obtain ⟨⟨⟨hxG, hxS⟩, _⟩, hland, hcr⟩ := hxL
    obtain ⟨Y'', hd, hG'', hH''⟩ := pick _ _ (h2 _ hcr) δ hδ _ h3
    obtain ⟨hQs, hQ⟩ := hHQ Y'' hH''
    have hY := hn2 x.1 Y'' (hG0c _ hG''.1) hd
    have hc := cross_second I hI hs k.1 k.2 hmk x.1 Y'' hY (hG0c _ hG''.1)
    obtain ⟨X'', hd2, hgG, hnT⟩ := pick _ _ (hQs _ hc) ε hε _ hQ
    refine hnT ⟨⟨hgG, ?_⟩, ?_, ?_⟩
    · have a : f X'' = g Y'' := hgG.2
      have b : f x.1 = g Y'' := hG''.2
      show f X'' ∈ S
      rw [a, ← b]; exact hxS
    · show X'' ∈ Metric.ball k.1.model ε
      rw [Metric.mem_ball, dist_comm]; exact hd2
    · show Y'' ∈ Metric.ball k.2.model δ
      rw [Metric.mem_ball, dist_comm]; exact hd
  exact measure_eq_zero_iff_ae_notMem.2 hnull

/-- The first ribbon stays, the second one changes. -/
theorem step_first (P : Measure DirectedPair) (I : AnnularCut) (M : Bool → Ribbon → Measure Curve)
    (hP : IsProbabilityMeasure P) (hI : I.marked) (hs : I.separated) (hx : ∀ᵐ x ∂P, I.crossing x)
    (hM : matchSupport P I M) (B C C' : Ribbon) (h : matchPair I B C) (h' : matchPair I B C')
    (hpos : Positive P (cellSet I (B, C))) : Positive P (cellSet I (B, C')) := by
  obtain ⟨ε, hε, hn1⟩ := near_first I B C' h'
  obtain ⟨δ, hδ, hn2⟩ := near_second I B C' h'
  have hT := (marginal_pos P I M hM (B, C) h hpos hε).1
  obtain ⟨K, hK, hKs⟩ := hM.2.1
  obtain ⟨κ, hκ, hae, hdis⟩ := disintegrate P Prod.fst Prod.snd measurable_fst measurable_snd K hK
  have hdis' : P = (P.map Prod.fst) ⊗ₘ κ := by
    rw [← hdis]
    exact Measure.map_id.symm
  obtain ⟨G, hG, hGc, hGae⟩ := full_set P I hx
  have hG2 : ∀ᵐ X ∂P.map Prod.fst, ∀ᵐ Y ∂κ X, (X, Y) ∈ G := by
    rw [hdis'] at hGae
    exact (Measure.ae_compProd_iff hG).1 hGae
  have hmass : ∀ᵐ X ∂P.map Prod.fst, X ∈ Metric.ball B.model ε → 0 < κ X (Metric.ball C'.model δ) := by
    filter_upwards [hG2, hae, hKs] with X h1 h2 h3 hX
    obtain ⟨Y, hY⟩ := h1.exists
    have hXY := hGc _ hY
    have hl : lands I B false X := hn1 X Y hXY (by
      rw [Metric.mem_ball, dist_comm] at hX
      exact hX)
    have hc := cross_first I hI hs B C' h' X Y hl hXY
    rw [h2]
    exact model_mass _ _ (h3 _ hc) hδ
  set H := G ∩ (Metric.ball B.model ε ×ˢ Metric.ball C'.model δ) with hH
  have hHm : MeasurableSet H :=
    hG.inter (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  refine ⟨H, hHm, ?_, ?_⟩
  · rintro ⟨X, Y⟩ ⟨h1, h2, h3⟩
    have hXY := hGc _ h1
    rw [Metric.mem_ball, dist_comm] at h2 h3
    exact ⟨hn1 X Y hXY h2, hn2 X Y hXY h3⟩
  · have h1 : P H = P (Metric.ball B.model ε ×ˢ Metric.ball C'.model δ) := by
      refine measure_congr ?_
      filter_upwards [hGae] with x hxG
      exact propext ⟨fun a => a.2, fun a => ⟨hxG, a⟩⟩
    rw [h1, hdis', Measure.compProd_apply_prod Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet]
    have hA : 0 < (P.map Prod.fst) (Metric.ball B.model ε) := by
      rw [Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet, ← prod_univ]
      exact hT
    rw [setLIntegral_pos_iff (κ.measurable_coe Metric.isOpen_ball.measurableSet)]
    refine hA.trans_le (measure_mono_ae ?_)
    filter_upwards [hmass] with X hX hXb
    exact ⟨(hX hXb).ne', hXb⟩

/-- The second ribbon stays, the first one changes. -/
theorem step_second (P : Measure DirectedPair) (I : AnnularCut) (M : Bool → Ribbon → Measure Curve)
    (hP : IsProbabilityMeasure P) (hI : I.marked) (hs : I.separated) (hx : ∀ᵐ x ∂P, I.crossing x)
    (hM : matchSupport P I M) (B B' C : Ribbon) (h : matchPair I B C) (h' : matchPair I B' C)
    (hpos : Positive P (cellSet I (B, C))) : Positive P (cellSet I (B', C)) := by
  obtain ⟨ε, hε, hn1⟩ := near_first I B' C h'
  obtain ⟨δ, hδ, hn2⟩ := near_second I B' C h'
  have hT := (marginal_pos P I M hM (B, C) h hpos hδ).2
  obtain ⟨K, hK, hKs⟩ := hM.1
  obtain ⟨κ, hκ, hae, hdis⟩ := disintegrate P Prod.snd Prod.fst measurable_snd measurable_fst K hK
  obtain ⟨G, hG, hGc, hGae⟩ := full_set P I hx
  have hsw : MeasurableSet (Prod.swap ⁻¹' G : Set (Curve × Curve)) := measurable_swap hG
  have hG2 : ∀ᵐ Y ∂P.map Prod.snd, ∀ᵐ X ∂κ Y, (X, Y) ∈ G := by
    have : ∀ᵐ z ∂(P.map Prod.snd) ⊗ₘ κ, z ∈ Prod.swap ⁻¹' G := by
      rw [← hdis]
      refine (ae_map_iff (measurable_snd.prodMk measurable_fst).aemeasurable hsw).2 ?_
      filter_upwards [hGae] with x hxG using hxG
    exact (Measure.ae_compProd_iff hsw).1 this
  have hmass : ∀ᵐ Y ∂P.map Prod.snd, Y ∈ Metric.ball C.model δ → 0 < κ Y (Metric.ball B'.model ε) := by
    filter_upwards [hG2, hae, hKs] with Y h1 h2 h3 hY
    obtain ⟨X, hX⟩ := h1.exists
    have hXY := hGc _ hX
    have hl : lands I C true Y := hn2 X Y hXY (by
      rw [Metric.mem_ball, dist_comm] at hY
      exact hY)
    have hc := cross_second I hI hs B' C h' X Y hl hXY
    rw [h2]
    exact model_mass _ _ (h3 _ hc) hε
  set H := G ∩ (Metric.ball B'.model ε ×ˢ Metric.ball C.model δ) with hH
  have hHm : MeasurableSet H :=
    hG.inter (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  refine ⟨H, hHm, ?_, ?_⟩
  · rintro ⟨X, Y⟩ ⟨h1, h2, h3⟩
    have hXY := hGc _ h1
    rw [Metric.mem_ball, dist_comm] at h2 h3
    exact ⟨hn1 X Y hXY h2, hn2 X Y hXY h3⟩
  · have h1 : P H = P (Prod.swap ⁻¹' (Metric.ball C.model δ ×ˢ Metric.ball B'.model ε)) := by
      refine measure_congr ?_
      filter_upwards [hGae] with x hxG
      exact propext ⟨fun a => ⟨a.2.2, a.2.1⟩, fun a => ⟨hxG, a.2, a.1⟩⟩
    have h2 : P (Prod.swap ⁻¹' (Metric.ball C.model δ ×ˢ Metric.ball B'.model ε))
        = ((P.map Prod.snd) ⊗ₘ κ) (Metric.ball C.model δ ×ˢ Metric.ball B'.model ε) := by
      rw [← hdis, Measure.map_apply (measurable_snd.prodMk measurable_fst)
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)]
      rfl
    rw [h1, h2, Measure.compProd_apply_prod Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet]
    have hA : 0 < (P.map Prod.snd) (Metric.ball C.model δ) := by
      rw [Measure.map_apply measurable_snd Metric.isOpen_ball.measurableSet, ← univ_prod]
      exact hT
    rw [setLIntegral_pos_iff (κ.measurable_coe Metric.isOpen_ball.measurableSet)]
    refine hA.trans_le (measure_mono_ae ?_)
    filter_upwards [hmass] with Y hY hYb
    exact ⟨(hY hYb).ne', hYb⟩

theorem constant_on_cell (P : Measure DirectedPair) (M : Bool → Ribbon → Measure Curve) (I : AnnularCut)
    (hM : matchSupport P I M) (f g : Curve → ℝ) (hfg : ∀ᵐ x ∂P, f x.1 = g x.2) (k : Cell)
    (hk : matchPair I k.1 k.2) (hpos : Positive P (cellSet I k)) :
    ∃ c, (∀ᵐ x ∂P.restrict (cellSet I k), f x.1 = c) ∧
      (∀ᵐ a ∂M false k.1, f a = c) ∧ ∀ᵐ b ∂M true k.2, g b = c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hM.2.2 k.1 k.2 hk
  have h : Equivalent (P.restrict (cellSet I k)) ((M false k.1).prod (M true k.2)) := h5 hpos
  have := h1
  have := h2
  have : (ae (M false k.1)).NeBot := ae_neBot.2 (univ_ne _ _ h3)
  have : (ae (M true k.2)).NeBot := ae_neBot.2 (univ_ne _ _ h4)
  have hfg' : ∀ᵐ x ∂(M false k.1).prod (M true k.2), f x.1 = g x.2 := h.2.ae_le (ae_restrict_of_ae hfg)
  have h6 : ∀ᵐ a ∂M false k.1, ∀ᵐ b ∂M true k.2, f a = g b := Measure.ae_ae_of_ae_prod hfg'
  obtain ⟨a0, ha0⟩ := h6.exists
  have hf0 : ∀ᵐ a ∂M false k.1, f a = f a0 := by
    filter_upwards [h6] with a ha
    obtain ⟨b, hb1, hb2⟩ := (ha.and ha0).exists
    exact hb1.trans hb2.symm
  have hg0 : ∀ᵐ b ∂M true k.2, g b = f a0 := by
    filter_upwards [ha0] with b hb using hb.symm
  refine ⟨f a0, ?_, hf0, hg0⟩
  have h7 : ∀ᵐ x ∂(M false k.1).prod (M true k.2), f x.1 = f a0 := Measure.quasiMeasurePreserving_fst.ae hf0
  exact h.1.ae_le h7

theorem second_half (P : Measure DirectedPair) (I : AnnularCut) (M : Bool → Ribbon → Measure Curve)
    (hP : IsProbabilityMeasure P) (hI : I.marked) (hs : I.separated) (hr : ∀ s, IsPreconnected (I.receive s))
    (hx : ∀ᵐ x ∂P, I.crossing x) (hM : matchSupport P I M) :
    (∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
      ∀ B C, matchPair I B C → Positive P {x | lands I B false x.1 ∧ lands I C true x.2} := by
  have hstep : ∀ k k', Step I k k' → Positive P (cellSet I k) → Positive P (cellSet I k') := by
    rintro ⟨B, C⟩ ⟨B', C'⟩ ⟨h, h', e | e⟩ hpos
    · obtain rfl : B = B' := e
      exact step_first P I M hP hI hs hx hM B C C' h h' hpos
    · obtain rfl : C = C' := e
      exact step_second P I M hP hI hs hx hM B B' C h h' hpos
  have hchain : ∀ k k', Relation.ReflTransGen (Step I) k k' → Positive P (cellSet I k) →
      Positive P (cellSet I k') := by
    intro k k' h
    induction h with
    | refl => exact id
    | tail _ h ih => exact fun a => hstep _ _ h (ih a)
  have hall : ∀ k : Cell, matchPair I k.1 k.2 → Positive P (cellSet I k) := by
    intro k hk
    have h0 : 0 < P {x : DirectedPair | (fun _ : Curve => (0 : ℝ)) x.1 ∈ (univ : Set ℝ)} := by simp
    obtain ⟨k0, hk0, W, hW, hsub, h1⟩ := reaches P I M hP hI hs hr hx hM (fun _ => 0) (fun _ => 0)
      measurable_const measurable_const (ae_of_all _ fun _ => rfl) univ .univ h0
    exact hchain k0 k (connected I hI hs hr k0 k hk0 hk) ⟨W, hW, fun x hxW => (hsub hxW).2, h1⟩
  refine ⟨fun F hF => ?_, fun B C h => hall (B, C) h⟩
  obtain ⟨⟨_, f, hf, hfF⟩, ⟨_, g, hg, hgF⟩, _⟩ := hF
  have hfg : ∀ᵐ x ∂P, f x.1 = g x.2 := by
    filter_upwards [hfF, hgF] with x a b
    exact a.trans b.symm
  have hcell : ∀ k : Cell, matchPair I k.1 k.2 → ∃ c, (∀ᵐ x ∂P.restrict (cellSet I k), f x.1 = c) ∧
      (∀ᵐ a ∂M false k.1, f a = c) ∧ ∀ᵐ b ∂M true k.2, g b = c :=
    fun k hk => constant_on_cell P M I hM f g hfg k hk (hall k hk)
  choose! c hc using hcell
  have hadj : ∀ k k', Step I k k' → c k = c k' := by
    rintro ⟨B, C⟩ ⟨B', C'⟩ ⟨h, h', e | e⟩
    · obtain rfl : B = B' := e
      obtain ⟨_, _, h3, _, _⟩ := hM.2.2 B C h
      have : (ae (M false B)).NeBot := ae_neBot.2 (univ_ne _ _ h3)
      obtain ⟨a, u, v⟩ := ((hc (B, C) h).2.1.and (hc (B, C') h').2.1).exists
      exact u.symm.trans v
    · obtain rfl : C = C' := e
      obtain ⟨_, _, _, h4, _⟩ := hM.2.2 B C h
      have : (ae (M true C)).NeBot := ae_neBot.2 (univ_ne _ _ h4)
      obtain ⟨b, u, v⟩ := ((hc (B, C) h).2.2.and (hc (B', C) h').2.2).exists
      exact u.symm.trans v
  have hsame : ∀ k k', Relation.ReflTransGen (Step I) k k' → c k = c k' := by
    intro k k' h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (hadj _ _ h)
  have h0 : 0 < P {x : DirectedPair | f x.1 ∈ (univ : Set ℝ)} := by simp
  obtain ⟨k0, hk0, _⟩ := reaches P I M hP hI hs hr hx hM f g hf hg hfg univ .univ h0
  refine ⟨c k0, ?_⟩
  have key : ∀ᵐ x ∂P, f x.1 = c k0 := by
    rw [ae_iff]
    by_contra hne
    obtain ⟨k, hk, W, hW, hsub, h1⟩ := reaches P I M hP hI hs hr hx hM f g hf hg hfg {c k0}ᶜ
      (measurableSet_singleton _).compl (pos_iff_ne_zero.2 hne)
    have h2 : c k0 = c k := hsame _ _ (connected I hI hs hr k0 k hk0 hk)
    have h3 := (hc k hk).1
    rw [← h2, ae_iff] at h3
    have h4 : P W ≤ (P.restrict (cellSet I k)) W := by
      have := Measure.le_restrict_apply (μ := P) (cellSet I k) W
      rwa [inter_eq_left.2 fun x hxW => (hsub hxW).2] at this
    have h5 : (P.restrict (cellSet I k)) W = 0 :=
      le_antisymm ((measure_mono fun x hxW => (hsub hxW).1).trans h3.le) zero_le
    exact h1.ne' (le_antisymm (h4.trans h5.le) zero_le)
  filter_upwards [key, hfF] with x a b
  exact b.symm.trans a

end IGBlueprint.Lib.N77_4Second
end
end Second
