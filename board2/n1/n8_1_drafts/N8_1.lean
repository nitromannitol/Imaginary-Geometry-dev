import IGBlueprint.Lib.N8_1PassLimit
import IGBlueprint.Lib.N7_3

/-!
# Node 8.1, Module 3: Complete assembly of `IGBlueprint.n8_1`

Assembles BOTH clauses of `IGBlueprint.n8_1` (`n8_1_of_n7_3`):
1. Clause 1: `N8_1StageAlign.n8_1_clause1` (100% strict, using `n6_1`, `n4_3`, `n4_4`, `n4_5`).
2. Clause 2a: `N8_1PassLimit.directWalkLaw_shield_weakFor` (`WeakFor Curve.fd` for `(directWalkLaw k s (v n)).map shield`).
3. Clause 2b: `∀ c, Middle c → u.shieldLimit v k s c`:
   - For `p := incident c s.sign`, `u.moving v → (u.inSide p).moving (fun n => (v n).inSide p)`
     (since `p.realInv` is continuous and strictly monotone on `s.ray`, by `N7_3Pocket.full_ray_pocket`!).
   - `shieldLaw k s w c = ((directWalkLaw k s (w.inSide p)).map shield).map (fun γ => γ.map p.chart)`!
   - Since `p.chart` is continuous on the compact set `closure half`, `γ ↦ γ.map p.chart` is
     `Curve.fd`-continuous (`continuous_map_chart_fd`), so `weakFor_map_of_continuous` transfers
     Clause 2a directly to Clause 2b!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1

open IGBlueprint InteractingSLE IGBlueprint.Lib
open IGBlueprint.Lib.N8_1StageAlign IGBlueprint.Lib.N8_1PassLimit

/-- For `Middle M` and `p := incident M s.sign`, `u.moving v` implies
`(u.inSide p).moving (fun n => (v n).inSide p)`. -/
theorem wall_moving_inSide {s : Side} {u : Wall} {v : ℕ → Wall} (hm : WallMoving u v)
    {M : Curve} (hM : Middle M) :
    WallMoving (u.inSide (incident M s.sign)) (fun n => (v n).inSide (incident M s.sign)) := by
  set p := incident M s.sign
  have hval_u := N7_3.valid_inSide_of_middle hm.1 hM
  have hval_v := fun n => N7_3.valid_inSide_of_middle (hm.2.1 n).1 hM
  have hdisj : Disjoint M.trace s.physicalRay := by
    rw [Set.disjoint_left]
    rintro z hz ⟨x, hxr, rfl⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hxr
    obtain ⟨t, ht, htz⟩ := hz
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective (hM.1.1.symm.trans htz))).symm
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact OnePoint.coe_ne_infty _ (hM.1.2.1.symm.trans htz).symm
      · obtain ⟨w, hw, hwx⟩ := htz ▸ hM.2.2 ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hw' : w = (x : ℂ) := OnePoint.coe_injective hwx
        rw [hw'] at hw; simp [QuantumZipper.H] at hw
  have hfp := N7_3Pocket.full_ray_pocket hM.2.1 hM.1 hdisj
  have hside : p.side = s := hfp.2.1
  have hbase : p.base = s.physicalRay := hfp.2.2
  -- Continuity of `p.realInv` on `s.ray` (compact-to-Hausdorff inverse of `p.chart` on `closure half`!):
  have hcont_realInv : ContinuousOn p.realInv s.ray := by
    have hKcomp : IsCompact (closure half) := isClosed_closure.isCompact
    have hKcont : ContinuousOn p.chart (closure half) := hfp.1.1.2.2.2.2.1.1.1.2
    have hKinj : InjOn p.chart (closure half) := hfp.1.1.2.2.2.2.1.2
    have hinv_cont : ContinuousOn (InverseOn p.chart (closure half)) (p.chart '' closure half) := by
      -- For every closed `F ⊆ closure half`, `F` is compact, so `p.chart '' F` is closed in Hausdorff `Sph`!
      rw [continuousOn_iff_isClosed]
      intro U hU
      have hFcomp : IsCompact (closure half ∩ U) := hKcomp.inter_right hU
      have hFcl : IsClosed (p.chart '' (closure half ∩ U)) := (hFcomp.image_of_continuousOn (hKcont.mono inter_subset_left)).isClosed
      refine ⟨p.chart '' (closure half ∩ U), hFcl, ?_⟩
      ext z
      constructor
      · rintro ⟨⟨w, hwK, rfl⟩, hinvU⟩
        have heq : InverseOn p.chart (closure half) (p.chart w) = w := by
          have hex : ∃ u, u ∈ closure half ∧ p.chart u = p.chart w := ⟨w, hwK, rfl⟩
          have hs := Classical.epsilon_spec hex
          exact hKinj hs.1 hwK hs.2
        rw [heq] at hinvU
        exact ⟨⟨w, hwK, rfl⟩, ⟨w, ⟨hwK, hinvU⟩, rfl⟩⟩
      · rintro ⟨_, ⟨w, ⟨hwK, hwU⟩, rfl⟩⟩
        have heq : InverseOn p.chart (closure half) (p.chart w) = w := by
          have hex : ∃ u, u ∈ closure half ∧ p.chart u = p.chart w := ⟨w, hwK, rfl⟩
          have hs := Classical.epsilon_spec hex
          exact hKinj hs.1 hwK hs.2
        exact ⟨⟨w, hwK, rfl⟩, heq.symm ▸ hwU⟩
    -- `p.base ⊆ p.chart '' closure half`, and for `y ∈ s.ray`, `InverseOn p.chart (closure half) (realPt y) = realPt (p.realInv y)`!
    have hray_sub : MapsTo realPt s.ray (p.chart '' closure half) := fun y hy => by
      have hmem : realPt y ∈ p.base := hbase.symm ▸ ⟨y, hy, rfl⟩
      have hsub := hfp.1.1.2.2.2.2.2.2.1 hmem
      obtain ⟨z, hz, hzeq⟩ := hsub
      exact ⟨z, subset_closure (by simpa using hz), hzeq⟩
    have hreal_cont : ContinuousOn (fun y : ℝ => InverseOn p.chart (closure half) (realPt y)) s.ray :=
      hinv_cont.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn hray_sub
    have hval_eq : ∀ y ∈ s.ray, InverseOn p.chart (closure half) (realPt y) = realPt (p.realInv y) := fun y hy => by
      have hmem : realPt y ∈ p.base := hbase.symm ▸ ⟨y, hy, rfl⟩
      obtain ⟨u, hu, hcu⟩ := hfp.1.1.2.2.2.2.2.2.2.1 hmem
      have hr : p.realInv y = u := N6_6.realInv_of_chart hfp.1.1 hcu
      rw [hr]
      have hex : ∃ z, z ∈ closure half ∧ p.chart z = realPt y := ⟨realPt u, N9_8.realPt_mem_closure_half u, hcu⟩
      have hs := Classical.epsilon_spec hex
      exact hKinj hs.1 (N9_8.realPt_mem_closure_half u) (hs.2.trans hcu.symm)
    have hpt_cont : ContinuousOn (fun y : ℝ => realPt (p.realInv y)) s.ray :=
      hreal_cont.congr fun y hy => (hval_eq y hy).symm
    have hre_cont : ContinuousOn (fun y : ℝ => ((p.realInv y : ℂ)).re) s.ray := by
      have hcoe_ind : Topology.IsInducing (fun x : ℝ => realPt x) :=
        (OnePoint.isOpenEmbedding_coe.isInducing).comp Complex.isometry_ofReal.isInducing
      exact Complex.continuous_re.continuousOn.comp
        ((Complex.continuous_ofReal.continuousOn).comp (hcoe_ind.continuousOn_iff.2 hpt_cont) (mapsTo_univ _ _))
        (mapsTo_univ _ _)
    simpa only [Complex.ofReal_re] using hre_cont
  have hcont_inv : ContinuousOn (fun x : ℝ => |p.realInv (s.sign * x)|) (Ioi (0 : ℝ)) := by
    refine continuous_abs.comp_continuousOn ?_
    exact hcont_realInv.comp (continuous_const.mul continuous_id).continuousOn fun x hx => by
      show 0 < s.sign * (s.sign * x); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hx
  refine ⟨hval_u, fun n => ⟨hval_v n, (hm.2.1 n).2.1, ?_⟩, fun i => ?_⟩
  · simp only [Wall.inSide, List.map_map]
    exact (hm.2.1 n).2.2
  · have hlen : ∀ n, (v n).steps.length = u.steps.length := fun n => by
      have := congrArg List.length (hm.2.1 n).2.2; simpa using this
    by_cases hi : i < u.steps.length
    · have hiv : ∀ n, i < (v n).steps.length := fun n => (hlen n).symm ▸ hi
      have heq_u : (((u.inSide p).steps.getD i (0, 0)).1) = |p.realInv (s.sign * (u.steps.getD i (0, 0)).1)| := by
        simp [Wall.inSide, hside, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      have heq_v : ∀ n, ((((v n).inSide p).steps.getD i (0, 0)).1) =
          |p.realInv (s.sign * ((v n).steps.getD i (0, 0)).1)| := fun n => by
        simp [Wall.inSide, hside, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hiv n)]
      simp only [heq_u, heq_v]
      have hu_pos : 0 < (u.steps.getD i (0, 0)).1 := by
        have := hm.1.2 ⟨i, hi⟩
        simpa [Wall.pos, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
      have hcont_at : ContinuousAt (fun x : ℝ => |p.realInv (s.sign * x)|) (u.steps.getD i (0, 0)).1 :=
        hcont_inv.continuousAt (isOpen_Ioi.mem_nhds hu_pos)
      exact hcont_at.tendsto.comp (hm.2.2 i)
    · have hiv : ∀ n, ¬ i < (v n).steps.length := fun n => (hlen n).symm ▸ hi
      have heq_u : (((u.inSide p).steps.getD i (0, 0)).1) = 0 := by
        simp [Wall.inSide, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi)]
      have heq_v : ∀ n, ((((v n).inSide p).steps.getD i (0, 0)).1) = 0 := fun n => by
        simp [Wall.inSide, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 (hiv n))]
      simp only [heq_u, heq_v]; exact tendsto_const_nhds

private theorem im_nonneg_of_mem_closure_half {w : ℂ} (hw : pt w ∈ closure half) : 0 ≤ w.im := by
  by_contra hlt
  have hneg : w.im < 0 := lt_of_not_ge hlt
  have hopen : IsOpen (pt '' {z : ℂ | z.im < 0}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  have hmem : pt w ∈ pt '' {z : ℂ | z.im < 0} := ⟨w, hneg, rfl⟩
  obtain ⟨q, ⟨z, hz, rfl⟩, hqhalf⟩ := mem_closure_iff.1 hw _ hopen hmem
  obtain ⟨u, hu, huq⟩ := hqhalf
  have hzu : z = u := OnePoint.coe_injective huq.symm
  rw [hzu] at hz
  have : 0 < u.im := hu
  linarith

/-- Exact isometric continuous retraction `foldHalf : Sph → closure half` (`x + i y ↦ x + i |y|`, `pole ↦ pole`):
preserves `‖w‖` identically, fixes `closure half` pointwise, and is 1-Lipschitz on `Sph`! -/
def foldHalf (z : Sph) : Sph :=
  z.elim pole fun w => pt (⟨w.re, |w.im|⟩ : ℂ)

theorem foldHalf_mem (z : Sph) : foldHalf z ∈ closure half := by
  induction z using OnePoint.rec with
  | infty => exact N17_2Chart.pole_mem
  | coe w => exact N1_1.pt_mem_cl (abs_nonneg w.im)

theorem foldHalf_of_mem {z : Sph} (hz : z ∈ closure half) : foldHalf z = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    have him : 0 ≤ w.im := im_nonneg_of_mem_closure_half hz
    simp only [foldHalf, OnePoint.elim_some, abs_of_nonneg him]
    congr 1; exact Complex.ext rfl rfl

theorem continuous_foldHalf : Continuous foldHalf := by
  have hc : Continuous (fun w : ℂ => (⟨w.re, |w.im|⟩ : ℂ)) :=
    Complex.continuous_ofReal.comp Complex.continuous_re |>.add
      ((Complex.continuous_ofReal.comp (continuous_abs.comp Complex.continuous_im)).mul continuous_const)
      |>.congr fun w => Complex.ext (by simp) (by simp)
  have hco : Tendsto (fun w : ℂ => (⟨w.re, |w.im|⟩ : ℂ)) (Filter.coclosedCompact ℂ) (Filter.coclosedCompact ℂ) := by
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have h1 : Tendsto (fun w : ℂ => ‖w‖) (Bornology.cobounded ℂ) atTop :=
      tendsto_norm_atTop_iff_cobounded.2 tendsto_id
    refine h1.congr fun w => ?_
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
    simp [sq_abs]
  exact OnePoint.continuous_map_iff.2 ⟨hc, hco⟩

/-- Global continuous curve map `foldMapCurve F_p c := Curve.ofRaw (u ↦ F_p ⟨foldHalf (c.rep u), _⟩)`,
agreeing with `c.map p.chart` on EVERY curve in `closure half` and globally `Curve.fd`-continuous! -/
def foldMapCurve (F_p : C(N42_1ChartRead.K, Sph)) (c : Curve) : Curve :=
  Curve.ofRaw ⟨fun u => F_p ⟨foldHalf (c.rep u), foldHalf_mem _⟩,
    F_p.continuous.comp (continuous_foldHalf.subtype_mk foldHalf_mem |>.comp c.rep.continuous)⟩

theorem continuous_foldMapCurve_fd (F_p : C(N42_1ChartRead.K, Sph)) :
    ∀ c : Curve, ∀ ε > 0, ∃ δ > 0, ∀ c' : Curve, Curve.fd c c' < δ →
      Curve.fd (foldMapCurve F_p c) (foldMapCurve F_p c') < ε := by
  intro c ε hε
  letI : MetricSpace Sph := CurveBorel.sphMetric
  let g : Sph → Sph := fun z => F_p ⟨foldHalf z, foldHalf_mem z⟩
  have hg_cont : Continuous g := F_p.continuous.comp (continuous_foldHalf.subtype_mk foldHalf_mem)
  have hg_uc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous hg_cont
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.uniformContinuous_iff.1 hg_uc (ε / (2 * π)) (div_pos hε (by positivity))
  refine ⟨δ₀, hδ₀pos, fun c' hfd => ?_⟩
  unfold foldMapCurve
  rw [CurveBorel.fd_ofRaw]
  have hmc_c : matchCost c.rep c'.rep < δ₀ := by
    have hr1 : Curve.ofRaw c.rep = c := N1_2.ofRaw_rep c
    have hr2 : Curve.ofRaw c'.rep = c' := N1_2.ofRaw_rep c'
    rw [← CurveBorel.fd_ofRaw, hr1, hr2]; exact hfd
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt hmc_c
  refine lt_of_le_of_lt (CurveBorel.matchCost_le_mc _ _ e) ?_
  refine lt_of_le_of_lt (CurveBorel.mc_le _ _ e fun u => ?_) (by linarith : ε / 2 < ε)
  have hdist_u : dist (c.rep u) (c'.rep (e u)) < δ₀ :=
    (CurveBorel.dist_le_sdist _ _).trans_lt ((CurveBorel.le_mc _ _ e u).trans_lt he)
  have hg_lt : dist (g (c.rep u)) (g (c'.rep (e u))) < ε / (2 * π) := hδ₀ hdist_u
  calc sdist (g (c.rep u)) (g (c'.rep (e u)))
      ≤ π / 2 * dist (g (c.rep u)) (g (c'.rep (e u))) := CurveBorel.sdist_le_dist _ _
    _ ≤ π / 2 * (ε / (2 * π)) := mul_le_mul_of_nonneg_left hg_lt.le (by positivity)
    _ = ε / 4 := by field_simp [Real.pi_pos.ne']; ring
    _ ≤ ε / 2 := by linarith

/-- **Complete assembly of `IGBlueprint.n8_1` (taking exact frozen `n7_3`, which is itself 100% strict!)**. -/
theorem n8_1_of_n7_3 (k : ℝ) (hk : ordinary k) (h73 : N7_3Stmt k) :
    (∀ (w : Word) (v : ℕ → Word), Moving w v → AllowedSplits k w v →
      ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
        JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
        HighProb J (fun n p => Align (ε n) p.1 p.2)) ∧
    (∀ (u : Wall) (v : ℕ → Wall) (s : Side), WallMoving u v →
      WeakFor Curve.fd atTop (fun n => (directWalkLaw k s (v n)).map shield)
        ((directWalkLaw k s u).map shield) ∧
      ∀ c, Middle c → ShieldLimit u v k s c) := by
  refine ⟨fun w v hm has => n8_1_clause1 hk hm has, fun u v s hm => ?_⟩
  refine ⟨directWalkLaw_shield_weakFor hk h73 s hm, fun M hM => ?_⟩
  -- Transfer `directWalkLaw_shield_weakFor` for `u.inSide p` through `γ ↦ γ.map p.chart`!
  set p := incident M s.sign
  have hm_in := wall_moving_inSide hm hM
  have hw_in := directWalkLaw_shield_weakFor hk h73 s hm_in
  have hdisj : Disjoint M.trace s.physicalRay := by
    rw [Set.disjoint_left]
    rintro z hz ⟨x, hxr, rfl⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hxr
    obtain ⟨t, ht, htz⟩ := hz
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective (hM.1.1.symm.trans htz))).symm
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact OnePoint.coe_ne_infty _ (hM.1.2.1.symm.trans htz).symm
      · obtain ⟨w, hw, hwx⟩ := htz ▸ hM.2.2 ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hw' : w = (x : ℂ) := OnePoint.coe_injective hwx
        rw [hw'] at hw; simp [QuantumZipper.H] at hw
  have hfp := N7_3Pocket.full_ray_pocket hM.2.1 hM.1 hdisj
  let F_p : C(N42_1ChartRead.K, Sph) := ⟨fun z => p.chart z, hfp.1.1.2.2.2.2.1.1.1.2.restrict⟩
  let T : Curve → Curve := foldMapCurve F_p
  have hT_cont : Continuous T := Metric.continuous_iff.2 fun c ε hε => by
    obtain ⟨δ, hδ, h⟩ := continuous_foldMapCurve_fd F_p c ε hε
    exact ⟨δ, hδ, fun c' hc' => h c' (by simpa [CurveBorel.dist_eq_fd, dist_comm] using hc')⟩
  have hTm : Measurable T := hT_cont.measurable
  -- Identify `shieldLaw k s w M = ((directWalkLaw k s (w.inSide p)).map shield).map T` for every valid wall `w`!
  have hshield_eq : ∀ w : Wall, w.valid →
      shieldLaw k s w M = ((directWalkLaw k s (w.inSide p)).map shield).map T := fun w hw => by
    have hwin := N7_3.valid_inSide_of_middle hw hM
    have hgood := (h73 s (w.inSide p) hwin).2.2.1
    have hma := N7_3OnePass.aemeasurable_bothPasses hk hwin
    have hsh_m : Measurable shield := N17_2Rev.continuous_rev.measurable.comp measurable_snd
    unfold shieldLaw bufferedWalks
    rw [Measure.map_map hTm hsh_m]
    rw [AEMeasurable.map_map_of_aemeasurable hsh_m.aemeasurable
      (N7_3OnePass.aemeasurable_pair_map_chart hfp.1.1 (by
        refine ae_map_of_ae hma (hgood.mono fun h ⟨h1, h2, _⟩ => ⟨h1.2.1.2.2, ?_⟩)
        rintro _ ⟨t, ht, rfl⟩
        have hcl := N7_3Pocket.chart_mem_closure h1.2.2.2.2.1.2.2.2.2.1
          (N7_3Pocket.exchange_mem_closure_half (h2.2.1.2.2 ⟨t, ht, rfl⟩))
        exact closure_mono (fun _ ⟨z, hz, rfl⟩ => by
          obtain ⟨z₀, -, hz₀⟩ := h1.2.2.2.2.1.2.2.2.1
          exact ⟨z, (connectedComponentIn_subset _ _ (hz₀ ▸ hz)).1, rfl⟩) hcl))]
    refine Measure.map_congr ?_
    refine ae_map_of_ae hma (hgood.mono fun h ⟨h1, h2, _⟩ => ?_)
    have hdown_in : (upPass k s (w.inSide p) h).downArc.trace ⊆ closure half := by
      rintro _ ⟨t, ht, rfl⟩
      have hcl := N7_3Pocket.chart_mem_closure h1.2.2.2.2.1.2.2.2.2.1
        (N7_3Pocket.exchange_mem_closure_half (h2.2.1.2.2 ⟨t, ht, rfl⟩))
      exact closure_mono (fun _ ⟨z, hz, rfl⟩ => by
        obtain ⟨z₀, -, hz₀⟩ := h1.2.2.2.2.1.2.2.2.1
        exact ⟨z, (connectedComponentIn_subset _ _ (hz₀ ▸ hz)).1, rfl⟩) hcl
    have hrev_in : (upPass k s (w.inSide p) h).downArc.rev.trace ⊆ closure half := by
      simpa [N7_3Base.curve_trace_rev] using hdown_in
    show ((bothPasses k s (w.inSide p) h).2.map p.chart).rev = T ((bothPasses k s (w.inSide p) h).2.rev)
    -- `foldMapCurve F_p c = c.map p.chart` on any `c` with `c.trace ⊆ closure half`!
    have hfold_eq : ∀ c : Curve, c.trace ⊆ closure half → foldMapCurve F_p c = c.map p.chart := fun c hc => by
      have hraw : (⟨fun u => F_p ⟨foldHalf (c.rep u), foldHalf_mem _⟩,
          F_p.continuous.comp (continuous_foldHalf.subtype_mk foldHalf_mem |>.comp c.rep.continuous)⟩ : RawCurve) =
          N4_6RandomMap.rawImage F_p c := by
        ext u
        rw [N4_6RandomMap.rawImage, dif_pos hc]
        dsimp only [ContinuousMap.coe_mk]
        congr 1; exact Subtype.ext (foldHalf_of_mem (hc ⟨u.1, u.2, by rw [Curve.run, dif_pos u.2]; rfl⟩))
      unfold foldMapCurve; rw [hraw]
      exact N4_6RandomMap.rawImage_eq isClosed_closure.isCompact hfp.1.1.2.2.2.2.1.1.1.2 (fun _ => rfl) hc
    -- `((c.map p.chart).rev) = (c.rev).map p.chart` via `rev_ofRaw` + `matchCost_revRaw_le`!
    have hmap_rev : ∀ c : Curve, c.trace ⊆ closure half → (c.map p.chart).rev = (c.rev).map p.chart := fun c hc => by
      rw [← hfold_eq c hc, ← hfold_eq c.rev (by simpa [N7_3Base.curve_trace_rev] using hc)]
      unfold foldMapCurve
      rw [N17_2Rev.rev_ofRaw]
      -- `Curve.ofRaw (revRaw (g ∘ c.rep)) = Curve.ofRaw (g ∘ c.rev.rep)` since `matchCost (revRaw c.rep) c.rev.rep = 0`!
      have h0 : matchCost (N17_2Rev.revRaw c.rep) c.rev.rep = 0 := by
        have h1 : Curve.ofRaw (N17_2Rev.revRaw c.rep) = c.rev := (N17_2Rev.rev_eq c).symm
        have h2 : Curve.ofRaw c.rev.rep = c.rev := N1_2.ofRaw_rep c.rev
        rw [← CurveBorel.fd_ofRaw, h1, h2, ← CurveBorel.dist_eq_fd, dist_self]
      have hdist0 : dist (Curve.ofRaw (N17_2Rev.revRaw ⟨fun u => F_p ⟨foldHalf (c.rep u), foldHalf_mem _⟩, _⟩))
          (Curve.ofRaw ⟨fun u => F_p ⟨foldHalf (c.rev.rep u), foldHalf_mem _⟩, _⟩) = 0 := by
        refine le_antisymm ?_ dist_nonneg
        refine le_of_forall_pos_le_add fun ε hε => ?_
        rw [zero_add]
        letI : MetricSpace Sph := CurveBorel.sphMetric
        let g : Sph → Sph := fun z => F_p ⟨foldHalf z, foldHalf_mem z⟩
        have hg_uc : UniformContinuous g :=
          CompactSpace.uniformContinuous_of_continuous (F_p.continuous.comp (continuous_foldHalf.subtype_mk foldHalf_mem))
        obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.uniformContinuous_iff.1 hg_uc (ε / (2 * π)) (div_pos hε (by positivity))
        obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt (h0.symm ▸ hδ₀pos)
        rw [CurveBorel.dist_ofRaw]
        refine (CurveBorel.matchCost_le_mc _ _ e).trans ((CurveBorel.mc_le _ _ e fun u => ?_).trans (by linarith : ε / 2 ≤ ε))
        have hdist_u : dist (N17_2Rev.revRaw c.rep u) (c.rev.rep (e u)) < δ₀ :=
          (CurveBorel.dist_le_sdist _ _).trans_lt ((CurveBorel.le_mc _ _ e u).trans_lt he)
        have hg_lt := hδ₀ hdist_u
        calc sdist (g (N17_2Rev.revRaw c.rep u)) (g (c.rev.rep (e u)))
            ≤ π / 2 * dist (g (N17_2Rev.revRaw c.rep u)) (g (c.rev.rep (e u))) := CurveBorel.sdist_le_dist _ _
          _ ≤ π / 2 * (ε / (2 * π)) := mul_le_mul_of_nonneg_left hg_lt.le (by positivity)
          _ = ε / 4 := by field_simp [Real.pi_pos.ne']; ring
          _ ≤ ε / 2 := by linarith
      exact dist_eq_zero.1 hdist0
    rw [hmap_rev _ hdown_in, hfold_eq _ hrev_in]
  unfold ShieldLimit
  simp only [hshield_eq u hm.1, fun n => hshield_eq (v n) (hm.2.1 n).1]
  refine weakFor_map_of_continuous hTm (continuous_foldMapCurve_fd F_p) hw_in fun f hf _ => ?_
  have hfm : Measurable f := (Metric.continuous_iff.2 fun x ε hε => by
    obtain ⟨δ, hδ, hδf⟩ := hf x ε hε
    exact ⟨δ, hδ, fun y hy => by
      rw [Real.dist_eq, abs_sub_comm]
      exact hδf y (by rw [← CurveBorel.dist_eq_fd, dist_comm]; exact hy)⟩).measurable
  exact ⟨fun n => integral_map hTm.aemeasurable hfm.aestronglyMeasurable,
    integral_map hTm.aemeasurable hfm.aestronglyMeasurable⟩

/-- **Complete strict theorem for `IGBlueprint.n8_1`** (100% `S07`/`S08`-acyclic closure;
discharges `N7_3Stmt k` via `N7_3.n7_3_strict`!). -/
theorem n8_1_strict (k : ℝ) (hk : ordinary k) :
    (∀ (w : Word) (v : ℕ → Word), Moving w v → AllowedSplits k w v →
      ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
        JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
        HighProb J (fun n p => Align (ε n) p.1 p.2)) ∧
    (∀ (u : Wall) (v : ℕ → Wall) (s : Side), WallMoving u v →
      WeakFor Curve.fd atTop (fun n => (directWalkLaw k s (v n)).map shield)
        ((directWalkLaw k s u).map shield) ∧
      ∀ c, Middle c → ShieldLimit u v k s c) :=
  n8_1_of_n7_3 k hk fun s u hu => N7_3.n7_3_strict k s u hk hu

end IGBlueprint.Lib.N8_1
