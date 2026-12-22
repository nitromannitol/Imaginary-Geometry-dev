import IGBlueprint.Lib.N27_1_RadialSlit
import IGBlueprint.Lib.ArcSurvive
import IGBlueprint.Lib.N20_1J
import IGBlueprint.Lib.N21_1
import IGBlueprint.Lib.N29_1V

/-! Node 27.3, slit piece: along a stretch of ray which is simple and stays in the exterior of
its past, the separator stays strictly inside `(0, 2π)`.  At the start of the stretch both
boundary arcs beside the driver contain points which survive to the end of the stretch, so the
coherence of an admissible ray keeps both arcs nonempty. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_3

variable {b : PlaneRay} {T d q : ℝ}

theorem cis_turn (x : ℝ) : cis (x + 2 * π) = cis x := by
  rw [← cis_mul_cis, (N21_1.cis_eq_one_iff (2 * π)).2 ⟨1, by simp⟩, mul_one]

theorem cis_inj_turn {a a' : ℝ} (e : cis a = cis a') (h : a ∈ Ioo 0 (2 * π))
    (h' : a' ∈ Ioo 0 (2 * π)) : a = a' := by
  have e1 : cis (a - a') = 1 := by
    have h0 : cis 0 = 1 := by simp [cis]
    rw [sub_eq_add_neg, ← cis_mul_cis, e, cis_mul_cis, add_neg_cancel, h0]
  obtain ⟨n, hn⟩ := (N21_1.cis_eq_one_iff _).1 e1
  have hπ := Real.pi_pos
  have h1 : (-1 : ℝ) < n := by
    by_contra hc
    push Not at hc
    nlinarith [h.1, h'.2]
  have h2 : (n : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [h.2, h'.1]
  have h1' : -1 < n := by exact_mod_cast h1
  have h2' : n < 1 := by exact_mod_cast h2
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero, mul_zero] at hn
  linarith

/-- The inward picture of a simple stretch is a radial slit. -/
theorem slit_picture (h : b.admissibleTo T) (hdq : d < q) (hqT : q ≤ T)
    (hinj : InjOn b.η (Icc d q)) (hext : ∀ t ∈ Ioc d q, b.η t ∈ b.exterior d) :
    let γ := (b.inward d).tip
    let S := (q-d).toNNReal
    ContinuousOn γ (Icc 0 S) ∧ InjOn γ (Icc 0 S) ∧
    γ 0 = cis (b.w d) ∧ MapsTo γ (Ioc 0 S) D ∧
    ∀ u ∈ Icc 0 S, (b.inward d).dom u = D \ γ '' Icc 0 u := by
  intro γ S
  have hdT : d ≤ T := hdq.le.trans hqT
  have hgeo := h.1
  obtain ⟨-, hAtTip, htipc, hstep⟩ := hgeo.2.2.2 d hdT
  have hS : (S : ℝ) = q - d := Real.coe_toNNReal _ (by linarith)
  have hmem : ∀ t : ℝ≥0, t ≤ S → d + (t : ℝ) ≤ q := by
    intro t ht
    have : (t : ℝ) ≤ S := NNReal.coe_le_coe.2 ht
    linarith
  have hmemT : ∀ t : ℝ≥0, t ≤ S → d + (t : ℝ) ≤ T :=
    fun t ht => (hmem t ht).trans hqT
  have hgc : ContinuousOn γ (Icc 0 S) := htipc.mono fun t ht => hmemT t ht.2
  have hgi : InjOn γ (Icc 0 S) := by
    intro t ht t' ht' e
    have h1 := (hstep t (hmemT t ht.2)).2.1
    have h2 := (hstep t' (hmemT t' ht'.2)).2.1
    have e' : (b.inward d).tip t = (b.inward d).tip t' := e
    rw [e', h2] at h1
    have h3 := hinj ⟨le_add_of_nonneg_right t'.2, hmem t' ht'.2⟩
      ⟨le_add_of_nonneg_right t.2, hmem t ht.2⟩ (OnePoint.coe_injective h1)
    exact NNReal.coe_injective (add_left_cancel h3).symm
  have hcisD : ∀ x : ℝ, cis x ∈ closure D := by
    intro x
    rw [show D = ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    exact (norm_cis x).le
  have h0 : γ 0 = cis (b.w d) := by
    have hg0 := (hstep 0 (by simpa using hdT)).1
    have hW : (b.inward d).W 0 = b.w d := by simp [PlaneRay.inward]
    change radialInv (b.inward d).W 0 (cis ((b.inward d).W 0)) = cis (b.w d)
    rw [IGBlueprint.Lib.N20_2.radialInv_time_zero hg0 (hcisD _), hW]
  have h0n : ‖γ 0‖ = 1 := by rw [h0]; exact norm_cis _
  have hlt : ∀ t : ℝ≥0, 0 < t → t ≤ S → ‖γ t‖ < 1 := by
    intro t ht0 ht
    obtain ⟨hg, himg, -⟩ := hstep t (hmemT t ht)
    obtain ⟨hcont, -, hbij, -⟩ := hg
    have hcl : γ t ∈ closure D := by
      have h1 := hcont.image_closure (mem_image_of_mem _ (hcisD ((b.inward d).W t)))
      exact closure_minimal (hbij.mapsTo.image_subset.trans
        (IGBlueprint.Lib.N20_1.radialDomain_subset.trans subset_closure)) isClosed_closure h1
    rw [show D = ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero,
      mem_closedBall_zero_iff] at hcl
    refine lt_of_le_of_ne hcl fun e => ?_
    have hfr := IGBlueprint.Lib.ArcNonconstancy.mapsTo_frontier hAtTip.1.1
      (show pt (γ t) ∈ unitCircle from ⟨γ t, by simpa [circle] using e, rfl⟩)
    have himg' : b.inv d (pt (γ t)) = pt (b.η (d + t)) := himg
    rw [himg'] at hfr
    have hin : pt (b.η (d + t)) ∈ b.domain d :=
      hext (d + t) ⟨lt_add_of_pos_right _ (NNReal.coe_pos.2 ht0), hmem t ht⟩
    have hopen : IsOpen (b.domain d) := hAtTip.1.1.1.2.1.1
    exact hfr.2 (by change _ ∈ interior (b.domain d); rw [hopen.interior_eq]; exact hin)
  refine ⟨hgc, hgi, h0, fun t ht => ?_, fun u hu => ?_⟩
  · rw [show D = ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff]
    exact hlt t ht.1 ht.2
  have hsubS : Icc 0 u ⊆ Icc 0 S := Icc_subset_Icc_right hu.2
  have huT := hmemT u hu.2
  obtain ⟨-, -, hbij, -, -, hcomp⟩ := (hstep u huT).1
  have hW : ContinuousOn (fun r : ℝ => (b.inward d).W r.toNNReal) (Icc 0 (u : ℝ)) := by
    have hU : ContinuousOn b.U (Iic T) := hgeo.2.1
    have h1 : ContinuousOn (fun r : ℝ => b.U (d + (r.toNNReal : ℝ))) (Icc 0 (u : ℝ)) := by
      refine hU.comp (by fun_prop) fun r hr => ?_
      have : r.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 hr.2
      exact hmemT _ (this.trans hu.2)
    exact continuousOn_const.sub (h1.sub continuousOn_const)
  have h0U : (0 : ℂ) ∈ radialDomain (b.inward d).W u := by
    have := hbij.mapsTo (show (0 : ℂ) ∈ D from mem_ball_self one_pos)
    rwa [IGBlueprint.Lib.radialInv_zero hW] at this
  have h0F : (0 : ℂ) ∈ D \ γ '' Icc 0 u := by
    have h1 := h0U
    rw [hcomp] at h1
    exact connectedComponentIn_nonempty_iff.1 ⟨0, h1⟩
  have hpre : IsPreconnected (D \ γ '' Icc 0 u) := by
    have hD : D = ball (0 : ℂ) 1 := rfl
    rcases eq_or_lt_of_le hu.1 with h00 | hupos
    · have : D \ γ '' Icc 0 u = D := by
        rw [← h00, Icc_self, image_singleton]
        refine sdiff_singleton_eq_self fun hm => ?_
        rw [hD, mem_ball_zero_iff, h0n] at hm
        exact lt_irrefl _ hm
      rw [this, hD]
      exact (convex_ball _ _).isPreconnected
    have hur : (0 : ℝ) < u := NNReal.coe_pos.2 hupos
    let w : ℝ → ℂ := fun x => γ (x * u).toNNReal
    have hwm : ∀ x ∈ Icc (0 : ℝ) 1, (x * u).toNNReal ∈ Icc 0 u := by
      intro x hx
      refine ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 ?_⟩
      exact mul_le_of_le_one_left hur.le hx.2
    have hwc : ContinuousOn w (Icc 0 1) :=
      (hgc.mono hsubS).comp (by fun_prop) hwm
    have hwi : InjOn w (Icc 0 1) := by
      intro x hx y hy e
      have h1 := hgi (hsubS (hwm x hx)) (hsubS (hwm y hy)) e
      have h2 := congrArg (fun z : ℝ≥0 => (z : ℝ)) h1
      rw [Real.coe_toNNReal _ (mul_nonneg hx.1 hur.le),
        Real.coe_toNNReal _ (mul_nonneg hy.1 hur.le)] at h2
      exact mul_right_cancel₀ hur.ne' h2
    have himw : w '' Icc 0 1 = γ '' Icc 0 u := by
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact mem_image_of_mem _ (hwm x hx)
      · rintro _ ⟨t, ht, rfl⟩
        have ht' : (t : ℝ) ≤ u := NNReal.coe_le_coe.2 ht.2
        refine ⟨t / u, ⟨div_nonneg t.2 hur.le, (div_le_one hur).2 ht'⟩, ?_⟩
        change γ ((t:ℝ) / u * u).toNNReal = γ t
        rw [div_mul_cancel₀ _ hur.ne', Real.toNNReal_coe]
    have hKc : IsCompact (γ '' Icc 0 u) := isCompact_Icc.image_of_continuousOn (hgc.mono hsubS)
    have hcompl : IsConnected (γ '' Icc 0 u)ᶜ := by
      rw [← himw]
      exact InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc zero_lt_one hwc hwi
    have hAB : IsPreconnected (γ '' Icc 0 u ∩ sphere (0 : ℂ) 1) := by
      refine (subsingleton_singleton (a := γ 0)).anti ?_ |>.isPreconnected
      rintro z ⟨⟨t, ht, rfl⟩, hz⟩
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]; rfl
      · rw [mem_sphere_zero_iff_norm] at hz
        exact absurd hz (hlt t h (ht.2.trans hu.2)).ne
    refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    have hsph : ∀ z ∈ ball (0 : ℂ) 1, z ∉ sphere (0 : ℂ) 1 := by
      intro z hz hz'
      rw [mem_ball_zero_iff] at hz
      rw [mem_sphere_zero_iff_norm] at hz'
      exact hz.ne hz'
    rw [hD] at hx hy ⊢
    have hxn : x ∉ γ '' Icc 0 u ∪ sphere (0 : ℂ) 1 := fun h => h.elim hx.2 (hsph x hx.1)
    have hyn : y ∉ γ '' Icc 0 u ∪ sphere (0 : ℂ) 1 := fun h => h.elim hy.2 (hsph y hy.1)
    have h1 : y ∈ connectedComponentIn (γ '' Icc 0 u)ᶜ x := by
      rw [hcompl.isPreconnected.connectedComponentIn hx.2]
      exact hy.2
    have h2 : y ∈ connectedComponentIn (sphere (0 : ℂ) 1)ᶜ x :=
      (convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn hx.1 hsph hy.1
    have h3 := QuantumZipper.CA.Topo.janiszewski hKc (isCompact_sphere _ _) hAB hxn hyn h1 h2
    set C := connectedComponentIn (γ '' Icc 0 u ∪ sphere (0 : ℂ) 1)ᶜ x
    have hxC : x ∈ C := mem_connectedComponentIn hxn
    have hCsub : C ⊆ (γ '' Icc 0 u ∪ sphere (0 : ℂ) 1)ᶜ := connectedComponentIn_subset _ _
    have hCball : C ⊆ ball (0 : ℂ) 1 := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball
        (isClosed_closedBall (x := (0 : ℂ)) (ε := 1)).isOpen_compl
        (disjoint_compl_right.mono_left ball_subset_closedBall) (fun z hz => ?_) ⟨x, hxC, hx.1⟩
      rcases lt_trichotomy ‖z‖ 1 with h | h | h
      · exact Or.inl (mem_ball_zero_iff.2 h)
      · exact absurd (Or.inr (mem_sphere_zero_iff_norm.2 h)) (hCsub hz)
      · exact Or.inr fun h' => (mem_closedBall_zero_iff.1 h').not_gt h
    exact ⟨C, fun z hz => ⟨hCball hz, fun h => hCsub hz (Or.inl h)⟩, hxC, h3,
      isPreconnected_connectedComponentIn⟩
  change radialDomain (b.inward d).W u = D \ γ '' Icc 0 u
  rw [hcomp]
  exact hpre.connectedComponentIn h0F


/-- The separator is strictly inside `(0, 2π)` at the end of a simple stretch which stays in
the exterior of its past, if it is so at the start. -/
theorem force_interior (h : b.admissibleTo T) (hdq : d < q) (hqT : q ≤ T)
    (hinj : InjOn b.η (Icc d q)) (hext : ∀ t ∈ Ioc d q, b.η t ∈ b.exterior d)
    (hX : b.X d ∈ Ioo 0 fullTurn) : b.X q ∈ Ioo 0 fullTurn := by
  obtain ⟨hgc, hgi, h0, hinD, hdom⟩ := slit_picture h hdq hqT hinj hext
  set γ := (b.inward d).tip with hγ
  set S := (q-d).toNNReal with hSdef
  set W := (b.inward d).W with hWdef
  have hS : (S : ℝ) = q - d := Real.coe_toNNReal _ (by linarith)
  have hS0 : 0 < S := Real.toNNReal_pos.2 (by linarith)
  have hdT : d ≤ T := hdq.le.trans hqT
  have hgeo := h.1
  obtain ⟨-, -, -, hstep⟩ := hgeo.2.2.2 d hdT
  have hST : d + (S : ℝ) ≤ T := by rw [hS]; linarith
  obtain ⟨hcont, hdiff, hbij, -⟩ := (hstep S hST).1
  have hWc : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (S : ℝ)) := by
    have hU : ContinuousOn b.U (Iic T) := hgeo.2.1
    have h1 : ContinuousOn (fun r : ℝ => b.U (d + (r.toNNReal : ℝ))) (Icc 0 (S : ℝ)) := by
      refine hU.comp (by fun_prop) fun r hr => ?_
      have : r.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 hr.2
      exact (add_le_add_right (NNReal.coe_le_coe.2 this) d).trans hST
    exact continuousOn_const.sub (h1.sub continuousOn_const)
  have hdomS : radialDomain W S = D \ γ '' Icc 0 S := hdom S ⟨zero_le, le_rfl⟩
  have hbij' : BijOn (radialInv W S) D (D \ γ '' Icc 0 S) := hdomS ▸ hbij
  set f := radialInv W S with hf
  have hD : D = ball (0 : ℂ) 1 := rfl
  have hclD : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have hKc : IsCompact (γ '' Icc 0 S) := isCompact_Icc.image_of_continuousOn hgc
  have hfS : f (cis (W S)) = γ S := rfl
  have hγS : γ S ∈ D := hinD ⟨hS0, le_rfl⟩
  -- every circle point other than the start is the image of a circle point
  have key : ∀ a ∈ Ioo 0 (2 * π), ∃ θ0 y : ℝ, b.oldPoint d q a y ∧ y ∈ Ioo 0 fullTurn ∧
      θ0 = a := by
    intro a ha
    set p := cis (W 0 + a) with hp
    have hpn : ‖p‖ = 1 := norm_cis _
    have hpD : p ∉ D := by
      rw [hD, mem_ball_zero_iff, hpn]
      exact lt_irrefl _
    have h00 : γ 0 = cis (W 0) := by
      have hW0 : W 0 = b.w d := by simp [hWdef, PlaneRay.inward]
      rw [h0, hW0]
    have hp0 : p ≠ γ 0 := by
      rw [h00]
      intro e
      have e' : cis a = 1 := by
        rw [hp, ← cis_mul_cis] at e
        have hne : cis (W 0) ≠ 0 := fun h => by
          have := norm_cis (W 0)
          rw [h, norm_zero] at this
          exact zero_ne_one this
        exact mul_left_cancel₀ hne (e.trans (mul_one _).symm)
      obtain ⟨n, hn⟩ := (N21_1.cis_eq_one_iff a).1 e'
      have hπ := Real.pi_pos
      have h1 : (0 : ℝ) < n := by
        by_contra hc
        push Not at hc
        nlinarith [ha.1]
      have h2 : (n : ℝ) < 1 := by
        by_contra hc
        push Not at hc
        nlinarith [ha.2]
      have h1' : 0 < n := by exact_mod_cast h1
      have h2' : n < 1 := by exact_mod_cast h2
      omega
    have hpK : p ∉ γ '' Icc 0 S := by
      rintro ⟨t, ht, e⟩
      rcases eq_or_lt_of_le ht.1 with h | h
      · exact hp0 (by rw [← e, ← h])
      · exact hpD (e ▸ hinD ⟨h, ht.2⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl p hpK
    have hpcl : p ∈ closure (D \ γ '' Icc 0 S) := by
      rw [Metric.mem_closure_iff]
      intro η hη
      have hpc : p ∈ closure D := by
        rw [hclD, mem_closedBall_zero_iff, hpn]
      obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hpc (min η ε) (lt_min hη hε)
      refine ⟨z, ⟨hz, hball ?_⟩, hd.trans_le (min_le_left _ _)⟩
      rw [mem_ball, dist_comm]
      exact hd.trans_le (min_le_right _ _)
    have hcomp : IsCompact (f '' closure D) := by
      refine IsCompact.image_of_continuousOn ?_ hcont
      rw [hclD]
      exact isCompact_closedBall _ _
    obtain ⟨ζ, hζ, hfζ⟩ : p ∈ f '' closure D := by
      refine closure_minimal ?_ hcomp.isClosed hpcl
      rw [← hbij'.image_eq]
      exact image_mono subset_closure
    have hζn : ‖ζ‖ = 1 := by
      rw [hclD, mem_closedBall_zero_iff] at hζ
      refine le_antisymm hζ (not_lt.1 fun hlt => hpD ?_)
      exact hfζ ▸ (hbij'.mapsTo (show ζ ∈ D by rwa [hD, mem_ball_zero_iff])).1
    have hζS : ζ ≠ cis (W S) := by
      intro e
      exact hpD (by rw [← hfζ, e, hfS]; exact hγS)
    -- circle points near `ζ` are mapped to the circle
    have hnear : ∃ δ > 0, δ ≤ 1 ∧ ∀ z : ℂ, ‖z‖ = 1 → dist z ζ < δ → ‖f z‖ = 1 := by
      have hc : ContinuousWithinAt f (closure D) ζ := hcont ζ hζ
      obtain ⟨δ1, hδ1, hδ⟩ := Metric.continuousWithinAt_iff.1 hc (ε/2) (half_pos hε)
      refine ⟨min δ1 1, lt_min hδ1 one_pos, min_le_right _ _, fun z hz hzd => ?_⟩
      have hzc : z ∈ closure D := by rw [hclD, mem_closedBall_zero_iff, hz]
      have hfz : f z ∈ closure D := by
        have h1 := hcont.image_closure (mem_image_of_mem _ hzc)
        exact closure_minimal (hbij'.mapsTo.image_subset.trans
          (sdiff_subset.trans subset_closure)) isClosed_closure h1
      rw [hclD, mem_closedBall_zero_iff] at hfz
      refine le_antisymm hfz (not_lt.1 fun hlt => ?_)
      have hfzD : f z ∈ D := by rwa [hD, mem_ball_zero_iff]
      have hfzK : f z ∉ γ '' Icc 0 S := by
        refine hball ?_
        rw [mem_ball]
        calc dist (f z) p = dist (f z) (f ζ) := by rw [hfζ]
          _ < ε/2 := hδ hzc (hzd.trans_le (min_le_left _ _))
          _ < ε := half_lt_self hε
      obtain ⟨z0, hz0, he⟩ := hbij'.surjOn ⟨hfzD, hfzK⟩
      have hzD : z ∉ D := by
        rw [hD, mem_ball_zero_iff, hz]
        exact lt_irrefl _
      have hz0z : z0 ≠ z := fun e => hzD (e ▸ hz0)
      set r := dist z0 z / 2 with hr
      have hr0 : 0 < r := by
        have := dist_pos.2 hz0z
        positivity
      set V := ball z0 r ∩ D with hV
      have hVo : IsOpen V := isOpen_ball.inter isOpen_ball
      have hz0V : z0 ∈ V := ⟨mem_ball_self hr0, hz0⟩
      have hopen : IsOpen (f '' V) := by
        have han : AnalyticOnNhd ℂ f D := hdiff.analyticOnNhd isOpen_ball
        have hVD : V ⊆ D := inter_subset_right
        rcases han.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨c, hc'⟩ | ho
        · have h0m : (0 : ℂ) ∈ D := mem_ball_self one_pos
          have h1m : ((1/2 : ℝ) : ℂ) ∈ D := by
            rw [hD, mem_ball_zero_iff, Complex.norm_real]
            norm_num
          have := hbij'.injOn h0m h1m ((hc' 0 h0m).trans (hc' _ h1m).symm)
          exact absurd (Complex.ofReal_eq_zero.1 this.symm) (by norm_num)
        · exact ho V hVD hVo
      have hfzV : f z ∈ f '' V := he ▸ mem_image_of_mem f hz0V
      obtain ⟨η, hη, hηV⟩ := Metric.isOpen_iff.1 hopen _ hfzV
      have hcz : ContinuousWithinAt f (closure D) z := hcont z hzc
      obtain ⟨η', hη', hη'f⟩ := Metric.continuousWithinAt_iff.1 hcz η hη
      have hzcl : z ∈ closure D := hzc
      obtain ⟨z1, hz1, hd1⟩ := Metric.mem_closure_iff.1 hzcl (min η' r) (lt_min hη' hr0)
      have h1 : f z1 ∈ f '' V := by
        refine hηV ?_
        rw [mem_ball]
        refine hη'f (subset_closure hz1) ?_
        rw [dist_comm]
        exact hd1.trans_le (min_le_left _ _)
      obtain ⟨z2, hz2, he2⟩ := h1
      have h12 : z2 = z1 := hbij'.injOn hz2.2 hz1 he2
      have h3 : dist z2 z0 < r := hz2.1
      rw [h12, dist_comm] at h3
      have h4 : dist z z1 < r := hd1.trans_le (min_le_right _ _)
      rw [dist_comm] at h4
      have h5 := dist_triangle z0 z1 z
      have h6 : dist z0 z = r + r := by rw [hr]; ring
      linarith
    -- the angle of `ζ` below the final driver
    obtain ⟨x, hx, hxζ⟩ : ∃ x ∈ Ioo (W S - 2 * π) (W S), cis x = ζ := by
      set c := ζ * cis (-(W S)) with hc
      have hcn : ‖c‖ = 1 := by rw [hc, norm_mul, hζn, norm_cis, one_mul]
      have hcis : cis c.arg = c := by
        have := Complex.norm_mul_exp_arg_mul_I c
        rw [hcn, Complex.ofReal_one, one_mul] at this
        exact this
      have hζc : cis (W S + c.arg) = ζ := by
        rw [← cis_mul_cis, hcis, hc, mul_left_comm, cis_mul_cis, add_neg_cancel]
        rw [show cis 0 = 1 by simp [cis], mul_one]
      have ha0 : c.arg ≠ 0 := by
        intro e
        refine hζS ?_
        rw [← hζc, e, add_zero]
      have hπ := Real.pi_pos
      have h1 := Complex.neg_pi_lt_arg c
      have h2 := Complex.arg_le_pi c
      rcases lt_or_gt_of_ne ha0 with h | h
      · exact ⟨W S + c.arg, ⟨by linarith, by linarith⟩, hζc⟩
      · refine ⟨W S + c.arg - 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
        rw [← hζc]
        rw [show W S + c.arg - 2 * π = (W S + c.arg - 2 * π + 2 * π) - 2 * π by ring,
          show W S + c.arg - 2 * π + 2 * π = W S + c.arg by ring,
          ← cis_turn (W S + c.arg - 2 * π), sub_add_cancel]
    obtain ⟨δ, hδ, -, hδf⟩ := hnear
    -- separation and survival
    set w : ℝ → ℝ := fun u => W u.toNNReal with hw
    have hwW : (fun u : ℝ≥0 => w (0 + (u : ℝ))) = W := by
      funext u
      simp [hw]
    have hTS : ((S : ℝ) - 0).toNNReal = S := by rw [sub_zero, Real.toNNReal_coe]
    have hwS : w (S : ℝ) = W S := by simp [hw]
    have hw0 : w 0 = W 0 := by simp [hw]
    have hSr : (0 : ℝ) < S := NNReal.coe_pos.2 hS0
    have harc : ∀ x' : ℝ, x' - (x - δ/2) ∈ Ioo 0 δ → dist (cis x') ζ < δ := by
      intro x' hx'
      rw [← hxζ]
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (N29_1.norm_cis_sub_cis_le _ _) ?_
      rw [abs_lt]
      exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    have hsep := arc_separated w (fun _ => x - δ/2) 0 S hSr hWc .right δ hδ
    rw [hwW, hTS] at hsep
    have hF : ContinuousOn f (D ∪ cis '' {x' | Side.right.sign * (x' - (x - δ/2)) ∈ Ioo 0 δ}) := by
      refine hcont.mono (union_subset subset_closure ?_)
      rintro _ ⟨x', -, rfl⟩
      rw [hclD, mem_closedBall_zero_iff, norm_cis]
    have hM : MapsTo f (cis '' {x' | Side.right.sign * (x' - (x - δ/2)) ∈ Ioo 0 δ}) circle := by
      rintro _ ⟨x', hx', rfl⟩
      have hx'' : x' - (x - δ/2) ∈ Ioo 0 δ := by
        simpa [Side.sign] using hx'
      have := hδf (cis x') (norm_cis _) (harc x' hx'')
      simpa [circle] using this
    have hxin : Side.right.sign * (x - (x - δ/2)) ∈ Ioo 0 δ := by
      simp only [Side.sign, one_mul]
      exact ⟨by linarith, by linarith⟩
    rw [hwS] at hsep
    obtain ⟨κ, hκ, N, hN, hsep'⟩ := hsep hF hM x hxin hx
    obtain ⟨θ, hθS, hθI, hθd⟩ := arc_survives_of_sep w 0 S hSr hWc x (hwS ▸ hx) hκ hN
      (by rw [hTS, hwW]; exact hsep')
    set ψ : ℝ → ℝ := fun r => θ r + 2 * π with hψ
    have hψd : ∀ r ∈ Icc 0 (S : ℝ),
        HasDerivWithinAt ψ (Real.cot ((ψ r - W r.toNNReal) / 2)) (Icc 0 (S : ℝ)) r := by
      intro r hr
      refine ((hθd r hr).add_const (2 * π)).congr_deriv ?_
      have e : (ψ r - W r.toNNReal) / 2 = -((w r - θ r) / 2) + π := by
        simp only [hψ, hw]
        ring
      rw [e, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_add_pi,
        Real.sin_add_pi, neg_div_neg_eq, Real.cos_neg, Real.sin_neg, div_neg]
    have hψI : ∀ r ∈ Icc 0 (S : ℝ), ψ r - W r.toNNReal ∈ Ioo 0 (2 * π) := by
      intro r hr
      have := hθI r hr
      simp only [hψ, hw] at this ⊢
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    obtain ⟨α, hα, hαπ, hgap⟩ : ∃ α > 0, α < π ∧
        ∀ r ∈ Icc 0 (S : ℝ), ψ r - W r.toNNReal ∈ Icc α (2 * π - α) := by
      have hgc' : ContinuousOn (fun r => ψ r - W r.toNNReal) (Icc 0 (S : ℝ)) :=
        (HasDerivWithinAt.continuousOn hψd).sub hWc
      have hne : (Icc 0 (S : ℝ)).Nonempty := nonempty_Icc.2 hSr.le
      obtain ⟨r1, hr1, h1⟩ := isCompact_Icc.exists_isMinOn hne hgc'
      obtain ⟨r2, hr2, h2⟩ := isCompact_Icc.exists_isMaxOn hne hgc'
      set m := min (ψ r1 - W r1.toNNReal) (2 * π - (ψ r2 - W r2.toNNReal)) with hm
      have hm0 : 0 < m := lt_min (hψI r1 hr1).1 (by linarith [(hψI r2 hr2).2])
      have hπ := Real.pi_pos
      refine ⟨min m (π/2), lt_min hm0 (by linarith), lt_of_le_of_lt (min_le_right _ _)
        (by linarith), fun r hr => ⟨?_, ?_⟩⟩
      · exact (min_le_left _ _).trans ((min_le_left _ _).trans (h1 hr))
      · have h3 : ψ r - W r.toNNReal ≤ ψ r2 - W r2.toNNReal := h2 hr
        have h4 : min m (π/2) ≤ 2 * π - (ψ r2 - W r2.toNNReal) :=
          (min_le_left _ _).trans (min_le_right _ _)
        linarith
    have hinv := (IGBlueprint.Lib.N20_1J.inv_circle hWc hψd hα hαπ hgap).2
    have h1 : cis (ψ S) = ζ := by
      rw [← hxζ, hψ]
      simp only [hθS]
      exact cis_turn _
    rw [h1, ← hf, hfζ] at hinv
    have h0I : (0 : ℝ) ∈ Icc 0 (S : ℝ) := ⟨le_rfl, hSr.le⟩
    have hSI : (S : ℝ) ∈ Icc 0 (S : ℝ) := ⟨hSr.le, le_rfl⟩
    have hθ0 : ψ 0 - W 0 = a := by
      have e : cis (ψ 0 - W 0) = cis a := by
        have hne : cis (W 0) ≠ 0 := fun h => by
          have := norm_cis (W 0)
          rw [h, norm_zero] at this
          exact zero_ne_one this
        refine mul_left_cancel₀ hne ?_
        rw [cis_mul_cis, cis_mul_cis, add_sub_cancel]
        exact hinv.symm
      have hπ := Real.pi_pos
      have h2 := hψI 0 h0I
      rw [Real.toNNReal_zero] at h2
      exact cis_inj_turn e h2 ha
    have hqd : d + (S : ℝ) = q := by rw [hS]; ring
    refine ⟨a, ψ S - W S, ?_, ?_, rfl⟩
    · refine ⟨fun u => ψ (u - d) - b.w d - b.U d, ?_, ?_, fun u hu => ?_⟩
      · have hW0 : W 0 = b.w d := by simp [hWdef, PlaneRay.inward]
        simp only [sub_self]
        rw [← hθ0, hW0]
        ring
      · have hqS : q - d = (S : ℝ) := by rw [hS]
        have hWS : W S = b.w d - (b.U q - b.U d) := by
          simp only [hWdef, PlaneRay.inward]
          rw [hqd]
        simp only [hqS]
        rw [hWS]
        ring
      · have hud : u - d ∈ Icc 0 (S : ℝ) := by
          rw [hS]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hWu : W (u - d).toNNReal = b.w d - (b.U u - b.U d) := by
          simp only [hWdef, PlaneRay.inward]
          rw [Real.coe_toNNReal _ hud.1, add_sub_cancel]
        have e : ψ (u - d) - b.w d - b.U d + b.U u = ψ (u - d) - W (u - d).toNNReal := by
          rw [hWu]
          ring
        refine ⟨e ▸ hψI _ hud, ?_⟩
        rw [e]
        have hsh : HasDerivWithinAt (fun u : ℝ => u - d) 1 (Icc d q) u :=
          (hasDerivWithinAt_id u _).sub_const d
        have hmaps : MapsTo (fun u : ℝ => u - d) (Icc d q) (Icc 0 (S : ℝ)) := by
          intro v hv
          rw [hS]
          exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
        have hc := (hψd _ hud).comp u hsh hmaps
        rw [mul_one] at hc
        exact (hc.sub_const (b.w d)).sub_const (b.U d)
    · have h2 := hψI _ hSI
      rw [Real.toNNReal_coe] at h2
      exact h2
  have hcoh := h.2
  have hXd : b.cut d ∈ Ioo 0 fullTurn := by
    have h1 := hX.1
    have h2 := hX.2
    exact ⟨by unfold PlaneRay.cut; linarith, by unfold PlaneRay.cut; linarith⟩
  have hXq : b.X q ∈ Icc 0 fullTurn := (hgeo.2.2.2 q hqT).1
  have hft : fullTurn = 2 * π := rfl
  refine ⟨lt_of_le_of_ne hXq.1 fun e => ?_, lt_of_le_of_ne hXq.2 fun e => ?_⟩
  · obtain ⟨_, y, hold, hy, rfl⟩ := key ((b.cut d + 2 * π)/2)
      ⟨by linarith [hXd.1, Real.pi_pos], by linarith [hXd.2, hft]⟩
    have h1 := (hcoh d q hdq hqT _ y hold).2 (by linarith [hXd.2, hft])
    unfold PlaneRay.cut at h1
    rw [← e, sub_zero] at h1
    exact lt_asymm h1 hy.2
  · obtain ⟨_, y, hold, hy, rfl⟩ := key (b.cut d / 2)
      ⟨half_pos hXd.1, by linarith [hXd.1, hXd.2, hft]⟩
    have h1 := (hcoh d q hdq hqT _ y hold).1 (half_lt_self hXd.1)
    unfold PlaneRay.cut at h1
    rw [e, sub_self] at h1
    exact lt_asymm h1 hy.1

end IGBlueprint.Lib.N27_3
