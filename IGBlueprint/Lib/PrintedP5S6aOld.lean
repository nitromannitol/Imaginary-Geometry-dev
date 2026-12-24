import IGBlueprint.Lib.N24_3FinHull
import IGBlueprint.Lib.N29_1OldImage
import IGBlueprint.Lib.N29_1ShortOldArc

/-!
The force point of a canonical plane ray which is only given up to a finite time. A circle point of the
time-`T` chart whose image was not reached after time `s` is an old point since time `s`; old points are
mapped into the trace at time `s`, and therefore so is the force point.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric ODE Complex
open scoped NNReal Real

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N20_2

/-- Short old arcs for an arbitrary continuous driver. -/
theorem short_arc {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∃ τ > 0, ∀ (U : ℝ → ℝ) (s t u₀ : ℝ), ContinuousOn U (Icc s t) →
      s < t → u₀ ∈ Icc s t → t-s ≤ τ →
      (∀ u ∈ Icc s t, |U u-U u₀| ≤ ε/4) →
      ∀ x ∈ Icc ε (fullTurn-ε), ∃ g : ℝ → ℝ, g u₀+U u₀ = x ∧
        ∀ u ∈ Icc s t, |g u+U u-x| ≤ ε/2 ∧
          g u+U u ∈ Ioo 0 fullTurn ∧
          HasDerivWithinAt g (Real.cot ((g u+U u)/2)) (Icc s t) u := by
  let A := Icc (ε/2) (fullTurn-ε/2)
  have hA : A.Nonempty := ⟨π,by unfold A fullTurn; constructor <;> linarith⟩
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn hA
    (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn
  let k := Real.sin (a/2)
  have hk : 0 < k := by
    have ha' : ε/2 ≤ a ∧ a ≤ fullTurn-ε/2 := ha
    unfold fullTurn at ha'
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ha'.1]) (by linarith [ha'.2])
  refine ⟨k*ε/4,by positivity,fun U s t u₀ hUc hst h₀ hτ hU x hx => ?_⟩
  let w := fun u : ℝ => -U u
  let z := x-U u₀-fullTurn
  have hW : ContinuousOn w (Icc s t) := hUc.neg
  have hL : 0 ≤ (1/k : ℝ) := by positivity
  have hPL : IsPicardLindelof (clampF w k) (⟨u₀,h₀⟩ : Icc s t) z
      ⟨1/k*(t-s),mul_nonneg hL (sub_nonneg.mpr hst.le)⟩ 0 ⟨1/k,hL⟩
      (Real.toNNReal (1/k+1/(k*k))) :=
    { lipschitzOnWith := fun u _ => (clampF_lipschitz w hk u).lipschitzOnWith
      continuousOn := fun _ _ => clampF_continuousOn hW hk _
      norm_le := fun u _ θ _ => by rw [Real.norm_eq_abs]; exact clampF_abs_le w hk u θ
      mul_max_le := by
        show 1/k*max (t-u₀) (u₀-s) ≤ 1/k*(t-s)-0
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith [h₀.1]) (by linarith [h₀.2])) hL }
  obtain ⟨θ,hθ0,hθball,hθd⟩ := pl_exists_mem hPL (mem_closedBall_self (by norm_num))
  let g := fun u => θ u+fullTurn
  refine ⟨g,by dsimp [g]; rw [hθ0]; dsimp [z]; ring,fun u hu => ?_⟩
  have hsmall : |θ u-z| ≤ ε/4 := by
    have h := mem_closedBall.1 (hθball u)
    rw [Real.dist_eq] at h
    refine h.trans ?_
    calc (1/k)*(t-s) ≤ (1/k)*(k*ε/4) := mul_le_mul_of_nonneg_left hτ hL
    _ = ε/4 := by field_simp
  have hgaps : |g u+U u-x| ≤ ε/2 := by
    rw [show g u+U u-x = (θ u-z)+(U u-U u₀) by dsimp [g,z]; ring]
    exact (abs_add_le _ _).trans (by linarith [hsmall,hU u hu])
  have hband : g u+U u ∈ A := by
    have h := abs_le.1 hgaps
    exact ⟨by linarith [hx.1,h.1],by linarith [hx.2,h.2]⟩
  have hk' := hmin hband
  have heq : (w u-θ u)/2 = π-(g u+U u)/2 := by dsimp [w,g,fullTurn]; ring
  have hs : k ≤ Real.sin ((w u-θ u)/2) := by rw [heq,Real.sin_pi_sub]; exact hk'
  have hd := (hθd u hu).congr_deriv (clampF_eq (w := w) hs)
  rw [heq,Real.cot_eq_cos_div_sin,Real.cos_pi_sub,Real.sin_pi_sub,neg_div,neg_neg] at hd
  refine ⟨hgaps,⟨by linarith [hband.1],by linarith [hband.2]⟩,?_⟩
  simpa only [Real.cot_eq_cos_div_sin] using hd.add_const fullTurn

private theorem norm_cis1 (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem cis_fracTurn (x : ℝ) : cis x = cis (fracTurn x) := by
  have h := Complex.norm_mul_exp_arg_mul_I (cis x)
  rw [norm_cis1,Complex.ofReal_one,one_mul] at h
  exact h.symm

/-- The old point in the disk picture of the ray at time `s`, for a ray given up to time `T`. -/
theorem old_angle {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) {s t x y : ℝ} (hst : s < t) (ht : t ≤ T)
    (hold : e.oldPoint s t x y) :
    ∃ θ : ℝ → ℝ, ColHyp (e.inward s).W θ (t-s).toNNReal ∧
      cis (θ 0) = cis (x-e.U s) ∧ cis (θ ((t-s).toNNReal : ℝ)) = cis (y-e.U t) := by
  set T' := (t-s).toNNReal with hT'
  set W := (e.inward s).W with hWdef
  obtain ⟨g,hgs,hgt,hg'⟩ := hold
  let c := e.U s - fracTurn (e.U s)
  let θ := fun u : ℝ => g (s+u)+c
  have hT : (T' : ℝ) = t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hst' : s+(T' : ℝ) = t := by rw [hT]; ring
  have hmaps : MapsTo (fun u : ℝ => s+u) (Icc 0 (T' : ℝ)) (Icc s t) :=
    fun u hu => ⟨by linarith [hu.1],by linarith [hu.2,hT]⟩
  have hWeq (u : ℝ) (hu : 0 ≤ u) : W u.toNNReal = c-e.U (s+u) := by
    change -fracTurn (e.U s)-(e.U (s+(u.toNNReal : ℝ))-e.U s) = _
    rw [Real.coe_toNNReal _ hu]
    dsimp [c]
    ring
  have hUc : ContinuousOn e.U (Icc s t) := hg.2.1.mono (fun u hu => hu.2.trans ht)
  have hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T' : ℝ)) :=
    (continuousOn_const.sub (hUc.comp (continuous_const.add continuous_id).continuousOn hmaps)).congr
      (fun u hu => hWeq u hu.1)
  have hθ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T') : HasDerivWithinAt θ
      (-Real.cot ((W u.toNNReal-θ u)/2)) (Icc 0 T') u := by
    have hd := ((hg' _ (hmaps hu)).2.scomp u ((hasDerivAt_id u).const_add s).hasDerivWithinAt hmaps).add_const c
    rw [hWeq u hu.1]
    have harg : (c-e.U (s+u)-θ u)/2 = -((g (s+u)+e.U (s+u))/2) := by dsimp [θ]; ring
    rw [harg,Real.cot_eq_cos_div_sin,Real.cos_neg,Real.sin_neg,div_neg,neg_neg]
    simpa [θ,Real.cot_eq_cos_div_sin] using hd
  have hθn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T') : 0 < Real.sin ((θ u-W u.toNNReal)/2) := by
    rw [hWeq u hu.1]
    have harg : (θ u-(c-e.U (s+u)))/2 = (g (s+u)+e.U (s+u))/2 := by dsimp [θ]; ring
    rw [harg]
    have hh := (hg' _ (hmaps hu)).1
    unfold fullTurn at hh
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hh.1]) (by linarith [hh.2])
  have hcs (a : ℝ) : cis (a+c) = cis a := by
    have h3 : cis (fracTurn (e.U s)) ≠ 0 := Complex.exp_ne_zero _
    have h4 : cis c = 1 := by
      have h5 : cis c * cis (fracTurn (e.U s)) = 1 * cis (fracTurn (e.U s)) := by
        rw [one_mul,← N21_2.cis_add,← cis_fracTurn]
        congr 1; dsimp [c]; ring
      exact mul_right_cancel₀ h3 h5
    rw [N21_2.cis_add,h4,mul_one]
  have hgs' : g s = x-e.U s := by linarith
  have hgt' : g t = y-e.U t := by linarith
  have hθ0 : θ 0 = x-e.U s+c := by dsimp [θ]; rw [add_zero,hgs']
  have hθT : θ T' = y-e.U t+c := by dsimp [θ]; rw [hst',hgt']
  refine ⟨θ,⟨T'.coe_nonneg,hW,hθ,hθn⟩,?_,?_⟩
  · rw [hθ0,hcs]
  · rw [hθT,hcs]

/-- The inward map of the ray between the times `s` and `t`. -/
def hin (e : PlaneRay) (s t : ℝ) : ℂ → ℂ := radialInv (e.inward s).W (t-s).toNNReal

section
variable {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T)
include hg

theorem hin_disk {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) : diskGenerated (e.inward s).W (t-s).toNNReal := by
  have h : s+((t-s).toNNReal : ℝ) ≤ T := by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)]; linarith
  exact ((hg.2.2.2 s (hst.trans ht)).2.2.2 _ h).1

theorem hin_step {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) {z : ℂ} (hz : z ∈ closure D) :
    e.inv t (pt z) = e.inv s (pt (hin e s t z)) := by
  have hc : ((t-s).toNNReal : ℝ) = t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst)
  have h : s+((t-s).toNNReal : ℝ) ≤ T := by rw [hc]; linarith
  have := ((hg.2.2.2 s (hst.trans ht)).2.2.2 _ h).2.2 z hz
  rwa [hc,show s+(t-s) = t by ring] at this

theorem hin_maps {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) : MapsTo (hin e s t) D D := by
  intro z hz
  have h := hin_disk hg hst ht
  have h1 := h.2.2.1.mapsTo hz
  rw [h.2.2.2.2.2] at h1
  exact (connectedComponentIn_subset _ _ h1).1

theorem hin_cont {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) : ContinuousOn (hin e s t) (closure D) :=
  (hin_disk hg hst ht).1

theorem hin_closure {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) : MapsTo (hin e s t) (closure D) (closure D) :=
  (hin_maps hg hst ht).closure_of_continuousOn (hin_cont hg hst ht)

theorem hin_F {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) {z : ℂ} (hz : ‖z‖ ≤ 1) (h0 : z ≠ 0) :
    hin e s t z ≠ 0 ∧ F (e.trace t) z = F (e.trace s) (hin e s t z) := by
  have hzc : z ∈ closure D := by rw [closure_D]; simpa using hz
  have h1 := hin_step hg hst ht hzc
  rw [← mapOf_trace hg ht,← mapOf_trace hg (hst.trans ht),(hull_trace hg ht).mapOf_eq hz h0] at h1
  have hn : ‖hin e s t z‖ ≤ 1 := by
    have := hin_closure hg hst ht hzc
    rw [closure_D] at this; simpa using this
  have h2 : hin e s t z ≠ 0 := by
    intro h
    have h3 : mapOf (e.trace s) (pt 0) = pole := by
      rw [mapOf_trace hg (hst.trans ht)]
      exact (hg.2.2.2 s (hst.trans ht)).2.1.1.2.1
    rw [h,h3] at h1
    exact OnePoint.coe_ne_infty _ h1
  refine ⟨h2,?_⟩
  rw [(hull_trace hg (hst.trans ht)).mapOf_eq hn h2] at h1
  exact OnePoint.coe_injective h1

/-- A circle point whose image was not reached between the two times stays on the circle. -/
theorem hin_circle {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) {a : ℂ} (ha : ‖a‖ = 1)
    (hfar : F (e.trace t) a ∉ e.η '' Icc s t) : ‖hin e s t a‖ = 1 := by
  have ha0 : a ≠ 0 := fun h => by rw [h,norm_zero] at ha; exact zero_ne_one ha
  have haD : a ∈ closure D := by rw [closure_D]; simp [ha]
  have hd := hin_disk hg hst ht
  have haD' : a ∉ D := by simp [D,ha]
  set h := hin e s t with hh
  have hle : ‖h a‖ ≤ 1 := by
    have := hin_closure hg hst ht haD
    rw [closure_D] at this; simpa [hh] using this
  rcases hle.lt_or_eq with hlt | heq
  swap
  · exact heq
  exfalso
  set U := radialDomain (e.inward s).W (t-s).toNNReal with hU
  have hbij : BijOn h D U := hd.2.2.1
  have hcont : ContinuousOn h (closure D) := hd.1
  have hUcl : h a ∈ closure U := by
    have h1 : h '' D = U := hbij.image_eq
    rw [← h1]
    exact (hcont a haD).mono subset_closure |>.mem_closure_image haD
  have hnot : h a ∉ U := by
    rintro hm
    obtain ⟨w,hw,hwa⟩ := hbij.surjOn hm
    have hne : w ≠ a := fun hwa' => haD' (hwa' ▸ hw)
    have hr : 0 < min (1-‖w‖) (dist w a/2) := by
      have : ‖w‖ < 1 := by simpa [D,mem_ball_zero_iff] using hw
      exact lt_min (by linarith) (by have := dist_pos.2 hne; linarith)
    set r := min (1-‖w‖) (dist w a/2) with hrd
    have hsub : ball w r ⊆ D := by
      intro z hz
      rw [mem_ball,dist_eq_norm] at hz
      have h1 : ‖z‖ ≤ ‖z-w‖+‖w‖ := by
        calc ‖z‖ = ‖(z-w)+w‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      have h2 : r ≤ 1-‖w‖ := min_le_left _ _
      simp only [D,mem_ball_zero_iff]
      linarith
    have hopen : IsOpen (h '' ball w r) := by
      have han : AnalyticOnNhd ℂ h (ball w r) :=
        (hd.2.1.mono hsub).analyticOnNhd isOpen_ball
      rcases han.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨c,hc⟩ | ho
      · exfalso
        have h1 : w ∈ ball w r := mem_ball_self hr
        have h2 : w+(r/2 : ℝ) ∈ ball w r := by
          rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,
            abs_of_pos (half_pos hr)]
          linarith
        have h3 := hbij.injOn (hsub h1) (hsub h2) ((hc _ h1).trans (hc _ h2).symm)
        have h4 : ((r/2 : ℝ) : ℂ) = 0 := by
          exact (add_eq_left.1 h3.symm)
        rw [Complex.ofReal_eq_zero] at h4
        linarith
      · exact ho _ Subset.rfl isOpen_ball
    have hmem : h a ∈ h '' ball w r := ⟨w,mem_ball_self hr,hwa⟩
    have h1 : ∀ᶠ z in 𝓝[D] a, h z ∈ h '' ball w r :=
      ((hcont a haD).mono subset_closure).eventually (hopen.mem_nhds hmem)
    have h2 : ∀ᶠ z in 𝓝[D] a, z ∈ ball a (dist w a/2) :=
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by have := dist_pos.2 hne; linarith))
    have : (𝓝[D] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 haD
    obtain ⟨z,⟨⟨z',hz',he⟩,hza⟩,hzD⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have := hbij.injOn (hsub hz') hzD he
    subst this
    rw [mem_ball,dist_eq_norm] at hz'
    rw [mem_ball] at hza
    have h3 := dist_triangle w z' a
    rw [dist_comm w z',dist_eq_norm z' w] at h3
    have h4 : r ≤ dist w a/2 := min_le_right _ _
    linarith
  have hhaD : h a ∈ D := by simpa [D,mem_ball_zero_iff] using hlt
  set tip := (e.inward s).tip with htip
  set t' := (t-s).toNNReal with ht'
  have ht'c : (t' : ℝ) = t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst)
  have hUeq : U = connectedComponentIn (D \ tip '' Icc 0 t') 0 := hd.2.2.2.2.2
  have htipc : IsClosed (tip '' Icc 0 t') := by
    refine (isCompact_Icc.image_of_continuousOn ?_).isClosed
    refine (hg.2.2.2 s (hst.trans ht)).2.2.1.mono ?_
    intro u hu
    have : (u : ℝ) ≤ (t' : ℝ) := by exact_mod_cast hu.2
    show s+(u : ℝ) ≤ T
    linarith
  have hin' : h a ∈ tip '' Icc 0 t' := by
    by_contra hc
    have ho : IsOpen (D \ tip '' Icc 0 t') := isOpen_ball.sdiff htipc
    have hm : h a ∈ D \ tip '' Icc 0 t' := ⟨hhaD,hc⟩
    have hco : IsOpen (connectedComponentIn (D \ tip '' Icc 0 t') (h a)) := ho.connectedComponentIn
    obtain ⟨z,hz1,hz2⟩ := mem_closure_iff.1 hUcl _ hco (mem_connectedComponentIn hm)
    rw [hUeq] at hz2
    have h1 := connectedComponentIn_eq hz1
    have h2 := connectedComponentIn_eq hz2
    apply hnot
    rw [hUeq,h2,← h1]
    exact mem_connectedComponentIn hm
  obtain ⟨ρ,hρ,hρa⟩ := hin'
  have hρc : (ρ : ℝ) ≤ t-s := by rw [← ht'c]; exact_mod_cast hρ.2
  have h1 := ((hg.2.2.2 s (hst.trans ht)).2.2.2 ρ (by linarith)).2.1
  change e.inv s (pt (tip ρ)) = _ at h1
  rw [hρa] at h1
  have h2 := hin_step hg hst ht haD
  rw [← hh,h1,← mapOf_trace hg ht,(hull_trace hg ht).mapOf_eq ha.le ha0] at h2
  exact hfar ⟨s+ρ,⟨by linarith [ρ.coe_nonneg],by linarith⟩,(OnePoint.coe_injective h2).symm⟩

theorem hin_comp {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) (ht : t ≤ T) {a : ℂ} (ha : ‖a‖ = 1) :
    hin e r t a = hin e r s (hin e s t a) := by
  have hsT := hst.trans ht
  have hrt := hrs.trans hst
  set S : Set ℂ := D \ {0} with hS
  have haS : a ∈ closure S := by
    have : (𝓝[D \ {0}] a).NeBot := by
      have h1 : a ∈ closure D := by rw [closure_D]; simp [ha]
      have : (𝓝[D] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1
      have h0 : a ≠ 0 := fun h => by rw [h,norm_zero] at ha; exact zero_ne_one ha
      have h2 : 𝓝[D \ {0}] a = 𝓝[D] a := by
        rw [sdiff_eq,nhdsWithin_inter_of_mem']
        exact mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h0)
      rwa [h2]
    exact mem_closure_iff_nhdsWithin_neBot.2 this
  have heq : EqOn (hin e r t) (hin e r s ∘ hin e s t) S := by
    rintro z ⟨hz,hz0⟩
    have hz1 : ‖z‖ < 1 := by simpa [D,mem_ball_zero_iff] using hz
    have hz0' : z ≠ 0 := hz0
    obtain ⟨n1,e1⟩ := hin_F hg hrt ht hz1.le hz0'
    obtain ⟨n2,e2⟩ := hin_F hg hst ht hz1.le hz0'
    have m2 := hin_maps hg hst ht hz
    have m2' : ‖hin e s t z‖ < 1 := by simpa [D,mem_ball_zero_iff] using m2
    obtain ⟨n3,e3⟩ := hin_F hg hrs hsT m2'.le n2
    have m1 := hin_maps hg hrt ht hz
    have m3 := hin_maps hg hrs hsT m2
    refine (hull_trace hg (hrs.trans hsT)).F_inj ?_ ?_ (e1.symm.trans (e2.trans e3))
    · exact mem_punc.2 ⟨by simpa [D,mem_ball_zero_iff] using m1,n1⟩
    · exact mem_punc.2 ⟨by simpa [D,mem_ball_zero_iff] using m3,n3⟩
  have hsub : S ⊆ closure D := sdiff_subset.trans subset_closure
  have haD : a ∈ closure D := by rw [closure_D]; simp [ha]
  have h1 : ContinuousWithinAt (hin e r t) S a := (hin_cont hg hrt ht a haD).mono hsub
  have h2 : ContinuousWithinAt (hin e r s ∘ hin e s t) S a :=
    ((hin_cont hg hrs hsT).comp (hin_cont hg hst ht) (hin_closure hg hst ht) a haD).mono hsub
  have : (𝓝[S] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 haS
  exact tendsto_nhds_unique_of_eventuallyEq h1 h2 (eventuallyEq_nhdsWithin_of_eqOn heq)

/-- The two boundary facts about an old point. -/
theorem old_bank {s t x y : ℝ} (hst : s < t) (ht : t ≤ T) (hold : e.oldPoint s t x y) :
    hin e s t (cis (y-e.U t)) = cis (x-e.U s) ∧
      Tendsto (radialMap (e.inward s).W (t-s).toNNReal) (𝓝[D] (cis (x-e.U s))) (𝓝 (cis (y-e.U t))) := by
  obtain ⟨θ,hC,h0,h1⟩ := old_angle hg hst ht hold
  have hf := forward_old_arc hC
  have hb := boundary_log_limits hC.hW hC.hv (fun u hu => (hC.hs u hu).ne')
  rw [h0,h1] at hf
  rw [h0,h1] at hb
  refine ⟨?_,hf.2⟩
  have hv : cis (y-e.U t) ∈ closure D := by rw [closure_D]; simp [norm_cis1]
  have : (𝓝[D] (cis (y-e.U t))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  exact tendsto_nhds_unique ((hin_cont hg hst.le ht _ hv).mono subset_closure) hb.2.2

/-- Old points are mapped into the trace at the earlier time. -/
theorem old_mem_trace {s t x y : ℝ} (hst : s < t) (ht : t ≤ T) (hold : e.oldPoint s t x y) :
    F (e.trace t) (cis (y-e.U t)) ∈ e.trace s := by
  have h := (old_bank hg hst ht hold).1
  have h1 : ‖cis (y-e.U t)‖ = 1 := norm_cis1 _
  have h0 : cis (y-e.U t) ≠ 0 := fun h => by rw [h,norm_zero] at h1; exact zero_ne_one h1
  rw [(hin_F hg hst.le ht h1.le h0).2,h]
  exact (hull_trace hg (hst.le.trans ht)).F_circle (norm_cis1 _)

end

/-- A circle point other than the driver has an angle in `(0, 2π)` relative to it. -/
theorem exists_rel {a : ℂ} {u : ℝ} (ha : ‖a‖ = 1) (hu : a ≠ cis (-u)) :
    ∃ x ∈ Ioo 0 fullTurn, cis (x-u) = a := by
  set x := toIcoMod Real.two_pi_pos 0 (a.arg+u) with hx
  have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 (a.arg+u)
  rw [← hx,zero_add] at h1
  have h2 : cis (x-u) = a := by
    have h3 := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (a.arg+u)
    rw [← hx] at h3
    set k := toIcoDiv Real.two_pi_pos 0 (a.arg+u)
    rw [zsmul_eq_mul] at h3
    have h4 : x-u = a.arg+2*π*((-k : ℤ) : ℝ) := by push_cast; linarith
    have h5 := Complex.norm_mul_exp_arg_mul_I a
    rw [ha,Complex.ofReal_one,one_mul] at h5
    rw [h4,N21_2.cis_add,N21_2.cis_int,mul_one]
    exact h5
  refine ⟨x,⟨lt_of_le_of_ne h1.1 fun h => hu ?_,h1.2⟩,h2⟩
  rw [← h2,← h,zero_sub]

theorem rel_inj {x x' u : ℝ} (hx : x ∈ Ioo 0 fullTurn) (hx' : x' ∈ Ioo 0 fullTurn)
    (h : cis (x-u) = cis (x'-u)) : x = x' := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : x-u = x'-u+n*(2*π) := by
    have := congrArg Complex.im hn
    simpa using this
  have h2 : (n : ℝ)*(2*π) = x-x' := by linarith
  have h3 : |(n : ℝ)*(2*π)| < 1*(2*π) := by
    rw [h2,one_mul,abs_lt]
    unfold fullTurn at hx hx'
    constructor <;> linarith [hx.1,hx.2,hx'.1,hx'.2]
  rw [abs_mul,abs_of_pos Real.two_pi_pos] at h3
  have h4 : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right h3 Real.two_pi_pos.le
  have h5 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.1 this
  rw [h5,Int.cast_zero,zero_mul] at h2
  linarith

/-- Two solutions of the boundary equation on adjacent intervals join. -/
theorem old_trans {e : PlaneRay} {r s t x y z : ℝ} (hrs : r ≤ s) (hst : s ≤ t)
    (h1 : e.oldPoint r s x y) (h2 : e.oldPoint s t y z) : e.oldPoint r t x z := by
  obtain ⟨g,gr,gs,hg⟩ := h1
  obtain ⟨k,ks,kt,hk⟩ := h2
  have hgk : g s = k s := by linarith
  let G : ℝ → ℝ := fun u => if u ≤ s then g u else k u
  have hG1 : EqOn G g (Icc r s) := fun u hu => ite_eq_left hu.2
  have hG2 : EqOn G k (Icc s t) := by
    intro u hu
    rcases hu.1.eq_or_lt with h | h
    · subst h; simp [G,hgk]
    · exact ite_eq_right (not_le.2 h)
  refine ⟨G,?_,?_,fun u hu => ?_⟩
  · rw [hG1 ⟨le_rfl,hrs⟩]; exact gr
  · rw [hG2 ⟨hst,le_rfl⟩]; exact kt
  have hd1 (hu1 : u ∈ Icc r s) : HasDerivWithinAt G (Real.cot ((G u+e.U u)/2)) (Icc r s) u := by
    rw [hG1 hu1]
    exact (hg u hu1).2.congr hG1 (hG1 hu1)
  have hd2 (hu2 : u ∈ Icc s t) : HasDerivWithinAt G (Real.cot ((G u+e.U u)/2)) (Icc s t) u := by
    rw [hG2 hu2]
    exact (hk u hu2).2.congr hG2 (hG2 hu2)
  have hmem : G u+e.U u ∈ Ioo 0 fullTurn := by
    rcases le_total u s with h | h
    · rw [hG1 ⟨hu.1,h⟩]; exact (hg u ⟨hu.1,h⟩).1
    · rw [hG2 ⟨h,hu.2⟩]; exact (hk u ⟨h,hu.2⟩).1
  refine ⟨hmem,?_⟩
  rcases lt_trichotomy u s with h | h | h
  · refine (hd1 ⟨hu.1,h.le⟩).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.2 ⟨Iio s,isOpen_Iio,h,fun v hv => ⟨hv.2.1,(mem_Iio.1 hv.1).le⟩⟩
  · subst h
    rw [← Icc_union_Icc_eq_Icc hrs hst]
    exact (hd1 ⟨hrs,le_rfl⟩).union (hd2 ⟨le_rfl,hst⟩)
  · refine (hd2 ⟨h.le,hu.2⟩).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.2 ⟨Ioi s,isOpen_Ioi,h,fun v hv => ⟨(mem_Ioi.1 hv.1).le,hv.2.2⟩⟩

/-- The driver is mapped to the tip. -/
theorem F_driver {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) {τ : ℝ} (hτ : τ ≤ T) :
    F (e.trace τ) (cis (-e.U τ)) = e.η τ := by
  have h1 := (hg.2.2.2 τ hτ).2.1.2
  have h2 : cis (e.w τ) = cis (-e.U τ) := by
    have h3 := cis_fracTurn (e.U τ)
    have h5 (x : ℝ) : cis (-x) = (cis x)⁻¹ := by
      unfold cis; rw [← Complex.exp_neg]; push_cast; ring_nf
    unfold PlaneRay.w
    rw [h5,h5,← h3]
  have h4 : ‖cis (-e.U τ)‖ = 1 := norm_cis1 _
  have h0 : cis (-e.U τ) ≠ 0 := fun h => by rw [h,norm_zero] at h4; exact zero_ne_one h4
  rw [← mapOf_trace hg hτ,cpt,h2,(hull_trace hg hτ).mapOf_eq h4.le h0] at h1
  exact OnePoint.coe_injective h1

/-- A circle point of the time-`T` chart whose image was not reached after time `s` is an old point. -/
theorem old_point_of_far {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) {s : ℝ} (hs : s < T) {a : ℂ}
    (ha : ‖a‖ = 1) (hfar : F (e.trace T) a ∉ e.η '' Icc s T) :
    ∃ x y, e.oldPoint s T x y ∧ cis (y-e.U T) = a := by
  have ha0 : a ≠ 0 := fun h => by rw [h,norm_zero] at ha; exact zero_ne_one ha
  have hdrive (τ : ℝ) (hτ : τ ≤ T) : F (e.trace τ) (cis (-e.U τ)) = e.η τ := F_driver hg hτ
  have hfar' (τ : ℝ) (hτ : s ≤ τ) (hτ' : τ ≤ T) : F (e.trace T) a ∉ e.η '' Icc τ T :=
    fun h => hfar (image_mono (Icc_subset_Icc_left hτ) h)
  have hb (τ : ℝ) (hτ : s ≤ τ) (hτ' : τ ≤ T) :
      ‖hin e τ T a‖ = 1 ∧ hin e τ T a ≠ cis (-e.U τ) := by
    refine ⟨hin_circle hg hτ' le_rfl ha (hfar' τ hτ hτ'),fun h => ?_⟩
    have h1 := (hin_F hg hτ' le_rfl ha.le ha0).2
    rw [h,hdrive τ hτ'] at h1
    exact hfar ⟨τ,⟨hτ,hτ'⟩,h1.symm⟩
  have haT : a ≠ cis (-e.U T) := fun h => by
    rw [h,hdrive T le_rfl] at hfar
    exact hfar ⟨T,⟨hs.le,le_rfl⟩,rfl⟩
  obtain ⟨y,hy,hya⟩ := exists_rel ha haT
  refine (?_ : ∃ x, e.oldPoint s T x y).elim fun x hx => ⟨x,y,hx,hya⟩
  have hUc : ContinuousOn e.U (Icc s T) := hg.2.1.mono (fun u hu => hu.2)
  have hUu := isCompact_Icc.uniformContinuousOn_of_continuous hUc
  have hunif (x : ℝ) (hx : x ∈ Ioo 0 fullTurn) : ∃ ε δ : ℝ, 0 < δ ∧ x ∈ Icc ε (fullTurn-ε) ∧
      ∀ l r u₀ : ℝ, s ≤ l → r ≤ T → l < r → r-l ≤ δ → u₀ ∈ Icc l r → u₀ = l ∨ u₀ = r →
        ∀ x ∈ Icc ε (fullTurn-ε), ∃ z z', e.oldPoint l r z z' ∧ (u₀ = l → z = x) ∧ (u₀ = r → z' = x) := by
    set ε := min x (fullTurn-x)/2 with hε
    have hε0 : 0 < ε := by have := lt_min hx.1 (sub_pos.2 hx.2); positivity
    have hεπ : ε < π := by
      have h1 : min x (fullTurn-x) ≤ x := min_le_left _ _
      have h2 : min x (fullTurn-x) ≤ fullTurn-x := min_le_right _ _
      have : fullTurn = 2*π := rfl
      rw [hε]; linarith [Real.pi_pos]
    obtain ⟨τ0,hτ0,hsh⟩ := short_arc hε0 hεπ
    obtain ⟨δ0,hδ0,hδ⟩ := Metric.uniformContinuousOn_iff_le.1 hUu (ε/4) (by positivity)
    refine ⟨ε,min τ0 δ0,lt_min hτ0 hδ0,?_,?_⟩
    · have h1 : min x (fullTurn-x) ≤ x := min_le_left _ _
      have h2 : min x (fullTurn-x) ≤ fullTurn-x := min_le_right _ _
      have h3 := lt_min hx.1 (sub_pos.2 hx.2)
      constructor <;> rw [hε] <;> linarith
    intro l r u₀ hl hr hlr hlen hu₀ _ z hz
    have hsub : Icc l r ⊆ Icc s T := Icc_subset_Icc hl hr
    have hosc : ∀ u ∈ Icc l r, |e.U u-e.U u₀| ≤ ε/4 := by
      intro u hu
      have h1 : dist u u₀ ≤ δ0 := by
        rw [Real.dist_eq]
        refine le_trans ?_ (hlen.trans (min_le_right _ _))
        rw [abs_le]; constructor <;> linarith [hu.1,hu.2,hu₀.1,hu₀.2]
      have := hδ u (hsub hu) u₀ (hsub hu₀) h1
      rwa [Real.dist_eq] at this
    obtain ⟨g,hg0,hgg⟩ := hsh e.U l r u₀ (hUc.mono hsub) hlr hu₀ (hlen.trans (min_le_left _ _)) hosc z hz
    refine ⟨g l+e.U l,g r+e.U r,⟨g,rfl,rfl,fun u hu => (hgg u hu).2⟩,fun h => ?_,fun h => ?_⟩
    · rw [← h]; exact hg0
    · rw [← h]; exact hg0
  set A : Set ℝ := {τ | τ ∈ Ico s T ∧ ∃ x, e.oldPoint τ T x y} with hA
  have hAne : A.Nonempty := by
    obtain ⟨ε,δ,hδ,hyε,hsh⟩ := hunif y hy
    have hl : max s (T-δ) < T := max_lt hs (by linarith)
    obtain ⟨z,z',hz,-,hz'⟩ := hsh (max s (T-δ)) T T (le_max_left _ _) le_rfl hl
      (by have := le_max_right s (T-δ); linarith) ⟨hl.le,le_rfl⟩ (Or.inr rfl) y hyε
    rw [hz' rfl] at hz
    exact ⟨max s (T-δ),⟨le_max_left _ _,hl⟩,z,hz⟩
  have hAbd : BddBelow A := ⟨s,fun τ hτ => hτ.1.1⟩
  set τ₁ := sInf A with hτ₁
  have hsτ : s ≤ τ₁ := le_csInf hAne fun τ hτ => hτ.1.1
  have hτT : τ₁ < T := by
    obtain ⟨τ,hτ⟩ := hAne
    exact (csInf_le hAbd hτ).trans_lt hτ.1.2
  obtain ⟨x₁,hx₁,hx₁b⟩ := exists_rel (hb τ₁ hsτ hτT.le).1 (hb τ₁ hsτ hτT.le).2
  obtain ⟨ε,δ,hδ,hxε,hsh⟩ := hunif x₁ hx₁
  have hmem : ∃ x, e.oldPoint τ₁ T x y ∧ x = x₁ := by
    obtain ⟨τ,hτA,hτlt⟩ := exists_lt_of_csInf_lt hAne (show sInf A < τ₁+δ by rw [← hτ₁]; linarith)
    have hle : τ₁ ≤ τ := csInf_le hAbd hτA
    obtain ⟨⟨hsτ',hτ'T⟩,x,hx⟩ := hτA
    have hbank := (old_bank hg hτ'T le_rfl hx).1
    rw [hya] at hbank
    have hxI : x ∈ Ioo 0 fullTurn := by
      obtain ⟨g,hg1,-,hgg⟩ := hx
      rw [← hg1]; exact (hgg τ ⟨le_rfl,hτ'T.le⟩).1
    rcases hle.eq_or_lt with h | h
    · refine ⟨x,h ▸ hx,rel_inj (u := e.U τ₁) hxI hx₁ ?_⟩
      rw [hx₁b,h,hbank]
    obtain ⟨z,z',hz,hz1,-⟩ := hsh τ₁ τ τ₁ hsτ hτ'T.le h (by linarith) ⟨le_rfl,h.le⟩ (Or.inl rfl) x₁ hxε
    rw [hz1 rfl] at hz
    have hbank' := old_bank hg h hτ'T.le hz
    have hbτ : hin e τ T a = cis (z'-e.U τ) := by
      set c := hin e τ T a with hc
      have hcn : ‖c‖ = 1 := (hb τ hsτ' hτ'T.le).1
      have hcD : c ∈ closure D := by rw [closure_D]; simp [hcn]
      have : (𝓝[D] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcD
      have hcomp : hin e τ₁ τ c = cis (x₁-e.U τ₁) := by
        rw [hx₁b,hc,← hin_comp hg h.le hτ'T.le le_rfl ha]
      have h1 : Tendsto (hin e τ₁ τ) (𝓝[D] c) (𝓝[D] (cis (x₁-e.U τ₁))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
        · rw [← hcomp]
          exact (hin_cont hg h.le hτ'T.le c hcD).mono subset_closure
        · exact eventually_nhdsWithin_of_forall fun w hw => hin_maps hg h.le hτ'T.le hw
      have h2 := hbank'.2.comp h1
      have h3 : Tendsto id (𝓝[D] c) (𝓝 (cis (z'-e.U τ))) := by
        refine h2.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
        exact (hin_disk hg h.le hτ'T.le).2.2.2.1.1 hw
      exact tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) h3
    have hz'I : z' ∈ Ioo 0 fullTurn := by
      obtain ⟨g,-,hg2,hgg⟩ := hz
      rw [← hg2]; exact (hgg τ ⟨h.le,le_rfl⟩).1
    have hzx : z' = x := rel_inj (u := e.U τ) hz'I hxI (hbτ.symm.trans hbank)
    rw [hzx] at hz
    exact ⟨x₁,old_trans h.le hτ'T.le hz hx,rfl⟩
  obtain ⟨x,hx,rfl⟩ := hmem
  rcases hsτ.eq_or_lt with h | h
  · exact ⟨x,h ▸ hx⟩
  exfalso
  have hl : max s (τ₁-δ) < τ₁ := max_lt h (by linarith)
  obtain ⟨z,z',hz,-,hz'⟩ := hsh (max s (τ₁-δ)) τ₁ τ₁ (le_max_left _ _) hτT.le hl
    (by have := le_max_right s (τ₁-δ); linarith) ⟨hl.le,le_rfl⟩ (Or.inr rfl) x hxε
  rw [hz' rfl] at hz
  have hm : max s (τ₁-δ) ∈ A :=
    ⟨⟨le_max_left _ _,hl.trans hτT⟩,z,old_trans hl.le hτT.le hz hx⟩
  exact absurd (csInf_le hAbd hm) (not_le.2 hl)

/-- The force point of a canonical ray is mapped into every earlier trace which meets an arc of the
boundary that has not been touched since. -/
theorem force_mem {e : PlaneRay} {T : ℝ} (hg : e.canonicalTo T) {s : ℝ} (hs : s < T) {a : ℂ}
    (ha : ‖a‖ = 1) (hfar : F (e.trace T) a ∉ e.η '' Icc s T) :
    F (e.trace T) (cis (-(e.U T+e.X T))) ∈ e.trace s := by
  obtain ⟨x,y,hxy,-⟩ := old_point_of_far hg.1 hs ha hfar
  set S := {y | ∃ x, e.oldPoint s T x y} with hS
  have hne : S.Nonempty := ⟨y,x,hxy⟩
  have hcl : e.cut T ∈ closure S := (hg.2.2 s T hs le_rfl hne).1
  have hh := hull_trace hg.1 (le_refl T)
  have hcont : Continuous fun y : ℝ => F (e.trace T) (cis (y-e.U T)) := by
    refine hh.F_cont.comp_continuous (by unfold cis; fun_prop) fun y => ⟨?_,?_⟩
    · simp [norm_cis1]
    · intro h
      have h1 := norm_cis1 (y-e.U T)
      rw [mem_singleton_iff.1 h,norm_zero] at h1
      exact zero_ne_one h1
  have hclosed : IsClosed ((fun y : ℝ => F (e.trace T) (cis (y-e.U T))) ⁻¹' e.trace s) :=
    (hull_trace hg.1 hs.le).1.isClosed.preimage hcont
  have h2 : e.cut T ∈ (fun y : ℝ => F (e.trace T) (cis (y-e.U T))) ⁻¹' e.trace s := by
    refine closure_minimal ?_ hclosed hcl
    rintro y ⟨x,hx⟩
    exact old_mem_trace hg.1 hs le_rfl hx
  have h3 : cis (e.cut T-e.U T) = cis (-(e.U T+e.X T)) := by
    have : e.cut T-e.U T = -(e.U T+e.X T)+fullTurn := by unfold PlaneRay.cut; ring
    rw [this,N21_2.cis_add]
    have : cis fullTurn = 1 := by
      unfold cis fullTurn
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [this,mul_one]
  rw [mem_preimage,h3] at h2
  exact h2

end IGBlueprint.PrintedP5
