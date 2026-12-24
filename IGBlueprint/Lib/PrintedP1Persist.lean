import IGBlueprint.Lib.N27_5BankCross
import IGBlueprint.Lib.N21_2FinPull

/-!
# The mean on an old arc, for a path generated up to a finite time

The chain under `mean_persist` asks the path to be generated at all times. A coupling up to an exit gives a
path only up to its exit. Here the chain is proved for `e.geometricTo B` and times `t ≤ B`; each
declaration has the name of the one it restates, with the ending `_to`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real NNReal

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib ODE

/-- The inward driver is continuous up to the horizon. -/
theorem inward_continuous_to {e : PlaneRay} {B : ℝ} (he : e.geometricTo B) (s : ℝ) (T : ℝ≥0)
    (hB : s + (T : ℝ) ≤ B) :
    ContinuousOn (fun u : ℝ => (e.inward s).W u.toNNReal) (Icc 0 (T : ℝ)) := by
  have hm : MapsTo (fun u : ℝ => s + (u.toNNReal : ℝ)) (Icc 0 (T : ℝ)) (Iic B) := by
    intro u hu
    change s + (u.toNNReal : ℝ) ≤ B
    rw [Real.coe_toNNReal _ hu.1]
    linarith [hu.2]
  change ContinuousOn (fun u : ℝ => e.w s-(e.U (s+(u.toNNReal : ℝ))-e.U s)) _
  exact continuousOn_const.sub ((he.2.1.comp ((continuous_const.add
    (NNReal.continuous_coe.comp continuous_real_toNNReal)).continuousOn) hm).sub continuousOn_const)

/-- Short old arcs exist below the horizon. -/
theorem short_old_arc_from_to {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) :
    ∃ τ > 0, ∀ (e : PlaneRay) (s t u₀ B : ℝ), e.geometricTo B → t ≤ B →
      s < t → u₀ ∈ Icc s t → t-s ≤ τ →
      (∀ u ∈ Icc s t, |e.U u-e.U u₀| ≤ ε/4) →
      ∀ x ∈ Icc ε (fullTurn-ε), ∃ g : ℝ → ℝ, g u₀+e.U u₀ = x ∧
        ∀ u ∈ Icc s t, |g u+e.U u-x| ≤ ε/2 ∧
          g u+e.U u ∈ Ioo 0 fullTurn ∧
          HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u := by
  let A := Icc (ε/2) (fullTurn-ε/2)
  have hA : A.Nonempty := ⟨π,by unfold A fullTurn; constructor <;> linarith⟩
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn hA
    (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn
  let k := Real.sin (a/2)
  have hk : 0 < k := by
    have ha' : ε/2 ≤ a ∧ a ≤ fullTurn-ε/2 := ha
    unfold fullTurn at ha'
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ha'.1]) (by linarith [ha'.2])
  refine ⟨k*ε/4,by positivity,fun e s t u₀ B he htB hst h₀ hτ hU x hx => ?_⟩
  let w := fun u : ℝ => -e.U u
  let z := x-e.U u₀-fullTurn
  have hW : ContinuousOn w (Icc s t) := (he.2.1.mono (fun u hu => hu.2.trans htB)).neg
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
  have hgaps : |g u+e.U u-x| ≤ ε/2 := by
    rw [show g u+e.U u-x = (θ u-z)+(e.U u-e.U u₀) by dsimp [g,z]; ring]
    exact (abs_add_le _ _).trans (by linarith [hsmall,hU u hu])
  have hband : g u+e.U u ∈ A := by
    have h := abs_le.1 hgaps
    exact ⟨by linarith [hx.1,h.1],by linarith [hx.2,h.2]⟩
  have hk' := hmin hband
  have heq : (w u-θ u)/2 = π-(g u+e.U u)/2 := by dsimp [w,g,fullTurn]; ring
  have hs : k ≤ Real.sin ((w u-θ u)/2) := by rw [heq,Real.sin_pi_sub]; exact hk'
  have hd := (hθd u hu).congr_deriv (clampF_eq (w := w) hs)
  rw [heq,Real.cot_eq_cos_div_sin,Real.cos_pi_sub,Real.sin_pi_sub,neg_div,neg_neg] at hd
  refine ⟨hgaps,⟨by linarith [hband.1],by linarith [hband.2]⟩,?_⟩
  simpa only [Real.cot_eq_cos_div_sin] using hd.add_const fullTurn

end IGBlueprint.Lib.N29_1

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib

/-- The trajectory of an old point, below the horizon. -/
theorem old_point_angle_to {e : PlaneRay} {B : ℝ} (he : e.geometricTo B) {s t x y : ℝ} (hst : s < t) (htB : t ≤ B)
    (hold : e.oldPoint s t x y) :
    let T := (t-s).toNNReal
    let W := (e.inward s).W
    ∃ θ : ℝ → ℝ, N20_2.ColHyp W θ T ∧
      cis (θ 0) = cis (x-e.U s) ∧ cis (θ T) = cis (y-e.U t) ∧
      θ 0-θ T = (x-e.U s)-(y-e.U t) := by
  intro T W
  obtain ⟨g,hgs,hgt,hg⟩ := hold
  let c := e.U s - fracTurn (e.U s)
  let θ := fun u : ℝ => g (s+u)+c
  have hT : (T : ℝ) = t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hst' : s+(T : ℝ) = t := by rw [hT]; ring
  have hmaps : MapsTo (fun u : ℝ => s+u) (Icc 0 (T : ℝ)) (Icc s t) :=
    fun u hu => ⟨by linarith [hu.1],by linarith [hu.2,hT]⟩
  have hWeq (u : ℝ) (hu : 0 ≤ u) : W u.toNNReal = c-e.U (s+u) := by
    change -fracTurn (e.U s)-(e.U (s+(u.toNNReal : ℝ))-e.U s) = _
    rw [Real.coe_toNNReal _ hu]
    dsimp [c]
    ring
  have hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T : ℝ)) :=
    (continuousOn_const.sub (he.2.1.comp (continuous_const.add continuous_id).continuousOn
      (fun u hu => (hmaps hu).2.trans htB))).congr
      (fun u hu => hWeq u hu.1)
  have hθ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : HasDerivWithinAt θ
      (-Real.cot ((W u.toNNReal-θ u)/2)) (Icc 0 T) u := by
    have hd := ((hg _ (hmaps hu)).2.scomp u ((hasDerivAt_id u).const_add s).hasDerivWithinAt hmaps).add_const c
    rw [hWeq u hu.1]
    have harg : (c-e.U (s+u)-θ u)/2 = -((g (s+u)+e.U (s+u))/2) := by dsimp [θ]; ring
    rw [harg,Real.cot_eq_cos_div_sin,Real.cos_neg,Real.sin_neg,div_neg,neg_neg]
    simpa [θ,Real.cot_eq_cos_div_sin] using hd
  have hθn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : 0 < Real.sin ((θ u-W u.toNNReal)/2) := by
    rw [hWeq u hu.1]
    have harg : (θ u-(c-e.U (s+u)))/2 = (g (s+u)+e.U (s+u))/2 := by dsimp [θ]; ring
    rw [harg]
    have hh := (hg _ (hmaps hu)).1
    unfold fullTurn at hh
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hh.1]) (by linarith [hh.2])
  obtain ⟨k, hk⟩ : ∃ k : ℤ, fracTurn (e.U s) = e.U s + k * fullTurn := by
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 (N24_5Scale.cis_fracTurn (e.U s))
    refine ⟨j, ?_⟩
    have him := congrArg Complex.im hj
    simp [Complex.mul_im, fullTurn] at him ⊢
    linarith
  have hc : c = (-k : ℤ)*fullTurn := by dsimp [c]; rw [hk]; push_cast; ring
  have hcs (a : ℝ) : cis (a+c) = cis a := by
    rw [N21_2.cis_add,hc]
    unfold fullTurn
    rw [mul_comm ((-k : ℤ) : ℝ),N21_2.cis_int,mul_one]
  have hgs' : g s = x-e.U s := by linarith
  have hgt' : g t = y-e.U t := by linarith
  have hθ0 : θ 0 = x-e.U s+c := by dsimp [θ]; rw [add_zero,hgs']
  have hθT : θ T = y-e.U t+c := by dsimp [θ]; rw [hst',hgt']
  refine ⟨θ,⟨T.coe_nonneg,hW,hθ,hθn⟩,?_,?_,?_⟩
  · rw [hθ0,hcs]
  · rw [hθT,hcs]
  · rw [hθ0,hθT]; ring

/-- Boundary limits at an old point, below the horizon. -/
theorem old_point_log_limits_to {e : PlaneRay} {B : ℝ} (he : e.geometricTo B) {s t x y : ℝ} (hst : s < t) (htB : t ≤ B)
    (hold : e.oldPoint s t x y) :
    let T := (t-s).toNNReal
    let W := (e.inward s).W
    let v := cis (y-e.U t)
    let δ := (x-e.U s)-(y-e.U t)
    Tendsto (logRatio D (radialInv W T) (-(T : ℝ))) (𝓝[D] v)
      (𝓝 ((δ : ℂ)*Complex.I)) ∧
    Tendsto (fun z => (jacobianIntegral W T z).im) (𝓝[D] v) (𝓝 δ) ∧
    Tendsto (radialInv W T) (𝓝[D] v) (𝓝 (cis (x-e.U s))) := by
  intro T W v δ
  obtain ⟨θ,hC,h0,h1,hΔ⟩ := old_point_angle_to he hst htB hold
  have hh := boundary_log_limits hC.hW hC.hv (fun u hu => (hC.hs u hu).ne')
  rw [h0,h1,hΔ] at hh
  exact hh

end IGBlueprint.Lib.N29_1

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib N20_2

/-- The forward limit at an old point, below the horizon. -/
theorem old_point_forward_limit_to {e : PlaneRay} {B : ℝ} (he : e.geometricTo B) {s t x y : ℝ}
    (hst : s < t) (htB : t ≤ B) (hold : e.oldPoint s t x y) :
    let T := (t-s).toNNReal
    let W := (e.inward s).W
    radialDomain W T ∈ 𝓝[D] (cis (x-e.U s)) ∧
      Tendsto (radialMap W T) (𝓝[D] (cis (x-e.U s))) (𝓝 (cis (y-e.U t))) := by
  intro T W
  obtain ⟨θ,hC,h0,h1,-⟩ := old_point_angle_to he hst htB hold
  have hh := forward_old_arc hC
  rwa [h0,h1] at hh

end IGBlueprint.Lib.N29_1

namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N29_1

/-- The boundary track of a protected old point is an old point trajectory. -/
theorem old_point_of_anchor_track_to {e : PlaneRay} {B : ℝ} (he : e.geometricTo B)
    {s t : ℝ} (hst : s<t) (htB : t ≤ B) {g : ℝ→ℝ}
    (hgap : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn)
    {L : Filter ℂ} [NeBot L] {J : ℝ→ℂ→ℂ}
    (hJ : ∀ u∈Icc s t,Tendsto (J u) L (𝓝[D] (cis (g u))))
    (hF : ∀ u∈Icc s t,∀ v∈Icc s t,u<v→
      J v=ᶠ[L] fun z=>radialMap (e.inward u).W (v-u).toNNReal (J u z))
    (hI : ∀ u∈Icc s t,∀ v∈Icc s t,u<v→
      J u=ᶠ[L] fun z=>radialInv (e.inward u).W (v-u).toNNReal (J v z)) :
    e.oldPoint s t (g s+e.U s) (g t+e.U t) := by
  refine ⟨g,rfl,rfl,fun u hu=>⟨hgap u hu,?_⟩⟩
  let x:=g u+e.U u
  let ε:=min (x/2) ((fullTurn-x)/2)
  have hx := hgap u hu
  have hε : 0<ε := lt_min (by dsimp [x];linarith [hx.1]) (by dsimp [x];linarith [hx.2])
  have hεπ : ε< Real.pi := by
    unfold ε fullTurn
    by_cases h : x/2≤(2*Real.pi-x)/2
    · rw [min_eq_left h];linarith [Real.pi_pos]
    · rw [min_eq_right (le_of_not_ge h)];linarith [Real.pi_pos]
  have hxε : x∈Icc ε (fullTurn-ε) := by
    refine ⟨?_,?_⟩ <;> dsimp [ε]
    · linarith [min_le_left (x/2) ((fullTurn-x)/2),hx.1]
    · linarith [min_le_right (x/2) ((fullTurn-x)/2),hx.2]
  obtain ⟨τ,hτ,hsol⟩:=short_old_arc_from_to hε hεπ
  obtain ⟨d,hd,hUc⟩:=Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 ((he.2.1 u (hu.2.trans htB)).tendsto.eventually
      (ball_mem_nhds (e.U u) (show 0<ε/4 by positivity))))
  let a:=max s (u-min d τ/4)
  let b:=min t (u+min d τ/4)
  have hδ : 0< min d τ/4:=by positivity
  have hua : a≤u:=max_le hu.1 (by linarith)
  have hub : u≤b:=le_min hu.2 (by linarith)
  have hab : a<b := by
    dsimp [a,b]
    exact max_lt (lt_min hst (by linarith [hu.1]))
      (lt_min (by linarith [hu.2]) (by linarith))
  have hsub : Icc a b⊆Icc s t:=fun v hv=>⟨(le_max_left _ _).trans hv.1,hv.2.trans (min_le_left _ _)⟩
  have hsmall : b-a≤τ := by
    have h₁:=le_max_right s (u-min d τ/4)
    have h₂:=min_le_right t (u+min d τ/4)
    dsimp [a,b]
    linarith [min_le_right d τ]
  have hU' (v:ℝ) (hv:v∈Icc a b) : |e.U v-e.U u|≤ε/4 := by
    have hdist : v∈ball u d:=by
      rw [mem_ball,Real.dist_eq,abs_lt]
      have h₁: u-min d τ/4≤v:=(le_max_right _ _).trans hv.1
      have h₂: v≤u+min d τ/4:=hv.2.trans (min_le_right _ _)
      constructor <;> linarith [min_le_left d τ]
    exact (by simpa [mem_ball,Real.dist_eq] using hUc hdist ((hv.2.trans (min_le_left _ _)).trans htB) : |e.U v-e.U u|<ε/4).le
  obtain ⟨G,hG0,hG⟩:=hsol e a b u B he ((min_le_left _ _).trans htB) hab ⟨hua,hub⟩ hsmall hU' x hxε
  have heq0 : G u=g u:=by dsimp [x] at hG0;linarith
  have hEq (v:ℝ) (hv:v∈Icc a b) : G v=g v := by
    rcases lt_trichotomy u v with huv|heq|hvu
    · have hold : e.oldPoint u v (g u+e.U u) (G v+e.U v) := by
        refine ⟨G,by rw [heq0],rfl,?_⟩
        intro w hw
        have hwb : w∈Icc a b:=⟨hua.trans hw.1,hw.2.trans hv.2⟩
        exact ⟨(hG w hwb).2.1,((hG w hwb).2.2).mono (fun z hz=>⟨hua.trans hz.1,hz.2.trans hv.2⟩)⟩
      have hlim: Tendsto (J v) L (𝓝 (cis (G v))) := by
        have h:=((old_point_forward_limit_to he huv ((hsub hv).2.trans htB) hold).2).comp
          (show Tendsto (J u) L (𝓝[D] (cis (g u+e.U u-e.U u))) by
            simpa only [add_sub_cancel_right] using hJ u hu)
        simp only [add_sub_cancel_right] at h
        exact h.congr' (hF u hu v (hsub hv) huv).symm
      have hc:=tendsto_nhds_unique hlim ((hJ v (hsub hv)).mono_right nhdsWithin_le_nhds)
      apply SectorSeparation.eq_of_cis_eq hc <;> unfold fullTurn at * <;>
        linarith [(hG v hv).2.1.1,(hG v hv).2.1.2,(hgap v (hsub hv)).1,(hgap v (hsub hv)).2]
    · rwa [←heq]
    · have hold : e.oldPoint v u (G v+e.U v) (g u+e.U u) := by
        refine ⟨G,rfl,by rw [heq0],?_⟩
        intro w hw
        have hwb : w∈Icc a b:=⟨hv.1.trans hw.1,hw.2.trans hub⟩
        exact ⟨(hG w hwb).2.1,((hG w hwb).2.2).mono (fun z hz=>⟨hv.1.trans hz.1,hz.2.trans hub⟩)⟩
      have hlim : Tendsto (J v) L (𝓝 (cis (G v))) := by
        have h:=((old_point_log_limits_to he hvu (hu.2.trans htB) hold).2.2).comp
          (show Tendsto (J u) L (𝓝[D] (cis (g u+e.U u-e.U u))) by
            simpa only [add_sub_cancel_right] using hJ u hu)
        simp only [add_sub_cancel_right] at h
        exact h.congr' (hI v (hsub hv) u hu hvu).symm
      have hc:=tendsto_nhds_unique hlim ((hJ v (hsub hv)).mono_right nhdsWithin_le_nhds)
      apply SectorSeparation.eq_of_cis_eq hc <;> unfold fullTurn at * <;>
        linarith [(hG v hv).2.1.1,(hG v hv).2.1.2,(hgap v (hsub hv)).1,(hgap v (hsub hv)).2]
  have hN : Icc a b∈𝓝[Icc s t] u := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds u hδ)] with v hv hvB
    rw [mem_ball,Real.dist_eq,abs_lt] at hvB
    exact ⟨max_le hv.1 (by linarith [hvB.1]),le_min hv.2 (by linarith [hvB.2])⟩
  have hdG:=((hG u ⟨hua,hub⟩).2.2).mono_of_mem_nhdsWithin hN
  rw [heq0] at hdG
  exact hdG.congr_of_eventuallyEq_of_mem (Filter.Eventually.mono
    (show ∀ᶠ v in 𝓝[Icc s t] u,v∈Icc a b from hN) fun v hv=>(hEq v hv).symm) hu

end IGBlueprint.Lib.N25_6

namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_3

/-- The two charts of a point outside differ by the radial transition. -/
theorem exterior_anchor_sew_to {e : PlaneRay} {B : ℝ} (he : e.geometricTo B)
    {u v : ℝ} (huv : u<v) (hvB : v ≤ B) {z : ℂ} (hz : z∈e.exterior v) :
    let T:=(v-u).toNNReal
    let W:=(e.inward u).W
    e.jCoord u z=radialInv W T (e.jCoord v z) ∧
      e.jCoord v z=radialMap W T (e.jCoord u z) := by
  intro T W
  have hT : (T:ℝ)=v-u:=Real.coe_toNNReal _ (sub_nonneg.2 huv.le)
  have hv : u+(T:ℝ)=v:=by rw [hT];ring
  have hf := (he.2.2.2 u (huv.le.trans hvB)).2.1.1
  have hf' := (he.2.2.2 v hvB).2.1.1
  have hstep := (he.2.2.2 u (huv.le.trans hvB)).2.2.2 T (hv.le.trans hvB)
  have hW:=N29_1.inward_continuous_to he u T (hv.le.trans hvB)
  let w:=e.jCoord v z
  have hw:=jCoord_mem hf' hz
  have hwr : radialInv W T w∈(puncDisc : Set ℂ) := by
    refine ⟨?_,radialInv_ne_zero hW hw.1 hw.2⟩
    exact (recipChart_radialMap hstep ((RadGen.bijOn_radialInv hW).mapsTo hw.1)).1
  have hchart : chart (e.inv u) (radialInv W T w)=z := by
    have hc:=hstep.2.2 w (subset_closure hw.1)
    change e.inv (u+T) (pt w)=e.inv u (pt (radialInv W T w)) at hc
    rw [hv,chart_spec hf hwr,chart_spec hf' hw,chart_jCoord hf' hz] at hc
    exact pt_injective hc.symm
  have hI : e.jCoord u z=radialInv W T w := by
    rw [←hchart,jCoord_chart hf hwr]
  refine ⟨hI,?_⟩
  rw [hI,(radialInv_spec hW hw.1).2]

/-- A protected boundary point of the charts is an old point. -/
theorem physical_old_anchor_to {e : PlaneRay} {B : ℝ} (he : e.geometricTo B)
    {s t : ℝ} (hst : s<t) (htB : t ≤ B) {g : ℝ→ℝ}
    (hgap : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn)
    {L : Filter ℂ} [NeBot L] {f : ℂ→ℂ}
    (hE : ∀ u∈Icc s t,∀ᶠ w in L,f w∈e.exterior u)
    (hJ : ∀ u∈Icc s t,Tendsto (fun w=>e.jCoord u (f w)) L (𝓝[D] (cis (g u)))) :
    e.oldPoint s t (g s+e.U s) (g t+e.U t) := by
  apply old_point_of_anchor_track_to he hst htB hgap hJ
  · intro u hu v hv huv
    filter_upwards [hE v hv] with w hw
    exact (exterior_anchor_sew_to he huv (hv.2.trans htB) hw).2
  · intro u hu v hv huv
    filter_upwards [hE v hv] with w hw
    exact (exterior_anchor_sew_to he huv (hv.2.trans htB) hw).1

end IGBlueprint.Lib.N25_6

namespace IGBlueprint.Lib.N21_2Fin
open IGBlueprint IGBlueprint.Lib N21_3
open scoped Classical

open N29_1 in
/-- The exterior logarithms sew through the radial transition, below the horizon. -/
theorem extLogs_step_to {e : PlaneRay} {B : ℝ} (he : e.geometricTo B) (s : ℝ) (T : ℝ≥0) (hB : s + (T : ℝ) ≤ B) :
    let W := (e.inward s).W
    let G := radialInv W T
    ∀ w ∈ D,
      extQ e (s+T) w = extQ e s (G w) - logRatio D G (-(T : ℝ)) w - (T : ℂ) ∧
      extL e (s+T) w = extL e s (G w) - jacobianIntegral W T w - (T : ℂ) := by
  intro W G
  let t := s+(T : ℝ)
  let R := fun u => recipChart (e.inv u)
  have hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T : ℝ)) :=
    N29_1.inward_continuous_to he s T hB
  have hs := (he.2.2.2 s (by linarith [T.coe_nonneg])).2.1.1
  have ht := (he.2.2.2 t hB).2.1.1
  have hG0 : G 0 = 0 := radialInv_zero hW
  have hGd : DifferentiableOn ℂ G D := radialInv_differentiableOn hW
  have hGD : MapsTo G D D := by
    intro w hw
    obtain ⟨y,hy⟩ := (radialInv_spec hW hw).1
    change radialInv W T w ∈ D
    rw [← hy.1]
    exact hy.2.1 ⟨le_rfl,T.coe_nonneg⟩
  have hGne {w : ℂ} (hw : w ∈ D) (hne : w ≠ 0) : G w ≠ 0 := fun h => hne (RadGen.injOn_radialInv hW hw (Metric.mem_ball_self one_pos) (h.trans hG0.symm))
  have hcomp : EqOn (R t) (R s ∘ G) D := by
    intro w hw
    have hstep := (he.2.2.2 s (by linarith [T.coe_nonneg])).2.2.2 T hB |>.2.2
    have heq := hstep w (subset_closure hw)
    change value (invert (e.inv t (pt w))) = value (invert (e.inv s (pt (G w))))
    rw [heq]
    rfl
  have hRs : DifferentiableOn ℂ (R s) D := differentiableOn_recipChart hs (zero_mem_trace e s)
  have hRt : DifferentiableOn ℂ (R t) D := differentiableOn_recipChart ht (zero_mem_trace e t)
  have hRs0 : R s 0 = 0 := recipChart_zero hs
  have hRt0 : R t 0 = 0 := recipChart_zero ht
  have hqlog (u : ℝ) (hu : reciprocalDisk (e.trace u) u (e.inv u)) : ContinuousOn (extQ e u) D :=
    (differentiableOn_extDisc hu (extLog_Q_spec hu).1 (extLog_Q_spec hu).2.1).continuousOn
  have hllog (u : ℝ) (hu : reciprocalDisk (e.trace u) u (e.inv u)) : ContinuousOn (extL e u) D :=
    (differentiableOn_extDisc hu (extLog_L_spec hu).1 (extLog_L_spec hu).2.1).continuousOn
  have hlogR := logRatio_radialInv hW
  have hJc : ContinuousOn (jacobianIntegral W T) D := by
    intro z hz
    obtain ⟨heq,hy⟩ := traj_spec hW hz
    have hn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : traj W T z u*cis (-W u.toNNReal) ≠ 1 := by
      intro he
      have h := congrArg norm he
      rw [norm_mul,norm_cis,mul_one,norm_one] at h
      exact (mem_ball_zero_iff.1 (hy u hu).1).ne h
    have h := jacobianIntegral_tracking hW (fun u hu => (hy u hu).2) hn (fun u hu => (mem_ball_zero_iff.1 (hy u hu).1).le)
    rwa [heq] at h
  have hqEq := eq_of_exp_eq_on_D (g₂ := fun w => extQ e s (G w)-logRatio D G (-(T : ℝ)) w-(T : ℂ)) (hqlog t ht)
    (((hqlog s hs).comp hGd.continuousOn hGD).sub hlogR.1.continuousOn |>.sub continuousOn_const)
  have hlEq := eq_of_exp_eq_on_D (g₂ := fun w => extL e s (G w)-jacobianIntegral W T w-(T : ℂ)) (hllog t ht)
    (((hllog s hs).comp hGd.continuousOn hGD).sub hJc |>.sub continuousOn_const)
  have hqexp (w : ℂ) (hw : w ∈ D) : Complex.exp (extQ e t w) =
      Complex.exp (extQ e s (G w)-logRatio D G (-(T : ℝ)) w-(T : ℂ)) := by
    by_cases hw0 : w = 0
    · subst w
      simp only [extQ,extDisc_zero,hG0,Complex.exp_zero,sub_zero]
      rw [hlogR.2.1,Complex.ofReal_neg]
      simp
    have hGw := hGD hw
    have hGw0 := hGne hw hw0
    have hRsne := recipChart_ne_zero hs (zero_mem_trace e s) ⟨hGw,hGw0⟩
    have hq : denQ e t w = denQ e s (G w)*(G w/w)*(Real.exp T : ℂ) := by
      unfold denQ
      rw [dslope_of_ne _ hw0,dslope_of_ne _ hGw0,slope_def_field,slope_def_field]
      change (Real.exp t : ℂ)*((R t w-R t 0)/(w-0)) =
        (Real.exp s : ℂ)*((R s (G w)-R s 0)/(G w-0))*(G w/w)*(Real.exp T : ℂ)
      rw [hRt0,hRs0]
      simp only [sub_zero]
      change (Real.exp t : ℂ)*(R t w/w) = _
      rw [hcomp hw,Function.comp_apply,show t = s+T from rfl,Real.exp_add,Complex.ofReal_mul]
      field_simp [hw0,hGw0]
    rw [exp_extQ_eq ht hw,Complex.exp_sub,Complex.exp_sub,exp_extQ_eq hs hGw,hlogR.2.2 w hw,if_neg hw0,hq,Complex.ofReal_exp]
    simp only [G] at *
    field_simp [hw0,hGw0,(denQ_props hs).2.1 _ hGw,Complex.exp_ne_zero]
  have hlexp (w : ℂ) (hw : w ∈ D) : Complex.exp (extL e t w) =
      Complex.exp (extL e s (G w)-jacobianIntegral W T w-(T : ℂ)) := by
    have hGw := hGD hw
    have hder : deriv (R t) w = deriv (R s) (G w)*deriv G w := by
      have h1 := ((hRs.differentiableAt (Metric.isOpen_ball.mem_nhds hGw)).hasDerivAt.comp w
        (hGd.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt)
      have heq : R t =ᶠ[𝓝 w] R s ∘ G := eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz => hcomp hz
      exact (h1.congr_of_eventuallyEq heq).deriv
    have hl : denL e t w = denL e s (G w)*deriv G w*(Real.exp T : ℂ) := by
      unfold denL
      change (Real.exp t : ℂ)*deriv (R t) w = _
      rw [hder,show t = s+T from rfl,Real.exp_add,Complex.ofReal_mul]
      ring
    rw [exp_extL_eq ht hw,Complex.exp_sub,Complex.exp_sub,exp_extL_eq hs hGw,exp_jacobianIntegral hW hw,hl,Complex.ofReal_exp]
    have hGder : deriv G w ≠ 0 := by rw [← exp_jacobianIntegral hW hw]; exact Complex.exp_ne_zero _
    change deriv (radialInv W T) w ≠ 0 at hGder
    dsimp only [G]
    field_simp [(denL_props hs).2.1 _ hGw,hGder,Complex.exp_ne_zero]
  have hq0 : extQ e t 0 = extQ e s (G 0)-logRatio D G (-(T : ℝ)) 0-(T : ℂ) := by
    rw [hG0, hlogR.2.1]
    simp [extQ,extDisc_zero]
  have hl0 : extL e t 0 = extL e s (G 0)-jacobianIntegral W T 0-(T : ℂ) := by
    rw [hG0,jacobianIntegral_zero hW]
    simp [extL,extDisc_zero]
  intro w hw
  exact ⟨hqEq hqexp hq0 w hw,hlEq hlexp hl0 w hw⟩

end IGBlueprint.Lib.N21_2Fin

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib N21_3 N21_2Fin

/-- The two plane means have the same boundary value at an intact old point, below the horizon. -/
theorem old_bank_mean_persistence_to {p : Seed} (hp : p.good) {e : PlaneRay}
    {B : ℝ} (he : e.geometricTo B) {s t x y : ℝ} (hst : s < t) (htB : t ≤ B) (hc : e.coherentTo t)
    (hold : e.oldPoint s t x y)
    (hxs : x ≠ e.cut s) (hyt : y ≠ e.cut t)
    (hmark_s : cis (x-e.U s) ≠ cis (-(e.U s)) ∧ cis (x-e.U s) ≠ cis (-(e.V s)))
    (hmark_t : cis (y-e.U t) ≠ cis (-(e.U t)) ∧ cis (y-e.U t) ≠ cis (-(e.V t))) :
    let T := (t-s).toNNReal
    let G := radialInv (e.inward s).W T
    Tendsto (fun w => meanDisc e p t w-meanDisc e p s (G w))
      (𝓝[D] (cis (y-e.U t))) (𝓝 0) := by
  intro T G
  let W := (e.inward s).W
  let q := logRatio D G (-(T : ℝ))
  let l := jacobianIntegral W T
  let δ := (x-e.U s)-(y-e.U t)
  have hT : (T : ℝ) = t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hst' : s+(T : ℝ) = t := by rw [hT]; ring
  have hstep := extLogs_step_to he s T (by rw [hst']; exact htB)
  rw [hst'] at hstep
  obtain ⟨hQ,hL,hG⟩ := old_point_log_limits_to he hst htB hold
  have hQ' : Tendsto q (𝓝[D] (cis (y-e.U t))) (𝓝 ((δ : ℂ)*Complex.I)) := hQ
  have hL' : Tendsto (fun w => (l w).im) (𝓝[D] (cis (y-e.U t))) (𝓝 δ) := hL
  have hG' : Tendsto G (𝓝[D] (cis (y-e.U t))) (𝓝 (cis (x-e.U s))) := hG
  have hhs := harmonic_continuousAt_cis (e.lifted p.ρ s) p.q p.C (x-e.U s)
    hmark_s.1 (fun i => by have hi : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0; subst i; exact hmark_s.2)
  have hht := harmonic_continuousAt_cis (e.lifted p.ρ t) p.q p.C (y-e.U t)
    hmark_t.1 (fun i => by have hi : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0; subst i; exact hmark_t.2)
  have h1 : Tendsto ((e.lifted p.ρ t).harmonic p.q p.C) (𝓝[D] (cis (y-e.U t)))
      (𝓝 ((e.lifted p.ρ t).harmonic p.q p.C (cis (y-e.U t)))) :=
    hht.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := hhs.tendsto.comp hG'
  have h3 := (Complex.continuous_im.tendsto _).comp hQ'
  have h4 := (Complex.continuous_re.tendsto _).comp hQ'
  have he3 : (((δ : ℂ)*Complex.I).im) = δ := by simp
  have he4 : (((δ : ℂ)*Complex.I).re) = 0 := by simp
  rw [he3] at h3
  rw [he4] at h4
  have hlim := (((h1.sub h2).sub (h3.const_mul p.a)).add (hL'.const_mul p.σ)).sub (h4.const_mul p.b)
  have hsX := (he.2.2.2 s (hst.le.trans htB)).1
  have htX := (he.2.2.2 t htB).1
  have hold' := hold
  obtain ⟨g,hgs,hgt,hg⟩ := hold'
  have hx : x ∈ Ioo 0 fullTurn := hgs ▸ (hg s ⟨le_rfl,hst.le⟩).1
  have hy : y ∈ Ioo 0 fullTurn := hgt ▸ (hg t ⟨hst.le,le_rfl⟩).1
  have heq := old_bank_mean_eq hp hst hc hold hsX htX hx hy hxs hyt
    (Qs := 0) (Qt := -(δ : ℂ)*Complex.I + ((s-t : ℝ) : ℂ))
    (Ls := 0) (Lt := -(δ : ℂ)*Complex.I)
    (by simp [δ] <;> ring) (by simp [δ] <;> ring) (by simp)
  have hzero :
      (e.lifted p.ρ t).harmonic p.q p.C (cis (y-e.U t)) -
      (e.lifted p.ρ s).harmonic p.q p.C (cis (x-e.U s)) -
      p.a*δ+p.σ*δ-p.b*0 = 0 := by
    simp only [Complex.zero_re,Complex.zero_im,Complex.add_im,Complex.add_re,Complex.mul_im,
      Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im] at heq
    linear_combination -heq
  rw [hzero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  obtain ⟨hq,hl⟩ := hstep w hw
  change (e.lifted p.ρ t).harmonic p.q p.C w -
    (e.lifted p.ρ s).harmonic p.q p.C (G w) - p.a*(q w).im+p.σ*(l w).im-p.b*(q w).re = _
  unfold meanDisc
  change extQ e t w = extQ e s (G w)-q w-(T : ℂ) at hq
  change extL e t w = extL e s (G w)-l w-(T : ℂ) at hl
  rw [hq,hl]
  simp only [Complex.sub_im,Complex.sub_re,Complex.ofReal_im,Complex.ofReal_re]
  push_cast
  rw [hT]
  ring

end IGBlueprint.Lib.N29_1

namespace IGBlueprint.Lib.N27_5
open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N21_2Fin

variable {e : PlaneRay}

/-- Coordinates of an old point of a flat side at all times between two chart times. -/
theorem old_coord_to {B : ℝ} (he : e.geometricTo B) {s t : ℝ} (hst : s < t) (htB : t ≤ B)
    {f : ℂ → ℂ} {z0 : ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1))
    (hfm : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior t)
    {x0 δ : ℝ} (hδ : 0 < δ) (hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1)
    (hI : Ioo (x0 - δ) (x0 + δ) ⊆ Ioo (-1 : ℝ) 1) {τ : ℝ → ℝ} (hτ : ∀ x ∈ Ioo (x0 - δ) (x0 + δ), τ x ≤ s)
    (hlim : ∀ x ∈ Ioo (x0 - δ) (x0 + δ),
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.η (τ x))))
    (hne : ∀ u ∈ Icc s t, e.η (τ x0) ≠ e.η u) :
    ∃ g : ℝ → ℝ, (∀ u ∈ Icc s t, g u + e.U u ∈ Ioo 0 fullTurn) ∧
      (∀ u ∈ Icc s t, e.inv u (pt (cis (g u))) = pt (e.η (τ x0)) ∧
        Tendsto (fun w => e.jCoord u (f w - z0)) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝[D] (cis (g u)))) ∧
      e.oldPoint s t (g s + e.U s) (g t + e.U t) := by
  have htip : ∀ u ≤ t, e.atTip u := fun u hu => (he.2.2.2 u (hu.trans htB)).2.1
  have hx0I : x0 ∈ Ioo (x0 - δ) (x0 + δ) := ⟨by linarith, by linarith⟩
  have hx0 : x0 ∈ Ioo (-1 : ℝ) 1 := hI hx0I
  have hext : ∀ u ≤ t, ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u := fun u hu w hw =>
    N21_2.plane_exterior_antitone e hu (hfm w hw)
  have hold : ∀ x ∈ Ioo (x0 - δ) (x0 + δ), ∀ u, s ≤ u → u ≤ t → e.η (τ x) ∉ e.exterior u := by
    intro x hx u hu hut h
    exact exterior_subset_outside (e := e) (s := u) (htip u hut).1 h
      (mem_insert_of_mem _ (mem_image_of_mem _ (show τ x ∈ Iic u from (hτ x hx).trans hu)))
  have hcoord : ∀ u ∈ Icc s t, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ e.inv u (pt ζ) = pt (e.η (τ x0)) ∧
      Tendsto (fun w => e.jCoord u (f w - z0)) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝[D] ζ) := by
    intro u hu
    exact coord_limit (htip u hu.2).1 hfd (hext u hu.2) hδ hsub hI
      (fun x hx => ⟨_, hold x hx u hu.1 hu.2, hlim x hx⟩) (hlim x0 hx0I)
  choose ζ hζ1 hζi hζt using hcoord
  have hang : ∀ u (hu : u ∈ Icc s t), ∃ g : ℝ, cis g = ζ u hu ∧ g + e.U u ∈ Ioo 0 fullTurn := by
    intro u hu
    set θ := toIcoMod Real.two_pi_pos 0 ((ζ u hu).arg + e.U u) with hθ
    have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 ((ζ u hu).arg + e.U u)
    rw [← hθ, zero_add] at h1
    have h2 : cis (θ - e.U u) = ζ u hu := by
      have h3 : θ = (ζ u hu).arg + e.U u
          - (toIcoDiv Real.two_pi_pos 0 ((ζ u hu).arg + e.U u) : ℝ) * (2 * π) := by
        rw [hθ, toIcoMod, zsmul_eq_mul]
      have h4 : θ - e.U u = (ζ u hu).arg
          + ((-(toIcoDiv Real.two_pi_pos 0 ((ζ u hu).arg + e.U u)) : ℤ) : ℝ) * fullTurn := by
        rw [h3]; unfold fullTurn; push_cast; ring
      rw [h4, N26_1.cis_add_int_fullTurn]
      have h5 := norm_mul_exp_arg_mul_I (ζ u hu)
      rw [hζ1 u hu, ofReal_one, one_mul] at h5
      exact h5
    refine ⟨θ - e.U u, h2, ?_⟩
    rw [sub_add_cancel]
    refine ⟨lt_of_le_of_ne h1.1 fun h0 => ?_, h1.2⟩
    -- the coordinate of an old point is not the tip
    have h6 : ζ u hu = cis (e.w u) := by
      rw [← h2, ← h0, zero_sub]
      unfold PlaneRay.w fracTurn cis
      have h7 := norm_mul_exp_arg_mul_I (Complex.exp ((e.U u : ℂ) * I))
      rw [norm_exp_ofReal_mul_I, ofReal_one, one_mul] at h7
      push_cast
      rw [neg_mul, neg_mul, exp_neg, exp_neg, h7]
    have h8 := hζi u hu
    rw [h6] at h8
    have h9 : e.inv u (pt (cis (e.w u))) = pt (e.η u) := (htip u hu.2).2
    exact hne u hu (pt_injective (h8.symm.trans h9))
  choose! g hgc hgg using hang
  haveI := neBot_halfDisk_one hx0
  have hsI : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have htI : t ∈ Icc s t := right_mem_Icc.2 hst.le
  have hOld : e.oldPoint s t (g s + e.U s) (g t + e.U t) := by
    refine physical_old_anchor_to he hst htB hgg (L := 𝓝[halfDisk 1] (x0 : ℂ))
      (f := fun w => f w - z0) (fun u hu => ?_) (fun u hu => ?_)
    · filter_upwards [self_mem_nhdsWithin] with w hw using hext u hu.2 w hw
    · rw [hgc u hu]; exact hζt u hu
  refine ⟨g, hgg, fun u hu => ?_, hOld⟩
  rw [hgc u hu]; exact ⟨hζi u hu, hζt u hu⟩

/-- Between two chart times the mean at an old point of a flat side stays bounded. -/
theorem mean_step_bounded_to (p : Seed) {B : ℝ} (he : e.geometricTo B) {s t : ℝ} (hst : s < t) (htB : t ≤ B)
    {f : ℂ → ℂ} {z0 : ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1))
    (hfm : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior t)
    {x0 δ : ℝ} (hδ : 0 < δ) (hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1)
    (hI : Ioo (x0 - δ) (x0 + δ) ⊆ Ioo (-1 : ℝ) 1) {τ : ℝ → ℝ} (hτ : ∀ x ∈ Ioo (x0 - δ) (x0 + δ), τ x ≤ s)
    (hlim : ∀ x ∈ Ioo (x0 - δ) (x0 + δ),
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.η (τ x))))
    (hne : ∀ u ∈ Icc s t, e.η (τ x0) ≠ e.η u) :
    ∃ M : ℝ, ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ),
      |e.mean p t (f w - z0) - e.mean p s (f w - z0)| ≤ M := by
  have htip : ∀ u ≤ t, e.atTip u := fun u hu => (he.2.2.2 u (hu.trans htB)).2.1
  have hx0 : x0 ∈ Ioo (-1 : ℝ) 1 := hI ⟨by linarith, by linarith⟩
  have hext : ∀ u ≤ t, ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u := fun u hu w hw =>
    N21_2.plane_exterior_antitone e hu (hfm w hw)
  obtain ⟨g, -, hg, hOld⟩ := old_coord_to he hst htB hfd hfm hδ hsub hI hτ hlim hne
  obtain ⟨hQ, hL, -⟩ := old_point_log_limits_to he hst htB hOld
  have htI : t ∈ Icc s t := right_mem_Icc.2 hst.le
  have h1 : Tendsto (fun w => e.jCoord t (f w - z0)) (𝓝[halfDisk 1] (x0 : ℂ))
      (𝓝[D] (cis (g t + e.U t - e.U t))) := by
    rw [add_sub_cancel_right]; exact (hg t htI).2
  have bdd : ∀ {F : ℂ → ℝ} {c : ℝ}, Tendsto F (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 c) →
      ∃ M : ℝ, ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ), |F w| ≤ M := fun {F c} hF =>
    ⟨|c| + 1, (hF.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun w hw => hw.le⟩
  have hQ' := hQ.comp h1
  have hL' := hL.comp h1
  obtain ⟨M1, hM1⟩ := bdd (((Complex.continuous_im.tendsto _).comp hQ').const_mul p.a)
  obtain ⟨M2, hM2⟩ := bdd (hL'.const_mul p.σ)
  obtain ⟨M3, hM3⟩ := bdd (((Complex.continuous_re.tendsto _).comp hQ').const_mul p.b)
  obtain ⟨Mt, hMt⟩ := abs_harmonic_le (e.lifted p.ρ t) p.q p.C
  obtain ⟨Ms, hMs⟩ := abs_harmonic_le (e.lifted p.ρ s) p.q p.C
  refine ⟨Mt + Ms + M1 + M2 + M3, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hM1, hM2, hM3] with w hw h1w h2w h3w
  have hzt := hfm w hw
  have hzs := hext s hst.le w hw
  have h2 := (exterior_anchor_sew_to he hst htB hzt).1
  have hD : e.jCoord t (f w - z0) ∈ D := by
    have h4 := jCoord_mem (e := e) (htip t le_rfl).1 hzt
    exact h4.1
  have hTs : s + ((t - s).toNNReal : ℝ) = t := by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hst.le)]; ring
  obtain ⟨hq, hl⟩ := extLogs_step_to he s (t - s).toNNReal (by rw [hTs]; exact htB) (e.jCoord t (f w - z0)) hD
  rw [hTs, ← h2] at hq hl
  rw [mean_eq_meanDisc (htip t le_rfl).1 hzt, mean_eq_meanDisc (htip s hst.le).1 hzs]
  unfold meanDisc
  rw [hq, hl]
  set z' := e.jCoord t (f w - z0) with hz'
  have hT' : ((t - s).toNNReal : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  simp only [Function.comp_apply, ← hz'] at h1w h2w h3w
  simp only [Complex.sub_im, Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re, hT']
  rw [hT'] at h1w h3w
  have ht1 := abs_le.1 (hMt z')
  have hs1 := abs_le.1 (hMs (e.jCoord s (f w - z0)))
  have a1 := abs_le.1 h1w
  have a2 := abs_le.1 h2w
  have a3 := abs_le.1 h3w
  rw [abs_le]
  constructor <;> nlinarith [ht1.1, ht1.2, hs1.1, hs1.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- **The mean does not change on an old arc**, for a path generated up to a horizon. -/
theorem mean_persist_to {p : Seed} (hp : p.good) {B : ℝ} (he : e.geometricTo B) {s t : ℝ} (hst : s < t) (htB : t ≤ B)
    (hco : e.coherentTo t) {f : ℂ → ℂ} {z0 : ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1))
    (hfm : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior t)
    {x0 δ : ℝ} (hδ : 0 < δ) (hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1)
    (hI : Ioo (x0 - δ) (x0 + δ) ⊆ Ioo (-1 : ℝ) 1) {τ : ℝ → ℝ} (hτ : ∀ x ∈ Ioo (x0 - δ) (x0 + δ), τ x ≤ s)
    (hlim : ∀ x ∈ Ioo (x0 - δ) (x0 + δ),
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.η (τ x))))
    (hne : ∀ u ∈ Icc s t, e.η (τ x0) ≠ e.η u)
    (hforce_s : e.inv s (cpt (-(e.V s))) ≠ pt (e.η (τ x0)))
    (hforce_t : e.inv t (cpt (-(e.V t))) ≠ pt (e.η (τ x0))) :
    Tendsto (fun w => e.mean p t (f w - z0) - e.mean p s (f w - z0))
      (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0) := by
  have htip : ∀ u ≤ t, e.atTip u := fun u hu => (he.2.2.2 u (hu.trans htB)).2.1
  have hx0 : x0 ∈ Ioo (-1 : ℝ) 1 := hI ⟨by linarith, by linarith⟩
  have hext : ∀ u ≤ t, ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u := fun u hu w hw =>
    N21_2.plane_exterior_antitone e hu (hfm w hw)
  obtain ⟨g, hgg, hg, hOld⟩ := old_coord_to he hst htB hfd hfm hδ hsub hI hτ hlim hne
  haveI := neBot_halfDisk_one hx0
  have hsI : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have htI : t ∈ Icc s t := right_mem_Icc.2 hst.le
  have hζi : ∀ u (hu : u ∈ Icc s t), e.inv u (pt (cis (g u))) = pt (e.η (τ x0)) :=
    fun u hu => (hg u hu).1
  have hmark : ∀ u (hu : u ∈ Icc s t), e.inv u (cpt (-(e.V u))) ≠ pt (e.η (τ x0)) →
      cis (g u) ≠ cis (-(e.U u)) ∧ cis (g u) ≠ cis (-(e.V u)) := by
    intro u hu hf
    have hg := hgg u hu
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : cis (g u + e.U u) = 1 := by
        have : cis (g u + e.U u) = cis (g u) * cis (e.U u) := by
          unfold cis; push_cast; rw [add_mul, Complex.exp_add]
        rw [this, h]; unfold cis; rw [← Complex.exp_add]; simp
      unfold cis at h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
      have h2 : g u + e.U u = (n : ℝ) * (2 * π) := by
        have := congrArg Complex.im hn
        simpa using this
      unfold fullTurn at hg
      rw [h2] at hg
      have h3 : (0 : ℝ) < n := by nlinarith [hg.1, Real.pi_pos]
      have h4 : (n : ℝ) < 1 := by nlinarith [hg.2, Real.pi_pos]
      have h5 : (0 : ℤ) < n := by exact_mod_cast h3
      have h6 : n < 1 := by exact_mod_cast h4
      omega
    · apply hf
      change e.inv u (pt (cis (-(e.V u)))) = _
      rw [← h]; exact hζi u hu
  have hcut : ∀ u (hu : u ∈ Icc s t), e.inv u (cpt (-(e.V u))) ≠ pt (e.η (τ x0)) →
      g u + e.U u ≠ e.cut u := by
    intro u hu hf h
    refine (hmark u hu hf).2 ?_
    have h1 : g u = -(e.V u) + ((1 : ℤ) : ℝ) * fullTurn := by
      unfold PlaneRay.cut at h
      unfold PlaneRay.V
      push_cast; linarith
    rw [h1, N26_1.cis_add_int_fullTurn]
  have hper := old_bank_mean_persistence_to hp he hst htB hco hOld (hcut s hsI hforce_s)
    (hcut t htI hforce_t)
    (by rw [add_sub_cancel_right]; exact hmark s hsI hforce_s)
    (by rw [add_sub_cancel_right]; exact hmark t htI hforce_t)
  have h1 : Tendsto (fun w => e.jCoord t (f w - z0)) (𝓝[halfDisk 1] (x0 : ℂ))
      (𝓝[D] (cis (g t + e.U t - e.U t))) := by
    rw [add_sub_cancel_right]; exact (hg t htI).2
  refine (hper.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hzt := hfm w hw
  have hzs := hext s hst.le w hw
  have h2 := (exterior_anchor_sew_to he hst htB hzt).1
  rw [Function.comp_apply, mean_eq_meanDisc (htip t le_rfl).1 hzt,
    mean_eq_meanDisc (htip s hst.le).1 hzs, h2]

end IGBlueprint.Lib.N27_5
