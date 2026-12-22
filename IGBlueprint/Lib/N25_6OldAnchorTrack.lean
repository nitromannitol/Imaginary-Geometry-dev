import IGBlueprint.Lib.N29_1ShortOldArc
import IGBlueprint.Lib.N29_1OldImage
import IGBlueprint.Lib.N29_1ExteriorStep
import IGBlueprint.Lib.SectorSeparation

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N29_1

/-- The continuous positive-flank circle representative of a fixed
protected old real point is the exact oldPoint trajectory. Local ODE
solutions are identified from the common exterior approach filter,
in both time directions, using the strict radial transition limits. -/
theorem old_point_of_anchor_track {e : PlaneRay} (he : e.generated)
    {s t : ℝ} (hst : s<t) {g : ℝ→ℝ}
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
  obtain ⟨τ,hτ,hsol⟩:=short_old_arc_from hε hεπ
  obtain ⟨d,hd,hUc⟩:=Metric.eventually_nhds_iff.1
    (((N24_5.continuous_U_of_generated he).continuousAt (x:=u)).tendsto.eventually
      (ball_mem_nhds (e.U u) (show 0<ε/4 by positivity)))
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
    exact (by simpa [mem_ball,Real.dist_eq] using hUc hdist : |e.U v-e.U u|<ε/4).le
  obtain ⟨G,hG0,hG⟩:=hsol e a b u he hab ⟨hua,hub⟩ hsmall hU' x hxε
  have heq0 : G u=g u:=by dsimp [x] at hG0;linarith
  have hEq (v:ℝ) (hv:v∈Icc a b) : G v=g v := by
    rcases lt_trichotomy u v with huv|heq|hvu
    · have hold : e.oldPoint u v (g u+e.U u) (G v+e.U v) := by
        refine ⟨G,by rw [heq0],rfl,?_⟩
        intro w hw
        have hwb : w∈Icc a b:=⟨hua.trans hw.1,hw.2.trans hv.2⟩
        exact ⟨(hG w hwb).2.1,((hG w hwb).2.2).mono (fun z hz=>⟨hua.trans hz.1,hz.2.trans hv.2⟩)⟩
      have hlim: Tendsto (J v) L (𝓝 (cis (G v))) := by
        have h:=((old_point_forward_limit he huv hold).2).comp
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
        have h:=((old_point_log_limits he hvu hold).2.2).comp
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
