import IGBlueprint.Lib.N25_6ArbitraryAimedPhase
import IGBlueprint.Lib.N25_6UnforcedBankLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

/-- Any derivative lift satisfying the two prescribed launch
heights is the geometrically calibrated one. Coincident marks
still leave one unforced bank, which fixes the branch. -/
theorem aimed_normalized_lift {e : PlaneRay} {s k : ℝ} (hk : flowing k)
    (hχ : chi k≠0) (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hX : e.X s∈Icc 0 fullTurn)
    {F g G : ℂ→ℂ} {z : ℂ} {r : ℝ} (hr : 0<r)
    (hFd : DifferentiableOn ℂ F H) (hmap : MapsTo (fun w=>F w-z) H (e.exterior s))
    (hge : EqOn g (fun w=>e.jCoord s (F w-z)) H)
    (hgd : DifferentiableOn ℂ g H) (hgi : InjOn g H)
    (hgm : MapsTo g H (ball (0:ℂ) 1 \ {0}))
    (hGd : DifferentiableOn ℂ G (ball 0 r)) (hGe : EqOn G g (ball 0 r∩H))
    (hGr : ∀ w∈ball 0 r,w.im=0→‖G w‖=1) (hG₀ : G 0=cis (-(e.U s)))
    {α : ℂ→ℝ} (hα : Lift H F α)
    (hBanks : ∃ d>0,∀ side : Side,∀ u∈side.ray,|u|<d→
      Tendsto (fun w=>e.mean (Seed.flow k 0 0) s (F w-z)-chi k*α w)
      (𝓝[H] (u:ℂ)) (𝓝 (side.sign*lam k))) :
    ∃ δ θ : ℂ→ℝ,ContinuousOn δ H∧(∀ w∈H,ArgOf (δ w) (g w))∧Lift H g θ∧
      EqOn α (fun w=>exteriorPhase e s (F w-z)-2*δ w+θ w) H∧
      Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 (-(e.U s)))∧
      Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 (-(e.U s)+π/2)) := by
  obtain ⟨a,ha,ha'⟩:=disk_angular_derivative_at_zero hr hGd hGr
    (fun w hw=>by rw [hGe hw];exact (hgm hw.2).1)
    (fun u hu v hv he=> hgi hu.2 hv.2 (by rwa [←hGe hu,←hGe hv]))
  obtain ⟨ε,hε,hεr,δ,θ,δ₀,θ₀,hδ,hδarg,hθ,hδ₀,hθ₀,hδzero,hθzero,
    hδa,hθa,hδe,hθe,hθreal⟩ :=
    calibrated_launch_arguments hr hgd hgi (fun w hw=>(hgm hw).2) (fun w hw=>(hgm hw).1)
      hGd hGe hGr hG₀
  let β (w:ℂ):=exteriorPhase e s (F w-z)-2*δ w+θ w
  have hθj : Lift H (fun w=>e.jCoord s (F w-z)) θ := by
    refine ⟨hθ.1,fun w hw=>?_⟩
    rw [←(eventuallyEq_of_mem (isOpen_H.mem_nhds hw) hge).deriv_eq]
    exact hθ.2 w hw
  have hβ := exterior_chart_lift hf hFd hmap hδ (fun w hw=>show ArgOf (δ w) (e.jCoord s (F w-z)) by
      have h : g w=e.jCoord s (F w-z) := hge hw
      exact h ▸ hδarg w hw) hθj
  have hδlim (u:ℝ) (hu:(u:ℂ)∈ball 0 ε) :
      Tendsto δ (𝓝[H] (u:ℂ)) (𝓝 (δ₀ u)) := by
    refine ((hδ₀.continuousAt (isOpen_ball.mem_nhds hu)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds hu)] with w hw hb
    exact (hδe ⟨hb,hw⟩).symm
  have hθlim (u:ℝ) (hu:(u:ℂ)∈ball 0 ε) :
      Tendsto θ (𝓝[H] (u:ℂ)) (𝓝 (θ₀ u)) := by
    refine ((hθ₀.continuousAt (isOpen_ball.mem_nhds hu)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds hu)] with w hw hb
    exact (hθe ⟨hb,hw⟩).symm
  have hGu (u:ℝ) (hu:(u:ℂ)∈ball 0 ε) :
      Tendsto (fun w=>e.jCoord s (F w-z)) (𝓝[H] (u:ℂ)) (𝓝 (cis (δ₀ u))) := by
    have hGarg : G u=cis (δ₀ u) := by
      rw [(hδa _ hu).2,hGr _ (ball_subset_ball hεr hu) (by simp),Complex.ofReal_one,one_mul]
    have hh:=((hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds (ball_subset_ball hεr hu))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[H] (u:ℂ)≤𝓝 (u:ℂ)))
    rw [hGarg] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds (ball_subset_ball hεr hu))] with w hw hb
    exact (hGe ⟨hb,hw⟩).trans (hge hw)
  obtain ⟨d,hd,hBanks⟩:=hBanks
  have hunforced : ∃ u c : ℝ,
      Tendsto (fun w=>e.mean (Seed.flow k 0 0) s (F w-z)-chi k*α w) (𝓝[H] (u:ℂ)) (𝓝 c)∧
      Tendsto (fun w=>e.mean (Seed.flow k 0 0) s (F w-z)-chi k*β w) (𝓝[H] (u:ℂ)) (𝓝 c) := by
    by_cases hSep : e.X s∈Ioo 0 fullTurn
    · obtain ⟨R,hR,hRε,hpos,_⟩:=collar_phase_order hε (hGd.mono (ball_subset_ball hεr))
        (fun w hw=>hGr w (ball_subset_ball hεr hw)) ha' ha hδ₀ hδzero hδa hSep
      let u:=min d R/2
      have hu : 0<u:=half_pos (lt_min hd hR)
      have hud : u<d:=by dsimp [u];linarith [min_le_left d R]
      have huR : u<R:=by dsimp [u];linarith [min_le_right d R]
      have huε := huR.trans_le hRε
      have huB : (u:ℂ)∈ball 0 ε:=by simpa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu] using huε
      have hθu:=hθlim u huB
      rw [hθreal u ⟨by linarith,huε⟩] at hθu
      have hs : δ₀ u+e.U s∈Ioo 0 (fullTurn-e.X s):=by simpa [sub_neg_eq_add] using hpos u ⟨hu,huR⟩
      refine ⟨u,lam k,?_,?_⟩
      · simpa [Side.sign] using hBanks Side.right u (by simpa [Side.ray,Side.sign] using hu) (by rwa [abs_of_pos hu])
      · simpa [β,if_pos hs.1] using separated_corrected_bank_limit (p:=0) hk hSep hmap (hGu u huB) (hδlim u huB) hθu (Or.inl hs)
    · have hEnds : e.X s=0∨e.X s=fullTurn := by
        rcases hX.1.eq_or_lt with h|h
        · exact Or.inl h.symm
        · exact Or.inr (le_antisymm hX.2 (not_lt.1 fun h'=>hSep ⟨h,h'⟩))
      have hπ : π∈Ioo 0 fullTurn := by unfold fullTurn;constructor <;> linarith [Real.pi_pos]
      obtain ⟨R,hR,hRε,hpos,hneg⟩:=collar_phase_order hε (hGd.mono (ball_subset_ball hεr))
        (fun w hw=>hGr w (ball_subset_ball hεr hw)) ha' ha hδ₀ hδzero hδa hπ
      let a:=min d R/2
      have ha₀ : 0<a:=half_pos (lt_min hd hR)
      have had : a<d:=by dsimp [a];linarith [min_le_left d R]
      have haR : a<R:=by dsimp [a];linarith [min_le_right d R]
      have haε := haR.trans_le hRε
      rcases hEnds with hX₀|hX₁
      · have hB : (a:ℂ)∈ball 0 ε:=by simpa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha₀] using haε
        have ht:=hθlim a hB
        rw [hθreal a ⟨by linarith,haε⟩] at ht
        have hs' := hpos a ⟨ha₀,haR⟩
        have hs : δ₀ a+e.U s∈Ioo 0 fullTurn := by
          refine ⟨by simpa [sub_neg_eq_add] using hs'.1,?_⟩
          have hh:=hs'.2;rw [sub_neg_eq_add] at hh;linarith [Real.pi_pos]
        refine ⟨a,lam k,?_,?_⟩
        · simpa [Side.sign] using hBanks Side.right a (by simpa [Side.ray,Side.sign] using ha₀) (by rwa [abs_of_pos ha₀])
        · simpa [β,if_pos hs.1] using coincident_unforced_bank_limit hk hmap (hGu a hB)
            (hδlim a hB) ht (Or.inl ⟨hX₀,hs⟩)
      · have hB : ((-a:ℝ):ℂ)∈ball 0 ε:=by simpa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos ha₀] using haε
        have ht:=hθlim (-a) hB
        rw [hθreal (-a) ⟨by linarith,by linarith⟩] at ht
        have hs' := hneg (-a) ⟨by linarith,neg_lt_zero.2 ha₀⟩
        have hs : δ₀ ((-a:ℝ):ℂ)+e.U s∈Ioo (-fullTurn) 0 := by
          refine ⟨?_,by simpa [sub_neg_eq_add] using hs'.2⟩
          have hh:=hs'.1;rw [sub_neg_eq_add] at hh;unfold fullTurn;linarith [Real.pi_pos]
        refine ⟨-a,-lam k,?_,?_⟩
        · simpa [Side.sign] using hBanks Side.left (-a) (by simpa [Side.ray,Side.sign] using ha₀) (by rwa [abs_neg,abs_of_pos ha₀])
        · have h := coincident_unforced_bank_limit hk hmap (hGu (-a) hB)
            (hδlim (-a) hB) ht (Or.inr ⟨hX₁,hs⟩)
          rw [if_neg (not_lt_of_gt hs.2)] at h
          simpa [β] using h
  obtain ⟨u,c,hA,hB⟩:=hunforced
  exact ⟨δ,θ,hδ,hδarg,hθ,lift_eq_of_matched_bank hχ hα hβ hA hB,
    by simpa [hδzero] using hδlim 0 (by rw [Complex.ofReal_zero];exact mem_ball_self hε),
    by simpa [hθzero] using hθlim 0 (by rw [Complex.ofReal_zero];exact mem_ball_self hε)⟩

end IGBlueprint.Lib.N25_6
