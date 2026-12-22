import IGBlueprint.Lib.N25_6SeparatedBankLimit
import IGBlueprint.Lib.N25_6TerminalTubeChart

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper N21_3

/-- The normalized absolute derivative lift on a true original-circle
collar has the two exact launch heights. Its disk arguments and
reflected normalization are retained for the terminal-angle read. -/
theorem terminal_launch_calibration {e : PlaneRay} {s k : ℝ} (hk : flowing k)
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) (hX : e.X s∈Ioo 0 fullTurn)
    {F g : ℂ→ℂ} {z : ℂ}
    (hFd : DifferentiableOn ℂ F H) (hmap : MapsTo (fun w=>F w-z) H (e.exterior s))
    (hgEq : EqOn g (fun w=>e.jCoord s (F w-z)) H)
    (hgc : ContinuousOn g Hbar) (hgd : DifferentiableOn ℂ g H) (hgi : InjOn g H)
    (hgm : MapsTo g H puncDisc) (hg₀ : g 0=cis (-(e.U s)))
    (hNorm : ∀ᶠ u:ℝ in 𝓝 (0:ℝ),‖g (u:ℂ)‖=1) :
    ∃ α δ θ : ℂ→ℝ, Lift H F α∧ContinuousOn δ H∧
      (∀ w∈H,ArgOf (δ w) (g w))∧Lift H g θ∧
      EqOn α (fun w=>exteriorPhase e s (F w-z)-2*δ w+θ w) H∧
      Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 (-(e.U s)))∧
      Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 (-(e.U s)+π/2))∧
      ∃ r>0,∀ side : Side,∀ u∈side.ray,|u|<r→
        Tendsto (fun w=>e.mean (Seed.flow k 0 0) s (F w-z)-chi k*α w)
          (𝓝[H] (u:ℂ)) (𝓝 (side.sign*lam k)) := by
  obtain ⟨R,hR,hNormR⟩:=Metric.eventually_nhds_iff.1 hNorm
  have hN (u:ℝ) (hu:(u:ℂ)∈ball 0 R) : ‖g (u:ℂ)‖=1 :=
    hNormR (by simpa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs] using hu)
  have hlim (u:ℝ) (hu:(u:ℂ)∈ball 0 R) :
      Tendsto (fun w=>‖g w‖) (𝓝[H] (u:ℂ)) (𝓝 1) := by
    have h := (hgc (u:ℂ) (by simp [Hbar])).tendsto.mono_left (nhdsWithin_mono _ (fun w (hw:w∈H)=>le_of_lt (show 0<w.im from hw)))
    have hh:=(continuous_norm.tendsto _).comp h
    rw [hN u hu] at hh
    exact hh
  obtain ⟨G,hG,hGe,hGr,a,ha,hder⟩ := round_launch_reflection hR
    (hgd.mono inter_subset_right) (hgi.mono inter_subset_right)
    (fun w hw=>(hgm hw.2).1) (fun w hw=>(hgm hw.2).2) hlim
  have hH0 : (0:ℂ)∈closure H:=by
    change (0:ℂ)∈closure QuantumZipper.H
    rw [closure_H]
    simp [Hbar]
  haveI : NeBot (𝓝[H] (0:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 hH0
  have hGlim (u:ℝ) (hu:(u:ℂ)∈ball 0 R) : Tendsto G (𝓝[H] (u:ℂ)) (𝓝 (g (u:ℂ))) := by
    have h := (hgc (u:ℂ) (by simp [Hbar])).tendsto.mono_left (nhdsWithin_mono _ (fun w (hw:w∈H)=>le_of_lt (show 0<w.im from hw)))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds hu)] with w hw hb
    exact (hGe ⟨hb,hw⟩).symm
  have hG₀ : G 0=cis (-(e.U s)) := by
    rw [←hg₀]
    exact tendsto_nhds_unique
      ((hG.continuousOn.continuousAt (ball_mem_nhds _ hR)).tendsto.mono_left nhdsWithin_le_nhds)
      (hGlim 0 (by change (0:ℂ)∈ball 0 R;exact mem_ball_self hR))
  obtain ⟨r,hr,hrR,δ,θ,δ₀,θ₀,hδ,hδa,hθ,hδ₀,hθ₀,hδzero,hθzero,hδarg,hθarg,hδe,hθe,hSide⟩ :=
    calibrated_launch_arguments hR hgd hgi (fun w hw=>(hgm hw).2) (fun w hw=>(hgm hw).1) hG hGe hGr hG₀
  have hθj : Lift H (fun w=>e.jCoord s (F w-z)) θ := by
    refine ⟨hθ.1,?_⟩
    intro w hw
    have h:=hθ.2 w hw
    rw [(eventuallyEq_of_mem (isOpen_H.mem_nhds hw) hgEq).deriv_eq] at h
    exact h
  let α (w:ℂ):=exteriorPhase e s (F w-z)-2*δ w+θ w
  have hα:=exterior_chart_lift hf hFd hmap hδ (fun w hw=>by
    have h:=hδa w hw
    rwa [show g w=e.jCoord s (F w-z) from hgEq hw] at h) hθj
  have hδlim (u:ℝ) (hu:(u:ℂ)∈ball 0 r) :
      Tendsto δ (𝓝[H] (u:ℂ)) (𝓝 (δ₀ u)) := by
    refine ((hδ₀.continuousAt (isOpen_ball.mem_nhds hu)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds hu)] with w hw hb
    exact (hδe ⟨hb,hw⟩).symm
  have hθlim (u:ℝ) (hu:(u:ℂ)∈ball 0 r) :
      Tendsto θ (𝓝[H] (u:ℂ)) (𝓝 (θ₀ u)) := by
    refine ((hθ₀.continuousAt (isOpen_ball.mem_nhds hu)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds hu)] with w hw hb
    exact (hθe ⟨hb,hw⟩).symm
  obtain ⟨ε,hε,hεr,hpos,hneg⟩ := collar_phase_order hr (hG.mono (ball_subset_ball hrR))
    (fun w hw=>hGr w (ball_subset_ball hrR hw)) hder ha hδ₀ hδzero hδarg hX
  refine ⟨α,δ,θ,hα,hδ,hδa,hθ,fun _ _=>rfl,?_,?_,ε,hε,?_⟩
  · simpa [hδzero] using hδlim 0 (by change (0:ℂ)∈ball 0 r;exact mem_ball_self hr)
  · simpa [hθzero] using hθlim 0 (by change (0:ℂ)∈ball 0 r;exact mem_ball_self hr)
  intro side u hu huε
  have huB : (u:ℂ)∈ball 0 r := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    exact huε.trans_le hεr
  have hReal : u∈Ioo (-r) r := abs_lt.1 (huε.trans_le hεr)
  have hθu := hθlim u huB
  rw [hSide u hReal] at hθu
  have hGarg : G u=cis (δ₀ u) := by
    rw [(hδarg _ huB).2,hGr _ (ball_subset_ball hrR huB) (by simp),Complex.ofReal_one,one_mul]
  have hGu : Tendsto (fun w=>e.jCoord s (F w-z)) (𝓝[H] (u:ℂ)) (𝓝 (cis (δ₀ u))) := by
    have hh : Tendsto G (𝓝[H] (u:ℂ)) (𝓝 (G (u:ℂ))) := (hG.continuousOn.continuousAt (isOpen_ball.mem_nhds (ball_subset_ball hrR huB))).tendsto.mono_left nhdsWithin_le_nhds
    rw [hGarg] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds (ball_subset_ball hrR huB))] with w hw hb
    exact (hGe ⟨hb,hw⟩).trans (hgEq hw)
  cases side with
  | left =>
    have huNeg : u<0 := by simpa [Side.ray,Side.sign] using hu
    have h := hneg u ⟨by linarith [abs_lt.1 huε],huNeg⟩
    have hs : δ₀ u+e.U s∈Ioo (-(e.X s)) 0 := by simpa [sub_neg_eq_add] using h
    simpa [α,Side.sign,if_neg (not_lt_of_gt hs.2)] using
      separated_corrected_bank_limit (p:=0) hk hX hmap hGu (hδlim u huB) hθu (Or.inr hs)
  | right =>
    have huPos : 0<u := by simpa [Side.ray,Side.sign] using hu
    have h := hpos u ⟨huPos,by linarith [abs_lt.1 huε]⟩
    have hs : δ₀ u+e.U s∈Ioo 0 (fullTurn-e.X s) := by simpa [sub_neg_eq_add] using h
    simpa [α,Side.sign,if_pos hs.1] using
      separated_corrected_bank_limit (p:=0) hk hX hmap hGu (hδlim u huB) hθu (Or.inl hs)

end IGBlueprint.Lib.N25_6
