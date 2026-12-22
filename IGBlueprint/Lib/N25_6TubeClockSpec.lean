import IGBlueprint.Lib.N25_6TubeClock
import IGBlueprint.Lib.N25_6FarMartingale

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 SW ChartPath ChartProc WinDet GapPath ChartAC
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow InteractingSLE.Sec7.PhaseSelFull

/-- The inverse safe clock reads exactly the clipped capacity. -/
theorem tubeClockM_tauCh {o : Opening} (cfg : TubeClockConfig o) (hz : 0<o.z.im)
    (r : Radial) (s : ℝ≥0) :
    tubeClockM cfg r (tubeTauCh cfg s r)=(min s (tubeStopCap cfg r):ℝ) := by
  have hε := tubeEps_pos (B:=cfg.bound) hz
  have hεπ := tubeEps_lt_pi (B:=cfg.bound) hz
  have hw := (continuous_wSafe o r).comp continuous_real_toNNReal
  have hT : 0≤(cfg.time r:ℝ) := (cfg.time r).2
  have huc : ContinuousOn (tubeClockM cfg r) (Icc 0 (cfg.time r:ℝ)) := fun t ht=>
    (hasDerivWithinAt_up hw hε hεπ hT ht).continuousWithinAt
  have hum : StrictMonoOn (tubeClockM cfg r) (Icc 0 (cfg.time r:ℝ)) :=
    (up_strictMonoOn (A0:=o.z.im) (y0:=o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
  have hnon : 0≤tubeClockM cfg r (cfg.time r) := by
    have h := hum.monotoneOn (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
    simpa [tubeClockM,up_zero] using h
  have hcap : (tubeStopCap cfg r:ℝ)=tubeClockM cfg r (cfg.time r) :=
    Real.coe_toNNReal _ hnon
  by_cases hle : s≤tubeStopCap cfg r
  · have hsI : (s:ℝ)∈Icc 0 (tubeClockM cfg r (cfg.time r)) :=
      ⟨s.2,hcap ▸ NNReal.coe_le_coe.2 hle⟩
    obtain ⟨h1,h2⟩ := invClock_spec hT huc up_zero hsI
    have hτ : (tubeTauCh cfg s r:ℝ)=invClock (tubeClockM cfg r) (cfg.time r:ℝ) (s:ℝ) := by
      unfold tubeTauCh
      rw [min_eq_right h1.2,max_eq_right h1.1,Real.coe_toNNReal _ h1.1]
    rw [hτ,h2,min_eq_left (NNReal.coe_le_coe.2 hle)]
  · have hle' := (not_le.1 hle).le
    rw [(tubeTauCh_eq_time_iff cfg hz s r).2 hle',min_eq_right (NNReal.coe_le_coe.2 hle'),hcap]

/-- On the actual continuous, correctly initialized radial path the
safe driver and the physical chart driver coincide at every real time. -/
theorem tube_safe_raw_driver {o : Opening} (cfg : TubeClockConfig o)
    (r : Radial) (hWc : Continuous r.W) (hVc : ∀ i,Continuous (r.V i)) (hW0 : r.W 0=o.a.w)
    (hz : 0<o.z.im)
    (hY : ∀ t∈Icc 0 (cfg.time r:ℝ),
      Yp (tubeEps o cfg.bound) o.pivot (fun s=>r.W s.toNNReal) t∈
        Icc (4*tubeEps o cfg.bound) (2*π-4*tubeEps o cfg.bound)) :
    let ε := tubeEps o cfg.bound
    let w : ℝ→ℝ := fun s=>r.W s.toNNReal
    let θ := θp (o.a.w+o.pivot) ε o.pivot w
    let A := Ap o.z.im ε o.pivot w
    let C := Cp o.z.im ε o.pivot w
    let u := up o.z.im ε o.pivot w
    tubeClockM cfg r=u ∧ tubeDrvM cfg r=chordDriver A C θ r.W u (cfg.time r:ℝ) := by
  intro ε w θ A C u
  have hw : wSafe o r=r.W := funext fun t=>by
    unfold wSafe;rw [if_pos ⟨⟨hWc,hVc⟩,hW0⟩]
  refine ⟨by unfold tubeClockM;rw [hw],?_⟩
  funext t
  unfold tubeDrvM
  rw [hw]
  have hT : 0≤(cfg.time r:ℝ) := (cfg.time r).2
  let v := max 0 (min (cfg.time r:ℝ) (invClock u (cfg.time r:ℝ) t))
  have hv : v∈Icc 0 (cfg.time r:ℝ) :=
    ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
  have hε : 0<ε := tubeEps_pos (B:=cfg.bound) hz
  have hYv := hY v hv
  have hinside : Yp ε o.pivot w v∈Icc ε (2*π-ε) := by
    exact ⟨by linarith [hYv.1],by linarith [hYv.2]⟩
  have hphase : o.a.w+o.pivot-w 0-o.pivot=2*π*((0:ℤ):ℝ) := by simp [w,hW0]
  have hzc : zc θ r.W v=Zp ε o.pivot w v :=
    zc_eq_of_inside (fun _ _=>rfl) hphase hv.1 hinside
  change A v * Zp ε o.pivot w v + C v = A v * zc θ r.W v + C v
  rw [hzc]

/-- The continuous real driver agrees with its nonnegative-time process
under the standard real path extension. -/
theorem tube_wpath {o : Opening} (cfg : TubeClockConfig o) (hz : 0<o.z.im)
    (x : DiskPair) :
    wpath (fun s x=>tubeDrvM cfg x.1 s) x=tubeDrvM cfg x.1 := by
  funext t
  by_cases ht : 0≤t
  · simp [wpath,Real.coe_toNNReal _ ht]
  · push_neg at ht
    have h0 : tubeDrvM cfg x.1 t=tubeDrvM cfg x.1 0 := by
      have hw := (continuous_wSafe o x.1).comp continuous_real_toNNReal
      have hT : 0≤(cfg.time x.1:ℝ) := (cfg.time x.1).2
      have hε := tubeEps_pos (B:=cfg.bound) hz
      have hεπ := tubeEps_lt_pi (B:=cfg.bound) hz
      have huc : ContinuousOn (tubeClockM cfg x.1) (Icc 0 (cfg.time x.1:ℝ)) := fun t ht=>
        (hasDerivWithinAt_up hw hε hεπ hT ht).continuousWithinAt
      have hum : StrictMonoOn (tubeClockM cfg x.1) (Icc 0 (cfg.time x.1:ℝ)) :=
        (up_strictMonoOn (A0:=o.z.im) (y0:=o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
      have hzero : invClock (tubeClockM cfg x.1) (cfg.time x.1:ℝ) 0=0 := by
        have h := invClock_clock hT huc hum up_zero (left_mem_Icc.2 hT)
        rwa [show tubeClockM cfg x.1 0=0 from up_zero] at h
      have htneg : invClock (tubeClockM cfg x.1) (cfg.time x.1:ℝ) t=t := by simp [invClock,ht]
      unfold tubeDrvM chD
      change _ * _ + _ = _ * _ + _
      simp only [show up o.z.im (tubeEps o cfg.bound) o.pivot
        (fun u=>wSafe o x.1 u.toNNReal)=tubeClockM cfg x.1 from rfl,htneg,hzero,min_eq_right (ht.le.trans hT),max_eq_left ht.le]
      rw [min_eq_right hT,max_self]
    simp [wpath,Real.toNNReal_of_nonpos ht.le,h0]

end IGBlueprint.Lib.N25_6
