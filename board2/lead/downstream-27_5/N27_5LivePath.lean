import IGBlueprint.Lib.N27_5LiveSecants
import IGBlueprint.Lib.N29_1
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N22_1Clip

/-! Compact exits preserve the entire marked prefix. The live logarithm
is a coherent open initial interval of these prefixes, not an arbitrary
representative beyond a finite terminal clock. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5LivePath
open N22_1 N29_1

/-- Consecutive actual compact exits have strictly increasing
capacity times and preserve the earlier full marked prefix. -/
theorem consecutive_prefix {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hCons : Ray.consistent (exhauster U) γ)
    (hc : ∀ n,Continuous (γ n).η) (h0 : ∀ n,Tendsto (γ n).η atBot (𝓝 0)) (n : ℕ) :
    Ray.endTime U γ n<Ray.endTime U γ (n+1) ∧
      γ n=(γ (n+1)).absolute (Ray.endTime U γ n) := by
  let V := exhauster U n
  let W := exhauster U (n+1)
  let e := γ (n+1)
  have hV := (hEx.1 n).1.1
  have hVW := (hEx.1 n).2
  have hsub : points V⊆points W := subset_closure.trans hVW.2
  have hHit : ∃ t,e.η t∉points V := ⟨e.exitTime W,fun ht=>(hCons (n+1)).1.1 (hsub ht)⟩
  obtain ⟨hTime,hStop⟩ := exitRay_stopped_of_hit hV (hc (n+1)) (h0 (n+1)) hHit
  have hEq : e.exitRay V=γ n := (hCons n).2
  have ht : Ray.endTime U γ n=e.exitTime V := by
    rw [←hTime,hEq]
    rfl
  have hlt : e.exitTime V<e.exitTime W := by
    have hle : e.exitTime V≤e.exitTime W := by
      by_contra! h
      have hmem := hStop.2.1 (e.exitTime W) (h.trans_eq hTime.symm)
      change e.η (min (e.exitTime V) (e.exitTime W))∈points V at hmem
      rw [min_eq_right h.le] at hmem
      exact (hCons (n+1)).1.1 (hsub hmem)
    have hcl : e.η (e.exitTime V)∈closure (points V) := by
      have hcont := (hc (n+1)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a:=e.exitTime V) (s:=Iio (e.exitTime V)))
      apply isClosed_closure.mem_of_tendsto hcont
      filter_upwards [self_mem_nhdsWithin (s:=Iio (e.exitTime V))] with t ht'
      apply subset_closure
      have h := hStop.2.1 t (ht'.trans_eq hTime.symm)
      change e.η (min (e.exitTime V) t)∈points V at h
      rwa [min_eq_right ht'.le] at h
    apply lt_of_le_of_ne hle
    intro he
    rw [he] at hcl
    exact (hCons (n+1)).1.1 (hVW.2 hcl)
  refine ⟨?_,?_⟩
  · rw [ht]
    exact hlt
  · rw [ht]
    exact hEq.symm

/-- Every later stopped coordinate has the identical full marked prefix
through an earlier exit, with no new integer normalization. -/
theorem prefix_coherent {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hCons : Ray.consistent (exhauster U) γ)
    (hc : ∀ n,Continuous (γ n).η) (h0 : ∀ n,Tendsto (γ n).η atBot (𝓝 0))
    {n m : ℕ} (hnm : n≤m) : γ n=(γ m).absolute (Ray.endTime U γ n) := by
  have hmono : StrictMono (Ray.endTime U γ) := strictMono_nat_of_lt_succ (fun n=>(consecutive_prefix hEx hCons hc h0 n).1)
  induction m,hnm using Nat.le_induction with
  | base => exact (hCons n).1.2.2.symm
  | succ m hnm ih =>
    rw [ih,(consecutive_prefix hEx hCons hc h0 m).2,absolute_absolute,
      min_eq_right (hmono.monotone hnm)]

/-- The frozen chosen live coordinate agrees with any larger stopped
coordinate through the selected clock. -/
theorem atClock_eq_prefix {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hCons : Ray.consistent (exhauster U) γ)
    (hc : ∀ n,Continuous (γ n).η) (h0 : ∀ n,Tendsto (γ n).η atBot (𝓝 0))
    {n : ℕ} {t : ℝ} (ht : t≤Ray.endTime U γ n) :
    Ray.atClock U γ t=(γ n).absolute t := by
  let S := {i : ℕ | t≤Ray.endTime U γ i}
  have hS : S.Nonempty := ⟨n,ht⟩
  have hk : sInf S∈S := Nat.sInf_mem hS
  have hkN : sInf S≤n := Nat.sInf_le (s:=S) ht
  change (γ (sInf S)).absolute t=_
  rw [prefix_coherent hEx hCons hc h0 hkN,absolute_absolute,min_eq_right hk]

/-- The actual live clocks form a convex open initial interval, and
contain every sufficiently early clock. -/
theorem live_interval {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hCons : Ray.consistent (exhauster U) γ)
    (hc : ∀ n,Continuous (γ n).η) (h0 : ∀ n,Tendsto (γ n).η atBot (𝓝 0)) :
    Convex ℝ {t | Ray.live U γ t} ∧ IsOpen {t | Ray.live U γ t} ∧
      Iic (Ray.endTime U γ 0)⊆{t | Ray.live U γ t} := by
  have he : {t | Ray.live U γ t}=⋃ n, Iio (Ray.endTime U γ n) := by
    ext t
    constructor
    · rintro ⟨n,hn⟩
      exact mem_iUnion.2 ⟨n+1,hn.trans_lt (consecutive_prefix hEx hCons hc h0 n).1⟩
    · intro ht
      obtain ⟨n,hn⟩ := mem_iUnion.1 ht
      exact ⟨n,hn.le⟩
  refine ⟨?_,by rw [he];exact isOpen_iUnion (fun _=>isOpen_Iio),fun t ht=>⟨0,ht⟩⟩
  intro a ha b hb x y hx hy hxy
  obtain ⟨n,hn⟩ := ha
  obtain ⟨m,hm⟩ := hb
  have hmono : StrictMono (Ray.endTime U γ) := strictMono_nat_of_lt_succ (fun n=>(consecutive_prefix hEx hCons hc h0 n).1)
  refine ⟨max n m,?_⟩
  change x*a+y*b≤Ray.endTime U γ (max n m)
  have h1 := (mul_le_mul_of_nonneg_left (hn.trans (hmono.monotone (le_max_left n m))) hx)
  have h2 := (mul_le_mul_of_nonneg_left (hm.trans (hmono.monotone (le_max_right n m))) hy)
  calc
    _ ≤ x*Ray.endTime U γ (max n m)+y*Ray.endTime U γ (max n m) := add_le_add h1 h2
    _ = _ := by rw [←add_mul,hxy,one_mul]

/-- Once each genuine marked compact prefix has the actual simple log
lift and early-end normalization, the frozen entire live logarithm and
its secants inherit these properties. -/
theorem live_logSecants {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hCons : Ray.consistent (exhauster U) γ)
    (hc : ∀ n,Continuous (γ n).η) (h0 : ∀ n,Tendsto (γ n).η atBot (𝓝 0))
    (hLogC : ∀ n,ContinuousOn (γ n).tipLog (Iic (Ray.endTime U γ n)))
    (hLogI : ∀ n,InjOn (γ n).tipLog (Iic (Ray.endTime U γ n)))
    (hEarly : Tendsto (fun t=>((γ 0).tipLog t).re) atBot atBot) :
    let I := {t | Ray.live U γ t}
    let f (t : ℝ) := (Ray.atClock U γ t).tipLog t
    ContinuousOn f I ∧ InjOn f I ∧ liftedSecants I f (logSecants I f) ∧
      ∀ t∈I,∀ᶠ u in atBot,logSecants I f u t=Complex.arg (f t-f u) := by
  let I := {t | Ray.live U γ t}
  let f (t : ℝ) := (Ray.atClock U γ t).tipLog t
  obtain ⟨hI,hIo,hI0⟩ := live_interval hEx hCons hc h0
  have hmono : StrictMono (Ray.endTime U γ) := strictMono_nat_of_lt_succ (fun n=>(consecutive_prefix hEx hCons hc h0 n).1)
  have hEq (n : ℕ) (t : ℝ) (ht : t≤Ray.endTime U γ n) : f t=(γ n).tipLog t := by
    unfold f
    rw [atClock_eq_prefix hEx hCons hc h0 ht,tipLog_absolute le_rfl]
  have hfc : ContinuousOn f I := by
    intro t ht
    obtain ⟨n,hn⟩ := ht
    have ht' := hn.trans_lt (hmono (Nat.lt_succ_self n))
    have hN : Iic (Ray.endTime U γ (n+1))∈𝓝 t := Iic_mem_nhds ht'
    have hcont := ((hLogC (n+1)) t ht'.le).continuousAt hN
    have he : (γ (n+1)).tipLog=ᶠ[𝓝 t] f := hN.mono (fun v hv=>(hEq (n+1) v hv).symm)
    exact (hcont.congr_of_eventuallyEq he.symm).continuousWithinAt
  have hfi : InjOn f I := by
    intro u hu v hv he
    obtain ⟨n,hn⟩ := hu
    obtain ⟨m,hm⟩ := hv
    have hu' := hn.trans (hmono.monotone (le_max_left n m))
    have hv' := hm.trans (hmono.monotone (le_max_right n m))
    rw [hEq _ _ hu',hEq _ _ hv'] at he
    exact hLogI (max n m) hu' hv' he
  have hfEarly : Tendsto (fun t=>(f t).re) atBot atBot := by
    refine hEarly.congr' ?_
    filter_upwards [eventually_le_atBot (Ray.endTime U γ 0)] with t ht
    rw [hEq 0 t ht]
  exact ⟨hfc,hfi,N27_5LiveSecants.logSecants_spec_on hI ⟨Ray.endTime U γ 0,hI0⟩ hfc hfi hfEarly⟩

end IGBlueprint.Lib.N27_5LivePath

#print axioms IGBlueprint.Lib.N27_5LivePath.consecutive_prefix
#print axioms IGBlueprint.Lib.N27_5LivePath.prefix_coherent
#print axioms IGBlueprint.Lib.N27_5LivePath.atClock_eq_prefix
#print axioms IGBlueprint.Lib.N27_5LivePath.live_interval
#print axioms IGBlueprint.Lib.N27_5LivePath.live_logSecants
