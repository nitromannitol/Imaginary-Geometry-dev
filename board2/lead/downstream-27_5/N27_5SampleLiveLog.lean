import IGBlueprint.Lib.N27_5MarkedLogLaw

/-! The actual sampled marked traversal has a continuous simple log
path on its own live initial interval. This is a common deterministic
output for the plane and proper marginal experiments. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N27_5SampleLiveLog
open N29_1 N27_5LivePath N27_5MarkedLogLaw N27_5LiveSecants

/-- Actual live log geometry and the frozen negative-end normalized
secants, all referring to the original sampled ray. -/
def LiveLogGood (U : Window) (γ : Ray) : Prop :=
  let I := {t | Ray.live U γ t}
  let f := Ray.logPath U γ
  Convex ℝ I ∧ IsOpen I ∧ ContinuousOn f I ∧ InjOn f I ∧
    (∀ t∈I,Complex.exp (f t)=(Ray.atClock U γ t).η t) ∧
    liftedSecants I f (logSecants I f) ∧
    ∀ t∈I,∀ᶠ u in atBot,logSecants I f u t=Complex.arg (f t-f u)

/-- Coherent genuine compact prefixes give the common live geometry. -/
theorem liveLogGood_of_prefixes {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hCons : Ray.consistent (exhauster U) γ)
    (hG : ∀ n,PrefixLogGood (γ n) (Ray.endTime U γ n)) : LiveLogGood U γ := by
  have hc (n : ℕ) := (hG n).1
  have h0 (n : ℕ) := (hG n).2.1
  obtain ⟨hI,hIo,_⟩ := live_interval hEx hCons hc h0
  obtain ⟨hfc,hfi,hsec,hn⟩ := live_logSecants hEx hCons hc h0
    (fun n=>(hG n).2.2.1) (fun n=>(hG n).2.2.2.1) (hG 0).2.2.2.2.2
  refine ⟨hI,hIo,hfc,hfi,?_,hsec,hn⟩
  intro t ht
  obtain ⟨n,hn⟩ := ht
  change Complex.exp ((Ray.atClock U γ t).tipLog t)=(Ray.atClock U γ t).η t
  rw [atClock_eq_prefix hEx hCons hc h0 hn,tipLog_absolute le_rfl]
  change Complex.exp ((γ n).tipLog t)=(γ n).η (min t t)
  rw [min_self]
  exact (hG n).2.2.2.2.1 t hn

/-- A plane sample is almost surely the actual full marked entrance
sequence, with a possibly sample-dependent integer; the live log
geometry is invariant under this genuine deck translation. -/
theorem ae_plane_sample_live_log {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {p : Seed} (hp : p.good) (hq : p.q<4) (hU : b.U=⊤)
    {θ : ℝ} {z₀ : ℂ} {h : Ω→Fld b.U} {γ : Ω→Ray}
    (hs : RaySample b p P z₀ θ h γ) : ∀ᵐ ω∂P,LiveLogGood (around b.U z₀) (γ ω) := by
  obtain ⟨-, -, hLaw⟩ := hs
  simp only [hU,if_true] at hLaw
  obtain ⟨e,hE,hγ⟩ := hLaw
  have h := ae_entrance_fst hp (ae_marked_logProps hp hq)
  rw [←hE.2] at h
  have hGood := ae_of_ae_map hE.1 h
  have hAround : around b.U z₀=⊤ := by simp [around,hU]
  rw [hAround]
  filter_upwards [hGood,hγ] with ω hw hr
  obtain ⟨j,_,he⟩ := hr
  rw [he]
  have hLog := hw.2.1
  have hC := hw.2.2
  have hI : {t | Ray.live ⊤ ((e ω).addIndex j).sequence t}=univ := live_set_sequence hLog.toTipProps j
  have hEq : Ray.logPath ⊤ ((e ω).addIndex j).sequence=deck j∘(e ω).tipLog := by
    funext t
    exact logPath_sequence hLog.toTipProps j t
  unfold LiveLogGood
  dsimp only
  rw [hI,hEq]
  have hd : Continuous (deck j) := by unfold deck;fun_prop
  have hfc := (hd.comp hC).continuousOn
  have hfi : InjOn (deck j∘(e ω).tipLog) univ := by
    intro a ha b hb he
    change deck j ((e ω).tipLog a)=deck j ((e ω).tipLog b) at he
    rw [deck,deck] at he
    exact injective_tipLog hLog hC (add_right_cancel he)
  have hEarly : Tendsto (fun t=>(deck j ((e ω).tipLog t)).re) atBot atBot := by
    simp_rw [re_deck]
    exact tendsto_re_tipLog_atBot hLog
  have hSec := logSecants_spec_on convex_univ ⟨0,subset_univ _⟩ hfc hfi hEarly
  refine ⟨convex_univ,isOpen_univ,hfc,hfi,?_,hSec⟩
  intro t ht
  change Complex.exp (deck j ((e ω).tipLog t))=(Ray.atClock ⊤ ((e ω).addIndex j).sequence t).η t
  rw [exp_deck,exp_tipLog (hLog.tip t) (hLog.ne t)]
  -- The selected actual record is a clip of the same entrance ray.
  let n := sInf {i | t≤Ray.endTime ⊤ ((e ω).addIndex j).sequence i}
  have hLive : Ray.live ⊤ ((e ω).addIndex j).sequence t := by
    change t∈{t | Ray.live ⊤ ((e ω).addIndex j).sequence t}
    rw [hI]
    exact mem_univ _
  have hT : t≤Ray.endTime ⊤ ((e ω).addIndex j).sequence n := Nat.sInf_mem (live_sequence hLog.toTipProps j t)
  rw [endTime_sequence hLog.toTipProps j] at hT
  change (e ω).η t=(e ω).η (min ((e ω).exitTime (exhauster ⊤ n)) (min t t))
  rw [min_self,min_eq_right hT]

/-- The actual proper sample has the simultaneous compact marked
prefixes and consistency on its original maximal marginal. -/
theorem ae_proper_sample_prefixes {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {p : Seed} {z : ℂ} {θ : ℝ} {h : Ω→Fld b.U} {γ : Ω→Ray}
    (hU : b.U≠⊤) (hs : RaySample b p P z θ h γ)
    (hMax : Maximal p (around b.U z) (fun w=>b.m (w+z)+θ*p.σ) (exhauster (around b.U z))
      (maximal p (around b.U z) (fun w=>b.m (w+z)+θ*p.σ)))
    (hGood : ∀ n,∀ᵐ y∂exitJoint p (fun w=>b.m (w+z)+θ*p.σ) (exhauster (around b.U z) n) (around b.U z),
      PrefixLogGood y.1 (y.1.exitTime (exhauster (around b.U z) n))) :
    ∀ᵐ ω∂P,Ray.consistent (exhauster (around b.U z)) (γ ω) ∧
      ∀ n,PrefixLogGood (γ ω n) (Ray.endTime (around b.U z) (γ ω) n) := by
  let U := around b.U z
  let m := fun w=>b.m (w+z)+θ*p.σ
  obtain ⟨-, -, hLaw⟩ := hs
  simp only [hU,if_false] at hLaw
  change HasLawOn P (fun ω=>(γ ω,moveField U z (θ*p.σ) (h ω))) (maximal p U m) at hLaw
  have hCon : ∀ᵐ ω∂P,Ray.consistent (exhauster U) (γ ω) := by
    have h := hMax.2.1
    rw [←hLaw.2] at h
    exact ae_of_ae_map hLaw.1 h
  have hEach (n : ℕ) : ∀ᵐ ω∂P,PrefixLogGood (γ ω n) (Ray.endTime U (γ ω) n) := by
    obtain ⟨hm,he⟩ := hMax.2.2 n
    have h := hGood n
    rw [←he] at h
    have h' := ae_of_ae_map hm h
    rw [←hLaw.2] at h'
    exact ae_of_ae_map hLaw.1 h'
  exact hCon.and (ae_all_iff.2 hEach)

/-- The actual proper sample inherits the live geometry from its
original compact-exit marginals and their consistency, with the full
marked-lift witness used in every compact marginal. -/
theorem ae_proper_sample_live_log {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {p : Seed} {z : ℂ} {θ : ℝ} {h : Ω→Fld b.U} {γ : Ω→Ray}
    (hU : b.U≠⊤) (hs : RaySample b p P z θ h γ)
    (hEx : Exhausts (around b.U z) (exhauster (around b.U z)))
    (hMax : Maximal p (around b.U z) (fun w=>b.m (w+z)+θ*p.σ) (exhauster (around b.U z))
      (maximal p (around b.U z) (fun w=>b.m (w+z)+θ*p.σ)))
    (hGood : ∀ n,∀ᵐ y∂exitJoint p (fun w=>b.m (w+z)+θ*p.σ) (exhauster (around b.U z) n) (around b.U z),
      PrefixLogGood y.1 (y.1.exitTime (exhauster (around b.U z) n))) :
    ∀ᵐ ω∂P,LiveLogGood (around b.U z) (γ ω) := by
  exact (ae_proper_sample_prefixes hU hs hMax hGood).mono fun ω hω=>
    liveLogGood_of_prefixes hEx hω.1 hω.2

end IGBlueprint.Lib.N27_5SampleLiveLog

#print axioms IGBlueprint.Lib.N27_5SampleLiveLog.liveLogGood_of_prefixes
#print axioms IGBlueprint.Lib.N27_5SampleLiveLog.ae_plane_sample_live_log
#print axioms IGBlueprint.Lib.N27_5SampleLiveLog.ae_proper_sample_live_log

#print axioms IGBlueprint.Lib.N27_5SampleLiveLog.ae_proper_sample_prefixes
