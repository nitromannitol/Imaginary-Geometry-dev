import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N7_1Curve

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace IGBlueprint.Lib.N59_2
open IGBlueprint.Lib.N4_3Rep
local notation "I" => unitInterval

/-- The normalized representative of the image of a simple curve remains
simple under an injective continuous map. -/
theorem map_simple {A : Curve} (hA : A.Simple) {f : Sph→Sph}
    (hf : Continuous f) (hi : Injective f) : (A.map f).Simple := by
  let F := f ∘ A.run
  have hF : ContinuousOn F I := hf.comp_continuousOn (N1_2.continuousOn_run A)
  let p := N5_2.rawOf F
  have hp : ∀ u : I,p u=F u := N1_2.ofFun_spec hF
  have hpI : Injective p := by
    intro u v huv
    apply Subtype.ext
    exact hA u.2 v.2 (hi ((hp u).symm.trans (huv.trans (hp v))))
  have hL : 0<Curve.clock p 1 := by
    rcases (clock_nonneg p 1).lt_or_eq with h|h
    · exact h
    · have he := eq_of_clock_eq p (zero_le_one : (0:I)≤1) (by rw [clock_zero,←h])
      exact (zero_ne_one (hpI he)).elim
  intro s hs t ht he
  obtain ⟨u,hu⟩ := Phi_surj p hL ⟨s,hs⟩
  obtain ⟨v,hv⟩ := Phi_surj p hL ⟨t,ht⟩
  have hu' := N5_2.run_Phi hF hL u
  have hv' := N5_2.run_Phi hF hL v
  change (A.map f).run (Phi p u : ℝ)=F u at hu'
  change (A.map f).run (Phi p v : ℝ)=F v at hv'
  rw [hu] at hu'
  rw [hv] at hv'
  have he' : p u=p v := (hp u).trans (hu'.symm.trans (he.trans (hv'.trans (hp v).symm)))
  have huv : u=v := hpI he'
  exact congrArg Subtype.val (hu.symm.trans ((congrArg (Phi p) huv).trans hv))

/-- The start and finish of a continuously mapped compact trace are its
actual mapped endpoints. -/
theorem map_endpoints {A : Curve} {f : SphereMap} (hf : ContinuousOn f A.trace) :
    (A.map f).start=f A.start ∧ (A.map f).finish=f A.finish := by
  let p := N17_2Chart.comp f A.rep hf (fun u => N17_2Chart.rep_mem_trace A u)
  have hm : A.map f=Curve.ofRaw p := N17_2Chart.map_eq
    (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run A)) subset_rfl hf
  rw [hm,N4_3Rep.start_ofRaw,N4_3Rep.finish_ofRaw]
  constructor
  · change f (A.rep 0)=f (A.run 0)
    exact congrArg f (N1_2.run_eq_rep A 0).symm
  · change f (A.rep 1)=f (A.run 1)
    exact congrArg f (N1_2.run_eq_rep A 1).symm

/-- Under global injectivity, the interior trace also maps exactly. -/
theorem map_openTrace {A : Curve} (hA : A.Simple) {f : Sph→Sph}
    (hf : Continuous f) (hi : Injective f) : (A.map f).openTrace=f '' A.openTrace := by
  have hs := map_simple hA hf hi
  obtain ⟨h0,h1⟩ := map_endpoints hf.continuousOn
  have htrace (c : Curve) (hc : c.Simple) : c.openTrace=c.trace\{c.start,c.finish} := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩,?_⟩
      rintro (h|h)
      · exact ht.1.ne' (hc ⟨ht.1.le,ht.2.le⟩ unitInterval.zero_mem h)
      · exact ht.2.ne (hc ⟨ht.1.le,ht.2.le⟩ unitInterval.one_mem h)
    · rintro ⟨⟨t,ht,rfl⟩,h⟩
      refine ⟨t,⟨lt_of_le_of_ne ht.1 (fun he => h (Or.inl (by rw [←he];rfl))),
        lt_of_le_of_ne ht.2 (fun he => h (Or.inr (by rw [he];rfl)))⟩,rfl⟩
  rw [htrace (A.map f) hs,htrace A hA,N7_1C.trace_map A hf,h0,h1,image_sdiff hi]
  simp

end IGBlueprint.Lib.N59_2
