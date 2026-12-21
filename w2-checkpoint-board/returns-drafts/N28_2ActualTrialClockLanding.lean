import IGBlueprint.Lib.N28_2MappedPrefixClocks
import IGBlueprint.Lib.N28_2TrialClockFull

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The actual compact-level marked chart transports of a confined
wall trial determine one coherent prelanding physical clock and
an actual live first landing in the larger helper. The selected
physical seed remains the original fixed label. -/
theorem actual_trial_clock_landing {C W : Window} {b γ d : Ray}
    (hC : Exhausts C (exhauster C)) (hW : Exhausts W (exhauster W))
    (hb : Ray.consistent (exhauster C) b) (hγ : Ray.consistent (exhauster W) γ)
    (hg : ∀ n,(b n).geometricTo (Ray.endTime C b n))
    (hγg : ∀ n,(γ n).geometricTo (Ray.endTime W γ n))
    (hγc : ∀ n,Continuous (γ n).η)
    (t : ℕ→ℝ) (σ : ℕ→ℝ≃oℝ)
    (hPrefix : ∀ n,∃ m,t n≤Ray.endTime W γ m ∧ d n=(γ m).absolute (t n))
    (hCut : ∀ n,σ n (Ray.endTime C b n)=t n)
    (F : ℂ→ℂ) (hF0 : F 0=0)
    (hMap : ∀ n u,u≤Ray.endTime C b n → (d n).η (σ n u)=F ((b n).η u))
    {A K : Set ℂ} (hK : IsCompact K) (hKW : K⊆points W) (hAK : A⊆K)
    (hConf : ∀ n,F '' (b n).trace (Ray.endTime C b n)⊆A)
    {x : ℂ} (hx : x∉A)
    (hLimit : Tendsto (fun n=>F ((b n).η (Ray.endTime C b n))) atTop (𝓝 x)) :
    let I := {u|Ray.live C b u}
    ∃ j T r,T<Ray.endTime W γ j ∧ (γ j).η T=x ∧
      (∀ u<T,(γ j).η u∈A ∧ Ray.live W γ u) ∧
      StrictMonoOn r I ∧ Tendsto r (late I) (𝓝[<] T) ∧
      (∀ n u,u≤Ray.endTime C b n → r u=σ n u) ∧
      (∀ n,σ n (Ray.endTime C b n)<T) ∧
      Tendsto (fun n=>σ n (Ray.endTime C b n)) atTop (𝓝 T) ∧
      ContinuousOn r I ∧ Tendsto r atBot atBot ∧
      (∀ s∈I,∀ v∈Ioo (r s) T,∃ u∈I,s<u ∧ r u=v) ∧
      ∀ u∈I,Ray.live W γ (r u) ∧
        (Ray.atClock W γ (r u)).η (r u)=F ((Ray.atClock C b u).η u) := by
  intro I
  obtain ⟨hAgree,ht,hTrace,hRead⟩ := compatible_mapped_prefix_clocks
    hC hW hb hγ hg hγg t σ hPrefix hCut F hF0 hMap
  have hPref (n : ℕ) : ∃ m,t n≤Ray.endTime W γ m ∧ (γ m).trace (t n)⊆A := by
    obtain ⟨m,hm,hEq⟩ := hPrefix n
    have h := hConf n
    rw [←hTrace n,hEq,N22_1.trace_absolute,min_self] at h
    exact ⟨m,hm,h⟩
  have hLim : Tendsto (fun n=>(Ray.atClock W γ (t n)).η (t n)) atTop (𝓝 x) := by
    refine hLimit.congr (fun n=>?_)
    have he := (hRead n _ le_rfl).2
    rw [hCut n] at he
    exact he.symm
  obtain ⟨j,T,hT,hEnd,_,hBefore,hBelow,hTimeLim⟩ :=
    mapped_trial_first_landing hW hγ hγc hK hKW hAK t ht hPref hx hLim
  have hτ : StrictMono (Ray.endTime C b) :=
    strictMono_nat_of_lt_succ (exitTime_strict_next hC hb hg)
  have hBelow' (n : ℕ) : σ n (Ray.endTime C b n)<T := by rw [hCut];exact hBelow n
  have hTimeLim' : Tendsto (fun n=>σ n (Ray.endTime C b n)) atTop (𝓝 T) := by
    simpa only [hCut] using hTimeLim
  obtain ⟨r,hr,hrEq,_,hrLim⟩ := trial_clock_glue (Ray.endTime C b) hτ σ hAgree T hBelow' hTimeLim'
  obtain ⟨hrC,hr0,hrOnto⟩ := glued_clock_full hτ hrEq hTimeLim'
  refine ⟨j,T,r,hT,hEnd,hBefore,hr,hrLim,hrEq,hBelow',hTimeLim',hrC,hr0,hrOnto,?_⟩
  have hMonC (n : ℕ) : points (exhauster C n)⊆points (exhauster C (n+1)) :=
    subset_closure.trans (hC.1 n).2.2
  rintro u ⟨n,hn⟩
  rw [hrEq n u hn,selected_absolute_exit hMonC hb hn]
  simpa [PlaneRay.absolute] using hRead n u hn

end IGBlueprint.Lib.N28_2
