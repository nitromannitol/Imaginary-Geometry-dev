import IGBlueprint.Lib.N25_6GroundedCollars
import IGBlueprint.Lib.N25_6TerminalCorridorGeometry
import IGBlueprint.Lib.N25_6Tested

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped N25Bank
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N22_1 N5_4 LQGMetric

/-- All compact crossings of a fixed finite chart are covered by a
countable family of matched actual corridors, using a single grounded
harmonic representative on the fixed proper residual. -/
theorem grounded_corridor_family {U A : Window} {e : PlaneRay} {s k : ℝ} (hk : flowing k)
    (hU : Greenian U) (hA : Greenian A) (hAU : A≤U)
    (hRes : points A=points U\e.trace s)
    (hK : IsCompact (e.trace s)) (hKU : e.trace s⊆points U)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    {M : Fld U} (hM : e.grounded (Seed.flow k 0 0) m s M)
    {f : ℂ→ℂ} {α : ℂ→ℝ} (hfd : DifferentiableOn ℂ f H) (hfi : InjOn f H)
    (hfm : MapsTo f H (points A)) (hα : Lift H f α)
    (hf₀ : f 0∈e.trace s) (hf₁ : f 1∉points U)
    {R hL hR a : ℝ} (hRpos : 0<R)
    (hBoundary₀ : ∀ t∈Ioo (-R) R,f t∈e.trace s∧
      Tendsto f (𝓝[H] (t:ℂ)) (𝓝 (f t)))
    (hBoundary₁ : ∀ t∈Ioo (1-R) (1+R),f t∉points U∧
      Tendsto f (𝓝[H] (t:ℂ)) (𝓝 (f t)))
    (hLaunchL : ∀ t∈Ioo (-R) 0,Tendsto
      (fun z=>e.mean (Seed.flow k 0 0) s (f z)-chi k*α z)
      (𝓝[H] (t:ℂ)) (𝓝 (-lam k)))
    (hLaunchR : ∀ t∈Ioo 0 R,Tendsto
      (fun z=>e.mean (Seed.flow k 0 0) s (f z)-chi k*α z)
      (𝓝[H] (t:ℂ)) (𝓝 (lam k)))
    (hReceiveL : ∀ t∈Ioo (1-R) 1,Tendsto (fun z=>m (f z)-chi k*α z)
      (𝓝[H] (t:ℂ)) (𝓝 (hL-chi k*a)))
    (hReceiveR : ∀ t∈Ioo 1 (1+R),Tendsto (fun z=>m (f z)-chi k*α z)
      (𝓝[H] (t:ℂ)) (𝓝 (hR-chi k*a)))
    (hBound₀ : ∃ B : ℝ,∀ᶠ z in 𝓝[H] (0:ℂ),
      |e.mean (Seed.flow k 0 0) s (f z)-chi k*α z|≤B)
    (hBound₁ : ∃ B : ℝ,∀ᶠ z in 𝓝[H] (1:ℂ),|m (f z)-chi k*α z|≤B) :
    ∃ g : ℂ→ℝ,Harmonic (points A) g∧Represents M (points A) g∧
      ∃ r : ℝ,0<r∧r<1/2∧
      let I:= Ioo (-r) r ∪ Ioo (1-r) (1+r)
      ∀ n : ℕ,(0:ℂ)∈innerRecord I n→(1:ℂ)∈innerRecord I n→
        ∃ C : Corridor,C.f=f∧C.a=α∧C.x=0∧C.y=1∧C.fits A∧
          C.comparison A k (terminalWord k hL hR a) g∧
          innerRecord I n∩H⊆points C.obs∧innerRecord I n⊆closure (points C.obs)∧
          ∃ G : SphereMap,ContinuousOn G (closure half)∧InjOn G (closure half)∧
            G '' closure half=pt '' closure (points C.obs)∧G (pt 0)=pt 0∧
            SupercriticalConformalCovariance.IsConformalBijection (localCoord G) H (points C.obs)∧MapsTo G half half∧
            ∃ d>0,∃ b : ℂ→ℝ,Lift H (localCoord G) b∧
              (∀ t∈Ioo (-d) d,G (realPt t)=realPt (localCoord G t).re)∧
              StrictMonoOn (fun t:ℝ=>(localCoord G t).re) (Ioo (-d) d)∧
              (∀ t∈Ioo (-d) d,Tendsto b (𝓝[H] (t:ℂ)) (𝓝 0)) := by
  have h0 : (0:ℝ)∈Ioo (-R) R:=⟨by linarith,hRpos⟩
  have h1 : (1:ℝ)∈Ioo (1-R) (1+R):=⟨by linarith,by linarith⟩
  obtain ⟨ψ,hψ,R₀,hR₀,R₁,hR₁,hPlateau₀,hPlateau₁⟩:=
    terminal_common_plateau hK hKU hf₀ hf₁ (hBoundary₀ 0 h0).2 (hBoundary₁ 1 h1).2
  let r:=min (min R (1/4)) (min R₀ R₁)
  have hr : 0<r := lt_min (lt_min hRpos (by norm_num)) (lt_min hR₀ hR₁)
  have hrR : r≤R := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀ : r≤R₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁ : r≤R₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hrsmall : r<1/2 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right R (1/4))) (by norm_num)
  have hb₀ (t:ℝ) (ht:t∈Ioo (-r) r) : t∈Ioo (-R) R :=
    ⟨by linarith [ht.1],ht.2.trans_le hrR⟩
  have hb₁ (t:ℝ) (ht:t∈Ioo (1-r) (1+r)) : t∈Ioo (1-R) (1+R) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hBank₀ : BankChartHyp[points A,r,f] := by
    apply bank_chart_of_boundary hr (hfd.mono inter_subset_left) (hfi.mono inter_subset_left)
      (hfm.mono_left inter_subset_left)
    · intro t ht
      exact (hBoundary₀ t (hb₀ t ht)).2.mono_left (nhdsWithin_mono _ inter_subset_left)
    · intro t ht hAt
      exact (hRes ▸ hAt).2 (hBoundary₀ t (hb₀ t ht)).1
  let F (z:ℂ):=f (z+1)
  have hFmap : MapsTo (fun z:ℂ=>z+1) H H:=by
    intro z hz
    change 0<(z+1).im
    simpa using (show 0<z.im from hz)
  have hBank₁ : BankChartHyp[points A,r,F] := by
    apply bank_chart_of_boundary hr
      ((hfd.comp (differentiable_id.add_const 1).differentiableOn hFmap).mono inter_subset_left)
      ((hfi.comp (fun _ _ _ _ h=>add_right_cancel h) hFmap).mono inter_subset_left)
      ((hfm.comp hFmap).mono_left inter_subset_left)
    · intro t ht
      have ht' : t+1∈Ioo (1-R) (1+R):=hb₁ _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have hT : Tendsto (fun z:ℂ=>z+1) (𝓝[halfDisk r] (t:ℂ)) (𝓝[H] ((t+1:ℝ):ℂ)) := by
        apply tendsto_nhdsWithin_iff.2
        refine ⟨?_,(eventually_mem_nhdsWithin (s:=halfDisk r) (a:=(t:ℂ))).mono
          (fun _ hz=>hFmap hz.1)⟩
        have h1 := (show Continuous (fun z:ℂ=>z+1) by fun_prop).tendsto (t:ℂ)
        simpa using h1.mono_left (nhdsWithin_le_nhds (s:=halfDisk r))
      simpa [F] using (hBoundary₁ (t+1) ht').2.comp hT
    · intro t ht hAt
      have ht' : t+1∈Ioo (1-R) (1+R):=hb₁ _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
      exact (hBoundary₁ _ ht').1 (hAU (by
        have h := hAt
        simp only [Function.comp_apply,id_eq] at h
        rw [Complex.ofReal_add,Complex.ofReal_one]
        exact h))
  obtain ⟨g,hg,hRep,hOdd₀,hOdd₁⟩ := grounded_common_banks (Seed.flow k 0 0) s
    hU.1 hU.2 hAU hRes hm hK hKU hψ hM
  have hpot₀ := hOdd₀ hBank₀ (by
    rintro _ ⟨z,hz,rfl⟩
    exact hPlateau₀ z ⟨hz.1,ball_subset_ball hr₀ hz.2⟩)
  have hpot₁ := hOdd₁ hBank₁ (by
    rintro _ ⟨z,hz,rfl⟩
    exact hPlateau₁ z ⟨hz.1,ball_subset_ball hr₁ hz.2⟩)
  let I:=Ioo (-r) r ∪ Ioo (1-r) (1+r)
  have hI : IsOpen I:=isOpen_Ioo.union isOpen_Ioo
  have hgap : (1/2:ℝ)∉I:=by
    rintro (h|h) <;> linarith [h.1,h.2]
  have hEscape (t:ℝ) (ht:t∈I) (K:Set ℂ) (hKA:K⊆points A) (hKc:IsCompact K) :
      ∀ᶠ z in 𝓝[H] (t:ℂ),f z∉K := by
    rcases ht with ht|ht
    · obtain ⟨hmem,hlim⟩:=hBoundary₀ t (hb₀ t ht)
      exact hlim.eventually (hKc.isClosed.isOpen_compl.mem_nhds
        (fun h=>(hRes ▸ hKA h).2 hmem))
    · obtain ⟨hmem,hlim⟩:=hBoundary₁ t (hb₁ t ht)
      exact hlim.eventually (hKc.isClosed.isOpen_compl.mem_nhds (fun h=>hmem (hAU (hKA h))))
  refine ⟨g,hg,hRep,r,hr,hrsmall,?_⟩
  intro I n h0n h1n
  obtain ⟨C,hCf,hCa,hCx,hCy,hFit,hObs,hCl,hCont,G,hG⟩:=
    terminal_corridor_geometry hA hfd hfi hfm hα hI ⟨1/2,hgap⟩ hgap hEscape n h0n h1n
  have hMatch : C.matched k (terminalWord k hL hR a) g := by
    apply grounded_terminal_match hk.1 hFit hg hr hr hrsmall hrsmall le_rfl le_rfl hCont
    · simpa [hCf] using hpot₀
    · simpa [F,hCf] using hpot₁
    · intro t ht;rw [hCf,hCa];exact hLaunchL t ⟨by linarith [ht.1],ht.2⟩
    · intro t ht;rw [hCf,hCa];exact hLaunchR t ⟨ht.1,ht.2.trans_le hrR⟩
    · intro t ht;rw [hCf,hCa];exact hReceiveL t ⟨by linarith [ht.1],ht.2⟩
    · intro t ht;rw [hCf,hCa];exact hReceiveR t ⟨ht.1,by linarith [ht.2]⟩
    · simpa [hCf,hCa] using hBound₀
    · simpa [hCf,hCa] using hBound₁
  have hCmp:=corridor_comparison k hk C A (terminalWord k hL hR a) g hFit
    (terminalWord_ordered _ _ _ _) hg hMatch
  exact ⟨C,hCf,hCa,hCx,hCy,hFit,hCmp,hObs,hCl,G,hG⟩

end IGBlueprint.Lib.N25_6
