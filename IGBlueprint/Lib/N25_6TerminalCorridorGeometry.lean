import QuantumZipper.Proofs.Complex.CaraBdry
import IGBlueprint.Lib.N5_4ObservationGeometry
import IGBlueprint.Lib.N5_4ObservationChart
import IGBlueprint.Lib.N25_6MappedShearedNest
import IGBlueprint.Lib.N25_6FiniteChartLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper N5_4 SupercriticalConformalCovariance
open InteractingSLE.WangWu (jordanIn JordanSides)

/-- The closure of one explicit buffered observation lies in the
next compact record, with exact contacts still in the same intervals. -/
theorem closure_observation_record (I : Set ℝ) (n : ℕ) :
    closure (points (observation I n))⊆innerRecord I (n+1) := by
  intro z hz
  have hB : z∈closedBall (0:ℂ) ((n:ℝ)+2) :=
    closure_minimal (fun w hw=>ball_subset_closedBall hw.1.1) isClosed_closedBall hz
  have hD : 1/((n:ℝ)+2)≤ infDist z (collarOpen I)ᶜ :=
    closure_minimal (fun w hw=>show 1/((n:ℝ)+2) ≤ infDist w (collarOpen I)ᶜ from le_of_lt hw.1.2)
      (isClosed_le continuous_const (continuous_infDist_pt (collarOpen I)ᶜ)) hz
  have hH : z∈Hbar := by
    have h : z∈closure {w:ℂ | 0<w.im} := closure_mono (observation_contacts I n).1 hz
    rw [Complex.closure_setOfPred_lt_im] at h
    exact h
  change z∈(closedBall (0:ℂ) ((n+1:ℕ)+1)∩
    {w|1/(((n+1:ℕ):ℝ)+1)≤ infDist w (collarOpen I)ᶜ})∩Hbar
  push_cast
  exact ⟨⟨by simpa [add_assoc,one_add_one_eq_two] using hB,by simpa [add_assoc,one_add_one_eq_two] using hD⟩,hH⟩

/-- A countably indexed two-ended comparison corridor with
genuine buffers at every real contact. A single finite record
contains the entire compact crossing and the observation admits
the auxiliary normalized chart used for the sheared cap family. -/
theorem terminal_corridor_geometry {A : Window} (hA : Greenian A)
    {f : ℂ→ℂ} {α : ℂ→ℝ} (hfd : DifferentiableOn ℂ f H)
    (hfi : InjOn f H) (hfm : MapsTo f H (points A)) (hα : Lift H f α)
    {I : Set ℝ} (hI : IsOpen I) (hIc : Iᶜ.Nonempty)
    (hgap : (1/2:ℝ)∉I)
    (hEscape : ∀ t∈I,∀ K⊆points A,IsCompact K→∀ᶠ z in 𝓝[H] (t:ℂ),f z∉K)
    (n : ℕ) (h₀ : (0:ℂ)∈innerRecord I n) (h₁ : (1:ℂ)∈innerRecord I n) :
    ∃ C : Corridor,C.f=f∧C.a=α∧C.x=0∧C.y=1∧C.fits A∧
      innerRecord I n∩H⊆points C.obs∧innerRecord I n⊆closure (points C.obs)∧
      C.contacts⊆I∧
      ∃ G : SphereMap,ContinuousOn G (closure half)∧InjOn G (closure half)∧
        G '' closure half=pt '' closure (points C.obs)∧G (pt 0)=pt 0∧
        IsConformalBijection (localCoord G) H (points C.obs)∧MapsTo G half half∧
        ∃ d>0,∃ b : ℂ→ℝ,Lift H (localCoord G) b∧
          (∀ t∈Ioo (-d) d,G (realPt t)=realPt (localCoord G t).re)∧
          StrictMonoOn (fun t:ℝ=>(localCoord G t).re) (Ioo (-d) d)∧
          (∀ t∈Ioo (-d) d,Tendsto b (𝓝[H] (t:ℂ)) (𝓝 0)) := by
  obtain ⟨V,Γ,hΓ,hV,hVo,hVobs,hVrec,hVcl,hVcol,hVbar,hVcontact⟩:=
    buffered_halfDisk_domain hI hIc n
  obtain ⟨W,Λ,hΛ,hW,hWo,hWobs,hWrec,hWcl,hWcol,hWbar,hWcontact⟩:=
    buffered_halfDisk_domain hI hIc (n+1)
  let C : Corridor := ⟨⟨W,hWo⟩,⟨V,hVo⟩,0,1,f,α⟩
  have hVR : IsRegion V := by rw [hV];exact ⟨(JordanSides hΓ).1,⟨(JordanSides hΓ).2.2.2.1,(JordanSides hΓ).2.1⟩⟩
  have hWR : IsRegion W := by rw [hW];exact ⟨(JordanSides hΛ).1,⟨(JordanSides hΛ).2.2.2.1,(JordanSides hΛ).2.1⟩⟩
  have hVH : V⊆H:=hVobs.trans (observation_contacts I n).1
  have hWH : W⊆H:=hWobs.trans (observation_contacts I (n+1)).1
  have hVC : IsCompact (closure V) := ((observation_contacts I n).2.1).of_isClosed_subset
    isClosed_closure (closure_mono hVobs)
  have hVbuf : closure V∩H⊆W := fun z hz=>hWrec
    ⟨closure_observation_record I n (closure_mono hVobs hz.1),hz.2⟩
  have hVW : V⊆W := fun z hz=>hVbuf ⟨subset_closure hz,hVH hz⟩
  have hcontacts : C.contacts⊆I := by
    intro t ht
    by_contra h;exact hVcontact t h ht
  have hContactNhd {x : ℝ} (hx : (x:ℂ)∈innerRecord I n) :
      x∈interior C.contacts := by
    obtain ⟨d,hd,hCol⟩:=hVcol x hx
    have hs : Ioo (x-d) (x+d)⊆C.contacts := by
      intro t ht
      have htB : (t:ℂ)∈ball (x:ℂ) d := by
        rw [mem_ball,show dist (t:ℂ) (x:ℂ)=|t-x| by rw [dist_eq_norm,←Complex.ofReal_sub,norm_real,Real.norm_eq_abs],abs_lt]
        constructor <;> linarith [ht.1,ht.2]
      change (t:ℂ)∈closure V
      apply closure_mono hCol
      exact isOpen_ball.inter_closure ⟨htB,by change (t:ℂ) ∈ closure {z : ℂ | 0 < z.im}; rw [Complex.closure_setOfPred_lt_im]; simp⟩
    exact mem_interior_iff_mem_nhds.2 (mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩) hs)
  have hFit : C.fits A := by
    refine ⟨hA,hWR,hWH,hVR,hVC,hVbuf,hVW,by norm_num,
      hContactNhd h₀,hContactNhd h₁,hfd.mono hWH,hfi.mono hWH,hfm.mono_left hWH,
      ⟨hα.1.mono hWH,fun _ hz=>hα.2 _ (hWH hz)⟩,?_⟩
    intro t ht
    have hWrec' : (t:ℂ)∈innerRecord I (n+1):=
      closure_observation_record I n (closure_mono hVobs ht)
    obtain ⟨r,hr,hCol⟩:=hWcol t hWrec'
    obtain ⟨d,hd,hdI⟩:=Metric.isOpen_iff.1 hI t (hcontacts ht)
    refine ⟨min r d,lt_min hr hd,(inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))).trans hCol,?_⟩
    intro u hu K hK hKc
    apply hEscape u (hdI _ ) K hK hKc
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hu.1,hu.2,min_le_right r d]
  obtain ⟨G,hGc,hGi,hGim,hG₀,hG,hGH,d,hd,b,hb,hGr,hGmono,hGarg⟩:=
    observation_chart (x:=1) hΓ hV hVo hVH zero_lt_one
      (hVcl h₀) (hVcl h₁) (hVcontact _ hgap) hVbar (hVcol 0 h₀) (hVcol 1 h₁)
  exact ⟨C,rfl,rfl,rfl,rfl,hFit,hVrec,hVcl,hcontacts,G,hGc,hGi,hGim,hG₀,hG,hGH,d,hd,b,hb,hGr,hGmono,hGarg⟩

end IGBlueprint.Lib.N25_6
