import IGBlueprint.Lib.N25_6SlitTubeComponent
import IGBlueprint.Lib.N25_6LaunchReflection
import IGBlueprint.Lib.N4_6ReflectedInverse
import InteractingSLE.Foundations.Complex.RiemannMap

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper QuantumZipper.CA SupercriticalConformalCovariance

/-- The disk coordinate of a conformal bijection tends in modulus to
one at every finite boundary point. Compact inverse images of smaller
closed disks provide the proof, independently of prime-end regularity. -/
theorem disk_norm_at_boundary {U : Set ℂ} {ψ F : ℂ→ℂ}
    (hψ : IsConformalBijection ψ U (ball (0:ℂ) 1))
    (hF : ContinuousOn F (ball (0:ℂ) 1))
    (hFleft : ∀ z∈U,F (ψ z)=z) (hFmap : MapsTo F (ball (0:ℂ) 1) U)
    {p : ℂ} (hp : p∉U) :
    Tendsto (fun z=>‖ψ z‖) (𝓝[U] p) (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases hneg : a<0
    · exact Filter.Eventually.of_forall fun z=>hneg.trans_le (norm_nonneg _)
    have ha0 : 0≤a := le_of_not_gt hneg
    let K := F '' closedBall (0:ℂ) a
    have hsub : closedBall (0:ℂ) a⊆ball 0 1 := closedBall_subset_ball ha
    have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (hF.mono hsub)
    have hpK : p∉K := fun ⟨w,hw,he⟩=>hp (he ▸ hFmap (hsub hw))
    have hev : ∀ᶠ z in 𝓝[U] p,z∉K :=
      mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hpK)
    filter_upwards [hev,self_mem_nhdsWithin] with z hzK hzU
    by_contra! hle
    exact hzK ⟨ψ z,mem_closedBall_zero_iff.2 hle,hFleft z hzU⟩
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (mem_ball_zero_iff.1 (hψ.2.mapsTo hz)).trans hb

/-- A protected genuine analytic collar of a possibly slit simply
connected domain gives a reflected disk-coordinate map and a
nonzero angular derivative at the original marked boundary point. -/
theorem disk_reflected_collar {U : Set ℂ} {ψ F J : ℂ→ℂ} {r : ℝ}
    (hr : 0<r) (hψ : IsConformalBijection ψ U (ball (0:ℂ) 1))
    (hF : ContinuousOn F (ball (0:ℂ) 1))
    (hFleft : ∀ z∈U,F (ψ z)=z) (hFmap : MapsTo F (ball (0:ℂ) 1) U)
    (hJ : DifferentiableOn ℂ J (ball 0 r)) (hJi : InjOn J (ball 0 r))
    (hJmap : MapsTo J (ball 0 r∩H) U)
    (hJbd : ∀ x : ℝ,(x:ℂ)∈ball 0 r→J x∉U) :
    ∃ ε>0,ε≤r∧∃ G : ℂ→ℂ,DifferentiableOn ℂ G (ball 0 ε)∧
      EqOn G (ψ∘J) (ball 0 ε∩H)∧
      (∀ z∈ball 0 ε,z.im=0→‖G z‖=1)∧
      ∃ d : ℝ,0<d∧deriv G 0=(d:ℂ)*I*G 0 := by
  have hp := hJbd 0 (by rw [Complex.ofReal_zero];exact mem_ball_self hr)
  have hn : J 0≠F 0 := fun he=>hp (he.symm ▸ hFmap (mem_ball_self one_pos))
  have hJc := hJ.continuousOn.continuousAt (ball_mem_nhds (0:ℂ) hr)
  obtain ⟨ε₀,hε₀,hn₀⟩ := Metric.eventually_nhds_iff.1 (hJc.eventually_ne hn)
  let ε := min ε₀ r/2
  have hε : 0<ε := half_pos (lt_min hε₀ hr)
  have hεr : ε<r := by dsimp [ε];linarith [min_le_right ε₀ r]
  have hε₁ : ε≤ε₀ := by dsimp [ε];linarith [min_le_left ε₀ r]
  have hsub : ball (0:ℂ) ε⊆ball 0 r := ball_subset_ball hεr.le
  have hJmap' : MapsTo J (ball 0 ε∩H) U := fun z hz=>hJmap ⟨hsub hz.1,hz.2⟩
  have hg : DifferentiableOn ℂ (ψ∘J) (ball 0 ε∩H) :=
    hψ.1.comp (hJ.mono (inter_subset_left.trans hsub)) hJmap'
  have hgi : InjOn (ψ∘J) (ball 0 ε∩H) :=
    hψ.2.injOn.comp (hJi.mono (inter_subset_left.trans hsub)) hJmap'
  have hgne : ∀ z∈ball 0 ε∩H,(ψ∘J) z≠0 := by
    intro z hz he
    have h := hFleft (J z) (hJmap' hz)
    change ψ (J z)=0 at he
    rw [he] at h
    exact hn₀ (ball_subset_ball hε₁ hz.1) h.symm
  have hlim : ∀ y : ℝ,(y:ℂ)∈ball 0 ε→
      Tendsto (fun z=>‖(ψ∘J) z‖) (𝓝[H] (y:ℂ)) (𝓝 1) := by
    intro y hy
    have hyR := hsub hy
    have hJc := hJ.continuousOn.continuousAt (isOpen_ball.mem_nhds hyR)
    have hJev : ∀ᶠ z in 𝓝[H] (y:ℂ),J z∈U := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hyR),self_mem_nhdsWithin]
        with z hz hzH
      exact hJmap ⟨hz,hzH⟩
    exact (disk_norm_at_boundary hψ hF hFleft hFmap (hJbd y hyR)).comp
      (tendsto_nhdsWithin_iff.2 ⟨hJc.tendsto.mono_left nhdsWithin_le_nhds,hJev⟩)
  obtain ⟨G,hG,hGe,hGr,d,hd,hdG⟩ := round_launch_reflection hε hg hgi
    (hψ.2.mapsTo.comp hJmap') hgne hlim
  exact ⟨ε,hε,hεr.le,G,hG,hGe,hGr,d,hd,hdG⟩

end IGBlueprint.Lib.N25_6
