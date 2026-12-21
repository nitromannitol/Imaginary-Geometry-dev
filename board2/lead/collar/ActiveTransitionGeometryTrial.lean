import IGBlueprint.Lib.N4_1ActiveFlatChart
import IGBlueprint.Lib.N4_1ActiveTransitionLimit
import IGBlueprint.Lib.N4_1ActiveImageBuffer

/-! The transition of two active centered charts is holomorphic and flat
on a buffered observation when the physical transition preserves the
active and closed lost regions. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open IGBlueprint InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

theorem active_transition_of_physical_charts {O Ob : Window} {D₁ D₂ P K : Set ℂ} {F j G E : ℂ → ℂ}
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hF : IsConformalBijection F H D₁) (hFc : ContinuousOn F Hbar)
    (hPK : closure P⊆K) (hjc : ContinuousOn j K) (hji : InjOn j K)
    (hjd : DifferentiableOn ℂ j P) (hjact : MapsTo j (P∩D₁) D₂)
    (hbank : ∀ x : ℝ, (x:ℂ)∈closure (points Ob) → ∃ r>0,
      ∀ t : ℝ, (t:ℂ)∈ball (x:ℂ) r → j (F t)∉D₂)
    (hG : IsConformalBijection G D₂ H) (hE : IsConformalBijection E H D₂)
    (hEG : ∀ y∈D₂, E (G y)=y)
    (hGbound : ∃ C : ℝ, ∀ y∈P∩D₁, ‖G (j y)‖≤C)
    (hO : points O=H∩F ⁻¹' P)
    (hbuffer : ∀ x : ℝ, (x:ℂ)∈closure (points Ob) → ∃ r>0, ball (x:ℂ) r∩H⊆points O) :
    ∃ J : ℂ → ℂ, EqOn J (G ∘ j ∘ F) (points O) ∧ DifferentiableOn ℂ J (points O) ∧
      InjOn J (points O) ∧ MapsTo J (points O) H ∧ FlatAt O Ob J := by
  have hOH : points O⊆H := hO.symm ▸ inter_subset_left
  have hFP : MapsTo F (points O) P := fun z hz => (hO ▸ hz).2
  have hFDP : MapsTo F (points O) (P∩D₁) := fun z hz => ⟨hFP hz,hF.2.mapsTo (hOH hz)⟩
  have hPK' : P⊆K := subset_closure.trans hPK
  let f := G ∘ j ∘ F
  have hfd : DifferentiableOn ℂ f (points O) :=
    hG.1.comp (hjd.comp (hF.1.mono hOH) hFP) (hjact.comp hFDP)
  have hfi : InjOn f (points O) := fun z hz v hv he => hF.2.injOn (hOH hz) (hOH hv)
    (hji (hPK' (hFP hz)) (hPK' (hFP hv)) (hG.2.injOn (hjact (hFDP hz)) (hjact (hFDP hv)) he))
  have hfm : MapsTo f (points O) H := fun z hz => hG.2.mapsTo (hjact (hFDP hz))
  obtain ⟨C,hC⟩ := hGbound
  have hL : ∀ x : ℝ, (x:ℂ)∈closure (points Ob) → ∃ r>0, ball (x:ℂ) r∩H⊆points O ∧
      ∀ t : ℝ, (t:ℂ)∈ball (x:ℂ) r → Tendsto (fun z => (f z).im) (𝓝[H] (t:ℂ)) (𝓝 0) := by
    intro x hx
    obtain ⟨r₁,hr₁,hsub₁⟩ := hbuffer x hx
    obtain ⟨r₂,hr₂,hlost⟩ := hbank x hx
    let r := min r₁ r₂
    have hr : 0<r := lt_min hr₁ hr₂
    have hsub : ball (x:ℂ) r∩H⊆points O := fun z hz => hsub₁ ⟨ball_subset_ball (min_le_left _ _) hz.1,hz.2⟩
    refine ⟨r,hr,hsub,?_⟩
    intro t ht
    have htcl : (t:ℂ)∈closure H := by change (t:ℂ)∈closure QuantumZipper.H; rw [InteractingSLE.closure_H]; simp [Hbar]
    haveI : NeBot (𝓝[H] (t:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 htcl
    have htbar : (t:ℂ)∈Hbar := by simp [Hbar]
    have htnear : ∀ᶠ z in 𝓝[H] (t:ℂ), z∈points O := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds ht),self_mem_nhdsWithin] with z hz hHz
      exact hsub ⟨hz,hHz⟩
    have hFt : Tendsto F (𝓝[H] (t:ℂ)) (𝓝 (F t)) := (hFc _ htbar).mono QuantumZipper.H_subset_Hbar
    have hFPnear : ∀ᶠ z in 𝓝[H] (t:ℂ), F z∈P := htnear.mono fun _ hz => hFP hz
    have hFK : F t∈K := hPK (mem_closure_of_tendsto hFt hFPnear)
    have hjlim : Tendsto j (𝓝[K] (F t)) (𝓝 (j (F t))) := hjc _ hFK
    have hjFt : Tendsto (j ∘ F) (𝓝[H] (t:ℂ)) (𝓝 (j (F t))) :=
      hjlim.comp (tendsto_nhdsWithin_iff.2 ⟨hFt,hFPnear.mono fun _ hz => hPK' hz⟩)
    have hq : Tendsto (E ∘ f) (𝓝[H] (t:ℂ)) (𝓝 (j (F t))) := by
      refine hjFt.congr' ?_
      filter_upwards [htnear] with z hz
      exact (hEG _ (hjact (hFDP hz))).symm
    have hbound : ∀ᶠ z in 𝓝[H] (t:ℂ), f z∈H ∧ ‖f z‖≤C :=
      htnear.mono fun z hz => ⟨hfm hz,hC _ (hFDP hz)⟩
    exact active_im_limit_of_inverse hbound hE.1.continuousOn
      (fun y hy he => hlost t (ball_subset_ball (min_le_right _ _) ht) (by rw [←he]; exact hE.2.mapsTo hy)) hq
  obtain ⟨he,hflat⟩ := flat_transition_of_im_limits hOH hfd hfm hL
  let J := extendFrom (points O) f
  refine ⟨J,he, hfd.congr he,?_,?_,hflat⟩
  · intro x hx y hy hxy
    exact hfi hx hy ((he hx).symm.trans (hxy.trans (he hy)))
  · intro z hz
    change extendFrom (points O) f z∈H
    rw [he hz]; exact hfm hz

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.active_transition_of_physical_charts
