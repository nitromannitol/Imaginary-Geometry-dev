import IGBlueprint.Lib.N4_6BoundaryUnique
import IGBlueprint.Lib.N4_6ForwardValue
import IGBlueprint.Lib.N4_6ReceiveCoord

/-! A pole chosen from the opposite opening flank cannot belong to any
forward-bank access of the same live receiving component. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6PoleAvoidance

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.N4_6BoundaryUnique IGBlueprint.Lib.N4_6PostPhys
open IGBlueprint.Lib.N4_6PostForward IGBlueprint.Lib.N4_6ForwardValue
open SupercriticalConformalCovariance
open QuantumZipper (Hbar)

/-- Translation by a real point takes upper half-balls and their flat
diameters to the corresponding translated collars. -/
theorem translate_collar {p r δ : ℝ} (hp : (p : ℂ) ∈ ball (0 : ℂ) r)
    (hδ : δ ≤ r - ‖(p : ℂ)‖) :
    MapsTo (fun z : ℂ => (p : ℂ)+z) (ball 0 δ ∩ Hbar) (ball 0 r ∩ Hbar) ∧
    MapsTo (fun z : ℂ => (p : ℂ)+z) (ball 0 δ ∩ QuantumZipper.H) (ball 0 r ∩ QuantumZipper.H) := by
  have hb (z : ℂ) (hz : z ∈ ball 0 δ) : (p : ℂ)+z ∈ ball 0 r := by
    rw [mem_ball_zero_iff] at hz ⊢
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact ⟨fun z hz => ⟨hb z hz.1,by simpa [Hbar,add_im] using hz.2⟩,
    fun z hz => ⟨hb z hz.1,by change 0 < ((p : ℂ)+z).im; simpa using (show 0 < z.im from hz.2)⟩⟩

/-- If a regularly reflected access and a physical flat upper collar have
the same disk limit, their physical landing points agree. -/
theorem access_eq_forward {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H)
    {ψ F G : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1))
    {r : ℝ} (hr : 0 < r)
    (hFc : ContinuousOn F (ball (0 : ℂ) r ∩ Hbar))
    (hFd : DifferentiableOn ℂ F (ball (0 : ℂ) r ∩ QuantumZipper.H))
    (hFm : MapsTo F (ball (0 : ℂ) r ∩ QuantumZipper.H) U)
    (hFb : ∀ p : ℝ, (p : ℂ) ∈ ball (0 : ℂ) r → F p ∉ U)
    (hGc : ContinuousOn G (ball (0 : ℂ) r))
    (hEq : EqOn G (ψ ∘ F) (ball (0 : ℂ) r ∩ QuantumZipper.H))
    {p y ρ : ℝ} (hp : (p : ℂ) ∈ ball (0 : ℂ) r) (hρ : 0 < ρ)
    (hcol : ball (y : ℂ) ρ ∩ QuantumZipper.H ⊆ U)
    (hlim : Tendsto ψ (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (G p))) : F p = y := by
  have hp' : ‖(p : ℂ)‖ < r := mem_ball_zero_iff.1 hp
  let δ := (r - ‖(p : ℂ)‖)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨hbar,hhalf⟩ := translate_collar hp (show δ ≤ r - ‖(p : ℂ)‖ by dsimp [δ]; linarith)
  let P := fun z : ℂ => (p : ℂ)+z
  let Y := fun z : ℂ => (y : ℂ)+z
  have hY (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ ∩ QuantumZipper.H) : Y z ∈ U := by
    apply hcol
    refine ⟨?_,?_⟩
    · simpa [Y,mem_ball,dist_eq_norm] using hz.1
    · change 0 < (Y z).im
      simpa [Y] using (show 0 < z.im from hz.2)
  have hcP : Continuous P := continuous_const.add continuous_id
  have hcY : Continuous Y := continuous_const.add continuous_id
  have hdP : Differentiable ℂ P := differentiable_id.const_add _
  have hdY : Differentiable ℂ Y := differentiable_id.const_add _
  have hpreal (t : ℝ) (ht : (t : ℂ) ∈ ball (0 : ℂ) δ) : F (P t) ∉ U := by
    have h := (hbar ⟨ht,by simp [Hbar]⟩).1
    change (p : ℂ)+(t : ℂ) ∈ ball (0 : ℂ) r at h
    rw [← ofReal_add] at h
    simpa only [P,ofReal_add] using hFb (p+t) h
  have hYreal (t : ℝ) (ht : (t : ℂ) ∈ ball (0 : ℂ) ρ) : Y t ∉ U := by
    intro hy
    have h := hUH hy
    change 0 < (Y t).im at h
    simp [Y] at h
  have hPlim : Tendsto P (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝[QuantumZipper.H] (p : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa [P] using hcP.continuousAt.tendsto.mono_left (show 𝓝[QuantumZipper.H] (0 : ℂ) ≤ 𝓝 (0 : ℂ) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change 0 < (P z).im
      simpa [P] using (show 0 < z.im from hz)
  have hYlim : Tendsto Y (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝[QuantumZipper.H] (y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa [Y] using hcY.continuousAt.tendsto.mono_left (show 𝓝[QuantumZipper.H] (0 : ℂ) ≤ 𝓝 (0 : ℂ) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change 0 < (Y z).im
      simpa [Y] using (show 0 < z.im from hz)
  have hGl : Tendsto (ψ ∘ F) (𝓝[QuantumZipper.H] (p : ℂ)) (𝓝 (G p)) := by
    refine (((hGc _ hp).continuousAt (isOpen_ball.mem_nhds hp)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hp),self_mem_nhdsWithin] with z hz hzH
    exact hEq ⟨hz,hzH⟩
  have he := physical_value_eq hU hψ hδ hρ
    (hFc.comp hcP.continuousOn hbar) hcY.continuousOn
    (hFd.comp hdP.differentiableOn hhalf) hdY.differentiableOn
    (hFm.comp hhalf) hY hpreal hYreal (hGl.comp hPlim) (hlim.comp hYlim)
  simpa [P,Y,Function.comp_def] using he

/-- A physical forward point cannot be attained at an access parameter on
the other side of the opening, because the live forward map has a unique
boundary value there. -/
theorem access_forward_parameter {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    {r : ℝ} {p y q : ℝ} (hp : (p : ℂ) ∈ ball (0 : ℂ) r)
    (hPc : ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar))
    (hPm : MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ QuantumZipper.H) (points C.inside))
    (hP : ∀ z ∈ ball (0 : ℂ) r ∩ QuantumZipper.H, A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z))
    (hy : postPhys C A a t p = y)
    (hF : Tendsto (postForward A a t) (𝓝[points C.inside] (y : ℂ)) (𝓝 (q : ℂ))) : p = q := by
  have hevent : ∀ᶠ z in 𝓝[QuantumZipper.H] (p : ℂ), z ∈ ball (0 : ℂ) r ∩ QuantumZipper.H :=
    Filter.inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hp)) self_mem_nhdsWithin
  have hPL : Tendsto (postPhys C A a t) (𝓝[QuantumZipper.H] (p : ℂ)) (𝓝[points C.inside] (y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,hevent.mono hPm⟩
    rw [← hy]
    apply (hPc _ ⟨hp,by simp [Hbar]⟩).tendsto.mono_left
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.2 (hevent.mono fun z hz => ⟨hz.1,le_of_lt (show 0 < z.im from hz.2)⟩))
  have hi : Tendsto id (𝓝[QuantumZipper.H] (p : ℂ)) (𝓝 (q : ℂ)) :=
    (hF.comp hPL).congr' (hevent.mono fun z hz => postForward_postPhys hA hg hW h0 ht0 ht hz.2 (hPm hz) (hP z hz))
  have hcl : (p : ℂ) ∈ closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; simp [Hbar]
  haveI : (𝓝[QuantumZipper.H] (p : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact Complex.ofReal_injective (tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) hi)

end IGBlueprint.Lib.N4_6PoleAvoidance
