import IGBlueprint.Lib.N4_6CommonRotation
import IGBlueprint.Lib.N4_6ComponentLive

/-! Reflection of the normalized physical component in an actual unzipped
receiving coordinate. Its boundary values come from the actual Loewner
zipper rather than an externally chosen continuation of the trace. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ReflectAccess

open IGBlueprint IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6ComponentLive
open IGBlueprint.Lib.N4_6PhysicalConformal IGBlueprint.Lib.N4_6RoundCollar
open QuantumZipper (Hbar fwdHull)
open QuantumZipper.CA (cayleyInv)
open SupercriticalConformalCovariance

/-- The hypothesis on the post-stop inverse chart implies a reflected collar
at its opening in the normalized receiving component. -/
theorem reflected_access {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    {U : Set ℂ} (hU : IsOpen U) (hUC : U ⊆ points C.inside)
    (hUlive : MapsTo (localCoord A.f) U (H \ fwdHull a.toDrive.realDriver t))
    {ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1))
    {r : ℝ} (hr : 0 < r)
    (hPc : ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar))
    (hPm : MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ H) U)
    (hP : ∀ z ∈ ball (0 : ℂ) r ∩ Hbar,
      pt (postPhys C A a t z) ∈ closure (onSphere C.inside) ∧
      A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z)) :
    ∃ δ > 0, δ < r ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (0 : ℂ) δ) ∧
      EqOn G (ψ ∘ postPhys C A a t) (ball (0 : ℂ) δ ∩ H) ∧
      (∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → ‖G z‖ = 1) ∧
      Tendsto (ψ ∘ postPhys C A a t) (𝓝[H] (0 : ℂ)) (𝓝 (G 0)) ∧
      ∃ β : ℂ, ‖β‖ = 1 ∧ β * G 0 = -1 ∧
        Tendsto (fun z => cayleyInv (β * ψ (postPhys C A a t z))) (𝓝[H] (0 : ℂ)) (𝓝 0) ∧
        ∃ ε > 0, ball (0 : ℂ) ε ∩ H ⊆
          (fun z => cayleyInv (β * ψ (postPhys C A a t z))) '' (ball (0 : ℂ) δ ∩ H) := by
  have hP' : ∀ z ∈ ball (0 : ℂ) r ∩ H, A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z) :=
    fun z hz => (hP z ⟨hz.1,le_of_lt (show 0 < z.im from hz.2)⟩).2
  have hd := (postPhys_conformal hA hg hW h0 ht0 ht inter_subset_right (hPm.mono subset_rfl hUC) hP').1
  apply round_collar hU hψ hr hd hPm
  intro p hp
  have hpbar : (p : ℂ) ∈ ball (0 : ℂ) r ∩ Hbar := ⟨hp,by simp [Hbar]⟩
  have he := (hP p hpbar).2
  have hfinite : A.f (pt (postPhys C A a t p)) ≠ pole := fun hh => hA.2.2.2.2.1 ⟨_,(hP p hpbar).1,hh⟩
  refine ⟨postPhys C A a t p,postPhys_real_outside (v := v) (s := s) hg hW h0 ht0 ht hUlive he hfinite,?_⟩
  exact (hPc _ hpbar).tendsto.mono_left (le_inf nhdsWithin_le_nhds
    (le_principal_iff.2 (Filter.inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hp))
      ((show ∀ᶠ z in 𝓝[H] (p : ℂ), z ∈ H from self_mem_nhdsWithin).mono fun z hz => show z ∈ Hbar from le_of_lt (show 0 < z.im from hz)))))

end IGBlueprint.Lib.N4_6ReflectAccess
