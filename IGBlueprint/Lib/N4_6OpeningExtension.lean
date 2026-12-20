import IGBlueprint.Lib.N4_6AdjustedAccess
import IGBlueprint.Lib.N4_6ReflectedInverse
import IGBlueprint.Lib.N4_6ReceiveInverse
import IGBlueprint.Lib.N4_6PhysicalConformal
import IGBlueprint.Lib.N4_6PostForward

/-! At the matched opening, the launch embedding extends holomorphically in
the post-stop coordinate. The common physical inverse extends continuously
through the opening and a short portion of both adjacent access flanks. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6OpeningExtension

open IGBlueprint InteractingSLE SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6AdjustedAccess IGBlueprint.Lib.N4_6ReflectedInverse
open IGBlueprint.Lib.N4_6ReceiveInverse IGBlueprint.Lib.N4_6ReceiveCoord
open IGBlueprint.Lib.N4_6PhysicalConformal IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6PostForward
open QuantumZipper (Hbar fwdHull)

theorem opening_extension {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    {U : Set ℂ} (hUC : U ⊆ points C.inside)
    (hUlive : MapsTo (localCoord A.f) U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    {ψ Ψ G : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1))
    (hΨ : IsConformalBijection Ψ (ball 0 1) U)
    (hI : ∀ z ∈ U, Ψ (ψ z) = z)
    {r : ℝ} (hr : 0 < r)
    (hPc : ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar))
    (hPm : MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ QuantumZipper.H) U)
    (hP : ∀ z ∈ ball (0 : ℂ) r ∩ QuantumZipper.H,
      A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z))
    (hGd : DifferentiableOn ℂ G (ball (0 : ℂ) r))
    (hGe : EqOn G (ψ ∘ postPhys C A a t) (ball (0 : ℂ) r ∩ QuantumZipper.H))
    (hGr : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → ‖G z‖ = 1)
    {β γ : ℂ} (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1) (hβ0 : β*G 0 = -1) (hγ0 : -γ ≠ 1) :
    let P := receiveInverse β γ Ψ
    let E := postForward A a t ∘ P
    ∃ δ > 0, ∃ E₀ P₀ : ℂ → ℂ, DifferentiableOn ℂ E₀ (ball (0 : ℂ) δ) ∧ E₀ 0 = 0 ∧
      EqOn E₀ E (ball (0 : ℂ) δ ∩ QuantumZipper.H) ∧
      (∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → (E₀ z).im = 0) ∧
      ContinuousOn P₀ (ball (0 : ℂ) δ ∩ Hbar) ∧
      EqOn P₀ P (ball (0 : ℂ) δ ∩ QuantumZipper.H) ∧ P₀ 0 = postPhys C A a t 0 := by
  let P := receiveInverse β γ Ψ
  let E := postForward A a t ∘ P
  let Q := receiveCoord β γ G
  obtain ⟨hPd,hPi⟩ := postPhys_conformal hA hg hW h0 ht0 ht inter_subset_right (hPm.mono subset_rfl hUC) hP
  have hGm : MapsTo G (ball (0 : ℂ) r ∩ QuantumZipper.H) (ball 0 1) :=
    (hψ.2.mapsTo.comp hPm).congr hGe.symm
  have hGi : InjOn G (ball (0 : ℂ) r ∩ QuantumZipper.H) :=
    (hψ.2.injOn.comp hPi hPm).congr hGe.symm
  have hnot : γ*(β*G 0) ≠ 1 := by rw [hβ0,mul_neg_one]; exact hγ0
  obtain ⟨ρ,hρ,hρr,hQd,hQr,hQm,hQi⟩ := adjusted_access hr hGd hGr hGm hGi hβ hγ hnot
  have hQ0 : Q 0 = 0 := by simp [Q,receiveCoord,hβ0]
  have hsub : ball (0 : ℂ) ρ ∩ QuantumZipper.H ⊆ ball (0 : ℂ) r ∩ QuantumZipper.H :=
    inter_subset_inter (ball_subset_ball hρr) subset_rfl
  have hQP (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ ∩ QuantumZipper.H) :
      P (Q z) = postPhys C A a t z := by
    have he : Q z = receiveCoord β γ ψ (postPhys C A a t z) := by
      unfold Q receiveCoord
      rw [hGe (hsub hz)]
      rfl
    rw [he]
    exact receiveInverse_receiveCoord hψ hI hβ hγ (hPm (hsub hz))
  have hQE (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ ∩ QuantumZipper.H) : E (Q z) = z := by
    unfold E
    rw [Function.comp_apply,hQP z hz]
    exact postForward_postPhys hA hg hW h0 ht0 ht hz.2 (hUC (hPm (hsub hz))) (hP z (hsub hz))
  have hPC := receiveInverse_conformal hΨ hβ hγ
  have hEi : InjOn E QuantumZipper.H :=
    (postForward_conformal hA hW h0 hUC hUlive).2.1.comp hPC.2.injOn hPC.2.mapsTo
  obtain ⟨δ,hδ,E₀,hE₀d,hE₀0,hE₀e,hE₀r,hE₀m⟩ := reflected_inverse (F := Q) (P := E) (x := 0)
    (by simpa using hρ) (by simpa using hQd) (by simpa using hQr) (by simpa [IGBlueprint.H] using hQm)
    (by simpa [IGBlueprint.H] using hQi) (by simpa [IGBlueprint.H] using hQE)
  have hE₀0' : E₀ 0 = 0 := by simpa [hQ0] using hE₀0
  have hE₀d' : DifferentiableOn ℂ E₀ (ball (0 : ℂ) δ) := by simpa [hQ0] using hE₀d
  have hE₀e' : EqOn E₀ E (ball (0 : ℂ) δ ∩ QuantumZipper.H) := by simpa [hQ0,IGBlueprint.H] using hE₀e
  have hE₀m' : MapsTo E₀ (ball (0 : ℂ) δ ∩ QuantumZipper.H) (ball (0 : ℂ) ρ ∩ QuantumZipper.H) := by
    simpa [hQ0,IGBlueprint.H] using hE₀m
  have hE₀r' : ∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → (E₀ z).im = 0 := by simpa [hQ0] using hE₀r
  have hcont := (hE₀d'.differentiableAt (ball_mem_nhds _ hδ)).continuousAt
  have hlim := hcont.tendsto
  rw [hE₀0'] at hlim
  obtain ⟨ε,hε,hεm⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (ball_mem_nhds _ hr))
  let R := min ε δ / 2
  have hR : 0 < R := div_pos (lt_min hε hδ) (by norm_num)
  have hRδ : R ≤ δ := by dsimp [R]; linarith [min_le_right ε δ]
  have hRε : R ≤ ε := by dsimp [R]; linarith [min_le_left ε δ]
  have hsubH : ball (0 : ℂ) R ∩ QuantumZipper.H ⊆ ball (0 : ℂ) δ ∩ QuantumZipper.H :=
    inter_subset_inter (ball_subset_ball hRδ) subset_rfl
  have hsubbar : ball (0 : ℂ) R ∩ Hbar ⊆ ball (0 : ℂ) δ := inter_subset_left.trans (ball_subset_ball hRδ)
  have hmap : MapsTo E₀ (ball (0 : ℂ) R ∩ Hbar) (ball (0 : ℂ) r ∩ Hbar) := by
    intro z hz
    refine ⟨hεm (ball_subset_ball hRε hz.1),?_⟩
    rcases (show 0 ≤ z.im from hz.2).eq_or_lt with he | he
    · exact le_of_eq (hE₀r' _ (hsubbar hz) he.symm).symm
    · exact le_of_lt (show 0 < (E₀ z).im from (hE₀m' (hsubH ⟨hz.1,he⟩)).2)
  let P₀ := postPhys C A a t ∘ E₀
  refine ⟨R,hR,E₀,P₀,hE₀d'.mono (ball_subset_ball hRδ),hE₀0',hE₀e'.mono hsubH,
    fun z hz => hE₀r' z (ball_subset_ball hRδ hz),
    hPc.comp (hE₀d'.continuousOn.mono hsubbar) hmap,?_,by simp [P₀,hE₀0']⟩
  intro z hz
  have hEz := hE₀m' (hsubH hz)
  have hEeq := hE₀e' (hsubH hz)
  have hQEz : Q (E₀ z) = z := hEi (hQm hEz) hz.2 ((hQE _ hEz).trans hEeq)
  change postPhys C A a t (E₀ z) = P z
  exact (hQP _ hEz).symm.trans (congrArg P hQEz)

end IGBlueprint.Lib.N4_6OpeningExtension
