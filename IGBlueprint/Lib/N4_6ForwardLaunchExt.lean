import IGBlueprint.Lib.N4_6ForwardCoord
import IGBlueprint.Lib.N4_6ForwardPostExt

/-! Every genuine live forward-bank point gives regular reflected inverse
and launch charts in the normalized common receiving coordinate. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ForwardLaunchExt

open IGBlueprint InteractingSLE SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6ReceiveCoord IGBlueprint.Lib.N4_6ReceiveInverse
open IGBlueprint.Lib.N4_6ForwardCoord IGBlueprint.Lib.N4_6ForwardPostExt
open IGBlueprint.Lib.N4_6ReflectedInverse IGBlueprint.Lib.N4_6PostForward
open IGBlueprint.Lib.N4_6BankAccess
open QuantumZipper (Hbar fwdHull)

/-- At each forward physical bank point, both the common inverse and the
individual post-stop launch extend across an open real interval, with their
actual values at that point. -/
theorem forward_launch_extension {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    (hrec : IGBlueprint.Lib.N2_8.NewRecord a s t)
    (hcontact : pt (a.η t) = A.f (realPt x))
    {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H) (hUC : U ⊆ points C.inside)
    (hLive : MapsTo (localCoord A.f) U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    {ψ Ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1))
    (hΨ : IsConformalBijection Ψ (ball 0 1) U) (hI : ∀ z ∈ U, Ψ (ψ z) = z)
    {β γ : ℂ} (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1)
    {y r : ℝ} (hr : 0 < r)
    (hbase : ∀ p : ℝ, (p : ℂ) ∈ ball (y : ℂ) r → p ∈ forward C s x)
    (hcol : ball (y : ℂ) r ∩ QuantumZipper.H ⊆ U)
    (hfinite : ∀ w : ℂ, Tendsto ψ (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 w) → γ*(β*w) ≠ 1) :
    let Q := receiveCoord β γ ψ
    let P := receiveInverse β γ Ψ
    let E := postForward A a t ∘ P
    let w := realValue Q y
    Tendsto Q (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (w : ℂ)) ∧
    ∃ δ > 0, ∃ P₀ E₀ : ℂ → ℂ,
      DifferentiableOn ℂ P₀ (ball (w : ℂ) δ) ∧ P₀ w = y ∧
      EqOn P₀ P (ball (w : ℂ) δ ∩ QuantumZipper.H) ∧
      DifferentiableOn ℂ E₀ (ball (w : ℂ) δ) ∧ E₀ w = postForward A a t y ∧
      EqOn E₀ E (ball (w : ℂ) δ ∩ QuantumZipper.H) ∧
      (∀ z ∈ ball (w : ℂ) δ, z.im = 0 → (E₀ z).im = 0) ∧
      MapsTo E₀ (ball (w : ℂ) δ ∩ QuantumZipper.H) QuantumZipper.H ∧
      InjOn E₀ (ball (w : ℂ) δ ∩ QuantumZipper.H) := by
  let Q := receiveCoord β γ ψ
  let P := receiveInverse β γ Ψ
  let E := postForward A a t ∘ P
  let w := realValue Q y
  obtain ⟨ρ,hρ,hρr,G,hGd,hGe,hGr,hGm,hGi⟩ := receiveCoord_extension hU hUH hψ hβ hγ hr hcol hfinite
  have hsub : ball (y : ℂ) ρ ∩ QuantumZipper.H ⊆ U :=
    (inter_subset_inter (ball_subset_ball hρr) subset_rfl).trans hcol
  have hleft (z : ℂ) (hz : z ∈ ball (y : ℂ) ρ ∩ QuantumZipper.H) : P (G z) = z := by
    rw [hGe hz]
    exact receiveInverse_receiveCoord hψ hI hβ hγ (hsub hz)
  have ⟨hlim,hre⟩ := realValue_eq hGd.continuousOn hGe (mem_ball_self hρ : (y : ℂ) ∈ ball (y : ℂ) ρ)
  have hGy : G y = (w : ℂ) := Complex.ext hre.symm (by
    simpa using hGr (y : ℂ) (mem_ball_self hρ) (by simp))
  obtain ⟨δ,hδ,P₀,hP₀d,hP₀y,hP₀e,hP₀real,hP₀m⟩ := reflected_inverse hρ hGd hGr hGm hGi hleft
  rw [hGy] at hP₀d hP₀y hP₀e hP₀real hP₀m
  obtain ⟨J,hJd,hJe,hJr⟩ := exists_forward_post_extension hC hA hx hg hW h0 ht0 ht hrec hcontact hr hbase
    (hcol.trans hUC) (hLive.mono hcol subset_rfl)
  let E₀ := J ∘ P₀
  have hmap : MapsTo P₀ (ball (w : ℂ) δ ∩ QuantumZipper.H) (ball (y : ℂ) r ∩ QuantumZipper.H) :=
    hP₀m.mono subset_rfl (inter_subset_inter (ball_subset_ball hρr) subset_rfl)
  have hlimP := (hP₀d.differentiableAt (ball_mem_nhds _ hδ)).continuousAt.tendsto
  rw [hP₀y] at hlimP
  obtain ⟨ε,hε,hεm⟩ := Metric.eventually_nhds_iff.1 (hlimP.eventually (ball_mem_nhds _ hr))
  let R := min ε δ / 2
  have hR : 0 < R := div_pos (lt_min hε hδ) (by norm_num)
  have hRδ : R ≤ δ := by dsimp [R]; linarith [min_le_right ε δ]
  have hRε : R ≤ ε := by dsimp [R]; linarith [min_le_left ε δ]
  have hRsub : ball (w : ℂ) R ∩ QuantumZipper.H ⊆ ball (w : ℂ) δ ∩ QuantumZipper.H :=
    inter_subset_inter (ball_subset_ball hRδ) subset_rfl
  have hMP : MapsTo P₀ (ball (w : ℂ) R) (ball (y : ℂ) r) := fun z hz => hεm (ball_subset_ball hRε hz)
  have hEq : EqOn E₀ E (ball (w : ℂ) R ∩ QuantumZipper.H) := by
    intro z hz
    change J (P₀ z) = postForward A a t (P z)
    rw [hJe ⟨(hmap (hRsub hz)).1,le_of_lt (show 0 < (P₀ z).im from (hmap (hRsub hz)).2)⟩,hP₀e (hRsub hz)]
  have hPC := receiveInverse_conformal hΨ hβ hγ
  have hEC := postForward_conformal hA hW h0 hUC hLive
  have hEm : MapsTo E QuantumZipper.H QuantumZipper.H := hEC.2.2.comp hPC.2.mapsTo
  have hEi : InjOn E QuantumZipper.H := hEC.2.1.comp hPC.2.injOn hPC.2.mapsTo
  rw [hGy] at hlim
  refine ⟨hlim,R,hR,P₀,E₀,hP₀d.mono (ball_subset_ball hRδ),hP₀y,hP₀e.mono hRsub,
    hJd.comp (hP₀d.mono (ball_subset_ball hRδ)) hMP,?_,hEq,?_,
    (hEm.mono inter_subset_right subset_rfl).congr hEq.symm,(hEi.mono inter_subset_right).congr hEq.symm⟩
  · change J (P₀ w) = _
    rw [hP₀y,hJe ⟨mem_ball_self hr,by simp [Hbar]⟩]
  · intro z hz hzr
    exact hJr _ (hMP hz) (hP₀real z (ball_subset_ball hRδ hz) hzr)

end IGBlueprint.Lib.N4_6ForwardLaunchExt
