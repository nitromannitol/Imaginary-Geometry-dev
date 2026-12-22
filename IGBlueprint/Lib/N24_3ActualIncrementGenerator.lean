import SupercriticalConformalCovariance.GM24.Bridge
import IGBlueprint.Lib.N24_3ShrinkingODE
import IGBlueprint.Lib.N24_3ImageHullCap
import IGBlueprint.Lib.N74_1Circle

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- The actual inverse increment and its univalent inverse provide
the normalized shrinking generator, once the physical relative hull
has shrunk to the true driving access. Every free-arc reflection is
deduced from the extended physical maps. -/
theorem actual_increment_generator
    {K : Set ℂ} {L : ℕ→ Set ℂ} {s : ℝ} {t : ℕ→ℝ}
    {f : SphereMap} {g : ℕ→ SphereMap}
    (hf : reciprocalDisk K s f) (hg : ∀ n,reciprocalDisk (L n) (t n) (g n))
    (hsub : ∀ n,unboundedComp (L n)⊆unboundedComp K)
    {F : ℕ→ℂ→ℂ} (hFd : ∀ n,DifferentiableOn ℂ (F n) D)
    (hFi : ∀ n,InjOn (F n) D) (hFD : ∀ n,MapsTo (F n) D D)
    (hF0 : ∀ n,F n 0=0)
    (hFder : ∀ n,deriv (F n) 0=Complex.exp (-((t n-s:ℝ):ℂ)))
    (hEq : ∀ n z,z∈D→ f (pt (F n z))=g n (pt z))
    (ht : ∀ n,s< t n) (htlim : Tendsto t atTop (𝓝 s))
    {p : ℂ} (hp : ‖p‖=1)
    (hsmall : ∀ ε>0,∀ᶠ n in atTop,D\(F n '' D)⊆ball p ε) :
    ∃ Q : ℕ→ℂ→ℂ,
      TendstoLocallyUniformlyOn Q (fun z=>herglotzRieszKernel 0 z p) atTop D ∧
      ∀ n z,z∈D→ F n z=z*Complex.exp (-((t n-s:ℝ):ℂ)*Q n z) := by
  let A := fun n=>F n '' D
  let G := fun n=>Function.invFunOn (F n) D
  have hAo (n : ℕ) : IsOpen (A n) :=
    QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (hFd n) (hFi n)
  have hbij (n : ℕ) : BijOn (F n) D (A n) :=
    ⟨fun z hz=>mem_image_of_mem _ hz,hFi n,fun z hz=>hz⟩
  have hGbij (n : ℕ) : SupercriticalConformalCovariance.IsConformalBijection (G n) (A n) D :=
    SupercriticalConformalCovariance.GM24.isConformalBijection_invFunOn (U:=⟨D,isOpen_ball⟩)
      (V:=⟨A n,QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (hFd n) (hFi n)⟩) ⟨hFd n,hbij n⟩
  have hGd (n : ℕ) : DifferentiableOn ℂ (G n) (A n) := (hGbij n).1
  have hGD (n : ℕ) : MapsTo (G n) (A n) D := (hGbij n).2.mapsTo
  have hFG (n : ℕ) : LeftInvOn (F n) (G n) (A n) := (hbij n).surjOn.rightInvOn_invFunOn
  have hGF (n : ℕ) : LeftInvOn (G n) (F n) D := (hFi n).leftInvOn_invFunOn
  have hGe (n : ℕ) (z : ℂ) (hz : z∈A n) : g n (pt (G n z))=f (pt z) := by
    rw [←hEq n _ (hGD n hz),hFG n hz]
  have hG0 (n : ℕ) (z : ℂ) (hz : z∈A n) (hn : z≠0) : G n z≠0 := by
    intro he
    have hh := hFG n hz
    rw [he,hF0] at hh
    exact hn hh.symm
  choose Q hQd hQ0 hQp hQEq using fun n=>normalized_log_generator (sub_pos.2 (ht n))
    (hFd n) (hF0 n) (hFi n) (hFD n) (hFder n)
  refine ⟨Q,?_,hQEq⟩
  apply shrinking_hull_generator (h:=fun n=>t n-s) (by simpa using htlim.sub (tendsto_const_nhds (x:=s)))
    (fun n=>sub_pos.2 (ht n)) hp hFd hF0 hFD hQd hQ0 hQp hQEq hGD hFG hGF
  intro q hq hqp
  obtain ⟨r,hr,hr1,hfree⟩ := shrinking_hull_free_ball hsmall hqp
  let δ := r/4
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδ1 : δ<1 := by dsimp [δ];linarith
  refine ⟨δ,hδ,hδ1,?_⟩
  filter_upwards [hfree] with n hn
  have h2δ : 2*δ≤2*r := by dsimp [δ];linarith
  have hA : D∩ball q (2*δ)⊆A n :=
    (inter_subset_inter_right _ (ball_subset_ball h2δ)).trans hn
  have hphase : cis q.arg=q := IGBlueprint.Lib.N74_1Full.cis_arg hq
  obtain ⟨Ψ,hΨ,-,he,hsign⟩ := nested_chart_free_collar hf.1 (hg n).1 (hsub n) (θ:=q.arg) hδ
    (by rw [hphase];exact (hGd n).mono hA)
    (by rw [hphase];exact (hGD n).mono_left hA)
    (by rw [hphase];exact fun z hz=>hGe n z (hA hz))
    (by
      rw [hphase]
      intro z hz
      apply hG0 n z (hA hz)
      intro hz0
      have hb := mem_ball.1 hz.2
      rw [hz0,dist_zero_left,hq] at hb
      dsimp [δ] at hb
      linarith)
  rw [hphase] at hΨ he hsign
  exact ⟨(inter_subset_inter_right _ (ball_subset_ball (by linarith))).trans hA,Ψ,hΨ,he,hsign⟩

end IGBlueprint.Lib.N24_3
