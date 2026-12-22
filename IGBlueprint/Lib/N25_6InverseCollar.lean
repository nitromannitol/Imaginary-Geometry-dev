import IGBlueprint.Lib.N25_6PostCapBranch

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper ConformalImage

/-- A real point of the unzipped chart either has a protected real
preimage outside the chosen buffer, or all its nearby upper-half
preimages lie in that buffer. The proof uses the actual compact
preimage bound and continuity of the reflected chart off the hull. -/
theorem inverse_collar_dichotomy {E : Set ℂ} (hE : IsHPHull E)
    {k F : ℂ→ℂ} (hk : IsMapOut E k)
    (hFD : MapsTo F H (H\E)) (hkF : ∀ w∈H,k (F w)=w)
    {K : Set ℂ} (hK : IsCompact K) (hEK : E⊆K)
    {O : Set ℂ} (hO : IsOpen O) (hKO : K⊆O)
    {M : ℝ} (hM : ∀ w∈H,‖F w-w‖≤M)
    {w₀ : ℂ} (hw₀ : w₀.im=0) :
    (∃ x : ℝ,(x:ℂ)∉O∧reflectMapOut k (x:ℂ)=w₀)∨
      ∀ᶠ w in 𝓝[H] w₀,F w∈O := by
  by_cases hcase : ∃ x : ℝ,(x:ℂ)∉O∧reflectMapOut k (x:ℂ)=w₀
  · exact Or.inl hcase
  right
  let B := ‖w₀‖+|M|+2
  let S := closedBall (0:ℂ) B∩Hbar∩Oᶜ
  let G := reflectMapOut k
  have hS : IsCompact S :=
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)).inter_right hO.isClosed_compl
  have hGcont : ContinuousOn G S := by
    intro z hz
    have hzK : z∉K := fun hm=>hz.2 (hKO hm)
    have hzHbar : 0≤z.im := hz.1.2
    rcases hzHbar.eq_or_lt with hz0|hzp
    · have he : z=(z.re:ℂ) := Complex.ext rfl (by simp [←hz0])
      obtain ⟨ρ,hρ,hd⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl z hzK
      have hdE : Disjoint (ball (z.re:ℂ) ρ) E := by
        rw [←he]
        exact Set.disjoint_left.2 fun _ hw hwE=>hd hw (hEK hwE)
      have h := (N4_1.reflectMapOut_protected hE hk hρ hdE).1.continuousOn.continuousAt
        (ball_mem_nhds (z.re:ℂ) (half_pos hρ))
      rw [←he] at h
      exact h.continuousWithinAt
    · have hzD : z∈H\E := ⟨hzp,fun hm=>hzK (hEK hm)⟩
      have he : G=ᶠ[𝓝 z] k :=
        (show ∀ᶠ w in 𝓝 z,w∈H from isOpen_H.mem_nhds hzp).mono fun w hw=>reflectMapOut_of_pos k hw
      exact ((hk.1.1.continuousOn.continuousAt (hE.isOpen.mem_nhds hzD)).congr_of_eventuallyEq he).continuousWithinAt
  have hGS : IsCompact (G '' S) := hS.image_of_continuousOn hGcont
  have hwGS : w₀∉G '' S := by
    rintro ⟨z,hz,hzEq⟩
    have hzHbar : 0≤z.im := hz.1.2
    rcases hzHbar.eq_or_lt with hz0|hzp
    · have he : z=(z.re:ℂ) := Complex.ext rfl (by simp [←hz0])
      exact hcase ⟨z.re,he ▸ hz.2,he ▸ hzEq⟩
    · have hzD : z∈H\E := ⟨hzp,fun hm=>hz.2 (hKO (hEK hm))⟩
      have him := hk.1.2.mapsTo hzD
      have he : G z=k z := reflectMapOut_of_pos k hzp
      rw [←he,hzEq] at him
      exact (lt_irrefl (0:ℝ)) (by simpa only [hw₀] using (show 0<w₀.im from him))
  have hNear : ∀ᶠ w in 𝓝[H] w₀,w∈ball w₀ 1∧w∉G '' S∧w∈H := by
    have h1 : ball w₀ 1∈𝓝[H] w₀ := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w₀ zero_lt_one)
    have h2 : (G '' S)ᶜ∈𝓝[H] w₀ := mem_nhdsWithin_of_mem_nhds (hGS.isClosed.isOpen_compl.mem_nhds hwGS)
    filter_upwards [h1,h2,self_mem_nhdsWithin] with w h1 h2 h3
    exact ⟨h1,h2,h3⟩
  filter_upwards [hNear] with w hw
  by_contra hnot
  have hnorm : ‖F w‖≤B := by
    have h1 := norm_sub_norm_le (F w) w
    have h2 := norm_sub_norm_le w w₀
    have h3 : ‖w-w₀‖<1 := by simpa [mem_ball,dist_eq_norm] using hw.1
    dsimp [B]
    linarith [hM w hw.2.2,le_abs_self M]
  have hzS : F w∈S := ⟨⟨mem_closedBall_zero_iff.2 hnorm,(show 0<(F w).im from (hFD hw.2.2).1).le⟩,hnot⟩
  have hG : G (F w)=w := by
    change reflectMapOut k (F w)=w
    rw [reflectMapOut_of_pos k (hFD hw.2.2).1,hkF w hw.2.2]
  exact hw.2.1 ⟨F w,hzS,hG⟩

end IGBlueprint.Lib.N25_6
