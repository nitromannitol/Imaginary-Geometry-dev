import IGBlueprint.Lib.N4_6PositiveReal
import IGBlueprint.Lib.N4_6ReceiveCoord
import QuantumZipper.Proofs.Complex.UniformizerLimits

/-! A reflected disk coordinate can choose its pole from a fixed countable
family, on either prescribed flank of the opening. -/

set_option autoImplicit false
noncomputable section

open Set Topology Filter Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N4_6RationalPole

open IGBlueprint IGBlueprint.Lib.N4_6PositiveReal IGBlueprint.Lib.N4_6ReceiveCoord
open SupercriticalConformalCovariance InteractingSLE
open QuantumZipper.CA

/-- The standard chart at the opening extends through a real interval. -/
theorem standard_access {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ G (ball (0 : ℂ) r))
    (hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → ‖G z‖ = 1)
    (hm : MapsTo G (ball (0 : ℂ) r ∩ QuantumZipper.H) (ball 0 1))
    (hi : InjOn G (ball (0 : ℂ) r ∩ QuantumZipper.H))
    {β : ℂ} (hβ : ‖β‖ = 1) (h0 : β*G 0 = -1) :
    ∃ δ > 0, δ < r ∧ (∀ z ∈ ball (0 : ℂ) δ, β*G z ≠ 1) ∧
      DifferentiableOn ℂ (fun z => cayleyInv (β*G z)) (ball 0 δ) ∧
      (∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → (cayleyInv (β*G z)).im = 0) ∧
      MapsTo (fun z => cayleyInv (β*G z)) (ball (0 : ℂ) δ ∩ QuantumZipper.H) QuantumZipper.H ∧
      InjOn (fun z => cayleyInv (β*G z)) (ball (0 : ℂ) δ ∩ QuantumZipper.H) := by
  have hc := ((hd.differentiableAt (ball_mem_nhds _ hr)).continuousAt.const_mul β).tendsto
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), β*G z ≠ 1 := by
    have h : ({1} : Set ℂ)ᶜ ∈ 𝓝 (β*G 0) := by
      rw [h0]
      exact isOpen_compl_singleton.mem_nhds (by norm_num : (-1 : ℂ) ∈ ({1} : Set ℂ)ᶜ)
    exact hc.eventually h
  obtain ⟨d,hd0,hdn⟩ := Metric.eventually_nhds_iff.1 hev
  let δ := min r d / 2
  have hδ : 0 < δ := div_pos (lt_min hr hd0) (by norm_num)
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_left r d]
  have hδd : δ < d := by dsimp [δ]; linarith [min_le_right r d]
  have hn (z : ℂ) (hz : z ∈ ball (0 : ℂ) δ) := hdn (ball_subset_ball hδd.le hz)
  have hsub : ball (0 : ℂ) δ ∩ QuantumZipper.H ⊆ ball (0 : ℂ) r ∩ QuantumZipper.H :=
    inter_subset_inter (ball_subset_ball hδr.le) subset_rfl
  have hmap (z : ℂ) (hz : z ∈ ball (0 : ℂ) δ ∩ QuantumZipper.H) : β*G z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,hβ,one_mul]
    exact mem_ball_zero_iff.1 (hm (hsub hz))
  refine ⟨δ,hδ,hδr,hn,?_,?_,?_,?_⟩
  · intro z hz
    exact ((differentiableAt_cayleyInv (hn z hz)).comp z
      ((hd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hδr.le hz))).const_mul β)).differentiableWithinAt
  · intro z hz hzreal
    rw [im_cayleyInv,norm_mul,hβ,one_mul,hreal z (ball_subset_ball hδr.le hz) hzreal]
    norm_num
  · exact isConformalBijection_cayleyInv.2.mapsTo.comp hmap
  · intro z hz w hw he
    have he' := isConformalBijection_cayleyInv.2.injOn (hmap z hz) (hmap w hw) he
    exact hi (hsub hz) (hsub hw) (mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [hβ]; norm_num)) he')

/-- A rational point of either sign is achieved by the reflected real
coordinate, arbitrarily close to its zero. -/
theorem rational_on_flank {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ F (ball (0 : ℂ) r))
    (hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (F z).im = 0)
    (hm : MapsTo F (ball (0 : ℂ) r ∩ QuantumZipper.H) QuantumZipper.H)
    (hi : InjOn F (ball (0 : ℂ) r ∩ QuantumZipper.H)) (h0 : F 0 = 0) (s : Side) :
    ∃ p : ℝ, p ∈ s.ray ∧ (p : ℂ) ∈ ball (0 : ℂ) r ∧ ∃ q : ℚ, (q : ℝ) ∈ s.ray ∧ F p = ((q : ℝ) : ℂ) := by
  obtain ⟨δ,hδ,hδr,hmono⟩ := reflected_real_mono_near hr hd hreal hm hi
  let f : ℝ → ℝ := fun p => (F p).re
  have hf0 : f 0 = 0 := by simp [f,h0]
  have hmem (p : ℝ) (hp : p ∈ Icc (-δ) δ) : (p : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs]
    exact (abs_le.2 hp).trans_lt hδr
  have hc : ContinuousOn f (Icc (-δ) δ) :=
    continuous_re.continuousOn.comp (hd.continuousOn.comp continuous_ofReal.continuousOn hmem) (mapsTo_univ _ _)
  have h0m : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith,hδ.le⟩
  cases s with
  | left =>
    have hδm : -δ ∈ Icc (-δ) δ := ⟨le_rfl,by linarith⟩
    have hlt : f (-δ) < 0 := by rw [← hf0]; exact hmono hδm h0m (by linarith)
    obtain ⟨q,hq,hq0⟩ := exists_rat_btwn hlt
    have hsub : Icc (-δ) (0 : ℝ) ⊆ Icc (-δ) δ := Icc_subset_Icc_right hδ.le
    obtain ⟨p,hp,he⟩ := intermediate_value_Icc (show -δ ≤ (0 : ℝ) by linarith) (hc.mono hsub)
      (show (q : ℝ) ∈ Icc (f (-δ)) (f 0) from ⟨hq.le,by rw [hf0]; exact hq0.le⟩)
    have hp0 : p < 0 := lt_of_le_of_ne hp.2 (by intro h; rw [h,hf0] at he; linarith)
    refine ⟨p,by simpa [Side.ray,Side.sign] using hp0,hmem p (hsub hp),q,by simpa [Side.ray,Side.sign] using hq0,?_⟩
    exact Complex.ext (by simpa [f] using he) (by simpa using hreal _ (hmem p (hsub hp)) (by simp))
  | right =>
    have hδm : δ ∈ Icc (-δ) δ := ⟨by linarith,le_rfl⟩
    have hlt : 0 < f δ := by rw [← hf0]; exact hmono h0m hδm hδ
    obtain ⟨q,hq0,hq⟩ := exists_rat_btwn hlt
    have hsub : Icc (0 : ℝ) δ ⊆ Icc (-δ) δ := Icc_subset_Icc_left (by linarith)
    obtain ⟨p,hp,he⟩ := intermediate_value_Icc hδ.le (hc.mono hsub)
      (show (q : ℝ) ∈ Icc (f 0) (f δ) from ⟨by rw [hf0]; exact hq0.le,hq.le⟩)
    have hp0 : 0 < p := lt_of_le_of_ne hp.1 (by intro h; rw [← h,hf0] at he; linarith)
    refine ⟨p,by simpa [Side.ray,Side.sign] using hp0,hmem p (hsub hp),q,by simpa [Side.ray,Side.sign] using hq0,?_⟩
    exact Complex.ext (by simpa [f] using he) (by simpa using hreal _ (hmem p (hsub hp)) (by simp))

/-- Choose a unit rotation whose pole is attained at a real access on a
prescribed flank, with its index rational. -/
theorem exists_rational_pole {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ G (ball (0 : ℂ) r))
    (hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → ‖G z‖ = 1)
    (hm : MapsTo G (ball (0 : ℂ) r ∩ QuantumZipper.H) (ball 0 1))
    (hi : InjOn G (ball (0 : ℂ) r ∩ QuantumZipper.H))
    {β : ℂ} (hβ : ‖β‖ = 1) (h0 : β*G 0 = -1) (s : Side) :
    ∃ p : ℝ, p ∈ s.ray ∧ (p : ℂ) ∈ ball (0 : ℂ) r ∧ ∃ q : ℚ, (q : ℝ) ∈ s.ray ∧
      β*G p = cayley ((q : ℝ) : ℂ) := by
  obtain ⟨δ,hδ,hδr,hn,hFd,hFr,hFm,hFi⟩ := standard_access hr hd hreal hm hi hβ h0
  have hF0 : cayleyInv (β*G 0) = 0 := by rw [h0]; simp [cayleyInv]
  obtain ⟨p,hp,hpm,q,hq,he⟩ := rational_on_flank hδ hFd hFr hFm hFi hF0 s
  refine ⟨p,hp,ball_subset_ball hδr.le hpm,q,hq,?_⟩
  rw [← he,cayley_cayleyInv (hn _ hpm)]

end IGBlueprint.Lib.N4_6RationalPole
