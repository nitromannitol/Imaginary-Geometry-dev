import IGBlueprint.Lib.N30_2FinReflect
import InteractingSLE.Foundations.Complex.RiemannMap

/-!
# Node 28.2, the landing chart: extension of a Riemann map to a free arc

`Bdry φ G O C`: `G` maps the unit disc onto `C`, and `φ` maps the part of the closed disc in the open set `O`
injectively, conformally inside, into `C`, with the points of the circle going to the boundary of `C`.
Then `G⁻¹ ∘ φ` extends to a relatively open embedding `Θ` of `O ∩ closedBall 0 1` into the closed disc
(`exists_theta`), and `G` extends to the image arc (`exists_hat`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N28_2P5

open IGBlueprint

/-- A Riemann map `G` of `C` and a chart `φ` of `C` at a part of its boundary. -/
structure Bdry (φ G : ℂ → ℂ) (O C : Set ℂ) : Prop where
  opn : IsOpen O
  cont : ContinuousOn φ (O ∩ closedBall 0 1)
  inj : InjOn φ (O ∩ closedBall 0 1)
  diff : DifferentiableOn ℂ φ (O ∩ ball 0 1)
  into : MapsTo φ (O ∩ ball 0 1) C
  off : ∀ x ∈ O ∩ sphere 0 1, φ x ∉ C
  gdiff : DifferentiableOn ℂ G (ball 0 1)
  gbij : BijOn G (ball 0 1) C

variable {φ G : ℂ → ℂ} {O C : Set ℂ}

theorem norm_cases {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1) : x ∈ ball (0 : ℂ) 1 ∨ x ∈ sphere (0 : ℂ) 1 := by
  rw [mem_closedBall] at hx
  rcases hx.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- The coordinate `x e^{iζ}` at a point of the circle. -/
def cir (x ζ : ℂ) : ℂ := x * Complex.exp (Complex.I * ζ)

theorem norm_cir {x : ℂ} (hx : ‖x‖ = 1) (ζ : ℂ) : ‖cir x ζ‖ = Real.exp (-ζ.im) := by
  rw [cir, norm_mul, hx, one_mul, Complex.norm_exp]; simp

theorem cir_zero (x : ℂ) : cir x 0 = x := by simp [cir]

theorem continuous_cir (x : ℂ) : Continuous (cir x) := by unfold cir; fun_prop

theorem differentiable_cir (x : ℂ) : Differentiable ℂ (cir x) := by unfold cir; fun_prop

theorem cir_ball {x : ℂ} (hx : ‖x‖ = 1) {ζ : ℂ} (h : 0 < ζ.im) : cir x ζ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_cir hx]; simpa using h

/-- Small neighbourhoods in the coordinate `ζ`. -/
theorem cir_small (x : ℂ) {N : Set ℂ} (hN : N ∈ 𝓝 x) : ∃ r > 0, ∀ ζ ∈ ball (0 : ℂ) r, cir x ζ ∈ N := by
  have h : cir x ⁻¹' N ∈ 𝓝 (0 : ℂ) := (continuous_cir x).continuousAt.preimage_mem_nhds (by rwa [cir_zero])
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 h
  exact ⟨r, hr, h⟩

/-- The inverse coordinate. -/
theorem cir_inv {x : ℂ} (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 x, z ∈ ball (0 : ℂ) 1 → ∃ ζ ∈ halfDisk r, cir x ζ = z := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  let f : ℂ → ℂ := fun z => -Complex.I * Complex.log (z / x)
  have hf : ContinuousAt f x := by
    refine continuousAt_const.mul (ContinuousAt.clog (continuousAt_id.div_const x) ?_)
    simp [hx0]
  have hf0 : f x = 0 := by simp [f, hx0]
  have h1 : ∀ᶠ z in 𝓝 x, f z ∈ ball (0 : ℂ) r := hf.preimage_mem_nhds (by rw [hf0]; exact ball_mem_nhds _ hr)
  have h2 : ∀ᶠ z in 𝓝 x, z ≠ 0 := isOpen_ne.mem_nhds hx0
  filter_upwards [h1, h2] with z hz hz0 hzb
  have e : cir x (f z) = z := by
    have : Complex.I * f z = Complex.log (z / x) := by
      simp only [f]; linear_combination (-Complex.log (z / x)) * Complex.I_sq
    rw [cir, this, Complex.exp_log (div_ne_zero hz0 hx0)]
    field_simp
  refine ⟨f z, N30_2Fin.mem_halfDisk.2 ⟨?_, by simpa using hz⟩, e⟩
  have h3 := norm_cir hx (f z)
  rw [e] at h3
  rw [mem_ball_zero_iff, h3] at hzb
  simpa using hzb

namespace Bdry

variable (h : Bdry φ G O C)
include h

theorem isOpen_C : IsOpen C := by
  rw [← h.gbij.image_eq]
  exact QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball h.gdiff h.gbij.injOn

/-- The transition map in the disc. -/
theorem trans_diff : DifferentiableOn ℂ (invFunOn G (ball 0 1) ∘ φ) (O ∩ ball 0 1) := by
  have h1 := QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball h.gdiff h.gbij.injOn
  rw [h.gbij.image_eq] at h1
  refine (h1.congr fun w hw => ?_).comp h.diff h.into
  obtain ⟨z, hz, rfl⟩ := h.gbij.surjOn hw
  rw [h.gbij.injOn.leftInvOn_invFunOn hz]
  exact (QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball h.gdiff h.gbij.injOn hz).symm

theorem trans_mem {z : ℂ} (hz : z ∈ O ∩ ball 0 1) : invFunOn G (ball 0 1) (φ z) ∈ ball (0 : ℂ) 1 ∧
    G (invFunOn G (ball 0 1) (φ z)) = φ z :=
  invFunOn_pos (h.gbij.surjOn (h.into hz))

/-- The transition map tends to the circle at the circle. -/
theorem trans_norm {x : ℂ} (hx : x ∈ O ∩ sphere 0 1) :
    Tendsto (fun z => ‖invFunOn G (ball 0 1) (φ z)‖) (𝓝[O ∩ ball 0 1] x) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : IsCompact (G '' closedBall 0 (1 - ε)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (h.gdiff.continuousOn.mono (closedBall_subset_ball (by linarith)))
  have hn : φ x ∉ G '' closedBall 0 (1 - ε) := by
    rintro ⟨w, hw, he⟩
    exact h.off x hx (he ▸ h.gbij.mapsTo (closedBall_subset_ball (by linarith) hw))
  have h1 : Tendsto φ (𝓝[O ∩ ball 0 1] x) (𝓝 (φ x)) :=
    (h.cont x ⟨hx.1, sphere_subset_closedBall hx.2⟩).mono_left
      (nhdsWithin_mono _ (inter_subset_inter_right _ ball_subset_closedBall))
  filter_upwards [h1 (hc.isClosed.isOpen_compl.mem_nhds hn), self_mem_nhdsWithin] with z hz hzO
  obtain ⟨h2, h3⟩ := h.trans_mem hzO
  have h4 : 1 - ε < ‖invFunOn G (ball 0 1) (φ z)‖ := by
    by_contra hcon
    exact hz ⟨_, mem_closedBall_zero_iff.2 (not_lt.1 hcon), h3⟩
  rw [mem_ball_zero_iff] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The boundary value of the transition map at a point of the circle, with the covering property. -/
theorem trans_value {x : ℂ} (hx : x ∈ O ∩ sphere 0 1) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ Tendsto (invFunOn G (ball 0 1) ∘ φ) (𝓝[O ∩ ball 0 1] x) (𝓝 ω) ∧
      ∀ N ∈ 𝓝 x, ∃ δ > 0, ball ω δ ∩ ball 0 1 ⊆ (invFunOn G (ball 0 1) ∘ φ) '' (N ∩ (O ∩ ball 0 1)) := by
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx.2
  obtain ⟨r, hr, hrO⟩ := cir_small x (h.opn.mem_nhds hx.1)
  have hin : MapsTo (cir x) (halfDisk r) (O ∩ ball 0 1) := fun ζ hζ =>
    ⟨hrO ζ hζ.2, cir_ball hx1 hζ.1⟩
  obtain ⟨ω, h1, h2, h3⟩ := N30_2Fin.boundary_value (Θ := (invFunOn G (ball 0 1) ∘ φ) ∘ cir x) hr
    (h.trans_diff.comp (differentiable_cir x).differentiableOn hin)
    (fun ζ hζ => (h.trans_mem (hin hζ)).1) (fun s hs => by
      have hs1 : cir x s ∈ O ∩ sphere 0 1 := by
        refine ⟨hrO _ ?_, ?_⟩
        · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hs
        · rw [mem_sphere_zero_iff_norm, norm_cir hx1]; simp
      refine (h.trans_norm hs1).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (continuous_cir x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [N30_2Fin.halfDisk_mem_nhdsWithin hs] with ζ hζ using hin hζ)
  refine ⟨ω, h1, ?_, fun N hN => ?_⟩
  · intro V hV
    have h4 := h2 hV
    rw [mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at h4
    obtain ⟨u, hu, hu2⟩ := h4
    obtain ⟨ρ, hρ, hρu⟩ := Metric.mem_nhds_iff.1 hu
    rw [mem_map]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (cir_inv hx1 hρ), self_mem_nhdsWithin] with z hz hzO
    obtain ⟨ζ, hζ, rfl⟩ := hz hzO.2
    exact hu2 ⟨hρu hζ.2, hζ.1⟩
  · obtain ⟨ρ, hρ, hρN⟩ := cir_small x hN
    obtain ⟨δ, hδ, h5⟩ := h3 ρ hρ
    refine ⟨δ, hδ, fun w hw => ?_⟩
    obtain ⟨ζ, hζ, he⟩ := h5 hw
    exact ⟨cir x ζ, ⟨hρN ζ hζ.1.2, hin hζ.2⟩, he⟩

omit h in
theorem sub_closure (hO : IsOpen O) : O ∩ closedBall (0 : ℂ) 1 ⊆ closure (O ∩ ball 0 1) := by
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact hO.inter_closure

/-- **The transition map up to the circle.** It is a relatively open embedding into the closed disc. -/
theorem exists_theta : ∃ Θ : ℂ → ℂ, ContinuousOn Θ (O ∩ closedBall 0 1) ∧ InjOn Θ (O ∩ closedBall 0 1) ∧
    (∀ x ∈ O ∩ ball 0 1, Θ x ∈ ball (0 : ℂ) 1 ∧ G (Θ x) = φ x) ∧ (∀ x ∈ O ∩ sphere 0 1, Θ x ∈ sphere (0 : ℂ) 1) ∧
    ∀ x ∈ O ∩ closedBall 0 1, ∀ N ∈ 𝓝 x, ∃ M ∈ 𝓝 (Θ x), M ∩ closedBall 0 1 ⊆ Θ '' (N ∩ (O ∩ closedBall 0 1)) := by
  set f := invFunOn G (ball 0 1) ∘ φ with hf
  set A := O ∩ ball (0 : ℂ) 1 with hA
  have hAo : IsOpen A := h.opn.inter isOpen_ball
  have hcl := sub_closure h.opn
  have hin : ∀ x ∈ A, extendFrom A f x = f x := fun x hx =>
    extendFrom_eq (subset_closure hx) ((h.trans_diff.continuousOn x hx))
  have hbd : ∀ x ∈ O ∩ sphere (0 : ℂ) 1, ‖extendFrom A f x‖ = 1 ∧ ∀ N ∈ 𝓝 x, ∃ δ > 0,
      ball (extendFrom A f x) δ ∩ ball 0 1 ⊆ f '' (N ∩ A) := fun x hx => by
    obtain ⟨ω, h1, h2, h3⟩ := h.trans_value hx
    rw [extendFrom_eq (hcl ⟨hx.1, sphere_subset_closedBall hx.2⟩) h2]
    exact ⟨h1, h3⟩
  have hcont : ContinuousOn (extendFrom A f) (O ∩ closedBall 0 1) := by
    refine continuousOn_extendFrom hcl fun x hx => ?_
    rcases norm_cases hx.2 with h1 | h1
    · exact ⟨_, h.trans_diff.continuousOn x ⟨hx.1, h1⟩⟩
    · obtain ⟨ω, -, h2, -⟩ := h.trans_value ⟨hx.1, h1⟩
      exact ⟨ω, h2⟩
  have hval : ∀ x ∈ A, extendFrom A f x ∈ ball (0 : ℂ) 1 ∧ G (extendFrom A f x) = φ x := fun x hx => by
    rw [hin x hx]; exact h.trans_mem hx
  have hinjA : InjOn f A := fun x hx y hy he => by
    have h1 := (h.trans_mem hx).2
    have h2 := (h.trans_mem hy).2
    have h3 : φ x = φ y := by rw [← h1, ← h2]; exact congrArg G he
    exact h.inj ⟨hx.1, ball_subset_closedBall hx.2⟩ ⟨hy.1, ball_subset_closedBall hy.2⟩ h3
  refine ⟨extendFrom A f, hcont, ?_, hval, fun x hx => mem_sphere_zero_iff_norm.2 (hbd x hx).1, ?_⟩
  · intro x hx y hy he
    rcases norm_cases hx.2 with h1 | h1 <;> rcases norm_cases hy.2 with h2 | h2
    · rw [hin x ⟨hx.1, h1⟩, hin y ⟨hy.1, h2⟩] at he
      exact hinjA ⟨hx.1, h1⟩ ⟨hy.1, h2⟩ he
    · have h3 := mem_ball_zero_iff.1 (hval x ⟨hx.1, h1⟩).1
      rw [he, (hbd y ⟨hy.1, h2⟩).1] at h3
      exact absurd h3 (lt_irrefl _)
    · have h3 := mem_ball_zero_iff.1 (hval y ⟨hy.1, h2⟩).1
      rw [← he, (hbd x ⟨hx.1, h1⟩).1] at h3
      exact absurd h3 (lt_irrefl _)
    · by_contra hne
      obtain ⟨N, hN, N', hN', hd⟩ := Filter.disjoint_iff.1 (disjoint_nhds_nhds.2 hne)
      obtain ⟨a1, a2⟩ := hbd x ⟨hx.1, h1⟩
      obtain ⟨b1, b2⟩ := hbd y ⟨hy.1, h2⟩
      obtain ⟨δ, hδ, a3⟩ := a2 N hN
      obtain ⟨δ', hδ', b3⟩ := b2 N' hN'
      rw [← he] at b3
      have h3 : extendFrom A f x ∈ closure (ball (0 : ℂ) 1) := by
        rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, a1]
      obtain ⟨w, hw, hw1⟩ := Metric.mem_closure_iff.1 h3 _ (lt_min hδ hδ')
      rw [dist_comm] at hw1
      obtain ⟨z, hz, hz1⟩ := a3 ⟨hw1.trans_le (min_le_left _ _), hw⟩
      obtain ⟨z', hz', hz1'⟩ := b3 ⟨hw1.trans_le (min_le_right _ _), hw⟩
      have h4 := hinjA hz.2 hz'.2 (hz1.trans hz1'.symm)
      exact Set.disjoint_left.1 hd hz.1 (h4 ▸ hz'.1)
  · intro x hx N hN
    rcases norm_cases hx.2 with h1 | h1
    · obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1 hN
      refine ⟨f '' (U ∩ A), ?_, ?_⟩
      · rw [hin x ⟨hx.1, h1⟩]
        exact (QuantumZipper.CA.isOpen_image_of_injOn hAo h.trans_diff hinjA (hUo.inter hAo)
          inter_subset_right).mem_nhds ⟨x, ⟨hxU, hx.1, h1⟩, rfl⟩
      · rintro _ ⟨⟨z, hz, rfl⟩, -⟩
        exact ⟨z, ⟨hU hz.1, hz.2.1, ball_subset_closedBall hz.2.2⟩, hin z hz.2⟩
    · obtain ⟨ρ, hρ, hρN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hN (h.opn.mem_nhds hx.1))
      obtain ⟨δ, hδ, h2⟩ := (hbd x ⟨hx.1, h1⟩).2 _ (closedBall_mem_nhds x hρ)
      have hsub : closedBall x ρ ∩ closedBall 0 1 ⊆ N ∩ (O ∩ closedBall 0 1) := fun z hz =>
        ⟨(hρN hz.1).1, (hρN hz.1).2, hz.2⟩
      have hcpt : IsCompact (extendFrom A f '' (closedBall x ρ ∩ closedBall 0 1)) :=
        ((isCompact_closedBall _ _).inter_right isClosed_closedBall).image_of_continuousOn
          (hcont.mono (hsub.trans inter_subset_right))
      refine ⟨ball (extendFrom A f x) δ, ball_mem_nhds _ hδ, ?_⟩
      refine Subset.trans ?_ (image_mono hsub)
      refine Subset.trans ?_ (closure_minimal (s := ball (extendFrom A f x) δ ∩ ball 0 1) ?_ hcpt.isClosed)
      · nth_rewrite 1 [← closure_ball (0 : ℂ) one_ne_zero]
        exact isOpen_ball.inter_closure
      · refine h2.trans ?_
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z, ⟨hz.1, ball_subset_closedBall hz.2.2⟩, hin z hz.2⟩

end Bdry

/-- The extension `Ĝ` of the Riemann map `G` to the arc `Θ '' (O ∩ sphere 0 1)`. -/
structure Hat (φ G Θ Gh : ℂ → ℂ) (O : Set ℂ) : Prop where
  tcont : ContinuousOn Θ (O ∩ closedBall 0 1)
  tinj : InjOn Θ (O ∩ closedBall 0 1)
  tball : ∀ x ∈ O ∩ ball 0 1, Θ x ∈ ball (0 : ℂ) 1
  tsph : ∀ x ∈ O ∩ sphere 0 1, Θ x ∈ sphere (0 : ℂ) 1
  topn : ∀ x ∈ O ∩ closedBall 0 1, ∀ N ∈ 𝓝 x, ∃ M ∈ 𝓝 (Θ x),
    M ∩ closedBall 0 1 ⊆ Θ '' (N ∩ (O ∩ closedBall 0 1))
  eq : EqOn Gh G (ball 0 1)
  val : ∀ x ∈ O ∩ closedBall 0 1, Gh (Θ x) = φ x
  cont : ContinuousOn Gh (ball 0 1 ∪ Θ '' (O ∩ closedBall 0 1))
  inj : InjOn Gh (ball 0 1 ∪ Θ '' (O ∩ closedBall 0 1))

theorem Hat.tmem {Θ Gh : ℂ → ℂ} (h : Hat φ G Θ Gh O) {x : ℂ} (hx : x ∈ O ∩ closedBall 0 1) :
    Θ x ∈ closedBall (0 : ℂ) 1 := by
  rcases norm_cases hx.2 with h1 | h1
  · exact ball_subset_closedBall (h.tball x ⟨hx.1, h1⟩)
  · exact sphere_subset_closedBall (h.tsph x ⟨hx.1, h1⟩)

/-- **The extension of the Riemann map to a free arc.** -/
theorem Bdry.exists_hat (h : Bdry φ G O C) : ∃ Θ Gh : ℂ → ℂ, Hat φ G Θ Gh O := by
  obtain ⟨Θ, h1, h2, h3, h4, h5⟩ := h.exists_theta
  let Gh : ℂ → ℂ := fun w => if ‖w‖ < 1 then G w else φ (invFunOn Θ (O ∩ closedBall 0 1) w)
  have he : EqOn Gh G (ball 0 1) := fun w hw => ite_eq_left (mem_ball_zero_iff.1 hw)
  have hv : ∀ x ∈ O ∩ closedBall 0 1, Gh (Θ x) = φ x := fun x hx => by
    rcases norm_cases hx.2 with h6 | h6
    · rw [he (h3 x ⟨hx.1, h6⟩).1, (h3 x ⟨hx.1, h6⟩).2]
    · have h7 := mem_sphere_zero_iff_norm.1 (h4 x ⟨hx.1, h6⟩)
      simp only [Gh, h7, lt_irrefl, ite_false]
      rw [h2.leftInvOn_invFunOn hx]
  have hmem : ∀ x ∈ O ∩ closedBall 0 1, Θ x ∈ closedBall (0 : ℂ) 1 := fun x hx => by
    rcases norm_cases hx.2 with h6 | h6
    · exact ball_subset_closedBall (h3 x ⟨hx.1, h6⟩).1
    · exact sphere_subset_closedBall (h4 x ⟨hx.1, h6⟩)
  refine ⟨Θ, Gh, h1, h2, fun x hx => (h3 x hx).1, h4, h5, he, hv, ?_, ?_⟩
  · rintro w (hw | ⟨x, hx, rfl⟩)
    · refine ContinuousAt.continuousWithinAt ?_
      refine ((h.gdiff.continuousOn).continuousAt (isOpen_ball.mem_nhds hw)).congr ?_
      filter_upwards [isOpen_ball.mem_nhds hw] with z hz using (he hz).symm
    · intro V hV
      rw [hv x hx] at hV
      have h6 := h.cont x hx hV
      rw [mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at h6
      obtain ⟨N, hN, h6⟩ := h6
      obtain ⟨M, hM, h7⟩ := h5 x hx N hN
      rw [mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨M, hM, fun z hz => ?_⟩
      have hz1 : z ∈ closedBall (0 : ℂ) 1 := by
        rcases hz.2 with h8 | ⟨y, hy, rfl⟩
        · exact ball_subset_closedBall h8
        · exact hmem y hy
      obtain ⟨y, hy, rfl⟩ := h7 ⟨hz.1, hz1⟩
      rw [mem_preimage, hv y hy.2]
      exact h6 hy
  · have key : ∀ w ∈ ball (0 : ℂ) 1 ∪ Θ '' (O ∩ closedBall 0 1),
        (w ∈ ball (0 : ℂ) 1 ∧ Gh w ∈ C) ∨ ∃ x ∈ O ∩ sphere 0 1, Θ x = w ∧ Gh w ∉ C := by
      rintro w (hw | ⟨x, hx, rfl⟩)
      · exact Or.inl ⟨hw, he hw ▸ h.gbij.mapsTo hw⟩
      · rcases norm_cases hx.2 with h6 | h6
        · have h7 := (h3 x ⟨hx.1, h6⟩).1
          exact Or.inl ⟨h7, he h7 ▸ h.gbij.mapsTo h7⟩
        · exact Or.inr ⟨x, ⟨hx.1, h6⟩, rfl, hv x hx ▸ h.off x ⟨hx.1, h6⟩⟩
    intro w hw w' hw' hww
    rcases key w hw with ⟨a1, a2⟩ | ⟨x, hx, rfl, a2⟩ <;> rcases key w' hw' with ⟨b1, b2⟩ | ⟨y, hy, rfl, b2⟩
    · rw [he a1, he b1] at hww
      exact h.gbij.injOn a1 b1 hww
    · exact absurd (hww ▸ a2) b2
    · exact absurd (hww ▸ b2) a2
    · have hx' : x ∈ O ∩ closedBall 0 1 := ⟨hx.1, sphere_subset_closedBall hx.2⟩
      have hy' : y ∈ O ∩ closedBall 0 1 := ⟨hy.1, sphere_subset_closedBall hy.2⟩
      rw [hv x hx', hv y hy'] at hww
      rw [h.inj hx' hy' hww]

end IGBlueprint.Lib.N28_2P5
