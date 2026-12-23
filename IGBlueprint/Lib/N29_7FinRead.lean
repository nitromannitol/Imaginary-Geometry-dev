import IGBlueprint.Lib.N29_7FinSlit
import IGBlueprint.Lib.N29_7FinCond
import IGBlueprint.Lib.N24_3FinTopo

/-! The means outside the stopped traces converge along the ray, locally uniformly on the projection
of every calibrated lens, and the limit is read through the lens. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N22_1Fin
  IGBlueprint.Lib.N28_4Fin

variable {e : PlaneRay} {p : Seed} {θ : ℝ} {l : Lens}

/-- Almost sure properties of the ray pass from the entrance law to the law of the ray. -/
theorem ae_ray_of_entrance (hp : p.good) (hk : p.q < 4) {Q : PlaneRay → Prop}
    (h : ∀ᵐ x ∂entrance p, Q x.1) : ∀ᵐ e ∂p.rayLaw, Q e := by
  have := N24_5.Closed.isProb_entrance hp
  have hN := ae_ray_nice hp hk
  have hE := ae_ray_entrance hp hk
  rw [← N24_5.Closed.map_fst_entrance hp] at hN ⊢
  exact ae_map_of_ae' measurable_fst (stdAe_plane hp (hE.mono fun x hx => hx.1.full.st.1))
    (stdAe_ray (hN.mono fun e he => he.1.full.st.1)) h

theorem ae_banks (hp : p.good) (hk : p.q < 4) : ∀ᵐ e ∂p.rayLaw, ∀ k : ℕ, e.hasBanks p k := by
  have := N24_5.Closed.isProb_entrance hp
  refine ae_ray_of_entrance hp hk (ae_all_iff.2 fun k => ?_)
  obtain ⟨M, n, hM⟩ := exists_stopData (N24_5.Closed.isEntrance hp).2.1
    (N25_1Fin.stop_const (ν := entrance p) (k : ℝ))
  exact hM.rep.mono fun x hx => hx.1

/-- The mean outside the whole ray. -/
def mlim (p : Seed) (e : PlaneRay) (z : ℂ) : ℝ := limUnder atTop fun k : ℕ => e.mean p k z

/-- The mean outside the whole ray, read through a lens. -/
def coneMean (p : Seed) (l : Lens) (ζ : ℂ) : ℝ :=
  cone0 p ζ + (p.A + p.σ) * (l.liftMap ζ).im + p.b * (l.liftMap ζ).re + p.σ * l.argument ζ

theorem argument_eq {T : ℂ → ℂ → ℝ} {Θ : ℂ × ℂ → ℝ} (hT : l.turn = T) (hΘ : Diag l.liftMap T Θ) {z : ℂ}
    (hz : z ∈ H) : l.argument z = Θ (z, z) := by
  subst hT
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have h1 : Tendsto (fun w => Θ (z, w)) (𝓝[≠] z) (𝓝 (Θ (z, z))) := by
    have hzz : ((z, z) : ℂ × ℂ) ∈ H ×ˢ H := ⟨hz, hz⟩
    have h2 := (hΘ.cont.continuousAt ((ho.prod ho).mem_nhds hzz)).tendsto
    exact (h2.comp (Continuous.prodMk_right z).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  refine Tendsto.limUnder_eq (h1.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)] with w hw hwH
  exact (hΘ.eq (z, w) ⟨hz, hwH⟩ (Ne.symm hw)).symm

/-- The projection of the half plane by a lens. -/
theorem project_eq (l : Lens) : l.project = cexp ∘ l.liftMap := rfl

/-- The chart facts of a lens of a clean ray. -/
theorem Clean.chart (h : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) :
    DifferentiableOn ℂ l.project H ∧ BijOn l.project H l.physical ∧ l.physical ⊆ slit e ∧ IsOpen l.physical := by
  obtain ⟨hL, -⟩ := exists_cellmap h.fine p θ hl
  obtain ⟨z, -, hz⟩ := h.comp hl
  refine ⟨Complex.differentiable_exp.comp_differentiableOn hL.diff, ⟨fun z hz => ?_, ?_, ?_⟩, ?_, physical_open l⟩
  · exact mem_image_of_mem _ (hL.maps hz)
  · intro a ha b hb hab
    exact hL.inj (H_sub ha) (H_sub hb) ((bijOn_gap h.fine.line h.below).injOn (h.dom_sub hl (hL.maps ha))
      (h.dom_sub hl (hL.maps hb)) hab)
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hL.surj hw
    exact ⟨a, ha, rfl⟩
  · rw [hz]; exact connectedComponentIn_subset _ _

/-- **The means along the ray, read through a based lens.** -/
theorem Clean.close (h : Clean e) (hp : p.good) (hb : l.based p θ e.sequence) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ t₀, ∀ t ≥ t₀, ∀ ζ ∈ H, ‖ζ‖ ≤ M → |e.mean p t (l.project ζ) - coneMean p l ζ| ≤ ε := by
  obtain ⟨hL, τ, σ, C⟩ := exists_cellmap h.fine p θ hb.1
  obtain ⟨Θ, hΘ⟩ := C.exists_diag
  have hcal := (calibrated_iff h.fine p θ C rfl rfl).1 hb.2
  obtain ⟨-, hbij, hsub, -⟩ := h.chart hb.1
  have hslit : ∀ z ∈ H, ∀ t, cexp (l.liftMap z) ≠ e.η t := fun z hz t ht =>
    hsub (hbij.mapsTo hz) (Or.inr ⟨t, ht.symm⟩)
  obtain ⟨t₀, ht₀⟩ := mean_close C hΘ hcal hbij.injOn hslit hp hM hε
  refine ⟨t₀, fun t ht ζ hζ hζM => ?_⟩
  have h1 := ht₀ t ht ζ hζ hζM
  have h2 : e.mean p t (l.project ζ) - coneMean p l ζ = mread e p t l.liftMap Θ ζ - cone0 p ζ := by
    unfold mread coneMean
    rw [argument_eq rfl hΘ hζ]
    show e.mean p t (cexp (l.liftMap ζ)) - _ = _
    ring
  rwa [h2]

theorem Clean.tendsto (h : Clean e) (hp : p.good) (hb : l.based p θ e.sequence) {ζ : ℂ} (hζ : ζ ∈ H) :
    Tendsto (fun k : ℕ => e.mean p k (l.project ζ)) atTop (𝓝 (coneMean p l ζ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := h.close hp hb (M := ‖ζ‖ + 1) (by positivity) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_ge t₀
  refine ⟨K, fun k hk => ?_⟩
  have := ht₀ k (hK.trans (by exact_mod_cast hk)) ζ hζ (by linarith)
  rw [Real.dist_eq]; linarith

theorem Clean.mlim_eq (h : Clean e) (hp : p.good) (hb : l.based p θ e.sequence) {ζ : ℂ} (hζ : ζ ∈ H) :
    mlim p e (l.project ζ) = coneMean p l ζ := (h.tendsto hp hb hζ).limUnder_eq

/-- A compact part of the projection is covered by a bounded part of the half plane. -/
theorem Clean.bounded (h : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1))
    {K : Set ℂ} (hK : IsCompact K) (hKl : K ⊆ l.physical) :
    ∃ M : ℝ, 0 < M ∧ ∀ y ∈ K, ∃ ζ ∈ H, ‖ζ‖ ≤ M ∧ l.project ζ = y := by
  obtain ⟨hd, hbij, -, -⟩ := h.chart hl
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hO : ∀ n : ℕ, IsOpen (l.project '' (H ∩ ball 0 ((n : ℝ) + 1))) := fun n =>
    N24_3Fin.isOpen_image (ho.inter isOpen_ball) (hd.mono inter_subset_left) (hbij.injOn.mono inter_subset_left)
  have hcov : K ⊆ ⋃ n : ℕ, l.project '' (H ∩ ball 0 ((n : ℝ) + 1)) := fun y hy => by
    obtain ⟨ζ, hζ, rfl⟩ := hbij.surjOn (hKl hy)
    obtain ⟨n, hn⟩ := exists_nat_gt ‖ζ‖
    exact mem_iUnion.2 ⟨n, ζ, ⟨hζ, by rw [mem_ball_zero_iff]; linarith⟩, rfl⟩
  have hmono : Monotone fun n : ℕ => l.project '' (H ∩ ball 0 ((n : ℝ) + 1)) := fun m n hmn =>
    image_mono (inter_subset_inter_right _ (ball_subset_ball (by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith)))
  obtain ⟨n, hn⟩ := hK.elim_directed_cover _ hO hcov hmono.directed_le
  refine ⟨(n : ℝ) + 1, by positivity, fun y hy => ?_⟩
  obtain ⟨ζ, ⟨h1, h2⟩, rfl⟩ := hn hy
  exact ⟨ζ, h1, (mem_ball_zero_iff.1 h2).le, rfl⟩

/-- **The means along the ray converge locally uniformly on the projection of a based lens.** -/
theorem Clean.uniform (h : Clean e) (hp : p.good) (hb : l.based p θ e.sequence) :
    TendstoLocallyUniformlyOn (fun (k : ℕ) z => e.mean p k z) (mlim p e) atTop l.physical := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (physical_open l)]
  intro K hKl hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M, hM, hKM⟩ := h.bounded hb.1 hK hKl
  obtain ⟨t₀, ht₀⟩ := h.close hp hb hM (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_ge t₀
  filter_upwards [eventually_ge_atTop N] with k hk y hy
  obtain ⟨ζ, hζ, hζM, rfl⟩ := hKM y hy
  have := ht₀ k (hN.trans (by exact_mod_cast hk)) ζ hζ hζM
  rw [h.mlim_eq hp hb hζ, dist_comm, Real.dist_eq]
  linarith

end IGBlueprint.Lib.N29_7Fin
