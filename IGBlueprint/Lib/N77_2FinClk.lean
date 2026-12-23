import IGBlueprint.Lib.N77_2FinNrm
import IGBlueprint.Lib.N74_1Kernel
import IGBlueprint.Lib.KoebeAreaBound

/-!
# Node 77.2: the capacity clock

`cap γ s` is the capacity of the piece up to time `s` and `cht γ s` its normalized chart. Along a window both are given by
the radial chain (`Win.cap_eq`, `Win.cht_eq`). The capacity is a strictly increasing continuous clock from `-∞` to `∞`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real NNReal

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N74_1Ray
open IGBlueprint.Lib.N74_1Scale (eq_of_reciprocalDisk exteriorInverse_eq)

/-- The capacity of the piece up to time `s`. -/
def cap (γ : ℝ → ℂ) (s : ℝ) : ℝ :=
  Classical.epsilon fun c => ∃ F, reciprocalDisk (seg γ s) c F ∧ ∀ x ∉ closure disc, F x = pole
/-- Its normalized chart. -/
def cht (γ : ℝ → ℂ) (s : ℝ) : SphereMap := exteriorInverse (seg γ s) (cap γ s)

/-- A larger hull has a larger capacity. -/
theorem cap_mono_aux {K K' : Set ℂ} (hK : (0 : ℂ) ∈ K) (hK' : (0 : ℂ) ∈ K') (hs : unboundedComp K ⊆ unboundedComp K')
    {s t : ℝ} {f₁ f₂ : SphereMap} (h₁ : reciprocalDisk K s f₁) (h₂ : reciprocalDisk K' t f₂) : t ≤ s := by
  have hD : IsOpen D := isOpen_ball
  have hd₂ := differentiableOn_recip h₂ hK'
  have hi₂ := injOn_recip h₂ hK'
  set E := QuantumZipper.CA.univalentOPH hD hd₂ hi₂ with hE
  have himg : ∀ z ∈ D, recip f₁ z ∈ recip f₂ '' D := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := h₂.1.1.2.2.1.surjOn (hs (mem_of_mem_D h₁ hz))
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨w, hw, by rw [recip_apply, recip_apply, hyz]⟩
  set φ : ℂ → ℂ := fun z => E.symm (recip f₁ z) with hφ
  have hφD : MapsTo φ D D := fun z hz => by
    have : recip f₁ z ∈ E.target := himg z hz
    exact E.map_target this
  have hφd : DifferentiableOn ℂ φ D :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm hD hd₂ hi₂).comp (differentiableOn_recip h₁ hK) himg
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hφ0 : φ 0 = 0 := by
    show E.symm (recip f₁ 0) = 0
    have h := QuantumZipper.CA.univalentOPH_symm_apply_apply hD hd₂ hi₂ h0D
    rw [recip_zero h₂] at h
    rw [recip_zero h₁]
    exact h
  have hcomp : ∀ z ∈ D, recip f₂ (φ z) = recip f₁ z := fun z hz =>
    QuantumZipper.CA.univalentOPH_apply_symm_apply hD hd₂ hi₂ (himg z hz)
  have hsch : ‖deriv φ 0‖ ≤ 1 := by
    refine Complex.norm_deriv_le_one_of_mapsTo_ball hφd (fun z hz => ?_) one_pos
    rw [hφ0]
    exact ball_subset_closedBall (hφD hz)
  have hev : recip f₁ =ᶠ[𝓝 0] recip f₂ ∘ φ := by
    filter_upwards [hD.mem_nhds h0D] with z hz
    exact (hcomp z hz).symm
  have hdφ : DifferentiableAt ℂ φ 0 := hφd.differentiableAt (hD.mem_nhds h0D)
  have hd2 : DifferentiableAt ℂ (recip f₂) (φ 0) := by
    rw [hφ0]
    exact hd₂.differentiableAt (hD.mem_nhds h0D)
  have hchain : deriv (recip f₁) 0 = deriv (recip f₂) 0 * deriv φ 0 := by
    rw [hev.deriv_eq, deriv_comp 0 hd2 hdφ, hφ0]
  have e₁ : deriv (recip f₁) 0 = (Real.exp (-s) : ℂ) := h₁.2.2
  have e₂ : deriv (recip f₂) 0 = (Real.exp (-t) : ℂ) := h₂.2.2
  rw [e₁, e₂] at hchain
  have hn := congrArg norm hchain
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at hn
  have h3 : Real.exp (-s) ≤ Real.exp (-t) := by
    rw [hn]; exact mul_le_of_le_one_right (Real.exp_pos _).le hsch
  linarith [Real.exp_le_exp.1 h3]

namespace Fut

variable {γ : ℝ → ℂ} (h : Fut γ)
include h

theorem cht_spec (s : ℝ) : reciprocalDisk (seg γ s) (cap γ s) (cht γ s) ∧ ∀ x ∉ closure disc, cht γ s x = pole := by
  have h1 := Classical.epsilon_spec (p := fun c => ∃ F, reciprocalDisk (seg γ s) c F ∧ ∀ x ∉ closure disc, F x = pole)
    (exists_chart h.cont h.zero h.ne s)
  exact Classical.epsilon_spec (p := fun F => reciprocalDisk (seg γ s) (cap γ s) F ∧ ∀ x ∉ closure disc, F x = pole) h1

theorem cap_mono : Monotone (cap γ) := fun _ _ hab =>
  cap_mono_aux (zero_mem_seg γ _) (zero_mem_seg γ _) (ex_anti γ hab) (h.cht_spec _).1 (h.cht_spec _).1

/-- Windows in the normalized charts. -/
theorem win (S : ℝ) : ∃ δ > 0, ∀ s₀ ∈ Ioc (S - δ) S, ∃ (W : Angle) (k : ℝ → ℝ), Win γ (cht γ s₀) s₀ (S + δ) W k := by
  obtain ⟨δ, hδ, H⟩ := h.exists_win S
  exact ⟨δ, hδ, fun s₀ hs₀ => H s₀ hs₀ _ (h.cht_spec s₀).1.1 (h.cht_spec s₀).1.2.1
    (exists_inv (zero_mem_seg γ s₀) (h.cht_spec s₀).1)⟩

end Fut

namespace Win

variable {γ : ℝ → ℂ} {s₀ S₁ : ℝ} {W : Angle} {k : ℝ → ℝ} (w : Win γ (cht γ s₀) s₀ S₁ W k) (h : Fut γ)
include w h

theorem cap_eq {t : ℝ} (ht : t ∈ Icc s₀ S₁) : cap γ t = cap γ s₀ + k t :=
  cap_unique (zero_mem_seg γ t) (h.cht_spec t).1 (w.reciprocal h (h.cht_spec s₀).1 ht)

theorem cht_eq {t : ℝ} (ht : t ∈ Icc s₀ S₁) : cht γ t = cmp (cht γ s₀) W (k t).toNNReal := by
  have h1 := w.reciprocal h (h.cht_spec s₀).1 ht
  rw [← w.cap_eq h ht] at h1
  exact eq_of_reciprocalDisk (zero_mem_seg γ t) (h.cht_spec t).1 h1 (h.cht_spec t).2 fun x hx => cmp_off _ _ _ hx

end Win

namespace Fut

variable {γ : ℝ → ℂ} (h : Fut γ)
include h

theorem cap_strict : StrictMono (cap γ) := by
  intro a b hab
  obtain ⟨δ, hδ, H⟩ := h.win a
  obtain ⟨W, k, w⟩ := H a ⟨by linarith, le_rfl⟩
  have h1 : a < min b (a + δ) := lt_min hab (by linarith)
  have h2 : min b (a + δ) ∈ Icc a (a + δ) := ⟨h1.le, min_le_right _ _⟩
  have h3 := w.km ⟨le_rfl, by linarith⟩ h2 h1
  rw [w.k0] at h3
  have h4 := w.cap_eq h h2
  linarith [h.cap_mono (min_le_left b (a + δ))]

theorem cap_cont : Continuous (cap γ) := by
  refine continuous_iff_continuousAt.2 fun S => ?_
  obtain ⟨δ, hδ, H⟩ := h.win S
  obtain ⟨W, k, w⟩ := H (S - δ / 2) ⟨by linarith, by linarith⟩
  have h1 : ContinuousOn (cap γ) (Icc (S - δ / 2) (S + δ)) :=
    (continuousOn_const.add w.kc).congr fun t ht => w.cap_eq h ht
  exact h1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- The path up to time `s` is in the disc of radius `4 exp (cap s)`. -/
theorem norm_le {s : ℝ} {z : ℂ} (hz : z ∈ seg γ s) : ‖z‖ ≤ 4 * Real.exp (cap γ s) :=
  (KoebeAreaBound.exterior_estimates (h.cht_spec s).1 (zero_mem_seg γ s)).1 z fun hh => not_mem_of_ex hh hz

theorem cap_top : Tendsto (cap γ) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have h1 := (tendsto_norm_cobounded_atTop.comp h.inf).eventually_gt_atTop (4 * Real.exp M)
  filter_upwards [h1] with s hs
  have h2 := h.norm_le (s := s) (Or.inr ⟨s, self_mem_Iic, rfl⟩)
  have h3 : Real.exp M < Real.exp (cap γ s) := by
    have : 4 * Real.exp M < ‖γ s‖ := hs
    linarith
  exact (Real.exp_lt_exp.1 h3).le

/-- A small piece has a small capacity. -/
theorem cap_le {s ε : ℝ} (hε : 0 < ε) (hs : ∀ z ∈ seg γ s, ‖z‖ ≤ ε) : cap γ s ≤ Real.log ε := by
  have hF := (h.cht_spec s).1
  have hE : ∀ z : ℂ, ε < ‖z‖ → pt z ∈ Ex γ s := by
    intro z hz
    have hc : IsPreconnected {w : ℂ | ε < ‖w‖} := by
      have h1 : {w : ℂ | ε < ‖w‖} = Complex.exp '' {w : ℂ | Real.log ε < w.re} := by
        ext w
        constructor
        · intro (hw : ε < ‖w‖)
          have hw0 : w ≠ 0 := norm_pos_iff.1 (hε.trans hw)
          exact ⟨Complex.log w, by show _ < (Complex.log w).re; rw [Complex.log_re]; exact Real.log_lt_log hε hw,
            Complex.exp_log hw0⟩
        · rintro ⟨v, hv, rfl⟩
          show ε < _
          rw [Complex.norm_exp, ← Real.log_lt_iff_lt_exp hε]; exact hv
      rw [h1]
      exact ((convex_halfSpace_re_gt (Real.log ε)).isPreconnected).image _ Complex.continuous_exp.continuousOn
    obtain ⟨w, hw1, hw2⟩ := ((far_ex h.cont h.zero s).and
      (tendsto_norm_cobounded_atTop.eventually_gt_atTop ε)).exists
    refine subset_ex hc ?_ (show w ∈ {w : ℂ | ε < ‖w‖} from hw2) hw1 ⟨z, hz, rfl⟩
    exact disjoint_left.2 fun v hv hv' => absurd (hs v hv') (not_le.2 hv)
  have h1 := N74_1Kernel.radius_le hF (zero_mem_seg γ s) (ρ := ε⁻¹) (inv_pos.2 hε) fun v hv => by
    by_cases hv0 : v = 0
    · exact ⟨0, mem_ball_self one_pos, by rw [recip_zero hF, hv0]⟩
    · have h2 : ε < ‖v⁻¹‖ := by
        rw [norm_inv]; exact (lt_inv_comm₀ hε (norm_pos_iff.2 hv0)).2 (mem_ball_zero_iff.1 hv)
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hF.1.1.2.2.1.surjOn (hE _ h2)
      exact ⟨z, hz, by rw [recip_apply, e]; exact inv_inv v⟩
  have h2 := Real.log_le_log (inv_pos.2 hε) h1
  rw [Real.log_exp, Real.log_inv] at h2
  linarith

theorem cap_bot : Tendsto (cap γ) atBot atBot := by
  refine tendsto_atBot.2 fun M => ?_
  have h1 : ∀ᶠ t in atBot, ‖γ t‖ < Real.exp M := by
    have := h.zero.norm
    rw [norm_zero] at this
    exact this.eventually (Iio_mem_nhds (Real.exp_pos M))
  obtain ⟨T, hT⟩ := eventually_atBot.1 h1
  filter_upwards [eventually_le_atBot T] with s hs
  have h2 := h.cap_le (s := s) (Real.exp_pos M) (by
    rintro z (rfl | ⟨r, hr, rfl⟩)
    · rw [norm_zero]; exact (Real.exp_pos M).le
    · exact (hT r (le_trans hr hs)).le)
  rwa [Real.log_exp] at h2

/-- The capacity clock as a homeomorphism. -/
def clk : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (cap γ) h.cap_strict (h.cap_cont.surjective h.cap_top h.cap_bot)

theorem clk_apply (s : ℝ) : h.clk s = cap γ s := rfl

theorem clk_symm (t : ℝ) : cap γ (h.clk.symm t) = t := h.clk.apply_symm_apply t

end Fut

end IGBlueprint.Lib.N77_2Fin
