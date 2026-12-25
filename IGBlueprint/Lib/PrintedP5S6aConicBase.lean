import IGBlueprint.Lib.PrintedP5S6aClaim
import IGBlueprint.Lib.N29_1B

/-! The trace of a simple ray as an arc, the tip logarithm on the circle, and the difference of two heights of one line. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedP5

open Set Filter Topology Metric Complex
open scoped Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (puncDisc)

/-- The trace of a simple ray up to time `T`, as an arc from the seed to the tip. -/
def traceArc (e : PlaneRay) (T τ : ℝ) : ℂ := if τ = 0 then 0 else e.η (T + Real.log τ)

theorem traceArc_of_pos {e : PlaneRay} {T τ : ℝ} (h : 0 < τ) :
    traceArc e T τ = e.η (T + Real.log τ) := by
  rw [traceArc, if_neg h.ne']

theorem traceArc_zero (e : PlaneRay) (T : ℝ) : traceArc e T 0 = 0 := by
  rw [traceArc, if_pos rfl]

theorem traceArc_exp (e : PlaneRay) (T s : ℝ) : traceArc e T (Real.exp (s - T)) = e.η s := by
  rw [traceArc_of_pos (Real.exp_pos _), Real.log_exp, add_sub_cancel]

theorem arcData_traceArc {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) (hi : InjOn e.η (Iic T))
    (hne : ∀ t ≤ T, e.η t ≠ 0) : ArcData (traceArc e T) := by
  have hle : ∀ τ ∈ Icc (0 : ℝ) 1, T + Real.log τ ≤ T := fun τ hτ => by
    linarith [Real.log_nonpos hτ.1 hτ.2]
  refine ⟨fun τ hτ => ?_, fun a ha b hb hab => ?_⟩
  · rcases eq_or_lt_of_le hτ.1 with h0 | h0
    · subst h0
      refine continuousWithinAt_sdiff_self.1 ?_
      show Tendsto (traceArc e T) (𝓝[Icc 0 1 \ {0}] 0) (𝓝 (traceArc e T 0))
      rw [traceArc_zero]
      have h1 : Tendsto (fun τ => T + Real.log τ) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) atBot :=
        tendsto_atBot_add_const_left _ T
          (Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun x hx => hx.2))
      refine (hg.1.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (traceArc_of_pos (lt_of_le_of_ne hx.1.1 (Ne.symm hx.2))).symm
    · have h1 : ContinuousWithinAt (fun τ => e.η (T + Real.log τ)) (Icc 0 1 ∩ Ioi 0) τ := by
        refine ContinuousWithinAt.comp (g := e.η) (f := fun τ => T + Real.log τ) (t := Iic T)
          (hg.2.2.1 _ (hle τ hτ)) ?_ fun x hx => hle x hx.1
        exact (continuousAt_const.add (Real.continuousAt_log h0.ne')).continuousWithinAt
      have h2 : ContinuousWithinAt (traceArc e T) (Icc 0 1 ∩ Ioi 0) τ :=
        h1.congr (fun x hx => traceArc_of_pos hx.2) (traceArc_of_pos h0)
      exact (continuousWithinAt_inter (Ioi_mem_nhds h0)).1 h2
  · rcases eq_or_lt_of_le ha.1 with a0 | a0 <;> rcases eq_or_lt_of_le hb.1 with b0 | b0
    · rw [← a0, ← b0]
    · rw [← a0, traceArc_zero, traceArc_of_pos b0] at hab
      exact absurd hab.symm (hne _ (hle b hb))
    · rw [← b0, traceArc_zero, traceArc_of_pos a0] at hab
      exact absurd hab (hne _ (hle a ha))
    · rw [traceArc_of_pos a0, traceArc_of_pos b0] at hab
      exact Real.log_injOn_pos a0 b0 (add_left_cancel (hi (hle a ha) (hle b hb) hab))

theorem baseArc_traceArc {e : PlaneRay} {T : ℝ} :
    baseArc (traceArc e T) = e.trace T := by
  have h : baseArc (traceArc e T) = traceArc e T '' Icc 0 1 := by
    simp only [baseArc, traceArc_zero, sub_zero]
  rw [h]
  apply Subset.antisymm
  · rintro z ⟨τ, hτ, rfl⟩
    rcases eq_or_lt_of_le hτ.1 with h0 | h0
    · rw [← h0, traceArc_zero]
      exact mem_insert _ _
    · rw [traceArc_of_pos h0]
      exact mem_insert_of_mem _ (mem_image_of_mem _
        (show T + Real.log τ ≤ T by linarith [Real.log_nonpos hτ.1 hτ.2]))
  · refine insert_subset ⟨0, ⟨le_rfl, zero_le_one⟩, traceArc_zero e T⟩ ?_
    rintro z ⟨s, hs, rfl⟩
    exact ⟨Real.exp (s - T), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (sub_nonpos.2 hs)⟩,
      traceArc_exp e T s⟩

/-- The tip logarithm at time `T`, read on the circle from any logarithm `N` of `u F(u) / e^T`. -/
theorem tipLog_of_log {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) {N : ℂ → ℂ}
    (hNd : DifferentiableOn ℂ N (ball 0 1)) (hN0 : N 0 = 0)
    (hN : ∀ u ∈ (puncDisc : Set ℂ), Complex.exp (N u) = u * F (e.trace T) u / Real.exp T)
    {c : ℂ} (hc : Tendsto N (𝓝[(puncDisc : Set ℂ)] cis (-e.U T)) (𝓝 c)) :
    e.tipLog T = (T : ℂ) + c + e.U T * I := by
  have hK : Hull (e.trace T) := hull_trace hg le_rfl
  obtain ⟨-, -, -⟩ := Hull.ray_eq (e := e) (K := e.trace T) (by rw [capOf_trace hg le_rfl])
  have hinv : localCoord (e.inv T) = F (e.trace T) := by
    have h1 := (Hull.ray_eq (e := e) (K := e.trace T) (by rw [capOf_trace hg le_rfl])).1
    rw [capOf_trace hg le_rfl] at h1
    rw [h1]
    rfl
  set B : ℂ → ℂ := fun z => if z = 0 then 1 else
    (Real.exp (-T) : ℂ) * z * localCoord (e.inv T) z with hB
  have hNB : ∀ x ∈ D, Complex.exp (N x) = B x := by
    intro x hx
    rcases eq_or_ne x 0 with h0 | h0
    · simp only [hB, h0, if_true, hN0, Complex.exp_zero]
    · have hp : x ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨mem_ball_zero_iff.1 hx, h0⟩
      simp only [hB, if_neg h0, hinv]
      rw [hN x hp, Real.exp_neg, Complex.ofReal_inv]
      ring
  have hex : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ g 0 = 0 ∧ ∀ x ∈ D, Complex.exp (g x) = B x :=
    ⟨N, hNd, hN0, hNB⟩
  have hspec : DifferentiableOn ℂ (logAt D B 0 0) D ∧ logAt D B 0 0 0 = 0 ∧
      ∀ x ∈ D, Complex.exp (logAt D B 0 0 x) = B x := Classical.epsilon_spec hex
  have hsub : (puncDisc : Set ℂ) ⊆ D := fun z hz => mem_ball_zero_iff.2 (mem_punc.1 hz).1
  have heq : EqOn (logAt D B 0 0) N D := by
    intro x hx
    have hD : IsPreconnected D := (convex_ball (0 : ℂ) 1).isPreconnected
    have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
    have h1 : logAt D B 0 0 x - N x = logAt D B 0 0 0 - N 0 := by
      refine const_of_exp_eq_one (f := fun y => logAt D B 0 0 y - N y) hD
        (hspec.1.continuousOn.sub hNd.continuousOn) (fun y hy => ?_) hx h0
      rw [Complex.exp_sub, hspec.2.2 y hy, hNB y hy]
      exact div_self (hNB y hy ▸ Complex.exp_ne_zero _)
    rw [hspec.2.1, hN0, sub_zero, sub_eq_zero] at h1
    exact h1
  set ξ := cis (-e.U T) with hξ
  have hξ0 : ξ ≠ 0 := Complex.exp_ne_zero _
  have hfil : 𝓝[D] ξ = 𝓝[(puncDisc : Set ℂ)] ξ := by
    have h1 : (puncDisc : Set ℂ) = D ∩ {0}ᶜ := by
      ext z
      rw [SetLike.mem_coe, ← SetLike.mem_coe, mem_punc]
      simp [D]
    rw [h1]
    exact (nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hξ0))).symm
  have hlim : limUnder (𝓝[D] ξ) (logAt D B 0 0) = c := by
    have : (𝓝[(puncDisc : Set ℂ)] ξ).NeBot := neBot_punc (norm_cis' _)
    rw [hfil]
    refine Tendsto.limUnder_eq (hc.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (heq (hsub hz)).symm
  show (T : ℂ) + limUnder (𝓝[D] ξ) (logAt D B 0 0) + e.U T * I = _
  rw [hlim]

/-- The two heights of one line differ by an explicit function on the exterior. -/
theorem conic_sub_ordinary {k α β : ℝ} (hk : 0 < k) {e : PlaneRay} {T : ℝ} {w y : ℂ} {Q : ℂ → ℂ}
    (hQ : Q = e.extLog T (fun x => x * e.jCoord T x / Real.exp T))
    (hw : w ∈ e.exterior T) (hj : e.jCoord T w = y) :
    e.mean (Seed.flow k α β) T w - e.mean (Seed.flow k 0 0) T w =
      -π * α - α * (-(e.U T + e.X T)) - 2 * α * (1 - y * cis (-(-(e.U T + e.X T)))).arg +
        α * (Q w).im + β * ((Q w).re + T) := by
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hρ : (Seed.flow k α β).ρ = (Seed.flow k 0 0).ρ + 2 * α * Real.sqrt k := by
    have hlam : lam k = π / Real.sqrt k := rfl
    show 2 - k + fullTurn * α / lam k = 2 - k + fullTurn * 0 / lam k + 2 * α * Real.sqrt k
    rw [hlam, show fullTurn = 2 * π from rfl]
    field_simp
    ring
  have hC : (Seed.flow k α β).C = (Seed.flow k 0 0).C - π * α := by
    rw [Seed.C, Seed.C, hρ]
    show π * chi k / 2 - ((Seed.flow k 0 0).ρ + 2 * α * Real.sqrt k) * π / (2 * Real.sqrt k) =
      π * chi k / 2 - (Seed.flow k 0 0).ρ * π / (2 * Real.sqrt k) - π * α
    field_simp
    ring
  have ha : (Seed.flow k α β).a = (Seed.flow k 0 0).a + α := by
    have hlam : lam k = π / Real.sqrt k := rfl
    simp only [Seed.a, Seed.A, Seed.r, hρ, show fullTurn = 2 * π from rfl]
    rw [show (Seed.flow k α β).σ = chi k from rfl, show (Seed.flow k 0 0).σ = chi k from rfl,
      show (Seed.flow k α β).q = k from rfl, show (Seed.flow k 0 0).q = k from rfl, hlam]
    field_simp
    ring
  have hlift : ∀ ρ : ℝ, e.lifted ρ T = CircleWord.reciprocal (-e.U T) (-(e.U T + e.X T)) ρ :=
    fun _ => rfl
  rw [PlaneRay.mean, PlaneRay.mean, ite_eq_left hw, ite_eq_left hw, PlaneRay.extMean,
    PlaneRay.extMean, hj, hlift, hlift, harmonic_word, harmonic_word]
  simp only [PlaneRay.chartTerm]
  rw [← hQ, hC, ha, hρ, show (Seed.flow k α β).q = k from rfl,
    show (Seed.flow k 0 0).q = k from rfl, show (Seed.flow k α β).σ = chi k from rfl,
    show (Seed.flow k 0 0).σ = chi k from rfl, show (Seed.flow k α β).b = β from rfl,
    show (Seed.flow k 0 0).b = 0 from rfl]
  field_simp
  ring

/-- A point of the circle has an angle in any window of one turn. -/
theorem exists_angle_window (θ₀ : ℝ) {a : ℂ} (ha : ‖a‖ = 1) :
    ∃ t ∈ Ico θ₀ (θ₀ + 2 * π), cis t = a := by
  have h2π : 0 < 2 * π := by positivity
  refine ⟨toIcoMod h2π θ₀ a.arg, toIcoMod_mem_Ico _ _ _, ?_⟩
  have h2 : toIcoMod h2π θ₀ a.arg = a.arg + ((-toIcoDiv h2π θ₀ a.arg : ℤ) : ℝ) * (2 * π) := by
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  rw [h2, cis_add_int]
  have := Complex.norm_mul_exp_arg_mul_I a
  rw [ha, Complex.ofReal_one, one_mul] at this
  exact this

end IGBlueprint.PrintedP5
