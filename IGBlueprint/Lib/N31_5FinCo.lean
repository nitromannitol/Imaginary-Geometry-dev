import IGBlueprint.Lib.N31_5FinDefsB
import IGBlueprint.Lib.N31_5FinCoE

/-!
# Node 31.5, step `CommonNear`

At a common isolated visit the two pasts are the same set near the visit, so one canonical chart of a rational disc is flat
over the bank charts of both rays. Read in this chart, the fields have the two heights, and the arguments of the two bank
charts differ by the difference of two short secants. So a constant value of the difference of the fields is the
difference of the heights (`commonNear`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Bank Reads FlatAt shd half_shd real_shd)

namespace Com

/-- A bank with times in a neighbourhood of the visit and positions in a neighbourhood of the point. -/
theorem small_bank {d : Side} {e : PlaneRay} {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} {q s r : ℝ} {φ : ℂ → ℂ} {A : ℂ → ℂ → ℝ}
    {T : ℝ → ℝ} (hB : Bank d e F L q s r φ A T) {M : Set ℝ} (hM : M ∈ 𝓝 s) :
    ∃ r' ∈ Ioc 0 r, ∀ x ∈ Ioo (-r') r', T x ∈ M := by
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith [hB.rpos], hB.rpos⟩
  have h1 := hB.tcont.continuousAt (Ioo_mem_nhds h0.1 h0.2)
  obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 (h1.preimage_mem_nhds (by rwa [hB.zero]))
  refine ⟨min r η, ⟨lt_min hB.rpos hη, min_le_left _ _⟩, fun x hx => hb ?_⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [hx.1, min_le_right r η], hx.2.trans_le (min_le_right _ _)⟩

theorem straight_sd (k C α : ℝ) (e : Side) :
    straightValue k e C (α + sd e) = e.sign * lam k + chi k * α + C := by
  unfold straightValue sd
  cases e <;> simp only [Side.select, Side.sign, reduceCtorEq, ite_true, ite_false] <;> ring

/-- The real points of a flat map. -/
theorem over_real {f σ G : ℂ → ℂ} {r δ : ℝ} (h : Over f σ r δ G) {u : ℝ} (hu : u ∈ Ioo (-δ) δ) :
    ((G u).re : ℂ) = G u ∧ (G u).re ∈ Ioo (-r) r := by
  have h1 : (G u).im = 0 := h.1.real u (shd_ball (real_shd hu)) (Complex.ofReal_im u)
  have h2 : ((G u).re : ℂ) = G u := Complex.ext (by simp) (by simp [h1])
  refine ⟨h2, abs_lt.1 ?_⟩
  have h3 := mem_ball_zero_iff.1 (h.2.2.1 (mem_ball_zero_iff.2 (real_shd hu).2))
  rwa [← h2, Complex.norm_real, Real.norm_eq_abs] at h3

theorem cell_facts {K : Set ℂ} {c w : ℂ} {ρ β : ℝ} {f : ℂ → ℂ} (h : CellChart K c ρ w β f) :
    DifferentiableOn ℂ f H ∧ InjOn f H ∧ MapsTo f H (ball c ρ) := by
  obtain ⟨F, φ, hF, -, -, -, he⟩ := h
  have hs : 0 < (N27_5FinHR.Pq (N24_3Fin.E β)).2.1 := one_pos
  refine ⟨(hF.dF.comp (N27_3K2.Mb_diff hs) fun u hu => N27_3K2.Mb_ball hs hu).congr he,
    InjOn.congr (fun u hu v hv h => ?_) he.symm, MapsTo.congr (fun u hu => ?_) he.symm⟩
  · refine N27_3K2.Mb_inj hs hu hv ?_
    rw [← hF.l _ (N27_3K2.Mb_ball hs hu), ← hF.l _ (N27_3K2.Mb_ball hs hv)]
    exact congrArg φ h
  · exact (N30_2Fin.cell_subset _ _ _ _ (hF.mF (N27_3K2.Mb_ball hs hu))).1

end Com

open Com

/-- **Step 5.** -/
theorem commonNear : CommonNear := by
  intro U U' z z' γ γ' h h' k θ θ' hr hr' a b V s t u v hal i hi j hj hij hqa hqb e F hF R hR hsub y hy N hN
  obtain ⟨q, hqI, hiq, hiso⟩ := hqa
  obtain ⟨q', hqI', hjq, hiso'⟩ := hqb
  obtain ⟨hf, hread⟩ := hr
  obtain ⟨hf', hread'⟩ := hr'
  obtain ⟨c, hc, hRe, hb⟩ := hread q hqI
  obtain ⟨c', hc', hRe', hb'⟩ := hread' q' hqI'
  have hac : ContinuousOn a.pos a.I := hf.isPath.cont
  have hbc : ContinuousOn b.pos b.I := hf'.isPath.cont
  -- the common arc
  obtain ⟨ρ, hρ⟩ := exists_clock hac hbc hal
  have hρj : ρ j = i := hρ.at_visit hal.2.2.2.2.2.2.1 hi hj hij
  have hF' := straight_other hρ hF hρj hj
  set d : Side := if u < v then e else e.opp with hd
  obtain ⟨r, φ, A, T, ε, hε, hεU, hB, hH⟩ := hb i hiq hiso F hF e
  obtain ⟨r', φ', A', T', ε', hε', hεU', hB', hH'⟩ := hb' j hjq hiso' _ hF' d
  -- small banks
  obtain ⟨r₁, hr₁, hT⟩ := small_bank hB (inter_mem hN (Ioo_mem_nhds hi.1 hi.2))
  obtain ⟨r₁', hr₁', hT'⟩ := small_bank hB' (Ioo_mem_nhds hj.1 hj.2)
  have hn₁ := nb_of (k := k) (θ := θ) hRe hc hiq (hB.shrink hr₁.1 hr₁.2)
  have hOR : {w | ‖F.F w‖ < R} ∈ 𝓝 (a.pos i) := by
    refine (isOpen_lt F.F.continuous.norm continuous_const).mem_nhds ?_
    show ‖F.F (a.pos i)‖ < R
    rw [hF.2.1, norm_zero]; exact hR
  obtain ⟨r₂, hr₂, hRm⟩ := hn₁.small hOR
  have hB₂ := hB.shrink hr₂.1 (hr₂.2.trans hr₁.2)
  have hB₂' := hB'.shrink hr₁'.1 hr₁'.2
  have hn := hn₁.shrink hr₂.1 hr₂.2
  have hn' : Nb (b.earlier q') {w | e.sign * (F.F w).im < 0} (a.pos i) r₁' fun w => φ' w + z' := by
    have h1 := nb_of (k := k) (θ := θ') hRe' hc' hjq hB₂'
    have h2 : {w | d.sign * ((other F (u < v)).F w).im < 0} = {w | e.sign * (F.F w).im < 0} := by
      ext w
      have h3 := side_other F (u < v) e w
      rw [← hd] at h3
      show d.sign * ((other F (u < v)).F w).im < 0 ↔ e.sign * (F.F w).im < 0
      rw [h3]
    rw [h2] at h1
    rw [hij]; exact h1
  -- the canonical chart
  obtain ⟨ε₁, hε₁, hKK⟩ := same_past hρ hac hbc hal.2.2.1 hal.2.2.2.1 hρj hj hiso hiso' hiq hjq
  have hε₀ : 0 < min ε₁ (min ε ε') := lt_min hε₁ (lt_min hε hε')
  have hKn : (a.earlier q).Nontrivial := by
    have h1 : a.pos s ≠ a.pos i := fun h =>
      hi.1.ne (hal.2.2.2.2.2.2.1 ⟨le_rfl, hal.1.le⟩ (Ioo_subset_Icc_self hi) h)
    refine ⟨_, subset_closure ⟨s, ⟨hal.2.2.1 ⟨le_rfl, hal.1.le⟩, (hi.1.trans hiq).le⟩, rfl⟩, _,
      subset_closure ⟨i, ⟨hal.2.2.1 (Ioo_subset_Icc_self hi), hiq.le⟩, rfl⟩, h1⟩
  have hsm : ball (a.pos i) (min ε₁ (min ε ε')) ⊆ ball (a.pos i) ε₁ := ball_subset_ball (min_le_left _ _)
  have hKK' : a.earlier q ∩ ball (a.pos i) (min ε₁ (min ε ε')) = b.earlier q' ∩ ball (a.pos i) (min ε₁ (min ε ε')) := by
    rw [← inter_eq_right.2 hsm, ← inter_assoc, ← inter_assoc, hKK]
  obtain ⟨m, w, ϱ, β, f, hm, hC, hC', δ, hδ, G, G', hG, hG'⟩ := cell_charts hn hn' N28_2Fin.isClosed_earlier
    (N28_2P5.earlier_conn hf.isPath q) hKn hε₀ hKK'
  have hmε : ball (rp m) (ϱ : ℝ) ⊆ ball (a.pos i) ε :=
    hm.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
  have hmε' : ball (rp m) (ϱ : ℝ) ⊆ ball (b.pos j) ε' := by
    rw [← hij]; exact hm.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨fd, fi, fm⟩ := cell_facts hC
  have hfV : MapsTo f H (points V) := fun v hv => ⟨hεU (hmε (fm hv)), hεU' (hmε' (fm hv))⟩
  -- the arguments
  obtain ⟨τ, hτ, hτe⟩ := exists_tau fd fi hδ hB₂ hG
  obtain ⟨τ', hτ', hτe'⟩ := exists_tau fd fi hδ hB₂' hG'
  obtain ⟨K, hK, hbd, hKr⟩ := arg_const hδ hB₂ hB₂' hG.1 hG'.1 hG.2.2.1 hG'.2.2.1 hG.2.2.2.1 hG'.2.2.2.1
    fun v hv => (hG.2.2.2.2 v hv).symm.trans (hG'.2.2.2.2 v hv)
  obtain ⟨v₀, hv₀⟩ : (halfDisk δ).Nonempty :=
    closure_nonempty_iff.1 ⟨0, shd_closure ⟨by simp, by simpa using hδ⟩⟩
  have hττ : ∀ v ∈ H, τ' v = τ v - K := fun v hv => by
    have h1 := N7_3Fin.lift_diff (convex_halfSpace_im_gt 0).isPreconnected hτ hτ' hv hv₀.1
    have h2 := hK v₀ hv₀
    rw [← hτe v₀ hv₀, ← hτe' v₀ hv₀] at h2
    linarith
  -- the two heights
  obtain ⟨x, hx⟩ := hG.2.1
  obtain ⟨x', hx'⟩ := hG'.2.1
  have v₁ := hH m w ϱ β hmε f hC G δ x hδ hG.1 hx
    (fun v hv => ball_subset_ball (hr₂.2.trans hr₁.2) (hG.2.2.1 hv)) hG.2.2.2.2 τ hτ hτe
  have v₂ := hH' m w ϱ β hmε' f hC' G' δ x' hδ hG'.1 hx'
    (fun v hv => ball_subset_ball hr₁'.2 (hG'.2.2.1 hv)) hG'.2.2.2.2 τ' hτ' hτe'
  have hS : ∀ v ∈ H ∩ ball 0 δ, f v ∈ incidentSide F e R := fun v hv => by
    have h1 := flat_half hG.1 hG.2.2.1 hv
    rw [hG.2.2.2.2 v hv]
    exact ⟨hRm (half_shd h1), hn.side _ h1⟩
  have main := field_diff fd fi hfV hτ.1 hττ hδ hS hy v₁ v₂
  -- the two visits
  have m₁ : -(δ / 2) ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have m₂ : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hAK := hKr _ m₁ _ m₂ (by linarith)
  have hp₁ := hbd _ (real_shd m₁)
  have hp₂ := hbd _ (real_shd m₂)
  obtain ⟨c₁, d₁⟩ := over_real hG m₁
  obtain ⟨c₂, d₂⟩ := over_real hG m₂
  obtain ⟨c₁', d₁'⟩ := over_real hG' m₁
  obtain ⟨c₂', d₂'⟩ := over_real hG' m₂
  set x₁ := (G ((-(δ / 2) : ℝ) : ℂ)).re
  set x₂ := (G ((δ / 2 : ℝ) : ℂ)).re
  set x₁' := (G' ((-(δ / 2) : ℝ) : ℂ)).re
  set x₂' := (G' ((δ / 2 : ℝ) : ℂ)).re
  rw [← c₁, ← c₁'] at hp₁
  rw [← c₂, ← c₂'] at hp₂
  rw [← c₁, ← c₂, ← c₁', ← c₂'] at hAK
  have pa : ∀ x ∈ Ioo (-r₂) r₂, a.pos (T x) = φ x + z := fun x hx => by
    rw [hRe.pos hc (hB₂.time x hx).1.le, ← (hB₂.time x hx).2]
  have pb : ∀ x ∈ Ioo (-r₁') r₁', b.pos (T' x) = φ' x + z' := fun x hx => by
    rw [hRe'.pos hc' (hB₂'.time x hx).1.le, ← (hB₂'.time x hx).2]
  have e₁ : a.pos (T x₁) = b.pos (T' x₁') := by rw [pa _ d₁, pb _ d₁', hp₁]
  have e₂ : a.pos (T x₂) = b.pos (T' x₂') := by rw [pa _ d₂, pb _ d₂', hp₂]
  have hI : Ioo (-r₂) r₂ ⊆ Ioo (-r₁) r₁ := Ioo_subset_Ioo (by linarith [hr₂.2]) hr₂.2
  have t₁ := hT _ (hI d₁)
  have t₂ := hT _ (hI d₂)
  have t₁' := hT' _ d₁'
  have t₂' := hT' _ d₂'
  have hx12 : x₁ ≠ x₂ := fun h => by
    have h1 : G ((-(δ / 2) : ℝ) : ℂ) = G ((δ / 2 : ℝ) : ℂ) := by rw [← c₁, ← c₂, h]
    have := Complex.ofReal_injective (hG.1.inj (shd_ball (real_shd m₁)) (shd_ball (real_shd m₂)) h1)
    linarith
  have hne : T x₁ ≠ T x₂ := by
    have hm := hB₂.mono
    cases e
    · exact fun h => hx12 ((show StrictMonoOn T _ from hm).injOn d₁ d₂ h)
    · exact fun h => hx12 ((show StrictAntiOn T _ from hm).injOn d₁ d₂ h)
  have hne' : T' x₁' ≠ T' x₂' := fun h => by
    rw [h, ← e₂] at e₁
    exact hne (hal.2.2.2.2.2.2.1 (Ioo_subset_Icc_self t₁.2) (Ioo_subset_Icc_self t₂.2) e₁)
  have s₁ := secant_bank' (k := k) (θ := θ) hRe hc hB₂ d₁ d₂ hne
  have s₂ := secant_bank' (k := k) (θ := θ') hRe' hc' hB₂' d₁' d₂' hne'
  have value : y = straightValue k e a.offset (a.arg (min (T x₁) (T x₂)) (max (T x₁) (T x₂))) -
      straightValue k d b.offset (b.arg (min (T' x₁') (T' x₂')) (max (T' x₁') (T' x₂'))) := by
    rw [show a.arg _ _ = _ from s₁, show b.arg _ _ = _ from s₂, straight_sd, straight_sd,
      show a.offset = -θ * chi k from offset_ray _ _ _ _ _, show b.offset = -θ' * chi k from offset_ray _ _ _ _ _]
    linear_combination -main - chi k * hAK
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨T x₁, t₁.1, T x₂, t₂.1, t₁.2, t₂.2, T' x₁', t₁', T' x₂', t₂', hlt, e₁, e₂, ?_⟩
    rwa [min_eq_left hlt.le, max_eq_right hlt.le] at value
  · refine ⟨T x₂, t₂.1, T x₁, t₁.1, t₂.2, t₁.2, T' x₂', t₂', T' x₁', t₁', hlt, e₂, e₁, ?_⟩
    rwa [min_eq_right hlt.le, max_eq_left hlt.le, min_comm, max_comm] at value

end IGBlueprint.Lib.N31_5Fin
