import IGBlueprint.Lib.N27_6FinArm
import IGBlueprint.Lib.N27_1FinOpn

/-!
# Node 27.6: no gap outside the range, given the past

`IxCut`: a cut of a ray which lands on the deck `j` with terminal index `j'`. `exists_corridor`, `corridor_turns`: the
corridor to a boundary point and its numbers of turns, for the past of a given ray. `fibre_index`: if the gap of `j`, `j'` is outside the range, then, given the past
at the cut, almost surely there is no such landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_3K4 (Arc log_read)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall nst mem_H Rig

/-- A cut with its deck and its terminal index. -/
structure IxCut (W : WallCollar) (U : Window) (p : Seed) (γ : Ray) (s : ℝ) (j j' : ℤ) (x : ℝ) : Prop where
  cut : Cut W U γ s x
  bra : ∀ t ∈ Alive U γ, s ≤ t → (deck j (Ray.logPath U γ t)).im = W.branch (W.inv (posAt U γ t))
  str : ∀ t ∈ Alive U γ, ∀ u ∈ Alive U γ, s ≤ t → s ≤ u → |(Ray.logPath U γ u - Ray.logPath U γ t).im| < π
  ix : ∀ c ∈ Alive U γ, ∃ r : ℚ, (r : ℝ) ∈ Alive U γ ∧ c < r ∧ Tendsto ((W.arm U p γ j).arg r) (late (Alive U γ))
    (𝓝 (((x : ℂ) - W.inv (posAt U γ r)).arg + j' * fullTurn))

/-- The gap of the wall. -/
def gapOf (p : Seed) (w : ℝ) (j j' : ℤ) (e : Side) : ℝ :=
  (-0 * p.σ - j * p.r) + j' * period p.q + e.select (-lam p.q) (lam p.q - period p.q) - w

variable {W : WallCollar} {U : Window} {p : Seed} {m : ℂ → ℝ}

theorem IxCut.of_index {γ : Ray} {s x : ℝ} {j j' j'' : ℤ} (C : IxCut W U p γ s j j' x) (h : Fine U γ)
    (h1 : (W.arm U p γ j).terminalIndex x j'') : j' = j'' := by
  have ho := isOpen_alive h.walks
  have hNB : (late (Alive U γ)).NeBot := N43_2Fin.neBot_late ⟨s, C.cut.mem⟩ ho
  have h2 := h1.2
  rw [arm_I] at h2
  obtain ⟨c, hc, h3⟩ := (late_iff ho (fun t ht => low_alive ht) ⟨s, C.cut.mem⟩).1 h2
  obtain ⟨r, hr, hcr, h4⟩ := C.ix c hc
  have h5 := (h3 r hr hcr).2
  rw [arm_pos h hr] at h5
  have h6 := tendsto_nhds_unique h4 h5
  have h7 : ((j' : ℝ) - j'') * fullTurn = 0 := by linarith
  have h8 := sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_right (by unfold fullTurn; positivity))
  exact_mod_cast h8

/-- The path of a cut ray in the corridor, with its end and its index. -/
theorem corridor_run {e : PlaneRay} {s : ℝ} {o : Opening} {x₀ : ℝ} {A : Set ℂ} {G k₀ Q : ℂ → ℂ} {δ ζ : ℝ}
    (how : o.a.w = -e.U s) (D : CorW (e.trace s) o W x₀ A G k₀ Q δ) (hW : W.good p U m) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ η > 0, ∀ {γ : Ray} {n₀ : ℕ} {x : ℝ}, Fine U γ → (γ n₀).trace s = e.trace s → (γ n₀).U s = e.U s →
      s < Ray.endTime U γ n₀ → Cut W U γ s x → (∀ t ∈ Alive U γ, s < t → posAt U γ t ∈ A) → |x - x₀| < η →
      ∃ (v : ℝ → ℂ) (y₁ : ℝ), y₁ ∈ Ioo (1 - ζ) (1 + ζ) ∧ y₁ ∈ Ioo (1 - δ) (1 + δ) ∧ Q y₁ = x ∧
        ContinuousOn v (Alive U γ ∩ Ici s) ∧ v s = 0 ∧
        (∀ t ∈ Alive U γ, s < t → v t ∈ H ∧ phys (e.trace s) o (G (v t)) = posAt U γ t) ∧
        Tendsto v (late (Alive U γ)) (𝓝 (y₁ : ℂ)) ∧
        ∀ t₁ ∈ Alive U γ, s < t₁ → Arc (e.trace s) o G (Alive U γ) (lg U γ) v s t₁ := by
  obtain ⟨η, hη, h1⟩ := D.land hζ
  refine ⟨η, hη, fun {γ n₀ x} hF hK hUs hs C hA hx => ?_⟩
  obtain ⟨y₁, h2, h3, h4, h5⟩ := h1 x hx
  rw [← hK] at D ⊢
  have how' : o.a.w = -(γ n₀).U s := by rw [hUs]; exact how
  obtain ⟨v, hvc, hv0, hv⟩ := C.path hF hs how' D hA
  refine ⟨v, y₁, h2, h3, h4, hvc, hv0, hv, ?_, fun t₁ ht₁ hst => ?_⟩
  · refine h5 (g := posAt U γ) ?_ C.lim
    filter_upwards [N25_6Fin.late_mem C.mem] with t ht
    obtain ⟨a1, a2⟩ := hv t ht.1 ht.2
    refine ⟨a1, ?_, C.inn t ht.1 (le_of_lt ht.2)⟩
    rw [← hK]; exact a2
  · exact C.arc hF hs how' hvc hv0 hv (C.simple hF hW.1 hW.2.2.2.2.1 hW.2.2.2.2.2.1) ht₁ hst

/-- **The corridor and its numbers of turns.** -/
theorem corridor_turns {e : PlaneRay} {s : ℝ} {o : Opening} {x₀ : ℝ} {A : Set ℂ} {G k₀ Q : ℂ → ℂ} {δ : ℝ}
    {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (how : o.a.w = -e.U s) (D : CorW (e.trace s) o W x₀ A G k₀ Q δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃)
    (hW : W.good p U m) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ (a : ℂ → ℝ) (n₁ n₂ : ℤ), (∀ t ∈ Ioo (1 - δ) (1 + δ), Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      (∀ u ∈ H, aC (e.trace s) ℓ₁ ℓ₂ ℓ₃ u = W.arg (rW (e.trace s) o G W u) + a u + n₁ * fullTurn) ∧
      (∀ u ∈ H, phiL (e.trace s) ℓ₁ u = ((Real.log ‖phys (e.trace s) o (G u)‖ : ℝ) : ℂ) +
        (W.branch (rW (e.trace s) o G W u) : ℝ) * Complex.I + n₂ * (2 * π * Complex.I)) ∧
      ∃ η > 0, ∀ {γ : Ray} {n₀ : ℕ} {x : ℝ} {j j' : ℤ}, Fine U γ → (γ n₀).trace s = e.trace s → (γ n₀).U s = e.U s →
        s < Ray.endTime U γ n₀ → IxCut W U p γ s j j' x → (∀ t ∈ Alive U γ, s < t → posAt U γ t ∈ A) →
        |x - x₀| < η → j' = n₁ + j ∧ n₂ = -j := by
  obtain ⟨a, n₁, -, ha, h1, hturn⟩ := exists_turn D.tip L (D.wall hW.1) hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨n₂, h2⟩ := D.exists_log L hW.1 hW.2.2.2.2.1 hW.2.2.2.2.2.1
  obtain ⟨η, hη, hrun⟩ := corridor_run how D hW hζ hζ1
  refine ⟨a, n₁, n₂, ha, h1, h2, η, hη, fun {γ n₀ x j j'} hF hK hUs hs C hA hx => ?_⟩
  obtain ⟨v, y₁, hy1, hy2, hy3, hvc, hv0, hv, hlim, harc⟩ := hrun hF hK hUs hs C.cut hA hx
  have ho := isOpen_alive hF.walks
  have h3 := hturn (I := Alive U γ) (v := lg U γ) (q := v) (s₀ := s) (t₁ := y₁) (by linarith [hy1.1]) hy2 ho C.cut.mem harc hlim
    ⟨s, C.cut.mem, fun r hr w hw h4 h5 => by
      have := C.str r hr w hw h4.le h5.le
      simpa [lg, deck] using this⟩
  rw [← hK] at h3 D h2
  have hv' : ∀ t ∈ Alive U γ, s < t → v t ∈ H ∧ phys ((γ n₀).trace s) o (G (v t)) = posAt U γ t := by
    rw [hK]; exact hv
  refine ⟨C.of_index hF ((C.cut.index hF hy3 hv' h3).2 rfl), ?_⟩
  obtain ⟨t₁, ht₁, hst⟩ : ∃ t₁ ∈ Alive U γ, s < t₁ := by
    obtain ⟨n, hn⟩ := hF.walks.level C.cut.mem
    exact ⟨_, N25_6Fin.endTime_alive n, hn⟩
  have h4 := harc t₁ ht₁ hst
  rw [← hK] at h4
  exact Cut.log_turn D L h4 (hv' t₁ ht₁ hst).2 (C.bra t₁ ht₁ hst.le) h2

/-- The past of the rays in the fibre. -/
theorem fibre_past {n₀ : ℕ} {s : ℝ} {e : PlaneRay} {γ : Ray}
    (h2 : (γ n₀).absolute s = e.absolute s) : (γ n₀).trace s = e.trace s ∧ (γ n₀).U s = e.U s := by
  constructor
  · have h3 : ((γ n₀).absolute s).trace s = (e.absolute s).trace s := by rw [h2]
    rwa [trace_absolute, trace_absolute] at h3
  · have h3 : ((γ n₀).absolute s).U s = (e.absolute s).U s := by rw [h2]
    change (γ n₀).U (min s s) = e.U (min s s) at h3
    rwa [min_self] at h3

theorem zero_not_coll (hba : ∀ z ∈ halfDisk W.r, ArgOf (W.branch z) (W.f z)) : (0 : ℂ) ∉ W.f '' halfDisk W.r := by
  rintro ⟨z, hz, h⟩; exact (hba z hz).1 h

/-- **The corridor for a past**, if some ray with this past has a cut landing near `x₀`. -/
theorem exists_corridor {e : PlaneRay} {s T : ℝ} (hsT : s ≤ T) (hg : e.geometricTo T) (hsub : e.trace s ⊆ points U)
    (hW : W.good p U m) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-W.r) W.r) : ∃ ε > 0, ∃ A : Set ℂ,
      ∀ {γ : Ray} {n₀ : ℕ} {x : ℝ}, Fine U γ → (γ n₀).absolute s = e.absolute s → s < Ray.endTime U γ n₀ →
        Cut W U γ s x → |x - x₀| < ε → (∀ t ∈ Alive U γ, s < t → posAt U γ t ∈ A) ∧
          ∀ o : Opening, 0 < o.z.im → o.a.w = -e.U s → ∃ G k₀ Q δ, CorW (e.trace s) o W x₀ A G k₀ Q δ := by
  have hH := hull_trace hg hsT
  obtain ⟨ε, hε, q, hq, h1⟩ := exists_next hW.1 hH.comp hsub hx₀
  refine ⟨ε, hε, connectedComponentIn (W.f '' halfDisk W.r \ e.trace s) q, fun {γ n₀ x} hF ha hs C hx => ?_⟩
  obtain ⟨hK, hUs⟩ := fibre_past ha
  have h2 := C.comp hF (K := e.trace s) (by rw [← hK]; exact trace_past_eq hF hs.le) h1 hx
  refine ⟨h2, fun o hz how => ?_⟩
  obtain ⟨ε', hε', h3⟩ := C.tip_comp hF hs hz (by rw [hUs]; exact how) hW.1 (by rw [hK]; exact h2)
  rw [hK] at h3
  refine exists_corW hH hz hsub hW.1 (zero_not_coll hW.2.2.2.2.2.1) hx₀ hq (lt_min hε hε')
    (fun z hz _ => (h1 z ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩).2)
    fun p hp => h3 p ⟨hp.1, ball_subset_ball (min_le_right _ _) hp.2⟩

/-- A local statement about the landing point holds for all landing points. -/
theorem ae_of_local {X : Type} [MeasurableSpace X] {κ : Measure X} {r : ℝ} {B : X → ℝ → Prop}
    (h : ∀ x₀ ∈ Ioo (-r) r, ∃ η > 0, ∀ᵐ y ∂κ, ∀ x, |x - x₀| < η → ¬ B y x) :
    ∀ᵐ y ∂κ, ∀ x ∈ Ioo (-r) r, ¬ B y x := by
  choose! η hη h1 using h
  obtain ⟨t, ht, htc, h2⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := Ioo (-r) r)
    (f := fun x => ball x (η x)) fun x hx => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hη x hx))
  have h3 : ∀ᵐ y ∂κ, ∀ x₀ ∈ t, ∀ x, |x - x₀| < η x₀ → ¬ B y x := (ae_ball_iff htc).2 fun x₀ hx => h1 x₀ (ht hx)
  filter_upwards [h3] with y hy x hx
  obtain ⟨x₀, h4, h5⟩ := mem_iUnion₂.1 (h2 hx)
  exact hy x₀ h4 x (by rwa [mem_ball, Real.dist_eq] at h5)

/-- **Given the past there is no landing with a gap outside the range.** -/
theorem fibre_index (hp : p.good) (hq : p.q < 4) (hU : properData U m) (hW : W.good p U m)
    {κ : Measure (MaxPair U)} {n₀ : ℕ} {s : ℝ} {e : PlaneRay} (R : RLawG p U m κ n₀ s e) {j j' : ℤ} {ε : Side}
    (hbad : ε.sign * gapOf p W.value j j' ε ∉ Ioo (-π * p.σ) (2 * lam p.q - π * p.σ)) :
    ∀ᵐ y ∂κ, ∀ x, ¬ IxCut W U p y.1 s j j' x := by
  have key : ∀ᵐ y ∂κ, ∀ x ∈ Ioo (-W.r) W.r, ¬ IxCut W U p y.1 s j j' x := by
    refine ae_of_local fun x₀ hx₀ => ?_
    obtain ⟨T, hsT, hg⟩ := R.geo
    obtain ⟨ε₀, hε₀, A, h1⟩ := exists_corridor hsT hg R.sub hW hx₀
    by_cases hex : ∃ (γ : Ray) (x : ℝ), Fine U γ ∧ (γ n₀).absolute s = e.absolute s ∧ s < Ray.endTime U γ n₀ ∧
        Cut W U γ s x ∧ |x - x₀| < ε₀
    swap
    · refine ⟨ε₀, hε₀, ?_⟩
      filter_upwards [R.fine] with y hy x hx C
      exact hex ⟨y.1, x, hy.1, hy.2.1, hy.2.2, C.cut, hx⟩
    obtain ⟨γ₀, x₁, a1, a2, a3, a4, a5⟩ := hex
    obtain ⟨o, hoa, hv, hunf, c, hc, hclear⟩ := exists_opening (w := -e.U s) (x := e.X s) (ρ := p.ρ) R.X hp.2
    have hoa' : o.a = e.lifted p.ρ s := by
      rw [hoa]; unfold PlaneRay.lifted PlaneRay.V; congr 1; ring
    have how : o.a.w = -e.U s := by rw [hoa]; rfl
    have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
    obtain ⟨G, k₀, Q, δ, D⟩ := (h1 a1 a2 a3 a4 a5).2 o hz how
    obtain ⟨ℓ₁, ℓ₂, ℓ₃, L⟩ := D.tip.logs
    set lq := lam p.q with hlq
    have hl0 : 0 < lq := lam_pos' hp.1
    obtain ⟨a, n₁, n₂, ha, b1, b2, η₁, hη₁, hturn⟩ := corridor_turns how D L hW (ζ := 1 / 2) (by norm_num) (by norm_num)
    set ρ : ℝ := (W.value - fullTurn * (chi p.q * n₁ + p.A * n₂)) / lq - 1 with hρ
    have hρ' : lam p.q * (1 + ρ) = W.value - fullTurn * (chi p.q * n₁ + p.A * n₂) := by
      rw [hρ, ← hlq]; field_simp; ring
    by_cases hin : ρ ∈ Ioo (crit p.q) (avoid p.q)
    · refine ⟨min ε₀ η₁, lt_min hε₀ hη₁, ?_⟩
      filter_upwards [R.fine] with y hy x hx C
      obtain ⟨hK, hUs⟩ := fibre_past hy.2.1
      obtain ⟨c1, c2⟩ := hturn hy.1 hK hUs hy.2.2 C (h1 hy.1 hy.2.1 hy.2.2 C.cut (hx.trans_le (min_le_left _ _))).1
        (hx.trans_le (min_le_right _ _))
      rw [c2] at hρ'
      exact hbad ((gap_range hp.1 c1 ε rfl hρ').2 hin)
    · obtain ⟨r₀, hr₀, hr₀1, hfib⟩ := fibre_region hp hq hU hW R hoa' hv hunf hc hclear D L ha b1 b2 (b := 1 / 2)
        (by norm_num) (by norm_num) hρ' hin
      set r := r₀ / 2 with hr
      have hr0 : 0 < r := by positivity
      have hr1 : r < 1 := by linarith
      obtain ⟨η₂, hη₂, hrun⟩ := corridor_run how D hW hr0 hr1
      refine ⟨min ε₀ η₂, lt_min hε₀ hη₂, ?_⟩
      have h2 : ∀ᵐ y ∂κ, ∀ n : ℕ, ∀ v : ℝ → ℂ, ContinuousOn v (Alive U y.1 ∩ Ici s) → v s = 0 →
          (∀ t ∈ Alive U y.1, s < t → v t ∈ Rn n r ∧ phys (e.trace s) o (G (v t)) = posAt U y.1 t) →
          ∀ x' : ℝ, 1 / 2 < x' → ¬ Tendsto v (late (Alive U y.1)) (𝓝 (x' : ℂ)) :=
        ae_all_iff.2 fun n => hfib (Rn n r) r (obs_Rn n hr0) hr0 (by linarith)
      filter_upwards [R.fine, h2] with y hy hy2 x hx C
      obtain ⟨hK, hUs⟩ := fibre_past hy.2.1
      obtain ⟨v, y₁, d1, -, -, hvc, hv0, hv, hlim, -⟩ := hrun hy.1 hK hUs hy.2.2 C.cut
        (h1 hy.1 hy.2.1 hy.2.2 C.cut (hx.trans_le (min_le_left _ _))).1 (hx.trans_le (min_le_right _ _))
      obtain ⟨n, hn⟩ := cover_Rn (isOpen_alive hy.1.walks) (fun t ht => low_alive ht) C.cut.mem hvc hv0
        (fun t ht hst => (hv t ht hst).1) hr0 (hlim.eventually (isOpen_ball.mem_nhds (by
          rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, min_eq_left hr1.le, abs_lt]
          exact ⟨by linarith [d1.1], by linarith [d1.2]⟩)))
      exact hy2 n v hvc hv0 (fun t ht hst => ⟨hn t ht hst, (hv t ht hst).2⟩) y₁ (by linarith [d1.1]) hlim
  filter_upwards [key] with y hy x C using hy x C.cut.hx C

end IGBlueprint.Lib.N27_6Fin
