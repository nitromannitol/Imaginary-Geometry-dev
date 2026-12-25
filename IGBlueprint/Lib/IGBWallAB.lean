import IGBlueprint.Lib.PrintedWall
import IGBlueprint.Lib.PrintedR4A
import IGBlueprint.Lib.N28_3Rank
import IGBlueprint.Lib.N30_2Around

/-!
# IG IV, Theorem 1.7, last sentence, for `h_{αβ}`: the wall rule for a line from an interior point

The collar is the flat one of `Lib/PrintedWall`. On the real line the mirror part of the mean
cancels the two singular terms of the correction, so the reflection is still odd. A turn of the
logarithm by `j` sheets moves the height by `2πα j`; this is the branch in `w`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.WallAB

open IGBlueprint

/-- The singular part of the reflected word, seen from the point `y` of the real line. -/
def singOdd (α β : ℝ) (z : ℂ) (y : ℝ) (w : ℂ) : ℝ :=
  -α * ((w + y - conj z).arg + (w + y - z).arg) +
    β * (Real.log ‖w + y - conj z‖ - Real.log ‖w + y - z‖)

theorem oddAcross_add {r : ℝ} {f g : ℂ → ℝ} (hf : oddAcross r f) (hg : oddAcross r g) :
    oddAcross r (fun w => f w + g w) := by
  obtain ⟨u, hu, hue, huo⟩ := hf
  obtain ⟨v, hv, hve, hvo⟩ := hg
  refine ⟨u + v, hu.add hv, fun w hw => ?_, fun w hw => ?_⟩
  · simp only [Pi.add_apply, hue hw, hve hw]
  · simp only [Pi.add_apply, huo w hw, hvo w hw]; ring

theorem sing_odd {α β y r : ℝ} {z : ℂ} (hrz : r ≤ z.im) : oddAcross r (singOdd α β z y) := by
  have hb : ∀ w ∈ Metric.ball (0 : ℂ) r, |w.im| < z.im := fun w hw =>
    ((Complex.abs_im_le_norm w).trans_lt (by simpa using hw)).trans_le hrz
  have h1 : ∀ w ∈ Metric.ball (0 : ℂ) r, 0 < (w + y - conj z).im := fun w hw => by
    have := (abs_lt.1 (hb w hw)).1
    simp only [Complex.add_im, Complex.sub_im, Complex.conj_im, Complex.ofReal_im]; linarith
  have h2 : ∀ w ∈ Metric.ball (0 : ℂ) r, (w + y - z).im < 0 := fun w hw => by
    have := (abs_lt.1 (hb w hw)).2
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im]; linarith
  refine ⟨singOdd α β z y, fun w hw => ?_, fun _ _ => rfl, fun w hw => ?_⟩
  · have a1 : AnalyticAt ℂ (fun v : ℂ => Complex.log (v + y - conj z)) w :=
      ((analyticAt_id.add analyticAt_const).sub analyticAt_const).clog
        (Complex.mem_slitPlane_iff.2 (Or.inr (h1 w hw).ne'))
    have a2 : AnalyticAt ℂ (fun v : ℂ => Complex.log (v + y - z)) w :=
      ((analyticAt_id.add analyticAt_const).sub analyticAt_const).clog
        (Complex.mem_slitPlane_iff.2 (Or.inr (h2 w hw).ne))
    have he : singOdd α β z y = fun v =>
        (((β : ℂ) + α * Complex.I) * Complex.log (v + y - conj z) +
          (-(β : ℂ) + α * Complex.I) * Complex.log (v + y - z)).re := by
      funext v
      simp only [singOdd, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.log_re, Complex.log_im]
      ring
    rw [he]
    exact ((analyticAt_const.mul a1).add (analyticAt_const.mul a2)).harmonicAt_re
  · have e1 : star w + (y : ℂ) - conj z = conj (w + y - z) := by
      rw [map_sub, map_add, Complex.conj_ofReal]; rfl
    have e2 : star w + (y : ℂ) - z = conj (w + y - conj z) := by
      rw [map_sub, map_add, Complex.conj_ofReal, Complex.conj_conj]; rfl
    have a1 : (w + y - conj z).arg ≠ π := fun h =>
      (h1 w hw).ne' (Complex.arg_eq_pi_iff.1 h).2
    have a2 : (w + y - z).arg ≠ π := fun h => (h2 w hw).ne (Complex.arg_eq_pi_iff.1 h).2
    simp only [singOdd, e1, e2, Complex.arg_conj, ite_eq_right a1, ite_eq_right a2, Complex.norm_conj]
    ring

theorem flow_A {k α β : ℝ} (hk : 0 < k) : (Seed.flow k α β).A = α := by
  have h : (Seed.flow k α β).σ = chi k := rfl
  unfold Seed.A
  rw [Lib.N28_3.flow_r k α β hk, h]
  unfold fullTurn
  field_simp
  ring

theorem flat_good {k α β θ : ℝ} {z : ℂ} (hk : flowing k) {b : Steps} (hb : b.valid) {y r : ℝ}
    (hr : 0 < r) (hrz : r ≤ z.im) (hy : Disjoint (Ioo (y - r) (y + r)) (b.changes : Set ℝ)) :
    (flatCollar k θ b z y r).good (.flow k α β) (around hWin z)
      (fun w => mirrorMean b α β z (w + z) + θ * chi k) := by
  have h0 := IGBlueprint.PrintedIV.flat_good (θ := θ) hk hb hr hrz hy
  refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, ?_⟩
  have h := oddAcross_add (flat_odd hb hr hy) (sing_odd (α := α) (β := β) (y := y) hrz)
  have e : (fun w => (fun w => mirrorMean b α β z (w + z) + θ * chi k) ((flatCollar k θ b z y r).f w) +
      (flatCollar k θ b z y r).correction (.flow k α β) w - (flatCollar k θ b z y r).value) =
      fun w => (b.mean (w + y) - b.value y) + singOdd α β z y w := by
    funext w
    have hA : (Seed.flow k α β).A = α := flow_A hk.1
    have e1 : w + ((y : ℂ) - z) + z = w + y := by ring
    have e2 : w + ((y : ℂ) - z) = w + y - z := by ring
    have eb : (Seed.flow k α β).b = β := rfl
    simp only [WallCollar.correction, flatCollar, hA, eb, e1, mirrorMean, mirrorPart, singOdd]
    rw [e2]
    ring
  show oddAcross r _
  rw [e]; exact h

/-- The centred half-plane with the mirrored mean is a proper window. -/
theorem flat_proper {k : ℝ} {z : ℂ} (θ α β : ℝ) {b : Steps} (hb : b.valid) (hz : z ∈ points hWin) :
    properData (around hWin z) (fun w => mirrorMean b α β z (w + z) + θ * chi k) := by
  have hG : Greenian hWin := ⟨⟨z, hz⟩, LQGMetric.zbAdmissible_of_subset_H subset_rfl⟩
  have htop : hWin ≠ ⊤ := by
    intro h
    have h0 : (0 : ℂ) ∈ points hWin := by rw [h]; trivial
    change 0 < (0 : ℂ).im at h0
    simp at h0
  have hc : IsConnected (points hWin) := InteractingSLE.convex_H.isConnected ⟨z, hz⟩
  have hm : Harmonic (points hWin) (mirrorMean b α β z) := by
    intro w hw
    have hw' : 0 < w.im := hw
    have hz' : 0 < z.im := hz
    have hs : w - conj z ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt ?_))
      simp only [Complex.sub_im, Complex.conj_im]
      linarith
    have ha : AnalyticAt ℂ (fun u => Complex.log (u - conj z)) w :=
      (analyticAt_id.sub analyticAt_const).clog hs
    have h1 : InnerProductSpace.HarmonicAt b.mean w :=
      (Lib.N42_1WordField.steps_mean_spec hb).1 w hw
    have h2 := (ha.harmonicAt_im.const_smul (c := -α)).add (ha.harmonicAt_re.const_smul (c := β))
    have e : mirrorMean b α β z = b.mean + ((-α) • (fun u => (Complex.log (u - conj z)).im)
        + β • fun u => (Complex.log (u - conj z)).re) := by
      funext u
      simp [mirrorMean, mirrorPart, Complex.log_im, Complex.log_re]
    rw [e]
    exact h1.add h2
  exact Lib.N30_2Around.properData_around (θ * chi k) hG htop hc hm hz

/-- **Stop or bounce, for `h_{αβ}`.** -/
theorem wall_rule_interior_ab {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k α β θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin (mirrorMean b α β z)) (.flow k α β) P z θ h γ)
    (y r : ℝ) (hr : 0 < r) (hrz : r ≤ z.im) (hy : Disjoint (Ioo (y - r) (y + r)) (b.changes : Set ℝ)) :
    let V := around hWin z
    let m : ℂ → ℝ := fun w => mirrorMean b α β z (w + z) + θ * chi k
    (flatCollar k θ b z y r).good (.flow k α β) V m ∧
    Conditional P γ (fun ω => moveField V z (θ * chi k) (h ω))
      ((flatCollar k θ b z y r).landingRule (.flow k α β)) := by
  intro V m
  have hW := flat_good (α := α) (β := β) (θ := θ) hk hb hr hrz hy
  refine ⟨hW, ?_⟩
  obtain ⟨hz, hm, hL⟩ := hγ
  have hU : ¬ (Background.proper hWin (mirrorMean b α β z)).U = ⊤ := Lib.N25_6Fin.hWin_ne_top
  dsimp only at hL
  rw [ite_eq_right hU] at hL
  have hpd := flat_proper (k := k) θ α β hb hz
  have hC := n27_6 (.flow k α β) V _ _ (Lib.N28_3.flow_good k α β hk hα) hk.2 hpd hW
  refine Lib.ExtWangWuLevel.conditional_of_law hm hL.1.snd ?_ hC
  exact hL.2.trans Measure.map_id.symm

section Range
variable {k α β θ : ℝ} {z : ℂ} {b : Steps} {γ : Ray} {y₀ r y : ℝ} {j : ℤ}

/-- The landing at `y` is a landing in the collar around `y₀`. -/
theorem flat_lands {p : Seed} (hF : Lib.N28_2Fin.Fine (around hWin z) γ) (hr : 0 < r) (hrz : r ≤ z.im)
    (hg : (flatCollar k θ b z y₀ r).good p (around hWin z)
      (fun w => mirrorMean b α β z (w + z) + θ * chi k))
    (hy : y ∈ Ioo (y₀ - r) (y₀ + r)) (hl : Ray.lands hWin z γ (realPt y)) :
    ∃ j, (flatCollar k θ b z y₀ r).lands (around hWin z) p γ j (y - y₀) := by
  have hz : 0 < z.im := hr.trans_le hrz
  have hx : y - y₀ ∈ Ioo (-r) r := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine Lib.N25_6Fin.exists_lands hF.walks hg.2.2.2.2.1 hg.2.2.2.2.2.1 hg.1.2.2.1
    (ψ := fun w => w - (y₀ - z)) (by fun_prop) hx
    ((flat_late hF hy hl).mono fun t ht => ⟨ht.2, sub_add_cancel _ _⟩) (flat_tendsto hl)
    ⟨pt ((y : ℂ) - z), ?_, ?_⟩
  · have ht : Tendsto (fun t => pt (Lib.N25_6Fin.posAt (around hWin z) γ t)) (late (Lib.N25_6Fin.Alive (around hWin z) γ))
        (𝓝 (pt ((y : ℂ) - z))) := by
      refine (OnePoint.continuous_coe.tendsto _).comp ?_
      have h1 := (flat_tendsto (y₀ := y₀) hl).add_const ((y₀ : ℂ) - z)
      rw [show ((y - y₀ : ℝ) : ℂ) + ((y₀ : ℂ) - z) = y - z by push_cast; ring] at h1
      exact h1.congr fun t => sub_add_cancel _ _
    have hNB : (late (Lib.N25_6Fin.Alive (around hWin z) γ)).NeBot :=
      Lib.N43_2Fin.neBot_late ⟨_, Lib.N25_6Fin.endTime_alive 0⟩ (Lib.N28_2Fin.isOpen_alive hF.walks)
    rw [(Lib.N4_1.isOpen_onSphere _).frontier_eq]
    refine ⟨mem_closure_of_tendsto ht ((flat_late hF hy hl).mono fun t h =>
      ⟨_, hF.walks.pos_mem h.1, rfl⟩), ?_⟩
    rintro ⟨w, hw, he⟩
    have hw' : 0 < (w + z).im := Lib.N25_1Fin.mem_around.1 hw
    rw [OnePoint.coe_injective he] at hw'
    simp at hw'
  · refine Lib.N25_6Fin.lands_of_tendsto ?_
    rw [Lib.N25_6Fin.around_zero]
    refine (OnePoint.continuous_coe.tendsto _).comp ?_
    have h1 := (flat_tendsto (y₀ := y₀) hl).add_const ((y₀ : ℂ) - z)
    rw [show ((y - y₀ : ℝ) : ℂ) + ((y₀ : ℂ) - z) = y - z by push_cast; ring] at h1
    refine h1.congr fun t => ?_
    rw [sub_add_cancel, add_zero]

/-- The wall gaps of the arm are those of the line, with the value on the wall taken on the branch
which the line carries. -/
theorem flat_gap (hk : flowing k) (hF : Lib.N28_2Fin.Fine (around hWin z) γ)
    (hy : y ∈ Ioo (y₀ - r) (y₀ + r)) (hv : b.value y = b.value y₀)
    (hl : Ray.lands hWin z γ (realPt y)) (e : Side) (d : ℝ) :
    ((flatCollar k θ b z y₀ r).arm (around hWin z) (.flow k α β) γ j).wallGap k (y - y₀)
        (b.value y₀ + θ * chi k) e d ↔
      (Passage.fromRay hWin z γ (.flow k α β) θ 0).wallGap k y
        (b.value y - α * ((((y : ℂ) - z).arg - fullTurn * j) - ((y : ℂ) - z).arg)) e d := by
  have hr' : (Seed.flow k α β).r = period k + fullTurn * α := by
    rw [Lib.N28_3.flow_r k α β hk.1]; unfold period fullTurn; ring
  have ho : (Passage.fromRay hWin z γ (.flow k α β) θ 0).offset = -θ * chi k := by
    show -θ * chi k - ((0 : ℤ) : ℝ) * _ = _
    simp
  have hi : ∀ n, ((flatCollar k θ b z y₀ r).arm (around hWin z) (.flow k α β) γ j).terminalIndex
        (y - y₀) (n + j) ↔
      (Passage.fromRay hWin z γ (.flow k α β) θ 0).terminalIndex y n := fun n =>
    flat_index (p := .flow k α β) (θ := θ) (k := k) (b := b) (j := j) hF hy hl n
  unfold Passage.wallGap
  rw [Lib.N27_6Fin.arm_offset, ho, hr', hv]
  constructor
  · rintro ⟨n, h1, h2⟩
    refine ⟨n - j, (hi _).1 (by rwa [sub_add_cancel]), ?_⟩
    rw [h2]; push_cast; ring
  · rintro ⟨n, h1, h2⟩
    refine ⟨n + j, (hi n).2 h1, ?_⟩
    rw [h2]; push_cast; ring

/-- The argument of a landing line has a limit: the argument of the landing point, on the sheet of
the line. -/
theorem flat_arg {p : Seed} (hz : 0 < z.im)
    (hj : (flatCollar k θ b z y₀ r).lands (around hWin z) p γ j (y - y₀)) :
    Tendsto (fun t => (Ray.logPath (around hWin z) γ t).im)
      (late (Passage.fromRay hWin z γ (.flow k α β) θ 0).I)
      (𝓝 (((y : ℂ) - z).arg - fullTurn * j)) := by
  obtain ⟨-, -, hpos, hev⟩ := hj
  have e : ((y - y₀ : ℝ) : ℂ) + ((y₀ : ℂ) - z) = y - z := by push_cast; ring
  have hs : (y : ℂ) - z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inr (by simp; exact hz.ne'))
  have hc : ContinuousAt (fun w : ℂ => (w + ((y₀ : ℂ) - z)).arg) ((y - y₀ : ℝ) : ℂ) := by
    refine ContinuousAt.comp (g := Complex.arg) ?_ (by fun_prop)
    rw [e]; exact Complex.continuousAt_arg hs
  have h1 := (hc.tendsto.comp hpos).sub_const (fullTurn * j)
  rw [e] at h1
  rw [Lib.N27_6Fin.arm_I] at h1 hev
  rw [Lib.N25_6Fin.around_zero] at hev
  refine h1.congr' (hev.mono fun t ht => ?_)
  have h2 := ht.2
  have hd : ∀ u : ℂ, (deck j u).im = u.im + fullTurn * j := fun u => by simp [deck]
  rw [hd] at h2
  show ((_ : ℂ) + ((y₀ : ℂ) - z)).arg - _ = _
  have h3 : (flatCollar k θ b z y₀ r).branch
      (((flatCollar k θ b z y₀ r).arm (around hWin z) p γ j).pos t) =
      ((((flatCollar k θ b z y₀ r).arm (around hWin z) p γ j).pos t) + ((y₀ : ℂ) - z)).arg := rfl
  rw [h3] at h2
  linarith

/-- **The range of the gap at a landing, for `h_{αβ}`.** `Λ` is the limit of the argument of the line seen from `z`,
on the branch which the line carries; it differs from `arg (y - z)` by a multiple of `2 π`. The value on the wall
is `b y - α (Λ - arg (y - z))`. -/
theorem wall_range_interior_ab {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k α β θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin (mirrorMean b α β z)) (.flow k α β) P z θ h γ) :
    ∀ᵐ ω ∂P, ∀ y : ℝ, y ∉ b.changes → Ray.lands hWin z (γ ω) (realPt y) →
      let A := Passage.fromRay hWin z (γ ω) (.flow k α β) θ 0
      ∃ Λ : ℝ, Tendsto (fun t => (Ray.logPath (around hWin z) (γ ω) t).im) (late A.I) (𝓝 Λ) ∧
        ∀ e : Side,
          let w := b.value y - α * (Λ - ((y : ℂ) - z).arg)
          (∃ d, A.wallGap k y w e d) ∧
            ∀ d, A.wallGap k y w e d → e.sign * d ∈ Ioo (-π * chi k) (2 * lam k - π * chi k) := by
  have hz : 0 < z.im := hγ.1
  have hm : AEMeasurable γ P := hγ.2.1
  have hgood := Lib.N28_3.flow_good k α β hk hα
  have hN : ∀ᵐ ω ∂P, Lib.N27_1Fin.Nice (around hWin z) (γ ω) := by
    have hU : ¬ (Background.proper hWin (mirrorMean b α β z)).U = ⊤ := Lib.N25_6Fin.hWin_ne_top
    obtain ⟨-, -, hL⟩ := hγ
    dsimp only at hL
    rw [ite_eq_right hU] at hL
    have h1 := (Lib.N27_6Fin.max_std hgood hk.2 (flat_proper (k := k) θ α β hb hz)).2.2
    have h2 : P.map (fun x => (γ x, moveField (around hWin z) z (θ * chi k) (h x))) =
        maximal (.flow k α β) (around hWin z) (fun w => mirrorMean b α β z (w + z) + θ * chi k) := hL.2
    have h2' : AEMeasurable (fun x => (γ x, moveField (around hWin z) z (θ * chi k) (h x))) P := hL.1
    have h3 : P.map γ = (maximal (.flow k α β) (around hWin z)
        (fun w => mirrorMean b α β z (w + z) + θ * chi k)).map Prod.fst := by
      rw [← h2]
      exact (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h2').symm
    rw [← h3] at h1
    exact ae_of_ae_map hm h1
  have hR : ∀ q : ℚ × ℚ, ∀ᵐ ω ∂P, 0 < (q.2 : ℝ) → (q.2 : ℝ) ≤ z.im →
      Disjoint (Ioo ((q.1 : ℝ) - q.2) (q.1 + q.2)) (b.changes : Set ℝ) →
      ∃ ν : Measure (Fld (around hWin z)),
        (flatCollar k θ b z q.1 q.2).landingRule (.flow k α β) (γ ω) ν := by
    intro q
    by_cases hc : 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ z.im ∧
        Disjoint (Ioo ((q.1 : ℝ) - q.2) (q.1 + q.2)) (b.changes : Set ℝ)
    · obtain ⟨-, K, -, hK⟩ :=
        wall_rule_interior_ab P k α β θ z hk hα b hb h γ hγ q.1 q.2 hc.1 hc.2.1 hc.2.2
      exact (ae_of_ae_map hm hK).mono fun ω hω _ _ _ => ⟨_, hω⟩
    · exact ae_of_all _ fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  filter_upwards [hN, ae_all_iff.2 hR] with ω hn hω y hy hl A
  obtain ⟨q, hq0, hqz, hyq, hd⟩ := exists_rat_collar hy hz
  obtain ⟨ν, hν⟩ := hω q hq0 hqz hd
  obtain ⟨j, hj⟩ := flat_lands (p := .flow k α β) hn.fine hq0 hqz
    (flat_good (α := α) (β := β) (θ := θ) hk hb hq0 hqz hd) hyq hl
  have hv := value_eq_of_disjoint hb hd hyq
  refine ⟨_, flat_arg hz hj, fun e => ?_⟩
  intro w
  obtain ⟨⟨d, h1⟩, -, h2⟩ := hν j _ hj e
  exact ⟨⟨d, (flat_gap hk hn.fine hyq hv hl e d).1 h1⟩,
    fun d hd' => (h2 d ((flat_gap hk hn.fine hyq hv hl e d).2 hd')).1⟩

end Range

end IGBlueprint.PrintedIV.WallAB
