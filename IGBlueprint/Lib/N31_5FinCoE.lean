import IGBlueprint.Lib.N31_5FinCoB
import IGBlueprint.Lib.N31_5FinCoD
import IGBlueprint.Lib.N27_3K8Det
import IGBlueprint.Lib.N28_2P5Past

/-!
# Node 31.5, step `Common`: a ray at its bank

`arg_reads`: the lifted secants of a passage from the plane ray with the same past. `nb_of`: the bank chart of a ray as a
bank chart of its past. `secant_bank`: the secant between two times is the argument of the bank chart, plus `π` on the
right side. `exists_tau`: the argument of a canonical chart which is adapted to a bank chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_5Fin.Com

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Bank Reads FlatAt LogArc shd half_shd real_shd isOpen_H)
open IGBlueprint.Lib.N4_2 (dd)

variable {U : Window} {z : ℂ} {k θ : ℝ} {γ : Ray} {e : PlaneRay} {q s r δ : ℝ} {d : Side} {φ G f : ℂ → ℂ}
  {A : ℂ → ℂ → ℝ} {T : ℝ → ℝ}

theorem logArc_plane (he : N29_7Fin.Fine e) : LogArc univ e.tipLog :=
  ⟨isOpen_univ, fun _ _ => subset_univ _, he.line.cont.continuousOn, he.line.inj.injOn, he.line.lo⟩

theorem arg_reads (hR : Reads U z γ e q) (he : N29_7Fin.Fine e) {x y : ℝ} (hxy : x < y) (hy : y ≤ q) :
    (Passage.ray U z γ k θ).arg x y =
      logSecants univ e.tipLog x y + expTurn (e.tipLog x) (e.tipLog y) := by
  have h1 : ∀ t ≤ q, (deck 0 ∘ Ray.logPath (around U z) γ) t = e.tipLog t := fun t ht => by
    show deck 0 (Ray.logPath (around U z) γ t) = _
    rw [hR.log t ht]; simp [deck]
  have h2 := N27_3K8.secants_eq (hR.fine.logArc 0) (logArc_plane he) (τ := q) hR.live (mem_univ q) h1 hxy hy
  show logSecants _ (deck 0 ∘ Ray.logPath (around U z) γ) x y +
    expTurn ((deck 0 ∘ Ray.logPath (around U z) γ) x) ((deck 0 ∘ Ray.logPath (around U z) γ) y) = _
  rw [h1 x (hxy.le.trans hy), h1 y hy, ← h2]
  rfl

/-- The constant of the side `d`. -/
def sd (d : Side) : ℝ := d.select 0 π

/-- **The secant between two times of the bank.** -/
theorem secant_bank {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} (hR : Reads U z γ e q) (he : N29_7Fin.Fine e)
    (hB : Bank d e F L q s r φ A T) {x y : ℝ} (hx : x ∈ Ioo (-r) r) (hy : y ∈ Ioo (-r) r) (hxy : T x < T y) :
    (Passage.ray U z γ k θ).arg (T x) (T y) = A x y + sd d := by
  rw [arg_reads hR he hxy (hB.time y hy).1.le, hB.arc x hx y hy hxy]
  congr 1
  have hm := hB.mono
  cases d
  · have h1 : StrictMonoOn T (Ioo (-r) r) := hm
    have h2 : x < y := (h1.lt_iff_lt hx hy).1 hxy
    show _ = (0 : ℝ)
    exact Complex.arg_ofReal_of_nonneg (by linarith)
  · have h1 : StrictAntiOn T (Ioo (-r) r) := hm
    have h2 : y < x := (h1.lt_iff_gt hx hy).1 hxy
    show _ = π
    exact Complex.arg_ofReal_of_neg (by linarith)

theorem secant_bank' {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} (hR : Reads U z γ e q) (he : N29_7Fin.Fine e)
    (hB : Bank d e F L q s r φ A T) {x y : ℝ} (hx : x ∈ Ioo (-r) r) (hy : y ∈ Ioo (-r) r) (hxy : T x ≠ T y) :
    (Passage.ray U z γ k θ).arg (min (T x) (T y)) (max (T x) (T y)) = A x y + sd d := by
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]; exact secant_bank hR he hB hx hy h
  · rw [min_eq_right h.le, max_eq_left h.le, secant_bank hR he hB hy hx h, hB.asymm _ (real_shd hy) _ (real_shd hx)]

/-- **The bank chart of a ray as a bank chart of its past.** -/
theorem nb_of {F : Flattening} (hR : Reads U z γ e q) (he : N29_7Fin.Fine e) (hsq : s < q)
    (hB : Bank d e ((Homeomorph.addRight z).trans F.F) (fun v w => F.L (v + z) (w + z)) q s r φ A T) :
    Nb ((Passage.ray U z γ k θ).earlier q) {w | d.sign * (F.F w).im < 0} ((Passage.ray U z γ k θ).pos s) r
      fun w => φ w + z := by
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith [hB.rpos], hB.rpos⟩
  have hp := hR.pos (k := k) (θ := θ) he hsq.le
  refine ⟨hB.rpos, hB.diff.add_const _, hB.cont.add continuousOn_const,
    fun v hv w hw h => hB.inj hv hw (add_right_cancel h), fun w hw => ?_, fun x hx => ?_, ?_, hB.side, fun ρ hρ => ?_⟩
  · rw [hR.earlier he le_rfl]
    rintro (h1 | ⟨t, ht, h1⟩)
    · exact (hB.out w hw).1 (by simpa using h1)
    · exact (hB.out w hw).2 t ht (add_right_cancel h1).symm
  · rw [hR.earlier he le_rfl]
    have h1 := hB.time x hx
    exact .inr ⟨T x, h1.1.le, by show e.η (T x) + z = φ x + z; rw [h1.2]⟩
  · have h1 := (hB.time 0 h0).2
    rw [hB.zero, Complex.ofReal_zero] at h1
    show φ 0 + z = _
    rw [h1, hp]
  · have h1 : Tendsto (fun w : ℂ => w - z) (𝓝 ((Passage.ray U z γ k θ).pos s)) (𝓝 (e.η s)) := by
      have h2 : Continuous fun w : ℂ => w - z := by fun_prop
      have h3 := h2.tendsto (e.η s + z)
      rw [add_sub_cancel_right] at h3
      rw [hp]; exact h3
    filter_upwards [h1.eventually (hB.near ρ hρ)] with w hw hS
    have h4 : w - z ∈ φ '' halfDisk ρ := hw (by
      show d.sign * (F.F (w - z + z)).im < 0
      rw [sub_add_cancel]; exact hS)
    obtain ⟨v, hv, hve⟩ := h4
    exact ⟨v, hv, by show φ v + z = w; rw [hve]; ring⟩

/-! ### Lifts -/

theorem exists_lift_H (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) : ∃ τ, Lift H f τ := by
  have hc : Convex ℝ H := convex_halfSpace_im_gt 0
  have hs : IsSimplyConnected H := by
    have : ContractibleSpace H := hc.contractibleSpace ⟨Complex.I, by show 0 < Complex.I.im; simp⟩
    exact (inferInstance : SimplyConnectedSpace (H : Set ℂ))
  obtain ⟨l, hl, he⟩ := InteractingSLE.exists_differentiableOn_exp_eq_of_isSimplyConnected isOpen_H hs
    (hd.deriv isOpen_H) fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_H hd hi hz
  exact ⟨fun z => (l z).im, Complex.continuous_im.comp_continuousOn hl.continuousOn, fun z hz =>
    N27_1Fin.argOf_im (he z hz)⟩

/-- **The adapted argument of the canonical chart.** -/
theorem exists_tau {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hδ : 0 < δ)
    (hB : Bank d e F L q s r φ A T) (hG : Over f (fun w => φ w + z) r δ G) :
    ∃ τ, Lift H f τ ∧ ∀ u ∈ H ∩ ball 0 δ, τ u = A (G u) (G u) + (deriv G u).arg := by
  obtain ⟨τ, hτ⟩ := exists_lift_H hd hi
  obtain ⟨g1, -, g2, g3, g4⟩ := hG
  obtain ⟨c, a⟩ := side_arg hB g1 g2 g3
  have hdiag : ∀ u ∈ halfDisk δ, (u, u) ∈ Pr δ := fun u hu => ⟨half_shd hu, half_shd hu, fun _ => hu.1⟩
  have hdd : ∀ u : ℂ, dd G u u = deriv G u := fun u => ite_eq_left rfl
  have hα : Lift (halfDisk δ) f fun u => A (G u) (G u) + (deriv G u).arg := by
    refine ⟨?_, fun u hu => ?_⟩
    · have := c.comp (f := fun u : ℂ => (u, u)) (by fun_prop) hdiag
      simpa only [Function.comp_def, hdd] using this
    · have h1 := a _ (hdiag u hu)
      simp only [hdd] at h1
      have h2 : deriv f u = dq (fun u => φ (G u)) (u, u) := by
        unfold dq
        rw [ite_eq_left rfl, ← deriv_add_const (f := fun u => φ (G u)) z]
        exact (eventuallyEq_of_mem ((half_open δ).mem_nhds hu) g4).deriv_eq
      rw [h2]; exact h1
  obtain ⟨u₀, hu₀⟩ : (halfDisk δ).Nonempty :=
    closure_nonempty_iff.1 ⟨0, shd_closure ⟨by simp, by simpa using hδ⟩⟩
  have hsub : halfDisk δ ⊆ H := fun _ hu => hu.1
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff (hα.2 u₀ hu₀) (hτ.2 u₀ hu₀.1)
  refine ⟨fun u => τ u + n * fullTurn, ⟨hτ.1.add continuousOn_const, fun u hu =>
    (N29_1.argOf_add_int_mul n).2 (hτ.2 u hu)⟩, fun u hu => ?_⟩
  have := N7_3Fin.lift_diff (half_conn δ) hα ⟨hτ.1.mono hsub, fun v hv => hτ.2 v hv.1⟩ hu hu₀
  show τ u + n * fullTurn = _
  beta_reduce at this hn
  linarith

end IGBlueprint.Lib.N31_5Fin.Com
