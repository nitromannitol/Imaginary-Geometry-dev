import IGBlueprint.Lib.N67_1FinGlu
import IGBlueprint.Lib.N67_1FinLap
import IGBlueprint.Lib.N65_4FinEnd

/-!
# Node 67.1: one opening sheet, and its copy in the second plane

`Sheet`: what is used about one bank `c` of the cover. `Sq`: the four clocks of the bank, of its image, of the translated bank `c.map (tr (gap u k))` and of the exchanged
image; they commute (`Sq.clock`). `step_half`: a translated bank of the first plane and a bank of the second plane with a common incoming arc at an interior point go on together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Meet Ahead clean)
open IGBlueprint.Lib.N59_2Fin (wc ex)
open IGBlueprint.Lib.N57_2Fin (wp wc_wp wp_wc wp_ne wp_inj wp_cont wp_zero)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)

variable {C : Set Sample} {K : ℝ} {w : Word} {z : ℕ → ℂ} {u : ℂ} {g : HField} {s : Side} {c c' : Curve} {k : ℤ} {x : Sph} {t v : ℝ}

/-- **What is used about one bank** `c` of the cover. -/
structure Sheet (C : Set Sample) (K : ℝ) (w : Word) (z : ℕ → ℂ) (u : ℂ) (g : HField) (s : Side) (c : Curve) : Prop where
  up : u ∈ H
  simple : c.Simple
  start : c.run 0 = pt 0
  fin : c.run 1 = pole
  sub : c.trace ⊆ closure half
  cont : ContinuousOn (coverOut u) c.trace
  rays : Rays K w z g
  ride : ∀ t ∈ Ioo (0 : ℝ) 1, (c.map (coverOut u)).run t ∈ half → N65_4Fin.Rides K w z s g (c.map (coverOut u)) t
  npole : ∀ t ∈ Ioo (0 : ℝ) 1, coverOut u (c.run t) ≠ pole
  miss : ∀ t ∈ Icc (0 : ℝ) 1, coverOut u (c.run t) ≠ pt 0
  real : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, (c.map (coverOut u)).part 0 t' = (c.part 0 t).map (coverOut u) →
    ∀ y : ℝ, coverOut u (c.run t) = realPt y → ∃ (m : ℕ) (σ : Side),
      RealTurn C K (clean (w.outerSteps K)) s g (c.map (coverOut u)) t' y m σ ∧ σ.sign * lapOf (c.run t) ∈ Ioo (-(m + 1 : ℝ)) (-m)
  stem : (c.map (coverOut u)).through (frontier half) = halfPath (dual K) s.θ (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g)

theorem ne_of_start (hc : c.Simple) (h0 : c.run 0 = pt 0) : ∀ r ∈ Ioc (0 : ℝ) 1, c.run r ≠ pt 0 := fun _ hr e =>
  hr.1.ne (hc ⟨le_rfl, zero_le_one⟩ ⟨hr.1.le, hr.2⟩ (h0.trans e.symm))

theorem Pic.inner {F : SphereMap} {φ : ℝ → ℝ} (h : Pic F c φ) (hs : StrictMonoOn φ (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) : φ t ∈ Ioo (0 : ℝ) 1 :=
  ⟨h.zero ▸ hs ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1, h.one ▸ hs ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩

/-- The clock of an image under an injective map. -/
theorem inj_pic {F : SphereMap} (hF : Continuous F) (hi : Function.Injective F) (hc : c.Simple) : ∃ η, Pic F c η ∧ StrictMonoOn η (Icc 0 1) := by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨η, hη⟩ := exists_pic (c := c) (F := F) hF.continuousOn I0 I1 fun e => zero_ne_one (hc I0 I1 (hi e))
  refine ⟨η, hη, fun a ha b hb hab => (hη.mono ha hb hab.le).lt_of_ne fun e => hab.ne (hc ha hb (hi ?_))⟩
  rw [← hη.run a ha, ← hη.run b hb, e]

theorem tr_half {r : ℝ} (h : x ∈ half) : tr r x ∈ half := by
  have h0 : x ≠ pt 0 := N57_2Fin.half_ne h
  rw [tr_of h0]
  refine N57_2Fin.wp_half ?_
  rw [Complex.add_im, Complex.ofReal_im, add_zero]
  obtain ⟨p, hp, rfl⟩ := h
  have h1 : wc (pt p) = -p⁻¹ := by
    show value (exchange (pt p)) = _
    rw [N33_1Fin.exchange_pt (h_ne hp)]; rfl
  rw [h1]; exact inv_up hp

/-- **The four clocks.** -/
structure Sq (u : ℂ) (k : ℤ) (c : Curve) (φ η κ ψ : ℝ → ℝ) : Prop where
  pφ : Pic (coverOut u) c φ
  sφ : StrictMonoOn φ (Icc 0 1)
  pη : Pic (tr (gap u k)) c η
  sη : StrictMonoOn η (Icc 0 1)
  pκ : Pic exchange (c.map (coverOut u)) κ
  sκ : StrictMonoOn κ (Icc 0 1)
  pψ : Pic (coverOut (-u⁻¹)) (c.map (tr (gap u k))) ψ
  sψ : StrictMonoOn ψ (Icc 0 1)
  image : (c.map (tr (gap u k))).map (coverOut (-u⁻¹)) = (c.map (coverOut u)).map exchange
  clock : ∀ t ∈ Icc (0 : ℝ) 1, ψ (η t) = κ (φ t)

namespace Sheet

variable (h : Sheet C K w z u g s c)
include h

theorem nz : ∀ r ∈ Ioc (0 : ℝ) 1, c.run r ≠ pt 0 := ne_of_start h.simple h.start

theorem pic : ∃ φ, Pic (coverOut u) c φ ∧ StrictMonoOn φ (Icc 0 1) := cover_pic h.up h.simple h.nz h.cont

theorem copy_simple (k : ℤ) : (c.map (tr (gap u k))).Simple := simple_map h.simple (tr_cont _) (tr_inj _)

theorem copy_nz (k : ℤ) : ∀ r ∈ Ioc (0 : ℝ) 1, (c.map (tr (gap u k))).run r ≠ pt 0 :=
  ne_of_start (h.copy_simple k) (by rw [(map_ends (tr_cont _).continuousOn).1, h.start, tr_zero])

theorem square (k : ℤ) : ∃ φ η κ ψ, Sq u k c φ η κ ψ := by
  obtain ⟨φ, pφ, sφ⟩ := h.pic
  obtain ⟨η, pη, sη⟩ := inj_pic (tr_cont (gap u k)) (tr_inj _) h.simple
  obtain ⟨κ, pκ, sκ⟩ := pic_ex pφ.len
  have hc := cont_tr h.up k h.cont
  obtain ⟨ψ, pψ, sψ⟩ := cover_pic (inv_uh h.up) (h.copy_simple k) (h.copy_nz k) hc
  have hi := map_gap h.up k h.cont
  refine ⟨φ, η, κ, ψ, pφ, sφ, pη, sη, pκ, sκ, pψ, sψ, hi, fun t ht => ?_⟩
  have e1 := pψ.part 0 (η t) le_rfl (pη.mem ht).1 (pη.mem ht).2
  have e2 := pη.part 0 t le_rfl ht.1 ht.2
  have e3 := pκ.part 0 (φ t) le_rfl (pφ.mem ht).1 (pφ.mem ht).2
  have e4 := pφ.part 0 t le_rfl ht.1 ht.2
  rw [pψ.zero] at e1; rw [pη.zero] at e2; rw [pκ.zero] at e3; rw [pφ.zero] at e4
  have e5 := map_gap h.up k (h.cont.mono (part_sub (c := c) le_rfl ht.1 ht.2))
  rw [e2, e5, ← e4, ← e3, hi] at e1
  rcases le_total (ψ (η t)) (κ (φ t)) with h2 | h2
  · exact (N56_9Fin.part_mid (pψ.mem (pη.mem ht)) (pκ.mem (pφ.mem ht)) h2 le_rfl pκ.len e1).symm
  · exact N56_9Fin.part_mid (pκ.mem (pφ.mem ht)) (pψ.mem (pη.mem ht)) h2 le_rfl pκ.len e1.symm

/-- Interior points of the cover are interior points of the image. -/
theorem run_half {φ : ℝ → ℝ} (p : Pic (coverOut u) c φ) (ht : t ∈ Icc (0 : ℝ) 1) (hh : c.run t ∈ half) : (c.map (coverOut u)).run (φ t) ∈ half := by
  rw [p.run t ht]; exact cover_half h.up hh

/-- **The step at an interior time.** -/
theorem step_half (h' : Sheet C K (w.complement K) (zex z) (-u⁻¹) (exchangeSigned K g) s.opp c')
    (e : ∀ i, halfPath (dual K) s.opp.θ ((w.complement K).outerSteps K) (zex z i) (centeredOut (dual K) (exchangeSigned K g)) =
      (halfPath (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)).map exchange)
    {φ η κ ψ : ℝ → ℝ} (q : Sq u k c φ η κ ψ) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (hm : Meet (c.map (tr (gap u k))) c' (η t) v)
    (hh : c.run t ∈ half) : Ahead (c.map (tr (gap u k))) c' (η t) v := by
  obtain ⟨φ', p', s'⟩ := h'.pic
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  have h1 : (c.map (tr (gap u k))).run (η t) ∈ half := by rw [q.pη.run t ht']; exact tr_half hh
  have h2 : c'.run v ∈ half := (N59_1Fin.Meet.run hm) ▸ h1
  have it := q.pφ.inner q.sφ ht
  refine inner_go h'.up h'.rays (h.copy_simple k) h'.simple q.pψ q.sψ p' s' (q.pη.inner q.sη ht) hv h1 hm (s := s.opp) ?_
    (ridesB (h'.ride _ (p'.inner s' hv) (h'.run_half p' hv' h2)))
  rw [q.image, q.clock t ht']
  exact RidesB.exch h.rays h'.rays e q.pκ q.sκ it (h.run_half q.pφ ht' hh) (ridesB (h.ride _ it (h.run_half q.pφ ht' hh)))

end Sheet

/-! ### Real points of the cover -/

/-- The points over the real line. -/
theorem cover_line (hu : u ∈ H) (ζ : ℝ) : (coverOut u (wp ζ) = pole ∧ ∃ n : ℤ, ζ = 2 * π * n) ∨ ∃ y : ℝ, coverOut u (wp ζ) = realPt y := by
  have hp : 0 < 2 * π := by positivity
  set n : ℤ := ⌊ζ / (2 * π)⌋ with hn
  have h1 := Int.floor_le (ζ / (2 * π))
  have h2 := Int.lt_floor_add_one (ζ / (2 * π))
  rw [← hn] at h1 h2
  rw [le_div_iff₀ hp] at h1; rw [div_lt_iff₀ hp] at h2
  have he : ex (wp ζ) = ex (wp ((ζ - 2 * π * n : ℝ) : ℂ)) := by
    show Complex.exp (Complex.I * wc _) = Complex.exp (Complex.I * wc _)
    rw [wc_wp, wc_wp]
    have : Complex.I * (ζ : ℂ) = Complex.I * ((ζ - 2 * π * n : ℝ) : ℂ) + (n : ℂ) * (2 * π * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h3 := (N59_2Fin.coverOut_eq_iff hu (wp_ne _) (wp_ne _)).2 he
  rcases (show 0 ≤ ζ - 2 * π * n by linarith).eq_or_lt with h0 | h0
  · left
    refine ⟨?_, n, by linarith⟩
    rw [h3, ← h0]
    exact N59_2Fin.coverOut_of_eq hu (wp_ne _) (by show Complex.exp (Complex.I * wc _) = 1; rw [wc_wp, Complex.ofReal_zero, mul_zero, Complex.exp_zero])
  · right
    exact ⟨_, h3.trans (N65_2Fin.real_turn hu ⟨h0, by linarith⟩)⟩

/-- At an inner time a bank is in the half-plane or over a real point. -/
theorem Sheet.cases (h : Sheet C K w z u g s c) (ht : t ∈ Ioo (0 : ℝ) 1) : c.run t ∈ half ∨ ∃ ζ y : ℝ, c.run t = wp ζ ∧ coverOut u (c.run t) = realPt y := by
  by_cases hh : c.run t ∈ half
  · exact Or.inl hh
  · right
    have h0 := h.nz t ⟨ht.1, ht.2.le⟩
    have h1 := N57_2Fin.real_of (h.sub (run_trace c ⟨ht.1.le, ht.2.le⟩)) hh h0
    have h2 : c.run t = wp (((wc (c.run t)).re : ℝ) : ℂ) := by
      rw [show (((wc (c.run t)).re : ℝ) : ℂ) = wc (c.run t) from Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h1]), wp_wc h0]
    rcases cover_line h.up (wc (c.run t)).re with h3 | ⟨y, h3⟩
    · exact absurd (h2 ▸ h3.1) (h.npole t ht)
    · exact ⟨_, y, h2, by rw [h2]; exact h3⟩

end IGBlueprint.Lib.N67_1Fin
