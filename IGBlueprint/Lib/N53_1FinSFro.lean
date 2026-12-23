import IGBlueprint.Lib.N53_1FinSPst

/-!
# Node 53.1, `SideStep`: the past is bounded by the two arms

`Arr`: two paths from the label which run up to the times `T e` in the closed cell of the label, bound there the past of the curve of the cell, and then run along the
walls of their sides. `Arr.low`: below the landing point a wall is off the past. `Arr.arms`: the paths are in the past. **`Arr.bdry`**: the frontier of the past is on the paths.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH exists_walls)

variable {p : Seed} {d : Walls} {Λ : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l l' : Lens} {s₀ : ℝ} {A : Curve} {b : Side → ℝ → ℂ} {T : Side → ℝ}

/-- **Two paths from a label**, as `CellArms`. -/
structure Arr (p : Seed) (d : Walls) (l : Lens) (A : Curve) (b : Side → ℝ → ℂ) (T : Side → ℝ) : Prop where
  cont : ∀ e, Continuous (b e)
  esc : ∀ e (q : ℂ), ¬ Tendsto (b e) atTop (𝓝 q)
  pos : ∀ e, 0 < T e
  mem : ∀ e, ∀ t ∈ Icc 0 (T e), b e t ∈ Cl l
  dens : ∀ e, ∀ s t, 0 ≤ s → s < t → t ≤ T e → ∃ r ∈ Ioo s t, b e r ∈ points l.dom
  run : ∀ e, Runs (b e) (wlin p d e) (T e)
  past : PastC A (fun e t => bk l (b e t)) T
  side : InSide A (fun e t => bk l (b e t)) T

/-- The clock of a wall in a cell. -/
theorem wclk (R : Run (wallLines p d).1 (wallLines p d).2 Λ B φ S) (hl : l ∈ Λ) (e : Side) : ∃ τ : ℝ → ℝ, ContinuousOn τ e.ray ∧
    (∀ y ∈ e.ray, ∀ y' ∈ e.ray, e.sign * y < e.sign * y' → τ y < τ y') ∧ ∀ y ∈ e.ray, l.liftMap (y : ℝ) = wlin p d e (τ y) := by
  obtain ⟨-, τ, σ, W⟩ := exists_walls (l := l) R.str.la R.str.lc (R.inc l hl).1 (R.inc l hl).2.2
  cases e
  · have e : Side.left.ray = Iio 0 := by ext y; simp [Side.ray, Side.sign]
    rw [e]
    refine ⟨σ, W.lc, fun x hx y hy h => W.la hy hx ?_, fun y hy => W.left y hy⟩
    simp only [Side.sign] at h; linarith
  · have e : Side.right.ray = Ioi 0 := by ext y; simp [Side.ray, Side.sign]
    rw [e]
    refine ⟨τ, W.rc, fun x hx y hy h => W.rm hx hy ?_, fun y hy => W.right y hy⟩
    simp only [Side.sign] at h; linarith

theorem sgn_mul (e : Side) (x : ℝ) : e.sign * (e.sign * x) = x := by cases e <;> simp [Side.sign]

namespace Arr

variable (M : Arr p d l A b T) (L : Loc p d Λ B φ S l s₀)
include M L

/-- The clock on the wall. -/
theorem clock (e : Side) : ∃ σ : ℝ → ℝ, ContinuousOn σ (Ici (T e)) ∧ StrictMonoOn σ (Ici (T e)) ∧ (∀ r ≥ T e, b e r = wlin p d e (σ r)) ∧ Tendsto σ atTop atTop := by
  obtain ⟨σ, h1, h2, h3⟩ := M.run e
  refine ⟨σ, h1, h2, h3, ?_⟩
  have hm : Monotone fun r => σ (max r (T e)) := fun x y h => h2.monotoneOn (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max_right _ h)
  have he : (fun r => σ (max r (T e))) =ᶠ[atTop] σ := by
    filter_upwards [eventually_ge_atTop (T e)] with r hr using by rw [max_eq_left hr]
  rcases tendsto_atTop_of_monotone hm with h | ⟨x, h⟩
  · exact h.congr' he
  · refine absurd ((((L.line e).cont.tendsto x).comp (h.congr' he)).congr' ?_) (M.esc e (wlin p d e x))
    filter_upwards [eventually_ge_atTop (T e)] with r hr using (h3 r hr).symm

/-- The landing point is over a real point of its side. -/
theorem land (hA : A.trace = (B l).run '' Icc 0 s₀) (e : Side) : ∃ y ∈ e.ray, bk l (b e (T e)) = (y : ℝ) ∧ b e (T e) = l.liftMap (y : ℝ) := by
  obtain ⟨σ, -, -, h3⟩ := M.run e
  have hT : T e ∈ Icc 0 (T e) := ⟨(M.pos e).le, le_rfl⟩
  have h1 : b e (T e) ∉ points l.dom := fun h => band_off L.la L.lc (L.dom_band L.hl h) e ⟨_, (h3 _ le_rfl).symm⟩
  obtain ⟨s, y, hy, h4, h5⟩ := real_of L.ok (M.mem e _ hT) h1
  refine ⟨y, ?_, h4, h5⟩
  by_contra hn
  have hn : ¬ 0 < e.sign * y := hn
  -- then the pole is in the past of the cell
  have h6 : ∀ x ∈ e.ray, exchange (realPt x) ∈ A.trace := fun x hx => (M.past.side e x hx).2 (by
    show e.sign * (bk l (b e (T e))).re ≤ _
    have hx : 0 < e.sign * x := hx
    rw [h4, Complex.ofReal_re]; linarith)
  have h7 : Tendsto (fun x : ℝ => exchange (realPt (e.sign * x))) (𝓝[>] 0) (𝓝 pole) := by
    have h2 : Continuous fun x : ℝ => exchange (realPt (e.sign * x)) :=
      N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    have h3 : exchange (realPt (e.sign * 0)) = pole := by
      rw [mul_zero]
      show exchange (pt ((0 : ℝ) : ℂ)) = pole
      rw [Complex.ofReal_zero]; exact N17_2Ends.exchange_pt_zero
    rw [← h3]; exact (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  have h8 : pole ∈ A.trace := by
    refine (N9_8.isClosed_trace A).mem_of_tendsto h7 ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    refine h6 _ ?_
    show 0 < e.sign * (e.sign * x)
    rw [sgn_mul]; exact hx
  rw [hA] at h8
  obtain ⟨r, hr, h9⟩ := h8
  exact (L.R.ch l L.hl).fn' r ⟨hr.1, hr.2.trans_lt L.s0.2⟩ h9

/-- **Below the landing point the wall is off the past.** -/
theorem low (hA : A.trace = (B l).run '' Icc 0 s₀) (e : Side) {t₁ x : ℝ} (h1 : b e (T e) = wlin p d e t₁) (hx : x < t₁) : wlin p d e x ∉ ps S (φ l s₀) := fun hP => by
  obtain ⟨y₁, hy, h4, h5⟩ := M.land L hA e
  obtain ⟨τ, c1, c2, c3⟩ := wclk L.R L.hl e
  have e1 : τ y₁ = t₁ := (L.line e).inj (by rw [← c3 y₁ hy, ← h5, h1])
  have hy' : 0 < e.sign * y₁ := hy
  -- a point of the wall a little nearer to the tip
  set y₂ := e.sign * (e.sign * y₁ / 2) with hy₂
  have m2 : e.sign * y₂ = e.sign * y₁ / 2 := sgn_mul e _
  have r2 : y₂ ∈ e.ray := by show 0 < e.sign * y₂; rw [m2]; linarith
  have h6 : τ y₂ < t₁ := by rw [← e1]; exact c2 _ r2 _ hy (by rw [m2]; linarith)
  obtain ⟨t, ht, g1, -⟩ := good_dense L.R.str e (max_lt hx h6)
  have hseg : uIcc y₂ y₁ ⊆ e.ray := fun z hz => by
    show 0 < e.sign * z
    rcases mem_uIcc.1 hz with h | h <;> cases e <;> simp only [Side.sign] at hy' m2 ⊢ <;> linarith [h.1, h.2]
  have h7 : t ∈ uIcc (τ y₂) (τ y₁) := by rw [e1, uIcc_of_le h6.le]; exact ⟨(le_max_right _ _).trans ht.1.le, ht.2.le⟩
  obtain ⟨y, hyI, h8⟩ := intermediate_value_uIcc (c1.mono hseg) h7
  have ry : y ∈ e.ray := hseg hyI
  have h9 : e.sign * y < e.sign * y₁ := by
    by_contra h
    rcases (not_lt.1 h).eq_or_lt with h' | h'
    · have : y₁ = y := by rw [← sgn_mul e y₁, h', sgn_mul]
      rw [← this, e1] at h8; exact ht.2.ne h8.symm
    · have := c2 _ hy _ ry h'
      rw [e1, h8] at this; exact lt_asymm this ht.2
  have h10 : l.liftMap (y : ℝ) ∈ ps S (φ l s₀) := by rw [c3 y ry, h8]; exact L.up e ((le_max_left _ _).trans_lt ht.1) hP
  have h11 := L.to_run (ray_cl ry) (fun h => by
    rw [c3 y ry, h8] at h
    cases e
    · exact g1 h.1
    · exact g1 h.2) h10
  rw [← hA] at h11
  have h12 := (M.past.side e y ry).1 h11
  have h13 : e.sign * (bk l (b e (T e))).re ≤ e.sign * y := h12
  rw [h4, Complex.ofReal_re] at h13
  linarith

/-- **The paths are in the past.** -/
theorem arms (hA : A.trace = (B l).run '' Icc 0 s₀) (e : Side) {t : ℝ} (ht : 0 ≤ t) : b e t ∈ ps S (φ l s₀) := by
  have key : ∀ t ∈ Icc 0 (T e), b e t ∈ ps S (φ l s₀) := fun t ht => by
    rw [← (bk_mem (M.mem e t ht)).2]
    exact L.of_run (hA ▸ M.past.sub e t ht)
  rcases le_total t (T e) with h | h
  · exact key t ⟨ht, h⟩
  · rcases h.eq_or_lt with rfl | h'
    · exact key _ ⟨ht, le_rfl⟩
    · obtain ⟨σ, -, h2, h3⟩ := M.run e
      rw [h3 t h]
      refine L.up e (h2 self_mem_Ici h h') ?_
      rw [← h3 _ le_rfl]; exact key _ ⟨(M.pos e).le, le_rfl⟩

/-- **The frontier of the past is on the paths.** -/
theorem bdry (hA : A.trace = (B l).run '' Icc 0 s₀) : frontier (ps S (φ l s₀)) ⊆ {z | ∃ e, ∃ t ≥ 0, z = b e t} := fun z hz => by
  have hzP : z ∈ ps S (φ l s₀) := L.closed.frontier_subset hz
  have hni : z ∉ interior (ps S (φ l s₀)) := hz.2
  rcases closed_cases L.la L.lc (L.sub_closed hzP) with h | ⟨e, x, rfl⟩
  · obtain ⟨s, hs, rfl⟩ := hzP
    obtain ⟨l', hl', r, hr, rfl, hd⟩ := on_band L.R h
    by_cases hne : l' = l
    · subst hne
      obtain ⟨w, hw, e⟩ := L.ok.surj hd
      have h1 : exchange (pt w) ∈ A.trace := hA ▸ L.to_run' hw (e ▸ ⟨_, hs, rfl⟩)
      have h2 : exchange (pt w) ∈ frontier A.trace := by
        refine ⟨subset_closure h1, fun hi => hni ?_⟩
        set O : Set ℂ := {w | w ∈ H ∧ exchange (pt w) ∈ interior A.trace} with hO
        have oO : IsOpen O := QuantumZipper.isOpen_H.inter (isOpen_interior.preimage (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe))
        have sO : O ⊆ H := fun w hw => hw.1
        refine mem_interior.2 ⟨l'.liftMap '' O, ?_, QuantumZipper.CA.isOpen_image_of_injOn' oO (L.ok.diff.mono sO) ((L.ok.inj.mono fun w hw => H_cl hw).mono sO), ⟨w, ⟨hw, hi⟩, e⟩⟩
        rintro _ ⟨w', hw', rfl⟩
        exact L.of_run (hA ▸ interior_subset hw'.2)
      obtain ⟨e', t, ht, h3⟩ := M.past.rim w hw h2
      have h3 : w = bk l' (b e' t) := h3
      exact ⟨e', t, ht.1, by rw [← e, h3]; exact (bk_mem (M.mem e' t ht)).2⟩
    · exact absurd (mem_interior.2 ⟨_, L.whole hl' hne hd ⟨_, hs, rfl⟩, l'.dom.isOpen, hd⟩) hni
  · obtain ⟨σ, h1, h2, h3, h4⟩ := M.clock L e
    have h5 : σ (T e) ≤ x := not_lt.1 fun h => M.low L hA e (h3 _ le_rfl) h hzP
    obtain ⟨t', h6⟩ := (h4.eventually_ge_atTop x).exists_forall_of_atTop
    have h7 := h6 (max t' (T e)) (le_max_left _ _)
    obtain ⟨t, ht, h8⟩ := intermediate_value_Icc (le_max_right t' (T e)) (h1.mono fun r hr => hr.1) ⟨h5, h7⟩
    exact ⟨e, t, (M.pos e).le.trans ht.1, by rw [h3 t ht.1, h8]⟩

end Arr

end IGBlueprint.Lib.N53_1Fin
