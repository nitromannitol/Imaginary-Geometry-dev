import IGBlueprint.Lib.N43_3FinRstSid

/-!
# Node 43.3, the restart: boundary values on the sides of the slit

`side_all`: at every point of the side `d` the mean, corrected by the argument of the chart, tends to `∓λ` minus an integer
number of periods; the integer is the same on the whole side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq Edge)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Lb Rb Bk Loc Ar hdk Times Reads)
local notation "QH" => QuantumZipper.H

variable {l : ArmSlit} {c : Curve} {z : ℂ} {γ : Ray} {x : ℝ} {τ : ℝ → ℝ} {F gL ζ : ℂ → ℂ} {Z : ℝ → ℝ} {e : PlaneRay}
  {q a b : ℝ} {d : Side} {Λ : ℂ × ℂ → ℝ} {k θ : ℝ} {m : ℂ → ℝ}

/-- The bank property of the mean in one frame. -/
def BankAt (k : ℝ) (z : ℂ) (c : Curve) (m : ℂ → ℝ) (e : PlaneRay) (q : ℝ) : Prop :=
  ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) - z ∈ e.trace q) →
    MapsTo f (halfDisk R) (H \ c.finiteTrace) → ∀ y ∈ Ioo (-R) R,
      Tendsto (fun w => m (f w) - (e.extMean (.flow k 0 0) q (f w - z) - π / 2 * chi k)) (𝓝[H] (y : ℂ)) (𝓝 0)

theorem SideNear.inj {t₀ δ : ℝ} {n : ℤ} (h : SideNear l z γ τ Λ k θ d t₀ δ n) : InjOn τ (Ioo (t₀ - δ) (t₀ + δ)) := by
  have := h.mono
  cases d
  · exact StrictMonoOn.injOn this
  · exact StrictAntiOn.injOn this

/-- **The boundary value near a point of a side**, with its integer. -/
theorem side_lim (hk : flowing k) (hC : Cut l z γ x τ) (hr : Run z γ c x) (he : Fine e)
    (hconf : MapsTo (localCoord l.f) QH (QH \ c.finiteTrace))
    (hf : Frm (localCoord l.f) z e q a b gL ζ Z) (hb : ∀ t ∈ Ioo a b, Z t ∈ Bk d e q)
    (hB : BankAt k z c m e q) {t₀ r δ : ℝ} {n : ℤ} (hN : Near Λ e q a b gL ζ Z t₀ r δ n)
    (hS : SideNear l z γ τ Λ k θ d t₀ δ n) : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
    Tendsto (fun y => m (localCoord l.f y) + π / 2 * chi k - chi k * Λ (y, y)) (𝓝[QH] (t : ℂ))
      (𝓝 (d.select (-lam k) (lam k) - n * (2 * π * chi k))) := by
  intro t ht
  have h1 := local_lim hk he hf hN hb t ht
  -- the chart at `t`
  obtain ⟨R, hR0, hR1⟩ : ∃ R > 0, ∀ y ∈ Icc (-R) R, t + y ∈ Ioo (t₀ - δ) (t₀ + δ) := by
    refine ⟨min (t - (t₀ - δ)) (t₀ + δ - t) / 2, by have := lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2); linarith, fun y hy => ?_⟩
    have h2 := lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)
    have h3 := min_le_left (t - (t₀ - δ)) (t₀ + δ - t)
    have h4 := min_le_right (t - (t₀ - δ)) (t₀ + δ - t)
    constructor <;> linarith [hy.1, hy.2]
  have hcl : ∀ w ∈ closure (halfDisk R), 0 ≤ w.im ∧ ‖w‖ ≤ R := fun w hw => by
    have h2 : IsClosed ({w : ℂ | 0 ≤ w.im} ∩ {w : ℂ | ‖w‖ ≤ R}) :=
      (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le continuous_norm continuous_const)
    exact h2.closure_subset_iff.2 (fun v hv => ⟨(show 0 < v.im from hv.1).le, (mem_ball_zero_iff.1 hv.2).le⟩) hw
  have him : ∀ w : ℂ, ((t : ℂ) + w).im = w.im := fun w => by simp
  have hcase : ∀ w ∈ closure (halfDisk R), ((t : ℂ) + w) ∈ QH ∨ ∃ s ∈ Ioo (t₀ - δ) (t₀ + δ), (t : ℂ) + w = (s : ℂ) := fun w hw => by
    obtain ⟨h2, h3⟩ := hcl w hw
    rcases h2.lt_or_eq with h4 | h4
    · exact Or.inl (show 0 < ((t : ℂ) + w).im by rw [him]; exact h4)
    · refine Or.inr ⟨t + w.re, hR1 _ (abs_le.1 ((Complex.abs_re_le_norm w).trans h3)), Complex.ext (by simp) (by simp [← h4])⟩
  have hreal : ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), τ s ∈ Alive (around hWin z) γ ∧ localCoord l.f s = N43_1Fin.pos hWin z γ (τ s) :=
    fun s hs => hC.time s (hC.side_sub (hS.sub hs)).1 (hC.side_sub (hS.sub hs)).2
  have hch : N30_4Fin.Chart (fun w => localCoord l.f (t + w)) R := by
    refine ⟨hR0, ?_, ?_, ?_⟩
    · exact hC.near.cont.comp (by fun_prop) fun w hw => by show 0 ≤ ((t : ℂ) + w).im; rw [him]; exact (hcl w hw).1
    · intro v hv w hw hvw
      have hvw' : localCoord l.f (t + v) = localCoord l.f (t + w) := hvw
      rcases hcase v hv with h2 | ⟨s, hs, h2⟩ <;> rcases hcase w hw with h3 | ⟨s', hs', h3⟩
      · exact add_left_cancel (hC.near.inj h2 h3 hvw')
      · rw [h3, (hreal s' hs').2] at hvw'
        exact absurd hvw' ((hC.off _ h2).2 _ (hreal s' hs').1)
      · rw [h2, (hreal s hs).2] at hvw'
        exact absurd hvw'.symm ((hC.off _ h3).2 _ (hreal s hs).1)
      · rw [h2, h3, (hreal s hs).2, (hreal s' hs').2] at hvw'
        have h4 := hS.inj hs hs' (hr.injX.1 (hreal s hs).1 (hreal s' hs').1 hvw')
        exact add_left_cancel (h2.trans ((congrArg _ h4).trans h3.symm))
    · refine hC.near.diff.comp (by fun_prop) fun w hw => ?_
      show 0 < ((t : ℂ) + w).im
      rw [him]; exact hw.1
  have htr : ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), localCoord l.f s - z ∈ e.trace q := fun s hs => by
    have h2 := (hN.sub s hs).1
    obtain ⟨T, hT, -⟩ := N27_1Fin.exists_times he q
    have h3 := (hT _ (N27_1Fin.bk_sub (hb s h2))).1
    rw [hf.value he h2 h3]
    exact N27_1Fin.exp_old he h3
  have h2 := hB _ R hch (fun y hy => by
      show localCoord l.f ((t : ℂ) + (y : ℂ)) - z ∈ _
      rw [← Complex.ofReal_add]; exact htr _ (hR1 y ⟨hy.1.le, hy.2.le⟩)) (fun w hw => hconf (by
      show 0 < ((t : ℂ) + w).im
      rw [him]; exact hw.1)) 0 ⟨by linarith, hR0⟩
  have h3 : Tendsto (fun y : ℂ => y - t) (𝓝[QH] (t : ℂ)) (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun y : ℂ => y - t) (𝓝 (t : ℂ)) (𝓝 ((t : ℂ) - t)) := (continuous_id.sub continuous_const).tendsto _
      rw [sub_self] at this
      exact (by simpa using this : Tendsto (fun y : ℂ => y - t) (𝓝 (t : ℂ)) (𝓝 ((0 : ℝ) : ℂ))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      show 0 < (y - t).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hy
  have h4 := (h2.comp h3).add h1
  rw [zero_add] at h4
  refine h4.congr fun y => ?_
  simp only [Function.comp_apply, add_sub_cancel]
  ring

/-- **The integer of a side.** -/
theorem side_all (hk : flowing k) (hC : Cut l z γ x τ) (hr : Run z γ c x) (hΛ : SecArg (localCoord l.f) Λ)
    (hconf : MapsTo (localCoord l.f) QH (QH \ c.finiteTrace))
    (hpl : ∀ q : ℚ, Ray.live (around hWin z) γ q → ∃ e : PlaneRay, Fine e ∧ Reads hWin z γ e q ∧ BankAt k z c m e q) (d : Side) (θ : ℝ) :
    ∃ n : ℤ, ∀ t₀ ∈ sideInt l d, (∃ δ, SideNear l z γ τ Λ k θ d t₀ δ n) ∧
      Tendsto (fun y => m (localCoord l.f y) + π / 2 * chi k - chi k * Λ (y, y)) (𝓝[QH] (t₀ : ℂ))
        (𝓝 (d.select (-lam k) (lam k) - n * (2 * π * chi k))) := by
  have hloc : ∀ t₀ ∈ sideInt l d, ∃ δ, ∃ n : ℤ, SideNear l z γ τ Λ k θ d t₀ δ n ∧ ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
      Tendsto (fun y => m (localCoord l.f y) + π / 2 * chi k - chi k * Λ (y, y)) (𝓝[QH] (t : ℂ))
        (𝓝 (d.select (-lam k) (lam k) - n * (2 * π * chi k))) := fun t₀ ht₀ => by
    obtain ⟨q, hq, a, b, h1, h2, h3⟩ := side_frm hC hr ht₀
    obtain ⟨e, he, hR, hB⟩ := hpl q hq
    obtain ⟨gL, ζ, Z, h4, h5⟩ := h3 e he hR
    obtain ⟨r, δ, n, h6, h7⟩ := side_near hC hr hΛ k θ he hR h4 h2 h5 h1
    exact ⟨δ, n, h7, side_lim hk hC hr he hconf h4 h5 hB h6 h7⟩
  choose! δ n h1 h2 using hloc
  have hP : 0 < 2 * π * chi k := by
    have := N43_1Fin.chi_pos hk
    positivity
  have huniq : ∀ (t : ℝ) (i j : ℤ), Tendsto (fun y => m (localCoord l.f y) + π / 2 * chi k - chi k * Λ (y, y)) (𝓝[QH] (t : ℂ))
      (𝓝 (d.select (-lam k) (lam k) - i * (2 * π * chi k))) → Tendsto (fun y => m (localCoord l.f y) + π / 2 * chi k - chi k * Λ (y, y))
      (𝓝[QH] (t : ℂ)) (𝓝 (d.select (-lam k) (lam k) - j * (2 * π * chi k))) → i = j := fun t i j hi hj => by
    have hnb : (𝓝[QH] (t : ℂ)).NeBot := nhds_H_neBot (y := (t : ℂ)) (by simp)
    have h3 := tendsto_nhds_unique hi hj
    have h4 : ((i : ℝ) - j) * (2 * π * chi k) = 0 := by linarith
    have h5 : (i : ℝ) = j := sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hP.ne')
    exact_mod_cast h5
  have hself : ∀ t₀ ∈ sideInt l d, t₀ ∈ Ioo (t₀ - δ t₀) (t₀ + δ t₀) := fun t₀ ht₀ => by
    have := (h1 t₀ ht₀).pos; constructor <;> linarith
  have hne : (sideInt l d).Nonempty := by
    cases d
    · exact nonempty_Ioo.2 hC.seed_lt
    · exact nonempty_Ioo.2 hC.seed_pos
  have hpre : IsPreconnected (sideInt l d) := by
    cases d
    · exact isPreconnected_Ioo
    · exact isPreconnected_Ioo
  obtain ⟨s, hs⟩ := hne
  have hcont : ContinuousOn n (sideInt l d) := fun t₀ ht₀ => by
    refine (continuousAt_const (y := n t₀)).continuousWithinAt.congr_of_eventuallyEq ?_ rfl
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [isOpen_Ioo.mem_nhds (hself t₀ ht₀)] with t ht
    have ht' := (h1 t₀ ht₀).sub ht
    exact huniq t _ _ (h2 t ht' t (hself t ht')) (h2 t₀ ht₀ t ht)
  have hconst : ∀ t₀ ∈ sideInt l d, n t₀ = n s := fun t₀ ht₀ => hpre.constant hcont ht₀ hs
  refine ⟨n s, fun t₀ ht₀ => ⟨⟨δ t₀, ?_⟩, ?_⟩⟩
  · rw [← hconst t₀ ht₀]; exact h1 t₀ ht₀
  · rw [← hconst t₀ ht₀]; exact h2 t₀ ht₀ t₀ (hself t₀ ht₀)

end IGBlueprint.Lib.N43_3Fin.Rst
