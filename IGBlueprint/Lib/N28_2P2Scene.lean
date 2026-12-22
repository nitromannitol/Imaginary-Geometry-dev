import IGBlueprint.Lib.N28_2P2Wed
import IGBlueprint.Lib.N28_2P2Goal
import IGBlueprint.Lib.N27_4FinCover

/-!
# Node 28.2, piece P2: the geometry behind the first contact of two lines of a gate

`raw_scene`, `Scene'.view`: the scene of node 27.4 and its wedges at the landings, for lines which may touch the real
segment between their roots. `sceneGoal`: a contact that ends an excursion is the first contact or a landing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P2

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N27_4Fin
open QuantumZipper (Hbar)

/-- The scene of node 27.4 for lines which may touch the segment between their roots. -/
structure Scene' (e : Side) (Γ Δ : ℝ≥0 → ℂ) (xa xb : ℝ) (W : ℂ → ℂ) (α : ℂ → ℝ) (s₀ t₀ : ℝ≥0)
    (w : Word) (a : Stage) (ρ : ℝ≥0 → ℝ≥0) : Prop where
  wedge : Wedge e Γ Δ xb W α s₀ t₀
  Δ0 : Δ 0 = xb
  Γc : Continuous Γ
  Δc : Continuous Δ
  Γi : Function.Injective Γ
  Δi : Function.Injective Δ
  Γf : Tendsto (fun t => ‖Γ t‖) atTop atTop
  Γu : ∀ s > 0, Btw e xa xb (Γ s)
  Δu : ∀ t > 0, Btw e xa xb (Δ t)
  s0 : 0 < s₀
  t0 : 0 < t₀
  meet : Γ s₀ = Δ t₀
  first : ∀ s t, Γ s = Δ t → s₀ ≤ s ∧ t₀ ≤ t
  mono : StrictMono ρ
  start : ρ 0 = t₀
  onto : ∀ t ≥ t₀, ∃ s, ρ s = t
  read : ∀ s, W (a.η s) = Δ (ρ s)
  reg : Reg w a
  life : a.life = ⊤
  miss : ∀ t, ∀ x ∈ e.ray, a.η t ≠ (x : ℂ)
  thin : ∀ t : ℝ≥0, 0 < t → ∀ x : ℚ, a.η t ≠ ((x : ℝ) : ℂ)

variable {e : Side} {Γ Δ : ℝ≥0 → ℂ} {xa xb : ℝ} {ψ : ℂ → ℂ} {α : ℂ → ℝ} {s₀ t₀ : ℝ≥0}
  {A B : Curve} {w : Word} {a : Stage}

theorem raw_scene (h : Raw e Γ Δ xa xb ψ α s₀ t₀ A B w a) (hΓu : ∀ s > 0, Btw e xa xb (Γ s))
    (hΔu : ∀ t > 0, Btw e xa xb (Δ t)) :
    ∃ ρ, Scene' e Γ Δ xa xb (ψ ∘ markCoord e A) (fun z => α (markCoord e A z) + markArg e A z) s₀ t₀ w a ρ := by
  have hAc : halfChord A := h.clear.1.2
  have hx : xa ≠ xb := fun h1 => by have := h.side; rw [h1, sub_self, mul_zero] at this; exact lt_irrefl _ this
  have hs0 : 0 < s₀ := by
    rcases eq_or_lt_of_le (bot_le : 0 ≤ s₀) with h1 | h1
    · exfalso
      have h2 := h.meet
      rw [← h1, show Γ ⊥ = xa from h.Γ0] at h2
      rcases eq_or_lt_of_le (bot_le : 0 ≤ t₀) with h3 | h3
      · rw [← h3, show Δ ⊥ = xb from h.Δ0] at h2
        exact hx (by exact_mod_cast h2)
      · have := (hΔu t₀ h3).off_a 0 le_rfl
        rw [← h2, mul_zero, add_zero] at this
        exact this rfl
    · exact h1
  have ht0 : 0 < t₀ := by
    rcases eq_or_lt_of_le (bot_le : 0 ≤ t₀) with h3 | h3
    · exfalso
      have h2 := h.meet
      rw [← h3, show Δ ⊥ = xb from h.Δ0] at h2
      have := (hΓu s₀ hs0).off_b 0 le_rfl
      rw [h2, mul_zero, add_zero] at this
      exact this rfl
    · exact h3
  have hd : ∀ s ≥ s₀, ∀ t ≤ t₀, Γ s = Δ t → s = s₀ ∧ t = t₀ := fun s _ t h1 h2 => by
    have h3 := le_antisymm h1 (h.first s t h2).2
    rw [h3, ← h.meet] at h2
    exact ⟨h.Γi h2, h3⟩
  have hf : ∀ s ≤ s₀, ∀ t ≤ t₀, Γ s = Δ t → s = s₀ ∧ t = t₀ := fun s h1 t h2 h3 =>
    ⟨le_antisymm h1 (h.first s t h3).1, le_antisymm h2 (h.first s t h3).2⟩
  have hB := outer_banked' h.outer h.side h.Γ0 h.Δ0 h.Γc.continuousOn h.Δc.continuousOn h.Γi.injOn
    h.Δi.injOn (fun s hs => hΓu s hs.1) (fun t ht => hΔu t ht.1) h.meet hf
  have hV := outer_clock h.outer hB h.Γ0 h.Γc.continuousOn (h.zero.trans h.meet) h.meet
  have hψt : FarTame e ψ α := fun δ hδ => by
    obtain ⟨R, hR⟩ := far_tame h.plate hB h.Γ0 h.Δ0 h.Γc.continuousOn h.Δc.continuousOn (h.small δ hδ)
    exact ⟨R, fun t ht => hR _ (by rw [side_abs]; exact ht.trans_le (le_abs_self t))⟩
  have hme : ∀ x ∈ e.ray, realPt x ∉ A.trace := fun x hx => h.missA x fun h1 => by
    obtain ⟨t, ht, h2, -⟩ := mem_ray hx
    rw [h1] at h2
    exact (mul_ne_zero (side_ne e) ht.ne') h2.symm
  have hW := wedge_pocket' h.plate hB hV hψt h.zero (pocket_map h.clear hme) (finite_bar hAc)
    h.A1 h.A2 h.Γc h.Γi h.Γf (fun s hs1 => (hΓu s (hs0.trans_le hs1)).off_b) h.Δ0 h.Δc.continuousOn h.Δi.injOn
    (fun t ht => (hΔu t ht.1).off_b)
    h.meet hd
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life := fun t => by rw [h.life]; exact le_top
  have hηc := h.reg.cont
  have hηb := reg_bar h.reg h.life
  have hread : ∀ s, ∃ t ≥ t₀, ψ (markCoord e A (a.η s)) = Δ t := fun s =>
    h.B1 _ (mark_trace h.clear h.paste hme (by rw [← h.path]; exact N42_1Fin.mem_path h.reg.gen s) (hηb s))
  have hηf := gen_far h.reg.gen h.life
  obtain ⟨ρ, h1, h2, h3, h4⟩ := clock_of_trace (X := fun t => Δ (t₀ + t))
    (Y := fun s => (ψ ∘ markCoord e A) (a.η s)) (h.Δc.comp (continuous_const.add continuous_id))
    (fun s t hst => add_left_cancel (h.Δi hst)) (h.Δf.comp (tendsto_atTop_mono (fun t => (le_add_of_nonneg_left bot_le : t ≤ t₀ + t)) tendsto_id))
    (hW.plate.cont.comp_continuous hηc hηb)
    (fun s t hst => by
      have h5 := bank_inj hW.bank (hηb s) (hηb t) hst
      exact h.reg.inj (hall s) (hall t) h5)
    (hW.plate.far.comp (tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 hηf,
      tendsto_principal.2 (Eventually.of_forall hηb)⟩))
    (by
      show ψ (markCoord e A (a.η 0)) = Δ (t₀ + 0)
      rw [show a.η 0 = 0 from h.reg.gen.1.1, (pocket_map h.clear hme).zero, h.zero, add_zero, h.meet])
    (fun s => by
      obtain ⟨t, ht, h5⟩ := hread s
      exact ⟨t - t₀, by show _ = Δ (t₀ + (t - t₀)); rw [add_tsub_cancel_of_le ht]; exact h5⟩)
  refine ⟨fun s => t₀ + ρ s, hW, h.Δ0, h.Γc, h.Δc, h.Γi, h.Δi, h.Γf, hΓu, hΔu, hs0, ht0, h.meet, h.first,
    fun s t hst => by simpa using h1 hst, by simp [h2], fun t ht => ?_, h4, h.reg, h.life, h.missa, h.thin⟩
  obtain ⟨s, hs'⟩ := h3 (t - t₀)
  exact ⟨s, by show t₀ + ρ s = t; rw [hs', add_tsub_cancel_of_le ht]⟩

variable {W : ℂ → ℂ} {ρ : ℝ≥0 → ℝ≥0}

theorem Scene'.view₀ (h : Scene' e Γ Δ xa xb W α s₀ t₀ w a ρ) : View e Γ Δ xb W α a.η s₀ t₀ ρ :=
  ⟨h.wedge, ⟨h.reg.cont, h.reg.gen.1.1, reg_bar h.reg h.life, gen_far h.reg.gen h.life, h.mono, h.start,
    h.onto, h.read⟩, h.meet, h.s0, h.t0⟩

theorem Scene'.view (h : Scene' e Γ Δ xa xb W α s₀ t₀ w a ρ) {r : ℝ≥0} (hr : 0 < r) (hn : NewRecord a e.opp r)
    {b : Stage} (hb : Later a r b) :
    ∃ s₁, View e Γ Δ xb (W ∘ zipMap a r) (fun z => α (zipMap a r z) + zipArg a r z) b.η s₁ (ρ r)
      (fun s => ρ (r + s)) := by
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life := fun t => by rw [h.life]; exact le_top
  have hF := landing_map h.reg hr (hall r) hn
  have hd : ∀ s ≥ s₀, ∀ t ≤ t₀, Γ s = Δ t → s = s₀ ∧ t = t₀ := fun s _ t h1 h2 => by
    have h3 := le_antisymm h1 (h.first s t h2).2
    rw [h3, ← h.meet] at h2
    exact ⟨h.Γi h2, h3⟩
  obtain ⟨s₁, h1, h2, h3⟩ := wedge_landing' h.wedge hF h.reg.cont.continuousOn
    (fun τ _ => reg_bar h.reg h.life τ) h.mono h.start h.onto h.read h.Γc h.Γi h.Γf
    (fun s hs => (h.Γu s (h.s0.trans_le hs)).off_b) h.Δ0 h.Δc h.Δi (fun t ht => (h.Δu t ht).off_b) h.meet hd
  have hbl : b.life = ⊤ := by rw [hb.life, h.life]; exact ENNReal.top_sub_coe
  have hlt : t₀ ≤ ρ r := by rw [← h.start]; exact h.mono.monotone bot_le
  refine ⟨s₁, h3, ⟨N2_5.continuous_eta_of_generated hb.gen, hb.gen.1.1, fun s =>
    hb.gen.2.1 s (by rw [hbl]; exact le_top), gen_far hb.gen hbl, fun s t hst => h.mono (by simpa using hst),
    by simp, fun t ht => ?_, fun s => ?_⟩, h2, h.s0.trans_le h1, h.t0.trans_le hlt⟩
  · obtain ⟨u, hu⟩ := h.onto t (hlt.trans ht)
    have h4 : r ≤ u := by rw [← h.mono.le_iff_le, hu]; exact ht
    exact ⟨u - r, by show ρ (r + (u - r)) = t; rw [add_tsub_cancel_of_le h4, hu]⟩
  · show W (zipMap a r (b.η s)) = Δ (ρ (r + s))
    rw [hb.tip h.reg hr (by rw [h.life]; exact ENNReal.coe_lt_top), h.read]

/-- **(a) The plane geometry behind the first contact.** -/
theorem sceneGoal : SceneGoal := by
  intro e Γ Δ xa xb ψ φ s₀ t₀ A B w a hR hΓ hΔ s t hst ⟨r₀, hr₀, hex⟩
  obtain ⟨ρ, h⟩ := raw_scene hR hΓ hΔ
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life := fun t => by rw [h.life]; exact le_top
  have hηb := reg_bar h.reg h.life
  have hf := h.first s t hst
  obtain ⟨T, rfl⟩ := h.onto t hf.2
  obtain ⟨V, hV0, hV⟩ := h.wedge.clock
  have hP : (ψ ∘ markCoord e A) (a.η T) = Γ s := by rw [h.read, hst]
  rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with h1 | h1
  · left
    have h2 : ρ T = t₀ := by rw [← h1]; exact h.start
    rw [h2]
    exact ⟨_, _, _, h.view₀⟩
  right
  -- the visited point is real
  have hreal : ∃ y : ℝ, a.η T = (y : ℂ) := by
    have h2 : rim e Γ Δ s₀ t₀ xb (-(s - s₀)) = Γ s := rim_neg s hf.1
    rw [← V.apply_symm_apply (-((s : ℝ) - s₀)), ← hV, ← hP] at h2
    exact ⟨_, (bank_inj h.wedge.bank (real_mem_Hbar _) (hηb T) h2).symm⟩
  obtain ⟨y, hy⟩ := hreal
  have hn : NewRecord a e.opp T := by
    obtain ⟨s', hs⟩ := N2_8.exists_record h.reg.gen.1 h.reg.fr.1 h.reg.zero h.reg.inj h1 (hall T)
      (by rw [hy, Complex.ofReal_im])
    have h2 : s' ≠ e := fun h3 => h.miss T _ (h3 ▸ hs.2.1) (by rw [hy, Complex.ofReal_re])
    have h3 : s' = e.opp := by cases s' <;> cases e <;> simp_all [Side.opp]
    rwa [h3] at hs
  -- the excursion of the line is an excursion of the strand
  obtain ⟨u, hu, huv⟩ : ∃ u < T, ∀ v ∈ Ioo u T, (a.η v).im ≠ 0 := by
    obtain ⟨u, hu, hu'⟩ : ∃ u < T, ∀ v > u, r₀ < ρ v := by
      rcases lt_or_ge r₀ t₀ with h2 | h2
      · exact ⟨0, h1, fun v _ => h2.trans_le (by rw [← h.start]; exact h.mono.monotone bot_le)⟩
      · obtain ⟨u, rfl⟩ := h.onto r₀ h2
        exact ⟨u, h.mono.lt_iff_lt.1 hr₀, fun v hv => h.mono hv⟩
    refine ⟨u, hu, fun v hv h2 => hex (ρ v) ⟨hu' v hv.1, h.mono hv.2⟩ ?_⟩
    have h3 : a.η v = ((a.η v).re : ℂ) :=
      Complex.ext (Complex.ofReal_re _).symm (h2.trans (Complex.ofReal_im _).symm)
    have h4 : ∃ z ≥ (0 : ℝ), (a.η v).re = e.sign * -z := by
      rcases neg_or_pos e (a.η v).re with h5 | ⟨z, hz, h5⟩ | ⟨z, hz, h5⟩
      · exact ⟨0, le_rfl, by rw [h5]; ring⟩
      · refine absurd h3 (h.miss v _ ?_)
        rw [h5]
        cases e <;> simp [Side.ray, Side.sign] <;> exact hz
      · exact ⟨z, hz.le, by rw [h5]; ring⟩
    obtain ⟨z, hz, h5⟩ := h4
    have h6 : V (-z) ≤ 0 := by rw [← hV0]; exact V.monotone (neg_nonpos.2 hz)
    rw [← h.read v, h3, h5, hV, rim_le h6]
    exact ⟨_, rfl⟩
  obtain ⟨q, hq, hq'⟩ := lands_index hn hu huv
  refine ⟨q, hq', fun b hb => ?_⟩
  rw [hq] at hb ⊢
  obtain ⟨s₁, hv⟩ := h.view h1 hn hb
  exact ⟨_, s₁, _, hv⟩

end IGBlueprint.Lib.N28_2P2
