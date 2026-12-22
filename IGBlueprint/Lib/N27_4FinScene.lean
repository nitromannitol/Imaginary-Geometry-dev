import IGBlueprint.Lib.N27_4FinNear
import IGBlueprint.Lib.N27_4FinFirst

/-!
# Node 27.4: the pathwise picture behind the first contact

`Raw` lists what the probabilistic input gives for one realisation. `Raw.scene` turns it into the
first wedge together with the clock of the second line. `Scene.view` gives the wedge and the
restarted strand at every landing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N42_1Fin
open QuantumZipper (Hbar)

structure Raw (e : Side) (Γ Δ : ℝ≥0 → ℂ) (xa xb : ℝ) (ψ : ℂ → ℂ) (α : ℂ → ℝ) (s₀ t₀ : ℝ≥0)
    (A B : Curve) (w : Word) (a : Stage) : Prop where
  side : 0 < e.sign * (xb - xa)
  Γ0 : Γ 0 = xa
  Δ0 : Δ 0 = xb
  Γc : Continuous Γ
  Δc : Continuous Δ
  Γi : Function.Injective Γ
  Δi : Function.Injective Δ
  Γf : Tendsto (fun t => ‖Γ t‖) atTop atTop
  Δf : Tendsto (fun t => ‖Δ t‖) atTop atTop
  outer : Outer ψ (Γ '' Icc 0 s₀ ∪ Δ '' Icc 0 t₀)
  plate : Plate ψ α
  small : ∀ δ > 0, ∃ R : ℝ, ∀ z ∈ QuantumZipper.H, R < ‖z‖ → |α z| < δ
  zero : ψ 0 = Γ s₀
  meet : Γ s₀ = Δ t₀
  first : ∀ s t, Γ s = Δ t → s₀ ≤ s ∧ t₀ ≤ t
  A1 : ∀ z ∈ A.finiteTrace, ∃ s ≥ s₀, ψ z = Γ s
  A2 : ∀ s ≥ s₀, ∃ z ∈ A.finiteTrace, ψ z = Γ s
  B1 : ∀ z ∈ B.finiteTrace, ∃ t ≥ t₀, ψ z = Δ t
  B2 : ∀ t ≥ t₀, ∃ z ∈ B.finiteTrace, ψ z = Δ t
  clear : A ∈ Clear e
  missA : ∀ x : ℝ, x ≠ 0 → realPt x ∉ A.trace
  missB : ∀ x : ℝ, x ≠ 0 → realPt x ∉ B.trace
  paste : Pasted A B e
  reg : Reg w a
  life : a.life = ⊤
  path : a.path = markPath e (A, B)
  missa : ∀ t, ∀ x ∈ e.ray, a.η t ≠ (x : ℂ)
  thin : ∀ t : ℝ≥0, 0 < t → ∀ x : ℚ, a.η t ≠ ((x : ℝ) : ℂ)

structure Scene (e : Side) (Γ Δ : ℝ≥0 → ℂ) (xb : ℝ) (W : ℂ → ℂ) (α : ℂ → ℝ) (s₀ t₀ : ℝ≥0)
    (w : Word) (a : Stage) (ρ : ℝ≥0 → ℝ≥0) : Prop where
  wedge : Wedge e Γ Δ xb W α s₀ t₀
  Δ0 : Δ 0 = xb
  Γc : Continuous Γ
  Δc : Continuous Δ
  Γi : Function.Injective Γ
  Δi : Function.Injective Δ
  Γf : Tendsto (fun t => ‖Γ t‖) atTop atTop
  Γu : ∀ s > 0, 0 < (Γ s).im
  Δu : ∀ t > 0, 0 < (Δ t).im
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

theorem finite_bar {c : Curve} (hc : halfChord c) : c.finiteTrace ⊆ Hbar := fun _ hz =>
  N1_1.mem_closure_half (hc.2.2 hz)

theorem reg_bar (h : Reg w a) (hl : a.life = ⊤) (s : ℝ≥0) : a.η s ∈ Hbar :=
  h.gen.2.1 s (by rw [hl]; exact le_top)

theorem Raw.scene (h : Raw e Γ Δ xa xb ψ α s₀ t₀ A B w a) (hs : ∀ s ∈ Ioc 0 s₀, 0 < (Γ s).im)
    (ht : ∀ t ∈ Ioc 0 t₀, 0 < (Δ t).im) :
    ∃ ρ, Scene e Γ Δ xb (ψ ∘ markCoord e A) (fun z => α (markCoord e A z) + markArg e A z) s₀ t₀ w a ρ := by
  have hAc : halfChord A := h.clear.1.2
  have hBc : halfChord B := h.paste.1
  have hx : xa ≠ xb := fun h1 => by have := h.side; rw [h1, sub_self, mul_zero] at this; exact lt_irrefl _ this
  have hreal : ∀ {c : Curve}, halfChord c → (∀ x : ℝ, x ≠ 0 → realPt x ∉ c.trace) →
      ∀ z ∈ c.finiteTrace, z ≠ 0 → z ∈ QuantumZipper.H := by
    intro c hc hm z hz hz0
    refine lt_of_le_of_ne (show (0 : ℝ) ≤ z.im from finite_bar hc hz) fun h1 => ?_
    have h2 : z = (z.re : ℂ) := Complex.ext (Complex.ofReal_re _).symm (h1.symm.trans (Complex.ofReal_im _).symm)
    refine hm z.re (fun h3 => hz0 (by rw [h2, h3, Complex.ofReal_zero])) ?_
    show pt ((z.re : ℝ) : ℂ) ∈ c.trace
    rw [← h2]; exact hz
  have hs0 : 0 < s₀ := by
    rcases eq_or_lt_of_le (bot_le : 0 ≤ s₀) with h1 | h1
    · exfalso
      have h2 := h.meet
      rw [← h1, show Γ ⊥ = xa from h.Γ0] at h2
      rcases eq_or_lt_of_le (bot_le : 0 ≤ t₀) with h3 | h3
      · rw [← h3, show Δ ⊥ = xb from h.Δ0] at h2
        exact hx (by exact_mod_cast h2)
      · have := ht t₀ ⟨h3, le_rfl⟩
        rw [← h2, Complex.ofReal_im] at this
        exact lt_irrefl _ this
    · exact h1
  have ht0 : 0 < t₀ := by
    rcases eq_or_lt_of_le (bot_le : 0 ≤ t₀) with h3 | h3
    · exfalso
      have h2 := h.meet
      rw [← h3, show Δ ⊥ = xb from h.Δ0] at h2
      have := hs s₀ ⟨hs0, le_rfl⟩
      rw [h2, Complex.ofReal_im] at this
      exact lt_irrefl _ this
    · exact h3
  have hΓu : ∀ s > 0, 0 < (Γ s).im := by
    intro s hs1
    rcases le_or_gt s s₀ with h1 | h1
    · exact hs s ⟨hs1, h1⟩
    · obtain ⟨z, hz, h2⟩ := h.A2 s h1.le
      rw [← h2]
      refine h.plate.up (hreal hAc h.missA z hz fun h3 => ?_)
      rw [h3, h.zero] at h2
      exact h1.ne (h.Γi h2)
  have hΔu : ∀ t > 0, 0 < (Δ t).im := by
    intro t ht1
    rcases le_or_gt t t₀ with h1 | h1
    · exact ht t ⟨ht1, h1⟩
    · obtain ⟨z, hz, h2⟩ := h.B2 t h1.le
      rw [← h2]
      refine h.plate.up (hreal hBc h.missB z hz fun h3 => ?_)
      rw [h3, h.zero, h.meet] at h2
      exact h1.ne (h.Δi h2)
  have hd : ∀ s ≥ s₀, ∀ t ≤ t₀, Γ s = Δ t → s = s₀ ∧ t = t₀ := fun s _ t h1 h2 => by
    have h3 := le_antisymm h1 (h.first s t h2).2
    rw [h3, ← h.meet] at h2
    exact ⟨h.Γi h2, h3⟩
  have hf : ∀ s ≤ s₀, ∀ t ≤ t₀, Γ s = Δ t → s = s₀ ∧ t = t₀ := fun s h1 t h2 h3 =>
    ⟨le_antisymm h1 (h.first s t h3).1, le_antisymm h2 (h.first s t h3).2⟩
  have hB := outer_banked h.outer h.side h.Γ0 h.Δ0 h.Γc.continuousOn h.Δc.continuousOn h.Γi.injOn
    h.Δi.injOn hs ht h.meet hf
  have hV := outer_clock h.outer hB h.Γ0 h.Γc.continuousOn (h.zero.trans h.meet) h.meet
  have hψt : FarTame e ψ α := fun δ hδ => by
    obtain ⟨R, hR⟩ := far_tame h.plate hB h.Γ0 h.Δ0 h.Γc.continuousOn h.Δc.continuousOn (h.small δ hδ)
    exact ⟨R, fun t ht => hR _ (by rw [side_abs]; exact ht.trans_le (le_abs_self t))⟩
  have hme : ∀ x ∈ e.ray, realPt x ∉ A.trace := fun x hx => h.missA x fun h1 => by
    obtain ⟨t, ht, h2, -⟩ := mem_ray hx
    rw [h1] at h2
    exact (mul_ne_zero (side_ne e) ht.ne') h2.symm
  have hW := wedge_pocket h.plate hB hV hψt h.zero (pocket_map h.clear hme) (finite_bar hAc)
    h.A1 h.A2 h.Γc h.Γi h.Γf (fun s hs1 => hΓu s (hs0.trans_le hs1)) h.Δ0 h.Δc.continuousOn h.Δi.injOn ht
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

/-- The wedge at one time together with the strand that runs from its corner. -/
structure View (e : Side) (Γ Δ : ℝ≥0 → ℂ) (xb : ℝ) (W : ℂ → ℂ) (α : ℂ → ℝ) (q : ℝ≥0 → ℂ)
    (s₁ t₁ : ℝ≥0) (κ : ℝ≥0 → ℝ≥0) : Prop where
  wedge : Wedge e Γ Δ xb W α s₁ t₁
  fut : Fut W Δ t₁ q κ
  meet : Γ s₁ = Δ t₁
  s1 : 0 < s₁
  t1 : 0 < t₁

variable {W : ℂ → ℂ} {ρ : ℝ≥0 → ℝ≥0}

theorem Scene.view₀ (h : Scene e Γ Δ xb W α s₀ t₀ w a ρ) : View e Γ Δ xb W α a.η s₀ t₀ ρ :=
  ⟨h.wedge, ⟨h.reg.cont, h.reg.gen.1.1, reg_bar h.reg h.life, gen_far h.reg.gen h.life, h.mono, h.start,
    h.onto, h.read⟩, h.meet, h.s0, h.t0⟩

theorem Scene.view (h : Scene e Γ Δ xb W α s₀ t₀ w a ρ) {r : ℝ≥0} (hr : 0 < r) (hn : NewRecord a e.opp r)
    {b : Stage} (hb : Later a r b) :
    ∃ s₁, View e Γ Δ xb (W ∘ zipMap a r) (fun z => α (zipMap a r z) + zipArg a r z) b.η s₁ (ρ r)
      (fun s => ρ (r + s)) := by
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life := fun t => by rw [h.life]; exact le_top
  have hF := landing_map h.reg hr (hall r) hn
  have hd : ∀ s ≥ s₀, ∀ t ≤ t₀, Γ s = Δ t → s = s₀ ∧ t = t₀ := fun s _ t h1 h2 => by
    have h3 := le_antisymm h1 (h.first s t h2).2
    rw [h3, ← h.meet] at h2
    exact ⟨h.Γi h2, h3⟩
  obtain ⟨s₁, h1, h2, h3⟩ := wedge_landing h.wedge hF h.reg.cont.continuousOn
    (fun τ _ => reg_bar h.reg h.life τ) h.mono h.start h.onto h.read h.Γc h.Γi h.Γf
    (fun s hs => h.Γu s (h.s0.trans_le hs)) h.Δ0 h.Δc h.Δi h.Δu h.meet hd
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

end IGBlueprint.Lib.N27_4Fin
