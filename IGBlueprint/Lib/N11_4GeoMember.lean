import IGBlueprint.Lib.N11_4GeoArcs
import IGBlueprint.Lib.N10_9MsFin

/-!
# 11.4, "Labels": the central arc of a chord which runs along a model

The central arc of a simple chord `d` runs from a time on `v` to the first later time at which a
level is reached.  This file writes it as a part of the chord, finds it inside the model of the
chord, and gives the two conditions which keep it in its window: it stays between its levels, and
it leaves its box straight on.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Me
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_4Md (turn_turn turn_cont turn_inj box box_openEmbedding)
open IGBlueprint.Lib.N11_4Ar (run_ofFun_inj noReturn_ofFun)
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

theorem seg_mem {α β x : ℝ} (hα : α ∈ I) (hβ : β ∈ I) (h : α ≤ β) (hx : x ∈ I) :
    α + (β - α) * x ∈ Icc α β ∧ α + (β - α) * x ∈ I := by
  have h1 : α ≤ α + (β - α) * x := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h) hx.1)
  have h2 : α + (β - α) * x ≤ β := by
    have := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 h)
    linarith
  exact ⟨⟨h1, h2⟩, hα.1.trans h1, h2.trans hβ.2⟩

/-- A part of a simple curve, on the clock of the curve. -/
theorem run_part {d : Curve} (hd : d.Simple) {α β : ℝ} (hα : α ∈ I) (hβ : β ∈ I) (h : α < β) :
    ∃ θ : ℝ → ℝ, StrictMonoOn θ I ∧ MapsTo θ I I ∧ SurjOn θ I I ∧
      ∀ x ∈ I, (d.part α β).run x = d.run (α + (β - α) * θ x) := by
  have hc : ContinuousOn (fun x => d.run (α + (β - α) * x)) I :=
    (N11_3Fin.run_cont d).comp (by fun_prop) fun x hx => (seg_mem hα hβ h.le hx).2
  have hi : InjOn (fun x => d.run (α + (β - α) * x)) I := fun x hx y hy e => by
    have := hd (seg_mem hα hβ h.le hx).2 (seg_mem hα hβ h.le hy).2 e
    exact mul_left_cancel₀ (sub_pos.2 h).ne' (add_left_cancel this)
  obtain ⟨θ, m, -, mI, -, -, s, r⟩ := run_ofFun_inj hc hi
  exact ⟨θ, m, mI, s, r⟩

theorem mem_trace_part {d : Curve} (hd : d.Simple) {α β : ℝ} (hα : α ∈ I) (hβ : β ∈ I) (h : α < β)
    {q : Sph} : q ∈ (d.part α β).trace ↔ ∃ s ∈ Icc α β, d.run s = q := by
  rw [N15_1.trace_part d hα.1 h.le hβ.2]
  rfl

/-- A part of `d` between two times of the model of a longer part is a part of that model. -/
theorem part_of_model {d : Curve} (hd : d.Simple) (e : End) {a b α β : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) (h1 : a ≤ α) (h2 : α < β) (h3 : β ≤ b) :
    ∃ α' ∈ I, ∃ β' ∈ I, α' < β' ∧
      d.part α β =
        ((Curve.ofFun fun x => e.turn (d.run (a + (b - a) * x))).part α' β').map e.turn := by
  have hab : a < b := h1.trans_lt (h2.trans_le h3)
  have hba : 0 < b - a := sub_pos.2 hab
  have haI : a ∈ I := ⟨ha, hab.le.trans hb⟩
  have hbI : b ∈ I := ⟨ha.trans hab.le, hb⟩
  have hGc : ContinuousOn (fun x => e.turn (d.run (a + (b - a) * x))) I :=
    (turn_cont e).comp_continuousOn
      ((N11_3Fin.run_cont d).comp (by fun_prop) fun x hx => (seg_mem haI hbI hab.le hx).2)
  have hGi : InjOn (fun x => e.turn (d.run (a + (b - a) * x))) I := fun x hx y hy h => by
    have := hd (seg_mem haI hbI hab.le hx).2 (seg_mem haI hbI hab.le hy).2 (turn_inj e h)
    exact mul_left_cancel₀ hba.ne' (add_left_cancel this)
  obtain ⟨θ, θm, θc, θI, -, -, θs, θr⟩ := run_ofFun_inj hGc hGi
  set m := Curve.ofFun fun x => e.turn (d.run (a + (b - a) * x)) with hm
  have hin : ∀ γ : ℝ, a ≤ γ → γ ≤ b → (γ - a) / (b - a) ∈ I := fun γ g1 g2 =>
    ⟨div_nonneg (sub_nonneg.2 g1) hba.le, (div_le_one hba).2 (by linarith)⟩
  obtain ⟨α', hα', eα⟩ := θs (hin α h1 (h2.le.trans h3))
  obtain ⟨β', hβ', eβ⟩ := θs (hin β (h1.trans h2.le) h3)
  have hαβ : α' < β' := by
    refine (θm.lt_iff_lt hα' hβ').1 ?_
    rw [eα, eβ]
    exact div_lt_div_of_pos_right (by linarith) hba
  refine ⟨α', hα', β', hβ', hαβ, ?_⟩
  have hseg : ∀ x ∈ I, α' + (β' - α') * x ∈ I := fun x hx => (seg_mem hα' hβ' hαβ.le hx).2
  have hmc : ContinuousOn (fun x => m.run (α' + (β' - α') * x)) I :=
    (N11_3Fin.run_cont m).comp (by fun_prop) hseg
  have e1 : (m.part α' β').map e.turn
      = Curve.ofFun (fun x => e.turn (m.run (α' + (β' - α') * x))) :=
    N11_1FinFin.map_path hmc (turn_cont e).continuousOn
  have hαβ0 : 0 < β - α := sub_pos.2 h2
  set ρ : ℝ → ℝ := fun x => (a + (b - a) * θ (α' + (β' - α') * x) - α) / (β - α) with hρ
  have hρm : MonotoneOn ρ I := by
    intro x hx y hy hxy
    refine div_le_div_of_nonneg_right (sub_le_sub_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (θm.monotoneOn (hseg x hx) (hseg y hy) ?_) hba.le)) α) hαβ0.le
    have := mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hαβ.le)
    linarith
  have hρ0 : ρ 0 = 0 := by
    change (a + (b - a) * θ (α' + (β' - α') * 0) - α) / (β - α) = 0
    rw [mul_zero, add_zero, eα, mul_div_cancel₀ _ hba.ne', add_sub_cancel, sub_self, zero_div]
  have hρ1 : ρ 1 = 1 := by
    change (a + (b - a) * θ (α' + (β' - α') * 1) - α) / (β - α) = 1
    rw [mul_one, add_sub_cancel, eβ, mul_div_cancel₀ _ hba.ne', add_sub_cancel]
    exact div_self hαβ0.ne'
  have hρI : MapsTo ρ I I := fun x hx =>
    ⟨hρ0.symm.le.trans (hρm N11_3Fin.I0 hx hx.1), (hρm hx N11_3Fin.I1 hx.2).trans hρ1.le⟩
  have hρc : ContinuousOn ρ I :=
    ((continuousOn_const.add (continuousOn_const.mul
      (θc.comp (by fun_prop) hseg))).sub continuousOn_const).div_const _
  have hdc : ContinuousOn (fun x => d.run (α + (β - α) * x)) I :=
    (N11_3Fin.run_cont d).comp (by fun_prop) fun x hx =>
      (seg_mem ⟨ha.trans h1, h2.le.trans (h3.trans hb)⟩ ⟨ha.trans (h1.trans h2.le), h3.trans hb⟩
        h2.le hx).2
  rw [e1]
  refine ((N5_2.ofFun_comp hdc hρI hρc hρm hρ0 hρ1).symm.trans
    (N5_2.ofFun_congr fun x hx => ?_))
  change d.run (α + (β - α) * ρ x) = e.turn (m.run (α' + (β' - α') * x))
  rw [θr _ (hseg x hx), turn_turn]
  congr 1
  change α + (β - α) * ((a + (b - a) * θ (α' + (β' - α') * x) - α) / (β - α)) = _
  rw [mul_div_cancel₀ _ hαβ0.ne']
  ring

/-- A part of the turned chord, turned back, is a part of the chord. -/
theorem arc_of_model {d : Curve} (hd : d.Simple) (e : End) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a < b) :
    ∃ α ∈ I, ∃ β ∈ I, α < β ∧ ((d.map e.turn).part a b).map e.turn = d.part α β ∧
      (d.map e.turn).run a = e.turn (d.run α) ∧ (d.map e.turn).run b = e.turn (d.run β) := by
  have hc : ContinuousOn (e.turn ∘ d.run) I :=
    (turn_cont e).comp_continuousOn (N11_3Fin.run_cont d)
  have hi : InjOn (e.turn ∘ d.run) I := fun x hx y hy h => hd hx hy (turn_inj e h)
  obtain ⟨θ, θm, θc, θI, -, -, -, θr⟩ := run_ofFun_inj hc hi
  change ∃ α ∈ I, ∃ β ∈ I, α < β ∧ ((Curve.ofFun (e.turn ∘ d.run)).part a b).map e.turn = d.part α β ∧
      (Curve.ofFun (e.turn ∘ d.run)).run a = e.turn (d.run α) ∧
      (Curve.ofFun (e.turn ∘ d.run)).run b = e.turn (d.run β)
  set m := Curve.ofFun (e.turn ∘ d.run) with hm
  have hαβ : θ a < θ b := θm ha hb hab
  refine ⟨θ a, θI ha, θ b, θI hb, hαβ, ?_, θr a ha, θr b hb⟩
  have hseg : ∀ x ∈ I, a + (b - a) * x ∈ I := fun x hx => (seg_mem ha hb hab.le hx).2
  have hmc : ContinuousOn (fun x => m.run (a + (b - a) * x)) I :=
    (N11_3Fin.run_cont m).comp (by fun_prop) hseg
  have e1 : (m.part a b).map e.turn = Curve.ofFun (fun x => e.turn (m.run (a + (b - a) * x))) :=
    N11_1FinFin.map_path hmc (turn_cont e).continuousOn
  have h0 : 0 < θ b - θ a := sub_pos.2 hαβ
  set ρ : ℝ → ℝ := fun x => (θ (a + (b - a) * x) - θ a) / (θ b - θ a) with hρ
  have hρm : MonotoneOn ρ I := by
    intro x hx y hy hxy
    refine div_le_div_of_nonneg_right (sub_le_sub_right
      (θm.monotoneOn (hseg x hx) (hseg y hy) ?_) _) h0.le
    have := mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hab.le)
    linarith
  have hρ0 : ρ 0 = 0 := by
    change (θ (a + (b - a) * 0) - θ a) / (θ b - θ a) = 0
    rw [mul_zero, add_zero, sub_self, zero_div]
  have hρ1 : ρ 1 = 1 := by
    change (θ (a + (b - a) * 1) - θ a) / (θ b - θ a) = 1
    rw [mul_one, add_sub_cancel]
    exact div_self h0.ne'
  have hρI : MapsTo ρ I I := fun x hx =>
    ⟨hρ0.symm.le.trans (hρm N11_3Fin.I0 hx hx.1), (hρm hx N11_3Fin.I1 hx.2).trans hρ1.le⟩
  have hρc : ContinuousOn ρ I :=
    ((θc.comp (by fun_prop) hseg).sub continuousOn_const).div_const _
  have hdc : ContinuousOn (fun x => d.run (θ a + (θ b - θ a) * x)) I :=
    (N11_3Fin.run_cont d).comp (by fun_prop) fun x hx =>
      (seg_mem (θI ha) (θI hb) hαβ.le hx).2
  rw [e1]
  refine (N5_2.ofFun_congr fun x hx => ?_).trans (N5_2.ofFun_comp hdc hρI hρc hρm hρ0 hρ1)
  change e.turn (m.run (a + (b - a) * x)) = d.run (θ a + (θ b - θ a) * ρ x)
  rw [θr _ (hseg x hx)]
  change e.turn (e.turn (d.run (θ (a + (b - a) * x)))) = _
  rw [turn_turn]
  congr 1
  change θ (a + (b - a) * x) = θ a + (θ b - θ a) * ((θ (a + (b - a) * x) - θ a) / (θ b - θ a))
  rw [mul_div_cancel₀ _ h0.ne']
  ring

/-- The part of `d` after the time `α`, up to the first time it reaches the level `h`. -/
theorem through_near (d : Curve) (e : End) {α h : ℝ} (hα : α ∈ I) (hα1 : α < 1)
    (h0 : low h (e.turn (d.run α))) (h1 : ¬ low h (e.turn (d.run 1))) :
    ∃ β ∈ I, α < β ∧ (d.part α 1).through (e.near (-h))ᶜ = d.part α β ∧
      (∀ s ∈ Ico α β, low h (e.turn (d.run s))) ∧ ¬ low h (e.turn (d.run β)) := by
  have hmem : ∀ q, q ∈ (e.near (-h))ᶜ ↔ ¬ low h (e.turn q) := fun q => by
    change ¬ low (- -h) (e.turn q) ↔ _
    rw [neg_neg]
  have hseg : ∀ x ∈ I, α + (1 - α) * x ∈ I := fun x hx =>
    (seg_mem hα N11_3Fin.I1 hα1.le hx).2
  have hF : ContinuousOn (fun x => d.run (α + (1 - α) * x)) I :=
    (N11_3Fin.run_cont d).comp (by fun_prop) hseg
  obtain ⟨τ, hτ, hb, hat, hth⟩ :=
    N11_1FinFin.through_spec hF (N10_9Fin.isOpen_near e (-h)).isClosed_compl
  have hα' : 0 < 1 - α := sub_pos.2 hα1
  set β := α + (1 - α) * τ with hβ
  have hβI : β ∈ I := hseg τ hτ
  have hτ0 : 0 < τ := by
    refine hτ.1.lt_of_ne fun h' => ?_
    have := hat (h' ▸ zero_lt_one)
    rw [hmem, hβ, ← h', mul_zero, add_zero] at this
    exact this h0
  have hend : ¬ low h (e.turn (d.run β)) := by
    rcases hτ.2.lt_or_eq with h' | h'
    · have := hat h'
      rwa [hmem] at this
    · have e1 : β = 1 := by rw [hβ, h']; ring
      rwa [e1]
  have hαβ : α < β := lt_add_of_pos_right α (mul_pos hα' hτ0)
  refine ⟨β, hβI, hαβ, ?_, fun s hs => ?_, hend⟩
  · change (Curve.ofFun fun x => d.run (α + (1 - α) * x)).through (e.near (-h))ᶜ = _
    rw [hth]
    refine N5_2.ofFun_congr fun x _ => ?_
    change d.run (α + (1 - α) * (τ * x)) = d.run (α + (β - α) * x)
    congr 1
    rw [hβ]
    ring
  · have hx : (s - α) / (1 - α) ∈ I :=
      ⟨div_nonneg (sub_nonneg.2 hs.1) hα'.le, (div_le_one hα').2 (by linarith [hs.2, hβI.2])⟩
    have hxτ : (s - α) / (1 - α) < τ := by
      rw [div_lt_iff₀ hα']
      have := hs.2
      rw [hβ] at this
      linarith
    have := hb _ hx hxτ
    rw [hmem, not_not, mul_div_cancel₀ _ hα'.ne', add_sub_cancel] at this
    exact this

theorem high_of_not_low {p : Sph} {h h' : ℝ} (hl : ¬ low h p) (hh : h' < h) : high h' p := by
  by_cases hp : p = pole
  · exact Or.inl hp
  have h0 : p ≠ pt 0 := fun h0 => hl (Or.inl h0)
  exact Or.inr ⟨h0, hh.trans_le (not_lt.1 fun k => hl (Or.inr ⟨hp, k⟩))⟩

/-- A central arc stays in its window. -/
theorem staged {d : Curve} (hd : d.Simple) (e : End) {α β L : ℝ} (hα : α ∈ I) (hβ : β ∈ I)
    (hαβ : α < β) (hL : 0 < L) (h4 : noReturn (-(4 * L)) (L / 10) (d.map e.turn))
    (h7 : noReturn (7 * L) (L / 10) (d.map e.turn))
    (hstart : high (-(39 / 10 * L)) (e.turn (d.run α))) :
    Disjoint (d.part α β).trace (closure (e.near (5 * L))) ∧
      ∀ u ∈ I, ∀ v ∈ I, u ≤ v → (d.part α β).run u ∉ e.near (-(8 * L)) →
        (d.part α β).run v ∉ e.near (-(6 * L)) := by
  have hc : ContinuousOn (e.turn ∘ d.run) I :=
    (turn_cont e).comp_continuousOn (N11_3Fin.run_cont d)
  have hmap : d.map e.turn = Curve.ofFun (e.turn ∘ d.run) := rfl
  have hd0 : (0 : ℝ) ≤ L / 10 := by positivity
  rw [hmap, noReturn_ofFun hc hd0] at h4 h7
  have hIcc : ∀ s ∈ Icc α β, s ∈ I := fun s hs => ⟨hα.1.trans hs.1, hs.2.trans hβ.2⟩
  have low5 : ∀ s ∈ Icc α β, high (-(5 * L)) (e.turn (d.run s)) := by
    intro s hs
    have := h4 α hα s (hIcc s hs) hs.1 (by
      change high (-(4 * L) + L / 10) (e.turn (d.run α))
      rwa [show -(4 * L) + L / 10 = -(39 / 10 * L) by ring])
    exact high_of_not_low this (by linarith)
  refine ⟨?_, fun u hu v hv huv hn => ?_⟩
  · have hcl : closure (e.near (5 * L)) ⊆ {q | ¬ high (-(5 * L)) (e.turn q)} := by
      refine closure_minimal (fun q hq hh => ?_)
        ((N14_1.isOpen_high _).preimage (turn_cont e)).isClosed_compl
      exact N11_4Ar.not_low_high (a := -(5 * L)) (d := 0) le_rfl (by rwa [add_zero])
        (by rw [sub_zero]; exact hq)
    refine Set.disjoint_left.2 fun q hq hq' => ?_
    obtain ⟨s, hs, rfl⟩ := (mem_trace_part hd hα hβ hαβ).1 hq
    exact hcl hq' (low5 s hs)
  · obtain ⟨θ, θm, θI, -, θr⟩ := run_part hd hα hβ hαβ
    have m8 : (d.part α β).run u ∈ e.near (-(8 * L)) ↔
        low (8 * L) (e.turn ((d.part α β).run u)) := by
      change low (- -(8 * L)) _ ↔ _
      rw [neg_neg]
    have m6 : (d.part α β).run v ∈ e.near (-(6 * L)) ↔
        low (6 * L) (e.turn ((d.part α β).run v)) := by
      change low (- -(6 * L)) _ ↔ _
      rw [neg_neg]
    rw [m8, θr u hu] at hn
    rw [m6, θr v hv]
    intro hl
    have hu' := (seg_mem hα hβ hαβ.le (θI hu)).2
    have hv' := (seg_mem hα hβ hαβ.le (θI hv)).2
    have huv' : α + (β - α) * θ u ≤ α + (β - α) * θ v := by
      have := mul_le_mul_of_nonneg_left (θm.monotoneOn hu hv huv) (sub_nonneg.2 hαβ.le)
      linarith
    have := h7 _ hu' _ hv' huv' (high_of_not_low hn (by linarith))
    exact this (N11_4Md.low_mono (by linarith) hl)

/-- A central arc leaves its box straight on.  `τ` is the clock of the chart on the chord. -/
theorem straight {d : Curve} (hd : d.Simple) (e : End) (H : ℂ ≃ₜ ℂ) {τ : ℝ → ℝ} {α β x0 L : ℝ}
    (hτm : StrictMonoOn τ (Icc (-9) 9)) (hτc : ContinuousOn τ (Icc (-9) 9))
    (hτI : MapsTo τ (Icc (-9) 9) I)
    (hon : ∀ x ∈ Icc (-9 : ℝ) 9, ∃ ζ, d.run (τ x) = (box e H).F ζ ∧ ‖ζ - x‖ < 1 / 10)
    (honly : ∀ t ∈ I, ∀ ζ ∈ closedBall (0 : ℂ) 8, d.run t = (box e H).F ζ →
      ∃ x ∈ Icc (-9 : ℝ) 9, t = τ x ∧ ‖ζ - x‖ < 1 / 10)
    (hx0 : x0 ∈ Icc (-(1 / 10) : ℝ) (1 / 10)) (hα : α = τ x0) (hβ : β ∈ I) (hαβ : α < β)
    (hL : 0 < L)
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0)
    (hend : ¬ low (20 * L) (e.turn (d.run β))) :
    (∃ u ∈ I, (d.part α β).run u ∈ (box e H).line 4 ∧
      ∀ v ∈ Icc 0 u, (d.part α β).run v ∈ (box e H).F '' {z ∈ EndBox.frame | |z.im| < 1}) ∧
    ∀ u ∈ I, ∀ v ∈ I, u ≤ v → (d.part α β).run u ∈ (box e H).line (9 / 4) →
      (d.part α β).run v ∉ (box e H).F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2} := by
  have h9 : ∀ x : ℝ, -(1 / 10) ≤ x → x ≤ 6 → x ∈ Icc (-9 : ℝ) 9 := fun x h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hx09 : x0 ∈ Icc (-9 : ℝ) 9 := h9 _ hx0.1 (by linarith [hx0.2])
  have hαI : α ∈ I := hα ▸ hτI hx09
  have hinj : Function.Injective (box e H).F := (box_openEmbedding e H).injective
  have hre : ∀ (ζ : ℂ) (x : ℝ), ‖ζ - x‖ < 1 / 10 → |ζ.re - x| < 1 / 10 ∧ |ζ.im| < 1 / 10 := by
    intro ζ x h
    have h1 := Complex.abs_re_le_norm (ζ - x)
    have h2 := Complex.abs_im_le_norm (ζ - x)
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      sub_zero] at h1 h2
    exact ⟨h1.trans_lt h, h2.trans_lt h⟩
  have h8 : ∀ (ζ : ℂ), |ζ.re| ≤ 4 → |ζ.im| ≤ 4 → ζ ∈ closedBall (0 : ℂ) 8 := by
    intro ζ h1 h2
    rw [mem_closedBall_zero_iff]
    have := Complex.norm_le_abs_re_add_abs_im ζ
    linarith
  set g : ℝ → ℂ := fun x => Function.invFun (box e H).F (d.run (τ x)) with hg
  have hFg : ∀ x ∈ Icc (-9 : ℝ) 9, (box e H).F (g x) = d.run (τ x) ∧ ‖g x - x‖ < 1 / 10 := by
    intro x hx
    obtain ⟨ζ, h1, h2⟩ := hon x hx
    have e1 : g x = ζ := by
      change Function.invFun (box e H).F (d.run (τ x)) = ζ
      rw [h1]
      exact Function.leftInverse_invFun hinj ζ
    rw [e1]
    exact ⟨h1.symm, h2⟩
  have hgc : ContinuousOn g (Icc (-9) 9) := by
    refine (box_openEmbedding e H).isInducing.continuousOn_iff.2 ?_
    exact ((N11_3Fin.run_cont d).comp hτc hτI).congr fun x hx => (hFg x hx).1
  -- a time between `α` and `τ y` is a time of the chart
  have hbetween : ∀ y ∈ Icc (-9 : ℝ) 9, ∀ t, α ≤ t → t ≤ τ y → ∃ x ∈ Icc x0 y, τ x = t := by
    intro y hy t h1 h2
    have hxy : x0 ≤ y := (hτm.le_iff_le hx09 hy).1 (hα ▸ h1.trans h2)
    have hsub : Icc x0 y ⊆ Icc (-9 : ℝ) 9 := Icc_subset_Icc hx09.1 hy.2
    exact intermediate_value_Icc hxy (hτc.mono hsub) ⟨hα ▸ h1, h2⟩
  have h5 : (5 : ℝ) ∈ Icc (-9 : ℝ) 9 := by norm_num
  have hβ5 : τ 5 < β := by
    by_contra hc
    obtain ⟨y, hy, ey⟩ := hbetween 5 h5 β hαβ.le (not_lt.1 hc)
    have hy9 : y ∈ Icc (-9 : ℝ) 9 := h9 _ (hx0.1.trans hy.1) (by linarith [hy.2])
    obtain ⟨k1, k2⟩ := hFg y hy9
    have k3 := hre _ _ k2
    have hball : g y ∈ closedBall (0 : ℂ) 10 := by
      rw [mem_closedBall_zero_iff]
      have := Complex.norm_le_abs_re_add_abs_im (g y)
      have a1 : |(g y).re| ≤ 6 := by
        rw [abs_le]
        obtain ⟨b1, b2⟩ := abs_lt.1 k3.1
        constructor <;> linarith [hx0.1, hy.1, hy.2]
      linarith [k3.2]
    refine hend ?_
    rw [← ey, ← k1, N11_4Md.box_F, turn_turn]
    refine Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩
    linarith [(abs_lt.1 (hlev _ hball).1).2]
  obtain ⟨θ, θm, θI, θs, θr⟩ := run_part hd hαI hβ hαβ
  have hβα : 0 < β - α := sub_pos.2 hαβ
  refine ⟨?_, fun u hu v hv huv hu9 hv2 => ?_⟩
  · have h45 : (9 / 2 : ℝ) ∈ Icc (-9 : ℝ) 9 := by norm_num
    have hx45 : x0 ≤ 9 / 2 := by linarith [hx0.2]
    have hsub : Icc x0 (9 / 2) ⊆ Icc (-9 : ℝ) 9 := Icc_subset_Icc hx09.1 (by norm_num)
    obtain ⟨s1, hs1, es1⟩ : ∃ s ∈ Icc x0 (9 / 2), (g s).re = 4 := by
      refine intermediate_value_Icc hx45
        (Complex.continuous_re.comp_continuousOn (hgc.mono hsub)) ⟨?_, ?_⟩
      · have := (abs_lt.1 (hre _ _ (hFg x0 hx09).2).1).2
        change (g x0).re ≤ 4
        linarith [hx0.2]
      · have := (abs_lt.1 (hre _ _ (hFg _ h45).2).1).1
        change 4 ≤ (g (9 / 2)).re
        linarith
    have hs19 : s1 ∈ Icc (-9 : ℝ) 9 := hsub hs1
    have hαs : α ≤ τ s1 := hα ▸ hτm.monotoneOn hx09 hs19 hs1.1
    have hsβ : τ s1 ≤ β :=
      (hτm.monotoneOn hs19 h5 (hs1.2.trans (by norm_num))).trans hβ5.le
    have hz : (τ s1 - α) / (β - α) ∈ I :=
      ⟨div_nonneg (sub_nonneg.2 hαs) hβα.le, (div_le_one hβα).2 (by linarith)⟩
    obtain ⟨u, hu, eu⟩ := θs hz
    have et : α + (β - α) * θ u = τ s1 := by
      rw [eu, mul_div_cancel₀ _ hβα.ne', add_sub_cancel]
    refine ⟨u, hu, ?_, fun v hv => ?_⟩
    · rw [θr u hu, et]
      refine ⟨g s1, ⟨⟨?_, ?_⟩, es1⟩, (hFg s1 hs19).1⟩
      · rw [es1]; norm_num
      · linarith [(hre _ _ (hFg s1 hs19).2).2]
    · have hvI : v ∈ I := ⟨hv.1, hv.2.trans hu.2⟩
      rw [θr v hvI]
      have t1 : α ≤ α + (β - α) * θ v := le_add_of_nonneg_right (mul_nonneg hβα.le (θI hvI).1)
      have t2 : α + (β - α) * θ v ≤ τ s1 := by
        rw [← et]
        have := mul_le_mul_of_nonneg_left (θm.monotoneOn hvI hu hv.2) hβα.le
        linarith
      obtain ⟨y, hy, ey⟩ := hbetween s1 hs19 _ t1 t2
      have hy9 : y ∈ Icc (-9 : ℝ) 9 :=
        h9 _ (hx0.1.trans hy.1) (by linarith [hy.2, hs1.2])
      obtain ⟨k1, k2⟩ := hFg y hy9
      have k3 := hre _ _ k2
      obtain ⟨b1, b2⟩ := abs_lt.1 k3.1
      refine ⟨g y, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · linarith [hx0.1, hy.1]
      · linarith [hy.2, hs1.2]
      · linarith [k3.2]
      · linarith [k3.2]
      · rw [k1, ey]
  · obtain ⟨ζ, ⟨hζf, hζre⟩, hζ⟩ := hu9
    obtain ⟨ζ', ⟨hζ'f, hζ're, hζ'im⟩, hζ'⟩ := hv2
    rw [θr u hu] at hζ
    rw [θr v hv] at hζ'
    have htu := (seg_mem hαI hβ hαβ.le (θI hu)).2
    have htv := (seg_mem hαI hβ hαβ.le (θI hv)).2
    have htuv : α + (β - α) * θ u ≤ α + (β - α) * θ v := by
      have := mul_le_mul_of_nonneg_left (θm.monotoneOn hu hv huv) hβα.le
      linarith
    obtain ⟨x1, hx1, e1, k1⟩ := honly _ htu ζ
      (h8 ζ (by rw [hζre, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4)]; norm_num) hζf.2)
      hζ.symm
    obtain ⟨x2, hx2, e2, k2⟩ := honly _ htv ζ'
      (h8 ζ' (abs_le.2 ⟨hζ'f.1.1, hζ're.trans (by norm_num)⟩) hζ'f.2) hζ'.symm
    have a1 := (abs_lt.1 (hre _ _ k1).1).2
    have a2 := (abs_lt.1 (hre _ _ k2).1).1
    rw [hζre] at a1
    have hlt : x2 < x1 := by linarith
    have := hτm hx2 hx1 hlt
    rw [← e1, ← e2] at this
    exact absurd htuv (not_le.2 this)

end IGBlueprint.Lib.N11_4Me
