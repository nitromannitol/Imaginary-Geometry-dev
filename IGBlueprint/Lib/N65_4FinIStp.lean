import IGBlueprint.Lib.N65_4FinIDefs
import IGBlueprint.Lib.N65_4FinIGo

/-!
# Node 65.4, `RideStep`: a bad time gives a bad time of the next level

`StepData`: the facts about one field. `StepData.next_bad`: before a time of the bank which is not ridden there are such times of the next level. `StepData.drop`: the last
visit by the radial path drops by the time of the fusion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg Fol LocArc)
open IGBlueprint.Lib.N64_3Fin (outChart)

/-! ### Germs -/

theorem germ_of_co {x y : ℝ → ℂ} {s t : ℝ} (h : Co x y s t) (h' : Co (neg x) (neg y) (-s) (-t)) : Germ x y s t := by
  obtain ⟨u, hu, σ, h1, h2⟩ := h
  obtain ⟨v, hv, τ, h3, h4⟩ := h'
  have h5 := N28_4Fin.fol_neg h4
  have e : ∀ v : ℝ → ℂ, neg (neg v) = v := fun v => by funext r; simp [neg]
  rw [e, e, neg_neg] at h5
  have h6 := N28_4Fin.Fol.glue h5 h2 (by linarith) hu.le (by rw [h1, h3, neg_neg])
  have h7 := N28_4Fin.germ_of_fol h6 (s := s) ⟨by linarith, hu⟩
  simpa [h3] using h7

theorem germ_symm {x y : ℝ → ℂ} {s t : ℝ} (h : Germ x y s t) : Germ y x t s := germ_of_co h.co.symm h.co_neg.symm

theorem germ_map {x y : ℝ → ℂ} {s t : ℝ} (h : Germ x y s t) (f : ℂ → ℂ) : Germ (fun r => f (x r)) (fun r => f (y r)) s t := by
  obtain ⟨ε, hε, σ, h1, h2⟩ := h
  exact ⟨ε, hε, σ, h1, h2.cont, h2.mono, fun r hr => congrArg f (h2.pos r hr)⟩

theorem val_half {p : Sph} (h : p ∈ half) : pt (value p) = p ∧ value p ∈ H := by
  obtain ⟨z, hz, rfl⟩ := h; exact ⟨rfl, hz⟩

/-! ### The facts about one field -/

/-- **What is used about one field.** -/
structure StepData (z : ℕ → ℂ) (d : Fusion) : Prop where
  ray : RayGood d.K d.w z d.g
  opn : ∀ i, ∀ s : Side, IsOpen (Lv (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g))
  arc : ∀ i, ∀ s : Side, ∀ τ ∈ Lv (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g),
    LocArc (Xr (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g)) τ
  esc : ∀ i, ∀ s : Side, ∀ L ⊆ H, IsCompact L → ∃ a ∈ Lv (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g),
    ∀ t ∈ Lv (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g), a < t →
      Xr (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g) t ∉ L
  split : ∀ s : Side, ∃ p q χ κ ψ, Split d s p q χ κ ψ
  push : ∀ (s : Side) (j : ℕ), ∀ τ ∈ Lv (dual d.K) s.θ (((Fusion.side d).rootWord d.K).outerSteps d.K) (z j) (centeredOut (dual d.K) (lowField d)),
    ∃ i, ∃ τ' ∈ Lv (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g),
      Germ (fun r => localCoord (outChart d) (Xr (dual d.K) s.θ (((Fusion.side d).rootWord d.K).outerSteps d.K) (z j) (centeredOut (dual d.K) (lowField d)) r))
        (Xr (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g)) τ τ'
  meet : ∀ (s : Side) (p q : ℝ) (χ κ ψ : ℝ → ℝ), Split d s p q χ κ ψ → ∀ t ∈ Ioo 0 q, (parentArm (low d) s).run t ∉ half →
    (parentArm d s).run (χ t) ∈ half → KeepsAt d.K d.w z s d.g (parentArm d s) (χ t)
  joint : ∀ (s : Side) (p q : ℝ) (χ κ ψ : ℝ → ℝ), Split d s p q χ κ ψ → Rides d.K d.w z s d.g (parentArm d s) p
  old : ∀ (s : Side) (p q : ℝ) (χ κ ψ : ℝ → ℝ), Split d s p q χ κ ψ → ∀ T ∈ Ioo p 1, (parentArm d s).run T ∈ half → Rides d.K d.w z s d.g (parentArm d s) T
  leave : ∀ (s : Side) (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 → ∃ T ∈ Ioo a b, (parentArm (low d) s).run T ∈ half
  path : OnPath d
  pathL : OnPath (low d)

variable {z : ℕ → ℂ} {d : Fusion} {s : Side} {p q : ℝ} {χ κ ψ : ℝ → ℝ}

theorem run_cts (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

/-- The image of the bank of the next level, near a time in the half-plane. -/
theorem Split.up (h : Split d s p q χ κ ψ) {t : ℝ} (ht : t ∈ Ioo 0 q) (hin : (parentArm (low d) s).run t ∈ half) :
    Germ (fun r => localCoord (outChart d) (value ((parentArm (low d) s).run r))) (fun r => value ((parentArm d s).run r)) t (χ t) := by
  have h1 := (run_cts (parentArm (low d) s)).continuousAt.preimage_mem_nhds (N17_2Far.isOpen_half.mem_nhds hin)
  obtain ⟨δ, hδ, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem h1 (Ioo_mem_nhds ht.1 ht.2))
  rw [Real.closedBall_eq_Icc] at h2
  have h3 : Icc (t - δ) (t + δ) ⊆ Icc 0 q := fun r hr => Ioo_subset_Icc_self (h2 hr).2
  refine ⟨δ, hδ, χ, rfl, h.new.cont.mono h3, h.new.mono.mono h3, fun r hr => ?_⟩
  show value _ = value (outChart d (pt (value _)))
  rw [(val_half (h2 hr).1).1, h.new.run r (h3 hr)]

/-- **A ridden time of the next level is ridden.** -/
theorem StepData.up (h : StepData z d) (hS : Split d s p q χ κ ψ) {t : ℝ} (ht : t ∈ Ioo 0 q) (hin : (parentArm (low d) s).run t ∈ half)
    (hr : Rides d.K ((Fusion.side d).rootWord d.K) z s (lowField d) (parentArm (low d) s) t) : Rides d.K d.w z s d.g (parentArm d s) (χ t) := by
  obtain ⟨j, τ, hτ, hg⟩ := hr
  obtain ⟨i, τ', hτ', hg'⟩ := h.push s j τ hτ
  exact ⟨i, τ', hτ', (germ_symm (hS.up ht hin)).trans ((germ_map hg (localCoord (outChart d))).trans hg')⟩

/-- **Before a time which is not ridden there are times of the next level which are not ridden.** -/
theorem StepData.next_bad (h : StepData z d) (hS : Split d s p q χ κ ψ) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) (hin : (parentArm d s).run T ∈ half)
    (hb : ¬ Rides d.K d.w z s d.g (parentArm d s) T) : ∃ t ∈ Ioo 0 q, χ t = T ∧ ∀ c < t, ∃ t' ∈ Ioc c t, 0 < t' ∧ (parentArm (low d) s).run t' ∈ half ∧
      ¬ Rides d.K ((Fusion.side d).rootWord d.K) z s (lowField d) (parentArm (low d) s) t' := by
  have hp1 : T < p := by
    by_contra h1
    rcases (not_lt.1 h1).eq_or_lt with e | e
    · exact hb (e ▸ h.joint s p q χ κ ψ hS)
    · exact hb (h.old s p q χ κ ψ hS T ⟨e, hT.2⟩ hin)
  have hN := hS.new
  obtain ⟨t, ht, rfl⟩ : T ∈ χ '' Icc 0 q := by
    have := intermediate_value_Icc hN.lt.le hN.cont
    rw [hN.left, hN.right] at this
    exact this ⟨hT.1.le, hp1.le⟩
  have ht' : t ∈ Ioo 0 q := ⟨ht.1.lt_of_ne fun e => hT.1.ne' (e ▸ hN.left), ht.2.lt_of_ne fun e => hp1.ne (e ▸ hN.right)⟩
  refine ⟨t, ht', rfl, fun c hc => ?_⟩
  by_contra hno
  push Not at hno
  set X := parentArm d s
  have hcX : ContinuousAt (fun r => X.run (χ r)) t := (run_cts X).continuousAt.comp (hN.cont.continuousAt (Icc_mem_nhds ht'.1 ht'.2))
  obtain ⟨c₀, hc₀, h0⟩ : ∃ c₀ < t, ∀ r ∈ Ioc c₀ t, X.run (χ r) ∈ half := by
    obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1 (hcX.preimage_mem_nhds (N17_2Far.isOpen_half.mem_nhds hin))
    exact ⟨t - δ, by linarith, fun r hr => h1 (by rw [Real.ball_eq_Ioo]; exact ⟨hr.1, by linarith [hr.2]⟩)⟩
  have hq1 : q ≤ 1 := hN.hv.2
  obtain ⟨t₀, h1, h2⟩ := h.leave s (max 0 (max c c₀)) t (le_max_left _ _) (max_lt ht'.1 (max_lt hc hc₀)) (ht.2.trans hq1)
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ : (0 < t₀ ∧ c < t₀ ∧ c₀ < t₀) ∧ t₀ < t := ⟨⟨(le_max_left _ _).trans_lt h1.1,
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h1.1, ((le_max_right _ _).trans (le_max_right _ _)).trans_lt h1.1⟩, h1.2⟩
  have hsub : ∀ r ∈ Icc t₀ t, r ∈ Ioo 0 q := fun r hr => ⟨a1.trans_le hr.1, hr.2.trans_lt ht'.2⟩
  have hI : ∀ r ∈ Icc t₀ t, r ∈ Icc 0 q := fun r hr => Ioo_subset_Icc_self (hsub r hr)
  -- the times of `X` are times of the next level
  have hpre : ∀ a ∈ Icc (χ t₀) (χ t), ∃ r ∈ Icc t₀ t, χ r = a := fun a ha =>
    intermediate_value_Icc a4.le (hN.cont.mono hI) ha
  have hXin : ∀ a ∈ Icc (χ t₀) (χ t), X.run a ∈ half := fun a ha => by
    obtain ⟨r, hr, rfl⟩ := hpre a ha; exact h0 r ⟨a3.trans_le hr.1, hr.2⟩
  have hpos : 0 < χ t₀ := hN.left ▸ hN.mono ⟨le_rfl, hN.lt.le⟩ (hI t₀ ⟨le_rfl, a4.le⟩) a1
  have hle : χ t₀ ≤ χ t := hN.mono.monotoneOn (hI t₀ ⟨le_rfl, a4.le⟩) ht a4.le
  have hXc : ContinuousOn (fun r => value (X.run r)) (Icc (χ t₀) (χ t)) := fun a ha =>
    ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := value) (by
      rw [← (val_half (hXin a ha)).1]; exact SphereRiemann.continuousAt_value _) (run_cts X).continuousAt)
  refine hb ?_
  refine ride_on (x := fun r => value (X.run r)) (y := fun i => Xr (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g))
    (B := fun i => Lv (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g)) (c := χ t₀) (U := χ t)
    (fun i b hb a ha => by obtain ⟨n, hn⟩ := hb; exact ⟨n, ha.trans hn⟩) (fun i => h.opn i s) (fun i => h.arc i s)
    (fun i V hV => h.esc i s _ (by
      rintro _ ⟨r, hr, rfl⟩; exact (val_half (hXin r ⟨hr.1, hr.2.trans hV⟩)).2) (isCompact_Icc.image_of_continuousOn (hXc.mono (Icc_subset_Icc le_rfl hV))))
    (fun a ha => h.path.loc s a ⟨hpos.trans_le ha.1, ha.2.trans_lt hT.2⟩ (hXin a ha))
    (fun i j a ha b hb' e hc' => h.ray.keep i j s a ha b hb' e hc')
    (h.up hS (hsub t₀ ⟨le_rfl, a4.le⟩) h2 (hno t₀ ⟨a2, a4.le⟩ a1 h2)) (fun a ha => ?_) hle
  obtain ⟨r, hr, rfl⟩ := hpre a ⟨ha.1.le, ha.2⟩
  by_cases hr' : (parentArm (low d) s).run r ∈ half
  · exact Or.inl (h.up hS (hsub r hr) hr' (hno r ⟨a2.trans_le hr.1, hr.2⟩ (hsub r hr).1 hr'))
  · exact Or.inr fun i τ hτ e hc' => h.meet s p q χ κ ψ hS r (hsub r hr) hr' (hXin _ ⟨ha.1.le, ha.2⟩) i τ hτ e hc'

/-- **The last visit drops by the time of the fusion.** -/
theorem StepData.drop (h : StepData z d) {x : ℝ≥0} (hx : BadAt z d x) : Fusion.time d ≤ x ∧ BadAt z (low d) (x - Fusion.time d) := by
  obtain ⟨s, T, hT, hin, hb, hv⟩ := hx
  obtain ⟨p, q, χ, κ, ψ, hS⟩ := h.split s
  obtain ⟨t, ht, rfl, hbad⟩ := h.next_bad hS hT hin hb
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hS.new.hv.2⟩
  have hrun := hS.new.run t (Ioo_subset_Icc_self ht)
  -- the point is not visited at the next level after the time `x - T₁`
  have hv1 : ∀ v : ℝ≥0, x ≤ Fusion.time d + v → tipOut (low d) v ≠ (parentArm (low d) s).run t := fun v hle e => by
    refine hv _ hle ?_
    rw [h.path.next, e, ← hrun]
  have hle : Fusion.time d ≤ x := by
    obtain ⟨v, hv'⟩ := h.pathL.vis s t ht1
    by_contra h1
    exact hv1 v ((not_le.1 h1).le.trans (le_add_of_nonneg_right zero_le)) hv'
  refine ⟨hle, ?_⟩
  by_contra hno
  have hall : ∀ n : ℕ, ∃ t' ∈ Ioc (t - 1 / (n + 1)) t, ∃ v ≥ x - Fusion.time d, tipOut (low d) v = (parentArm (low d) s).run t' := fun n => by
    obtain ⟨t', a1, a2, a3, a4⟩ := hbad (t - 1 / (n + 1)) (by have : (0:ℝ) < 1 / (n + 1) := by positivity
                                                              linarith)
    by_contra h2
    push Not at h2
    exact hno ⟨s, t', ⟨a2, a1.2.trans_lt ht1.2⟩, a3, a4, fun v hv' => h2 t' a1 v hv'⟩
  choose r hr v hvx hvr using hall
  have hrt : Tendsto r atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds (fun n => (hr n).1.le) fun n => (hr n).2
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (f := fun _ : ℕ => t)
  have hlim : Tendsto (fun n => tipOut (low d) (v n)) atTop (𝓝 ((parentArm (low d) s).run t)) := by
    simp only [hvr]; exact ((run_cts _).tendsto t).comp hrt
  -- the times of the visits are bounded
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, ∃ᶠ n in atTop, v n ≤ M := by
    by_contra h1
    push Not at h1
    have h2 : Tendsto v atTop atTop := tendsto_atTop.2 fun M => (h1 M).mono fun n hn => hn.le
    exact h.pathL.ne s t ht1 (tendsto_nhds_unique hlim (h.pathL.lim.comp h2))
  obtain ⟨φ, hφ, hφM⟩ := extraction_of_frequently_atTop hM
  obtain ⟨a, -, ϕ, hϕ, ha⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := M)).tendsto_subseq (x := v ∘ φ) fun n => ⟨zero_le, hφM n⟩
  have h3 : tipOut (low d) a = (parentArm (low d) s).run t :=
    tendsto_nhds_unique ((h.pathL.cont.tendsto a).comp ha) (hlim.comp (hφ.tendsto_atTop.comp hϕ.tendsto_atTop))
  have h4 : x - Fusion.time d ≤ a := ge_of_tendsto' ha fun n => hvx _
  exact hv1 a (by rw [← tsub_le_iff_left]; exact h4) h3

end IGBlueprint.Lib.N65_4Fin
