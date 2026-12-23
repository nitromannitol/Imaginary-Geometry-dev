import IGBlueprint.Lib.N60_3FinJoi
import IGBlueprint.Lib.N60_3FinPer

/-!
# Node 60.3: the common tail of the arms

`tail_same`: by 59.1, two arms along which the same function runs through the open half-plane have the same tail (59.1 speaks of the fronts,
the images under `exchange`). `tail_word`: so the arms of all late comparisons end with the perimeter and one curve `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked part_ofFun map_ofFun)

variable {d : Fusion} {c c₀ : Candidate} {t t₀ : ℝ≥0} {s : Side}

theorem front_arm (d : Fusion) (c : Candidate) (s : Side) : c.front d.K d.w d.g s = (arm d c s).map exchange := by
  have hE := N17_2Rev.continuous_exchange
  refine Eq.symm ((N17_2Chart.map_map (c := c.front d.K d.w d.g s) isCompact_univ isCompact_univ (subset_univ _) hE.continuousOn
    (mapsTo_univ _ _) hE.continuousOn).trans ?_)
  rw [show exchange ∘ exchange = id from funext N3_2.exchange_exchange]
  exact N62_7Fin.ofFun_run _

/-- The clock of the front. -/
theorem front_clock (hL : Late d c t) (s : Side) : ∃ χ, StrictMonoOn χ (Icc 0 1) ∧ MapsTo χ (Icc 0 1) (Icc 0 1) ∧
    (∀ v ∈ Icc (0:ℝ) 1, (c.front d.K d.w d.g s).run (χ v) = exchange ((arm d c s).run v)) ∧ (c.front d.K d.w d.g s).Simple ∧
    ∀ v ∈ Ico (0:ℝ) 1, ((c.front d.K d.w d.g s).part (χ v) 1).map exchange = (arm d c s).part v 1 := by
  have hE := N17_2Rev.continuous_exchange
  have hr := N17_2Window.continuous_run (arm d c s)
  have hi : InjOn (exchange ∘ (arm d c s).run) (Icc 0 1) := fun a ha b hb e =>
    arm_simple hL s ha hb (N47_2Fin.turn_exchange.inj e)
  obtain ⟨χ, hχ⟩ := exists_clocked (F := exchange ∘ (arm d c s).run) (hE.comp hr).continuousOn
  have hs : StrictMonoOn χ (Icc 0 1) := hχ.strict fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun e =>
    hab.ne' (hi ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ e)⟩
  have e : c.front d.K d.w d.g s = Curve.ofFun (exchange ∘ (arm d c s).run) := front_arm d c s
  rw [e]
  refine ⟨χ, hs, hχ.maps, hχ.run, hχ.simple hi, fun v hv => ?_⟩
  obtain ⟨-, h1⟩ := part_ofFun hχ hs hv
  rw [h1]
  have h2 : Continuous fun r => (exchange ∘ (arm d c s).run) (v + (1-v)*r) := (hE.comp hr).comp (by fun_prop)
  refine (map_ofFun h2.continuousOn (hE.comp h2).continuousOn).trans ?_
  show Curve.ofFun _ = Curve.ofFun _
  congr 1; funext r
  exact N3_2.exchange_exchange _

/-- **The same tail** (59.1). -/
theorem tail_same (hL₀ : Late d c₀ t₀) (hL : Late d c t) (h59 : sameTail d.K d.w d.g c₀ c s) {f : ℝ → Sph} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hh : ∀ r ∈ Icc a b, f r ∈ half) (h₀ : Along (arm d c₀ s) f (Icc a b)) (h : Along (arm d c s) f (Icc a b))
    {v₀ v : ℝ} (hv₀ : v₀ ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (e₀ : (arm d c₀ s).run v₀ = f b) (e : (arm d c s).run v = f b) :
    v < 1 ∧ (arm d c₀ s).part v₀ 1 = (arm d c s).part v 1 := by
  have hE := N17_2Rev.continuous_exchange
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hv1 : ∀ {c : Candidate} {t : ℝ≥0} (_ : Late d c t) {v : ℝ}, v ∈ Icc (0:ℝ) 1 → (arm d c s).run v = f b → v < 1 := fun hL v hv e =>
    lt_of_le_of_ne hv.2 fun h1 => by
      have h2 := hh b hb
      rw [← e, h1, arm_finish hL s] at h2
      obtain ⟨z, hz, h3⟩ := h2
      have h4 : z = 0 := OnePoint.coe_injective h3
      rw [h4] at hz; exact lt_irrefl (0:ℝ) (by simpa using (show 0 < (0:ℂ).im from hz))
  have key : ∀ {c : Candidate} {t : ℝ≥0} (hL : Late d c t) (h : Along (arm d c s) f (Icc a b)) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
      (e : (arm d c s).run v = f b), ∃ x y : ℝ, 0 ≤ x ∧ x < y ∧ y ≤ 1 ∧
        (c.front d.K d.w d.g s).part x y = Curve.ofFun ((exchange ∘ f) ∘ lin a b) ∧
        ((c.front d.K d.w d.g s).part y 1).map exchange = (arm d c s).part v 1 := by
    intro c t hL h v hv e
    obtain ⟨χ, h1, h2, h3, h4, h5⟩ := front_clock hL s
    obtain ⟨τ, hτ, hm⟩ := h.time
    have hA : Along (c.front d.K d.w d.g s) (exchange ∘ f) (Icc a b) := along_of h4 (τ := χ ∘ τ)
      (fun r hr => ⟨h2 (hτ r hr).1, by show Curve.run _ (χ (τ r)) = exchange (f r); rw [h3 _ (hτ r hr).1, (hτ r hr).2]⟩)
      fun r hr r' hr' hrr => h1 (hτ r hr).1 (hτ r' hr').1 (hm hr hr' hrr)
    have h6 := along_part h4 hab (hE.comp_continuousOn hf) hA (h2 (hτ a ha).1) (h2 hv)
      (by rw [h3 _ (hτ a ha).1, (hτ a ha).2]; rfl) (by rw [h3 _ hv, e]; rfl)
    exact ⟨_, _, (h2 (hτ a ha).1).1, h6.1, (h2 hv).2, h6.2.1, h5 v ⟨hv.1, hv1 hL hv e⟩⟩
  obtain ⟨x₀, y₀, p1, p2, p3, p4, p5⟩ := key hL₀ h₀ hv₀ e₀
  obtain ⟨x, y, q1, q2, q3, q4, q5⟩ := key hL h hv e
  refine ⟨hv1 hL hv e, ?_⟩
  have h1 := h59 y₀ y ⟨⟨p1.trans_lt p2, p3⟩, ⟨q1.trans_lt q2, q3⟩, x₀, ⟨p1, p2⟩, x, ⟨q1, q2⟩, p4.trans q4.symm, by
    rw [p4]
    obtain ⟨χ, hχ⟩ := exists_clocked (F := (exchange ∘ f) ∘ lin a b)
      ((hE.comp_continuousOn hf).comp (lin_cont a b).continuousOn fun r hr => lin_mem hab.le hr)
    refine hχ.openTrace.trans ?_
    rintro _ ⟨r, hr, rfl⟩
    exact N47_2Fin.turn_exchange.maps (hh _ (lin_mem hab.le (Ioo_subset_Icc_self hr)))⟩
  rw [← p5, ← q5, h1.1]

/-- **One tail of all arms.** -/
theorem tail_word (hF : Fused d) {B : Set Candidate}
    (hcol : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → ∃ c ∈ B, ∃ t, Late d c t ∧ Along (arm d c s) (per d s) (Icc a b))
    (h59 : ∀ c ∈ B, ∀ t, Late d c t → ∀ e ∈ B, ∀ t', Late d e t' → sameTail d.K d.w d.g c e s)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (hh : ∀ r ∈ Icc a b, per d s r ∈ half) :
    ∃ T : Curve, T.start = (Fusion.past d).finish ∧ T.finish = pt 0 ∧ ∀ x ∈ Ioo (0:ℝ) 1, ∃ c ∈ B, ∃ t, Late d c t ∧
      ((Curve.ofFun (per d s ∘ lin x 1)).join T).suffixOf (arm d c s) := by
  have hpc := per_cont hF s
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hfab : ContinuousOn (per d s) (Icc a b) := hpc.mono (Icc_subset_Icc ha.le hb.le)
  obtain ⟨c₀, hc₀, t₀, hL₀, hA₀⟩ := hcol a b ha hab.le hb
  obtain ⟨v₀, hv₀, e₀⟩ := hA₀.1 b hbI
  have hv₀1 : v₀ < 1 := (tail_same hL₀ hL₀ (h59 _ hc₀ _ hL₀ _ hc₀ _ hL₀) hab hfab hh hA₀ hA₀ hv₀ hv₀ e₀ e₀).1
  set R := (arm d c₀ s).part v₀ 1 with hR
  obtain ⟨-, -, hRf, -, hRs⟩ := tail_clock (arm_simple hL₀ s) ⟨hv₀.1, hv₀1⟩
  -- the other arms
  have key : ∀ {c : Candidate} (_ : c ∈ B) {t : ℝ≥0} (_ : Late d c t) {a' b' : ℝ}, a' ≤ a → b ≤ b' → Along (arm d c s) (per d s) (Icc a' b') →
      ∃ v ∈ Ico (0:ℝ) 1, (arm d c s).run v = per d s b ∧ (arm d c s).part v 1 = R := by
    intro c hc t hL a' b' h1 h2 hA
    obtain ⟨v, hv, e⟩ := hA.1 b ⟨h1.trans hab.le, h2⟩
    have h3 := tail_same hL₀ hL (h59 _ hc₀ _ hL₀ _ hc _ hL) hab hfab hh hA₀ (hA.mono (Icc_subset_Icc h1 h2)) hv₀ hv e₀ e
    exact ⟨v, ⟨hv.1, h3.1⟩, e, h3.2.symm⟩
  -- the perimeter runs along `R`
  have hR1 : ∀ b', b ≤ b' → b' < 1 → Along R (per d s) (Icc b b') := fun b' h1 h2 => by
    obtain ⟨c, hc, t, hL, hA⟩ := hcol a b' ha (hab.le.trans h1) h2
    obtain ⟨v, hv, e, h3⟩ := key hc hL le_rfl h1 hA
    rw [← h3]
    refine (hA.mono (Icc_subset_Icc_left hab.le)).to_tail (arm_simple hL s) hv fun r hr x hx ex => ?_
    rcases hr.1.eq_or_lt with h4 | h4
    · subst h4; exact (arm_simple hL s ⟨hv.1, hv.2.le⟩ hx (e.trans ex.symm)).le
    · exact (hA.2 b ⟨hab.le, h1⟩ r ⟨hab.le.trans hr.1, hr.2⟩ h4 v ⟨hv.1, hv.2.le⟩ x hx e ex).le
  have hR2 : Along R (per d s) (Ico b 1) := ⟨fun r hr => (hR1 r hr.1 hr.2).1 r ⟨hr.1, le_rfl⟩, fun r hr r' hr' hrr =>
    (hR1 r' hr'.1 hr'.2).2 r ⟨hr.1, hrr.le⟩ r' ⟨hr'.1, le_rfl⟩ hrr⟩
  have hR3 : Along R (per d s) (Icc b 1) := hR2.close hRs hb (hpc.mono (Icc_subset_Icc_left (ha.trans hab).le))
  obtain ⟨w, hw, ew⟩ := hR3.1 1 ⟨hb.le, le_rfl⟩
  have hRc := N17_2Window.continuous_run R
  obtain ⟨φ, hφ⟩ := exists_clocked (F := fun r => R.run (w + (1-w)*r)) (hRc.comp (by fun_prop)).continuousOn
  have hR4 : R.run 1 = pt 0 := by
    obtain ⟨χ, h1, h2, h3, -⟩ := tail_clock (arm_simple hL₀ s) ⟨hv₀.1, hv₀1⟩
    have m1 : (1:ℝ) ∈ Icc v₀ 1 := ⟨hv₀1.le, le_rfl⟩
    obtain ⟨x, hx, ex⟩ := h3 1 ⟨zero_le_one, le_rfl⟩
    have h4 : χ 1 = 1 := le_antisymm (h2 1 m1).1.2 (ex.symm.le.trans (h1.monotoneOn hx m1 hx.2))
    rw [← h4, (h2 1 m1).2.1, arm_finish hL₀ s]
  refine ⟨R.part w 1, ?_, ?_, fun x hx => ?_⟩
  · refine hφ.start.trans ?_
    show R.run (w + (1-w)*0) = _
    rw [mul_zero, add_zero, ew, per_one]
  · refine hφ.finish.trans ?_
    show R.run (w + (1-w)*1) = _
    rw [mul_one, add_sub_cancel, hR4]
  · obtain ⟨c, hc, t, hL, hA⟩ := hcol (min x a) b (lt_min hx.1 ha) ((min_le_right _ _).trans hab.le) hb
    obtain ⟨v, hv, e, h3⟩ := key hc hL (min_le_right _ _) le_rfl hA
    have hs := arm_simple hL s
    refine ⟨c, hc, t, hL, ?_⟩
    have h4 : Along (arm d c s) (per d s) (Icc b 1) := Along.of_tail hs hv (h3 ▸ hR3)
    have h5 := hA.glue h4 (m := b) ⟨(min_le_right _ _).trans hab.le, le_rfl⟩ ⟨le_rfl, hb.le⟩ (fun r hr => hr.2) fun r hr => hr.1
    have h6 : Along (arm d c s) (per d s) (Icc x 1) := h5.mono fun r hr => by
      rcases le_total r b with h | h
      exacts [Or.inl ⟨(min_le_left _ _).trans hr.1, h⟩, Or.inr ⟨h, hr.2⟩]
    obtain ⟨χ, -, h7, h8, -⟩ := tail_clock hs hv
    obtain ⟨z, hz, ez⟩ := h8 w hw
    have h9 := h7 z hz
    rw [ez, h3] at h9
    have hzI : z ∈ Icc (0:ℝ) 1 := ⟨hv.1.trans hz.1, hz.2⟩
    rw [h9.2.2]
    exact suffix hs hx.2 (hpc.mono (Icc_subset_Icc_left hx.1.le)) h6 hzI (h9.2.1.symm.trans ew)

end IGBlueprint.Lib.N60_3Fin
