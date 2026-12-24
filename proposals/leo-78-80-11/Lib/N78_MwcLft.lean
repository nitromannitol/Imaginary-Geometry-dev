import IGBlueprint.Lib.N78_LshFin
import IGBlueprint.Lib.N78_OlfFinTop
import IGBlueprint.Lib.N78_FlfFinWay

/-!
# Node 78.1, `CoverStep`: the lift of a path of the crossing pair

`crossProp` speaks of the image of a path `B` of the pair as a curve. Here the clock of `B` is changed so that its image is the piece of the
whole path with its own affine clock: this is a `Lifted`, and `B` is its curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwc
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_CrossPath IGBlueprint.Lib.N78_LshFin

/-- `B` runs through the values of `β`, on another clock. -/
structure Rides (B : Curve) (β : ℝ → ℂ) (θ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn θ (Icc 0 1)
  maps : MapsTo θ (Icc 0 1) (Icc 0 1)
  onto : SurjOn θ (Icc 0 1) (Icc 0 1)
  zero : θ 0 = 0
  one : θ 1 = 1
  run : ∀ u ∈ Icc (0:ℝ) 1, B.run (θ u) = pt (β u)

/-- A strictly increasing clock onto the unit interval has a continuous inverse of the same kind. -/
theorem back_clock {θ : ℝ → ℝ} (hm : StrictMonoOn θ (Icc 0 1)) (hc : ContinuousOn θ (Icc 0 1)) (hs : MapsTo θ (Icc 0 1) (Icc 0 1)) (h0 : θ 0 = 0)
    (h1 : θ 1 = 1) : ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧ SurjOn φ (Icc 0 1) (Icc 0 1) ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ t ∈ Icc (0:ℝ) 1, θ (φ t) = t := by
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ex : ∀ t ∈ Icc (0:ℝ) 1, ∃ r ∈ Icc (0:ℝ) 1, θ r = t := fun t ht =>
    intermediate_value_Icc zero_le_one hc (by rw [h0, h1]; exact ht)
  choose! φ hφ hφe using ex
  have sm : StrictMonoOn φ (Icc 0 1) := fun s hs t ht hst =>
    (hm.lt_iff_lt (hφ s hs) (hφ t ht)).1 (by rw [hφe s hs, hφe t ht]; exact hst)
  have sj : SurjOn φ (Icc 0 1) (Icc 0 1) := fun r hr =>
    ⟨θ r, hs hr, hm.injOn (hφ _ (hs hr)) hr (hφe _ (hs hr))⟩
  refine ⟨φ, sm, ?_, hφ, sj, hm.injOn (hφ 0 m0) m0 (by rw [hφe 0 m0, h0]), hm.injOn (hφ 1 m1) m1 (by rw [hφe 1 m1, h1]), hφe⟩
  let Φ : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 := fun t => ⟨φ t, hφ t t.2⟩
  have hΦ : Continuous Φ := by
    refine Monotone.continuous_of_surjective (fun s t hst => sm.monotoneOn s.2 t.2 hst) fun r => ?_
    obtain ⟨t, ht, h⟩ := sj r.2
    exact ⟨⟨t, ht⟩, Subtype.ext h⟩
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hΦ)

/-- A path is constant on no interval. -/
def Runs (X : Curve) : Prop := ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬ ∀ r ∈ Icc a b, X.run r = X.run a

/-- The path of a proper line. -/
theorem runs_of {c : ℝ → ℂ} {X : Curve} {T : ℝ → ℝ} (hc : N29_1.ProperLine c) (cl : N78_OlfFin.Clock c X T) : Runs X := by
  intro a b h0 hab h1 h
  obtain ⟨a', k1, k2⟩ := exists_between hab
  obtain ⟨b', k3, k4⟩ := exists_between k2
  obtain ⟨y, hy⟩ := cl.surj a' ⟨h0.trans_lt k1, k2.trans_le h1⟩
  obtain ⟨z, hz⟩ := cl.surj b' ⟨(h0.trans_lt k1).trans k3, k4.trans_le h1⟩
  have hyz : y < z := cl.mono.lt_iff_lt.1 (by rw [hy, hz]; exact k3)
  obtain ⟨n, hn⟩ := N78_FlfFin.turns_const (S := Icc y z) isPreconnected_Icc (x := c) (y := fun _ => c y) hc.cont.continuousOn continuousOn_const
    fun t ht => by
      have h2 : ∀ w ∈ Icc y z, X.run (T w) = X.run a := fun w hw =>
        h _ ⟨k1.le.trans (hy.symm.trans_le (cl.mono.monotone hw.1)), ((cl.mono.monotone hw.2).trans_eq hz).trans k4.le⟩
      exact OnePoint.coe_injective (by
        have := (h2 t ht).trans (h2 y ⟨le_rfl, hyz.le⟩).symm
        rwa [cl.run, cl.run] at this)
  exact hyz.ne (hc.inj ((hn y ⟨le_rfl, hyz.le⟩).trans (hn z ⟨hyz.le, le_rfl⟩).symm))

variable {I : AnnularCut} {X B : Curve} {s : Bool}

/-- **The lift.** -/
theorem lifted_of (hI : I.marked) (hsep : I.separated) (hsm : I.stubMark) (hX : X ∈ properCurves) (hrun : Runs X) (g : Good I B)
    (off : ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ B.openTrace) (hl : logCrossing I s X B) (hr : B.finish ∈ I.receive s)
    (tail : X.part (X.firstTime (frontier I.outer.region)) 1 =
      (if s then I.outer.paths.2 else I.outer.paths.1).between (X.run (X.firstTime (frontier I.outer.region))) pole) :
    ∃ (β : ℝ → ℂ) (θ : ℝ → ℝ), Lifted I s X (X.firstTime {startPt I s}) (X.firstTime (frontier I.outer.region)) β ∧ B = liftCurve β ∧ Rides B β θ := by
  obtain ⟨el, st⟩ := hl
  set t₁ := X.firstTime {startPt I s} with ht₁
  set t₂ := X.firstTime (frontier I.outer.region) with ht₂
  have el : B.map (I.logPoint ∘ value) = X.part t₁ t₂ := el
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hn : Numbers I := ⟨hI, hsep, hsm⟩
  obtain ⟨e, he, hse, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨μ, H⟩ := N78_LshFin.banks hI hsep hsm (fun u v huv => noArc hn huv) (by rw [hse]; exact noRetrace_prefix he _)
  have u := fun (K : Set Sph) => N4_1.firstTime_mem X K
  have u1 : t₁ ∈ Icc (0:ℝ) 1 := u _
  have u2 : t₂ ∈ Icc (0:ℝ) 1 := u _
  have hne : t₁ ≠ t₂ := ends_ne H hI g el
  have mv : Moves (fun t => I.logPoint (value (B.run t))) := H.no_const g.cont g.inj fun t ht => g.re_lt ht
  have b0 : value (B.run 0) = (mark I s : ℂ) * Complex.I := by
    have : B.run 0 = I.start s := st
    rw [this]; cases s <;> rfl
  have start0 : I.logPoint (value (B.run 0)) = X.run t₁ := by
    obtain ⟨φ, -, -, -, p4, -, -, p7⟩ := N11_1FinFin.clock_exists (F := fun t => I.logPoint (value (B.run t))) (g.image_cont hI)
    obtain ⟨ψ, -, -, -, q4, -, -, q7⟩ := N11_1FinFin.clock_exists (F := fun r => X.run (t₁ + (t₂ - t₁) * r)) (part_cont X t₁ t₂)
    have h1 := p7 0 m0
    have h2 := q7 0 m0
    rw [p4] at h1
    rw [q4, mul_zero, add_zero] at h2
    rw [← h1, ← h2]
    exact congrArg (fun c : Curve => c.run 0) el
  have hlt : t₁ < t₂ := by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) hne
    have h1 : X.run t₁ ∈ I.outer.region := by
      rw [← start0, b0]
      exact hI.2.1 (N78_OlfFin.trace_fill I (N78_OlfFin.edge_trace hsm (by simp)))
    have h2 : X.run t₁ ∈ (X.part t₂ 1).trace := by
      rw [N15_1.trace_part X u2.1 u2.2 le_rfl]; exact ⟨t₁, ⟨h.le, u1.2⟩, rfl⟩
    rw [tail] at h2
    have h3 := connectedComponentIn_subset _ _ h1
    refine h3 ?_
    have h4 := N78_OlfFin.between_sub _ _ _ h2
    cases s
    · exact Or.inl h4
    · exact Or.inr h4
  have hd : 0 < t₂ - t₁ := sub_pos.2 hlt
  have mv' : Moves (fun r => X.run (t₁ + (t₂ - t₁) * r)) := by
    intro a b ha hab hb hc
    refine hrun (t₁ + (t₂ - t₁) * a) (t₁ + (t₂ - t₁) * b) (by nlinarith [u1.1]) (by nlinarith) (by nlinarith [u2.2]) fun r hr => ?_
    have e1 : t₁ + (t₂ - t₁) * ((r - t₁) / (t₂ - t₁)) = r := by field_simp; ring
    have := hc ((r - t₁) / (t₂ - t₁)) ⟨by rw [le_div_iff₀ hd]; nlinarith [hr.1], by rw [div_le_iff₀ hd]; nlinarith [hr.2]⟩
    simp only [e1] at this
    exact this
  obtain ⟨φ, a1, a2, a3, a4, a5, a6⟩ := common (g.image_cont hI) (part_cont X t₁ t₂) mv mv' el
  obtain ⟨θ, c1, c2, c3, c4, c5, c6, c7⟩ := back_clock a1 a2 a3 a4 a5
  have val : ∀ v ∈ Icc (0:ℝ) 1, B.run (θ v) = pt (value (B.run (θ v))) := fun v hv => (g.pt_value (c3 hv)).symm
  have inn : ∀ v ∈ Ioo (0:ℝ) 1, θ v ∈ Ioo (0:ℝ) 1 := fun v hv =>
    ⟨c5 ▸ c1 m0 (Ioo_subset_Icc_self hv) hv.1, c6 ▸ c1 (Ioo_subset_Icc_self hv) m1 hv.2⟩
  have hB : B = liftCurve (fun v => value (B.run (θ v))) := by
    have e1 : EqOn (B.run ∘ θ) (fun v => pt (value (B.run (θ v)))) unitInterval := fun v hv => val v hv
    show B = Curve.ofFun _
    rw [← N46_1.ofFun_congr e1, StrongMarkov.ofFun_comp' (N17_2Window.continuous_run B).continuousOn c3 c2 c1.monotoneOn c5 c6, ofFun_run]
  have fin : pt (value (B.run (θ 1))) = B.finish := by rw [c6]; exact g.pt_value m1
  refine ⟨fun v => value (B.run (θ v)), θ, ?_, hB, ⟨c1, c3, c4, c5, c6, val⟩⟩
  exact {
    ne := by rw [hX.1, hX.2.1]; exact OnePoint.coe_ne_infty _
    times := ⟨u1.1, hlt.le, u2.2⟩
    first := rfl
    exit := rfl
    tail := tail
    cont := g.cont.comp c2 c3
    inj := g.inj.comp c1.injOn c3
    start := by show value (B.run (θ 0)) = _; rw [c5]; exact b0
    closed := fun v hv => g.re_mem (c3 hv)
    before := fun v hv => (g.re_lt ⟨(c3 (Ico_subset_Icc_self hv)).1, c6 ▸ c1 (Ico_subset_Icc_self hv) m1 hv.2⟩).2.ne
    finish := by show (value (B.run (θ 1))).re = _; rw [c6]; exact g.re_one
    off := fun v hv j e h => off j e ⟨θ v, inn v hv, by
      rw [val v (Ioo_subset_Icc_self hv), h]; cases e <;> rfl⟩
    reads := fun v hv => by
      show I.logPoint (value (B.run (θ v))) = _
      have := a6 (θ v) (c3 hv)
      rw [c7 v hv] at this
      exact this
    lands := by show pt (value (B.run (θ 1))) ∈ _; rw [fin]; exact hr }

end IGBlueprint.Lib.N78_Mwc
