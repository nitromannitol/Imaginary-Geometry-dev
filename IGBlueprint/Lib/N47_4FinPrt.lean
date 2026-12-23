import IGBlueprint.Lib.N47_4FinLnc
import IGBlueprint.Lib.N47_3FinThr
import IGBlueprint.Lib.N47_3FinLim
import IGBlueprint.Lib.N61_4FinGer
import IGBlueprint.Lib.N60_4FinCvr

/-!
# Node 47.4: the part of a curve up to a closed set

`through_img`: the part up to a closed set goes over to the image. `part_thr`: the part of a stretch up to a closed set. `thr_ext`: it does not depend on the end of
the stretch.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

variable {X c : Curve} {S : Set Sph}

/-- The first visit of a closed set, or the end. -/
theorem first_or (hS : IsClosed S) (c : Curve) : c.run (c.firstTime S) ∈ S ∨ (c.firstTime S = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, c.run t ∉ S) := by
  by_cases h : ∃ t ∈ Icc (0 : ℝ) 1, c.run t ∈ S
  · left
    have hc : IsClosed {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ c.run t ∈ S} := isClosed_Icc.inter (hS.preimage (N17_2Window.continuous_run c))
    have hne : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ c.run t ∈ S}.Nonempty := h
    have hbd : BddBelow {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ c.run t ∈ S} := ⟨0, fun t ht => ht.1.1⟩
    have h1 := hc.csInf_mem hne hbd
    have h2 : c.firstTime S = sInf {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ c.run t ∈ S} := by
      refine le_antisymm (N4_1.firstTime_le h1.1 h1.2) ?_
      unfold Curve.firstTime
      refine le_csInf ⟨1, mem_insert _ _⟩ ?_
      rintro t (rfl | ht)
      · obtain ⟨s, hs⟩ := hne
        exact (csInf_le hbd hs).trans hs.1.2
      · exact csInf_le hbd ht
    rw [h2]; exact h1.2
  · right
    push Not at h
    refine ⟨?_, h⟩
    unfold Curve.firstTime
    have : {t | t ∈ unitInterval ∧ c.run t ∈ S} = ∅ := eq_empty_of_forall_notMem fun t ht => h t ht.1 ht.2
    rw [this]; simp

theorem before_first (c : Curve) (S : Set Sph) {t : ℝ} (h0 : 0 ≤ t) (ht : t < c.firstTime S) : c.run t ∉ S := fun h =>
  absurd (N4_1.firstTime_le ⟨h0, ht.le.trans (N4_1.firstTime_mem c S).2⟩ h) (not_le.2 ht)

/-- **The part of a stretch up to a closed set.** -/
theorem part_thr (hS : IsClosed S) {a b σ : ℝ} (ha : 0 ≤ a) (h1 : a ≤ σ) (h2 : σ ≤ b) (hb : b ≤ 1) (hσ : X.run σ ∈ S) (hm : ∀ t ∈ Ico a σ, X.run t ∉ S) :
    (X.part a b).firstTime S ∈ Icc (0 : ℝ) 1 ∧ (X.part a b).run ((X.part a b).firstTime S) ∈ S ∧ (X.part a b).through S = X.part a σ := by
  obtain ⟨κ, hκ⟩ := N61_4Fin.part_clock X ha (h1.trans h2) hb
  have hrun := hκ.run
  rcases (h1.trans h2).eq_or_lt with e | hab
  · have e1 : σ = a := le_antisymm (h2.trans e.ge) h1
    have h0 : (X.part a b).run 0 ∈ S := by
      have := hrun 0 ⟨le_rfl, zero_le_one⟩
      rw [hκ.zero, mul_zero, add_zero] at this; rw [this, ← e1]; exact hσ
    have h3 : (X.part a b).firstTime S = 0 := le_antisymm (N4_1.firstTime_le ⟨le_rfl, zero_le_one⟩ h0) (N4_1.firstTime_mem _ _).1
    refine ⟨N4_1.firstTime_mem _ _, by rw [h3]; exact h0, ?_⟩
    unfold Curve.through
    rw [h3, e1, ← e]
    obtain ⟨κ', k0, -, -, -, hk⟩ := N60_4Fin.sub_part X a a
    have := hk 0 0 le_rfl le_rfl zero_le_one
    rw [k0] at this
    rw [this]; simp
  · have hd : 0 < b - a := by linarith
    set x := (σ - a) / (b - a) with hx
    have hx0 : 0 ≤ x := div_nonneg (by linarith) hd.le
    have hx1 : x ≤ 1 := (div_le_one hd).2 (by linarith)
    have hxσ : a + (b - a) * x = σ := by rw [hx, mul_div_cancel₀ _ hd.ne']; ring
    have h3 : (X.part a b).run (κ x) ∈ S := by rw [hrun x ⟨hx0, hx1⟩, hxσ]; exact hσ
    have h4 : (X.part a b).firstTime S = κ x := by
      refine le_antisymm (N4_1.firstTime_le (hκ.mem ⟨hx0, hx1⟩) h3) (not_lt.1 fun hlt => ?_)
      have h5 := N4_1.firstTime_mem (X.part a b) S
      obtain ⟨y, hy, hye⟩ := intermediate_value_Icc zero_le_one hκ.cont.continuousOn (show _ ∈ Icc (κ 0) (κ 1) by rw [hκ.zero, hκ.one]; exact h5)
      have hyx : y < x := not_le.1 fun h => absurd (hκ.mono h) (not_le.2 (by rw [hye]; exact hlt))
      have h6 : X.run (a + (b - a) * y) ∉ S := hm _ ⟨by nlinarith [hy.1], by rw [← hxσ]; nlinarith⟩
      rcases first_or hS (X.part a b) with h7 | h7
      · exact h6 (by rw [← hrun y hy, hye]; exact h7)
      · rw [h7.1] at hlt; exact absurd (hκ.mem ⟨hx0, hx1⟩).2 (not_le.2 hlt)
    refine ⟨N4_1.firstTime_mem _ _, by rw [h4]; exact h3, ?_⟩
    have h5 := N47_2Fin.part_of (d := X.part a b) (G := fun s => X.run (a + (b - a) * s)) hx0 hκ.cont.continuousOn (hκ.mono.monotoneOn _)
      fun t ht => hrun t ⟨ht.1, ht.2.trans hx1⟩
    unfold Curve.through
    rw [h4, ← hκ.zero, h5]
    refine N1_2.ofFun_congr fun s _ => ?_
    show X.run (a + (b - a) * (0 + (x - 0) * s)) = X.run (a + (σ - a) * s)
    rw [← hxσ]; congr 1; ring

/-- **The part up to a closed set does not depend on the end of the stretch.** -/
theorem thr_ext (hS : IsClosed S) {a b b' : ℝ} (ha : 0 ≤ a) (hb : b ≤ b') (hb' : b' ≤ 1) (h : ∃ t ∈ Icc a b, X.run t ∈ S) :
    (X.part a b).through S = (X.part a b').through S ∧ (X.part a b').run ((X.part a b').firstTime S) ∈ S := by
  have hc : IsClosed {t : ℝ | t ∈ Icc a b ∧ X.run t ∈ S} := isClosed_Icc.inter (hS.preimage (N17_2Window.continuous_run X))
  have hbd : BddBelow {t : ℝ | t ∈ Icc a b ∧ X.run t ∈ S} := ⟨a, fun t ht => ht.1.1⟩
  have h1 := hc.csInf_mem h hbd
  set σ := sInf {t : ℝ | t ∈ Icc a b ∧ X.run t ∈ S} with hσ
  have hm : ∀ t ∈ Ico a σ, X.run t ∉ S := fun t ht hh => absurd (csInf_le hbd ⟨⟨ht.1, ht.2.le.trans h1.1.2⟩, hh⟩) (not_le.2 ht.2)
  have h2 := part_thr hS ha h1.1.1 h1.1.2 (hb.trans hb') h1.2 hm
  have h3 := part_thr hS ha h1.1.1 (h1.1.2.trans hb) hb' h1.2 hm
  exact ⟨h2.2.2.trans h3.2.2.symm, h3.2.1⟩

/-- **The part up to a closed set goes over to the image.** -/
theorem through_img {Φ : SphereMap} (hS : IsClosed S) (hc : ContinuousOn Φ c.trace) (hi : ∀ y ∈ c.trace, Φ y ∈ Φ '' S → y ∈ S) (hS' : IsClosed (Φ '' S)) :
    (c.map Φ).through (Φ '' S) = (c.through S).map Φ := by
  have hF : ContinuousOn (Φ ∘ c.run) (Icc (0 : ℝ) 1) := hc.comp (N17_2Window.continuous_run c).continuousOn fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨κ, hκ⟩ := N61_4Fin.clock_all hF
  have hm := N4_1.firstTime_mem c S
  have hm' := N4_1.firstTime_mem (c.map Φ) (Φ '' S)
  have hft : (c.map Φ).firstTime (Φ '' S) = κ (c.firstTime S) := by
    refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
    · rcases first_or hS c with h | h
      · exact N4_1.firstTime_le (hκ.mem hm) (by rw [show (c.map Φ).run _ = _ from hκ.run _ hm]; exact mem_image_of_mem Φ h)
      · rw [h.1, hκ.one]; exact hm'.2
    · obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc zero_le_one hκ.cont.continuousOn (show _ ∈ Icc (κ 0) (κ 1) by rw [hκ.zero, hκ.one]; exact hm')
      rcases first_or hS' (c.map Φ) with h | h
      · rw [← hxe, show (c.map Φ).run _ = _ from hκ.run x hx] at h
        have h9 := N4_1.firstTime_le hx (hi _ ⟨x, hx, rfl⟩ h)
        exact absurd (hκ.mono h9) (not_le.2 (by rw [hxe]; exact hlt))
      · rw [h.1] at hlt; exact absurd (hκ.mem hm).2 (not_le.2 hlt)
  have h7 := N47_2Fin.part_of (d := c.map Φ) (G := fun t => Φ (c.run t)) hm.1 hκ.cont.continuousOn (hκ.mono.monotoneOn _)
    fun t ht => hκ.run t ⟨ht.1, ht.2.trans hm.2⟩
  have h6 : ContinuousOn (fun s => c.run (0 + (c.firstTime S - 0) * s)) (Icc (0 : ℝ) 1) := ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  unfold Curve.through
  rw [hft, ← hκ.zero, h7, hκ.zero]
  refine (N47_2Fin.map_ofFun h6 (hc.mono ?_)).symm
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · have := mul_nonneg hm.1 hs.1; linarith
  · have := mul_le_of_le_one_right hm.1 hs.2; linarith [hm.2]

/-- **The pieces of a path and of its beginning in two cells with the same entry**, up to a closed set which the shorter one meets. -/
theorem piece_cut {T T' : Chamber} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hT : T.covered X) (hT' : T'.covered (X.part 0 s)) (he : T'.enter = T.enter)
    (hl : T.leave ∉ (T'.piece (X.part 0 s)).trace) (hS : IsClosed S) (hh : ((T'.piece (X.part 0 s)).trace ∩ S).Nonempty) :
    (T'.piece (X.part 0 s)).through S = (T.piece X).through S := by
  obtain ⟨-, h1⟩ := N47_2Fin.prefix_first hs hT'.1
  have a1 := N4_1.firstTime_mem (X.part 0 s) {T'.enter}
  have b1 := N4_1.firstTime_mem (X.part 0 s) {T'.leave}
  have hab : (X.part 0 s).firstTime {T'.enter} ≤ (X.part 0 s).firstTime {T'.leave} := hT'.2.2.1.le
  set a' := (X.part 0 s).firstTime {T'.enter} with ea
  set b' := (X.part 0 s).firstTime {T'.leave} with eb
  have e1 : T'.piece (X.part 0 s) = X.part (s * a') (s * b') := by
    show Curve.ofFun (fun x => (X.part 0 s).run (a' + (b' - a') * x)) = Curve.ofFun (fun x => X.run (s * a' + (s * b' - s * a') * x))
    refine N1_2.ofFun_congr fun x hx => ?_
    show (X.part 0 s).run (a' + (b' - a') * x) = X.run (s * a' + (s * b' - s * a') * x)
    have h2 : a' + (b' - a') * x ∈ Icc (0 : ℝ) 1 := by
      have h3 := mul_nonneg (sub_nonneg.2 hab) hx.1
      have h4 := mul_le_of_le_one_right (sub_nonneg.2 hab) hx.2
      exact ⟨by linarith [a1.1], by linarith [b1.2]⟩
    rw [N17_1Fin.part_run X hs h2]
    congr 1; ring
  have e2 : T.piece X = X.part (s * a') (X.firstTime {T.leave}) := by
    show X.part (X.firstTime {T.enter}) _ = _
    rw [← he, h1]
  have ha0 : 0 ≤ s * a' := mul_nonneg hs.1 a1.1
  have hab' : s * a' ≤ s * b' := mul_le_mul_of_nonneg_left hab hs.1
  have hb1 : s * b' ≤ 1 := (mul_le_of_le_one_right hs.1 b1.2).trans hs.2
  have htr := N15_1.trace_part X ha0 hab' hb1
  have hlt : s * a' ≤ X.firstTime {T.leave} := by rw [← h1, he]; exact hT.2.2.1.le
  have hb : s * b' ≤ X.firstTime {T.leave} := not_lt.1 fun h => hl (by
    rw [e1, htr]
    exact ⟨_, ⟨hlt, h.le⟩, N47_2Fin.first_run hT.2.1⟩)
  rw [e1, e2]
  obtain ⟨z, hz, hzS⟩ := hh
  rw [e1, htr] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  exact (thr_ext hS ha0 hb (N4_1.firstTime_mem _ _).2 ⟨t, ht, hzS⟩).1

section Limit

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

open IGBlueprint.Lib.CurveBorel in
/-- **Two curves which agree up to sets shrinking to their ends are equal.** -/
theorem eq_of_thr {c d : Curve} {p : Sph} {A : ℕ → Set Sph} (hA : ∀ n, IsClosed (A n)) (hs : ∀ V ∈ 𝓝 p, ∀ᶠ n in atTop, A n ⊆ V)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, c.run t = p → t = 1) (hd : ∀ t ∈ Icc (0 : ℝ) 1, d.run t = p → t = 1) (h : ∀ᶠ n in atTop, c.through (A n) = d.through (A n)) :
    c = d := by
  have key : ∀ {c : Curve}, (∀ t ∈ Icc (0 : ℝ) 1, c.run t = p → t = 1) → Tendsto (fun n => c.through (A n)) atTop (𝓝 c) := fun {c} hc => by
    have h1 : Tendsto (fun n => c.firstTime (A n)) atTop (𝓝 1) := by
      refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (N4_1.firstTime_mem c (A n)).2.trans_lt ha⟩
      by_cases ha0 : a < 0
      · exact Eventually.of_forall fun n => ha0.trans_le (N4_1.firstTime_mem c (A n)).1
      have hK : IsCompact (c.run '' Icc 0 a) := isCompact_Icc.image (N17_2Window.continuous_run c)
      have hp : (c.run '' Icc 0 a)ᶜ ∈ 𝓝 p := hK.isClosed.isOpen_compl.mem_nhds (by
        rintro ⟨t, ht, he⟩
        exact absurd (hc t ⟨ht.1, ht.2.trans ha.le⟩ he) (ne_of_lt (ht.2.trans_lt ha)))
      filter_upwards [hs _ hp] with n hn
      refine not_le.1 fun hle => ?_
      rcases first_or (hA n) c with h2 | h2
      · exact hn h2 ⟨_, ⟨(N4_1.firstTime_mem c (A n)).1, hle⟩, rfl⟩
      · rw [h2.1] at hle; exact absurd hle (not_le.2 ha)
    have h2 := N47_3Fin.tendsto_parts c (tendsto_const_nhds (x := (0 : ℝ))) h1
    rw [N60_4Fin.part_all] at h2
    exact h2
  exact tendsto_nhds_unique ((key hc).congr' h) (key hd)

end Limit

end IGBlueprint.Lib.N47_4Fin
