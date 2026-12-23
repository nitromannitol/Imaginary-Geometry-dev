import IGBlueprint.Lib.N79_1RulOrdTrn
import IGBlueprint.Lib.N27_4LandingAngle

/-!
# `WallStep` (step 1b of 79.1): secants of two lines which meet twice

`sec_meet`: if the line `F` passes `p` at time `a` and `q` at time `a'`, and `K` passes them at times `b` and `b'`, and if `F` up to `a` does not meet
`K` from `b'` on, then the normalized arguments of the two secants from `p` to `q` are equal. No order of the plane is needed.
`sec_half`, `sec_late`: the argument is the principal one if the past, or the future, lies on one side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulWal

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N79_1RulOrd (turn_inj)

variable {F K : ℝ → ℂ}

theorem slit_of {w : ℂ} (h : 0 ≤ w.re) (h0 : w ≠ 0) : w ∈ Complex.slitPlane := by
  rcases h.eq_or_lt with h1 | h1
  · exact Or.inr fun h2 => h0 (Complex.ext h1.symm h2)
  · exact Or.inl h1

theorem arg_cont {X : Type} [TopologicalSpace X] {S : Set X} {u : X → ℂ} (hu : ContinuousOn u S)
    (h : ∀ x ∈ S, u x ∈ Complex.slitPlane) : ContinuousOn (fun x => (u x).arg) S := fun x hx =>
  (Complex.continuousAt_arg (h x hx)).comp_continuousWithinAt (hu x hx)

theorem sec_cont (hF : ProperLine F) {X : Type} [TopologicalSpace X] {S : Set X} {u v : X → ℝ} (hu : ContinuousOn u S)
    (hv : ContinuousOn v S) (h : ∀ x ∈ S, u x < v x) : ContinuousOn (fun x => logSecants univ F (u x) (v x)) S :=
  (N29_1.logSecants_spec hF).1.1.comp (hu.prodMk hv) fun x hx => ⟨mem_univ _, mem_univ _, h x hx⟩

theorem sec_arg (hF : ProperLine F) {s t : ℝ} (h : s < t) : ArgOf (logSecants univ F s t) (F t - F s) :=
  (N29_1.logSecants_spec hF).1.2 (s, t) ⟨mem_univ _, mem_univ _, h⟩

theorem sub_ne (hF : ProperLine F) {s t : ℝ} (h : s < t) : F t - F s ≠ 0 := sub_ne_zero.2 fun e => h.ne' (hF.inj e)

/-- The argument is the principal one if the past is on the left. -/
theorem sec_half (hF : ProperLine F) {s t : ℝ} (hst : s < t) (h : ∀ r ≤ s, 0 ≤ (F t - F r).re) :
    logSecants univ F s t = (F t - F s).arg := by
  have hlt : ∀ r ∈ Iic s, r < t := fun r hr => lt_of_le_of_lt hr hst
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (S := Iic s) (f := fun r => logSecants univ F r t) (g := fun r => (F t - F r).arg)
    (B := fun r => F t - F r) isPreconnected_Iic ⟨s, self_mem_Iic⟩ (sec_cont hF continuousOn_id continuousOn_const hlt)
    (arg_cont (continuousOn_const.sub hF.cont.continuousOn) fun r hr => slit_of (h r hr) (sub_ne hF (hlt r hr)))
    (fun r hr => sec_arg hF (hlt r hr)) fun r hr => N27_3Fin.argOf_arg (sub_ne hF (hlt r hr))
  obtain ⟨r, h1, h2⟩ := (((N29_1.logSecants_spec hF).2 t).and (eventually_le_atBot s)).exists
  have h3 := hk r h2
  have h4 := hk s self_mem_Iic
  linarith

/-- A line is bounded on the right on the past of a time. -/
theorem past_le (hF : ProperLine F) (a : ℝ) : ∃ C, ∀ s ≤ a, (F s).re ≤ C := by
  obtain ⟨m, hm⟩ := eventually_atBot.1 (hF.lo.eventually (eventually_le_atBot 0))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := m) (b := a)).bddAbove_image (Complex.continuous_re.comp hF.cont).continuousOn
  refine ⟨max C 0, fun s hs => ?_⟩
  rcases le_total s m with h | h
  · exact (hm s h).trans (le_max_right _ _)
  · exact (hC ⟨s, ⟨h, hs⟩, rfl⟩).trans (le_max_left _ _)

theorem future_ge (hF : ProperLine F) (a : ℝ) : ∃ C, ∀ s, a ≤ s → C ≤ (F s).re := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hF.hi.eventually (eventually_ge_atTop 0))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := m)).bddBelow_image (Complex.continuous_re.comp hF.cont).continuousOn
  refine ⟨min C 0, fun s hs => ?_⟩
  rcases le_total m s with h | h
  · exact (min_le_right _ _).trans (hm s h)
  · exact (min_le_left _ _).trans (hC ⟨s, ⟨hs, h⟩, rfl⟩)

/-- For a late second time the argument is the principal one. -/
theorem sec_far (hF : ProperLine F) (a : ℝ) : ∀ᶠ t in atTop, a < t ∧ logSecants univ F a t = (F t - F a).arg := by
  obtain ⟨C, hC⟩ := past_le hF a
  filter_upwards [eventually_gt_atTop a, hF.hi.eventually (eventually_ge_atTop C)] with t h1 h2
  refine ⟨h1, sec_half hF h1 fun r hr => ?_⟩
  rw [Complex.sub_re, sub_nonneg]; exact (hC r hr).trans h2

/-- The argument is the principal one if the future is on the right. -/
theorem sec_late (hF : ProperLine F) {s t : ℝ} (hst : s < t) (h : ∀ r, t ≤ r → 0 ≤ (F r - F s).re) :
    logSecants univ F s t = (F t - F s).arg := by
  have hlt : ∀ r ∈ Ici t, s < r := fun r hr => lt_of_lt_of_le hst hr
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (S := Ici t) (f := fun r => logSecants univ F s r) (g := fun r => (F r - F s).arg)
    (B := fun r => F r - F s) isPreconnected_Ici ⟨t, self_mem_Ici⟩ (sec_cont hF continuousOn_const continuousOn_id hlt)
    (arg_cont (hF.cont.continuousOn.sub continuousOn_const) fun r hr => slit_of (h r hr) (sub_ne hF (hlt r hr)))
    (fun r hr => sec_arg hF (hlt r hr)) fun r hr => N27_3Fin.argOf_arg (sub_ne hF (hlt r hr))
  obtain ⟨r, h1, h2⟩ := ((sec_far hF s).and (eventually_ge_atTop t)).exists
  have h3 := hk r h2
  have h4 := hk t self_mem_Ici
  linarith [h1.2]

/-- **Two lines which meet twice have equal secants between the meetings.** -/
theorem sec_meet (hF : ProperLine F) (hK : ProperLine K) {a a' b b' : ℝ} (haa : a < a') (hbb : b < b') (h1 : F a = K b) (h2 : F a' = K b')
    (hd : ∀ s ≤ a, ∀ v, b' ≤ v → F s ≠ K v) : logSecants univ F a a' = logSecants univ K b b' := by
  set S : Set (ℝ × ℝ) := Iic a ×ˢ Ici b' with hS
  let B : ℝ × ℝ → ℂ := fun x => K x.2 - F x.1
  have hB : Continuous B := (hK.cont.comp continuous_snd).sub (hF.cont.comp continuous_fst)
  have hB0 : ∀ x ∈ S, B x ≠ 0 := fun x hx => sub_ne_zero.2 (hd x.1 hx.1 x.2 hx.2).symm
  have hSc : Convex ℝ S := (convex_Iic a).prod (convex_Ici b')
  have hc : ((a, b') : ℝ × ℝ) ∈ S := mk_mem_prod self_mem_Iic self_mem_Ici
  obtain ⟨M, hM, hMa, -⟩ := N27_4LandingAngle.exists_lift (hSc.starConvex hc) hc hB.continuousOn hB0 (N27_3Fin.argOf_arg (hB0 _ hc))
  -- where the lines are far apart
  obtain ⟨C, hC⟩ := past_le hF a
  obtain ⟨C', hC'⟩ := future_ge hK b'
  obtain ⟨v₀, hv₀⟩ := eventually_atTop.1 ((hK.hi.eventually (eventually_gt_atTop C)).and (eventually_ge_atTop b'))
  obtain ⟨s₀, hs₀⟩ := eventually_atBot.1 ((hF.lo.eventually (eventually_lt_atBot C')).and (eventually_le_atBot a))
  set R : Set (ℝ × ℝ) := Iic s₀ ×ˢ Ici b' ∪ Iic a ×ˢ Ici v₀ with hR
  have hRS : R ⊆ S := by
    rintro x (hx | hx)
    · exact ⟨le_trans (show x.1 ≤ s₀ from hx.1) (hs₀ s₀ le_rfl).2, hx.2⟩
    · exact ⟨hx.1, le_trans (hv₀ v₀ le_rfl).2 (show v₀ ≤ x.2 from hx.2)⟩
  have hRc : IsPreconnected R := IsPreconnected.union (s₀, v₀) ⟨self_mem_Iic, (hv₀ v₀ le_rfl).2⟩ ⟨(hs₀ s₀ le_rfl).2, self_mem_Ici⟩
    (isPreconnected_Iic.prod isPreconnected_Ici) (isPreconnected_Iic.prod isPreconnected_Ici)
  have hRp : ∀ x ∈ R, B x ∈ Complex.slitPlane := by
    rintro x (hx | hx)
    · left
      have h3 : (F x.1).re < C' := (hs₀ x.1 hx.1).1
      have h4 := hC' x.2 hx.2
      show 0 < (K x.2 - F x.1).re
      rw [Complex.sub_re]; linarith
    · left
      have h3 : C < (K x.2).re := (hv₀ x.2 hx.2).1
      have h4 := hC x.1 hx.1
      show 0 < (K x.2 - F x.1).re
      rw [Complex.sub_re]; linarith
  obtain ⟨m, hm⟩ := N29_13Fin.lift_const (f := M) (g := fun x => (B x).arg) (B := B) hRc ⟨(s₀, v₀), Or.inl ⟨self_mem_Iic, (hv₀ v₀ le_rfl).2⟩⟩
    (hM.mono hRS) (arg_cont hB.continuousOn hRp) (fun x hx => hMa x (hRS hx)) fun x hx => N27_3Fin.argOf_arg (hB0 x (hRS hx))
  -- along the past of the first line
  have hlt : ∀ s ∈ Iic a, s < a' := fun s hs => lt_of_le_of_lt hs haa
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (S := Iic a) (f := fun s => M (s, b')) (g := fun s => logSecants univ F s a')
    (B := fun s => B (s, b')) isPreconnected_Iic ⟨a, self_mem_Iic⟩
    (hM.comp (by fun_prop) fun s hs => ⟨hs, self_mem_Ici⟩) (sec_cont hF continuousOn_id continuousOn_const hlt)
    (fun s hs => hMa (s, b') ⟨hs, self_mem_Ici⟩) fun s hs => by
      show ArgOf _ (K b' - F s); rw [← h2]; exact sec_arg hF (hlt s hs)
  -- along the future of the second line
  have hlt' : ∀ v ∈ Ici b', b < v := fun v hv => lt_of_lt_of_le hbb hv
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const (S := Ici b') (f := fun v => M (a, v)) (g := fun v => logSecants univ K b v)
    (B := fun v => B (a, v)) isPreconnected_Ici ⟨b', self_mem_Ici⟩
    (hM.comp (by fun_prop) fun v hv => ⟨self_mem_Iic, hv⟩) (sec_cont hK continuousOn_const continuousOn_id hlt')
    (fun v hv => hMa (a, v) ⟨self_mem_Iic, hv⟩) fun v hv => by
      show ArgOf _ (K v - F a); rw [h1]; exact sec_arg hK (hlt' v hv)
  obtain ⟨s, e1, e2⟩ := (((N29_1.logSecants_spec hF).2 a').and (eventually_le_atBot s₀)).exists
  obtain ⟨v, e3, e4⟩ := ((sec_far hK b).and (eventually_ge_atTop v₀)).exists
  have hsa : s ≤ a := e2.trans (hs₀ s₀ le_rfl).2
  have hvb : b' ≤ v := (hv₀ v₀ le_rfl).2.trans e4
  have r1 := hm (s, b') (Or.inl ⟨e2, self_mem_Ici⟩)
  have r2 := hm (a, v) (Or.inr ⟨self_mem_Iic, e4⟩)
  have r3 := hk s hsa
  have r4 := hn v hvb
  have r5 := hk a self_mem_Iic
  have r6 := hn b' self_mem_Ici
  have r7 : (B (s, b')).arg = (F a' - F s).arg := by show (K b' - F s).arg = _; rw [h2]
  have r8 : (B (a, v)).arg = (K v - K b).arg := by show (K v - F a).arg = _; rw [h1]
  have hkm : k = m := turn_inj (by rw [e1] at r3; linarith)
  have hnm : n = m := turn_inj (by rw [e3.2] at r4; linarith)
  rw [hkm] at r5; rw [hnm] at r6
  linarith

end IGBlueprint.Lib.N79_1RulWal
