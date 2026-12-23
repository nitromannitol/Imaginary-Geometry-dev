import IGBlueprint.Lib.N79_1RulWalTur

/-!
# `DiskTurn` (step 1b of 79.1): the turn of a line which enters a disk

`sec_share`: the past of a line `P` seen from a later point of another line `F` through the same point.
`entrance_turn`: a line `P` enters the image of a chart `f` at `f 0`, where the lower wall `F` of the image begins too. Then the secant of `P` from the entrance to
a point `f z` has the argument `T 0 z + arg z`, with no further whole turn.
`path_turn`: the same for all secants of `P` along a path in the half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N79_1RulDtn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N79_1RulOrd (turn_inj)
open IGBlueprint.Lib.N79_1RulWal

/-- **Two lines through one point.** The normalized argument of the past of `F`, seen from the later point `K b'` of the line `K`, ends at the normalized argument
of the secant of `K`. -/
theorem sec_share {F K : ℝ → ℂ} (hF : ProperLine F) (hK : ProperLine K) {a b b' : ℝ} (hbb : b < b') (h1 : F a = K b)
    (hd : ∀ s ≤ a, ∀ v, b' ≤ v → F s ≠ K v) : ∃ N : ℝ → ℝ, ContinuousOn N (Iic a) ∧ (∀ s ∈ Iic a, ArgOf (N s) (K b' - F s)) ∧
      (∀ᶠ s in atBot, N s = (K b' - F s).arg) ∧ N a = logSecants univ K b b' := by
  set S : Set (ℝ × ℝ) := Iic a ×ˢ Ici b' with hS
  let B : ℝ × ℝ → ℂ := fun x => K x.2 - F x.1
  have hB : Continuous B := (hK.cont.comp continuous_snd).sub (hF.cont.comp continuous_fst)
  have hB0 : ∀ x ∈ S, B x ≠ 0 := fun x hx => sub_ne_zero.2 (hd x.1 hx.1 x.2 hx.2).symm
  have hSc : Convex ℝ S := (convex_Iic a).prod (convex_Ici b')
  have hc : ((a, b') : ℝ × ℝ) ∈ S := mk_mem_prod self_mem_Iic self_mem_Ici
  obtain ⟨M, hM, hMa, -⟩ := N27_4LandingAngle.exists_lift (hSc.starConvex hc) hc hB.continuousOn hB0 (N27_3Fin.argOf_arg (hB0 _ hc))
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
  have hlt' : ∀ v ∈ Ici b', b < v := fun v hv => lt_of_lt_of_le hbb hv
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const (S := Ici b') (f := fun v => M (a, v)) (g := fun v => logSecants univ K b v)
    (B := fun v => B (a, v)) isPreconnected_Ici ⟨b', self_mem_Ici⟩
    (hM.comp (by fun_prop) fun v hv => ⟨self_mem_Iic, hv⟩) (sec_cont hK continuousOn_const continuousOn_id hlt')
    (fun v hv => hMa (a, v) ⟨self_mem_Iic, hv⟩) fun v hv => by
      show ArgOf _ (K v - F a); rw [h1]; exact sec_arg hK (hlt' v hv)
  obtain ⟨v, e3, e4⟩ := ((sec_far hK b).and (eventually_ge_atTop v₀)).exists
  have hvb : b' ≤ v := (hv₀ v₀ le_rfl).2.trans e4
  have r2 := hm (a, v) (Or.inr ⟨self_mem_Iic, e4⟩)
  have r4 := hn v hvb
  have r8 : (B (a, v)).arg = (K v - K b).arg := by show (K v - F a).arg = _; rw [h1]
  have hnm : n = m := turn_inj (by rw [e3.2] at r4; linarith)
  have arg_sub : ∀ x ∈ S, ArgOf (M x - fullTurn * m) (B x) := fun x hx => by
    have h5 := N27_3Fin.argOf_add_turn (hMa x hx) (-m)
    convert h5 using 1; unfold fullTurn; push_cast; ring
  refine ⟨fun s => M (s, b') - fullTurn * m, (hM.comp (f := fun s : ℝ => (s, b')) (by fun_prop) fun s hs => ⟨hs, self_mem_Ici⟩).sub continuousOn_const,
    fun s hs => arg_sub (s, b') ⟨hs, self_mem_Ici⟩, ?_, ?_⟩
  · filter_upwards [eventually_le_atBot s₀] with s hs
    have := hm (s, b') (Or.inl ⟨hs, self_mem_Ici⟩)
    show M (s, b') - _ = (B (s, b')).arg
    rw [this]; ring
  · have := hn b' self_mem_Ici
    rw [hnm] at this
    show M (a, b') - _ = _
    rw [this]; ring

variable {f : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {F P : ℝ → ℂ} {a a' σ₀ : ℝ} {τ : ℝ → ℝ}

/-- **The secants from the entrance.** -/
theorem entrance_turn (hf : ContinuousOn f (closure H)) (hi : InjOn f (closure H)) (hT : PairLift (closure H) f T)
    (hre : ∀ z ∈ closure H, 0 ≤ (f z).re) (hF : ProperLine F) (hP : ProperLine P) (ha : P σ₀ = f 0) {v₁ : ℝ} (hv : a < v₁) (h0 : F a = f 0)
    (hv₁ : F v₁ = f 1) (hsec : logSecants univ F a v₁ = T 0 1) (s1 : ∀ r ≤ σ₀, ∀ v, a < v → P r ≠ F v)
    (s2 : ∀ r < σ₀, ∀ z ∈ closure H, P r ≠ f z) {z : ℂ} (hz : z ∈ closure H) (hz0 : z ≠ 0) {u : ℝ} (hu : σ₀ < u) (hu' : P u = f z) :
    logSecants univ P σ₀ u = T 0 z + z.arg := by
  set Q : Set ℂ := {w | w.im ∈ Icc 0 π} with hQ
  have hQc : Convex ℝ Q := (convex_Icc (0:ℝ) π).is_linear_preimage Complex.imLm.isLinear
  have hexp : ∀ w ∈ Q, Complex.exp w ∈ closure H := fun w hw => mem_cl.2 (by
    rw [Complex.exp_im]; exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc hw))
  have h0C : (0 : ℂ) ∈ closure H := mem_cl.2 le_rfl
  have h0Q : (0 : ℂ) ∈ Q := ⟨le_rfl, Real.pi_pos.le⟩
  set S : Set (ℝ × ℂ) := Iic σ₀ ×ˢ Q with hS
  let B : ℝ × ℂ → ℂ := fun x => f (Complex.exp x.2) - P x.1
  have hB : ContinuousOn B S := (hf.comp (Complex.continuous_exp.comp continuous_snd).continuousOn fun x hx => hexp _ hx.2).sub
    (hP.cont.comp continuous_fst).continuousOn
  have hB0 : ∀ x ∈ S, B x ≠ 0 := fun x hx => sub_ne_zero.2 (by
    rcases lt_or_eq_of_le (show x.1 ≤ σ₀ from hx.1) with h | h
    · exact (s2 _ h _ (hexp _ hx.2)).symm
    · rw [h, ha]; exact fun e => Complex.exp_ne_zero _ (hi (hexp _ hx.2) h0C e))
  have hc : ((σ₀, 0) : ℝ × ℂ) ∈ S := ⟨self_mem_Iic, h0Q⟩
  obtain ⟨M, hM, hMa, -⟩ := N27_4LandingAngle.exists_lift (((convex_Iic σ₀).prod hQc).starConvex hc) hc hB hB0 (N27_3Fin.argOf_arg (hB0 _ hc))
  obtain ⟨r₀, hr₀⟩ := eventually_atBot.1 ((hP.lo.eventually (eventually_lt_atBot 0)).and (eventually_le_atBot σ₀))
  set R : Set (ℝ × ℂ) := Iic r₀ ×ˢ Q with hR
  have hRS : R ⊆ S := fun x hx => ⟨le_trans (show x.1 ≤ r₀ from hx.1) (hr₀ r₀ le_rfl).2, hx.2⟩
  obtain ⟨m, hm⟩ := N29_13Fin.lift_const (f := M) (g := fun x => (B x).arg) (B := B) (isPreconnected_Iic.prod hQc.isPreconnected)
    ⟨(r₀, 0), ⟨self_mem_Iic, h0Q⟩⟩ (hM.mono hRS) (arg_cont (hB.mono hRS) fun x hx => Or.inl (by
      have h3 : (P x.1).re < 0 := (hr₀ x.1 hx.1).1
      have h4 := hre _ (hexp _ hx.2)
      show 0 < (f (Complex.exp x.2) - P x.1).re
      rw [Complex.sub_re]; linarith)) (fun x hx => hMa x (hRS hx)) fun x hx => N27_3Fin.argOf_arg (hB0 x (hRS hx))
  -- along the past of the line, seen from the image of `exp w`
  have past : ∀ w ∈ Q, ∀ N : ℝ → ℝ, ContinuousOn N (Iic σ₀) → (∀ s ∈ Iic σ₀, ArgOf (N s) (f (Complex.exp w) - P s)) →
      (∀ᶠ s in atBot, N s = (f (Complex.exp w) - P s).arg) → M (σ₀, w) = N σ₀ + fullTurn * m := by
    intro w hw N h1 h2 h3
    obtain ⟨k, hk⟩ := N29_13Fin.lift_const (S := Iic σ₀) (f := fun s => M (s, w)) (g := N) (B := fun s => B (s, w)) isPreconnected_Iic
      ⟨σ₀, self_mem_Iic⟩ (hM.comp (by fun_prop) fun s hs => ⟨hs, hw⟩) h1 (fun s hs => hMa (s, w) ⟨hs, hw⟩) h2
    obtain ⟨s, e1, e2⟩ := (h3.and (eventually_le_atBot r₀)).exists
    have r1 := hk s (e2.trans (hr₀ r₀ le_rfl).2)
    have r2 := hm (s, w) ⟨e2, hw⟩
    have hkm : k = m := turn_inj (by
      have r3 : (B (s, w)).arg = (f (Complex.exp w) - P s).arg := rfl
      linarith)
    rw [← hkm]; exact hk σ₀ self_mem_Iic
  -- the wall
  obtain ⟨N, n1, n2, n3, n4⟩ := sec_share hP hF hv (ha.trans h0.symm) fun s hs v hv' => s1 s hs v (hv.trans_le hv')
  rw [hv₁, ← Complex.exp_zero] at n2
  have w1 := past 0 h0Q N n1 n2 (by rw [hv₁, ← Complex.exp_zero] at n3; exact n3)
  -- the point
  have hlog : Complex.log z ∈ Q := by
    show (Complex.log z).im ∈ Icc 0 π
    rw [Complex.log_im]; exact ⟨Complex.arg_nonneg_iff.2 (mem_cl.1 hz), Complex.arg_le_pi z⟩
  have w2 := past (Complex.log z) hlog (fun s => logSecants univ P s u)
    (sec_cont (u := fun s => s) (v := fun _ => u) (S := Iic σ₀) hP continuousOn_id continuousOn_const fun s hs => lt_of_le_of_lt hs hu)
    (fun s (hs : s ≤ σ₀) => by rw [Complex.exp_log hz0, ← hu']; exact sec_arg hP (lt_of_le_of_lt hs hu))
    (by rw [Complex.exp_log hz0, ← hu']; exact (N29_1.logSecants_spec hP).2 u)
  -- on the half-plane
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const (S := Q) (f := fun w => M (σ₀, w)) (g := fun w => T 0 (Complex.exp w) + w.im) (B := fun w => B (σ₀, w))
    hQc.isPreconnected ⟨0, h0Q⟩ (hM.comp (by fun_prop) fun w hw => ⟨self_mem_Iic, hw⟩)
    ((hT.1.comp (f := fun w : ℂ => ((0 : ℂ), Complex.exp w)) (by fun_prop) fun w hw => ⟨h0C, hexp w hw, (Complex.exp_ne_zero w).symm⟩).add
      Complex.continuous_im.continuousOn)
    (fun w hw => hMa (σ₀, w) ⟨self_mem_Iic, hw⟩) fun w hw => by
      have h1 := (hT.2 0 h0C _ (hexp w hw) (Complex.exp_ne_zero w).symm).1
      have h2 : ArgOf w.im (Complex.exp w) := ⟨Complex.exp_ne_zero w, by rw [Complex.norm_exp]; exact (by
        unfold cis; rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im])⟩
      have h3 := N29_1.argOf_product h1 h2
      rw [sub_zero, div_mul_cancel₀ _ (Complex.exp_ne_zero w)] at h3
      show ArgOf _ (f _ - P σ₀); rw [ha]; exact h3
  have u1 := hn 0 h0Q
  have u2 := hn _ hlog
  simp only [Complex.exp_zero, Complex.zero_im, add_zero] at u1
  simp only [Complex.exp_log hz0, Complex.log_im] at u2
  have hnm : n = m := turn_inj (by linarith)
  rw [hnm] at u2
  linarith

/-- **All secants along a path.** -/
theorem path_turn (hf : ContinuousOn f (closure H)) (hT : PairLift (closure H) f T)
    (hP : ProperLine P) {X : ℝ≥0 → ℂ} {t : ℝ≥0} (hX : Continuous X) (hXi : Function.Injective X) (hXH : ∀ s, X s ∈ closure H) (hX0 : X 0 = 0)
    (ha : P σ₀ = f 0) (h0 : ∀ z ∈ closure H, z ≠ 0 → ∀ u, σ₀ < u → P u = f z → logSecants univ P σ₀ u = T 0 z + z.arg)
    {σ : ℝ≥0 → ℝ} (hσ : ∀ s ∈ Ioo 0 t, P (σ s) = f (X s)) (hσm : StrictMonoOn σ (Ioo 0 t)) {S : ℝ≥0 → ℝ≥0 → ℝ}
    (hS : ContinuousOn (Function.uncurry S) {q | q.1 < q.2 ∧ q.2 ≤ t}) (hSa : ∀ s u : ℝ≥0, s < u → u ≤ t → ArgOf (S s u) (X u - X s))
    (hS0 : ∀ u : ℝ≥0, 0 < u → u ≤ t → S 0 u = (X u).arg) {s u : ℝ≥0} (hs : s ∈ Ioo 0 t) (hu : u ∈ Ioo 0 t) (hsu : s < u) :
    logSecants univ P (σ s) (σ u) = T (X s) (X u) + S s u := by
  have ht : 0 < t := hs.1.trans hs.2
  -- the times on the line, also at the entrance
  let ρ : ℝ≥0 → ℝ := fun s => Function.invFun P (f (X s))
  have inv : ∀ r, Function.invFun P (P r) = r := Function.leftInverse_invFun hP.inj
  have ρ0 : ρ 0 = σ₀ := by show Function.invFun P (f (X 0)) = _; rw [hX0, ← ha, inv]
  have ρσ : ∀ s ∈ Ioo 0 t, ρ s = σ s := fun s hs => by show Function.invFun P (f (X s)) = _; rw [← hσ s hs, inv]
  have hran : ∀ s ∈ Ico 0 t, f (X s) ∈ range P := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, hX0, ← ha]; exact ⟨_, rfl⟩
    · rw [← hσ s ⟨h, hs.2⟩]; exact ⟨_, rfl⟩
  have ρP : ∀ s ∈ Ico 0 t, P (ρ s) = f (X s) := fun s hs => Function.invFun_eq (hran s hs)
  have ρc : ContinuousOn ρ (Ico 0 t) := (N29_1.continuousOn_time hP).comp (hf.comp hX.continuousOn fun s _ => hXH s) hran
  have ρm : ∀ s u : ℝ≥0, s < u → u < t → ρ s < ρ u := fun s u h1 h2 => by
    rcases (show (0:ℝ≥0) ≤ s from bot_le).eq_or_lt with h | h
    · subst h
      obtain ⟨v, hv0, hvu⟩ := exists_between h1
      have h3 : ρ v < ρ u := by rw [ρσ v ⟨hv0, hvu.trans h2⟩, ρσ u ⟨h1, h2⟩]; exact hσm ⟨hv0, hvu.trans h2⟩ ⟨h1, h2⟩ hvu
      refine lt_of_le_of_lt ?_ h3
      have h4 : Tendsto ρ (𝓝[Ioo 0 v] 0) (𝓝 (ρ 0)) := (ρc 0 ⟨le_rfl, ht⟩).mono fun r hr => ⟨hr.1.le, hr.2.trans (hvu.trans h2)⟩
      have : (𝓝[Ioo 0 v] (0:ℝ≥0)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hv0.ne]; exact ⟨le_rfl, hv0.le⟩
      refine le_of_tendsto h4 (eventually_nhdsWithin_of_forall fun r hr => ?_)
      rw [ρσ r ⟨hr.1, hr.2.trans (hvu.trans h2)⟩, ρσ v ⟨hv0, hvu.trans h2⟩]
      exact (hσm ⟨hr.1, hr.2.trans (hvu.trans h2)⟩ ⟨hv0, hvu.trans h2⟩ hr.2).le
    · rw [ρσ s ⟨h, h1.trans h2⟩, ρσ u ⟨h.trans h1, h2⟩]; exact hσm ⟨h, h1.trans h2⟩ ⟨h.trans h1, h2⟩ h1
  set D : Set ℝ≥0 := Ico 0 u with hD
  have hDt : ∀ r ∈ D, r < t := fun r hr => hr.2.trans hu.2
  have hne : ∀ r ∈ D, X r ≠ X u := fun r hr e => hr.2.ne (hXi e)
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (S := D) (f := fun r => logSecants univ P (ρ r) (ρ u)) (g := fun r => T (X r) (X u) + S r u)
    (B := fun r => f (X u) - f (X r)) isPreconnected_Ico ⟨0, le_rfl, hu.1⟩
    (sec_cont hP (ρc.mono fun r hr => ⟨hr.1, hDt r hr⟩) continuousOn_const fun r hr => ρm r u hr.2 hu.2)
    ((hT.1.comp (f := fun r => (X r, X u)) (by fun_prop) fun r hr => ⟨hXH r, hXH u, hne r hr⟩).add
      (hS.comp (f := fun r => (r, u)) (by fun_prop) fun r hr => ⟨hr.2, hu.2.le⟩))
    (fun r hr => by rw [← ρP u ⟨hu.1.le, hu.2⟩, ← ρP r ⟨hr.1, hDt r hr⟩]; exact sec_arg hP (ρm r u hr.2 hu.2)) fun r hr => by
      have h1 := N29_1.argOf_product (hT.2 _ (hXH r) _ (hXH u) (hne r hr)).1 (hSa r u hr.2 hu.2.le)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.2 (hne r hr).symm)] at h1
  have e0 := hk 0 ⟨le_rfl, hu.1⟩
  have hu0 : X u ≠ 0 := fun h => hu.1.ne' (hXi (h.trans hX0.symm))
  rw [ρ0, hX0, hS0 u hu.1 hu.2.le, h0 (X u) (hXH u) hu0 (ρ u) (by rw [← ρ0]; exact ρm 0 u hu.1 hu.2) (ρP u ⟨hu.1.le, hu.2⟩)] at e0
  have hk0 : k = 0 := turn_inj (by push_cast; linarith)
  have e1 := hk s ⟨hs.1.le, hsu⟩
  simp only [ρσ s hs, ρσ u hu, hk0] at e1
  rw [e1]; simp

end IGBlueprint.Lib.N79_1RulDtn

#print axioms IGBlueprint.Lib.N79_1RulDtn.entrance_turn
#print axioms IGBlueprint.Lib.N79_1RulDtn.path_turn
