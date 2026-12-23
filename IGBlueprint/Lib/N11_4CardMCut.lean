import IGBlueprint.Labels
import IGBlueprint.Lib.N11_4CupMass
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N15_8FinGlue

/-!
# Node 11.4: cutting a simple curve at its two ends and putting it together again

`restore_simple` says that a simple curve is the join of its middle record and the two end pieces,
when each end piece is cut at the last visit of its set and the two end pieces do not meet. The
tool is `along_eq`: a curve which runs along `x` in increasing order is the segment of `x` between
the two end times.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory

namespace IGBlueprint.Lib.N11_4

local notation "I" => unitInterval

/-- The curve `a` runs along `x`, at the times `α`, which increase. -/
structure Along (x a : Curve) (α : ℝ → ℝ) : Prop where
  mono : StrictMonoOn α I
  cont : ContinuousOn α I
  maps : ∀ u ∈ I, α u ∈ I
  run : ∀ u ∈ I, a.run u = x.run (α u)

theorem curve_ofFun_run (a : Curve) : Curve.ofFun a.run = a := by
  rw [N1_2.ofFun_eq_ofRaw (q := a.rep) fun u => (N1_2.run_eq_rep a u).symm,
    N17_2Chart.ofRaw_rep]

theorem along_eq {x a : Curve} {α : ℝ → ℝ} (h : Along x a α) : a = x.part (α 0) (α 1) := by
  have h0 : (0 : ℝ) ∈ I := unitInterval.zero_mem
  have h1 : (1 : ℝ) ∈ I := unitInterval.one_mem
  have hpq : α 0 < α 1 := h.mono h0 h1 one_pos
  have hd : 0 < α 1 - α 0 := sub_pos.2 hpq
  set φ : ℝ → ℝ := fun u => (α u - α 0) / (α 1 - α 0) with hφ
  set F : ℝ → Sph := fun s => x.run (α 0 + (α 1 - α 0) * s) with hF
  have hFc : ContinuousOn F I := ((run_cont x).comp (by fun_prop)).continuousOn
  have hmap : ∀ u ∈ I, φ u ∈ I := by
    intro u hu
    refine ⟨div_nonneg (sub_nonneg.2 (h.mono.monotoneOn h0 hu hu.1)) hd.le, (div_le_one hd).2 ?_⟩
    exact sub_le_sub_right (h.mono.monotoneOn hu h1 hu.2) _
  have hrun : ∀ u ∈ I, a.run u = (F ∘ φ) u := by
    intro u hu
    rw [h.run u hu]
    simp only [F, φ, Function.comp]
    congr 1
    field_simp
    ring
  calc a = Curve.ofFun a.run := (curve_ofFun_run a).symm
    _ = Curve.ofFun (F ∘ φ) := N5_2.ofFun_congr hrun
    _ = Curve.ofFun F := by
      refine N5_2.ofFun_comp hFc hmap ((h.cont.sub continuousOn_const).div_const _)
        (fun u hu v hv huv => ?_) (by simp [φ]) (by simp [φ, hd.ne'])
      exact div_le_div_of_nonneg_right (sub_le_sub_right (h.mono.monotoneOn hu hv huv) _) hd.le
    _ = x.part (α 0) (α 1) := rfl

theorem along_part {x : Curve} (hx : x.Simple) {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q) :
    ∃ α, Along x (x.part p q) α ∧ α 0 = p ∧ α 1 = q := by
  obtain ⟨ψ, hψ, -, hrun⟩ := part_run hx hp hq hpq.ne
  refine ⟨fun u => p + (q - p) * ψ u, ⟨?_, ?_, ?_, hrun⟩, by simp [hψ.zero], by simp [hψ.one]⟩
  · intro u hu v hv huv
    have := mul_lt_mul_of_pos_left (hψ.mono hu hv huv) (sub_pos.2 hpq)
    linarith
  · exact continuousOn_const.add (continuousOn_const.mul hψ.cont)
  · intro u hu
    have h := hψ.maps hu
    refine ⟨add_nonneg hp.1 (mul_nonneg (sub_pos.2 hpq).le h.1), ?_⟩
    have := mul_le_of_le_one_right (sub_pos.2 hpq).le h.2
    linarith [hq.2]

theorem along_join {x a b : Curve} (hx : x.Simple) {α β : ℝ → ℝ} (ha : Along x a α)
    (hb : Along x b β) (hab : α 1 = β 0) :
    ∃ γ, Along x (a.join b) γ ∧ γ 0 = α 0 ∧ γ 1 = β 1 := by
  set γ : ℝ → ℝ := fun t => α (min (2 * t) 1) + β (max (2 * t - 1) 0) - β 0 with hγ
  have m1 : ∀ t ∈ I, min (2 * t) 1 ∈ I := fun t ht =>
    ⟨le_min (by linarith [ht.1]) zero_le_one, min_le_right _ _⟩
  have m2 : ∀ t ∈ I, max (2 * t - 1) 0 ∈ I := fun t ht =>
    ⟨le_max_right _ _, max_le (by linarith [ht.2]) zero_le_one⟩
  have low : ∀ t ∈ I, t ≤ 1 / 2 → γ t = α (2 * t) := by
    intro t ht h
    simp only [γ, min_eq_left (show 2 * t ≤ 1 by linarith),
      max_eq_right (show 2 * t - 1 ≤ 0 by linarith)]
    ring
  have high : ∀ t ∈ I, ¬ t ≤ 1 / 2 → γ t = β (2 * t - 1) := by
    intro t ht h
    simp only [γ, min_eq_right (show 1 ≤ 2 * t by linarith),
      max_eq_left (show 0 ≤ 2 * t - 1 by linarith), hab]
    ring
  have hmono : StrictMonoOn γ I := by
    intro u hu v hv huv
    have e1 := ha.mono.monotoneOn (m1 u hu) (m1 v hv) (min_le_min_right _ (by linarith))
    have e2 := hb.mono.monotoneOn (m2 u hu) (m2 v hv) (max_le_max_right _ (by linarith))
    by_cases h : u < 1 / 2
    · have := ha.mono (m1 u hu) (m1 v hv)
        (lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
          (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
      simp only [γ]
      linarith
    · have := hb.mono (m2 u hu) (m2 v hv)
        (lt_of_lt_of_le (max_lt (by linarith : 2 * u - 1 < 2 * v - 1) (by linarith))
          (le_max_left _ _))
      simp only [γ]
      linarith
  have hcont : ContinuousOn γ I := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
    · exact ha.cont.comp (by fun_prop : Continuous fun t : ℝ => min (2 * t) 1).continuousOn m1
    · exact hb.cont.comp (by fun_prop : Continuous fun t : ℝ => max (2 * t - 1) 0).continuousOn m2
  have hmaps : ∀ t ∈ I, γ t ∈ I := by
    intro t ht
    by_cases h : t ≤ 1 / 2
    · rw [low t ht h]
      exact ha.maps _ ⟨by linarith [ht.1], by linarith⟩
    · rw [high t ht h]
      exact hb.maps _ ⟨by linarith, by linarith [ht.2]⟩
  have hF : ContinuousOn (fun t => x.run (γ t)) I := (run_cont x).comp_continuousOn hcont
  have hi : InjOn (fun t => x.run (γ t)) I := fun u hu v hv e =>
    hmono.injOn hu hv (hx (hmaps u hu) (hmaps v hv) e)
  obtain ⟨χ, hχ, hrun⟩ := N29_7Fin.run_ofFun hF hi
  have e : a.join b = Curve.ofFun fun t => x.run (γ t) := by
    refine N5_2.ofFun_congr fun t ht => ?_
    by_cases h : t ≤ 1 / 2
    · rw [if_pos h, low t ht h, ha.run _ ⟨by linarith [ht.1], by linarith⟩]
    · rw [if_neg h, high t ht h, hb.run _ ⟨by linarith, by linarith [ht.2]⟩]
  refine ⟨γ ∘ χ, ⟨hmono.comp hχ.mono hχ.maps, hcont.comp hχ.cont hχ.maps,
    fun u hu => hmaps _ (hχ.maps hu), fun u hu => by rw [e]; exact hrun u hu⟩, ?_, ?_⟩
  · rw [Function.comp, hχ.zero, low 0 unitInterval.zero_mem (by norm_num), mul_zero]
  · rw [Function.comp, hχ.one, high 1 unitInterval.one_mem (by norm_num)]
    norm_num

/-! ## The last visit of a set -/

/-- `θ` is the last time at which `a` is in `Z`, and it is not an end of the curve. -/
structure LastIn (a : Curve) (Z : Region) (θ : ℝ) : Prop where
  mem : θ ∈ Ioo (0 : ℝ) 1
  hit : a.run θ ∈ Z
  out : ∀ u ∈ Ioc θ 1, a.run u ∉ Z

theorem exists_lastIn {a : Curve} {Z : Region} (hZ : IsClosed Z) (hm : ∃ u ∈ I, a.run u ∈ Z)
    (h0 : a.run 0 ∉ Z) (h1 : a.run 1 ∉ Z) : ∃ θ, LastIn a Z θ := by
  set S : Set ℝ := I ∩ a.run ⁻¹' Z with hS
  have hc : IsCompact S := isCompact_Icc.inter_right (hZ.preimage (run_cont a))
  have hn : S.Nonempty := hm
  have h := hc.sSup_mem hn
  refine ⟨sSup S, ⟨?_, h.2, fun u hu hZu => ?_⟩⟩
  · refine ⟨lt_of_le_of_ne h.1.1 fun e => h0 (e ▸ h.2), lt_of_le_of_ne h.1.2 fun e => h1 (e ▸ h.2)⟩
  · exact not_lt.2 (le_csSup hc.bddAbove ⟨⟨h.1.1.trans hu.1.le, hu.2⟩, hZu⟩) hu.1

/-- The reversed curve, on its own clock. -/
theorem rev_clock {a : Curve} (ha : a.Simple) :
    ∃ ψ, N29_7Fin.Clock ψ ∧ a.rev.Simple ∧ ∀ u ∈ I, a.rev.run u = a.run (1 - ψ u) := by
  obtain ⟨ψ, hψ, hs, hrun⟩ := part_run ha unitInterval.one_mem unitInterval.zero_mem one_ne_zero
  refine ⟨ψ, hψ, hs, fun u hu => ?_⟩
  rw [show a.rev = a.part 1 0 from rfl, hrun u hu]
  ring_nf

theorem symm_mem {u : ℝ} (hu : u ∈ I) : 1 - u ∈ I := ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩

/-- A segment of the reversed curve, read backwards, runs along the curve. -/
theorem along_rev_part {a : Curve} (ha : a.Simple) {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I)
    (hpq : p < q) {ψ : ℝ → ℝ} (hψ : N29_7Fin.Clock ψ) (hs : a.rev.Simple)
    (hrun : ∀ u ∈ I, a.rev.run u = a.run (1 - ψ u)) :
    ∃ α, Along a (a.rev.part p q).rev α ∧ α 0 = 1 - ψ q ∧ α 1 = 1 - ψ p := by
  obtain ⟨β, hβ, b0, b1⟩ := along_part hs hp hq hpq
  obtain ⟨χ, hχ, -, hrun2⟩ := rev_clock (part_run hs hp hq hpq.ne).choose_spec.2.1
  refine ⟨fun u => 1 - ψ (β (1 - χ u)), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u hu v hv huv
    have h1 : 1 - χ v < 1 - χ u := sub_lt_sub_left (hχ.mono hu hv huv) _
    have h2 := hβ.mono (symm_mem (hχ.maps hv)) (symm_mem (hχ.maps hu)) h1
    have h3 := hψ.mono (hβ.maps _ (symm_mem (hχ.maps hv))) (hβ.maps _ (symm_mem (hχ.maps hu))) h2
    exact sub_lt_sub_left h3 _
  · have h1 : ContinuousOn (fun u => 1 - χ u) I := continuousOn_const.sub hχ.cont
    have h2 := hβ.cont.comp h1 fun u hu => symm_mem (hχ.maps hu)
    exact continuousOn_const.sub
      (hψ.cont.comp h2 fun u hu => hβ.maps _ (symm_mem (hχ.maps hu)))
  · exact fun u hu => symm_mem (hψ.maps (hβ.maps _ (symm_mem (hχ.maps hu))))
  · intro u hu
    have h := symm_mem (hχ.maps hu)
    rw [hrun2 u hu, hβ.run _ h, hrun _ (hβ.maps _ h)]
  · simp only [hχ.zero, sub_zero, b1]
  · simp only [hχ.one, sub_self, b0]

/-- The end piece which `cutTo` produces is the segment up to the last visit. -/
theorem cut_eq {a : Curve} (ha : a.Simple) {Z : Region} {θ : ℝ} (h : LastIn a Z θ) :
    (a.rev.after (a.rev.through Z)).rev = a.part 0 θ := by
  obtain ⟨ψ, hψ, hs, hrun⟩ := rev_clock ha
  have hθ : θ ∈ I := Ioo_subset_Icc_self h.mem
  obtain ⟨τ, hτ, eτ⟩ : 1 - θ ∈ ψ '' I := by
    have := intermediate_value_Icc zero_le_one hψ.cont
    rw [hψ.zero, hψ.one] at this
    exact this (symm_mem hθ)
  have ef : a.rev.firstTime Z = τ := by
    have hmem : τ ∈ insert 1 {t | t ∈ I ∧ a.rev.run t ∈ Z} := by
      refine Or.inr ⟨hτ, ?_⟩
      rw [hrun τ hτ, eτ, sub_sub_cancel]
      exact h.hit
    have hlow : τ ∈ lowerBounds (insert 1 {t | t ∈ I ∧ a.rev.run t ∈ Z}) := by
      rintro t (rfl | ⟨ht, hZt⟩)
      · exact hτ.2
      · by_contra hlt
        have h1 := hψ.mono ht hτ (not_le.1 hlt)
        rw [hrun t ht] at hZt
        exact h.out _ ⟨by linarith, sub_le_self _ (hψ.maps ht).1⟩ hZt
    exact IsLeast.csInf_eq ⟨hmem, hlow⟩
  have hτ1 : τ < 1 := lt_of_le_of_ne hτ.2 fun e => by
    rw [e, hψ.one] at eτ
    linarith [h.mem.1]
  rw [show a.rev.through Z = a.rev.part 0 τ by rw [Curve.through, ef], after_of_simple hs hτ]
  obtain ⟨α, hα, a0, a1⟩ := along_rev_part ha hτ unitInterval.one_mem hτ1 hψ hs hrun
  rw [along_eq hα, a0, a1, hψ.one, eτ, sub_self, sub_sub_cancel]

/-- **The curve is restored from its record.** -/
theorem restore_simple {x : Curve} (hx : x.Simple) (g : PairOfCuts) (θ : End → ℝ)
    (h : ∀ e, LastIn (e.outward x) (g e) (θ e))
    (hsep : ∀ u ∈ Icc 0 (θ .bottom), ∀ v ∈ Icc 0 (θ .top), x.run u ≠ x.rev.run v) :
    restoreCurve (x.betweenCuts g) (x.ends g) = x := by
  obtain ⟨ψ, hψ, hs, hrun⟩ := rev_clock hx
  set s := θ .bottom with es
  set r := θ .top with er
  have hb : LastIn x (g .bottom) s := h .bottom
  have ht : LastIn x.rev (g .top) r := h .top
  have hr : r ∈ I := Ioo_subset_Icc_self ht.mem
  have hsI : s ∈ I := Ioo_subset_Icc_self hb.mem
  set t := 1 - ψ r with et
  have htI : t ∈ I := symm_mem (hψ.maps hr)
  have hst : s < t := by
    by_contra hn
    exact hsep t ⟨htI.1, not_lt.1 hn⟩ r ⟨hr.1, le_rfl⟩ (hrun r hr).symm
  have ht1 : t < 1 := by
    have := hψ.mono unitInterval.zero_mem hr ht.mem.1
    rw [hψ.zero] at this
    exact sub_lt_self _ this
  have eb : x.ends g .bottom = x.part 0 s := cut_eq hx hb
  have eu : x.ends g .top = x.rev.part 0 r := cut_eq hs ht
  have em : x.betweenCuts g = x.part s t := by
    unfold Curve.betweenCuts Curve.between
    rw [eb, eu, N1_1J.part_finish, N1_1J.part_finish, hrun r hr,
      N15_8Fin.firstTime_run hx hsI, N15_8Fin.firstTime_run hx htI]
  have er' : (x.rev.part 0 r).rev = x.part t 1 := by
    obtain ⟨α, hα, a0, a1⟩ := along_rev_part hx unitInterval.zero_mem hr ht.mem.1 hψ hs hrun
    rw [along_eq hα, a0, a1, hψ.zero, sub_zero]
  obtain ⟨α1, h1, p0, p1⟩ := along_part hx unitInterval.zero_mem hsI hb.mem.1
  obtain ⟨α2, h2, q0, q1⟩ := along_part hx hsI htI hst
  obtain ⟨α3, h3, r0, r1⟩ := along_part hx htI unitInterval.one_mem ht1
  obtain ⟨γ, hγ, g0, g1⟩ := along_join hx h1 h2 (p1.trans q0.symm)
  obtain ⟨δ, hδ, d0, d1⟩ := along_join hx hγ h3 (by rw [g1, q1, r0])
  unfold restoreCurve
  rw [em, eb, eu, er', along_eq hδ, d0, d1, g0, p0, r1, N1_1.part_zero_one]

end IGBlueprint.Lib.N11_4
