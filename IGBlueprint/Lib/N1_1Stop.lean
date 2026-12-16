import IGBlueprint.Lib.N37_3MC

/-!
# Node 1.1, step 1: intrinsic stops at clock levels

The restart statement is used at the stops `clockStop ℓ` (IG.tex 199-201): cut a curve at the first
time its clock reaches the level `ℓ`. The constant-clock representative of the prefix
`c.part 0 s` is `u ↦ c.rep (s u)` (`rep_part`), so the total clock of the prefix is `s` times the
total clock of `c` (`Lc_part`). Hence the cut at level `ℓ` depends only on the prefix, and the
stop is valid (`clockStop_valid`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N1_1

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable
  IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-- The time `s u`. -/
def scaleI (s u : I) : I := ⟨(s : ℝ) * u, unitInterval.mul_mem s.2 u.2⟩

/-- The raw curve `u ↦ p (s u)`. -/
def scaleRaw (p : RawCurve) (s : I) : RawCurve :=
  ⟨fun u => p (scaleI s u),
    p.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)⟩

theorem tvSet_scale (p : RawCurve) {s : I} (hs : 0 < (s : ℝ)) (u : I) (δ : ℝ) :
    tvSet (scaleRaw p s) u δ = tvSet p (scaleI s u) δ := by
  ext r
  constructor
  · rintro ⟨n, v, hv, h0, hn, rfl⟩
    refine ⟨n, fun i => scaleI s (v i), fun i j hij => ?_, ?_, ?_, rfl⟩
    · show (s : ℝ) * v i ≤ s * v j
      exact mul_le_mul_of_nonneg_left (hv hij) s.2.1
    · show scaleI s (v 0) = 0
      rw [h0]
      exact Subtype.ext (mul_zero _)
    · show scaleI s (v n) = scaleI s u
      rw [hn]
  · rintro ⟨n, w, hw, h0, hn, rfl⟩
    have hwv : ∀ i, 0 ≤ (w i : ℝ) / s := fun i => div_nonneg (w i).2.1 hs.le
    let v : ℕ → I := fun i =>
      ⟨min ((w i : ℝ) / s) u, le_min (hwv i) u.2.1, (min_le_right _ _).trans u.2.2⟩
    have hsv : ∀ i ≤ n, scaleI s (v i) = w i := fun i hi => by
      apply Subtype.ext
      show (s : ℝ) * min ((w i : ℝ) / s) u = w i
      have h2 : (w i : ℝ) ≤ (s : ℝ) * u := by
        have := hw hi
        rw [hn] at this
        exact this
      have hle : (w i : ℝ) / s ≤ u := by
        rw [div_le_iff₀ hs, mul_comm]
        exact h2
      rw [min_eq_left hle]
      field_simp
    refine ⟨n, v, fun i j hij => ?_, ?_, ?_, ?_⟩
    · show min ((w i : ℝ) / s) u ≤ min ((w j : ℝ) / s) u
      exact min_le_min_right _ (div_le_div_of_nonneg_right (hw hij) hs.le)
    · apply Subtype.ext
      show min ((w 0 : ℝ) / s) u = 0
      rw [h0, Set.Icc.coe_zero, zero_div]
      exact min_eq_left u.2.1
    · apply Subtype.ext
      show min ((w n : ℝ) / s) u = u
      rw [hn]
      show min ((s : ℝ) * u / s) u = u
      rw [mul_div_cancel_left₀ _ hs.ne', min_self]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      show _ = max (sdist (p (scaleI s (v i))) (p (scaleI s (v (i+1)))) - δ) 0
      rw [hsv i hi'.le, hsv (i+1) hi']

theorem clock_const {p : RawCurve} (hp : ∀ u, p u = p 0) (t : I) : Curve.clock p t = 0 := by
  rw [N4_3Rep.clock_eq]
  have hterm : ∀ n, term p t n = 0 := fun n => by
    have htv : N4_3Rep.tv p t n = 0 := by
      unfold N4_3Rep.tv
      rw [tv_eq]
      have hset : tvSet p t (dn n) = {0} := by
        refine (Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨tvSet_nonempty p t _, ?_⟩)
        rintro r ⟨m, w, -, -, -, rfl⟩
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hp (w i), hp (w (i+1)), IGBlueprint.Lib.CurveBorel.sdist_self, zero_sub]
        exact max_eq_right (by linarith [dn_pos n])
      rw [hset, csSup_singleton]
    unfold term
    rw [htv]
    simp
  simp [hterm]

/-- The clock of `u ↦ p (s u)` at `u` is the clock of `p` at `s u`. -/
theorem clock_scale (p : RawCurve) (s : I) (u : I) :
    Curve.clock (scaleRaw p s) u = Curve.clock p (scaleI s u) := by
  rcases eq_or_lt_of_le s.2.1 with hs | hs
  · have hs0 : ∀ v : I, scaleI s v = 0 := fun v => Subtype.ext (by
      show (s : ℝ) * v = 0
      rw [← hs, zero_mul])
    rw [hs0, clock_zero]
    exact clock_const (fun v => by show p (scaleI s v) = p (scaleI s 0); rw [hs0, hs0]) u
  · rw [N4_3Rep.clock_eq, N4_3Rep.clock_eq]
    refine tsum_congr fun n => ?_
    unfold term N4_3Rep.tv
    rw [tv_eq, tv_eq, tvSet_scale p hs]

theorem scale_mem_CS (c : Curve) (s : I) : scaleRaw c.rep s ∈ CS := by
  intro u
  rw [clock_scale, clock_scale, cs_iff.1 (rep_mem c), cs_iff.1 (rep_mem c) (scaleI s 1)]
  show (s : ℝ) * u * _ = (u : ℝ) * ((s : ℝ) * (1 : ℝ) * _)
  ring

theorem part_eq_scale (c : Curve) {s : ℝ} (hs : s ∈ I) :
    c.part 0 s = Curve.ofRaw (scaleRaw c.rep ⟨s, hs⟩) := by
  unfold Curve.part
  refine N1_2.ofFun_eq_ofRaw fun u => ?_
  rw [sub_zero, zero_add]
  exact (N1_2.run_eq_rep c (scaleI ⟨s, hs⟩ u)).symm

/-- **The representative of a prefix.** -/
theorem rep_part (c : Curve) {s : ℝ} (hs : s ∈ I) :
    (c.part 0 s).rep = scaleRaw c.rep ⟨s, hs⟩ := by
  rw [part_eq_scale c hs]
  exact injOn_ofRaw (rep_mem _) (scale_mem_CS c _) (N1_2.ofRaw_rep (hasRep _))

/-- The total clock. -/
def Lc (c : Curve) : ℝ := Curve.clock c.rep 1

theorem measurable_Lc : Measurable Lc := (measurable_clock 1).comp measurable_rep

theorem Lc_nonneg (c : Curve) : 0 ≤ Lc c := clock_nonneg _ _

/-- **The total clock of a prefix.** -/
theorem Lc_part (c : Curve) {s : ℝ} (hs : s ∈ I) : Lc (c.part 0 s) = s * Lc c := by
  unfold Lc
  rw [rep_part c hs, clock_scale, cs_iff.1 (rep_mem c) (scaleI ⟨s, hs⟩ 1)]
  show (s : ℝ) * (1 : ℝ) * _ = _
  rw [mul_one]

theorem part_eq_cutRaw (c : Curve) (τ : ℝ) :
    c.part 0 τ = Curve.ofRaw (N37_3.cutRaw (c.rep, τ)) := by
  unfold Curve.part
  refine N1_2.ofFun_eq_ofRaw fun u => ?_
  rw [N17_2Window.run_eq, sub_zero, zero_add]
  rfl

/-- The stop at clock level `ℓ`: cut at the first time the clock reaches `ℓ`. -/
def clockStop (ℓ : ℝ) : PrefixStop where
  hits := {c | ℓ ≤ Lc c}
  cut c := if ℓ ≤ Lc c then c.part 0 (ℓ / Lc c) else c

theorem clockStop_cut {ℓ : ℝ} {c : Curve} (h : ℓ ≤ Lc c) :
    (clockStop ℓ).cut c = c.part 0 (ℓ / Lc c) := if_pos h

/-- **The clock-level stops are valid.** -/
theorem clockStop_valid {ℓ : ℝ} (hℓ : 0 < ℓ) : (clockStop ℓ).Valid := by
  have hm : MeasurableSet {c : Curve | ℓ ≤ Lc c} := measurableSet_le measurable_const measurable_Lc
  refine ⟨hm, ?_, fun c hc => ?_⟩
  · refine Measurable.ite hm ?_ measurable_id
    have e : (fun c : Curve => c.part 0 (ℓ / Lc c)) =
        (Curve.ofRaw ∘ N37_3.cutRaw) ∘ fun c => (c.rep, ℓ / Lc c) :=
      funext fun c => part_eq_cutRaw c _
    rw [e]
    exact (continuous_ofRaw.comp N37_3.continuous_cutRaw).measurable.comp
      (measurable_rep.prodMk (measurable_const.div measurable_Lc))
  · have hL : ℓ ≤ Lc c := hc
    have hLpos : 0 < Lc c := hℓ.trans_le hL
    have hmem : ℓ / Lc c ∈ I := ⟨(div_pos hℓ hLpos).le, (div_le_one hLpos).2 hL⟩
    rw [clockStop_cut hL]
    refine ⟨⟨_, hmem, rfl⟩, fun d ⟨t, ht, hdt⟩ => ?_⟩
    have h1 : Lc (d.part 0 t) = t * Lc d := Lc_part d ht
    have h2 : Lc (c.part 0 (ℓ / Lc c)) = ℓ := by
      rw [Lc_part c hmem, div_mul_cancel₀ ℓ hLpos.ne']
    rw [hdt, h2] at h1
    have hLd : ℓ ≤ Lc d := by nlinarith [ht.2, Lc_nonneg d]
    have hLdpos : 0 < Lc d := hℓ.trans_le hLd
    refine ⟨hLd, ?_⟩
    have ht' : ℓ / Lc d = t := by rw [h1, mul_div_cancel_right₀ t hLdpos.ne']
    rw [clockStop_cut hLd, ht', hdt]

end IGBlueprint.Lib.N1_1
