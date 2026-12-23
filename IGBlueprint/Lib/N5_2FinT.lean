import IGBlueprint.Lib.N5_2FinN
import IGBlueprint.Lib.N5_2FinO
import IGBlueprint.Lib.N5_2FinR
import IGBlueprint.Lib.N4_5ZF

/-!
# Node 5.2, final assembly, part T: the contact on the holder is before both ends

* `run_time`, `time_run`: run times below one and times below the lifetime correspond;
* `mem_bank_run`: the open run interval of the holder arc lies on the bank;
* `first_real`: a real point of the second line before its first hit is on the pocket side;
* `contact`: the first hit is at times strictly before both lifetimes, and just after it the first
  line stays on the open holder arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal unitInterval

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib

/-- A run time below one is a time below the lifetime. -/
theorem run_time {a : Stage} (hg : a.generated) (hs : SimpleStage a) (hl : 0 < a.life) {τ : ℝ}
    (hτ : τ ∈ Ico (0 : ℝ) 1) : ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ a.path.run τ = pt (a.η t) := by
  obtain ⟨φ, hm, hsurj, hφ0, hφ1, hrun, hlife⟩ := path_clock hg hs hl
  obtain ⟨u, hu⟩ := hsurj ⟨τ, hτ.1, hτ.2.le⟩
  have hu' : (φ u : ℝ) = τ := congrArg Subtype.val hu
  obtain ⟨h1, h2⟩ := hlife u (by rw [hu']; exact hτ.2)
  exact ⟨_, h2, by rw [← hu', hrun, Stage.fromTime, ite_eq_left h1]⟩

theorem clock_time (t : ℝ≥0) : (t : ℝ) / (1 + t) ∈ Ico (0 : ℝ) 1 ∧
    ((t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t))).toNNReal = t := by
  have h : (0 : ℝ) < 1 + t := by positivity
  refine ⟨⟨by positivity, (div_lt_one h).2 (by linarith)⟩, ?_⟩
  have h1 : (t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t)) = t := by
    field_simp
    ring
  rw [h1, Real.toNNReal_coe]

/-- A time below the lifetime is a run time below one. -/
theorem time_run {a : Stage} (hg : a.generated) (hs : SimpleStage a) (hl : 0 < a.life) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) : ∃ τ ∈ Ico (0 : ℝ) 1, a.path.run τ = pt (a.η t) := by
  obtain ⟨φ, hm, hsurj, hφ0, hφ1, hrun, hlife⟩ := path_clock hg hs hl
  obtain ⟨hu, he⟩ := clock_time t
  set u : I := ⟨(t : ℝ) / (1 + t), hu.1, hu.2.le⟩ with hudef
  have h1 : a.path.run (φ u) = pt (a.η t) := by
    rw [hrun, Stage.fromTime, ite_eq_left hu.2]
    exact congrArg (fun s => pt (a.η s)) he
  refine ⟨φ u, ⟨(φ u).2.1, lt_of_le_of_ne (φ u).2.2 fun h => ?_⟩, h1⟩
  obtain ⟨t', htt', ht'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  obtain ⟨hv, hev⟩ := clock_time t'
  set v : I := ⟨(t' : ℝ) / (1 + t'), hv.1, hv.2.le⟩ with hvdef
  have htt'' : (t : ℝ) < t' := by exact_mod_cast htt'
  have huv : u ≤ v := by
    show (t : ℝ) / (1 + t) ≤ (t' : ℝ) / (1 + t')
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [t.coe_nonneg]
  have h2 : (φ u : ℝ) ≤ φ v := hm huv
  have h3 : φ v = φ u := Subtype.ext (le_antisymm (by rw [h]; exact (φ v).2.2) h2)
  have h4 : a.path.run (φ v) = pt (a.η t') := by
    rw [hrun, Stage.fromTime, ite_eq_left hv.2]
    exact congrArg (fun s => pt (a.η s)) hev
  rw [h3, h1] at h4
  exact htt''.ne (congrArg NNReal.toReal (hs.1 ht ht' (OnePoint.coe_injective h4)))

variable {p : Pocket}

/-- The open run interval of the holder arc lies on the bank. -/
theorem mem_bank_run {c : Curve} (ht : Tame c) (hinj : InjOn c.run (Ico (0 : ℝ) 1))
    (hp : p.ofChord c) (hl : p.last < 1 ∨ c.run 1 = pole) {τ : ℝ}
    (hτ : τ ∈ Ioo p.first p.last) : c.run τ ∈ bank p.chart p.side.opp := by
  have hf := hp.1
  have hfl := hp.2.1
  have hl1 := hp.2.2.1
  rw [hp.2.2.2.2.2.2.2.1]
  have hinj' : InjOn c.run (Icc p.first p.last) := by
    rcases hl1.lt_or_eq with h | h
    · have hsub : Icc p.first p.last ⊆ Ico (0 : ℝ) 1 := fun x hx =>
        ⟨hf.trans hx.1, lt_of_le_of_lt hx.2 h⟩
      exact hinj.mono hsub
    · have hpole : c.run 1 = pole := hl.resolve_left (by rw [h]; exact lt_irrefl _)
      intro x hx y hy he
      have hx1 : x ≤ 1 := hx.2.trans hl1
      have hy1 : y ≤ 1 := hy.2.trans hl1
      rcases hx1.lt_or_eq with h1 | h1 <;> rcases hy1.lt_or_eq with h2 | h2
      · exact hinj ⟨hf.trans hx.1, h1⟩ ⟨hf.trans hy.1, h2⟩ he
      · exact absurd (he.trans (by rw [h2]; exact hpole)) (ht.2.2.1 x ⟨hf.trans hx.1, h1⟩)
      · exact absurd (he.symm.trans (by rw [h1]; exact hpole)) (ht.2.2.1 y ⟨hf.trans hy.1, h2⟩)
      · rw [h1, h2]
  show c.run τ ∈ (c.part p.first p.last).openTrace
  rw [N4_5ZF.openTrace_part' hinj' hfl]
  have hd : 0 < p.last - p.first := sub_pos.2 hfl
  refine ⟨(τ - p.first) / (p.last - p.first),
    ⟨div_pos (sub_pos.2 hτ.1) hd, (div_lt_one hd).2 (by linarith [hτ.2])⟩, ?_⟩
  congr 1
  rw [mul_div_cancel₀ _ hd.ne']
  ring

/-- A real point of the closed pocket off the curve is on the pocket side. -/
theorem first_real {c : Curve} (hp : p.ofChord c) {x : ℝ}
    (hx : realPt x ∈ closure (onSphere p.dom)) (hc : realPt x ∉ c.trace) : 0 < p.side.sign * x := by
  rcases N6_6Region.closed_cases hp hx with h | h | ⟨t, -, he⟩
  · exact absurd (N6_6Region.dom_in hp h).1 (N4_5B.realPt_mem_frontier x).2
  · obtain ⟨y, hy, he⟩ := hp.2.2.2.2.2.1 h
    have h2 : y = x := by
      have := OnePoint.coe_injective he
      exact_mod_cast this
    exact h2 ▸ hy
  · exact absurd (he ▸ N9_8.run_mem_trace c t) hc

theorem translate_realPt (y x : ℝ) : translate y (realPt x) = realPt (x + y) := by
  show pt ((x : ℂ) + (y : ℂ)) = pt ((x + y : ℝ) : ℂ)
  push_cast
  rfl

/-- **The first hit is strictly before both lifetimes**, and just after it the first line stays on
the open holder arc. -/
theorem contact {X Y : Stage} {wu wv : Word} {k : ℝ} {β β' : ℝ≥0 → ℝ} {y : ℝ}
    (hXg : X.generated) (hXs : SimpleStage X) (hwu : wu.ordered) (hXl : 0 < X.life)
    (hXp : IsIntegratedSLEPath k wu.xL wu.xR wu.ρL wu.ρR X.W (fun i t => X.toDrive.left wu i t)
      (fun j t => X.toDrive.right wu j t) β X.life)
    (hYg : Y.generated) (hYs : SimpleStage Y) (hwv : wv.ordered) (hYl : 0 < Y.life)
    (hYf : Y.toDrive.frozen wv)
    (hYp : IsIntegratedSLEPath k wv.xL wv.xR wv.ρL wv.ρR Y.W (fun i t => Y.toDrive.left wv i t)
      (fun j t => Y.toDrive.right wv j t) β' Y.life)
    (hYr : ∀ T : ℝ≥0, (T : ℝ≥0∞) = Y.life → (Y.η T).im = 0)
    (hcum : ∀ s : Side, ∀ z : ℝ, z ∈ s.ray → z - y ∈ s.ray → wu.cum s |z| = wv.cum s |z - y|)
    (hp : p.ofChord X.path) (hl : p.last < 1 ∨ X.path.run 1 = pole) (hy : realPt y ∈ p.base)
    (hh : Hits y (flk p.side 0) X.path Y.path) :
    ∃ s₁ s₂ t₀ : ℝ≥0, s₁ < s₂ ∧ (s₂ : ℝ≥0∞) ≤ X.life ∧ (t₀ : ℝ≥0∞) < Y.life ∧
      X.η s₁ = Y.η t₀ + y ∧ ∀ s, s₁ ≤ s → s < s₂ → pt (X.η s) ∈ bank p.chart p.side.opp := by
  have htX := path_tame hXg hXs hXl
  have htY := path_tame hYg hYs hYl
  obtain ⟨j, hjc, hjF, hjb⟩ := hh
  set D : ℝ → Sph := fun r => translate y (Y.path.run r) with hD
  have hrun : ∀ t : I, D t = translate y (Y.path.rep t) := fun t => by
    rw [hD]; exact congrArg (translate y) (N17_2Chart.run_coe _ t)
  have htr : range X.path.rep = X.path.trace := by
    ext q
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, t.2, N17_2Chart.run_coe _ t⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe _ ⟨t, ht⟩).symm⟩
  rw [htr, ← hrun] at hjc
  rw [← hrun] at hjF
  have hDc : ContinuousOn D I :=
    ((N5_2.continuous_translate _).continuousOn).comp (continuousOn_run _) (mapsTo_univ _ _)
  have hD0 : D 0 ∈ p.base := by
    have h1 : D 0 = realPt y := by
      show translate y (Y.path.run 0) = realPt y
      rw [htY.1]
      have := translate_realPt y 0
      rwa [zero_add] at this
    rw [h1]
    exact hy
  have hin : ∀ t ∈ I, D t ∈ closure half := fun t ht =>
    N5_2L.translate_closure (Complex.ofReal_im _) (htY.2.1 ⟨t, ht, rfl⟩)
  have hav : ∀ r ∈ Ico (0 : ℝ) j, D r ∉ X.path.trace := by
    intro r hr
    have hrI : r ∈ I := ⟨hr.1, hr.2.le.trans j.2.2⟩
    have h1 := hjb ⟨r, hrI⟩ hr.2
    rwa [htr, ← hrun] at h1
  have hbank := hits_bank hp hDc hD0 hin j.2 hav hjc hjF
  -- the run time of the first line
  have hbank' := hbank
  rw [hp.2.2.2.2.2.2.2.1] at hbank'
  obtain ⟨τ, hτ, hτe⟩ := N5_2.exists_of_mem_openTrace_part X.path hp.1 hp.2.1 hp.2.2.1
    (ends_closure hp).2.2 hbank'
  obtain ⟨φ, hm, hsurj, hφ0, hφ1, hφr, hφl⟩ := path_clock hXg hXs hXl
  have hτ1 : τ < 1 := lt_of_lt_of_le hτ.2 hp.2.2.1
  have hτ0 : 0 ≤ τ := hp.1.trans hτ.1.le
  obtain ⟨u₁, hu₁⟩ := hsurj ⟨τ, hτ0, hτ1.le⟩
  obtain ⟨u₂, hu₂⟩ := hsurj ⟨(τ + p.last) / 2, by linarith [hτ.2], by linarith [hτ.2, hp.2.2.1]⟩
  have hu₁' : (φ u₁ : ℝ) = τ := congrArg Subtype.val hu₁
  have hu₂' : (φ u₂ : ℝ) = (τ + p.last) / 2 := congrArg Subtype.val hu₂
  obtain ⟨h11, h12⟩ := hφl u₁ (by rw [hu₁']; exact hτ1)
  obtain ⟨h21, h22⟩ := hφl u₂ (by rw [hu₂']; linarith [hτ.2, hp.2.2.1])
  have hu12 : (u₁ : ℝ) < u₂ := by
    by_contra hle
    push Not at hle
    have h1 : (φ u₂ : ℝ) ≤ φ u₁ := hm hle
    rw [hu₁', hu₂'] at h1
    linarith [hτ.2]
  set s₁ : ℝ≥0 := ((u₁ : ℝ) / (1 - u₁)).toNNReal with hs₁
  set s₂ : ℝ≥0 := ((u₂ : ℝ) / (1 - u₂)).toNNReal with hs₂
  have hs₁e : D j = pt (X.η s₁) := by
    rw [← hτe, ← hu₁', hφr, Stage.fromTime, ite_eq_left h11]
  have hs12 : s₁ < s₂ := N4_5I.tau_lt u₁.2.1 hu12 h21
  have harc : ∀ s, s₁ ≤ s → s < s₂ → pt (X.η s) ∈ bank p.chart p.side.opp := by
    intro s h1 h2
    obtain ⟨hv, hev⟩ := clock_time s
    set v : I := ⟨(s : ℝ) / (1 + s), hv.1, hv.2.le⟩ with hvdef
    have hv1 : (u₁ : ℝ) ≤ v := by
      by_contra hlt
      push Not at hlt
      have h3 := N4_5I.tau_lt v.2.1 hlt h11
      rw [hev] at h3
      exact absurd h1 (not_le.2 h3)
    have hv2 : (v : ℝ) ≤ u₂ := by
      by_contra hlt
      push Not at hlt
      have h3 := N4_5I.tau_lt u₂.2.1 hlt hv.2
      rw [hev] at h3
      exact absurd h2 (not_lt.2 h3.le)
    have h3 : X.path.run (φ v) = pt (X.η s) := by
      rw [hφr, Stage.fromTime, ite_eq_left hv.2]
      exact congrArg (fun s => pt (X.η s)) hev
    rw [← h3]
    have h4 : (φ u₁ : ℝ) ≤ φ v := hm hv1
    have h5 : (φ v : ℝ) ≤ φ u₂ := hm hv2
    rw [hu₁'] at h4
    rw [hu₂'] at h5
    exact mem_bank_run htX (run_inj hXg hXs hXl) hp hl
      ⟨lt_of_lt_of_le hτ.1 h4, lt_of_le_of_lt h5 (by linarith [hτ.2])⟩
  rcases j.2.2.lt_or_eq with hj1 | hj1
  · -- the hit is before the lifetime of the second line
    obtain ⟨t₀, ht₀, he⟩ := run_time hYg hYs hYl (τ := j) ⟨j.2.1, hj1⟩
    refine ⟨s₁, s₂, t₀, hs12, h22.le, ht₀, ?_, harc⟩
    have h1 : pt (Y.η t₀ + y) = pt (X.η s₁) := by
      rw [← hs₁e, hD]
      dsimp only
      rw [he]
      rfl
    exact (OnePoint.coe_injective h1).symm
  -- the hit is at the lifetime of the second line
  exfalso
  obtain ⟨φ', -, -, -, hφ1', hφr', -⟩ := path_clock hYg hYs hYl
  have hend : Y.path.run 1 = Y.endPoint := by
    have h1 := hφr' 1
    rw [hφ1'] at h1
    simpa [Stage.fromTime] using h1
  by_cases htop : Y.life = ⊤
  · refine hjF ?_
    have h1 : D j = pole := by
      rw [hD]
      dsimp only
      rw [hj1, hend, Stage.endPoint, ite_eq_left htop]
      rfl
    rw [h1]
    exact mem_insert _ _
  obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, (T : ℝ≥0∞) = Y.life := ⟨_, ENNReal.coe_toNNReal htop⟩
  have hTe : Y.path.run 1 = pt (Y.η T) := by
    rw [hend, Stage.endPoint, ite_eq_right htop, ← hT, ENNReal.toNNReal_coe]
  set x : ℝ := (Y.η T).re with hx
  have hxe : Y.η T = (x : ℂ) := Complex.ext (by simp [hx]) (by simp [hYr T hT])
  have hDz : D j = realPt (x + y) := by
    rw [← translate_realPt, hD]
    dsimp only
    rw [hj1, hTe, hxe]
    rfl
  have hzneg : p.side.sign * (x + y) < 0 := by
    by_contra hge
    push Not at hge
    exact hjF (by rw [hDz]; exact realPt_mem_flk.2 hge)
  have hypos : 0 < p.side.sign * y := by
    obtain ⟨y', hy', he⟩ := hp.2.2.2.2.2.1 hy
    have h2 : y' = y := by
      have := OnePoint.coe_injective he
      exact_mod_cast this
    exact h2 ▸ hy'
  have hxs : x ∈ p.side.opp.ray := by
    show 0 < p.side.opp.sign * x
    rw [opp_sign]
    linarith [mul_add p.side.sign x y]
  have hzs : x + y ∈ p.side.opp.ray := by
    show 0 < p.side.opp.sign * (x + y)
    rw [opp_sign]
    linarith
  -- exposure until the lifetime
  have hYW0 : Y.W 0 = 0 := hYp.1
  have hexp : ∀ t : ℝ≥0, t < T → Y.toDrive.exposed x t := by
    intro t ht
    by_contra hn
    have htl : (t : ℝ≥0∞) < Y.life := by rw [← hT]; exact_mod_cast ht
    obtain ⟨t', ht't, hsw⟩ := swallow_before hYf.1 hYW0 hxs htl.le hn
    obtain ⟨hrec, habs⟩ := hYs.2.2 _ x hxs t' hsw
    have ht'l : (t' : ℝ≥0∞) < Y.life := lt_of_le_of_lt (by exact_mod_cast ht't) htl
    obtain ⟨r, hr, hre⟩ := time_run hYg hYs hYl ht'l
    have hr' : r ∈ Ico (0 : ℝ) j := ⟨hr.1, by rw [hj1]; exact hr.2⟩
    have hreal : Y.η t' = ((Y.η t').re : ℂ) := Complex.ext (by simp) (by simp [hrec.1])
    have hDr : D r = realPt ((Y.η t').re + y) := by
      rw [← translate_realPt, hD]
      dsimp only
      rw [hre, hreal]
      simp only [Complex.ofReal_re]
      rfl
    have hrI : r ∈ I := ⟨hr.1, hr.2.le⟩
    have hcl := stay hp hDc hD0 hin hrI fun r' hr'' => hav r' ⟨hr''.1, hr''.2.trans hr'.2⟩
    rw [hDr] at hcl
    have h1 := first_real hp hcl (by rw [← hDr]; exact hav r hr')
    have h2 : 0 < p.side.opp.sign * (Y.η t').re := hrec.2.1
    have h3 : 0 < p.side.opp.sign * x := hxs
    have h4 : p.side.opp.sign * x ≤ p.side.opp.sign * (Y.η t').re := by
      revert habs h2 h3
      cases p.side.opp
      · simp only [Side.sign]
        intro h2 h3 h4
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h2
        linarith
      · simp only [Side.sign]
        intro h2 h3 h4
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h2
        linarith
    rw [opp_sign] at h4
    linarith [mul_add p.side.sign x y, mul_add p.side.sign (Y.η t').re y]
  have hdead := dead_end hwv hYg hYf hYp hT hxs hxe hexp
  -- the first line visits the same point before its lifetime
  have hXz : X.η s₁ = ((x + y : ℝ) : ℂ) := by
    have h1 : pt (X.η s₁) = pt ((x + y : ℝ) : ℂ) := hs₁e.symm.trans hDz
    exact OnePoint.coe_injective h1
  have hs₁0 : 0 < s₁ := by
    refine lt_of_le_of_ne bot_le fun h => ?_
    have h1 : X.η 0 = 0 := by
      obtain ⟨⟨h0, -, -⟩, -⟩ := hXg
      simpa using h0
    rw [← h, h1] at hXz
    have h2 : x + y = 0 := by exact_mod_cast hXz.symm
    rw [h2, mul_zero] at hzneg
    exact lt_irrefl _ hzneg
  obtain ⟨s, hrec⟩ := hXs.2.1 s₁ hs₁0 h12 (by rw [hXz, Complex.ofReal_im])
  have hre : (X.η s₁).re = x + y := by rw [hXz, Complex.ofReal_re]
  have hs : s = p.side.opp := by
    have h1 : 0 < s.sign * (x + y) := by have := hrec.2.1; rwa [hre] at this
    have h2 : 0 < p.side.opp.sign * (x + y) := hzs
    revert h1 h2
    cases s <;> cases p.side.opp <;> simp only [Side.sign] <;> intro h1 h2 <;>
      first | trivial | (exfalso; linarith)
  have hleg := legal_record hwu hXg hXp h12 hrec
  rw [hre, hs, hcum _ (x + y) hzs (by rw [add_sub_cancel_right]; exact hxs),
    add_sub_cancel_right] at hleg
  linarith

end IGBlueprint.Lib.N5_2Fin
