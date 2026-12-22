import IGBlueprint.Lib.N43_4FinTim
import IGBlueprint.Lib.N43_4FinFrm
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N43_4FinSbp

/-!
# Node 43.4: the pieces of the two arcs together

`tail_timed`: the second arc runs through the chart along the stage in the slit, up to the matching time. `glue`: if the compact pieces of
the first arc and of the stage are pieces of the rays, then so are those of the joined curve. All deterministic.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_3Fin.Joi

local notation "𝕀" => unitInterval

theorem chart_cont {a : ArmInput} {l : ArmSlit} (hl : l.valid a) : ContinuousOn l.chart (closure half) :=
  hl.1.2.comp (cont_invM l).continuousOn (maps_invM l)

theorem chart_inj {a : ArmInput} {l : ArmSlit} (h : Arc a) (hl : l.valid a) : InjOn l.chart half := (chart_uni h hl).2.2.1.injOn

/-- **The second arc along its stage**, in a clock which starts at `0`. -/
theorem tail_timed_zero {a : ArmInput} (h : Arc a) (hl : a.slit.valid a) {S : Finset ℝ} {t : ℝ≥0}
    (hR : Reaches (a.slit.stage a) (a.slit.M a.slit.other) a.slit.q S t) :
    ∃ φ, φ 0 = 0 ∧ φ t = 1 ∧ Timed (a.slit.tail a) (a.slit.stage a) a.slit.chart 0 φ ∧ ∀ s : ℝ≥0, φ s ∈ Ioo (0 : ℝ) 1 →
      a.slit.chart (pt ((a.slit.stage a).η s)) ∈ half → (a.slit.stage a).η s ∈ H := by
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid h hl
  set l := a.slit with hldef
  set y := l.stage a with hy
  have ht := hR.pos
  have ht' : (0 : ℝ) < t := ht
  have hhit : l.hit a = t := hR.least.csInf_eq
  have hV : ∀ s ∈ Icc 0 t, Val a l Φ t s (y.η s) := fun s hs => val P h hR hs
  have h0 : ∀ s : ℝ≥0, s = 0 → y.η s = 0 := fun s e => by rw [e]; exact hR.zero
  have hm : ∀ s ∈ Icc 0 t, y.η s ∈ QuantumZipper.Hbar ∧ y.η s ≠ l.q := fun s hs => (hV s hs).mem P (h0 s)
  have hch : ∀ s ∈ Icc 0 t, l.chart (pt (y.η s)) = pt (Φ (preC l (y.η s))) := fun s hs =>
    chart_pt hf (hm s hs).1 (hm s hs).2
  obtain ⟨c1, c2, c3, c4⟩ := path_facts hR.cont ht hR.inj
  have hinj : ∀ s ∈ Icc 0 t, ∀ s' ∈ Icc 0 t, l.chart (pt (y.η s)) = l.chart (pt (y.η s')) → s = s' := fun s hs s' hs' e => by
    rw [hch s hs, hch s' hs'] at e
    exact hR.inj hs hs' (val_inj P (hV s hs) (hV s' hs') (h0 s) (h0 s') (OnePoint.coe_injective e))
  have hreal : ∀ s ∈ Ioo 0 t, l.chart (pt (y.η s)) ∈ half → y.η s ∈ H := fun s hs hin => by
    have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le⟩
    rcases hV s hs' with ⟨h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨x, r, -, -, -, h1, -⟩
    · exact absurd h1 hs.1.ne'
    · exact h1
    · rw [hch s hs', h1] at hin
      obtain ⟨v, hv, e⟩ := hin
      exact (not_real hv (OnePoint.coe_injective e)).elim
  -- the clock of the stopped path
  let γ : ℝ → Sph := fun u => pt (y.η (t * u).toNNReal)
  have hmu : ∀ u ∈ 𝕀, ((t : ℝ) * u).toNNReal ∈ Icc 0 t := fun u hu =>
    ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg hu.2)⟩
  have hγ : Continuous γ := OnePoint.continuous_coe.comp (hR.cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
  have hγi : InjOn γ 𝕀 := fun u hu v hv e => by
    have h1 := hR.inj (hmu u hu) (hmu v hv) (OnePoint.coe_injective e)
    have h2 := congrArg ((↑) : ℝ≥0 → ℝ) h1
    rw [Real.coe_toNNReal _ (mul_nonneg ht'.le hu.1), Real.coe_toNNReal _ (mul_nonneg ht'.le hv.1)] at h2
    exact mul_left_cancel₀ ht'.ne' h2
  have hpe : (RootData.stopped y t).path = Curve.ofFun γ := by
    rw [path_eq hR.cont]
    exact (N1_2.ofFun_eq_ofRaw fun u => rfl).symm
  obtain ⟨ψ', hψ'⟩ := exists_clock_inj hγ.continuousOn hγi
  rw [← hpe] at hψ'
  set X := (RootData.stopped y t).path with hX
  have hsub : X.trace ⊆ closure half := by
    rw [c4]; rintro _ ⟨s, hs, rfl⟩
    exact N9_4Fin.mem_shut.2 (hm s hs).1
  have hcF : ContinuousOn (l.chart ∘ X.run) 𝕀 := (chart_cont hl).comp (cont X).continuousOn fun u hu => hsub ⟨u, hu, rfl⟩
  obtain ⟨ψ, g1, g2, g3⟩ := N5_2Fin.exists_clock hcF
  have htail : l.tail a = X.map l.chart := by
    show (RootData.stopped (l.stage a) (l.hit a)).path.map l.chart = _
    rw [hhit]
  change ∀ u : 𝕀, (X.map l.chart).run (ψ u) = l.chart (X.run u) at g3
  -- the time of the position at `s`
  have hsI : ∀ s ∈ Icc 0 t, (s : ℝ) / t ∈ 𝕀 := fun s hs => ⟨div_nonneg s.coe_nonneg ht'.le, (div_le_one ht').2 (NNReal.coe_le_coe.2 hs.2)⟩
  have hu1 : ∀ s : ℝ≥0, min ((s : ℝ) / t) 1 ∈ 𝕀 := fun s => ⟨le_min (div_nonneg s.coe_nonneg ht'.le) zero_le_one, min_le_right _ _⟩
  let F : ℝ≥0 → 𝕀 := fun s => ψ ⟨ψ' (min ((s : ℝ) / t) 1), hψ'.mem (hu1 s)⟩
  have hF : ∀ s ∈ Icc 0 t, (l.tail a).run (F s) = l.chart (pt (y.η s)) := fun s hs => by
    rw [htail, g3]
    show l.chart (X.run (ψ' _)) = _
    rw [hψ'.run _ (hu1 s), min_eq_left (hsI s hs).2]
    show l.chart (pt (y.η ((t : ℝ) * (s / t)).toNNReal)) = _
    rw [mul_div_cancel₀ _ ht'.ne', Real.toNNReal_coe]
  have hFm : Monotone F := fun s s' hss => g1 (hψ'.mono (min_le_min_right _ (div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 hss) ht'.le)))
  have hF1 : ∀ s, t ≤ s → F s = F t := fun s hs => by
    have h1 : (1 : ℝ) ≤ (s : ℝ) / t := (one_le_div ht').2 (NNReal.coe_le_coe.2 hs)
    have h2 : (t : ℝ) / t = 1 := div_self ht'.ne'
    show ψ ⟨ψ' (min ((s : ℝ) / t) 1), _⟩ = ψ ⟨ψ' (min ((t : ℝ) / t) 1), _⟩
    congr 2
    rw [min_eq_right h1, h2, min_self]
  have hFs : ∀ s ∈ Icc 0 t, ∀ s' ∈ Icc 0 t, s < s' → F s < F s' := fun s hs s' hs' hss =>
    (hFm hss.le).lt_of_ne fun e => hss.ne (hinj s hs s' hs' (by rw [← hF s hs, ← hF s' hs', e]))
  have hsur : ∀ p ∈ 𝕀, ∃ s ∈ Icc 0 t, (F s : ℝ) = p := fun p hp => by
    obtain ⟨u, hu⟩ := g2 ⟨p, hp⟩
    obtain ⟨x, hx, hx'⟩ := hψ'.surj u.2
    refine ⟨(t * x).toNNReal, hmu x hx, ?_⟩
    have h1 : min ((((t : ℝ) * x).toNNReal : ℝ) / t) 1 = x := by
      rw [Real.coe_toNNReal _ (mul_nonneg ht'.le hx.1), mul_div_cancel_left₀ _ ht'.ne', min_eq_left hx.2]
    have h2 : F (t * x).toNNReal = ψ u := by
      show ψ ⟨ψ' (min _ 1), _⟩ = _
      congr 1; exact Subtype.ext ((congrArg ψ' h1).trans hx')
    rw [h2, hu]
  have hFt : (F t : ℝ) = 1 := by
    obtain ⟨s, hs, e⟩ := hsur 1 ⟨zero_le_one, le_rfl⟩
    exact le_antisymm (F t).2.2 (e ▸ hFm hs.2)
  have hF0 : (F 0 : ℝ) = 0 := by
    obtain ⟨s, hs, e⟩ := hsur 0 ⟨le_rfl, zero_le_one⟩
    exact le_antisymm (e ▸ hFm hs.1) (F 0).2.1
  have hle : ∀ s : ℝ≥0, (F s : ℝ) + ((s - t : ℝ≥0) : ℝ) < 1 → s < t := fun s h5 => by
    by_contra h3
    have h4 : (F s : ℝ) = 1 := by rw [hF1 s (not_lt.1 h3), hFt]
    have h6 : (0 : ℝ) ≤ ((s - t : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    linarith
  refine ⟨fun s => (F s : ℝ) + ((s - t : ℝ≥0) : ℝ), by simp [hF0], by simp [hFt], ⟨fun s _ s' _ hss => ?_, fun s _ hφ => ?_, fun p hp => ?_⟩, fun s hφ hin => ?_⟩
  · have h1 : (F s : ℝ) ≤ F s' := hFm hss.le
    rcases lt_or_ge t s' with h2 | h2
    · have h3 : s - t < s' - t := by
        rcases le_total s t with h4 | h4
        · rw [tsub_eq_zero_of_le h4]; exact tsub_pos_of_lt h2
        · exact tsub_lt_tsub_right_of_le h4 hss
      have h4 : ((s - t : ℝ≥0) : ℝ) < ((s' - t : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 h3
      show (F s : ℝ) + _ < F s' + _
      linarith
    · have h3 : (F s : ℝ) < F s' := hFs s ⟨bot_le, hss.le.trans h2⟩ s' ⟨bot_le, h2⟩ hss
      show (F s : ℝ) + _ < F s' + _
      rw [tsub_eq_zero_of_le h2, tsub_eq_zero_of_le (hss.le.trans h2)]
      simpa using h3
  · have h2 : s ≤ t := (hle s hφ.2).le
    show (l.tail a).run ((F s : ℝ) + ((s - t : ℝ≥0) : ℝ)) = _
    rw [tsub_eq_zero_of_le h2, NNReal.coe_zero, add_zero]
    exact hF s ⟨bot_le, h2⟩
  · obtain ⟨s, hs, e⟩ := hsur p ⟨hp.1.le, hp.2.le⟩
    have h1 : s < t := hs.2.lt_of_ne fun h2 => hp.2.ne (by rw [← e, h2, hFt])
    refine ⟨s, (ENNReal.coe_lt_coe.2 h1).trans_le hR.least.1.1, ?_⟩
    show (F s : ℝ) + ((s - t : ℝ≥0) : ℝ) = p
    rw [tsub_eq_zero_of_le hs.2, NNReal.coe_zero, add_zero, e]
  · have h2 := hle s hφ.2
    refine hreal s ⟨pos_iff_ne_zero.2 fun h3 => ?_, h2⟩ hin
    have h4 : (0 : ℝ) < (F s : ℝ) + ((s - t : ℝ≥0) : ℝ) := hφ.1
    rw [tsub_eq_zero_of_le h2.le, NNReal.coe_zero, add_zero, h3, hF0] at h4
    exact lt_irrefl _ h4

/-- **The second arc along its stage.** -/
theorem tail_timed {a : ArmInput} (h : Arc a) (hl : a.slit.valid a) {S : Finset ℝ} {t : ℝ≥0}
    (hR : Reaches (a.slit.stage a) (a.slit.M a.slit.other) a.slit.q S t) :
    ∃ φ, Timed (a.slit.tail a) (a.slit.stage a) a.slit.chart 0 φ ∧ ∀ s : ℝ≥0, φ s ∈ Ioo (0 : ℝ) 1 →
      a.slit.chart (pt ((a.slit.stage a).η s)) ∈ half → (a.slit.stage a).η s ∈ H := by
  obtain ⟨φ, -, -, h1⟩ := tail_timed_zero h hl hR
  exact ⟨φ, h1⟩

/-- A curve with a simple join is simple. -/
theorem simple_right {a b : Curve} (hab : a.finish = b.start) (ha : a.start ≠ a.finish) (hb : b.start ≠ b.finish) (hs : (a.join b).Simple) :
    b.Simple := by
  obtain ⟨p, hp0, hp1, -, e2⟩ := N1_1J.join_parts hab ⟨1, ⟨zero_le_one, le_rfl⟩, ha.symm⟩ hb
  rw [← e2]
  exact N4_5B.simple_part hs hp0.le hp1 le_rfl

/-! ### The joined curve -/

/-- Pieces of a stretch which is a whole curve. -/
theorem Pieces.along {c e : Curve} {d : ℕ → ℂ} {R : ℕ → Curve} (h : Pieces e d R) {a b : ℝ} (hS : Same c a b e 0 1) (hc : c.Simple)
    (he : e.Simple) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {r u v : ℝ} (hr : a < r) (hru : r < u) (huv : u < v) (hv : v < b)
    (hin : c.run '' Icc r v ⊆ half) {O : Set Sph} (hO : O ∈ 𝓝 (c.run r)) :
    ∃ i, ∃ t ∈ Ioo r u, ∃ q q' : ℝ, 0 ≤ q ∧ q ≤ q' ∧ q' ≤ 1 ∧ pt (d i) ∈ O ∧ Same c t v (R i) q q' := by
  obtain ⟨φ, -, hm, h0, h1, hB, hd⟩ := hS.clock hc he ha hab hb le_rfl zero_le_one le_rfl
  have mr : r ∈ Icc a b := ⟨hr.le, (hru.trans (huv.trans hv)).le⟩
  have mu : u ∈ Icc a b := ⟨(hr.trans hru).le, (huv.trans hv).le⟩
  have mv : v ∈ Icc a b := ⟨(hr.trans (hru.trans huv)).le, hv.le⟩
  have ma : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have mb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have him : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, e.run '' Icc (φ x) (φ y) = c.run '' Icc x y := fun x hx y hy => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hB.surjOn ⟨(hB.mapsTo hx).1.trans hp.1, hp.2.trans (hB.mapsTo hy).2⟩
      exact ⟨t, ⟨(hm.le_iff_le hx ht).1 hp.1, (hm.le_iff_le ht hy).1 hp.2⟩, (hd t ht).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      have ht' : t ∈ Icc a b := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
      exact ⟨φ t, ⟨hm.monotoneOn hx ht' ht.1, hm.monotoneOn ht' hy ht.2⟩, hd t ht'⟩
  obtain ⟨i, t', ht', q, q', h2, h3, h4, h5, h6⟩ := h (φ r) (φ u) (φ v) (h0 ▸ hm ma mr hr) (hm mr mu hru) (hm mu mv huv)
    (h1 ▸ hm mv mb hv) (by rw [him r mr v mv]; exact hin) O (by rw [hd r mr]; exact hO)
  obtain ⟨t, ht, rfl⟩ := hB.surjOn ⟨(hB.mapsTo mr).1.trans ht'.1.le, ht'.2.le.trans (hB.mapsTo mu).2⟩
  refine ⟨i, t, ⟨(hm.lt_iff_lt mr ht).1 ht'.1, (hm.lt_iff_lt ht mu).1 ht'.2⟩, q, q', h2, h3, h4, h5, ?_, ?_⟩
  · rw [← hd t ht]; exact h6.1
  · rw [← him t ht v mv]; exact h6.2

/-- **The pieces of the joined curve.** -/
theorem join_pieces {a b : Curve} {d : ℕ → ℂ} {R : ℕ → Curve} (hab : a.finish = b.start) (ha : a.start ≠ a.finish) (hb : b.start ≠ b.finish)
    (hs : (a.join b).Simple) (has : a.Simple) (hbs : b.Simple) (hx : a.finish ∉ half) (h1 : Pieces a d R) (h2 : Pieces b d R) :
    Pieces (a.join b) d R := by
  obtain ⟨p, hp0, hp1, e1, e2⟩ := N1_1J.join_parts hab ⟨1, ⟨zero_le_one, le_rfl⟩, ha.symm⟩ hb
  have t1 : (a.join b).run '' Icc 0 p = a.run '' Icc 0 1 := by
    rw [← N15_1.trace_part _ le_rfl hp0.le hp1.le, e1]; rfl
  have t2 : (a.join b).run '' Icc p 1 = b.run '' Icc 0 1 := by
    rw [← N15_1.trace_part _ hp0.le hp1.le le_rfl, e2]; rfl
  have s1 : Same (a.join b) 0 p a 0 1 := ⟨by
    rw [← part_start (a.join b) 0 p, e1]; rfl, t1⟩
  have s2 : Same (a.join b) p 1 b 0 1 := ⟨by
    rw [← part_start (a.join b) p 1, e2]; rfl, t2⟩
  have hpx : (a.join b).run p ∉ half := by
    rw [s2.1]; show b.start ∉ half; rw [← hab]; exact hx
  intro r u v hr hru huv hv hin O hO
  rcases lt_or_ge v p with h | h
  · exact h1.along s1 hs has le_rfl hp0.le hp1.le hr hru huv h hin hO
  · have h3 : p < r := not_le.1 fun h3 => hpx (hin ⟨p, ⟨h3, h⟩, rfl⟩)
    exact h2.along s2 hs hbs hp0.le hp1.le le_rfl h3 hru huv hv hin hO

end IGBlueprint.Lib.N43_4Fin
