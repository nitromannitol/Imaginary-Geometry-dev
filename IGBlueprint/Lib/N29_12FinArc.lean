import IGBlueprint.Lib.N28_4FinTwin

/-!
# Node 29.12: curves as arcs of functions

Every curve in the definition of a regular ray is an `arc` of a continuous function which is a local
arc at inner times. `fol_of_arcs`: equal arcs are matched. `part_arc`: a part of an arc is an arc.
`exit_arc`: the path of a plane ray up to the exit of a window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

local notation "I" => unitInterval

variable {α β : ℝ → ℂ} {r t u w : ℝ}

theorem arc_moves {A B : ℝ} (hAB : A < B) (cd : ContinuousOn α (Icc A B))
    (hd : ∀ q ∈ Ioo A B, LocArc α q) (a b : I) (hab : a < b) :
    ∃ q ∈ Icc a b, N27_3Fin.arcRaw α A B hAB.le cd q ≠ N27_3Fin.arcRaw α A B hAB.le cd a := by
  have hab' : (a : ℝ) < b := hab
  have hBA : 0 < B - A := by linarith
  let c : I := ⟨((a : ℝ) + b) / 2, by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩
  have hac : (a : ℝ) < c := by show (a : ℝ) < ((a : ℝ) + b) / 2; linarith
  have hcb : (c : ℝ) < b := by show ((a : ℝ) + b) / 2 < b; linarith
  by_cases hca : N27_3Fin.arcRaw α A B hAB.le cd c = N27_3Fin.arcRaw α A B hAB.le cd a
  swap
  · exact ⟨c, ⟨hac.le, hcb.le⟩, hca⟩
  have hc0 : 0 < (c : ℝ) := a.2.1.trans_lt hac
  have hc1 : (c : ℝ) < 1 := hcb.trans_le b.2.2
  obtain ⟨q, hq, hne⟩ := LocArc.moves
    (hd (A + (B - A) * c) ⟨by nlinarith, by nlinarith⟩) (t := A + (B - A) * b) (by nlinarith)
  have h1 : (c : ℝ) ≤ (q - A) / (B - A) := by rw [le_div_iff₀ hBA]; linarith [hq.1]
  have h2 : (q - A) / (B - A) ≤ b := by rw [div_le_iff₀ hBA]; linarith [hq.2]
  refine ⟨⟨(q - A) / (B - A), c.2.1.trans h1, h2.trans b.2.2⟩, ⟨hac.le.trans h1, h2⟩,
    fun he => hne ?_⟩
  have he' : pt (α (A + (B - A) * ((q - A) / (B - A)))) = pt (α (A + (B - A) * c)) :=
    he.trans hca.symm
  rw [mul_div_cancel₀ _ hBA.ne', add_sub_cancel] at he'
  exact OnePoint.coe_injective he'

/-- **Equal arcs are matched.** -/
theorem fol_of_arcs (hrt : r < t) (huw : u < w) (ca : ContinuousOn α (Icc r t))
    (ha : ∀ q ∈ Ioo r t, LocArc α q) (cb : ContinuousOn β (Icc u w))
    (hb : ∀ q ∈ Ioo u w, LocArc β q) (h : arc α r t = arc β u w) :
    ∃ ς, ς r = u ∧ ς t = w ∧ Fol α β r t ς := by
  rw [arc_eq hrt.le ca, arc_eq huw.le cb] at h
  obtain ⟨G, hG⟩ := iso_of_ofRaw (arc_moves hrt ca ha) (arc_moves huw cb hb) h
  have h0 : 0 < t - r := by linarith
  have h1 : 0 < w - u := by linarith
  let ψ : ℝ → I := fun q => projIcc 0 1 zero_le_one ((q - r) / (t - r))
  have hmem : ∀ q ∈ Icc r t, (q - r) / (t - r) ∈ Icc (0 : ℝ) 1 := fun q hq =>
    ⟨div_nonneg (by linarith [hq.1]) h0.le, (div_le_one h0).2 (by linarith [hq.2])⟩
  have hψ : ∀ q ∈ Icc r t, ((ψ q : I) : ℝ) = (q - r) / (t - r) := fun q hq => by
    simp only [ψ]; rw [projIcc_of_mem _ (hmem q hq)]
  refine ⟨fun q => u + (w - u) * (G (ψ q) : I), ?_, ?_, ?_, fun a hA b hB hab => ?_, fun q hq => ?_⟩
  · have : ψ r = 0 := Subtype.ext (by rw [hψ r ⟨le_rfl, hrt.le⟩]; simp)
    simp only [this, N1_2.orderIso_zero]; simp
  · have : ψ t = 1 := Subtype.ext (by rw [hψ t ⟨hrt.le, le_rfl⟩]; simp [h0.ne'])
    simp only [this, N1_2.orderIso_one]; simp
  · refine Continuous.continuousOn ?_
    exact continuous_const.add (continuous_const.mul (continuous_subtype_val.comp
      (G.continuous.comp (continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)))))
  · have h2 : ψ a < ψ b := by
      show ((ψ a : I) : ℝ) < ψ b
      rw [hψ a hA, hψ b hB]
      exact div_lt_div_of_pos_right (by linarith) h0
    have h3 : ((G (ψ a) : I) : ℝ) < G (ψ b) := G.strictMono h2
    show u + (w - u) * _ < u + (w - u) * _
    nlinarith
  · have h2 := hG (ψ q)
    have h3 : pt (β (u + (w - u) * (G (ψ q) : I))) = pt (α (r + (t - r) * (ψ q : I))) := h2
    rw [hψ q hq, mul_div_cancel₀ _ h0.ne', add_sub_cancel] at h3
    exact OnePoint.coe_injective h3

/-- **The parts of an arc on the unit interval.** -/
theorem part_arc (cY : ContinuousOn α (Icc 0 1)) (hY : ∀ q ∈ Ioo (0 : ℝ) 1, LocArc α q) :
    ∃ E : I ≃o I, ∀ a b : I, a ≤ b → (arc α 0 1).part (E a) (E b) = arc α a b := by
  obtain ⟨E, hE, -, -, -, hrun⟩ :=
    N30_1RawClock.exists_raw_clock (arc_moves zero_lt_one cY hY)
  rw [← arc_eq zero_le_one cY] at hrun
  let G : I ≃o I := hE.orderIsoOfSurjective _ E.surjective
  refine ⟨G, fun a b hab => ?_⟩
  have hrun' : ∀ q : I, (arc α 0 1).run (E q) = pt (α q) := fun q => by
    rw [hrun]; show pt (α (0 + (1 - 0) * (q : ℝ))) = _; simp
  let X : ℝ → ℂ := fun s => α (E.symm (projIcc 0 1 zero_le_one s))
  have hX : ∀ q : I, X (E q) = α q := fun q => by simp [X]
  have hcX : ContinuousOn X univ := by
    refine cY.comp (Continuous.continuousOn ?_) fun s _ => (E.symm _).2
    exact continuous_subtype_val.comp (E.symm.continuous.comp continuous_projIcc)
  have h1 : (arc α 0 1).part (E a) (E b) = arc X (E a) (E b) := by
    refine N17_2Chart.ofFun_congr fun q => ?_
    have hm : (E a : ℝ) + ((E b : ℝ) - E a) * q ∈ Icc (0 : ℝ) 1 := by
      have : (E a : ℝ) ≤ E b := hE.monotone hab
      constructor
      · nlinarith [(E a).2.1, q.2.1]
      · nlinarith [(E b).2.2, q.2.1, q.2.2]
    obtain ⟨c, hc⟩ := E.surjective ⟨_, hm⟩
    have hc' : (E a : ℝ) + ((E b : ℝ) - E a) * q = (E c : I) := by rw [hc]
    show (arc α 0 1).run _ = pt (X _)
    rw [hc', hrun', hX]
  show (arc α 0 1).part (E a) (E b) = _
  rw [h1]
  rcases hab.lt_or_eq with hlt | rfl
  · have hlt' : (a : ℝ) < b := hlt
    let σ : ℝ → ℝ := fun s => (E (projIcc 0 1 zero_le_one s) : I)
    have hσ : ∀ q : I, σ q = E q := fun q => by simp [σ]
    have hfol : Fol α X a b σ := by
      refine ⟨(continuous_subtype_val.comp (E.continuous.comp continuous_projIcc)).continuousOn,
        fun p hp q hq hpq => ?_, fun q hq => ?_⟩
      · have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨a.2.1.trans hp.1, hp.2.trans b.2.2⟩
        have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨a.2.1.trans hq.1, hq.2.trans b.2.2⟩
        have e1 := hσ ⟨p, hp'⟩
        have e2 := hσ ⟨q, hq'⟩
        rw [show σ p = _ from e1, show σ q = _ from e2]
        exact hE (show (⟨p, hp'⟩ : I) < ⟨q, hq'⟩ from hpq)
      · have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨a.2.1.trans hq.1, hq.2.trans b.2.2⟩
        rw [show σ q = _ from hσ ⟨q, hq'⟩, hX]
    have := arc_of_fol hlt' (cY.mono (Icc_subset_Icc a.2.1 b.2.2)) (hcX.mono (subset_univ _)) hfol
    rw [hσ, hσ] at this
    exact this.symm
  · refine N17_2Chart.ofFun_congr fun q => ?_
    simp [hX]

/-! ### The beginning of a plane ray -/

/-- The part of a path before time `T`, on `(0,1]`. -/
def ini (z : ℂ) (x : ℝ → ℂ) (T : ℝ) (t : ℝ) : ℂ := if t ≤ 0 then z else x (T + Real.log t)

theorem ini_pos {z : ℂ} {x : ℝ → ℂ} {T t : ℝ} (ht : 0 < t) : ini z x T t = x (T + Real.log t) :=
  ite_eq_right (not_le.2 ht)

theorem ini_nonpos {z : ℂ} {x : ℝ → ℂ} {T t : ℝ} (ht : t ≤ 0) : ini z x T t = z := ite_eq_left ht

theorem ini_continuous' {z : ℂ} {x : ℝ → ℂ} (hc : Continuous x) (hb : Tendsto x atBot (𝓝 z))
    (T : ℝ) : Continuous (ini z x T) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (continuousAt_const (y := z)).congr ?_
    filter_upwards [Iio_mem_nhds ht] with s hs using (ini_nonpos (le_of_lt hs)).symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atBot.1 (hb.eventually (Metric.ball_mem_nhds z hε))
    refine ⟨Real.exp (M - T), Real.exp_pos _, fun {s} hs => ?_⟩
    rw [ini_nonpos le_rfl]
    rcases le_or_gt s 0 with h | h
    · rw [ini_nonpos h, dist_self]; exact hε
    · rw [ini_pos h]
      refine hM _ ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos h] at hs
      have := Real.log_lt_log h hs
      rw [Real.log_exp] at this
      linarith
  · refine ContinuousAt.congr (f := fun s => x (T + Real.log s)) ?_ ?_
    · exact (hc.continuousAt).comp (continuousAt_const.add (Real.continuousAt_log ht.ne'))
    · filter_upwards [Ioi_mem_nhds ht] with s hs using (ini_pos hs).symm

theorem ini_continuous {z : ℂ} {x : ℝ → ℂ} (hx : Ridge x z) (T : ℝ) : Continuous (ini z x T) :=
  ini_continuous' hx.cont hx.bot T

/-- The start is a time change. -/
theorem fol_ini {z : ℂ} {x : ℝ → ℂ} {T a b : ℝ} (ha : 0 < a) :
    Fol (ini z x T) x a b fun s => T + Real.log s :=
  ⟨continuousOn_const.add (Real.continuousOn_log.mono fun s hs => (ha.trans_le hs.1).ne'),
    fun p hp q hq hpq => by
      have := Real.log_lt_log (ha.trans_le hp.1) hpq
      show T + _ < T + _
      linarith,
    fun q hq => (ini_pos (ha.trans_le hq.1)).symm⟩

theorem germ_ini {z : ℂ} {x : ℝ → ℂ} {T t : ℝ} (ht : 0 < t) :
    Germ (ini z x T) x t (T + Real.log t) :=
  germ_of_fol (fol_ini (a := t / 2) (b := t + 1) (by linarith)) ⟨by linarith, by linarith⟩

theorem locArc_of_germ {x y : ℝ → ℂ} {s t : ℝ} (h : Germ x y s t) (hy : LocArc y t) :
    LocArc x s := by
  obtain ⟨ε, hε, σ, rfl, hσ⟩ := h
  obtain ⟨d, hd, hc, hi⟩ := hy
  have hsI : s ∈ Icc (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
  have h1 : ContinuousAt σ s :=
    (hσ.cont s hsI).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨η, hη, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (h1 (Icc_mem_nhds (show σ s - d < σ s by linarith) (show σ s < σ s + d by linarith)))
  rw [Real.closedBall_eq_Icc] at h2
  have e1 : Icc (s - min ε η) (s + min ε η) ⊆ Icc (s - ε) (s + ε) :=
    Icc_subset_Icc (by linarith [min_le_left ε η]) (by linarith [min_le_left ε η])
  have e2 : MapsTo σ (Icc (s - min ε η) (s + min ε η)) (Icc (σ s - d) (σ s + d)) := fun q hq =>
    h2 (Icc_subset_Icc (by linarith [min_le_right ε η]) (by linarith [min_le_right ε η]) hq)
  refine ⟨min ε η, lt_min hε hη, ?_, fun a ha b hb hab => ?_⟩
  · exact (hc.comp (hσ.cont.mono e1) e2).congr fun q hq => (hσ.pos q (e1 hq)).symm
  · refine hσ.mono.injOn (e1 ha) (e1 hb) (hi (e2 ha) (e2 hb) ?_)
    rw [hσ.pos a (e1 ha), hσ.pos b (e1 hb), hab]

theorem ini_arc {z : ℂ} {x : ℝ → ℂ} (hx : Ridge x z) {T t : ℝ} (ht : 0 < t) :
    LocArc (ini z x T) t := locArc_of_germ (germ_ini ht) (hx.arc _)

/-- **The path up to the exit of a window.** -/
theorem exit_arc {e : PlaneRay} (h : Nice e) (V : Window) (z : ℂ) :
    (e.exitPath V).map (translate z) = arc (ini z (pos e z) (e.exitTime V)) 0 1 := by
  have h0 := ini_continuous (h.ridge 0) (e.exitTime V)
  have e1 : e.exitPath V = arc (ini 0 (pos e 0) (e.exitTime V)) 0 1 := by
    unfold PlaneRay.exitPath PlaneRay.prefixTo arc
    refine N17_2Chart.ofFun_congr fun q => ?_
    show (if (q : ℝ) ≤ 0 then pt 0 else pt (e.η (e.exitTime V + Real.log q))) = pt (ini _ _ _ _)
    rw [zero_add, sub_zero, one_mul]
    unfold ini pos
    split_ifs <;> simp
  rw [e1, arc_eq zero_le_one h0.continuousOn, N17_2Chart.map_ofRaw isCompact_univ
    (fun _ => mem_univ _) (N30_2Trace.continuous_translate z).continuousOn]
  refine (N17_2Chart.ofFun_eq fun q => ?_).symm
  show translate z (pt (ini 0 (pos e 0) _ _)) = pt (ini z (pos e z) _ _)
  rw [show ∀ v : ℂ, translate z (pt v) = pt (v + z) from fun _ => rfl]
  unfold ini pos
  split_ifs <;> simp

theorem fol_trans {γ : ℝ → ℂ} {s u : ℝ} {σ τ : ℝ → ℝ} (h : Fol α β s u σ)
    (h' : Fol β γ (σ s) (σ u) τ) : Fol α γ s u (τ ∘ σ) :=
  ⟨h'.cont.comp h.cont fun _ hr => h.maps hr, fun _ hp _ hq hpq =>
    h'.mono (h.maps hp) (h.maps hq) (h.mono hp hq hpq),
    fun r hr => (h'.pos _ (h.maps hr)).trans (h.pos r hr)⟩

/-- Paths with the same past have the same beginnings. -/
theorem fol_ini_iso {z : ℂ} {x y : ℝ → ℂ} {A A' : ℝ} (e : Iic A ≃o Iic A')
    (he : ∀ r : Iic A, y (e r : ℝ) = x (r : ℝ)) (T T' : ℝ) (q₀ : Iic A) :
    ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ ψ (Real.exp (q₀ - T)) = Real.exp ((e q₀ : Iic A') - T') ∧
      Fol (ini z x T) (ini z y T') 0 (Real.exp (q₀ - T)) ψ := by
  let E : ℝ → ℝ := fun q => (e ⟨min q A, mem_Iic.2 (min_le_right _ _)⟩ : Iic A')
  have hE : ∀ r : Iic A, E r = (e r : Iic A') := fun r => by
    simp only [E]
    congr 2
    exact Subtype.ext (min_eq_left r.2)
  have hEc : Continuous E := continuous_subtype_val.comp (e.continuous.comp
    ((continuous_id.min continuous_const).subtype_mk _))
  have hEm : Monotone E := fun a b hab => Subtype.coe_le_coe.2 (e.monotone
    (Subtype.coe_le_coe.1 (min_le_min_right A hab)))
  have hEs : ∀ a b, a < b → b ≤ A → E a < E b := fun a b hab hb => by
    rw [show E a = _ from hE ⟨a, hab.le.trans hb⟩, show E b = _ from hE ⟨b, hb⟩]
    exact Subtype.coe_lt_coe.2 (e.strictMono (Subtype.coe_lt_coe.1 hab))
  have hEb : Tendsto E atBot atBot := by
    refine tendsto_atBot.2 fun b => ?_
    have h1 : E (e.symm ⟨min b A', mem_Iic.2 (min_le_right _ _)⟩ : Iic A) ≤ b := by
      rw [hE, e.apply_symm_apply]; exact min_le_left _ _
    filter_upwards [eventually_le_atBot _] with q hq using (hEm hq).trans h1
  let f : ℝ → ℂ := fun q => ((Real.exp (E q - T') : ℝ) : ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (hEc.sub continuous_const))
  have hfb : Tendsto f atBot (𝓝 0) := by
    have h1 : Tendsto (fun q => Real.exp (E q - T')) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ hEb)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    rwa [Complex.ofReal_zero] at h2
  let ψ : ℝ → ℝ := fun s => (ini 0 f T s).re
  have hψ : ∀ s > 0, ψ s = Real.exp (E (T + Real.log s) - T') := fun s hs => by
    simp only [ψ, ini_pos hs, f, Complex.ofReal_re]
  have hψ0 : ψ 0 = 0 := by simp only [ψ, ini_nonpos le_rfl, Complex.zero_re]
  have hψp : ∀ s > 0, 0 < ψ s := fun s hs => by rw [hψ s hs]; exact Real.exp_pos _
  have hle : ∀ s > 0, s ≤ Real.exp (q₀ - T) → T + Real.log s ≤ q₀ := fun s hs h => by
    have := Real.log_le_log hs h
    rw [Real.log_exp] at this; linarith
  have hqA : (q₀ : ℝ) ≤ A := q₀.2
  refine ⟨ψ, hψ0, ?_, (Complex.continuous_re.comp (ini_continuous' hf hfb T)).continuousOn, ?_, ?_⟩
  · rw [hψ _ (Real.exp_pos _), Real.log_exp, add_sub_cancel, hE]
  · intro a ha b hb hab
    have hb0 : 0 < b := ha.1.trans_lt hab
    rcases ha.1.lt_or_eq with h0 | h0
    · rw [hψ a h0, hψ b hb0]
      have h1 := hEs (T + Real.log a) (T + Real.log b) (by linarith [Real.log_lt_log h0 hab])
        ((hle b hb0 hb.2).trans hqA)
      exact Real.exp_lt_exp.2 (by linarith)
    · rw [← h0, hψ0]; exact hψp b hb0
  · intro r hr
    rcases hr.1.lt_or_eq with h0 | h0
    · have h1 : T + Real.log r ≤ A := (hle r h0 hr.2).trans hqA
      rw [ini_pos h0, ini_pos (hψp r h0), hψ r h0, Real.log_exp, add_sub_cancel,
        show E (T + Real.log r) = _ from hE ⟨_, h1⟩, he]
    · rw [← h0, hψ0, ini_nonpos le_rfl, ini_nonpos le_rfl]

end IGBlueprint.Lib.N29_12Fin
