import IGBlueprint.Lib.N28_4FinGerm
import IGBlueprint.Lib.N28_4FinFresh

/-!
# Node 28.4: order isomorphisms from equal pieces and equal stopped traces

`iso_of_ofRaw`: two raw curves without constant stretches and with the same class differ by an
increasing change of time. `iso_of_prefix`: the same for stopped capacity rays. `fol_of_piece`: the
same for pieces of two locally injective paths. Transport of `Fr` and composition of germs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

theorem iso_of_ofRaw {p q : RawCurve} (hp : ∀ a b : I, a < b → ∃ u ∈ Icc a b, p u ≠ p a)
    (hq : ∀ a b : I, a < b → ∃ u ∈ Icc a b, q u ≠ q a) (h : Curve.ofRaw p = Curve.ofRaw q) :
    ∃ G : I ≃o I, ∀ u, q (G u) = p u := by
  obtain ⟨E, hE, hE', hE0, hE1, h1⟩ := N30_1RawClock.exists_raw_clock hp
  obtain ⟨F, hF, hF', hF0, hF1, h2⟩ := N30_1RawClock.exists_raw_clock hq
  refine ⟨StrictMono.orderIsoOfSurjective (F.symm ∘ E) (hF'.comp hE)
    (F.symm.surjective.comp E.surjective), fun u => ?_⟩
  rw [← h1 u, h, ← h2]
  show Curve.run _ (F (F.symm (E u)) : I) = _
  rw [F.apply_symm_apply]

variable {α β γ x y v : ℝ → ℂ} {s t u : ℝ}

theorem LocArc.moves (h : LocArc α s) (hst : s < t) : ∃ r ∈ Icc s t, α r ≠ α s := by
  obtain ⟨d, hd, -, hi⟩ := h
  have hm : 0 < min d (t - s) := lt_min hd (by linarith)
  refine ⟨s + min d (t - s), ⟨by linarith, by linarith [min_le_right d (t - s)]⟩, fun he => ?_⟩
  have := hi ⟨by linarith, by linarith [min_le_left d (t - s)]⟩ ⟨by linarith, by linarith⟩ he
  linarith

theorem fol_of_piece {r w : ℝ} (hrt : r < t) (huw : u < w) (ha : ∀ q ∈ Icc r t, LocArc α q)
    (hb : ∀ q ∈ Icc u w, LocArc β q) (h : arc α r t = arc β u w) :
    ∃ ς, ς r = u ∧ ς t = w ∧ Fol α β r t ς := by
  have ca : ContinuousOn α (Icc r t) := fun q hq => (ha q hq).contAt.continuousWithinAt
  have cb : ContinuousOn β (Icc u w) := fun q hq => (hb q hq).contAt.continuousWithinAt
  have hmv : ∀ {δ : ℝ → ℂ} {A B : ℝ} (hAB : A < B) (cd : ContinuousOn δ (Icc A B)),
      (∀ q ∈ Icc A B, LocArc δ q) → ∀ a b : I, a < b →
        ∃ q ∈ Icc a b, N27_3Fin.arcRaw δ A B hAB.le cd q ≠ N27_3Fin.arcRaw δ A B hAB.le cd a := by
    intro δ A B hAB cd hd a b hab
    have hab' : (a : ℝ) < b := hab
    have hBA : 0 < B - A := by linarith
    obtain ⟨q, hq, hne⟩ := LocArc.moves
      (hd (A + (B - A) * a) ⟨by nlinarith [a.2.1], by nlinarith [a.2.2]⟩) (t := A + (B - A) * b) (by nlinarith)
    have h1 : (a : ℝ) ≤ (q - A) / (B - A) := by rw [le_div_iff₀ hBA]; linarith [hq.1]
    have h2 : (q - A) / (B - A) ≤ b := by rw [div_le_iff₀ hBA]; linarith [hq.2]
    refine ⟨⟨(q - A) / (B - A), a.2.1.trans h1, h2.trans b.2.2⟩, ⟨h1, h2⟩, fun he => hne ?_⟩
    have he' : pt (δ (A + (B - A) * ((q - A) / (B - A)))) = pt (δ (A + (B - A) * a)) := he
    rw [mul_div_cancel₀ _ hBA.ne', add_sub_cancel] at he'
    exact OnePoint.coe_injective he'
  rw [arc_eq hrt.le ca, arc_eq huw.le cb] at h
  obtain ⟨G, hG⟩ := iso_of_ofRaw (hmv hrt ca ha) (hmv huw cb hb) h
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

/-- Stopped capacity rays with the same trace differ by an increasing change of time. -/
theorem iso_of_prefix {e e' : PlaneRay} {T T' : ℝ} (he : e.geometricTo T) (he' : e'.geometricTo T')
    (ha : ∀ s < T, LocArc e.η s) (ha' : ∀ s < T', LocArc e'.η s)
    (h : e.prefixTo T = e'.prefixTo T') :
    ∃ g : Iic T ≃o Iic T', ∀ r : Iic T, e'.η (g r) = e.η r := by
  have key : ∀ {e : PlaneRay} {T : ℝ} (he : e.geometricTo T) (_ : ∀ s < T, LocArc e.η s),
      e.prefixTo T = Curve.ofRaw (N30_1PrefixParts.prefixRaw e.η 0 T he.2.2.1 he.1) ∧
      ∀ a b : I, a < b → ∃ u ∈ Icc a b,
        N30_1PrefixParts.prefixRaw e.η 0 T he.2.2.1 he.1 u ≠
          N30_1PrefixParts.prefixRaw e.η 0 T he.2.2.1 he.1 a := by
    intro e T he ha
    constructor
    · apply N17_2Chart.ofFun_eq
      intro u
      change pt (N30_1PrefixParts.prefixParam e.η 0 T u) = _
      unfold N30_1PrefixParts.prefixParam
      by_cases h : (u : ℝ) ≤ 0
      · simp [h]
      · simp [h]
    · intro a b hab
      have hab' : (a : ℝ) < b := hab
      have ha0 := a.2.1
      have hval : ∀ u : I, 0 < (u : ℝ) → N30_1PrefixParts.prefixRaw e.η 0 T he.2.2.1 he.1 u =
          pt (e.η (T + Real.log u)) := fun u hu => by
        show pt (N30_1PrefixParts.prefixParam e.η 0 T u) = _
        unfold N30_1PrefixParts.prefixParam
        rw [ite_eq_right (not_le.2 hu)]
      let c : I := ⟨((a : ℝ) + b) / 2, by linarith [b.2.1], by linarith [a.2.2, b.2.2]⟩
      have hc0 : 0 < (c : ℝ) := by show 0 < ((a : ℝ) + b) / 2; linarith
      have hac : a ≤ c := by show (a : ℝ) ≤ ((a : ℝ) + b) / 2; linarith
      have hcb : (c : ℝ) < b := by show ((a : ℝ) + b) / 2 < b; linarith
      by_cases hca : N30_1PrefixParts.prefixRaw e.η 0 T he.2.2.1 he.1 c =
          N30_1PrefixParts.prefixRaw e.η 0 T he.2.2.1 he.1 a
      · have hb1 : (b : ℝ) ≤ 1 := b.2.2
        have hlog : Real.log c < Real.log b := Real.log_lt_log hc0 hcb
        have hlogb : Real.log b ≤ 0 := Real.log_nonpos b.2.1 hb1
        obtain ⟨q, hq, hne⟩ := LocArc.moves (ha (T + Real.log c) (by linarith))
          (t := T + Real.log b) (by linarith)
        have h1 : (c : ℝ) ≤ Real.exp (q - T) := by
          rw [← Real.exp_log hc0]; exact Real.exp_le_exp.2 (by linarith [hq.1])
        have h2 : Real.exp (q - T) ≤ b := by
          rw [← Real.exp_log (hc0.trans hcb)]; exact Real.exp_le_exp.2 (by linarith [hq.2])
        refine ⟨⟨Real.exp (q - T), (Real.exp_pos _).le, h2.trans hb1⟩, ⟨hac.trans h1, h2⟩,
          fun hh => hne ?_⟩
        rw [← hca, hval _ (Real.exp_pos _), hval c hc0] at hh
        have h3 := OnePoint.coe_injective hh
        simpa using h3
      · exact ⟨c, ⟨hac, hcb.le⟩, hca⟩
  obtain ⟨h1, m1⟩ := key he ha
  obtain ⟨h2, m2⟩ := key he' ha'
  rw [h1, h2] at h
  obtain ⟨G, hG⟩ := iso_of_ofRaw m1 m2 h
  let U : ∀ T : ℝ, Iic T → I := fun T r => ⟨Real.exp (r - T), (Real.exp_pos _).le,
    Real.exp_le_one_iff.2 (by linarith [r.2.out])⟩
  have hU0 : ∀ (T : ℝ) (r : Iic T), 0 < ((U T r : I) : ℝ) := fun T r => Real.exp_pos _
  have hGpos : ∀ a : I, 0 < (a : ℝ) → 0 < ((G a : I) : ℝ) := fun a h3 => by
    have h4 : G 0 < G a := G.strictMono (show (0 : ℝ) < a from h3)
    rw [N1_2.orderIso_zero] at h4
    exact h4
  let f : Iic T → Iic T' := fun r => ⟨T' + Real.log (G (U T r) : I), by
    have := Real.log_nonpos (G (U T r)).2.1 (G (U T r)).2.2
    exact mem_Iic.2 (by linarith)⟩
  have hUf : ∀ r, U T' (f r) = G (U T r) := fun r => Subtype.ext (by
    show Real.exp (T' + Real.log (G (U T r) : I) - T') = _
    rw [add_sub_cancel_left, Real.exp_log (hGpos _ (hU0 T r))])
  have hf : StrictMono f := fun a b hab => by
    show T' + Real.log (G (U T a) : I) < T' + Real.log (G (U T b) : I)
    have h3 : U T a < U T b := Real.exp_lt_exp.2 (by
      have : (a : ℝ) < b := hab
      linarith)
    have := Real.log_lt_log (hGpos _ (hU0 T a)) (show ((G (U T a) : I) : ℝ) < _ from G.strictMono h3)
    linarith
  have hfs : Function.Surjective f := fun b => by
    obtain ⟨c, hc⟩ := G.surjective (U T' b)
    have hc0 : 0 < (c : ℝ) := by
      rcases (show (0 : ℝ) ≤ c from c.2.1).lt_or_eq with h3 | h3
      · exact h3
      · have : c = 0 := Subtype.ext h3.symm
        rw [this, N1_2.orderIso_zero] at hc
        have := hU0 T' b
        rw [← hc] at this
        exact absurd this (lt_irrefl _)
    refine ⟨⟨T + Real.log c, mem_Iic.2 (by
      have := Real.log_nonpos c.2.1 c.2.2
      linarith)⟩, Subtype.ext ?_⟩
    have h3 : U T ⟨T + Real.log c, mem_Iic.2 (by
      have := Real.log_nonpos c.2.1 c.2.2
      linarith)⟩ = c := Subtype.ext (by
        show Real.exp (T + Real.log c - T) = c
        rw [add_sub_cancel_left, Real.exp_log hc0])
    show T' + Real.log (G (U T _) : I) = b
    rw [h3, hc]
    show T' + Real.log (Real.exp ((b : ℝ) - T')) = b
    rw [Real.log_exp]; ring
  have hval : ∀ {e : PlaneRay} {T : ℝ} (he : e.geometricTo T) (r : Iic T),
      N30_1PrefixParts.prefixRaw e.η 0 T he.2.2.1 he.1 (U T r) = pt (e.η r) := by
    intro e T he r
    show pt (N30_1PrefixParts.prefixParam e.η 0 T (Real.exp (r - T))) = _
    unfold N30_1PrefixParts.prefixParam
    rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel]
  refine ⟨StrictMono.orderIsoOfSurjective f hf hfs, fun r => ?_⟩
  have h3 := hG (U T r)
  rw [← hUf, hval he', hval he] at h3
  exact OnePoint.coe_injective h3

theorem Germ.trans (h : Germ x y s t) (h' : Germ y v t u) : Germ x v s u := by
  obtain ⟨ε, hε, ς, h0, hς⟩ := h
  obtain ⟨δ, hδ, τ, h1, hτ⟩ := h'
  have hN : Icc (s - ε) (s + ε) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hc : Tendsto ς (𝓝 s) (𝓝 t) := by
    have := hς.cont.continuousAt hN
    rwa [ContinuousAt, h0] at this
  have h2 := inter_mem hN (hc (Icc_mem_nhds (show t - δ < t by linarith) (show t < t + δ by linarith)))
  obtain ⟨d, hd, hds⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h2
  rw [Real.closedBall_eq_Icc] at hds
  refine ⟨d, hd, τ ∘ ς, by rw [Function.comp, h0, h1], ?_, ?_, fun r hr => ?_⟩
  · exact hτ.cont.comp (hς.cont.mono fun r hr => (hds hr).1) fun r hr => (hds hr).2
  · exact fun a ha b hb hab => hτ.mono (hds ha).2 (hds hb).2 (hς.mono (hds ha).1 (hds hb).1 hab)
  · rw [Function.comp, hτ.pos _ (hds hr).2, hς.pos _ (hds hr).1]

theorem Germ.add (h : Germ x y s t) (z : ℂ) : Germ (fun r => x r + z) (fun r => y r + z) s t := by
  obtain ⟨ε, hε, ς, h0, hς⟩ := h
  exact ⟨ε, hε, ς, h0, hς.cont, hς.mono, fun r hr => by
    show y (ς r) + z = x r + z
    rw [hς.pos r hr]⟩

theorem germ_of_fol {r : ℝ} {ς : ℝ → ℝ} (h : Fol x y r t ς) (hs : s ∈ Ioo r t) :
    Germ x y s (ς s) := by
  refine ⟨min (s - r) (t - s), lt_min (by linarith [hs.1]) (by linarith [hs.2]), ς, rfl, ?_⟩
  exact h.mono' (by linarith [min_le_left (s - r) (t - s)]) (by linarith [min_le_right (s - r) (t - s)])

/-- Freshness is transported by an isomorphism of the past. -/
theorem Fr.iso {T T' : ℝ} (e : Iic T ≃o Iic T') (h : ∀ r : Iic T, y (e r) = x r) (r : Iic T)
    (hr : Fr x r) : Fr y (e r) := by
  intro N hN
  rw [h r]
  let M : Set ℝ := {q | ∀ hq : q ≤ T, ((e ⟨q, hq⟩ : Iic T') : ℝ) ∈ N}
  have hM : M ∈ 𝓝 (r : ℝ) := by
    have hc : ContinuousAt (fun q : Iic T => ((e q : Iic T') : ℝ)) r :=
      (continuous_subtype_val.comp e.continuous).continuousAt
    have h1 := hc hN
    rw [nhds_subtype_eq_comap] at h1
    obtain ⟨A, hA, hAN⟩ := h1
    exact mem_of_superset hA fun q hq hqT => hAN (show ((⟨q, hqT⟩ : Iic T) : ℝ) ∈ A from hq)
  refine fun hcl => hr M hM (closure_mono ?_ hcl)
  rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
  have hqT : q ≤ T' := le_trans hq1 (e r).2
  obtain ⟨a, ha⟩ := e.surjective ⟨q, hqT⟩
  have hav : ((e a : Iic T') : ℝ) = q := by rw [ha]
  refine ⟨a, ⟨?_, fun hM' => hq2 ?_⟩, ?_⟩
  · have : e a ≤ e r := by show ((e a : Iic T') : ℝ) ≤ e r; rw [hav]; exact hq1
    exact e.le_iff_le.1 this
  · have := hM' a.2
    rwa [show (⟨(a : ℝ), a.2⟩ : Iic T) = a from rfl, hav] at this
  · rw [← h a, hav]

end IGBlueprint.Lib.N28_4Fin
