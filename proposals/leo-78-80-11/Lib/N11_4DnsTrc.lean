import IGBlueprint.Lib.N11_4CardMRestore

/-! # 11.4, `density_record`: the trace of the recorded middle

On the event `C.mTest L D out false` the recorded middle piece keeps all points of the curve whose level, seen
from either end, is at least `L - D`. So two curves with the same record have the same trace in the half plane
between these two levels. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory OnePoint

namespace IGBlueprint.R11w.Dns
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

local notation "I" => unitInterval

/-- Under a fitting label the curve is cut at its last visit of the gate, before level `L - d`. The proof is that
of `Lib.N11_4.gate_cut`, which states only level zero. -/
theorem gate_cut_level {A : ArcLabel} {e : End} {L n d : ℝ} {extra : Bool} (hB : A.B.valid)
    (hm : A.margins e L n extra) {x : Curve} (hx : x.Simple) (hc : halfChord x)
    (hf : A.fits e d extra x) :
    ∃ θ, LastIn (e.outward x) (A.gate e d) θ ∧ ∀ u ∈ Icc 0 θ, low (L - d) (turned e x u) := by
  set δ : SphereMap := dilation (Real.exp (-(e.sign * d))) with hδ
  have δc : Continuous δ := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have back : ∀ z, dilation (Real.exp (e.sign * d)) (δ z) = z := fun z => dil_cancel _ z
  have δi : Function.Injective δ := fun p q h => by rw [← back p, ← back q, h]
  have δ0 : δ (pt 0) = pt 0 := by rw [hδ, dil_pt, mul_zero]
  have δp : δ pole = pole := rfl
  have δhalf : ∀ z ∈ half, δ z ∈ half := fun z hz => dil_half hz
  -- the rescaled curve is again a simple half chord
  obtain ⟨κ0, hκ0, cs, crun⟩ := map_clock hx δc δi
  have h0 : x.run 0 = pt 0 := hc.1
  have h1 : x.run 1 = pole := hc.2.1
  have chc : halfChord (x.map δ) := by
    refine ⟨?_, ?_, ?_⟩
    · show (x.map δ).run 0 = pt 0
      rw [crun 0 unitInterval.zero_mem, hκ0.zero, h0, δ0]
    · show (x.map δ).run 1 = pole
      rw [crun 1 unitInterval.one_mem, hκ0.one, h1, δp]
    · rintro _ ⟨u, hu, rfl⟩
      rw [crun u hu]
      have m : x.run (κ0 u) ∈ closure half := hc.2.2 ⟨κ0 u, hκ0.maps hu, rfl⟩
      have sub : δ '' half ⊆ half := by
        rintro _ ⟨z, hz, rfl⟩
        exact δhalf z hz
      exact closure_mono sub (image_closure_subset_closure_image δc (mem_image_of_mem δ m))
  set a := e.outward x with ha
  obtain ⟨as_, a0, a1⟩ := outward_facts hx hc e
  obtain ⟨κ, hκ, as', hrun⟩ := map_clock as_ δc δi
  set a' := a.map δ with ha'
  have eo : e.outward (zoomEnd e d x) = a' := by
    show e.outward (x.map δ) = (e.outward x).map δ
    cases e
    · rfl
    · have r : ∀ c : Curve, End.top.outward c = c.rev := fun c => ite_eq_right (by decide)
      rw [r, r]
      exact N3_2.rev_map isCompact_univ (subset_univ _) δc.continuousOn
  have endout : ∀ t ∈ I, e.turn (a.run t) = pt 0 ∨ e.turn (a.run t) = pole → δ (a.run t) ∉ half := by
    intro t _ h
    have : a.run t = pt 0 ∨ a.run t = pole := by
      cases e
      · rwa [turn_bottom] at h
      · rw [turn_top] at h
        rcases h with h | h
        · exact Or.inr (by rw [← N3_2.exchange_exchange (a.run t), h, exch_zero])
        · exact Or.inl (by rw [← N3_2.exchange_exchange (a.run t), h, exch_pole])
    rcases this with h | h <;> rw [h]
    · rw [δ0]; exact half_not_zero
    · rw [δp]; exact half_not_pole
  have n0 : a'.run 0 ∉ half := by
    rw [hrun 0 unitInterval.zero_mem, hκ.zero]
    exact endout 0 unitInterval.zero_mem (Or.inl a0)
  have n1 : a'.run 1 ∉ half := by
    rw [hrun 1 unitInterval.one_mem, hκ.one]
    exact endout 1 unitInterval.one_mem (Or.inr a1)
  have hp : A.B.passes a' := eo ▸ hf.1
  obtain ⟨l, hl, htr⟩ := passes_last hB as' n0 n1 hp
  have hmar := (hm (x.map δ) chc cs hf).1
  change (A.B.toV (e.outward (zoomEnd e d x))).trace ⊆ e.near (-L) at hmar
  rw [eo, htr] at hmar
  have lI : l ∈ I := Ioo_subset_Icc_self hl.mem
  have surj : ∀ u ∈ I, ∃ w ∈ I, κ w = u := by
    intro u hu
    have := intermediate_value_Icc zero_le_one hκ.cont
    rw [hκ.zero, hκ.one] at this
    exact this hu
  refine ⟨κ l, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact hκ.zero ▸ hκ.mono unitInterval.zero_mem lI hl.mem.1
  · exact hκ.one ▸ hκ.mono lI unitInterval.one_mem hl.mem.2
  · refine ⟨δ (a.run (κ l)), ?_, back _⟩
    rw [← hrun l lI]
    exact hl.hit
  · rintro u hu ⟨q, hq, e1⟩
    have uI : u ∈ I := ⟨(hκ.maps lI).1.trans hu.1.le, hu.2⟩
    obtain ⟨w, hw, rfl⟩ := surj u uI
    refine hl.out w ⟨(hκ.mono.lt_iff_lt lI hw).1 hu.1, hw.2⟩ ?_
    have : q = δ (a.run (κ w)) := by rw [← e1]; exact (dil_cancel' _ q).symm
    rw [hrun w hw, ← this]
    exact hq
  · intro u hu
    have uI : u ∈ I := ⟨hu.1, hu.2.trans (hκ.maps lI).2⟩
    obtain ⟨w, hw, rfl⟩ := surj u uI
    have m : a'.run w ∈ e.near (-L) :=
      hmar ⟨w, ⟨hw.1, (hκ.mono.le_iff_le hw lI).1 hu.2⟩, rfl⟩
    change low (- -L) (e.turn (a'.run w)) at m
    have e2 : turned e x (κ w) = dilation (Real.exp (-d)) (e.turn (a'.run w)) := by
      rw [← turn_dil, hrun w hw, back]
      rfl
    rw [e2, low_dil]
    rcases m with m | ⟨mn, m⟩
    · exact Or.inl m
    · exact Or.inr ⟨mn, by linarith⟩

/-- The middle piece between the two last visits contains all points which are not before them. -/
theorem trace_between {x : Curve} (hx : x.Simple) (g : PairOfCuts) (θ : End → ℝ)
    (h : ∀ e, LastIn (e.outward x) (g e) (θ e))
    (hsep : ∀ u ∈ Icc 0 (θ .bottom), ∀ v ∈ Icc 0 (θ .top), x.run u ≠ x.rev.run v) {b : ℝ}
    (hl : ∀ e, ∀ u ∈ Icc 0 (θ e), low b (turned e x u)) :
    (x.betweenCuts g).trace ⊆ x.trace ∧
      ∀ z ∈ x.trace, ¬ low b z → ¬ low b (exchange z) → z ∈ (x.betweenCuts g).trace := by
  obtain ⟨ψ, hψ, hs, hrun⟩ := rev_clock hx
  set s := θ .bottom with es
  set r := θ .top with er
  have eo : End.top.outward x = x.rev := ite_eq_right (by decide)
  have eb' : End.bottom.outward x = x := ite_eq_left rfl
  have hb : LastIn x (g .bottom) s := h .bottom
  have ht : LastIn x.rev (g .top) r := h .top
  have hr : r ∈ I := Ioo_subset_Icc_self ht.mem
  have hsI : s ∈ I := Ioo_subset_Icc_self hb.mem
  set t := 1 - ψ r with et
  have htI : t ∈ I := symm_mem (hψ.maps hr)
  have hst : s < t := by
    by_contra hn
    exact hsep t ⟨htI.1, not_lt.1 hn⟩ r ⟨hr.1, le_rfl⟩ (hrun r hr).symm
  have eb : x.ends g .bottom = x.part 0 s := cut_eq hx hb
  have eu : x.ends g .top = x.rev.part 0 r := cut_eq hs ht
  have em : x.betweenCuts g = x.part s t := by
    unfold Curve.betweenCuts Curve.between
    rw [eb, eu, N1_1J.part_finish, N1_1J.part_finish, hrun r hr,
      N15_8Fin.firstTime_run hx hsI, N15_8Fin.firstTime_run hx htI]
  obtain ⟨α, hα, a0, a1⟩ := along_part hx hsI htI hst
  rw [em]
  constructor
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨α u, hα.maps u hu, (hα.run u hu).symm⟩
  · rintro _ ⟨w, hw, rfl⟩ n1 n2
    have sw : s ≤ w := by
      by_contra hn
      refine n1 ?_
      have := hl .bottom w ⟨hw.1, (not_le.1 hn).le⟩
      rwa [turned, turn_bottom, eb'] at this
    have wt : w ≤ t := by
      by_contra hn
      refine n2 ?_
      have m := intermediate_value_Icc zero_le_one hψ.cont
      rw [hψ.zero, hψ.one] at m
      obtain ⟨v, hv, ev⟩ := m (symm_mem hw)
      have vr : v ≤ r := by
        refine (hψ.mono.le_iff_le hv hr).1 ?_
        rw [ev]
        linarith [not_le.1 hn]
      have := hl .top v ⟨hv.1, vr⟩
      rw [turned, turn_top, eo, hrun v hv, ev, sub_sub_cancel] at this
      exact this
    have m := intermediate_value_Icc zero_le_one hα.cont
    rw [a0, a1] at m
    obtain ⟨u, hu, e⟩ := m ⟨sw, wt⟩
    exact ⟨u, hu, by rw [hα.run u hu, e]⟩

theorem trace_middle {p : Profile} {A : Scheme} {L D : ℝ} (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (C : Copy A)
    (hD : 40 * L < D) (out : Bool) {x : Curve} (hx : x ∈ C.mTest L D out false) :
    (C.middle L D out x).trace ⊆ x.trace ∧ ∀ z ∈ x.trace, ¬ low (L - D) z → ¬ low (L - D) (exchange z) →
      z ∈ (C.middle L D out x).trace := by
  obtain ⟨hM, hfit⟩ := hx
  have h : ∀ e, ∃ θ, LastIn (e.outward x) (C.mCut L D out e) θ ∧ ∀ u ∈ Icc 0 θ, low (L - D) (turned e x u) := by
    intro e
    have v : (C.label out e).valid e L 8 true := (hA e).1 _
    obtain ⟨θ, h1, h2⟩ := gate_cut_level v.1 v.2.2.2.2.2.1 hM.2.1 hM.1 (hfit e)
    exact ⟨θ, h1, fun u hu => low_mono (by linarith [height_ge C hL D out e]) (h2 u hu)⟩
  choose θ hθ using h
  exact trace_between hM.2.1 _ θ (fun e => (hθ e).1)
    (sep_of_low θ fun e u hu => low_mono (by linarith) ((hθ e).2 u hu)) fun e => (hθ e).2

/-- **Two curves with one record have the same trace between the two levels.** -/
theorem trace_eq_of_middle {p : Profile} {A : Scheme} {L D : ℝ} (hL : 0 < L) (hA : ∀ e, (A e).valid p e L)
    (C : Copy A) (hD : 40 * L < D) (out : Bool) {x y : Curve} (hx : x ∈ C.mTest L D out false)
    (hy : y ∈ C.mTest L D out false) (e : C.middle L D out x = C.middle L D out y) {z : ℂ}
    (h1 : Real.exp (L - D) ≤ ‖z‖) (h2 : ‖z‖ ≤ Real.exp (D - L)) (hz : pt z ∈ y.trace) : pt z ∈ x.trace := by
  have n0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le h1
  have z0 : z ≠ 0 := norm_pos_iff.1 n0
  refine (trace_middle hL hA C hD out hx).1 (e ▸ (trace_middle hL hA C hD out hy).2 _ hz ?_ ?_)
  · rintro (k | ⟨-, k⟩)
    · exact z0 (OnePoint.coe_injective k)
    · change Real.log ‖z‖ < L - D at k
      exact absurd h1 (not_le.2 ((Real.log_lt_iff_lt_exp n0).1 k))
  · have ex : exchange (pt z) = pt (-z⁻¹) := by
      rw [N17_2Raw.exchange_pt z0, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
    rw [ex]
    rintro (k | ⟨-, k⟩)
    · exact z0 (by simpa using (OnePoint.coe_injective k : -z⁻¹ = 0))
    · change Real.log ‖-z⁻¹‖ < L - D at k
      rw [norm_neg, norm_inv, Real.log_inv] at k
      have : D - L < Real.log ‖z‖ := by linarith
      exact absurd h2 (not_le.2 ((Real.lt_log_iff_exp_lt n0).1 this))

end IGBlueprint.R11w.Dns

#print axioms IGBlueprint.R11w.Dns.trace_eq_of_middle
