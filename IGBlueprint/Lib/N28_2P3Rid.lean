import IGBlueprint.Lib.N28_2P3FibSeg
import IGBlueprint.Lib.N28_2P3Nes
import IGBlueprint.Lib.N28_2P3Ret

/-!
# Node 28.2, piece P3, assembly: the ride on the tail

`rides_tail`: if the tail of the ray, seen in the half-plane of the opening, is read from the field in the chart `χ`, then
the ray itself is read. The two parametrizations by arc type and the time of the ray differ by a clock; it is strictly
increasing because the tip of the ray is not constant on an interval.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint.Lib.N27_1Fin (phys)

/-- The ray after the time `τ` starts at the image of the origin. -/
theorem tip_start {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T) {o : Opening} (hz : 0 < o.z.im)
    (ho : o.a.w = -e.U τ) : (e.inward τ).tip 0 = o.f 0 := by
  have h1 := N28_1Fin.inward_W0 e τ
  have h2 : radialTip (e.inward τ).W 0 = cis ((e.inward τ).W 0) :=
    N23_1.radialTip_at_zero ((hg.2.2.2 τ hτ).2.2.2 0 (by simpa using hτ)).1
  show radialTip _ 0 = _
  rw [h2, N24_3Fin.cis_inward, N24_1Fin.f_zero hz, ho]
  simp

/-- **The tail of a geometric ray in the half-plane of an opening**: it starts at the origin and stays in the closed
half-plane, and a clock runs through it. -/
theorem tail_clock {e : PlaneRay} {T τ S : ℝ} (hg : e.geometricTo T) (hS : S ≤ T) (hτ : τ ≤ S) {o : Opening}
    (hz : 0 < o.z.im) (ho : o.a.w = -e.U τ) :
    ((tail o e τ S).start = pt 0 ∧ (tail o e τ S).trace ⊆ closure half) ∧
    ∃ φ : unitInterval → unitInterval, Monotone φ ∧ Function.Surjective φ ∧ ∀ u : unitInterval,
      (tail o e τ S).run (φ u) = sinv o ((e.inward τ).tip ((S - τ) * u).toNNReal) := by
  have hb : 0 ≤ S - τ := sub_nonneg.2 hτ
  have hle : ∀ u ∈ unitInterval, τ + (((S - τ) * u).toNNReal : ℝ) ≤ S := fun u hu => by
    rw [Real.coe_toNNReal _ (mul_nonneg hb hu.1)]
    nlinarith [hu.2]
  have hc : ContinuousOn (fun u : ℝ => sinv o ((e.inward τ).tip ((S - τ) * u).toNNReal)) unitInterval :=
    (continuous_sinv hz).comp_continuousOn (((hg.2.2.2 τ (hτ.trans hS)).2.2.1).comp
      (Continuous.continuousOn (by fun_prop)) fun u hu => (hle u hu).trans hS)
  obtain ⟨φ, h1, h2, h3⟩ := N5_2Fin.exists_clock hc
  have h3 : ∀ u : unitInterval, (tail o e τ S).run (φ u) = sinv o ((e.inward τ).tip ((S - τ) * u).toNNReal) := h3
  refine ⟨⟨?_, ?_⟩, φ, h1, h2, h3⟩
  · have h0 : φ 0 = 0 := by
      obtain ⟨a, ha⟩ := h2 0
      exact le_antisymm ((h1 (show 0 ≤ a from bot_le)).trans ha.le) bot_le
    have h4 := h3 0
    rw [h0] at h4
    show (tail o e τ S).run ((0 : unitInterval) : ℝ) = _
    rw [h4]
    show sinv o ((e.inward τ).tip ((S - τ) * 0).toNNReal) = _
    rw [mul_zero, Real.toNNReal_zero, tip_start hg (hτ.trans hS) hz ho, sinv_of_ne (N24_1Fin.f_ne_pole hz (by simp)),
      N24_1Fin.inv_f hz (by simp)]
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu⟩ := h2 ⟨v, hv⟩
    have h4 := h3 u
    rw [hu] at h4
    show (tail o e τ S).run v ∈ _
    rw [show (tail o e τ S).run v = _ from h4]
    exact sinv_half hz (N27_1Fin.inward_tip_spec hg ((hle u u.2).trans hS)).1

/-- **The ray rides on the segment of its tail.** The interval ends when the tail meets the image of the inner edge. -/
theorem rides_seg {e : PlaneRay} {T τ S : ℝ} {D : Set ℂ} {N : Nest} {G χ : ℂ → ℂ} {β : ℂ → ℝ} {c : ℂ} {o : Opening}
    {m : ℝ} {s : Side} (hg : e.geometricTo T) (hS : S ≤ T) (hτ : τ < S) (hz : 0 < o.z.im) (ho : o.a.w = -e.U τ)
    (hN : N.valid) (hm : -2 < m) (hI : Inlay N (seen D (e.trace τ) o) c G β)
    (hχ : ∀ z ∈ Hb N.outer, phys (e.trace τ) o (G z) = χ z)
    (hfin : ((launchOf (.one s 0 m) G β).segment N (tail o e τ S)).finish ∈ N.inner.edge.trace) :
    ∃ τ' ∈ Ioc τ S, Rides N χ ((launchOf (.one s 0 m) G β).segment N (tail o e τ S)) e.η τ τ' := by
  obtain ⟨⟨hstart, hhalf⟩, φ, hφm, hφs, hφ⟩ := tail_clock hg hS hτ.le hz ho
  have hVH : seen D (e.trace τ) o ⊆ H := fun z hz' => Hp_sub o hz'.1
  have hA := N28_2P2b.inlay_valid hN hVH hI (s := s) hm
  set c := tail o e τ S with hc
  set A := launchOf (.one s 0 m) G β with hAd
  have hemb : ∀ w : ℂ, A.embed (pt w) = pt (G w) := fun w => rfl
  set K0 := closure (onSphere N.inner.inside) with hK0
  set K := closure (onSphere N.outer.inside) with hK
  set E := A.embed '' N.inner.edge.trace with hEd
  set Q := c.firstTime E with hQd
  set J := InverseOn A.embed K with hJd
  have hKK : K0 ⊆ K := N4_1.closure_inner_subset hN
  have hedge : N.inner.edge.trace ⊆ K0 := by
    refine Subset.trans ?_ frontier_subset_closure
    rw [N4_1.frontier_of_valid hN.1]
    exact subset_union_left
  have hJ : ∀ x ∈ K, J (A.embed x) = x := fun x hx => by
    have h1 := Classical.epsilon_spec (p := fun y => y ∈ K ∧ A.embed y = A.embed x) ⟨x, hx, rfl⟩
    exact hA.2.2.2.1 h1.1 hx h1.2
  have hsub : (c.through E).trace ⊆ A.embed '' K0 := N4_1.segment_trace_subset hN hA hstart hhalf
  have hQI : Q ∈ Icc (0 : ℝ) 1 := N4_1.firstTime_mem c E
  have hrun : ∀ r ∈ Icc (0 : ℝ) 1, (c.through E).run r = c.run (Q * r) := fun r hr => N1_1.part_run c hQI hr
  have hin : ∀ r ∈ Icc (0 : ℝ) 1, c.run (Q * r) ∈ A.embed '' K0 := fun r hr => hrun r hr ▸ hsub ⟨r, hr, rfl⟩
  -- the segment and its clock
  set M : ℝ → Sph := J ∘ (c.through E).run with hM
  have hMc : ContinuousOn M unitInterval :=
    (N4_1.continuousOn_inverseOn hN hA).comp (N17_2Window.continuous_run _).continuousOn fun r hr => hsub ⟨r, hr, rfl⟩
  obtain ⟨ψ, hψm, hψs, hψ⟩ := N5_2Fin.exists_clock hMc
  have hseg : A.segment N c = Curve.ofFun M := rfl
  have hψ0 : ψ 0 = 0 := by
    obtain ⟨a, ha⟩ := hψs 0
    exact le_antisymm ((hψm (show 0 ≤ a from bot_le)).trans ha.le) bot_le
  have hψ1 : ψ 1 = 1 := by
    obtain ⟨a, ha⟩ := hψs 1
    exact le_antisymm le_top (ha.ge.trans (hψm (show a ≤ 1 from le_top)))
  have hψc : Continuous ψ := hψm.continuous_of_surjective hψs
  have hφc : Continuous φ := hφm.continuous_of_surjective hφs
  have hMx : ∀ r ∈ Icc (0 : ℝ) 1, ∃ y ∈ closure (points N.inner.inside), M r = pt y ∧ c.run (Q * r) = pt (G y) :=
    fun r hr => by
      obtain ⟨x, hx, hx'⟩ := hin r hr
      obtain ⟨y, hy, rfl⟩ := N4_1Chain.exists_pt hN.1 hx
      refine ⟨y, ?_, ?_, hx'.symm⟩
      · rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]; exact hy
      · show J ((c.through E).run r) = _
        rw [hrun r hr, ← hx', hJ _ (hKK hx)]
  -- the end of the segment
  have hhit : c.run Q ∈ E := by
    obtain ⟨x, hx, hx'⟩ := hin 1 ⟨zero_le_one, le_rfl⟩
    rw [mul_one] at hx'
    have h1 : (Curve.ofFun M).run 1 = M 1 := by
      have := hψ 1
      rw [hψ1] at this; exact this
    have h2 : M 1 = x := by
      show J ((c.through E).run 1) = _
      rw [hrun 1 ⟨zero_le_one, le_rfl⟩, mul_one, ← hx', hJ _ (hKK hx)]
    have h3 : (Curve.ofFun M).run 1 ∈ N.inner.edge.trace := hfin
    rw [h1, h2] at h3
    exact ⟨x, h3, hx'⟩
  have hQ0 : 0 < Q := by
    refine lt_of_le_of_ne hQI.1 fun h => ?_
    rw [← h, show c.run 0 = pt 0 from hstart, ← hA.2.1] at hhit
    obtain ⟨x, hx, hx'⟩ := hhit
    have h0 : realPt 0 ∈ K := N4_1.realPt_mem_closure hN.2.2.1 (Ioo_subset_Icc_self (N28_2P2b.zero_mem_Ioo hN.2.2.1))
    have h1 : x = realPt 0 := hA.2.2.2.1 (hKK (hedge hx)) h0 (by rw [hx']; simp [realPt])
    rw [h1] at hx
    rcases N4_1Chain.real_edge hN.1 hx with h2 | h2
    · exact hN.1.1.ne' h2
    · exact hN.1.2.1.ne h2
  -- the end time
  have hb : 0 < S - τ := sub_pos.2 hτ
  obtain ⟨a, ha⟩ := hφs ⟨Q, hQI⟩
  have ha0 : 0 < (a : ℝ) := by
    refine lt_of_le_of_ne a.2.1 fun h => ?_
    have h1 : a = 0 := Subtype.ext h.symm
    obtain ⟨b, hb'⟩ := hφs 0
    have h2 : φ 0 = 0 := le_antisymm ((hφm (show 0 ≤ b from bot_le)).trans hb'.le) bot_le
    rw [h1, h2] at ha
    exact hQ0.ne (congrArg Subtype.val ha)
  set τ' := τ + (S - τ) * a with hτ'
  have hτ'm : τ' ∈ Ioc τ S := ⟨by have := mul_pos hb ha0; linarith, by nlinarith [a.2.2]⟩
  let u : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one ((t - τ) / (S - τ))
  have hu : ∀ t ∈ Icc τ τ', (u t : ℝ) = (t - τ) / (S - τ) := fun t ht => by
    have h1 : (t - τ) / (S - τ) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 ht.1) hb.le,
      (div_le_one hb).2 (by linarith [ht.2.trans hτ'm.2])⟩
    show ((projIcc 0 1 zero_le_one ((t - τ) / (S - τ)) : unitInterval) : ℝ) = _
    rw [projIcc_of_mem zero_le_one h1]
  have hum : Monotone u := fun x y hxy => monotone_projIcc _ (div_le_div_of_nonneg_right (by linarith) hb.le)
  have huτ' : u τ' = a := Subtype.ext (by
    rw [hu τ' ⟨hτ'm.1.le, le_rfl⟩, hτ', add_sub_cancel_left, mul_div_cancel_left₀ _ hb.ne'])
  have huc : Continuous u := continuous_projIcc.comp (by fun_prop)
  have hq : ∀ t ∈ Icc τ τ', (φ (u t) : ℝ) / Q ∈ Icc (0 : ℝ) 1 := fun t ht => by
    have h1 : φ (u t) ≤ φ a := hφm (huτ' ▸ hum ht.2)
    rw [ha] at h1
    exact ⟨div_nonneg (φ (u t)).2.1 hQ0.le, (div_le_one hQ0).2 h1⟩
  let g : ℝ → ℝ := fun t => ψ (projIcc 0 1 zero_le_one ((φ (u t) : ℝ) / Q))
  have hgm : Monotone g := fun x y hxy => hψm (monotone_projIcc _
    (div_le_div_of_nonneg_right (show (φ (u x) : ℝ) ≤ φ (u y) from hφm (hum hxy)) hQ0.le))
  have hgv : ∀ t (ht : t ∈ Icc τ τ'), g t = ψ ⟨(φ (u t) : ℝ) / Q, hq t ht⟩ := fun t ht => by
    show ((ψ (projIcc 0 1 zero_le_one ((φ (u t) : ℝ) / Q)) : unitInterval) : ℝ) = _
    rw [projIcc_of_mem zero_le_one (hq t ht)]
  -- the ray on the clock
  have hval : ∀ t ∈ Icc τ τ', ∃ y ∈ closure (points N.inner.inside), (Curve.ofFun M).run (g t) = pt y ∧
      (e.inward τ).tip (t - τ).toNNReal = o.f (G y) := fun t ht => by
    obtain ⟨y, hy, h1, h2⟩ := hMx _ (hq t ht)
    rw [mul_div_cancel₀ _ hQ0.ne', hφ (u t), hu t ht, mul_div_cancel₀ _ hb.ne'] at h2
    have h3 : (e.inward τ).tip (t - τ).toNNReal ≠ o.poleImage := fun h => by
      rw [h] at h2
      unfold sinv at h2
      rw [ite_eq_left rfl] at h2
      exact OnePoint.coe_ne_infty _ h2.symm
    rw [sinv_of_ne h3] at h2
    have h4 : o.inv ((e.inward τ).tip (t - τ).toNNReal) = G y := OnePoint.coe_injective h2
    refine ⟨y, hy, ?_, ?_⟩
    · rw [hgv t ht, hψ, h1]
    · rw [← h4, N24_1Fin.f_inv hz h3]
  refine ⟨τ', hτ'm, hτ'm.1, ⟨g, ?_, ?_, ?_, ?_, ?_⟩, ?_, hfin⟩
  · exact (continuous_subtype_val.comp (hψc.comp (continuous_projIcc.comp
      ((continuous_subtype_val.comp (hφc.comp huc)).div_const Q)))).continuousOn
  · intro x hx y hy hxy
    refine lt_of_le_of_ne (hgm hxy.le) fun h => ?_
    have h0 : ∀ v ∈ Icc x y, (e.inward τ).tip (v - τ).toNNReal = (e.inward τ).tip (x - τ).toNNReal := fun v hv => by
      have h1 : g v = g x := le_antisymm ((hgm hv.2).trans h.ge) (hgm hv.1)
      obtain ⟨p, -, h2, h3⟩ := hval v ⟨hx.1.trans hv.1, hv.2.trans hy.2⟩
      obtain ⟨p', -, h2', h3'⟩ := hval x hx
      rw [h1, h2'] at h2
      rw [h3, h3', OnePoint.coe_injective h2]
    have hx0 : 0 ≤ x - τ := sub_nonneg.2 hx.1
    have hy0 : 0 ≤ y - τ := sub_nonneg.2 hy.1
    obtain ⟨v, hv, h1⟩ := N27_1Fin.inward_tip_move hg (s := τ) (u := (x - τ).toNNReal) (w := (y - τ).toNNReal)
      ((Real.toNNReal_lt_toNNReal_iff (by linarith)).2 (by linarith))
      (by rw [Real.coe_toNNReal _ hy0]; linarith [hy.2.trans hτ'm.2])
    have h2 := h0 (τ + v) ⟨by linarith [(Real.toNNReal_le_iff_le_coe).1 hv.1],
      by linarith [(Real.le_toNNReal_iff_coe_le hy0).1 hv.2]⟩
    rw [add_sub_cancel_left, Real.toNNReal_coe] at h2
    exact h1 h2
  · have h0 : u τ = 0 := Subtype.ext (by rw [hu τ ⟨le_rfl, hτ'm.1.le⟩]; simp)
    have h1 : φ 0 = 0 := by
      obtain ⟨b, hb'⟩ := hφs 0
      exact le_antisymm ((hφm (show 0 ≤ b from bot_le)).trans hb'.le) bot_le
    rw [hgv τ ⟨le_rfl, hτ'm.1.le⟩]
    have : (⟨(φ (u τ) : ℝ) / Q, hq τ ⟨le_rfl, hτ'm.1.le⟩⟩ : unitInterval) = 0 := Subtype.ext (by simp [h0, h1])
    rw [this, hψ0]; rfl
  · rw [hgv τ' ⟨hτ'm.1.le, le_rfl⟩]
    have : (⟨(φ (u τ') : ℝ) / Q, hq τ' ⟨hτ'm.1.le, le_rfl⟩⟩ : unitInterval) = 1 :=
      Subtype.ext (by simp [huτ', ha, hQ0.ne'])
    rw [this, hψ1]; rfl
  · intro t ht
    obtain ⟨y, hy, h1, h2⟩ := hval t ht
    have h3 := (N27_1Fin.inward_tip_spec hg (s := τ) (t := (t - τ).toNNReal) (by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 ht.1)]; linarith [ht.2.trans hτ'm.2])).2.2
    rw [Real.coe_toNNReal _ (sub_nonneg.2 ht.1), add_sub_cancel, h2] at h3
    rw [hseg, h1, ← h3]
    refine hχ y ?_
    rcases closed_cap hN.1 hy with h4 | ⟨x, hx, rfl⟩
    · exact Or.inl h4
    · have h5 := hN.2.2.2.1
      have h6 := hN.2.2.2.2
      exact Or.inr ⟨x, ⟨(h6.1.trans h5.1).trans_le hx.1, (hx.2.trans_lt h5.2.1).trans h6.2.1⟩, rfl⟩
  · intro r hr
    obtain ⟨b, hb'⟩ := hψs ⟨r, hr⟩
    obtain ⟨y, hy, h6, -⟩ := hMx b b.2
    have h7 : (Curve.ofFun M).run r = M b := by rw [← hψ b, hb']
    rw [hseg, h7, h6]; exact hy

/-- **The reading on the tail is a reading of the ray.** -/
theorem rides_tail {e : PlaneRay} {T τ S ρ r k m : ℝ} {s : Side} {D : Set ℂ} {N : Nest} {G χ : ℂ → ℂ} {β α : ℂ → ℝ}
    {c : ℂ} {O : Window} {h : Fld O} (hg : e.geometricTo T) (hS : S ≤ T) (hτ : τ < S) (hr : r ∈ Ioo 0 fullTurn)
    (hN : N.valid) (hm : -2 < m) (hI : Inlay N (seen D (e.trace τ) (opn ρ r s e τ)) c G β)
    (hχ : ∀ z ∈ Hb N.outer, G z ≠ seat r ∧ phys (e.trace τ) (opn ρ r s e τ) (G z) = χ z)
    (hR : ReadsIn k m s N G χ α (tail (opn ρ r s e τ) e τ S) h) :
    ∃ τ' ∈ Ioc τ S, LandRead k N s χ α h e.η τ τ' := by
  obtain ⟨-, h1, κ, h2, h3⟩ := hR
  obtain ⟨τ', h4, h5⟩ := rides_seg (s := s) hg hS hτ (o := opn ρ r s e τ) (show (0 : ℝ) < 1 from one_pos) rfl hN hm hI
    (fun z hz => (hχ z hz).2) h1
  refine ⟨τ', h4, m, κ, hm, h2, ?_⟩
  have h6 : Rides N χ ((launchOf (.one s 0 m) G 0).segment N (tail (opn ρ r s e τ) e τ S)) e.η τ τ' := h5
  rw [← h3] at h6
  exact h6

end IGBlueprint.Lib.N28_2P3
