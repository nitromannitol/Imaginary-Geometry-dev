import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.N59_2FinTip
import IGBlueprint.Lib.N13_1FinXi

/-!
# Node 77.3, first clause: the chart after a path that touches the real line

`low_fine`: let `b` be a simple path in the closed half-plane that ends inside the open half-plane. The chart of the
component of the rest with ends at the tip and at infinity takes each of these two values at one point only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N7_3Fin (closed_cases realPt_not_half)
open IGBlueprint.Lib.N17_2Chart (mem_half)
open QuantumZipper (H)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {f : SphereMap}

/-- A coordinate which is finite on the closed half-plane. -/
def Mo (q : Sph) : ℂ := if q = pole then 0 else (value q + Complex.I)⁻¹

theorem mo_pt (w : ℂ) : Mo (pt w) = (w + Complex.I)⁻¹ := by
  unfold Mo; rw [ite_eq_right (show pt w ≠ pole from OnePoint.coe_ne_infty w)]; rfl

theorem add_I_ne {w : ℂ} (h : 0 ≤ w.im) : w + Complex.I ≠ 0 := fun e => by
  have := congrArg Complex.im e
  simp at this
  linarith

theorem im_nonneg {w : ℂ} (h : pt w ∈ closure half) : 0 ≤ w.im := by
  rcases closed_cases h with ⟨z, hz, e⟩ | e | ⟨x, e⟩
  · rw [← OnePoint.coe_injective e]; exact le_of_lt hz
  · exact absurd e (OnePoint.coe_ne_infty _)
  · rw [show w = (x : ℂ) from OnePoint.coe_injective e]; simp

theorem mo_cont : ContinuousOn Mo (closure half) := by
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h : q = pole
  · subst h
    refine OnePoint.continuousAt_infty'.2 ?_
    have e : Mo ∘ ((↑) : ℂ → Sph) = fun w => (w + Complex.I)⁻¹ := funext mo_pt
    rw [e, show Mo (OnePoint.infty) = 0 from ite_eq_left rfl, coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    refine Filter.tendsto_inv₀_cobounded.comp ?_
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun w => ?_) (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_norm_cobounded_atTop)
    have := norm_sub_le (w + Complex.I) Complex.I
    rw [add_sub_cancel_right, Complex.norm_I] at this
    linarith
  · obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
    refine OnePoint.continuousAt_coe.2 ?_
    have e : Mo ∘ ((↑) : ℂ → Sph) = fun w => (w + Complex.I)⁻¹ := funext mo_pt
    rw [e]
    exact (continuousAt_id.add continuousAt_const).inv₀ (add_I_ne (im_nonneg hq))

theorem mo_inj {p q : Sph} (hp : p ∈ half) (hq : q ∈ half) (h : Mo p = Mo q) : p = q := by
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨w, hw, rfl⟩ := hq
  rw [mo_pt, mo_pt] at h
  exact congrArg pt (add_right_cancel (inv_injective h))

/-- **A chart is not constant on a real interval.** -/
theorem not_const (hf : Sem f) {a b : ℝ} (hab : a < b) (p : Sph) : ¬ ∀ t ∈ Ioo a b, f (realPt t) = p := by
  intro h
  refine N4_5ZB.not_const_on_interval (F := fun z => Mo (f (pt z))) (p := Mo p) ?_ ?_ ?_ hab fun t ht => ?_
  · refine mo_cont.comp (hf.cont.comp OnePoint.continuous_coe.continuousOn ?_) ?_
    · intro z hz
      rcases (show 0 ≤ z.im from hz).eq_or_lt with h1 | h1
      · have : pt z = realPt z.re := congrArg pt (Complex.ext rfl (by simp [← h1]))
        rw [this]; exact realPt_mem _
      · exact subset_closure ⟨z, h1, rfl⟩
    · intro z hz
      refine hf.maps ?_
      rcases (show 0 ≤ z.im from hz).eq_or_lt with h1 | h1
      · have : pt z = realPt z.re := congrArg pt (Complex.ext rfl (by simp [← h1]))
        rw [this]; exact realPt_mem _
      · exact subset_closure ⟨z, h1, rfl⟩
  · have h1 : DifferentiableOn ℂ (fun z => (localCoord f z + Complex.I)⁻¹) H :=
      (hf.diff.add_const _).inv fun z hz => add_I_ne (le_of_lt (hf.mapsH hz))
    refine h1.congr fun z hz => ?_
    show Mo (f (pt z)) = _
    rw [hf.pt_eq hz, mo_pt]
  · intro z hz w hw e
    exact OnePoint.coe_injective (hf.injh (mem_half.2 hz) (mem_half.2 hw)
      (mo_inj (hf.up (mem_half.2 hz)) (hf.up (mem_half.2 hw)) e))
  · exact congrArg Mo (h t ht)

/-- Preimages of connected sets are connected. -/
theorem preimage_conn (hf : Sem f) {D : Set Sph} (hD : IsPreconnected D) (hDU : D ⊆ f '' half) :
    IsPreconnected (half ∩ f ⁻¹' D) := by
  set F : ↥(half : Set Sph) → Sph := fun x => f x.1 with hF
  have h1 : IsPreconnected (F ⁻¹' D) := by
    refine hD.preimage_of_isOpenMap (fun x y e => Subtype.ext (hf.injh x.2 y.2 e)) (fun O hO => ?_) ?_
    · obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
      have e : F '' (Subtype.val ⁻¹' O') = pt '' (localCoord f '' (pt ⁻¹' O' ∩ H)) := by
        ext p
        constructor
        · rintro ⟨⟨_, ⟨z, hz, rfl⟩⟩, hx, rfl⟩
          exact ⟨_, ⟨z, ⟨hx, hz⟩, rfl⟩, (hf.pt_eq hz).symm⟩
        · rintro ⟨_, ⟨z, ⟨hz', hz⟩, rfl⟩, rfl⟩
          exact ⟨⟨pt z, mem_half.2 hz⟩, hz', hf.pt_eq hz⟩
      rw [e]
      refine OnePoint.isOpenMap_coe _ (QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H hf.diff
        (fun z hz w hw h => ?_) ((hO'.preimage OnePoint.continuous_coe).inter QuantumZipper.isOpen_H) inter_subset_right)
      refine OnePoint.coe_injective (hf.injh (mem_half.2 hz) (mem_half.2 hw) ?_)
      exact (hf.pt_eq hz).trans ((congrArg pt h).trans (hf.pt_eq hw).symm)
    · intro p hp
      obtain ⟨q, hq, e⟩ := hDU hp
      exact ⟨⟨q, hq⟩, e⟩
  have h2 := h1.image _ continuous_subtype_val.continuousOn
  have e : (Subtype.val '' (F ⁻¹' D) : Set Sph) = half ∩ f ⁻¹' D := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
    · rintro ⟨h3, h4⟩; exact ⟨⟨p, h3⟩, h4, rfl⟩
  rwa [e] at h2

/-- **A value with one local component is taken at one real point only.** -/
theorem single (hf : Sem f) {p : Sph} (hp : p ∉ f '' half) (hpp : f pole ≠ p)
    (hloc : ∀ O : Set Sph, IsOpen O → p ∈ O → ∃ O' : Set Sph, IsOpen O' ∧ p ∈ O' ∧ ∀ u ∈ half, ∀ v ∈ half,
      f u ∈ O' → f v ∈ O' → ∃ D, IsPreconnected D ∧ D ⊆ f '' half ∧ D ⊆ O ∧ f u ∈ D ∧ f v ∈ D)
    {x y : ℝ} (hx : f (realPt x) = p) (hy : f (realPt y) = p) : x = y := by
  wlog hxy : x < y generalizing x y
  · by_contra hne
    exact hne (this hy hx (lt_of_le_of_ne (not_lt.1 hxy) (Ne.symm hne))).symm
  exfalso
  refine not_const hf hxy p fun c hc => ?_
  by_contra hcp
  set L : Set Sph := closure half ∩ (pt '' {z : ℂ | z.re ≠ c})ᶜ with hL
  have hLc : IsCompact L := half_compact.inter_right
    (OnePoint.isOpenMap_coe _ (isOpen_ne_fun Complex.continuous_re continuous_const)).isClosed_compl
  have hfL : IsClosed (f '' L) := (hLc.image_of_continuousOn (hf.cont.mono inter_subset_left)).isClosed
  have hpL : p ∉ f '' L := by
    rintro ⟨q, ⟨hq, hq'⟩, e⟩
    rcases closed_cases hq with h | h | ⟨t, h⟩
    · exact hp ⟨q, h, e⟩
    · exact hpp (h ▸ e)
    · have : t = c := by
        by_contra h1
        exact hq' ⟨(t : ℂ), by simpa using h1, h.symm⟩
      rw [h, this] at e
      exact hcp e
  obtain ⟨O', hO', hpO', key⟩ := hloc _ hfL.isOpen_compl hpL
  have near : ∀ t : ℝ, f (realPt t) = p → ∃ z ∈ H, z.re = t ∧ f (pt z) ∈ O' := fun t ht => by
    have h1 : Tendsto (fun s : ℝ => pt ((t : ℂ) + s * Complex.I)) (𝓝[>] 0) (𝓝[closure half] (realPt t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun s : ℝ => pt ((t : ℂ) + s * Complex.I) := OnePoint.continuous_coe.comp (by fun_prop)
        have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        have e : pt ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = realPt t := by simp [realPt]
        rwa [e] at h2
      · filter_upwards [self_mem_nhdsWithin] with s hs
        refine subset_closure (mem_half.2 ?_)
        simpa using hs
    have h2 := (hf.cont _ (realPt_mem t)).tendsto.comp h1
    rw [ht] at h2
    obtain ⟨s, h3, h4⟩ := ((h2.eventually (hO'.mem_nhds hpO')).and self_mem_nhdsWithin).exists
    exact ⟨(t : ℂ) + s * Complex.I, show 0 < ((t : ℂ) + s * Complex.I).im by simpa using h4, by simp, h3⟩
  obtain ⟨z₁, a1, a2, a3⟩ := near x hx
  obtain ⟨z₂, b1, b2, b3⟩ := near y hy
  obtain ⟨D, d1, d2, d3, d4, d5⟩ := key _ (mem_half.2 a1) _ (mem_half.2 b1) a3 b3
  have hC := preimage_conn hf d1 d2
  have hre : ContinuousOn (fun q : Sph => (value q).re) (half ∩ f ⁻¹' D) := by
    refine ContinuousOn.mono (s := {q | q ≠ pole}) ?_ fun q hq e => ?_
    · intro q hq
      obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq
      exact (OnePoint.continuousAt_coe.2 Complex.continuous_re.continuousAt).continuousWithinAt
    · exact N17_2Comp.pole_not_mem_half (show pole ∈ half from e ▸ hq.1)
  have h1 := (hC.image _ hre).Icc_subset ⟨pt z₁, ⟨mem_half.2 a1, d4⟩, rfl⟩ ⟨pt z₂, ⟨mem_half.2 b1, d5⟩, rfl⟩
  obtain ⟨q, ⟨⟨z, hz, rfl⟩, hqD⟩, hqc⟩ := h1 (show c ∈ _ from ⟨by
    show (value (pt z₁)).re ≤ c
    rw [show value (pt z₁) = z₁ from rfl, a2]; exact hc.1.le, by
    show c ≤ (value (pt z₂)).re
    rw [show value (pt z₂) = z₂ from rfl, b2]; exact hc.2.le⟩)
  refine d3 hqD ⟨pt z, ⟨subset_closure (mem_half.2 hz), ?_⟩, rfl⟩
  rintro ⟨z', hz', e⟩
  rw [OnePoint.coe_injective e] at hz'
  exact hz' hqc

/-- **The chart after a path with an interior tip has single ends.** -/
theorem low_fine {b : Curve} {U : Set Sph} (hs : b.Simple) (hb : b.finish ∈ half) (hbp : pole ∉ b.trace)
    (hU : IsComp (half \ b.trace) U) (hf : ChordChart f U b.finish pole) : Fine f := by
  obtain ⟨⟨hun, hcont⟩, h0, hp⟩ := hf
  have hUh : U ⊆ half \ b.trace := by
    obtain ⟨z, -, rfl⟩ := hU; exact connectedComponentIn_subset _ _
  have hUe : f '' half = U := hun.2.2.1.image_eq
  have hcomp : ∀ D : Set Sph, IsPreconnected D → D ⊆ half \ b.trace → (D ∩ U).Nonempty → D ⊆ U := by
    intro D h1 h2 ⟨q, hq, hqU⟩
    obtain ⟨z, -, e⟩ := hU
    rw [e] at hqU ⊢
    rw [connectedComponentIn_eq hqU]
    exact h1.subset_connectedComponentIn hq h2
  have hpU : pole ∉ U := fun h => N17_2Comp.pole_not_mem_half (hUh h).1
  have sem : Sem f := by
    refine ⟨hcont, hun.2.2.1.injOn, fun p h => (hUh (hun.2.2.1.mapsTo h)).1, fun z hz => ?_⟩
    exact (hun.2.2.2.2 z (mem_half.2 hz) fun e => hpU (e ▸ hun.2.2.1.mapsTo (mem_half.2 hz))).differentiableWithinAt
  have hfm : b.finish ∈ b.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hS : IsClosed b.trace := (isCompact_Icc.image (N17_2Window.continuous_run b)).isClosed
  have hne : ∀ t ∈ unitInterval, b.run t ≠ pole := fun t ht e => hbp ⟨t, ht, e⟩
  have hval : ∀ q : Sph, q ≠ pole → pt (value q) = q := fun q hq => N17_2Chart.pt_value hq
  -- the tip
  have tip : ∀ x : ℝ, f (realPt x) = b.finish → x = 0 := fun x hx => by
    set t₀ := value b.finish with ht₀
    have e₀ : pt t₀ = b.finish := hval _ fun e => hbp (e ▸ hfm)
    have ht₀H : t₀ ∈ H := mem_half.1 (e₀ ▸ hb)
    have harc : N59_2Fin.TipArc b.finiteTrace t₀ (fun u => value (b.run u)) ∅ := by
      refine ⟨isCompact_empty, fun u hu => ?_, fun u hu v hv e => hs hu hv ?_, rfl, ?_, fun r _ => id⟩
      · exact ((N4_5.continuousAt_value (hne u hu)).comp (N17_2Window.continuous_run b).continuousAt).continuousWithinAt
      · rw [← hval _ (hne u hu), ← hval _ (hne v hv)]; exact congrArg pt e
      · rw [empty_union]
        ext z
        constructor
        · rintro ⟨u, hu, e⟩; exact ⟨u, hu, by show value (b.run u) = z; rw [e]; rfl⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (hval _ (hne u hu)).symm⟩
    refine single sem (p := b.finish) (fun h => (hUh (hUe ▸ h)).2 hfm) (by rw [hp]; exact fun e => hbp (e ▸ hfm))
      (fun O hO hOt => ?_) hx (by rw [show realPt 0 = pt 0 by simp [realPt], h0])
    have ho : IsOpen (pt ⁻¹' O ∩ H) := (hO.preimage OnePoint.continuous_coe).inter N1_1.isOpen_H
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 ho t₀ ⟨by show pt t₀ ∈ O; rw [e₀]; exact hOt, ht₀H⟩
    obtain ⟨δ', hδ', hδδ, hc⟩ := harc.local_conn hδ
    refine ⟨pt '' ball t₀ δ', OnePoint.isOpenMap_coe _ isOpen_ball, ⟨t₀, mem_ball_self hδ', e₀⟩, ?_⟩
    rintro u hu v hv ⟨u', hu', eu⟩ ⟨v', hv', ev⟩
    have hfu : f u ∈ U := hun.2.2.1.mapsTo hu
    have hfv : f v ∈ U := hun.2.2.1.mapsTo hv
    have hu2 : u' ∉ b.finiteTrace := fun h => (hUh hfu).2 (eu ▸ h)
    have hv2 : v' ∉ b.finiteTrace := fun h => (hUh hfv).2 (ev ▸ h)
    set C := connectedComponentIn (ball t₀ δ \ b.finiteTrace) u' with hC
    have hCs : C ⊆ ball t₀ δ \ b.finiteTrace := connectedComponentIn_subset _ _
    have huC : u' ∈ C := mem_connectedComponentIn ⟨ball_subset_ball hδδ hu', hu2⟩
    have hD : pt '' C ⊆ U := hcomp _ (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn)
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨mem_half.2 (hδO (hCs hz).1).2, (hCs hz).2⟩) ⟨f u, ⟨u', huC, eu⟩, hfu⟩
    exact ⟨pt '' C, isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn, hUe ▸ hD,
      by rintro _ ⟨z, hz, rfl⟩; exact (hδO (hCs hz).1).1, ⟨u', huC, eu⟩, ⟨v', hc _ ⟨hu', hu2⟩ _ ⟨hv', hv2⟩, ev⟩⟩
  -- infinity
  have pol : ∀ x : ℝ, f (realPt x) ≠ pole := fun x hx => by
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [show realPt 0 = pt 0 by simp [realPt], h0] at hx
      exact hbp (hx ▸ hfm)
    have sem' : Sem (f ∘ exchange) := by
      have h1 := Fine.exch
      refine ⟨hcont.comp h1.cont h1.maps, sem.injh.comp h1.injh h1.up, sem.up.comp h1.up, ?_⟩
      refine (sem.diff.comp h1.diff h1.mapsH).congr fun z hz => ?_
      show value (f (exchange (pt z))) = value (f (pt (localCoord exchange z)))
      rw [h1.pt_eq hz]
    have him : (f ∘ exchange) '' half = U := by rw [image_comp, exch_half, hUe]
    have h1 : -x⁻¹ = 0 := by
      refine single sem' (p := pole) (by rw [him]; exact hpU) ?_ (fun O hO hOt => ?_) ?_ (y := 0) ?_
      · show f (exchange pole) ≠ pole
        rw [N17_2Ends.exchange_pole, h0]; exact fun e => hbp (e ▸ hfm)
      · have h2 : IsCompact ((pt ⁻¹' (O ∩ b.traceᶜ))ᶜ) := by
          have h3 := (OnePoint.isOpen_iff_of_mem (s := O ∩ b.traceᶜ) ⟨hOt, hbp⟩).1 (hO.inter hS.isOpen_compl)
          exact h3.2
        obtain ⟨R, hR⟩ := h2.isBounded.subset_closedBall 0
        have h4 : ∀ z : ℂ, R < ‖z‖ → pt z ∈ O ∧ pt z ∉ b.trace := fun z hz => by
          by_contra h5
          have h6 := hR (show z ∈ (pt ⁻¹' (O ∩ b.traceᶜ))ᶜ from h5)
          rw [mem_closedBall_zero_iff] at h6
          linarith
        have h5 : IsPreconnected (pt '' {z : ℂ | 0 < z.im ∧ R < ‖z‖}) :=
          (N4_5ZA.isPreconnected_out R).image _ OnePoint.continuous_coe.continuousOn
        refine ⟨(pt '' closedBall 0 R)ᶜ, ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl,
          by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e, fun u hu v hv hu' hv' => ?_⟩
        have h6 : ∀ u ∈ half, (f ∘ exchange) u ∈ (pt '' closedBall (0 : ℂ) R)ᶜ → (f ∘ exchange) u ∈ U ∧
            (f ∘ exchange) u ∈ pt '' {z : ℂ | 0 < z.im ∧ R < ‖z‖} := fun u hu hu' => by
          have h7 : (f ∘ exchange) u ∈ U := him ▸ ⟨u, hu, rfl⟩
          obtain ⟨z, hz, e⟩ := (hUh h7).1
          refine ⟨h7, z, ⟨hz, not_le.1 fun h8 => hu' ⟨z, mem_closedBall_zero_iff.2 h8, e⟩⟩, e⟩
        obtain ⟨u1, u2⟩ := h6 u hu hu'
        obtain ⟨v1, v2⟩ := h6 v hv hv'
        exact ⟨_, h5, him ▸ hcomp _ h5 (by rintro _ ⟨z, hz, rfl⟩; exact ⟨mem_half.2 hz.1, (h4 z hz.2).2⟩) ⟨_, u2, u1⟩,
          by rintro _ ⟨z, hz, rfl⟩; exact (h4 z hz.2).1, u2, v2⟩
      · show f (exchange (realPt (-x⁻¹))) = pole
        rw [DefectA03.exchange_realPt (neg_ne_zero.2 (inv_ne_zero hx0))]
        rw [show -(-x⁻¹)⁻¹ = x by field_simp]
        exact hx
      · show f (exchange (realPt 0)) = pole
        rw [show realPt 0 = pt 0 by simp [realPt], N7_1C.exchange_zero]; exact hp
    exact inv_ne_zero hx0 (neg_eq_zero.1 h1)
  have hchart : ChordChart f U b.finish pole := ⟨⟨hun, hcont⟩, h0, hp⟩
  refine ⟨sem, ?_, ?_⟩
  · rintro p (rfl | rfl | h)
    · rw [h0]; exact kor_half hb
    · rw [hp]; exact kor_pole
    · exact kor_half (sem.up h)
  · intro p h1 q h2 e
    rcases h2 with rfl | rfl | h2
    · rw [h0] at e
      rcases closed_cases h1 with h3 | h3 | ⟨x, h3⟩
      · exact absurd hfm (e ▸ (hUh (hun.2.2.1.mapsTo h3)).2)
      · rw [h3, hp] at e; exact absurd hfm (e ▸ hbp)
      · rw [h3] at e; rw [h3, tip x e]; simp [realPt]
    · rw [hp] at e
      rcases closed_cases h1 with h3 | h3 | ⟨x, h3⟩
      · exact absurd (hun.2.2.1.mapsTo h3) (e ▸ hpU)
      · exact h3
      · rw [h3] at e; exact absurd e (pol x)
    · have h3 : f p ∈ U := e ▸ hun.2.2.1.mapsTo h2
      by_cases h4 : p ∈ half
      · exact sem.injh h4 h2 e
      · exact absurd h3 (chart_out hpU hchart hpU h1 h4)

end IGBlueprint.Lib.N77_3Fin.Sup
