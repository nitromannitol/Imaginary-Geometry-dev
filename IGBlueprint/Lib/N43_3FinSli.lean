import IGBlueprint.Lib.N43_3FinSliGeo

/-!
# Node 43.3: the slit chart exists, and it is unique

`slitStep : SlitStep`. `pln_of_valid`: every valid slit chart is, on the closed half-plane, a map as in `Pln`, with its own
marks; so all facts of `Pln` hold for the chosen chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

variable {a : ArmInput}

theorem half_diff : half \ a.first.trace = pt '' (H \ a.first.finiteTrace) := by
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hp⟩; exact ⟨z, ⟨hz, hp⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hp⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, hp⟩

theorem valid_of_pln (h : Arc a) {Φ : ℂ → ℂ} {τ : ℂ → ℝ} {op sd ot : ℝ} (P : Pln a Φ τ op sd ot) :
    (⟨atInfinity Φ, τ, op, sd, ot⟩ : ArmSlit).valid a := by
  have hcont : ContinuousOn (atInfinity Φ) (closure half) := N13_1Fin.lift_cont P.cont P.inf
  have hbij : BijOn (atInfinity Φ) half (half \ a.first.trace) := by
    rw [half_diff]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨Φ z, P.conf.2.mapsTo hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
      exact congrArg pt (P.conf.2.injOn hz hw (OnePoint.coe_injective e))
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, e⟩ := P.conf.2.surjOn hw
      exact ⟨pt z, ⟨z, hz, rfl⟩, congrArg pt e⟩
  have hreg : IsRegion (half \ a.first.trace) := by
    refine ⟨N1_1.isOpen_half.sdiff (N13_1Fin.Stub.closed _), ?_⟩
    rw [← hbij.image_eq]
    exact N1_2.isRegion_half.2.image _ (hcont.mono subset_closure)
  have hm : ∀ {x y : ℝ}, realPt '' Icc x y ⊆ closure half := by
    rintro x y _ ⟨r, -, rfl⟩; exact N13_1Fin.realPt_mem r
  have hsd0 := P.sdp
  have hot := P.otp
  have hs0 : atInfinity Φ (realPt 0) = realPt a.x := congrArg pt P.at0
  have hsS : atInfinity Φ (realPt sd) = pt a.z := congrArg pt P.atS
  have hsT : atInfinity Φ (realPt ot) = realPt a.x := congrArg pt P.atT
  have hin : ∀ {x y : ℝ}, InjOn (fun r : ℝ => Φ r) (Icc x y) → InjOn (fun r => atInfinity Φ (realPt r)) (Icc x y) :=
    fun hi r hr t ht e => hi hr ht (OnePoint.coe_injective e)
  obtain ⟨c, hc⟩ := P.near
  refine ⟨⟨⟨N1_2.isRegion_half, hreg, hbij, hcont.mono subset_closure, fun z hz _ => ?_⟩, hcont⟩, rfl, ⟨c, ?_⟩, P.lift, ?_,
    P.opn, P.sdp, P.otp, congrArg pt P.atO, ?_, ?_, ?_⟩
  · exact (P.conf.1 z (N17_2Chart.mem_half.1 hz)).differentiableAt (N1_1.isOpen_H.mem_nhds (N17_2Chart.mem_half.1 hz))
  · rw [← Metric.cobounded_eq_cocompact]; exact hc
  · rw [← Metric.cobounded_eq_cocompact]; exact P.zero
  · rw [h.finish]; exact hs0
  · refine line_map_eq (N14_1.simple_rev h.simple) P.sdp (hcont.mono hm) (hin P.injL) ?_ ?_ fun r hr => ?_
    · exact hs0.trans (by rw [N31_6.start_rev, h.finish])
    · exact hsS.trans (by rw [N31_6.finish_rev, h.start])
    · rw [N14_1.trace_rev_eq]; exact P.mid r ⟨hr.1, hr.2.trans hot.le⟩
  · refine line_map_eq h.simple P.otp (hcont.mono hm) (hin P.injR) ?_ ?_ fun r hr => ?_
    · exact hsS.trans h.start.symm
    · exact hsT.trans h.finish.symm
    · exact P.mid r ⟨hsd0.le.trans hr.1, hr.2⟩

/-- **The slit chart exists.** -/
theorem slitStep : SlitStep := fun a h => by
  obtain ⟨Φ, τ, op, sd, ot, P⟩ := exists_pln h
  exact ⟨_, valid_of_pln h P⟩

/-- The seed is the only real point which goes to the seed. -/
theorem Pln.tip (h : Arc a) {Φ : ℂ → ℂ} {τ : ℂ → ℝ} {op sd ot : ℝ} (P : Pln a Φ τ op sd ot) {r : ℝ} (hr : Φ r = a.z) :
    r = sd := by
  have hz : 0 < a.z.im := h.seed
  have h0 := P.sdp
  have h1 := P.otp
  rcases le_or_gt r 0 with h2 | h2
  · have := (P.realL r h2).1; rw [hr] at this; exact absurd this hz.ne'
  rcases le_or_gt ot r with h3 | h3
  · have := (P.realR r h3).1; rw [hr] at this; exact absurd this hz.ne'
  rcases le_total r sd with h4 | h4
  · exact P.injL ⟨h2.le, h4⟩ ⟨h0.le, le_rfl⟩ (hr.trans P.atS.symm)
  · exact P.injR ⟨h4, h3.le⟩ ⟨le_rfl, h1.le⟩ (hr.trans P.atS.symm)

/-- The landing point is reached only from its two accesses, on `[0, ∞)`. -/
theorem Pln.foot {Φ : ℂ → ℂ} {τ : ℂ → ℝ} {op sd ot : ℝ} (P : Pln a Φ τ op sd ot) {r : ℝ} (hr : Φ r = a.x)
    (h0 : 0 ≤ r) (h1 : r ≤ ot) : r = 0 ∨ r = ot := by
  rcases le_total r sd with h4 | h4
  · exact .inl (P.injL ⟨h0, h4⟩ ⟨le_rfl, P.sdp.le⟩ (hr.trans P.at0.symm))
  · exact .inr (P.injR ⟨h4, h1⟩ ⟨P.otp.le, le_rfl⟩ (hr.trans P.atT.symm))

/-- **Every valid slit chart is the normalized one**: on the closed half-plane it is a map as in `Pln`, with its own marks. -/
theorem pln_of_valid (h : Arc a) {l : ArmSlit} (hl : l.valid a) : ∃ Φ τ, Pln a Φ τ l.opening l.seed l.other ∧
    ∀ z ∈ Hbar, l.f (pt z) = pt (Φ z) := by
  obtain ⟨hext, hinf, ⟨c, hc⟩, -, -, hop, hsd, hot, h0, h1, hrev, hfw⟩ := hl
  obtain ⟨Φ, τ, op, sd, ot, P⟩ := exists_pln h
  have hmap : MapsTo l.f half (pt '' (H \ a.first.finiteTrace)) := by rw [← half_diff]; exact hext.1.2.2.1.mapsTo
  have hval : ∀ z ∈ H, l.f (pt z) = pt (localCoord l.f z) := fun z hz => by
    obtain ⟨w, -, e⟩ := hmap ⟨z, hz, rfl⟩
    show _ = pt (value (l.f (pt z)))
    rw [← e]; rfl
  have hconf : IsConformalBijection (localCoord l.f) H (H \ a.first.finiteTrace) := by
    refine Hydro.isConformalBijection_localCoord ?_
    rw [← half_diff]; exact hext.1
  rw [← Metric.cobounded_eq_cocompact] at hc
  obtain ⟨α, β, hα, hαβ⟩ := exists_aff P.conf P.bdd hconf (tendsto_of_near hc)
  -- the scale is one
  have hα1 : α = 1 := by
    obtain ⟨c', hc'⟩ := P.near
    have e1 := hc'.comp (tendsto_aff hα β (aff_H hα β))
    have e2 : Tendsto (fun z : ℂ => ((α : ℂ) - 1) * z) (cobounded ℂ ⊓ 𝓟 H) (𝓝 (c - c' - β)) := by
      refine ((hc.sub e1).sub_const (β : ℂ)).congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
      rw [Function.comp_apply, (hαβ z hz).1]; ring
    by_contra hne
    have hne' : ((α : ℂ) - 1) ≠ 0 := by
      intro e; exact hne (by exact_mod_cast sub_eq_zero.1 e)
    have := Hydro.neBot_H
    have e3 : Tendsto (fun z : ℂ => ((α : ℂ) - 1) * z) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (cobounded ℂ) :=
      (tendsto_mul_left_cobounded hne').mono_left inf_le_left
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_norm_cobounded_atTop.comp e3) _ e2.norm
  subst hα1
  have hshut : ∀ z ∈ Hbar, pt z ∈ closure half := fun z hz => N9_4Fin.mem_shut.2 hz
  -- the relation up to the boundary
  have hrel : ∀ z ∈ Hbar, l.f (pt z) = pt (Φ (z + β)) := by
    intro z hz
    have hne : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N59_2Fin.mem_closure_uh hz)
    have hsub : (H : Set ℂ) ⊆ Hbar := fun z hz => le_of_lt (show 0 < z.im from hz)
    have t1 : Tendsto (fun w => l.f (pt w)) (𝓝[H] z) (𝓝 (l.f (pt z))) :=
      (hext.2 _ (hshut z hz)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(OnePoint.continuous_coe.tendsto z).mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure ⟨w, hw, rfl⟩⟩)
    have t2 : Tendsto (fun w => pt (Φ (w + β))) (𝓝[H] z) (𝓝 (pt (Φ (z + β)))) := by
      refine (OnePoint.continuous_coe.tendsto _).comp ?_
      have hz' : (z + β : ℂ) ∈ Hbar := by have := aff_Hbar one_pos β z hz; simpa using this
      refine (P.cont _ hz').tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with w hw
      have := aff_Hbar one_pos β w (hsub hw); simpa using this
    refine tendsto_nhds_unique (t1.congr' ?_) t2
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hval w hw, ← (hαβ w hw).1, Complex.ofReal_one, one_mul]
  have hrl : ∀ {r : ℝ} {p : ℂ}, l.f (realPt r) = pt p → Φ ((r + β : ℝ) : ℂ) = p := fun {r p} e => by
    have := (hrel r (ofReal_Hbar r)).symm.trans e
    push_cast; exact OnePoint.coe_injective this
  have hm : ∀ {x y : ℝ}, realPt '' Icc x y ⊆ closure half := by
    rintro x y _ ⟨r, -, rfl⟩; exact N13_1Fin.realPt_mem r
  -- the marks
  have hends : ∀ {x y : ℝ} {d : Curve}, x < y → (linePiece x y).map l.f = d →
      l.f (realPt x) = d.start ∧ l.f (realPt y) = d.finish ∧ ∀ r ∈ Icc x y, l.f (realPt r) ∈ d.trace := by
    rintro x y d hxy rfl
    obtain ⟨-, l2, l3, l4⟩ := line_facts hxy
    obtain ⟨m1, m2, m3⟩ := N59_2Fin.map_facts' (isCompact_Icc.image continuous_realPt) l4.subset (hext.2.mono hm)
    exact ⟨by rw [m1, l2], by rw [m2, l3], fun r hr => by rw [m3, l4]; exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩⟩
  obtain ⟨-, k2, -⟩ := hends hsd hrev
  obtain ⟨-, k3, k4⟩ := hends hot hfw
  rw [N31_6.finish_rev, h.start] at k2
  rw [h.finish] at k3 h1
  have b0 : Φ ((0 + β : ℝ) : ℂ) = a.x := hrl h1
  have bS := P.tip h (hrl k2)
  have bT : Φ ((l.other + β : ℝ) : ℂ) = a.x := hrl k3
  have bO : Φ ((l.opening + β : ℝ) : ℂ) = 0 := hrl h0
  have hsd0 := P.sdp
  have hot0 := P.otp
  have hopn := P.opn
  have hx : (a.x : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hO : l.opening + β = op := P.injO 0 rfl hx.symm _ _ bO P.atO
  have hβ : β = 0 := by
    rw [zero_add] at b0
    have h2 : 0 ≤ β := by
      by_contra hn
      have := P.ltL β (not_le.1 hn)
      rw [b0] at this; simp at this
    rcases P.foot b0 h2 (by linarith) with e | e
    · exact e
    · linarith
  subst hβ
  rw [add_zero] at hO bS bT
  have hT : l.other = ot := by
    have h2 : l.other ≤ ot := by
      by_contra hn
      have := P.ltR _ (not_le.1 hn)
      rw [bT] at this; simp at this
    rcases P.foot bT (hsd.trans hot).le h2 with e | e
    · linarith
    · exact e
  refine ⟨Φ, τ, ?_, fun z hz => ?_⟩
  · rw [hO, bS, hT]; exact P
  · rw [hrel z hz]; simp

end IGBlueprint.Lib.N43_3Fin
