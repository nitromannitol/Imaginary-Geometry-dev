import IGBlueprint.Lib.S2_N11_4FrWNear

/-!
# Node 11.4: room after the rear segments (P6)

`rearRoomC : RearRoomStepC`: `RearRoomStep` with the clause for continuous drivers in place of `Tube.beyond`
(`N11_4FrWJunk`: the clause with `Tube.beyond` speaks about an unspecified number). `rear_route`: the route of the
models lies in the alternative domain. Then a finite cover of the crossings.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4FrW

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fre InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N11_4R (boxValid)

variable {J : Junction} {r₀ : ℝ} {K₁ U S : Set Sph}

theorem exch_line {t : ℝ} (ht : t ≠ 0) : exchange (realPt t) = realPt (-t⁻¹) := by
  show exchange (pt (t : ℂ)) = pt ((-t⁻¹ : ℝ) : ℂ)
  rw [N33_1Fin.exchange_pt (by exact_mod_cast ht)]
  push_cast
  rfl

/-- **The route of the models**, in the hull of the fronts. -/
theorem rear_route (hJ : J.OK) (D : FreeDomain J r₀ K₁ U S)
    (hu : ∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) {x : Curve}
    (hx : x ∈ (J.box .free).F.K) :
    ∃ ρ : Curve, Route (J.box .free).X.longer J.e (J.box .free).F.box J.δ x ρ ∧ ρ.trace ⊆ S := by
  have hbox := hJ.models.midBox J.i
  have hex : ∀ s, ∃ y : Curve, J.e.wallValue (J.p.wall s) ≠ 0 → y ∈ (J.edge J.h s).K := fun s => by
    by_cases h : J.e.wallValue (J.p.wall s) ≠ 0
    · obtain ⟨c, h1, h2, h3⟩ := hu s h
      exact ⟨_, fun _ => (hJ.models.edgeBox J.h s h).crossing c h1 h2 h3⟩
    · exact ⟨x, fun k => (h k).elim⟩
  choose y hy using hex
  obtain ⟨ρ, q, hR, -⟩ := hJ.models.routed J.i J.h J.j J.a J.b hJ.fits x hx y hy
  have hR' : Route (J.box .free).X.longer J.e (J.box .free).F.box J.δ x ρ := by
    have e : (J.mid J.i).box = (J.A.mid J.i).B := hbox.box
    show Route (J.A.mid J.i).longer J.e (J.mid J.i).box J.δ x ρ
    rw [e]; exact hR
  refine ⟨ρ, hR', ?_⟩
  have hxs : x.start ∈ half := cross_half hbox.valid hx ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hcl : ρ.trace ⊆ closure half := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.1.eq_or_lt with rfl | h0
    · exact subset_closure ((show ρ.run 0 = x.start from hR.start) ▸ hxs)
    rcases hu.2.eq_or_lt with rfl | h1
    · exact (show ρ.run 1 = _ from hR.finish) ▸ D.hull_half D.base
    · exact subset_closure (hR.inside ⟨u, ⟨h0, h1⟩, rfl⟩)
  have hfol : (J.A.mid J.i).longer.follows ρ := by
    obtain ⟨al, hal, h⟩ := hR.room
    refine ⟨al, hal, fun i hi z hz => h i hi z hz ⟨?_, hcl ?_⟩⟩
    · show sdist z z < J.δ
      rw [CurveBorel.sdist_self]; exact hJ.models.pos
    · have h1 := div_mem hal i hi.le
      have h2 := div_mem hal (i + 1) hi
      have h3 : (ρ.part (al i) (al (i + 1))).trace = ρ.run '' uIcc (al i) (al (i + 1)) :=
        N11_3Fin.seg_trace (N11_3Fin.run_cont ρ) h1 h2
      rw [h3] at hz
      obtain ⟨w, hw, e⟩ := hz
      exact ⟨w, ordConnected_Icc.uIcc_subset h1 h2 hw, e⟩
  have hbr := hJ.models.narrower J.i ρ hfol
  refine D.outer ρ ?_ ?_ hcl
  · have e : (J.mid J.i).outer = (J.A.mid J.i).broad := hbox.outer
    show (J.mid J.i).outer.follows ρ
    rw [e]; exact hbr
  · rw [hR.start]
    exact (hbox.valid.2.2.2.2.2.2.2.1 x hx).2.1

/-- A point of the line of the chart near the end, short of the marks, is not on a rear segment. -/
theorem rear_wall (hJ : J.OK) (D : FreeDomain J r₀ K₁ U S) {r : Side → ℝ} {a : ChordData} {b ℓ : Side → ℝ}
    (C : FreeChart J r r₀ K₁ U a b ℓ) {s : Side} {w : ℝ} (hw : w ∈ s.ray) (hwb : |w| < b s) {u : Curve}
    (hu : (J.box .free).F.rear u) (hK : (J.box .free).F.segment u ∈ (J.box .free).F.K) : a.f (realPt w) ∉ u.trace := by
  have hbox := hJ.models.midBox J.i
  have hv : boxValid (J.box .free).F J.N J.H := hbox.valid
  have hE := hv.1
  obtain ⟨η, hη, y₀, -, -, hn, hp, -⟩ := tips hv (hJ.models.midInner J.i)
  set E := (J.box .free).F.box with hEd
  have hr1 := D.range.1
  have hr2 := D.range.2
  intro hmem
  have hcl : realPt w ∈ closure half ∧ realPt w ∉ half :=
    ⟨N2_9.realPt_mem_closure_half w, fun ⟨z, hz, e⟩ => by
      obtain rfl := OnePoint.coe_injective e
      exact lt_irrefl _ (show ((w : ℂ)).im > 0 from hz)⟩
  have hoff : a.f (realPt w) ∉ U := C.region ▸ bd_off C.good hcl.1 hcl.2
  obtain ⟨z, hz1, hz2, e⟩ : ∃ z : ℂ, z.re ∈ Ico (0:ℝ) (9 / 2) ∧ |z.im| ≤ 1 ∧ E.F z = a.f (realPt w) := by
    rcases (rear_split hE hn hu).1 hmem with h | h
    · obtain ⟨z, hz, e⟩ := cross_sub hv hK h
      exact ⟨z, ⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2, e⟩
    · rw [hp] at h
      obtain ⟨z, hz, e⟩ := h
      exact ⟨z, ⟨by linarith [hz.1.1], hz.1.2⟩, by linarith [hz.2, hη.1], e⟩
  rcases lt_trichotomy z.re r₀ with h | h | h
  · refine hoff (D.inner ⟨z, ⟨⟨by linarith [hz1.1], h⟩, by linarith⟩, e⟩)
  · rcases (C.wall _ hcl.1 hcl.2).1 ⟨z, ⟨h, by linarith⟩, e⟩ with h1 | ⟨s', x, hx, h1, h2⟩
    · exact OnePoint.coe_ne_infty _ h1
    · have h3 : w = x := Complex.ofReal_injective (OnePoint.coe_injective h1)
      subst h3
      have h4 : s' = s := by
        have q1 : 0 < s'.sign * w := hx
        have q2 : 0 < s.sign * w := hw
        cases s <;> cases s' <;> simp [Side.sign] at q1 q2 ⊢ <;> linarith
      rw [h4] at h2
      linarith
  · -- inside the block
    have ho : IsOpen (E.F '' ro r₀ (9 / 2) (8 / 5)) :=
      im_open hE (ro_open _ _ _) (ro_ins (by linarith) (by norm_num) (by norm_num))
    have hcU : a.f (realPt w) ∈ closure U := by
      rw [← C.region]
      exact ((C.good.2.1.2 _ hcl.1).mono subset_closure).mem_closure_image hcl.1
    obtain ⟨p, ⟨z', hz', rfl⟩, hp2⟩ := mem_closure_iff.1 hcU _ ho ⟨z, ⟨⟨h, hz1.2⟩, by linarith⟩, e⟩
    obtain ⟨q, hq, eU⟩ := D.comp
    have h5 : E.F z' ∈ (halfᶜ ∪ K₁)ᶜ := connectedComponentIn_subset _ _ (eU ▸ hp2)
    exact h5 (Or.inr (D.block ⟨z', ⟨⟨hz'.1.1.le, hz'.1.2.le⟩, hz'.2.le⟩, rfl⟩))

attribute [-instance] curveTopology in
/-- A compact family of curves is covered by finitely many balls. -/
theorem cover {K : Set Curve} (hK : compactCurves K) {η : Curve → ℝ} (hη : ∀ x ∈ K, 0 < η x) :
    ∃ t : Finset Curve, (∀ x ∈ t, x ∈ K) ∧ ∀ k ∈ K, ∃ x ∈ t, x.fd k < η x := by
  have h := K_compact hK
  rw [N74_1Scale.curveTopology_eq] at h
  obtain ⟨t, h1, h2⟩ := h.elim_nhds_subcover (fun x => ball x (η x)) fun x hx => ball_mem_nhds x (hη x hx)
  refine ⟨t, h1, fun k hk => ?_⟩
  obtain ⟨x, hx, hkx⟩ := mem_iUnion₂.1 (h2 hk)
  exact ⟨x, hx, by rw [mem_ball, dist_comm] at hkx; exact hkx⟩

/-- **P6**, for continuous drivers. -/
theorem rearRoomC : RearRoomStepC := by
  intro J hJ r₀ K₁ U S D r a b ℓ C hu
  have hbox := hJ.models.midBox J.i
  have hv : boxValid (J.box .free).F J.N J.H := hbox.valid
  have hE := hv.1
  obtain ⟨η, hη, y₀, -, -, hn, hp, -⟩ := tips hv (hJ.models.midInner J.i)
  have hr1 := D.range.1
  have hr2 := D.range.2
  have hreg : a.reverse.region = U := (N11_4FrV.rev_region a).trans C.region
  have hb0 : ∀ s, 0 < b s := fun s => (C.short s).1.trans (C.short s).2
  set m : Side → ℝ := fun s => (b s.opp)⁻¹ with hm
  have hm0 : ∀ s, 0 < m s := fun s => inv_pos.2 (hb0 _)
  have hp0 : (J.box .free).F.small.patch 0 ⊆ zone (J.box .free).F.box := by
    rw [hp]
    refine image_mono fun z hz => ?_
    have h1 : |z.im| < 1 := by linarith [hz.2, hη.1]
    exact ⟨⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith⟩, by linarith [hz.1.1], by linarith⟩
  have hgoal : J.e.turn (pt 0) = a.reverse.f pole := by
    have h1 : a.launch = J.e.turn (pt 0) := by
      rw [C.launch]
      show (J.mid J.i).endAt.turn (pt 0) = _
      rw [hbox.side]
    show _ = a.f (exchange pole)
    rw [N33_1Fin.exchange_pole]
    exact h1.symm
  have hinj : ∀ v ∈ closure half, ∀ v' ∈ closure half, a.reverse.f v ∉ K₁ → a.reverse.f v' = a.reverse.f v → v' = v := by
    intro v hv1 v' hv2 h1 h2
    have h3 := C.inj _ (N11_4FrV.exchange_cl hv1) _ (N11_4FrV.exchange_cl hv2) h1 h2
    rw [← N3_2.exchange_exchange v', h3, N3_2.exchange_exchange]
  have hbx : (J.box .free).F.box.F '' rc 0 2 1 ⊆ a.reverse.region := by
    rw [hreg]
    exact (image_mono fun z hz => (⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩ :
      z ∈ {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5})).trans D.inner
  -- one crossing
  have loc : ∀ x ∈ (J.box .free).F.K, ∃ η : ℝ, 0 < η ∧ ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ k ∈ (J.box .free).F.K, x.fd k < η →
      ∀ u, (J.box .free).F.rear u → (J.box .free).F.segment u = k → ∀ δ, 0 < δ → δ ≤ δ0 →
        beyondC (J.box .free).X.longer a.reverse (r ∘ Side.opp) δ u := by
    intro x hx
    obtain ⟨ρ, hR, hρS⟩ := rear_route hJ D hu hx
    refine rear_local (m := m) (M := fun s => m s + 1) hv hn hp0 hJ.models.pos hx hR (N11_4FrV.rev_good C)
      (hreg ▸ D.comp) D.closed hgoal ?_ (D.hull_off.mono_left hρS) hbx hinj
      ⟨fun _ => 0, fun s => r s.opp, fun s => ⟨N11_4FrV.check_word C s, zero_add _⟩⟩
      (fun s => ⟨hm0 s, lt_add_one _⟩) ?_
    · rintro _ ⟨w, hw, rfl⟩
      rw [hreg]
      exact D.hull_in ⟨hρS ⟨w, Ioo_subset_Icc_self hw, rfl⟩, hR.inside ⟨w, hw, rfl⟩⟩
    · intro s y hy u hur
      have hy0 : 0 < y := (hm0 s).trans (by linarith [show m s + 1 ≤ y from hy])
      have hs0 : s.sign * y ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hy0.ne'
      have e : a.reverse.f (realPt (s.sign * y)) = a.f (realPt (s.opp.sign * y⁻¹)) := by
        show a.f (exchange _) = _
        rw [exch_line hs0]
        congr 2
        cases s <;> simp [Side.sign, Side.opp, inv_neg]
      rw [e]
      have hyi : 0 < y⁻¹ := inv_pos.2 hy0
      refine rear_wall hJ D C (s := s.opp) ?_ ?_ hur hur.2.2.1
      · show 0 < s.opp.sign * (s.opp.sign * y⁻¹)
        cases s <;> simpa [Side.sign, Side.opp] using hy0
      · have h1 : |s.opp.sign * y⁻¹| = y⁻¹ := by
          cases s <;> simp [Side.sign, Side.opp, abs_of_pos hy0]
        rw [h1]
        have h2 : m s < y := by linarith [show m s + 1 ≤ y from hy]
        exact inv_lt_of_inv_lt₀ (hb0 _) h2
  -- the cover
  choose! ηf hηf δf hδf hloc using loc
  obtain ⟨t, htK, ht⟩ : ∃ t : Finset Curve, (∀ x ∈ t, x ∈ (J.box .free).F.K) ∧
      ∀ k ∈ (J.box .free).F.K, ∃ x ∈ t, x.fd k < ηf x := cover (hv.2.2.2.2.2.2.1) hηf
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ t, δ ≤ δf x := by
    rcases t.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, h1⟩ := t.exists_min_image δf h
      exact ⟨δf x, hδf x (htK x hx), h1⟩
  refine ⟨δ, hδ, fun k hk u hur huk => ?_⟩
  obtain ⟨x, hx, hxk⟩ := ht k hk
  exact hloc x (htK x hx) k hk hxk u hur huk δ hδ (hδt x hx)

end IGBlueprint.Lib.N11_4FrW
