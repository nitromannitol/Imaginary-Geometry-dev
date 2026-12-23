import IGBlueprint.Lib.N37_4FinTop
import IGBlueprint.Lib.N62_3FinChr
import IGBlueprint.Lib.N62_6FinGlu
import QuantumZipper.Proofs.Complex.TopoEilenberg

/-!
# Node 62.6, the mirror: a curve which ends at the pole

`one_end`: the complement in the half-plane of a path which ends at a real point has one component near this point (Eilenberg's logarithm along the
path, and Janiszewski). `Off.one`: so a curve which runs to the pole has one filling. `Off.solv_iff`: it has a hydrodynamic chart if and only if the mirrored
curve has one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA.Topo (HasLogOn exists_lift_exp lift_sub_eq_sub_zero)

/-- **A logarithm along a path** which visits its end only at the end. -/
theorem log_all {γ : C(unitInterval, ℂ)} (h1 : ∀ t, γ t = γ 1 → t = 1) {g : ℂ → ℂ} (hg : ContinuousOn g (range γ)) (h0 : ∀ t, g (γ t) ≠ 0)
    (h : ∀ t < 1, HasLogOn g (γ '' Iic t)) : HasLogOn g (range γ) := by
  let β : C(unitInterval, ℂ) := ⟨fun t => g (γ t), hg.comp_continuous γ.continuous fun t => ⟨t, rfl⟩⟩
  obtain ⟨Λ, hΛ⟩ := exists_lift_exp β h0
  have key : ∀ u v, γ u = γ v → Λ u = Λ v := by
    intro u v huv
    by_cases hu : u = 1
    · subst hu; rw [h1 v huv.symm]
    by_cases hv : v = 1
    · subst hv; rw [h1 u huv]
    have ht : max u v < 1 := max_lt (lt_of_le_of_ne u.2.2 hu) (lt_of_le_of_ne v.2.2 hv)
    obtain ⟨L, hL, hLe⟩ := h _ ht
    let m : C(unitInterval, unitInterval) := ⟨fun s => min s (max u v), continuous_id.min continuous_const⟩
    have hm : ∀ s, γ (m s) ∈ γ '' Iic (max u v) := fun s => ⟨m s, show min s (max u v) ≤ max u v from min_le_right _ _, rfl⟩
    have h2 := lift_sub_eq_sub_zero (β.comp m) (fun s => h0 _) (L := Λ ∘ m) (L' := fun s => L (γ (m s)))
      (Λ.continuous.comp m.continuous) (hL.comp_continuous (γ.continuous.comp m.continuous) hm) (fun s => hΛ _) (fun s => hLe _ (hm s))
    have eu : m u = u := min_eq_left (le_max_left _ _)
    have ev : m v = v := min_eq_left (le_max_right _ _)
    have h3 := (h2 u).trans (h2 v).symm
    simp only [Function.comp_apply, eu, ev, huv] at h3
    exact sub_right_injective h3
  let L : ℂ → ℂ := Function.extend γ Λ 0
  have hL : ∀ t, L (γ t) = Λ t := fun t => Function.FactorsThrough.extend_apply (fun u v h => key u v h) _ t
  refine ⟨L, ?_, ?_⟩
  · have hq : IsQuotientMap (rangeFactorization γ) := by
      have hc : Continuous (rangeFactorization γ) := γ.continuous.subtype_mk _
      exact hc.isClosedMap.isQuotientMap hc rangeFactorization_surjective
    rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
    exact Λ.continuous.congr fun t => (hL t).symm
  · rintro _ ⟨t, rfl⟩
    rw [hL]; exact hΛ t

/-- **One component at the end of a path.** The path `γ` runs in the half-plane to the real point `0`. -/
theorem one_end {γ : C(unitInterval, ℂ)} (h1 : γ 1 = 0) (hH : ∀ t < 1, 0 < (γ t).im) {a b : ℂ}
    (ha : a ∈ IGBlueprint.H \ range γ) (hb : b ∈ IGBlueprint.H \ range γ) (ca : (0 : ℂ) ∈ closure (connectedComponentIn (IGBlueprint.H \ range γ) a))
    (cb : (0 : ℂ) ∈ closure (connectedComponentIn (IGBlueprint.H \ range γ) b)) : b ∈ connectedComponentIn (IGBlueprint.H \ range γ) a := by
  have hlt : ∀ {t : unitInterval}, t ≠ 1 → t < 1 := fun {t} h => lt_of_le_of_ne t.2.2 h
  have hne : ∀ t, γ t = γ 1 → t = 1 := fun t h => by
    by_contra hcon
    have := hH t (hlt hcon)
    rw [h, h1] at this; simp at this
  have hr : ∀ t, a ≠ γ t ∧ b ≠ γ t := fun t => ⟨fun h => ha.2 ⟨t, h.symm⟩, fun h => hb.2 ⟨t, h.symm⟩⟩
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  have hlog : HasLogOn (fun z => (z - a) / (z - b)) (range γ) := by
    refine log_all hne ?_ (fun t => div_ne_zero (sub_ne_zero.2 (hr t).1.symm) (sub_ne_zero.2 (hr t).2.symm)) fun t ht => ?_
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      rintro _ ⟨t, rfl⟩; exact sub_ne_zero.2 (hr t).2.symm
    · have hKt : IsCompact (γ '' Iic t) := isClosed_Iic.isCompact.image γ.continuous
      refine QuantumZipper.CA.Topo.hasLogOn_of_not_separates hKt ?_
      have h0 : (0 : ℂ) ∉ γ '' Iic t := by
        rintro ⟨s, hs, h2⟩
        have := hH s (lt_of_le_of_lt hs ht)
        rw [h2] at this; simp at this
      obtain ⟨r, hr0, hrs⟩ := Metric.isOpen_iff.1 hKt.isClosed.isOpen_compl 0 h0
      obtain ⟨a', ha', ha2⟩ := Metric.mem_closure_iff.1 ca r hr0
      obtain ⟨b', hb', hb2⟩ := Metric.mem_closure_iff.1 cb r hr0
      have hsub : ∀ x, connectedComponentIn (IGBlueprint.H \ range γ) x ⊆ (γ '' Iic t)ᶜ := fun x y hy h => by
        obtain ⟨s, -, h3⟩ := h
        exact (connectedComponentIn_subset _ _ hy).2 ⟨s, h3⟩
      have p1 : IsPreconnected (connectedComponentIn (IGBlueprint.H \ range γ) a ∪ ball 0 r) :=
        IsPreconnected.union a' ha' (by rw [mem_ball']; exact ha2) isPreconnected_connectedComponentIn (convex_ball _ _).isPreconnected
      have p2 : IsPreconnected (connectedComponentIn (IGBlueprint.H \ range γ) a ∪ ball 0 r ∪ connectedComponentIn (IGBlueprint.H \ range γ) b) :=
        IsPreconnected.union b' (Or.inr (by rw [mem_ball']; exact hb2)) hb' p1 isPreconnected_connectedComponentIn
      exact p2.subset_connectedComponentIn (Or.inl (Or.inl (mem_connectedComponentIn ha)))
        (union_subset (union_subset (hsub a) hrs) (hsub b)) (Or.inr (mem_connectedComponentIn hb))
  have h2 := QuantumZipper.CA.Topo.not_separates_of_hasLogOn hK ha.2 hb.2 hlog
  have hZ : IsClosed {z : ℂ | z.im ≤ 0} := isClosed_le Complex.continuous_im continuous_const
  have hin : range γ ∩ {z : ℂ | z.im ≤ 0} = {0} := by
    ext w
    constructor
    · rintro ⟨⟨t, rfl⟩, h3⟩
      by_cases ht : t = 1
      · rw [ht, h1]; rfl
      · exact absurd h3 (not_le.2 (hH t (hlt ht)))
    · rintro rfl
      exact ⟨⟨1, h1⟩, show ((0:ℂ)).im ≤ 0 by simp⟩
  have e : (univ : Set ℂ) \ {z : ℂ | z.im ≤ 0} = IGBlueprint.H := by
    ext w; exact ⟨fun h => show 0 < w.im from not_le.1 h.2, fun h => ⟨trivial, show ¬ w.im ≤ 0 from not_le.2 h⟩⟩
  have h3 := N37_4Fin.sep (U := univ) hK (subset_univ _) (by simpa using hZ) (hin ▸ isPreconnected_singleton) h2 (by
    rw [e]
    exact N29_7Fin.convex_H.isPreconnected.subset_connectedComponentIn ha.1 subset_rfl hb.1)
  have e2 : (univ : Set ℂ) \ (range γ ∪ {z : ℂ | z.im ≤ 0}) = IGBlueprint.H \ range γ := by
    ext w
    refine ⟨fun h => ⟨show 0 < w.im from not_le.1 fun h' => h.2 (Or.inr h'), fun h' => h.2 (Or.inl h')⟩, fun h => ⟨trivial, ?_⟩⟩
    rintro (h' | h')
    · exact h.2 h'
    · exact absurd (show 0 < w.im from h.1) (not_lt.2 h')
  rwa [e2] at h3

/-! ### The filling of a curve which ends at the pole -/

/-- The curve runs in the half-plane to the pole. -/
structure Off (c : Curve) : Prop where
  sub : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∈ half
  fin : c.finish = pole

variable {c : Curve}

theorem Off.track (h : Off c) : c.halfCut.track 1 = insert 0 ((fun t : ℝ => value (c.run t)) '' Ico 0 1) := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht.2
    rcases h1.eq_or_lt with h2 | h2
    · left; show value (c.run t) = 0; rw [h2, show c.run 1 = pole from h.fin]; rfl
    · exact Or.inr ⟨t, ⟨t.2, h2⟩, rfl⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by show value (c.run ((1 : ℝ≥0) : ℝ)) = 0; rw [NNReal.coe_one, show c.run 1 = pole from h.fin]; rfl⟩
    · exact ⟨⟨t, ht.1⟩, ⟨bot_le, by exact_mod_cast ht.2.le⟩, rfl⟩

theorem conn_J {S : Set ℂ} (hS : S ⊆ IGBlueprint.H) (h : IsPreconnected S) : IsPreconnected ((fun z : ℂ => -z⁻¹) '' S) :=
  h.image _ fun z hz => ContinuousAt.continuousWithinAt <| by
    have h0 : z ≠ 0 := fun h0 => by have : 0 < z.im := hS hz; rw [h0] at this; simp at this
    exact (continuousAt_inv₀ h0).neg

theorem J_J (z : ℂ) : -(-z⁻¹)⁻¹ = z := by rw [inv_neg, inv_inv, neg_neg]

/-- **There is one filling.** -/
theorem Off.one (h : Off c) {K L : Set ℂ} (hK : InteractingSLE.IsFilling K (c.halfCut.track 1)) (hL : InteractingSLE.IsFilling L (c.halfCut.track 1)) :
    IGBlueprint.H \ K = IGBlueprint.H \ L := by
  obtain ⟨⟨z, hz, ez⟩, uz⟩ := hK
  obtain ⟨⟨w, hw, ew⟩, uw⟩ := hL
  have hne : ∀ t : unitInterval, c.run t ≠ pt 0 := fun t h0 => by
    rcases t.2.2.eq_or_lt with h1 | h1
    · rw [h1, show c.run 1 = pole from h.fin] at h0; exact OnePoint.infty_ne_coe _ h0
    · have := h.sub t ⟨t.2.1, h1⟩
      rw [h0] at this
      have : (0:ℝ) < (0:ℂ).im := N59_2Fin.mem_half.1 this
      simp at this
  have hex : Continuous exchange := N6_3.iso_exchange.continuous
  let γ : C(unitInterval, ℂ) := ⟨fun t => value (exchange (c.run t)), by
    refine continuous_iff_continuousAt.2 fun t => ?_
    refine ContinuousAt.comp (g := value) (N4_5.continuousAt_value ?_) (hex.continuousAt.comp ((run_c c).comp continuous_subtype_val).continuousAt)
    intro h0
    refine hne t ?_
    have := congrArg exchange h0
    rwa [N3_2.exchange_exchange, N6_3.exchange_pole] at this⟩
  have hγ : ∀ t : unitInterval, t < 1 → γ t = -(value (c.run t))⁻¹ ∧ value (c.run t) ∈ IGBlueprint.H := fun t ht => by
    obtain ⟨v, hv, h2⟩ := h.sub t ⟨t.2.1, ht⟩
    have h0 : v ≠ 0 := fun h0 => by have : 0 < v.im := hv; rw [h0] at this; simp at this
    refine ⟨?_, by rw [← h2]; exact hv⟩
    show value (exchange (c.run t)) = _
    rw [← h2]; show value (exchange (pt v)) = _
    rw [N6_3.exchange_pt h0]; rfl
  have h1 : γ 1 = 0 := by
    show value (exchange (c.run 1)) = 0
    rw [show c.run 1 = pole from h.fin, N6_3.exchange_pole]; rfl
  have hJ : ∀ v ∈ IGBlueprint.H, -v⁻¹ ∈ IGBlueprint.H := N7_1F.mapsTo_J
  have hrel : ∀ v ∈ IGBlueprint.H, (-v⁻¹ ∈ range γ ↔ v ∈ c.halfCut.track 1) := fun v hv => by
    have h0 : v ≠ 0 := fun h0 => by have : 0 < v.im := hv; rw [h0] at this; simp at this
    rw [h.track]
    constructor
    · rintro ⟨t, ht⟩
      by_cases h3 : t = 1
      · rw [h3, h1] at ht
        exact absurd ht.symm (neg_ne_zero.2 (inv_ne_zero h0))
      · have h4 := (hγ t (lt_of_le_of_ne t.2.2 h3)).1
        rw [ht, neg_inj, inv_inj] at h4
        exact Or.inr ⟨t, ⟨t.2.1, lt_of_le_of_ne t.2.2 fun h5 => h3 (Subtype.ext h5)⟩, h4.symm⟩
    · rintro (h3 | ⟨t, ht, h3⟩)
      · exact absurd h3 h0
      · exact ⟨⟨t, ht.1, ht.2.le⟩, by rw [(hγ ⟨t, ht.1, ht.2.le⟩ ht.2).1]; show -(value (c.run t))⁻¹ = _; rw [show value (c.run t) = v from h3]⟩
  have hJJ : ∀ v ∈ IGBlueprint.H, (v ∈ range γ ↔ -v⁻¹ ∈ c.halfCut.track 1) := fun v hv => by
    have := hrel _ (hJ v hv); rwa [J_J] at this
  have fwd : ∀ v ∈ IGBlueprint.H \ c.halfCut.track 1, (fun z : ℂ => -z⁻¹) '' connectedComponentIn (IGBlueprint.H \ c.halfCut.track 1) v ⊆
      connectedComponentIn (IGBlueprint.H \ range γ) (-v⁻¹) := fun v hv => by
    refine (conn_J ((connectedComponentIn_subset _ _).trans sdiff_subset) isPreconnected_connectedComponentIn).subset_connectedComponentIn
      ⟨v, mem_connectedComponentIn hv, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have h3 := connectedComponentIn_subset _ _ hu
    exact ⟨hJ u h3.1, fun h4 => h3.2 ((hrel u h3.1).1 h4)⟩
  have far : ∀ v ∈ IGBlueprint.H \ c.halfCut.track 1, ¬ Bornology.IsBounded (connectedComponentIn (IGBlueprint.H \ c.halfCut.track 1) v) →
      (0 : ℂ) ∈ closure (connectedComponentIn (IGBlueprint.H \ range γ) (-v⁻¹)) := fun v hv hu => by
    refine Metric.mem_closure_iff.2 fun r hr => ?_
    by_contra hcon
    push Not at hcon
    refine hu ((Metric.isBounded_closedBall (x := (0:ℂ)) (r := r⁻¹)).subset fun u hu' => ?_)
    have h3 := hcon _ (fwd v hv ⟨u, hu', rfl⟩)
    rw [dist_zero_left, norm_neg, norm_inv] at h3
    have h4 := inv_anti₀ hr h3
    rw [inv_inv] at h4
    exact mem_closedBall_zero_iff.2 h4
  have cz : z ∈ IGBlueprint.H \ c.halfCut.track 1 := connectedComponentIn_nonempty_iff.1 ⟨z, by rw [show connectedComponentIn (IGBlueprint.H \ c.halfCut.track 1) z = _ from ez]; exact hz⟩
  have cw : w ∈ IGBlueprint.H \ c.halfCut.track 1 := connectedComponentIn_nonempty_iff.1 ⟨w, by rw [show connectedComponentIn (IGBlueprint.H \ c.halfCut.track 1) w = _ from ew]; exact hw⟩
  have key := one_end h1 (fun t ht => by rw [(hγ t ht).1]; exact hJ _ (hγ t ht).2) (a := -z⁻¹) (b := -w⁻¹)
    ⟨hJ z cz.1, fun h3 => cz.2 ((hrel z cz.1).1 h3)⟩ ⟨hJ w cw.1, fun h3 => cw.2 ((hrel w cw.1).1 h3)⟩
    (far z cz (by rw [show connectedComponentIn (IGBlueprint.H \ c.halfCut.track 1) z = _ from ez]; exact uz))
    (far w cw (by rw [show connectedComponentIn (IGBlueprint.H \ c.halfCut.track 1) w = _ from ew]; exact uw))
  have back : w ∈ connectedComponentIn (IGBlueprint.H \ c.halfCut.track 1) z := by
    have p := conn_J ((connectedComponentIn_subset (IGBlueprint.H \ range γ) (-z⁻¹)).trans sdiff_subset) isPreconnected_connectedComponentIn
    refine p.subset_connectedComponentIn ⟨-z⁻¹, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, key⟩), J_J z⟩ ?_ ⟨_, key, J_J w⟩
    rintro _ ⟨u, hu, rfl⟩
    have h3 := connectedComponentIn_subset _ _ hu
    exact ⟨hJ u h3.1, fun h4 => h3.2 ((hJJ u h3.1).2 h4)⟩
  calc IGBlueprint.H \ K = connectedComponentIn (IGBlueprint.H \ c.halfCut.track 1) z := ez.symm
    _ = connectedComponentIn (IGBlueprint.H \ c.halfCut.track 1) w := connectedComponentIn_eq back
    _ = _ := ew

/-! ### The mirrored curve -/

open IGBlueprint.Lib.N43_3Fin (sigma sigma_apply sigma_sigma sigma_H)

theorem Off.mir (h : Off c) : Off (c.map mirror) where
  sub t ht := by rw [N43_3Fin.sym_mirror.run]; exact (N5_4.mirror_mem_half_iff _).2 (h.sub t ht)
  fin := by rw [N43_3Fin.sym_mirror.finish, h.fin]; rfl

theorem Off.track_mir (h : Off c) : (c.map mirror).halfCut.track 1 = sigma '' c.halfCut.track 1 := by
  rw [h.mir.track, h.track, image_insert_eq, map_zero, image_image]
  congr 1
  refine image_congr fun t ht => ?_
  rw [N43_3Fin.sym_mirror.run]
  obtain ⟨v, -, h2⟩ := h.sub t ht
  rw [← h2, N1_1.mirror_pt]; rfl

theorem sigma_diff (K : Set ℂ) : sigma '' (IGBlueprint.H \ K) = IGBlueprint.H \ sigma '' K := by
  rw [image_sdiff sigma.injective]
  congr 1
  ext w
  exact ⟨by rintro ⟨u, hu, rfl⟩; exact sigma_H hu, fun h => ⟨sigma w, sigma_H h, sigma_sigma w⟩⟩

theorem fill_mir {K A : Set ℂ} (h : InteractingSLE.IsFilling K A) : InteractingSLE.IsFilling (sigma '' K) (sigma '' A) := by
  obtain ⟨⟨z, hz, ez⟩, uz⟩ := h
  have e := sigma_diff K
  have e' := sigma_diff A
  refine ⟨⟨sigma z, ?_, ?_⟩, fun hb => uz ?_⟩
  · show _ ∈ IGBlueprint.H \ sigma '' K
    rw [← e]; exact ⟨z, hz, rfl⟩
  · show connectedComponentIn (IGBlueprint.H \ sigma '' A) (sigma z) = IGBlueprint.H \ sigma '' K
    have hz' : z ∈ IGBlueprint.H \ A := connectedComponentIn_nonempty_iff.1 ⟨z, by rw [show connectedComponentIn (IGBlueprint.H \ A) z = _ from ez]; exact hz⟩
    rw [← e, ← e', ← show connectedComponentIn (IGBlueprint.H \ A) z = IGBlueprint.H \ K from ez]
    exact (sigma.toHomeomorph.image_connectedComponentIn hz').symm
  · have h1 : Bornology.IsBounded (sigma '' (IGBlueprint.H \ sigma '' K)) := by
      have h2 : Bornology.IsBounded (IGBlueprint.H \ sigma '' K) := hb
      exact (ContinuousLinearMap.lipschitzWith (sigma : ℂ →L[ℝ] ℂ)).isBounded_image h2
    rw [← e, image_image] at h1
    simp only [sigma_sigma, image_id'] at h1
    exact h1

/-- The hydrodynamic chart exists. -/
def Solv (c : Curve) : Prop := ∃ p : ℝ≥0 × SphereMap, c.halfCut.hydro 1 p.1 p.2

theorem hydro_mir' {A A' : Curve} (hext : A'.halfCut.exterior 1 = (fun z => -star z) '' A.halfCut.exterior 1) {q : ℝ≥0} {F : SphereMap}
    (h : A.halfCut.hydro 1 q F) : A'.halfCut.hydro 1 q (mirror ∘ F ∘ mirror) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [hext]; exact N43_5Fin.ext_mirror h1
  · show mirror (F (mirror pole)) = pole
    rw [show mirror pole = pole from rfl, h2]; rfl
  · have hs : Tendsto (fun z : ℂ => -star z) (cocompact ℂ ⊓ 𝓟 IGBlueprint.H) (cocompact ℂ ⊓ 𝓟 IGBlueprint.H) := by
      refine tendsto_inf.2 ⟨(sigma.toHomeomorph.isClosedEmbedding.tendsto_cocompact).mono_left inf_le_left, tendsto_principal.2 ?_⟩
      filter_upwards [mem_inf_of_right (mem_principal_self IGBlueprint.H)] with w hw using sigma_H hw
    have h4 := (Complex.continuous_conj.tendsto _).comp (h3.comp hs)
    have e : (starRingEnd ℂ) (2 * ((q : ℝ) : ℂ)) = 2 * ((q : ℝ) : ℂ) := by
      rw [map_mul, Complex.conj_ofReal]; congr 1; exact Complex.conj_ofNat 2
    have h5 := h4
    rw [show ((q : ℝ≥0) : ℂ) = ((q : ℝ) : ℂ) from rfl, e] at h5
    refine h5.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self IGBlueprint.H)] with w hw
    have h6 : localCoord (mirror ∘ F ∘ mirror) w = _ := N43_5Fin.coord_mirror h1 hw
    rw [h6]
    show (starRingEnd ℂ) (-star w * (-star w - localCoord F (-star w))) = w * (w - -star (localCoord F (-star w)))
    rw [map_mul, map_sub, map_neg, show (starRingEnd ℂ) (star w) = w from Complex.conj_conj w]
    show -w * (-w - star _) = _
    ring

theorem Off.solv_mir (h : Off c) (hs : Solv c) : Solv (c.map mirror) := by
  obtain ⟨p, hp⟩ := hs
  by_cases hK : ∃ K, InteractingSLE.IsFilling K (c.halfCut.track 1)
  · have h1 := Classical.epsilon_spec hK
    have hK' : ∃ K, InteractingSLE.IsFilling K ((c.map mirror).halfCut.track 1) := by
      rw [h.track_mir]; exact ⟨_, fill_mir h1⟩
    have h2 := Classical.epsilon_spec hK'
    have h3 : InteractingSLE.IsFilling (sigma '' Classical.epsilon fun K => InteractingSLE.IsFilling K (c.halfCut.track 1)) ((c.map mirror).halfCut.track 1) := by
      rw [h.track_mir]; exact fill_mir h1
    refine ⟨(p.1, mirror ∘ p.2 ∘ mirror), hydro_mir' ?_ hp⟩
    unfold HalfPath.exterior
    rw [h.mir.one h2 h3, ← sigma_diff]; rfl
  · have hK' : ¬ ∃ K, InteractingSLE.IsFilling K ((c.map mirror).halfCut.track 1) := by
      rintro ⟨K, h1⟩
      have h2 := fill_mir h1
      rw [h.track_mir, image_image, show (fun x => sigma (sigma x)) = id from funext sigma_sigma, image_id] at h2
      exact hK ⟨_, h2⟩
    have e : (c.map mirror).halfCut.exterior 1 = c.halfCut.exterior 1 := by
      unfold HalfPath.exterior
      have e1 : (fun K => InteractingSLE.IsFilling K ((c.map mirror).halfCut.track 1)) = fun K => InteractingSLE.IsFilling K (c.halfCut.track 1) :=
        funext fun K => propext ⟨fun h1 => (hK' ⟨K, h1⟩).elim, fun h1 => (hK ⟨K, h1⟩).elim⟩
      rw [e1]
    refine ⟨p, ?_⟩
    unfold HalfPath.hydro at hp ⊢
    rw [e]; exact hp

theorem Off.solv_iff (h : Off c) : Solv (c.map mirror) ↔ Solv c := by
  refine ⟨fun h1 => ?_, h.solv_mir⟩
  have := h.mir.solv_mir h1
  rwa [N43_3Fin.sym_mirror.map_map] at this

end IGBlueprint.Lib.N62_6Fin
