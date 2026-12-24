import IGBlueprint.Lib.N11_4SqhHgt
import IGBlueprint.Lib.N11_4SqhOrdB
import IGBlueprint.Lib.N11_4SdmRed

/-! # Node 11.4, the middle of a walk: what is seen in the domain with the gate shut

`cap_conn`: a connected part `O` of the old domain which contains the gate, or misses it, meets the new domain in a connected set. `cap_same`: the new domains of two comparisons with the
same gate have the same part of `O`. `seen_cut`: so the new seen set is the old one cut by the new domain. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw

theorem rect_pre : IsPreconnected rect := by
  have e : rect = (Complex.reLm ⁻¹' Ioo (-4) 4) ∩ (Complex.imLm ⁻¹' Ioo 0 1) := by
    ext z; simp only [rect, mem_inter_iff, mem_preimage, Complex.reLm_coe, Complex.imLm_coe, mem_ofPred_eq, mem_Ioo, abs_lt]
  rw [e]
  exact (((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)).isPreconnected

section
variable {far : Bool} {N : ℕ} {B δ : ℝ} {g : ℂ → Sph} {E : Comparison 1}
variable (hv : Comparison.validW E N B δ) (hs : Shut far δ g E)
include hv

theorem good_of (t : Bool) : (E.A t).d.good := (hv.2.2.2.1 t).1

omit hv in
theorem reg_open {d : ChordData} (hd : d.good) : IsOpen d.region := N11_4Tfr.chart_open hd.2.1 hd.2.2 Subset.rfl N17_2Far.isOpen_half

include hs

omit hv in
theorem cap_sub : E.alt.d.region ⊆ E.before.d.region := by
  rw [hs.region]
  rintro p (h | ⟨z, hz, rfl⟩)
  · exact (connectedComponentIn_subset _ _ h).1
  · exact hs.cuts.inside z (N11_4Scw.rect_sub_long hz) hz.2

theorem front_cl : closure (frontOf E.before.d.region g) ∩ E.before.d.region ⊆ E.alt.d.region := by
  rintro p ⟨hp, hD⟩
  have ho := reg_open (good_of hv false)
  rw [hs.region]
  have hK : IsClosed (g '' transverse) := (N11_4Sqd.mid_compact.image_of_continuousOn (hs.cuts.cont.mono N11_4Scw.trans_long)).isClosed
  by_cases hk : p ∈ g '' transverse
  · obtain ⟨z, hz, rfl⟩ := hk
    right
    refine ⟨z, ⟨by rw [hz.2]; norm_num, ?_⟩, rfl⟩
    have hl := N11_4Scw.trans_long hz
    have h0 : z.im ≠ 0 := fun h => hs.cuts.rails z hl (.inl h) hD
    have h1 : z.im ≠ 1 := fun h => hs.cuts.rails z hl (.inr h) hD
    exact ⟨lt_of_le_of_ne hl.2.1 (Ne.symm h0), lt_of_le_of_ne hl.2.2 h1⟩
  · left
    have : LocallyConnectedSpace Sph := inferInstance
    have hn : connectedComponentIn (E.before.d.region \ g '' transverse) p ∈ 𝓝 p := (IsOpen.sdiff ho hK).connectedComponentIn.mem_nhds (mem_connectedComponentIn ⟨hD, hk⟩)
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff_nhds.1 hp _ hn
    have e := connectedComponentIn_eq hq
    have e' : frontOf E.before.d.region g = connectedComponentIn (E.before.d.region \ g '' transverse) q := connectedComponentIn_eq hq'
    rw [e', ← e]; exact mem_connectedComponentIn ⟨hD, hk⟩

omit hs in
theorem cap_open : IsOpen E.alt.d.region := reg_open (good_of hv true)

/-- A connected part of the old domain with the gate, or without it. -/
theorem cap_conn {O : Region} (hO : IsPreconnected O) (hD : O ⊆ E.before.d.region) (hg : g '' rect ⊆ O ∨ Disjoint (g '' rect) O) {c : Sph} (hc : c ∈ O)
    (hcU : c ∈ E.alt.d.region) : IsPreconnected (O ∩ E.alt.d.region) ∧ (Disjoint (g '' rect) O → O ⊆ E.alt.d.region) := by
  have ho := reg_open (good_of hv false)
  let Z : Set Sph := E.before.d.region \ closure (frontOf E.before.d.region g)
  have hZ : IsOpen Z := IsOpen.sdiff ho isClosed_closure
  have hcov : ∀ p ∈ O, p ∈ E.alt.d.region ∨ p ∈ Z := fun p hp => by
    by_cases h : p ∈ closure (frontOf E.before.d.region g)
    · exact .inl (front_cl hv hs ⟨h, hD hp⟩)
    · exact .inr ⟨hD hp, h⟩
  have hUZ : ∀ p ∈ E.alt.d.region, p ∈ Z → p ∈ g '' rect := fun p hp hz => by
    rw [hs.region] at hp
    exact hp.resolve_left fun h => hz.2 (subset_closure h)
  refine ⟨?_, fun hd => ?_⟩
  · rcases hg with hg | hg
    · intro u v hu hv' hcover hnu hnv
      have hR : IsPreconnected (g '' rect) := rect_pre.image _ (hs.cuts.cont.mono N11_4Scw.rect_sub_long)
      have hRA : g '' rect ⊆ O ∩ E.alt.d.region := fun p hp => ⟨hg hp, by rw [hs.region]; exact .inr hp⟩
      by_contra hne
      have hemp : ∀ p ∈ O ∩ E.alt.d.region, p ∈ u → p ∉ v := fun p hp h1 h2 => hne ⟨p, hp, h1, h2⟩
      -- the gate lies in one of the two parts
      have main : ∀ u v : Set Sph, IsOpen u → IsOpen v → O ∩ E.alt.d.region ⊆ u ∪ v → (O ∩ E.alt.d.region ∩ u).Nonempty → (O ∩ E.alt.d.region ∩ v).Nonempty →
          (∀ p ∈ O ∩ E.alt.d.region, p ∈ u → p ∉ v) → g '' rect ⊆ v → False := by
        intro u v hu hv' hcover hnu hnv hemp hRv
        obtain ⟨p, hp, h1, h2⟩ := hO (u ∩ E.alt.d.region) ((v ∩ E.alt.d.region) ∪ Z) (hu.inter (cap_open hv)) ((hv'.inter (cap_open hv)).union hZ)
          (fun p hp => by
            rcases hcov p hp with h | h
            · exact (hcover ⟨hp, h⟩).imp (fun k => ⟨k, h⟩) fun k => .inl ⟨k, h⟩
            · exact .inr (.inr h))
          (by obtain ⟨p, hp, h⟩ := hnu; exact ⟨p, hp.1, h, hp.2⟩) (by obtain ⟨p, hp, h⟩ := hnv; exact ⟨p, hp.1, .inl ⟨h, hp.2⟩⟩)
        rcases h2 with h2 | h2
        · exact hemp p ⟨hp, h1.2⟩ h1.1 h2.1
        · exact hemp p ⟨hp, h1.2⟩ h1.1 (hRv (hUZ p h1.2 h2))
      by_cases hRu : (g '' rect ∩ u).Nonempty
      · refine main v u hv' hu (fun p hp => (hcover hp).symm) hnv hnu (fun p hp h1 h2 => hemp p hp h2 h1) fun p hp => ?_
        by_contra hpu
        obtain ⟨q, hq, h1, h2⟩ := hR u v hu hv' (hRA.trans hcover) hRu ⟨p, hp, (hcover (hRA hp)).resolve_left hpu⟩
        exact hemp q (hRA hq) h1 h2
      · exact main u v hu hv' hcover hnu hnv hemp fun p hp => (hcover (hRA hp)).resolve_left fun h => hRu ⟨p, hp, h⟩
    · have : O ⊆ E.alt.d.region := by
        refine fun p hp => (hcov p hp).resolve_right fun h => ?_
        obtain ⟨q, hq, h1, h2⟩ := hO _ _ (cap_open hv) hZ hcov ⟨c, hc, hcU⟩ ⟨p, hp, h⟩
        exact disjoint_left.1 hg (hUZ q h1 h2) hq
      rwa [inter_eq_left.2 this]
  · refine fun p hp => (hcov p hp).resolve_right fun h => ?_
    obtain ⟨q, hq, h1, h2⟩ := hO _ _ (cap_open hv) hZ hcov ⟨c, hc, hcU⟩ ⟨p, hp, h⟩
    exact disjoint_left.1 hd (hUZ q h1 h2) hq

theorem cap_off : Disjoint E.alt.d.region (g '' N11_4Sqd.fin) := by
  obtain ⟨L, hL⟩ := N11_4Sqd.exists_low hv hs
  rw [disjoint_left, hL.region_eq hv hs]
  rintro _ ⟨q, hq, rfl⟩ ⟨z, hz, e⟩
  rw [← hL.pic hz.1] at e
  have h1 := hL.cut_off hv hs hq
  have h2 : L z ∈ half := N11_4Sqa.half_of_region (good_of hv false) (hL.closed hz.1) (by
    show E.before.d.f (L z) ∈ _; rw [show E.before.d.f (L z) = E.before.d.f q from e]; exact ⟨q, h1.1, rfl⟩)
  exact h1.2 ⟨z, hz, N11_4Sqd.inj_f hv false h2 h1.1 e⟩

/-- A connected part of the old domain off the end of the gate which meets the new domain lies in it. -/
theorem cap_join {W : Set Sph} (hW : IsPreconnected W) (hD : W ⊆ E.before.d.region) (hn : Disjoint W (g '' N11_4Sqd.fin)) {c : Sph} (hc : c ∈ W)
    (hcU : c ∈ E.alt.d.region) : W ⊆ E.alt.d.region := by
  obtain ⟨L, hL⟩ := N11_4Sqd.exists_low hv hs
  have hg := good_of hv false
  have h1 := N11_4Tfr.ret_conn hg.2.1 hg.2.2 hW hD
  rw [hL.region_eq hv hs] at hcU ⊢
  obtain ⟨q, hq, rfl⟩ := hcU
  have hqh := hL.cut_half hv hs hq
  have h2 := hL.cut_join hv hs h1 (fun w hw => ⟨hw.1, by
    rintro ⟨z, hz, rfl⟩
    exact disjoint_left.1 hn hw.2 ⟨z, hz, (hL.pic hz.1).symm⟩⟩) ⟨hqh, hc⟩ hq
  intro p hp
  obtain ⟨w, hw, rfl⟩ := hD hp
  exact ⟨w, h2 ⟨hw, hp⟩, rfl⟩

end

/-- **Two comparisons with one gate**: the same part of `O` is left. -/
theorem cap_same {far far' : Bool} {N N' : ℕ} {B δ B' δ' : ℝ} {g : ℂ → Sph} {E E' : Comparison 1} (hv : Comparison.validW E N B δ) (hs : Shut far δ g E)
    (hv' : Comparison.validW E' N' B' δ') (hs' : Shut far' δ' g E') {O : Region} (hO : IsPreconnected O) (hD : O ⊆ E.before.d.region) (hD' : O ⊆ E'.before.d.region)
    (hg : g '' rect ⊆ O ∨ Disjoint (g '' rect) O) {c : Sph} (hc : c ∈ O) (hcU : c ∈ E.alt.d.region) (hcU' : c ∈ E'.alt.d.region) :
    O ∩ E.alt.d.region = O ∩ E'.alt.d.region := by
  apply subset_antisymm
  · exact subset_inter inter_subset_left (cap_join hv' hs' (cap_conn hv hs hO hD hg hc hcU).1 (inter_subset_left.trans hD')
      ((cap_off hv hs).mono_left inter_subset_right) ⟨hc, hcU⟩ hcU')
  · exact subset_inter inter_subset_left (cap_join hv hs (cap_conn hv' hs' hO hD' hg hc hcU').1 (inter_subset_left.trans hD)
      ((cap_off hv' hs').mono_left inter_subset_right) ⟨hc, hcU'⟩ hcU)

variable {X U : Region} {c : Sph} {r : ℝ}

theorem seen_conn : IsPreconnected (seenOf X c r) := isPreconnected_connectedComponentIn

theorem seen_cut (h : IsPreconnected (seenOf X c r ∩ U)) (hc : c ∈ seenOf X c r) (hcU : c ∈ U) : seenOf (U ∩ X) c r = seenOf X c r ∩ U := by
  have hs : seenOf X c r ⊆ X ∩ band (level c) r := connectedComponentIn_subset _ _
  apply subset_antisymm
  · exact subset_inter (connectedComponentIn_mono _ (inter_subset_inter_left _ inter_subset_right))
      ((connectedComponentIn_subset _ _).trans (inter_subset_left.trans inter_subset_left))
  · exact h.subset_connectedComponentIn ⟨hc, hcU⟩ fun p hp => ⟨⟨hp.2, (hs hp.1).1⟩, (hs hp.1).2⟩

/-- What is seen off a closed set. -/
theorem see_of {a : ChordData} {T : Set Sph} (hT : IsClosed T) : See (interior (band (level c) r)) a T (seenOf (a.region \ T) c r) := by
  have hs : seenOf (a.region \ T) c r ⊆ (a.region \ T) ∩ band (level c) r := connectedComponentIn_subset _ _
  refine ⟨fun p hp => (hs hp).1.1, disjoint_left.2 fun p hp h => (hs hp).1.2 h, hT, fun S hS hsub ⟨p, hp, hp'⟩ => ?_⟩
  have e : seenOf (a.region \ T) c r = connectedComponentIn ((a.region \ T) ∩ band (level c) r) p := connectedComponentIn_eq hp'
  rw [e]
  exact hS.subset_connectedComponentIn hp fun q hq => ⟨⟨(hsub hq).1.1, (hsub hq).2⟩, interior_subset (hsub hq).1.2⟩

theorem OrderedMatch.anti {Z Z' : Region} {τ τ' : Curve} (h : OrderedMatch Z τ τ') (hs : Z' ⊆ Z) : OrderedMatch Z' τ τ' :=
  h.imp fun _ hu t ht => hu t (ht.imp (fun k => hs k) fun k => hs k)

theorem OrderedMatch.mem {Z : Region} {τ τ' : Curve} (h : OrderedMatch Z τ τ') : ∀ p ∈ Z, p ∈ τ.trace ↔ p ∈ τ'.trace := by
  obtain ⟨u, hu⟩ := h
  have e : ∀ c : Curve, ∀ p, p ∈ c.trace ↔ ∃ t : unitInterval, c.rep t = p := fun c p => by
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, by simp only [Curve.run, ht, dite_true]⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, t.2, by simp only [Curve.run, t.2, dite_true]⟩
  intro p hp
  rw [e, e]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨u t, (hu t (.inl hp)).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨u.symm t, ?_⟩
    have := hu (u.symm t) (.inr (by rw [u.apply_symm_apply]; exact hp))
    rwa [u.apply_symm_apply] at this

end IGBlueprint.Lib.N11_4Sqh
