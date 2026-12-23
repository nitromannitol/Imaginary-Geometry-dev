import IGBlueprint.Lib.N14_1FinTrcChnArcLnk

/-!
# The way from the tip to the goal

`push_in`: a path of the closed half plane on which an open condition holds can be replaced by a connected set of the open half plane.
`way_two`: a way for one chord gives one for the other chord: read in the plane it is off both curves and both lower parts, and near the tip it is
in the domain which is left.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N9_3Fin (ext Cht)
open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not half_cases isOpen_half half_conn outS_dom outS_cht)

attribute [-instance] curveTopology

local notation "I" => unitInterval

theorem push_in {F : SphereMap} {R : Set Sph} (hF : ContinuousOn F (closure half)) (hR : IsOpen R) {γ : ℝ → Sph} (hγ : ContinuousOn γ I)
    (hm : ∀ r ∈ I, γ r ∈ closure half) (hv : ∀ r ∈ I, F (γ r) ∈ R) :
    ∃ K : Set Sph, IsPreconnected K ∧ K ⊆ half ∧ (∀ p ∈ K, F p ∈ R) ∧ γ 0 ∈ closure K ∧ γ 1 ∈ closure K := by
  set O : Set Sph := {p ∈ half | F p ∈ R} with hO
  have hV : ∀ r : I, ∃ V : Set Sph, IsOpen V ∧ γ r ∈ V ∧ IsPreconnected (V ∩ half) ∧ V ∩ half ⊆ O := fun r => by
    obtain ⟨V', h1, h2, h3⟩ := _root_.mem_nhdsWithin.1 (hF (γ r) (hm r r.2) (hR.mem_nhds (hv r r.2)))
    obtain ⟨V, a1, a2, a3, a4⟩ := half_conn (γ r) h1 h2
    exact ⟨V, a1, a2, a4, fun p hp => ⟨hp.2, h3 ⟨a3 hp.1, subset_closure hp.2⟩⟩⟩
  choose V v1 v2 v3 v4 using hV
  have hne : ∀ r : I, (V r ∩ half).Nonempty := fun r => mem_closure_iff.1 (hm r r.2) _ (v1 r) (v2 r)
  choose z hz using hne
  have hsub : ∀ r, V r ∩ half ⊆ connectedComponentIn O (z r) := fun r => (v3 r).subset_connectedComponentIn (hz r) (v4 r)
  have hγ' : Continuous fun r : I => γ r := hγ.domRestrict
  have hlc : IsLocallyConstant fun r : I => connectedComponentIn O (z r) := (IsLocallyConstant.iff_eventually_eq _).2 fun r => by
    filter_upwards [hγ'.continuousAt.eventually ((v1 r).mem_nhds (v2 r))] with r' hr'
    obtain ⟨p, ⟨h1, h2⟩, h3⟩ := mem_closure_iff.1 (hm r' r'.2) _ ((v1 r).inter (v1 r')) ⟨hr', v2 r'⟩
    rw [connectedComponentIn_eq (hsub r ⟨h1, h3⟩), connectedComponentIn_eq (hsub r' ⟨h2, h3⟩)]
  have hcst : ∀ r : I, connectedComponentIn O (z r) = connectedComponentIn O (z 0) := fun r => hlc.apply_eq_of_preconnectedSpace r 0
  have hcl : ∀ r : I, γ r ∈ closure (connectedComponentIn O (z 0)) := fun r => mem_closure_iff.2 fun W hW hrW => by
    obtain ⟨p, ⟨h1, h2⟩, h3⟩ := mem_closure_iff.1 (hm r r.2) _ (hW.inter (v1 r)) ⟨hrW, v2 r⟩
    exact ⟨p, h1, hcst r ▸ hsub r ⟨h2, h3⟩⟩
  exact ⟨_, isPreconnected_connectedComponentIn, fun p hp => (connectedComponentIn_subset _ _ hp).1, fun p hp => (connectedComponentIn_subset _ _ hp).2,
    hcl 0, hcl 1⟩

theorem slt_tip {Z : SphereMap} {S : ℝ → Sph} (h : Slt Z S) {p : Sph} (hp : p ∈ closure half) (e : Z p = S 1) : p = pt 0 := by
  rcases half_cases hp with h1 | rfl | ⟨x, rfl⟩
  · exact absurd ⟨1, Bas.i1, e.symm⟩ (h.off p h1)
  · rw [h.inf] at e; exact absurd e.symm (h.sub 1 Bas.i1).2
  · rcases N14_1FinTrcFwd.ray_or x .left with rfl | h2 | h2
    · exact ray_zero
    · exact absurd (e.trans h.tip.symm) (h.uniq _ x h2)
    · exact absurd (e.trans h.tip.symm) (h.uniq _ x h2)

/-- A connected set of the range, pulled back. -/
theorem pull_set {Φ : SphereMap} (h : Zp Φ) {K : Set Sph} (hK : IsPreconnected K) (hs : K ⊆ Φ '' half) :
    IsPreconnected {p ∈ half | Φ p ∈ K} ∧ Φ '' {p ∈ half | Φ p ∈ K} = K := by
  have e : {p ∈ half | Φ p ∈ K} = InverseOn Φ half '' K := by
    ext p; constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := N14_1.inverseOn_spec (hs h2)
      exact ⟨_, h2, h.injh h3 h1 h4⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨h3, h4⟩ := N14_1.inverseOn_spec (hs hq)
      exact ⟨h3, by rw [h4]; exact hq⟩
  refine ⟨by rw [e]; exact hK.image _ (h.continuousOn_inv.mono hs), Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact hp.2) fun q hq => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hs hq
  exact ⟨p, ⟨hp, hq⟩, rfl⟩

/-- A limit point of the image comes from a limit point. -/
theorem lim_pull {Φ : SphereMap} (h : ContinuousOn Φ (closure half)) {K : Set Sph} (hs : K ⊆ half) {q : Sph} (hq : q ∈ closure (Φ '' K)) :
    ∃ p ∈ closure K, Φ p = q := by
  have hc : IsCompact (closure K) := isClosed_closure.isCompact
  have h1 := (hc.image_of_continuousOn (h.mono (closure_mono hs))).isClosed
  exact closure_minimal (image_mono subset_closure) h1 hq

variable {s : Side} {P Q : Tst} {a : ℝ} {β : Bool → ℝ → Sph} {u v : ℂ → ℝ} {X W : Curve} {d d' : ChordData} {c c' : Stage} {t t' : ℝ≥0}
  {ℓ ℓ' : Curve}

/-- A connected set of the closed half plane from the tip to the goal on which `u` is `0`. -/
def Wy (u : ℂ → ℝ) (D : ChordData) : Prop := ∃ K : Set Sph, IsPreconnected K ∧ K ⊆ closure half ∧ pt 0 ∈ K ∧ pole ∈ K ∧ ∀ p ∈ K, ext u (D.f p) = 0

theorem way_one (h : Way0 u d) : Wy u d := by
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨γ '' I, isPreconnected_Icc.image _ h1, by rintro _ ⟨r, hr, rfl⟩; exact h2 hr, ⟨0, Bas.i0, h3⟩, ⟨1, Bas.i1, h4⟩, by rintro _ ⟨r, hr, rfl⟩; exact h5 r hr⟩

/-- The lower part ends inside the half plane. -/
theorem tip_half (hf : Frm s P Q a β u v) (hP : P.ok) (hQ : Q.ok) (hc : Cur s X) (hX : P.good X) (hd : OutS s X d) (hA : Aft d Q.E c t ℓ) (hℓ : LowG Q ℓ) :
    slit c t 1 ∈ half := by
  have hF := outS_cht hc hd
  have hS := aft_slt hA
  obtain ⟨k1, k2, -⟩ := aft_clock hA hF
  obtain ⟨u₁, hu₁, -, -, c3, -, -⟩ := low_clock hQ k2 k1 hℓ
  have h1 := hf.v1 _ (hℓ.mid (c3 ▸ ⟨1, ⟨hu₁.2.le, le_rfl⟩, rfl⟩ : d.f (slit c t 1) ∈ _))
  obtain ⟨h2, h3⟩ := hS.sub 1 Bas.i1
  rcases half_cases h2 with h4 | h4 | ⟨x, h4⟩
  · exact h4
  · exact absurd h4 h3
  · exfalso
    rw [h4] at h1
    rcases N14_1FinTrcFwd.ray_or x s with rfl | h5 | h5
    · obtain ⟨U, hU⟩ := hd.strip
      rw [ray_zero, hU.1.2.1, hf.vw _ (by rw [← ray_zero]; exact real_not 0)] at h1
      exact zero_ne_one h1
    · have h6 : d.f (realPt x) ∈ s.physicalRay := hd.ray ▸ ⟨_, ⟨x, h5, rfl⟩, rfl⟩
      rw [hf.vw _ (N14_1FinTrcFwd.ray_pt h6).2.2] at h1
      exact zero_ne_one h1
    · have h6 : d.f (realPt x) ∈ X.openTrace := hd.crv ▸ ⟨_, ⟨x, h5, rfl⟩, rfl⟩
      rw [hf.vcrv hP hX (N14_1FinTrcFwd.open_sub X h6)] at h1
      exact zero_ne_one h1

/-- **The way for the other chord.** -/
theorem way_two (hu : Continuous (ext u)) (hf : Frm s P Q a β u v) (hP : P.ok) (hQ : Q.ok) (hc : Cur s X) (hc' : Cur s W) (hX : P.good X) (hW : P.good W)
    (hs : P.E.fromV X = P.E.fromV W) (hd : OutS s X d) (hd' : OutS s W d') (hA : Aft d Q.E c t ℓ) (hA' : Aft d' Q.E c' t' ℓ') (hℓ : LowG Q ℓ)
    (hℓ' : LowG Q ℓ') (hcr : crs Q.E ℓ = crs Q.E ℓ') (hw : Way Q (d.after c t)) : Wy u (d'.after c' t') := by
  have hF := outS_cht hc hd
  have hF' := outS_cht hc' hd'
  have hS := aft_slt hA
  have hS' := aft_slt hA'
  obtain ⟨k1, k2, -⟩ := aft_clock hA hF
  obtain ⟨k1', k2', -⟩ := aft_clock hA' hF'
  obtain ⟨u₁, hu₁, c1, -, c3, -, -⟩ := low_clock hQ k2 k1 hℓ
  obtain ⟨u₁', hu₁', c1', c2', c3', -, -⟩ := low_clock hQ k2' k1' hℓ'
  have eT : d.f (slit c t 1) = d'.f (slit c' t' 1) := by
    have h1 := (N11_3Fin.seg_ends k2 ⟨hu₁.1, hu₁.2.le⟩ Bas.i1).2
    have h2 := (N11_3Fin.seg_ends k2' ⟨hu₁'.1, hu₁'.2.le⟩ Bas.i1).2
    rw [← c1, hcr, c1', h2] at h1; exact h1.symm
  have hZF : ContinuousOn (d.f ∘ c.zipChart t) (closure half) := hF.cont.comp hS.zp.cont hS.zp.maps
  have hZF' : ContinuousOn (d'.f ∘ c'.zipChart t') (closure half) := hF'.cont.comp hS'.zp.cont hS'.zp.maps
  -- the way inside the half plane
  obtain ⟨γ, g1, g2, g3, g4⟩ := hw
  have hγ := N17_2Window.continuous_run γ
  obtain ⟨K, a1, a2, a3, a4, a5⟩ := push_in hZF hQ.opR (γ := γ.run) hγ.continuousOn (fun r hr => g1 ⟨r, hr, rfl⟩) (fun r hr => g4.rcd (by
    show (d.f ∘ c.zipChart t) (γ.run r) ∈ (γ.map (d.f ∘ c.zipChart t)).trace
    rw [N4_1.trace_map_compact (N4_1.isCompact_trace γ) subset_rfl (hZF.mono g1)]
    exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩))
  rw [show γ.run 0 = pt 0 from g2] at a4
  rw [show γ.run 1 = pole from g3] at a5
  -- in the plane
  set K₁ := (d.f ∘ c.zipChart t) '' K with hK₁
  have b1 : IsPreconnected K₁ := a1.image _ (hZF.mono (a2.trans subset_closure))
  have b2 : K₁ ⊆ half := by rintro _ ⟨p, hp, rfl⟩; exact hF.up (hS.zp.up (a2 hp))
  have b3 : K₁ ⊆ Q.R := by rintro _ ⟨p, hp, rfl⟩; exact a3 p hp
  have cl : ∀ {p : Sph}, p ∈ closure half → p ∈ closure K → d.f (c.zipChart t p) ∈ closure K₁ := fun hp h => by
    exact ((hZF _ hp).mono (a2.trans subset_closure)).mem_closure_image h
  have b4 : d'.f (slit c' t' 1) ∈ closure K₁ := by
    have := cl (by rw [← ray_zero]; exact real_closed 0) a4
    rwa [hS.tip, eT] at this
  obtain ⟨U, hU⟩ := hd.strip
  have b5 : pole ∈ closure K₁ := by
    have := cl N4_5.pole_mem_closure_half a5
    rwa [hS.inf, hU.1.2.2] at this
  -- off the other curve
  have hD := outS_dom hc hd
  have hD' := outS_dom hc' hd'
  have himg : ∀ {d : ChordData}, (d.f ∘ exchange) '' half = d.f '' half := fun {d} => by
    ext q; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨_, N9_3Fin.cht_exchange.up hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, N9_3Fin.cht_exchange.up hp, by show d.f (exchange (exchange p)) = _; rw [N3_2.exchange_exchange]⟩
  obtain ⟨S₀, hS₀, S₁, hS₁, hR, hUU⟩ := two_clock hP hc' hW hX hs.symm
  have b6 : ∀ q ∈ K₁, q ∉ W.trace := by
    rintro q hq ⟨x, hx, rfl⟩
    rcases le_total x S₀ with h1 | h1
    · exact disjoint_left.1 hf.sepP (b3 hq) (hUU x ⟨hx.1, h1⟩)
    · obtain ⟨x', hx', e1⟩ := hR.pts x ⟨h1, hx.2⟩
      rw [← e1] at hq
      obtain ⟨p, hp, e2⟩ := hq
      refine hD.miss (q := X.run x') ?_ ⟨x', ⟨hS₁.1.trans hx'.1, hx'.2⟩, rfl⟩
      rw [himg]; exact ⟨_, hS.zp.up (a2 hp), e2⟩
  have hT := tip_half hf hP hQ hc' hW hd' hA' hℓ'
  have b7 : K₁ ⊆ d'.f '' half := by
    rw [← himg]
    refine hD'.fill b1 b2 b6 ?_
    obtain ⟨q, h1, h2⟩ := mem_closure_iff.1 b4 _ hD'.isOpen (by rw [himg]; exact ⟨_, hT, rfl⟩)
    exact ⟨q, h2, h1⟩
  -- in the other region
  obtain ⟨e1, e2⟩ := pull_set hF'.zp b1 b7
  set K₂ := {p ∈ half | d'.f p ∈ K₁} with hK₂
  have hcl2 : slit c' t' 1 ∈ closure K₂ := by
    refine mem_closure_iff.2 fun O hO hOT => ?_
    have h1 : IsOpen (d'.f '' (O ∩ half)) := by
      have e3 : O ∩ half = pt '' (pt ⁻¹' O ∩ H) := by
        ext p; constructor
        · rintro ⟨h2, z, hz, rfl⟩; exact ⟨z, ⟨h2, hz⟩, rfl⟩
        · rintro ⟨z, ⟨h2, hz⟩, rfl⟩; exact ⟨h2, z, hz, rfl⟩
      rw [e3]; exact hF'.zp.isOpen_sub ((hO.preimage OnePoint.continuous_coe).inter N1_1.isOpen_H) inter_subset_right
    obtain ⟨_, ⟨p, ⟨h2, h3⟩, rfl⟩, h4⟩ := mem_closure_iff.1 b4 _ h1 ⟨_, ⟨hOT, hT⟩, rfl⟩
    exact ⟨p, h2, h3, h4⟩
  have hoff2 : ∀ p ∈ K₂, p ∉ slit c' t' '' I := by
    rintro _ ⟨-, hp⟩ ⟨r, hr, rfl⟩
    rcases le_total r u₁' with h1 | h1
    · exact disjoint_left.1 hf.sepQ (b3 hp) (c2' r ⟨hr.1, h1⟩)
    · have h2 : d'.f (slit c' t' r) ∈ (crs Q.E ℓ).trace := by rw [hcr, c3']; exact ⟨r, ⟨h1, hr.2⟩, rfl⟩
      rw [c3] at h2
      obtain ⟨r', hr', e3⟩ := h2
      have hrI : r' ∈ I := ⟨hu₁.1.trans hr'.1, hr'.2⟩
      obtain ⟨q, hq, e4⟩ := hp
      refine hS.off q (a2 hq) ⟨r', hrI, hF.inj (hS.sub r' hrI).1 (hS.zp.maps (subset_closure (a2 hq))) (e3.trans e4.symm)⟩
  have h2half : K₂ ⊆ half := fun p hp => hp.1
  have b8 := hS'.grab hT K₂ e1 h2half hoff2 hcl2
  obtain ⟨e5, e6⟩ := pull_set hS'.zp e1 b8
  set K₃ := {p ∈ half | c'.zipChart t' p ∈ K₂} with hK₃
  have h3half : K₃ ⊆ half := fun p hp => hp.1
  have e7 : (d'.f ∘ c'.zipChart t') '' K₃ = K₁ := by rw [image_comp, e6, e2]
  refine ⟨closure K₃, e5.closure, closure_mono h3half, ?_, ?_, fun p hp => ?_⟩
  · obtain ⟨p, hp, e8⟩ := lim_pull hS'.zp.cont h3half (q := slit c' t' 1) (by rw [e6]; exact hcl2)
    exact slt_tip hS' (closure_mono h3half hp) e8 ▸ hp
  · obtain ⟨p, hp, e8⟩ := lim_pull hZF' h3half (q := pole) (by rw [e7]; exact b5)
    exact ((ends_after hc' hd' hA') p (closure_mono h3half hp)).1 e8 ▸ hp
  · have h1 : d'.f (c'.zipChart t' p) ∈ closure K₁ := by
      rw [← e7]; exact ((hZF' p (closure_mono h3half hp)).mono (h3half.trans subset_closure)).mem_closure_image hp
    exact closure_minimal (fun q hq => hf.uR q (b3 hq)) (isClosed_singleton.preimage hu) h1

end IGBlueprint.Lib.N14_1FinTrc
