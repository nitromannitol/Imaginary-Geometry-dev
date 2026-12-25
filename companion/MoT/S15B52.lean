import MoT.S15B52B
import MoT.S15B52C
import MoT.S15B3J1

/-!
# 15.B52: a competitor extends over the interface

Text: `paper/parts/21-thin.tex` 321-379 and `22-zip.tex` 817-861 in the half-plane (row 15.B5).

* `clock_dense`: a dense set of lengths is read at a dense set of times.
* `bead`: one ambient bead with a competitor has all properties of `Bead`.
* `extends_interface`: the statement of 15.B52.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15B52

open MoT.Anc

/-- What holds for almost every chord holds, almost surely, in all beads of the cut wedge. -/
theorem ae_chords {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) {A : Curve → Prop}
    (hA : ∀ᵐ c ∂adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2), A c) :
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ i l h c, r i = some (l, h, c) → A (c 0) := by
  obtain ⟨G, hG, hGm, hGA⟩ := hA.exists_measurable_mem
  have h1 : ∀ᵐ e ∂asProb (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))), e ∈ (fun c : Fin 1 → Curve => c 0) ⁻¹' G := by
    rw [asProb_adjLaw hγ h₁ h₂]; exact S15O1.ae_oneCurve hGm hG
  exact (S15O1.ae_beads (γ := γ) (W := W₁ + W₂) (hGm.preimage (measurable_pi_apply 0)) h1).mono
    fun r hr i l h c hi => hGA _ (hr i l h c hi)

/-! ## The walls -/

theorem wall_inner (s : Side) (c : Fin 1 → Curve) : walls (sideOf s) c s.opp = c 0 := by
  cases s <;> simp [walls, sideOf, Side.opp, Side.select]

theorem wall_outer (s : Side) (c : Fin 1 → Curve) : walls (sideOf s) c s = rayCurve s := by
  cases s <;> simp [walls, sideOf, Side.select]

theorem compl_walls (s : Side) (c : Fin 1 → Curve) :
    half \ ((walls (sideOf s) c .left).trace ∪ (walls (sideOf s) c .right).trace) = half \ (c 0).trace := by
  have hray : ∀ z ∈ (rayCurve s).trace, z ∉ half := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨ψ, -, h⟩ := Lib.N29_7Fin.run_ofFun (Lib.N14_1.continuousOn_rayFun s) (S13C0.rayFun_inj s)
    rw [S13C0.rayCurve_ofFun, h t ht]
    unfold Lib.N14_1.rayFun
    split_ifs
    · exact (Lib.N4_5B.realPt_mem_frontier _).2
    · exact Lib.N1_1.pole_not_mem_half
  have e : (walls (sideOf s) c .left).trace ∪ (walls (sideOf s) c .right).trace = (c 0).trace ∪ (rayCurve s).trace := by
    rw [← wall_inner s c, ← wall_outer s c]
    cases s
    exacts [union_comm _ _, rfl]
  rw [e]
  ext z
  exact ⟨fun h => ⟨h.1, fun h' => h.2 (.inl h')⟩, fun h => ⟨h.1, fun h' => h'.elim h.2 fun h' => hray z h' h.1⟩⟩

/-- The outer bank runs along the line, outwards. -/
theorem outer_pos {s : Side} {c : Fin 1 → Curve} {P : Piece} (hP : IsPiece half (walls (sideOf s) c) P) :
    ∃ f : ℝ → ℝ, StrictMonoOn f (Ioi 0) ∧ ∀ x > 0, P.F (realPt (s.sign * x)) = realPt (s.sign * f x) := by
  obtain ⟨ha, -, hb, -, hm, hu, h⟩ := (hP.2 s).2
  obtain ⟨y, hy, hyr⟩ := S13C0.ray_run s
  have hmem : ∀ x : ℝ, 0 < x → P.u s x ∈ Ioo (0 : ℝ) 1 := fun x hx =>
    have h1 := (hu ▸ mem_image_of_mem _ hx : P.u s x ∈ Ioo (P.a s) (P.b s))
    ⟨ha.trans_lt h1.1, h1.2.trans_le hb⟩
  refine ⟨fun x => y (P.u s x), fun x hx x' hx' hxx => hy (hmem x hx) (hmem x' hx') (hm hx hx' hxx), fun x hx => ?_⟩
  rw [h x hx, wall_outer, (hyr _ (hmem x hx)).2]

/-! ## The clock -/

/-- **A dense set of lengths is read at a dense set of times.** -/
theorem clock_dense {ℓ : ℝ → ℝ≥0∞} (hm : StrictMonoOn ℓ unitInterval) (hc : ContinuousOn ℓ unitInterval) {T : Set ℝ≥0∞}
    (hT : Ioo (ℓ 0) (ℓ 1) ⊆ closure T) : Ioo (0 : ℝ) 1 ⊆ closure (ℓ ⁻¹' T) := by
  intro t ht
  rw [mem_closure_iff]
  intro O hO hto
  obtain ⟨x, y, hxy, hO'⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((hO.inter isOpen_Ioo).mem_nhds ⟨hto, ht⟩)
  obtain ⟨y', hy1, hy2⟩ := exists_between hxy.2
  have hI : Icc t y' ⊆ unitInterval := fun z hz => by
    rcases hz.1.eq_or_lt with h | h
    · exact h ▸ Ioo_subset_Icc_self ht
    · exact Ioo_subset_Icc_self (hO' ⟨hxy.1.trans h, hz.2.trans_lt hy2⟩).2
  have h1 : t ∈ unitInterval := hI ⟨le_rfl, hy1.le⟩
  have h2 : y' ∈ unitInterval := hI ⟨hy1.le, le_rfl⟩
  obtain ⟨v, hv⟩ := exists_between (hm h1 h2 hy1)
  have h3 : v ∈ Ioo (ℓ 0) (ℓ 1) :=
    ⟨(hm unitInterval.zero_mem h1 ht.1).trans hv.1, hv.2.trans_le (hm.monotoneOn h2 unitInterval.one_mem h2.2)⟩
  obtain ⟨v', hv', hvT⟩ := mem_closure_iff.1 (hT h3) _ isOpen_Ioo hv
  obtain ⟨z, hz, rfl⟩ := intermediate_value_Ioo hy1.le (hc.mono hI) hv'
  exact ⟨z, (hO' ⟨hxy.1.trans hz.1, hz.2.trans hy2⟩).1, hvT⟩

/-! ## One bead -/

/-- **One ambient bead with a competitor.** -/
theorem bead {γ k : ℝ} {ws : Side → ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} (hd : IsCut γ r d) {ℓ : ℕ → ℝ → ℝ≥0∞}
    (hℓ : InterfaceClock γ r d ℓ) {I : Set ℕ} {a b : ℕ → ℝ≥0∞} {t : Side → ℕ → ℕ} {p : ℕ → ℝ≥0∞ → Sph} {G : Side → ℕ → SphereMap}
    (hL : LenRealization γ (fun s => (d s).out) I a b t p G) {i : ℕ} {l : ℝ} {h : HField} {c : Fin 1 → Curve} (hi : r i = some (l, h, c))
    (hg : S12G.ChordGeom k ws (c 0)) {n : ℕ} (hn : n ∈ I) (hsub : Ioo (ℓ i 0) (ℓ i 1) ⊆ Ioo (a n) (b n))
    (hts : ∀ s m, ((d s).out m).isSome → (d s).idx m = i → t s m = n) :
    ∃ (g : Side × ℕ → SphereMap) (V : Side × ℕ → Region),
      Bead {q | ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i} (c 0) (fun v => p n (ℓ i v)) Prod.fst
        (fun q => ((d q.1).piece q.2).F) g (fun q => ((d q.1).piece q.2).U) V (fun q => ((d q.1).piece q.2).u q.1.opp)
        (fun q => ((d q.1).piece q.2).a q.1.opp) (fun q => ((d q.1).piece q.2).b q.1.opp) ∧
      ∀ s m, ((d s).out m).isSome → (d s).idx m = i → EqOn (g (s, m)) (G s m) half := by
  have hsome : (r i).isSome := by rw [hi]; rfl
  obtain ⟨hm, hc⟩ := hℓ.1 i hsome
  have hlt : ℓ i 0 < ℓ i 1 := hm unitInterval.zero_mem unitInterval.one_mem zero_lt_one
  obtain ⟨ha, hb⟩ := (Ioo_subset_Ioo_iff hlt).1 hsub
  have hmaps : MapsTo (ℓ i) unitInterval (Icc (a n) (b n)) := fun v hv =>
    ⟨ha.trans (hm.monotoneOn unitInterval.zero_mem hv hv.1), (hm.monotoneOn hv unitInterval.one_mem hv.2).trans hb⟩
  have hQ : ContinuousOn (fun v => p n (ℓ i v)) unitInterval := (hL.cont n hn).comp hc hmaps
  have hP : ∀ s m, ((d s).out m).isSome → (d s).idx m = i → IsPiece half (walls (sideOf s) c) ((d s).piece m) := fun s m h1 h2 => by
    obtain ⟨⟨l', g'⟩, hg'⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨l₂, k₂, c₂, hr, hp, -⟩ := (hd s).1 m l' g' hg'
    rw [h2, hi] at hr
    cases hr
    exact hp
  have ec : (fun _ : Fin 1 => c 0) = c := funext fun j => by rw [Subsingleton.elim j 0]
  have hcomp : ∀ s m, ((d s).out m).isSome → (d s).idx m = i → IsComp (half \ (c 0).trace) ((d s).piece m).U := fun s m h1 h2 =>
    compl_walls s c ▸ (hP s m h1 h2).1
  -- the maps of the competitor extend
  have hK : IsCompact (p n '' Icc (a n) (b n)) := isCompact_Icc.image_of_continuousOn (hL.cont n hn)
  have hKl : LocallyConnectedSpace (p n '' Icc (a n) (b n)) := path_conn isCompact_Icc (conn_ennreal (hL.lt n hn).le) (hL.cont n hn)
  have hex : ∀ q : Side × ℕ, ∃ (g : SphereMap) (V : Region), ((d q.1).out q.2).isSome → (d q.1).idx q.2 = i →
      EqOn g (G q.1 q.2) half ∧ IsComp (half \ p n '' Icc (a n) (b n)) V ∧ Extended g half V := fun q => by
    by_cases hq : ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i
    · obtain ⟨V, hV, hu⟩ := hL.conf q.1 q.2 hq.1
      rw [hts q.1 q.2 hq.1 hq.2] at hV
      obtain ⟨h1, h2⟩ := line_union hK hKl
      obtain ⟨g, e1, e2, -⟩ := S05M7.exists_extension h1 h2 (isComp_line hV) (Or.inl rfl) hu
      exact ⟨g, V, fun _ _ => ⟨e1, hV, e2⟩⟩
    · exact ⟨id, ∅, fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩
  choose g V hgV using hex
  have himg : ∀ q : Side × ℕ, ((d q.1).out q.2).isSome → (d q.1).idx q.2 = i → g q '' half = V q := fun q h1 h2 =>
    (hgV q h1 h2).2.2.1.2.2.1.image_eq
  have hlim : ∀ q : Side × ℕ, ((d q.1).out q.2).isSome → (d q.1).idx q.2 = i → ∀ x : ℝ,
      Tendsto (G q.1 q.2) (𝓝[half] realPt x) (𝓝 (g q (realPt x))) := fun q h1 h2 x =>
    (((hgV q h1 h2).2.2.2 _ (Lib.N4_5B.realPt_mem_frontier x).1).mono_left (nhdsWithin_mono _ subset_closure)).congr'
      (eventually_nhdsWithin_of_forall fun z hz => (hgV q h1 h2).1 hz)
  have honce : ∀ q : Side × ℕ, ((d q.1).out q.2).isSome → (d q.1).idx q.2 = i → ∀ q' : Side × ℕ, ((d q'.1).out q'.2).isSome →
      (d q'.1).idx q'.2 = i → V q = V q' → q = q' := fun q h1 h2 q' h1' h2' e => by
    obtain ⟨e1, e2⟩ := hL.distinct q.1 q.2 q'.1 q'.2 h1 h1' ((hts _ _ h1 h2).trans (hts _ _ h1' h2').symm) (by
      rw [← (hgV q h1 h2).1.image_eq, ← (hgV q' h1' h2').1.image_eq, himg q h1 h2, himg q' h1' h2', e])
    exact Prod.ext e1 e2
  obtain ⟨T, -, hT, hl⟩ := hL.land n hn
  have hT' : Ioo (0 : ℝ) 1 ⊆ closure (ℓ i ⁻¹' T) := clock_dense hm hc (hsub.trans hT)
  refine ⟨g, V, ⟨hg.simple, ⟨1, unitInterval.one_mem, hg.chord.2.1⟩, fun z hz => free_dense hg hz, fun q hq => hcomp _ _ hq.1 hq.2,
    fun W hW => ?_, fun q hq q' hq' e => ?_, fun q hq => ((hP _ _ hq.1 hq.2).2 q.1).1.1, fun q hq => ?_, fun q hq x hx => ?_,
    fun q hq x hx => ?_, fun q hq x hx y hy e => ?_, hQ, fun v hv => hL.inside n hn (hmaps hv), fun q hq => (hgV q hq.1 hq.2).2.2,
    fun q hq => (S16C7.comp_sub (hgV q hq.1 hq.2).2.1).trans sdiff_subset,
    fun q hq q' hq' z hz hz' => honce q hq.1 hq.2 q' hq'.1 hq'.2 (S16C7.comp_eq (hgV q hq.1 hq.2).2.1 (hgV q' hq'.1 hq'.2).2.1 hz hz'),
    fun q hq x hx => ?_, fun q hq x hx => ?_, fun ε hε => ?_⟩, fun s m h1 h2 => (hgV (s, m) h1 h2).1⟩
  · obtain ⟨s, ⟨P, hp, hpU⟩, -⟩ := S15B3.comp_one_side hg hW
    rw [ec] at hp
    obtain ⟨m, h1, h2, h3⟩ := (hd s).2.2.1 i l h c hi P hp
    exact ⟨(s, m), ⟨h1, h2⟩, h3.trans hpU⟩
  · obtain ⟨s, -, hs⟩ := S15B3.comp_one_side hg (hcomp _ _ hq.1 hq.2)
    rw [ec] at hs
    have e1 : q.1 = q'.1 := (hs q.1 ⟨_, hP _ _ hq.1 hq.2, rfl⟩).trans (hs q'.1 ⟨_, hP _ _ hq'.1 hq'.2, e.symm⟩).symm
    obtain ⟨s₁, m₁⟩ := q
    obtain ⟨s₂, m₂⟩ := q'
    obtain rfl : s₁ = s₂ := e1
    exact congrArg (Prod.mk s₁) ((hd s₁).2.1 m₁ m₂ hq.1 hq'.1 (hq.2.trans hq'.2.symm) e)
  · obtain ⟨h1, h2, h3, -, h4, h5, -⟩ := ((hP _ _ hq.1 hq.2).2 q.1.opp).2
    exact ⟨h1, h2, h3, h4, h5⟩
  · have h1 := ((hP _ _ hq.1 hq.2).2 q.1.opp).2.2.2.2.2.2.2 x hx
    rwa [wall_inner] at h1
  · obtain ⟨f, hf, hfF⟩ := outer_pos (hP _ _ hq.1 hq.2)
    have h1 := outer_free hg (hcomp _ _ hq.1 hq.2) ((hP _ _ hq.1 hq.2).2 q.1).1.1 hf hfF hx
    show ((d q.1).piece q.2).F (realPt (q.1.sign * x)) ∈ _
    rw [hfF x hx]
    exact ⟨front_real _, h1⟩
  · obtain ⟨f, hf, hfF⟩ := outer_pos (hP _ _ hq.1 hq.2)
    have h1 : ((d q.1).piece q.2).F (realPt (q.1.sign * x)) = ((d q.1).piece q.2).F (realPt (q.1.sign * y)) := e
    rw [hfF x hx, hfF y hy] at h1
    refine hf.injOn hx hy (mul_left_cancel₀ (a := q.1.sign) ?_ (realPt_inj h1))
    cases q.1 <;> simp [Side.sign]
  · obtain ⟨h0, -, h1, hu, hmo, hui, -⟩ := ((hP _ _ hq.1 hq.2).2 q.1.opp).2
    refine S16C7.landing (p := fun v => p n (ℓ i v)) hQ (hgV q hq.1 hq.2).2.2.2 q.1.opp h0 h1 hu hmo hui hT' (fun y hy hyT => ?_) hx
    have h2 := hℓ.2 q.1 q.2 y hq.1 hy
    rw [hq.2] at h2
    have h3 := hl q.1 q.2 y hq.1 (hts _ _ hq.1 hq.2) hy (h2 ▸ hyT)
    rw [← h2] at h3
    exact h3.congr' (eventually_nhdsWithin_of_forall fun z hz => ((hgV q hq.1 hq.2).1 hz).symm)
  · obtain ⟨z, hz, h1⟩ := hL.outer q.1 q.2 x hq.1 hx
    have hne : (𝓝[half] realPt (q.1.sign * x)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (Lib.N4_5B.realPt_mem_frontier (q.1.sign * x)).1
    exact tendsto_nhds_unique (hlim q hq.1 hq.2 _) h1 ▸ hz
  · refine Set.Finite.of_injOn (f := V) (fun q hq => ?_) (fun q hq q' hq' e => honce q hq.1.1 hq.1.2 q' hq'.1.1 hq'.1.2 e)
      (small_comps hK hKl hε)
    exact ⟨(hgV q hq.1.1 hq.1.2).2.1, himg q hq.1.1 hq.1.2 ▸ hq.2⟩

/-- Let the ambient bead `i` go into the target disk `n`. The maps `G ∘ F⁻¹` of its components have a common continuous
extension `Φ` to the closed half-plane, which is `p` on the interface, takes the boundary to the boundary, and is holomorphic and injective
off the interface. -/
theorem extends_interface {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d, IsCut γ r d → ∀ ℓ, InterfaceClock γ r d ℓ →
      ∀ I a b t p G, LenRealization γ (fun s => (d s).out) I a b t p G → ∀ i l h c, r i = some (l, h, c) → ∀ n ∈ I,
        Ioo (ℓ i 0) (ℓ i 1) ⊆ Ioo (a n) (b n) → (∀ s m, ((d s).out m).isSome → (d s).idx m = i → t s m = n) →
        ∃ Φ : SphereMap, ContinuousOn Φ (closure half) ∧ MapsTo Φ (closure half) (closure half) ∧
          MapsTo Φ (frontier half) (frontier half) ∧ MapsTo Φ (half \ (c 0).trace) half ∧ InjOn Φ (half \ (c 0).trace) ∧
          (∀ z, pt z ∈ half \ (c 0).trace → DifferentiableAt ℂ (localCoord Φ) z) ∧
          (∀ u ∈ unitInterval, Φ ((c 0).run u) = p n (ℓ i u)) ∧
          ∀ s m, ((d s).out m).isSome → (d s).idx m = i → EqOn (G s m) (Φ ∘ ((d s).piece m).F) half := by
  have hgeom := (S12G.chord_geometry (k := γ ^ 2) (l := W₁ - 2) (r := W₂ - 2)
    ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩ (by linarith) (by linarith)).1
  filter_upwards [ae_chords hγ h₁ h₂ hgeom] with r hr d hd ℓ hℓ I a b t p G hL i l h c hi n hn hsub hts
  obtain ⟨g, V, hB, hgG⟩ := bead hd hℓ hL hi (hr i l h c hi) hn hsub hts
  obtain ⟨Φ, f1, f2, f3, f4, f5, f6, f7, f8⟩ := hB.extension
  exact ⟨Φ, f1, f2, f3, f4, f5, f6, f7, fun s m h1 h2 z hz => (hgG s m h1 h2 hz).symm.trans (f8 (s, m) ⟨h1, h2⟩ hz).symm⟩

end MoT.S15B52
