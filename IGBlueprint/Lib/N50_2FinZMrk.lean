import IGBlueprint.Lib.N50_2FinZMar
import IGBlueprint.Lib.N50_2FinZGen
import IGBlueprint.Lib.N50_2FinZEnc

/-!
# Node 50.2, step `LastStep`: the marks have small neighbourhoods

`Gen.sm`: the contour encloses small neighbourhoods of each mark. `Nsc`: the same in the sphere. `nst_of_nsc`: a disk of the future reads this in its chart.
`sm_of_nst`: and back.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real unitInterval

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)

variable {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {p w : ℂ} {e e' : ℂ → PlaneRay} {l : Lens} {U : Set ℂ} {t : ℝ}

/-- **The block of a disk**, on the clock of the contour. -/
theorem mark_blk (hA : c.atArea) (hw : points (l.window w) = U) (hc : IsCompact (closure (points l.dom))) (hUt : U ⊆ (c.η '' Iic (c.through w))ᶜ)
    (hne : U.Nonempty) (ho : l.orderedBlock w (c.side w .right)) : w ∉ closure U ∧ Blk1 c.η (c.through w) U := by
  have h1 : closure U ⊆ (fun a => Complex.exp a + w) '' closure (points l.dom) := by
    refine closure_minimal ?_ (hc.image (expc w)).isClosed
    rw [← hw, win_eq]; exact image_mono subset_closure
  have hbd : Bornology.IsBounded U := (hc.image (expc w)).isBounded.subset (subset_closure.trans h1)
  have hUo : IsOpen U := hw ▸ (l.window w).isOpen
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨a, -, ha⟩ := h1 h
    exact Complex.exp_ne_zero a (by simp at ha)
  · have hQne : {t | c.through w ≤ t ∧ c.η t ∈ U}.Nonempty := by
      obtain ⟨z, hz⟩ := hne
      obtain ⟨r, rfl⟩ := hA.2.1 z
      exact ⟨r, (not_le.1 fun h => hUt hz ⟨r, h, rfl⟩).le, hz⟩
    obtain ⟨bb, ba, -, h2, -⟩ := block_piece hA hw hbd hUo rfl hQne
    have h3 := h2.1 ho.2.1
    intro a b ha hb hfa hfb m hm
    exact h3 ⟨(csInf_le bb ⟨ha, hfa⟩).trans hm.1, hm.2.trans (le_csSup ba ⟨hb, hfb⟩)⟩

theorem closed_past (hc : c.proper) (r : ℝ) : IsClosed (c.η '' Iic r) := N32_3Fin.closed_contour hc _ isClosed_Iic

/-- **The marks have small neighbourhoods.** -/
theorem Gen.sm (G : Gen k q L R c e e') (h2 : 2 < k) (hD : dyadicSeeds ⊤ ⊆ range q) (i : ℕ) : Sm c (c.through (q i)) (q i) := by
  have hi := mem_range_self (f := q) i
  obtain ⟨-, m1⟩ := thr G.full hi
  have hA := G.full.area
  have hp : c.η (c.through (q i)) = q i := (m1 _).2 rfl
  have dsk := fun s => G.geo.many h2 i s
  have cmp : ∀ s, points (c.openSide (q i) s) = sd c (c.through (q i)) s := fun s => side_eq G.world hD G.full hi s
  constructor
  · intro ε hε
    refine small_of hA.1.1 hA.2.1 (fun B hB => bdd_visits hA.1 hB) (fun r hr => (m1 r).1 hr) hp (closed_past hA.1) (fun U hU => ?_) hε
    obtain ⟨-, d2, d3⟩ := dsk .right
    rw [cmp] at d2
    obtain ⟨l, hl, -, hlw⟩ := d2 U hU
    obtain ⟨c1, -, -, c4⟩ := d3 l hl
    have er : c.outward (q i) .right = c.side (q i) .right := by unfold Contour.outward Side.select; exact ite_eq_right (by simp)
    rw [er] at c4
    exact mark_blk hA hlw c1 (comp_sub hU) (comp_ne hU) c4
  · intro ε hε
    set T := c.through (q i) with hT
    have hT' : (N48_4Fin.bwc c (q i)).through (q i) = T := N48_4Fin.bwc_through m1
    have hη : ∀ t, (N48_4Fin.bwc c (q i)).η t = c.η (2 * T - t) := fun _ => rfl
    have img : ∀ r, (N48_4Fin.bwc c (q i)).η '' Iic r = c.η '' Ici (2 * T - r) := fun r => by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨2 * T - x, by simp only [mem_Ici, mem_Iic] at hx ⊢; linarith, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨2 * T - x, by simp only [mem_Ici, mem_Iic] at hx ⊢; linarith, by rw [hη]; congr 1; ring⟩
    have hB := N48_4Fin.bwc_area (z := q i) hA
    obtain ⟨s, hs, h⟩ := small_of (t := T) hB.1.1 hB.2.1 (fun B hb => bdd_visits hB.1 hb) (p := q i) (fun r hr => by
        have := (m1 _).1 ((hη r).symm.trans hr); linarith) (by rw [hη, show 2 * T - T = T by ring]; exact hp) (closed_past hB.1) (fun U hU => by
      rw [img, show 2 * T - T = T by ring] at hU
      obtain ⟨-, d2, d3⟩ := dsk .left
      rw [cmp] at d2
      obtain ⟨l, hl, -, hlw⟩ := d2 U hU
      obtain ⟨c1, -, -, c4⟩ := d3 l hl
      rw [N48_4Fin.outward_bwc m1] at c4
      have := mark_blk hB hlw c1 (by rw [hT', img, show 2 * T - T = T by ring]; exact comp_sub hU) (comp_ne hU) c4
      rwa [hT'] at this) hε
    exact ⟨2 * T - s, by linarith, by rw [← img]; exact h⟩

/-! ### In the sphere -/

/-- **The contour encloses small neighbourhoods** of `p` in the sphere. -/
structure Nsc (c : Contour) (t : ℝ) (p : ℂ) : Prop where
  early : ∀ O ∈ 𝓝 (pt p), ∃ s < t, Enc ((fun r => pt (c.η r)) '' Iic s) (pt p) O
  late : ∀ O ∈ 𝓝 (pt p), ∃ s, t < s ∧ Enc ((fun r => pt (c.η r)) '' Ici s) (pt p) O

theorem enc_of_comp {K : Set ℂ} (hK : IsClosed K) (hp : p ∉ K) {O : Set Sph} (h : closure (pt '' connectedComponentIn Kᶜ p) ⊆ O) :
    Enc (insert pole (pt '' K)) (pt p) O := by
  have oU : IsOpen (connectedComponentIn Kᶜ p) := hK.isOpen_compl.connectedComponentIn
  have hC : IsOpen (pt '' connectedComponentIn Kᶜ p) := OnePoint.isOpenEmbedding_coe.isOpenMap _ oU
  refine ⟨_, hC, isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn, ⟨p, mem_connectedComponentIn hp, rfl⟩, h, ?_⟩
  rintro x ⟨hx1, hx2⟩
  rw [hC.interior_eq] at hx2
  by_cases hxp : x = pole
  · exact .inl hxp
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hxp
  refine .inr ⟨z, ?_, rfl⟩
  by_contra hz
  obtain ⟨_, h2, y, hy, rfl⟩ := mem_closure_iff.1 hx1 _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ (hK.isOpen_compl.connectedComponentIn (x := z)))
    ⟨z, mem_connectedComponentIn hz, rfl⟩
  obtain ⟨y', hy', e⟩ := h2
  rw [OnePoint.coe_injective e] at hy'
  refine hx2 ⟨z, ?_, rfl⟩
  rw [connectedComponentIn_eq hy, ← connectedComponentIn_eq hy']
  exact mem_connectedComponentIn hz

theorem ball_sph {O : Set Sph} (hO : O ∈ 𝓝 (pt p)) : ∃ ε > 0, pt '' closedBall p ε ⊆ O := by
  have h1 : pt ⁻¹' O ∈ 𝓝 p := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hO
  obtain ⟨ε, hε, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  exact ⟨ε, hε, image_subset_iff.2 h2⟩

theorem clos_sph {ε : ℝ} {A : Set ℂ} (h : A ⊆ ball p ε) : closure (pt '' A) ⊆ pt '' closedBall p ε :=
  closure_minimal (image_mono (h.trans ball_subset_closedBall)) ((isCompact_closedBall p ε).image OnePoint.continuous_coe).isClosed

theorem Enc.drop {E O : Set Sph} {x : Sph} (h : Enc (insert pole E) x O) (hO : pole ∉ O) : Enc E x O := by
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, h1, h2, h3, h4, fun z hz => (h5 hz).resolve_left fun e => hO (e ▸ h4 (frontier_subset_closure hz))⟩

/-- From the plane to the sphere. -/
theorem Sm.nsc (hc : c.proper) (h1 : ∀ r, c.η r = p → r = t) (h : Sm c t p) : Nsc c t p := by
  have hpole : ∀ ε : ℝ, pole ∉ pt '' closedBall p ε := fun ε => by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e
  constructor
  · intro O hO
    obtain ⟨ε, hε, h2⟩ := ball_sph hO
    obtain ⟨s, hs, h3⟩ := h.early ε hε
    have := (enc_of_comp (closed_past hc s) (by rintro ⟨r, hr, e⟩; rw [h1 r e] at hr; exact absurd hr (not_le.2 hs)) (clos_sph h3)).drop (hpole ε)
    rw [image_image] at this
    exact ⟨s, hs, this.mono Subset.rfl h2⟩
  · intro O hO
    obtain ⟨ε, hε, h2⟩ := ball_sph hO
    obtain ⟨s, hs, h3⟩ := h.late ε hε
    have := (enc_of_comp (N32_3Fin.closed_contour hc _ isClosed_Ici) (by rintro ⟨r, hr, e⟩; rw [h1 r e] at hr; exact absurd hr (not_le.2 hs)) (clos_sph h3)).drop (hpole ε)
    rw [image_image] at this
    exact ⟨s, hs, this.mono Subset.rfl h2⟩

/-- From the sphere to the plane. -/
theorem Nsc.sm (h : Nsc c t p) : Sm c t p := by
  have key : ∀ {K : Set ℂ} {ε : ℝ}, p ∉ K → Enc (pt '' K) (pt p) (pt '' ball p ε) → connectedComponentIn Kᶜ p ⊆ ball p ε := fun {K ε} hp h z hz => by
    have h1 : pt '' connectedComponentIn Kᶜ p ⊆ connectedComponentIn (pt '' K)ᶜ (pt p) :=
      (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn ⟨p, mem_connectedComponentIn hp, rfl⟩ (by
        rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, e⟩
        exact connectedComponentIn_subset _ _ hy (OnePoint.coe_injective e ▸ hx))
    obtain ⟨y, hy, e⟩ := h.comp (h1 ⟨z, hz, rfl⟩)
    exact OnePoint.coe_injective e ▸ hy
  have nb : ∀ ε > 0, pt '' ball p ε ∈ 𝓝 (pt p) := fun ε hε => (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨p, mem_ball_self hε, rfl⟩
  have full : ∀ {K : Set ℂ} {ε : ℝ}, 0 < ε → Enc (pt '' K) (pt p) (pt '' ball p ε) → connectedComponentIn Kᶜ p ⊆ ball p ε := fun {K ε} _ h => by
    by_cases hp : p ∈ K
    · rw [connectedComponentIn_eq_empty (show p ∉ Kᶜ from fun h => h hp)]; exact empty_subset _
    · exact key hp h
  constructor
  · intro ε hε
    obtain ⟨s, hs, h2⟩ := h.early _ (nb ε hε)
    exact ⟨s, hs, full hε (by rwa [image_image])⟩
  · intro ε hε
    obtain ⟨s, hs, h2⟩ := h.late _ (nb ε hε)
    exact ⟨s, hs, full hε (by rwa [image_image])⟩

end IGBlueprint.Lib.N50_2Fin.LastZ
