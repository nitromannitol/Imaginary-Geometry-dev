import IGBlueprint.Lib.N13_2FinPs
import IGBlueprint.Lib.N8_1FinTurn

/-!
# Node 13.2: the walls that remain after linked first passes

`rem_val`: the wall that remains after a pass is the exposed wall off finitely many points.
`rem_link`: the remaining walls of two linked passes correspond under the boundary homeomorphism of the
lifted inclusion.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint
open N17_2Chart (aff)
open IGBlueprint.Lib.N6_4Fin (realPt_mem pole_mem)
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 seen near sign_opp sign_sq sign_ne pass_end lam_pos aff_realPt)

variable {k : ℝ} {s : Side} {u v : Wall} {x : St} {A : Curve}

/-- Walls whose values correspond off a finite set. -/
theorem wall_off {u v : Wall} (hu : u.valid) (hv : v.valid)
    (hu0 : ∀ i, u.diff i ≠ 0) (hv0 : ∀ i, v.diff i ≠ 0) {T : ℝ ≃o ℝ} (h0 : T 0 = 0) {S : Set ℝ}
    (hS : S.Finite) (h : ∀ r, 0 < r → r ∉ S → v.val (T r) = u.val r) : v = mvU T u := by
  refine wall_mv h0 hu hv hu0 hv0 fun r hr => ?_
  have h1 : ∀ᶠ z in 𝓝[>] r, z ∉ S := by
    have h2 : (S \ {r})ᶜ ∈ 𝓝 r :=
      (hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with z hz hzr hzS
    exact hz ⟨hzS, (show r < z from hzr).ne'⟩
  have h2 : ∀ᶠ z in 𝓝[>] r, v.val (T z) = v.val (T r) := by
    have h3 := N7_3Fin.val_right v (T r)
    rw [← map_nhdsGT] at h3
    exact h3
  obtain ⟨z, h4, h5, h6, h7⟩ := (h1.and (h2.and ((N7_3Fin.val_right u r).and
    self_mem_nhdsWithin))).exists
  rw [← h5, ← h6]
  exact h z (hr.trans_lt h7) h4

/-- **The remaining wall is the exposed wall.** -/
theorem rem_val (hk : ordinary k) (hx : Inv k s u x) {c : Curve} (hc : N8_1Fin.Ends s x c)
    (hA : ∃ h, (upPass k s u h).arc = arcOf x c) :
    Side1 s (arcOf x c) (incident (arcOf x c) s.opp.sign) ∧ (remOf s u (arcOf x c)).valid ∧
      (∀ i, (remOf s u (arcOf x c)).diff i ≠ 0) ∧
      ∃ S : Set ℝ, S.Finite ∧ ∀ r, 0 < r → r ∉ S →
        (remOf s u (arcOf x c)).val r = seen s u (ret s (arcOf x c)) (s.sign * r) := by
  obtain ⟨θ, Θ, B, hT, hO⟩ : ∃ θ Θ B, Tip s c θ Θ B ∧ Ok k s u θ B x := by
    rcases hc with ⟨h1, a, ha, hl, rfl⟩ | ⟨h1, h2, rfl⟩
    · obtain ⟨θ, Θ, B, h3, h4⟩ := tip_active k ha hl
      exact ⟨θ, Θ, B, h3, h4 _ _ hx⟩
    · obtain ⟨θ, Θ, B, h3, h4⟩ := tip_ray hk s
      exact ⟨θ, Θ, B, h3, h4 _ _ hx h1 h2⟩
  obtain ⟨h, hh⟩ := hA
  set p := upPass k s u h with hp
  have e0 : p.remaining = remOf s u (arcOf x c) := by rw [remOf_eq, hh]; rfl
  have c0 : p.retained = incident (arcOf x c) s.opp.sign := by unfold Pass.retained; rw [hh]; rfl
  obtain ⟨J, hJ⟩ := hO.jump
  obtain ⟨-, -, -, -, -, g6, -, -, g9, a, b, ha, hb, he, S, hS, hSv⟩ :=
    pass_end (p := p) hk.1 hx.trav hT.last hh hJ hO.hgt hO.low
  rw [e0] at g6 hSv
  rw [c0] at he g9
  rw [hh] at g9
  replace hSv : ∀ y ∉ S, (passWord k s (remOf s u (arcOf x c))).heights k y = B x.2.1 (a * y + b) := hSv
  replace g9 : Side1 s (arcOf x c) (incident (arcOf x c) s.opp.sign) := g9
  refine ⟨g9, g6.1, g6.2.1, ?_⟩
  obtain ⟨S₂, hS₂, hB⟩ := hO.hgt
  have hla : s.sign * lam k ≠ 0 := mul_ne_zero (sign_ne _) (lam_pos hk.1).ne'
  refine ⟨(fun r => s.sign * r) ⁻¹' (S ∪ (fun y => a * y + b) ⁻¹' S₂) ∪
      ((remOf s u (arcOf x c)).steps.map Prod.fst).toFinset, ?_, fun r hr hrS => ?_⟩
  · refine Finite.union (Finite.preimage (fun x _ y _ e => mul_left_cancel₀ (sign_ne s) e)
      (hS.union (N7_3Fin.finite_aff ha hS₂))) (Finset.finite_toSet _)
  · rw [mem_union, not_or, mem_preimage, mem_union, not_or] at hrS
    obtain ⟨⟨h1, h2⟩, h3⟩ := hrS
    set y := s.sign * r with hy
    have hsy : s.sign * y = r := by rw [hy, ← mul_assoc, sign_sq, one_mul]
    have hy0 : y ≠ 0 := by rintro e; rw [e, mul_zero] at hsy; exact hr.ne hsy
    have hay : |y| = r := by rw [abs_side (s := s) (by rw [hsy]; exact hr.le), hsy]
    have h4 := (N7_3Fin.passWord_heights (k := k) (s := s) g6.1 hy0 (by
      rw [hay]
      intro m hm e
      exact h3 (by simpa using ⟨m.2, by rw [← e]; exact hm⟩))).1 (by rw [hsy]; exact hr)
    rw [hay, hSv y h1] at h4
    have h5 : (ch x ∘ θ) (realPt (a * y + b)) = ret s (arcOf x c) (realPt y) := by
      have := he (realPt_mem y)
      rw [show ret s (arcOf x c) (realPt y) = _ from this]
      show _ = (ch x ∘ θ) (aff a b (realPt y))
      rw [aff_realPt]
    have h6 : (ch x ∘ θ) (realPt (a * y + b)) ∉ s.opp.physicalRay := by
      rw [h5]
      exact fun hm => disjoint_left.1 g9.walk.off (g9.right (by rw [hsy]; exact hr.le)) hm
    have h7 := (hB _ h2).2.1 h6
    rw [h7, ← N7_3Fin.seen_aff ha] at h4
    have h8 : seen s u ((ch x ∘ θ) ∘ aff a b) y = seen s u (ret s (arcOf x c)) y :=
      (N7_3Fin.seen_congr (g := ret s (arcOf x c)) (fun z hz => (he hz).symm) y)
    rw [h8] at h4
    have h9 := mul_left_cancel₀ hla h4
    linarith

variable {E F : SphereMap} {T T₁ : ℝ ≃o ℝ} {a b a₁ b₁ : ℝ}

/-- An inclusion keeps the physical side of the pass, in both directions. -/
theorem side_iff (hE : Inc s E T a b) {p : Sph} (hp : p ∈ closure half) :
    E p ∈ s.physicalRay ↔ p ∈ s.physicalRay := by
  constructor
  · rintro ⟨y, hy, e⟩
    obtain ⟨r, rfl⟩ := T.surjective y
    have hr : 0 < s.sign * r := (side_T hE s).1 hy
    rw [← hE.real r (gap_side hE.incl.apos hr.le)] at e
    rw [← hE.emb.inj (realPt_mem r) hp e]
    exact ⟨r, hr, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : 0 < s.sign * y := hy
    exact ⟨T y, (side_T hE s).2 hy', (hE.real y (gap_side hE.incl.apos hy'.le)).symm⟩

/-- The exposed values of linked charts. -/
theorem seen_link (hE : Inc s E T a b) (hu : u = mvU (reO s T) v) (hF : Inc s F T₁ a₁ b₁)
    {r' r : SphereMap} (hr' : MapsTo r' (closure half) (closure half))
    (hch : ∀ z ∈ closure half, E (r' z) = r (F z)) {y : ℝ}
    (hy : 0 < s.sign * y) : seen s u r (T₁ y) = seen s v r' y := by
  have hev : ∀ᶠ z in 𝓝 y, 0 < s.sign * z :=
    (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hy)
  have h1 : ∀ {z}, 0 < s.sign * z → E (r' (realPt z)) = r (realPt (T₁ z)) := fun {z} hz => by
    rw [hch _ (realPt_mem z), hF.real z (gap_side hF.incl.apos hz.le)]
  have h2 : near s r (T₁ y) ↔ near s r' y := by
    unfold near
    have e : 𝓝 (T₁ y) = map T₁ (𝓝 y) := (T₁.toHomeomorph.map_nhds_eq y).symm
    rw [e, eventually_map]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · filter_upwards [h, hev] with z hz hz0
      rwa [← h1 hz0, side_iff hE (hr' (realPt_mem z))] at hz
    · filter_upwards [h, hev] with z hz hz0
      rwa [← h1 hz0, side_iff hE (hr' (realPt_mem z))]
  unfold seen
  by_cases hn : near s r' y
  · rw [ite_eq_left (h2.2 hn), ite_eq_left hn]
    obtain ⟨q, hq, e⟩ := hn.self_of_nhds
    have hq' : 0 < s.sign * q := hq
    rw [← h1 hy, ← e, hE.real q (gap_side hE.incl.apos hq'.le)]
    show u.val |T q| = v.val |q|
    rw [abs_side hq'.le, abs_side ((side_T hE s).2 hq').le, hu, ← mvU_val (reO s T) v, reO_apply,
      ← mul_assoc, sign_sq, one_mul]
  · rw [ite_eq_right (h2.not.2 hn), ite_eq_right hn]

/-- **The remaining walls of linked passes correspond.** -/
theorem rem_link (hk : ordinary k) (hE : Inc s E T a b) (hu : u = mvU (reO s T) v)
    {x' : St} (hx' : Inv k s v x') (hx : Inv k s u x) {c' c : Curve} (hc' : N8_1Fin.Ends s x' c')
    (hc : N8_1Fin.Ends s x c) (hA' : ∃ h, (upPass k s v h).arc = arcOf x' c')
    (hA : ∃ h, (upPass k s u h).arc = arcOf x c) (he : arcOf x c = (arcOf x' c').map E) :
    ∃ (F : SphereMap) (T₁ : ℝ ≃o ℝ) (a₁ b₁ : ℝ), Inc s F T₁ a₁ b₁ ∧
      (∀ z ∈ closure half, E (ret s (arcOf x' c') z) = ret s (arcOf x c) (F z)) ∧
      Emb (ret s (arcOf x' c')) ∧ Emb (ret s (arcOf x c)) ∧ (remOf s v (arcOf x' c')).valid ∧
      remOf s u (arcOf x c) = mvU (reO s T₁) (remOf s v (arcOf x' c')) := by
  obtain ⟨g1, g2, g3, S, hS, g4⟩ := rem_val hk hx hc hA
  obtain ⟨g1', g2', g3', S', hS', g4'⟩ := rem_val hk hx' hc' hA'
  have h1 := trace_link hE.emb g1'.walk.sub
  rw [← he] at h1
  obtain ⟨F, T₁, a₁, b₁, hF, hch, -⟩ := lift_region hE (rgn_side g1') (rgn_side g1) h1.1 h1.2
    (by rw [g1'.ends.1, g1.ends.1, hE.fix])
  refine ⟨F, T₁, a₁, b₁, hF, hch, g1'.emb, g1.emb, g2', ?_⟩
  have hr0 : reO s T₁ 0 = 0 := by rw [reO_apply, mul_zero, hF.zero, mul_zero]
  refine wall_off g2' g2 g3' g3 hr0 (S := S' ∪ reO s T₁ ⁻¹' S)
    (hS'.union (hS.preimage (OrderIso.injective _).injOn)) fun r hr hn => ?_
  rw [mem_union, not_or] at hn
  have hr2 : 0 < reO s T₁ r := by rw [← hr0]; exact (reO s T₁).lt_iff_lt.2 hr
  have hsr : 0 < s.sign * (s.sign * r) := by rw [← mul_assoc, sign_sq, one_mul]; exact hr
  rw [g4 _ hr2 hn.2, g4' r hr hn.1, reO_apply, ← mul_assoc, sign_sq, one_mul]
  exact seen_link hE hu hF g1'.emb.maps hch hsr

end IGBlueprint.Lib.N13_2Fin
