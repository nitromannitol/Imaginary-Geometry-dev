import IGBlueprint.Lib.N62_6FinQRa
import IGBlueprint.Lib.N15_3Ret
import IGBlueprint.Lib.N62_1FinCor
import IGBlueprint.Lib.N43_4FinPln
import IGBlueprint.Lib.N62_7FinGeo
import IGBlueprint.LandingCharts

/-!
# Node 62.6, the mirror: the seam of a curve which ends at the pole

`Off.no_seam`: if the hydrodynamic chart exists, there is no seam (two accesses at the pole). `pole_pieces`: almost surely a stem which ends at the pole
has no end piece which is the image of an interval under a map fixed before sampling, except the constant one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.HydroBdry (T T_pt T_image_half)

/-! ### Two accesses at the pole -/

theorem Off.trace_eq {c : Curve} (h : Off c) : c.trace = insert pole (c.run '' Ico 0 1) := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · left; rw [h1]; exact h.fin
    · exact Or.inr ⟨t, ⟨ht.1, h1⟩, rfl⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h.fin⟩
    · exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩

theorem low_conn : IsConnected (halfᶜ \ {pole}) := by
  have e : halfᶜ \ {pole} = pt '' {z : ℂ | z.im ≤ 0} := by
    ext u
    constructor
    · rintro ⟨h1, h2⟩
      induction u using OnePoint.rec with
      | infty => exact absurd rfl h2
      | coe w => exact ⟨w, show w.im ≤ 0 from not_lt.1 fun h3 => h1 ⟨w, h3, rfl⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨fun h1 => absurd (N59_2Fin.mem_half.1 h1) (not_lt.2 hw), OnePoint.coe_ne_infty _⟩
  rw [e]
  have hc : Convex ℝ {z : ℂ | z.im ≤ 0} := convex_halfSpace_im_le 0
  exact IsConnected.image ⟨⟨0, by show (0:ℂ).im ≤ 0; simp⟩, hc.isPreconnected⟩ _ OnePoint.continuous_coe.continuousOn

/-- **No three points lie over the pole.** -/
theorem Off.card_le {c : Curve} (h : Off c) {K : Set ℂ} (hK : InteractingSLE.IsFilling K (c.halfCut.track 1)) {F : SphereMap}
    (hF : Extended F half (pt '' (IGBlueprint.H \ K))) {A : Set Sph} (hA : ∀ u ∈ A, u ∈ closure half ∧ u ∉ half ∧ F u = pole) : A.encard ≤ 2 := by
  have hcl : IsClosed (halfᶜ ∪ c.trace) := N15_3Acc.isClosed_compl_half.union (trace_compact c).isClosed
  have hset : (halfᶜ ∪ c.trace)ᶜ = half \ pt '' c.halfCut.track 1 := by
    ext u
    simp only [mem_compl_iff, mem_union, not_or, not_not, Set.mem_sdiff]
    refine and_congr_right fun hu => not_congr ?_
    obtain ⟨w, hw, rfl⟩ := hu
    have hw0 : w ≠ 0 := fun h0 => by have : 0 < w.im := hw; rw [h0] at this; simp at this
    rw [h.trace_eq, h.track]
    constructor
    · rintro (h1 | ⟨t, ht, h1⟩)
      · exact absurd h1 (OnePoint.coe_ne_infty _)
      · exact ⟨w, Or.inr ⟨t, ht, by show value (c.run t) = w; rw [h1]; rfl⟩, rfl⟩
    · rintro ⟨v, hv, h1⟩
      obtain rfl := OnePoint.coe_injective h1
      rcases hv with h2 | ⟨t, ht, h2⟩
      · exact absurd h2 hw0
      · obtain ⟨v', -, h3⟩ := h.sub t ht
        refine Or.inr ⟨t, ht, ?_⟩
        have h2 : value (c.run t) = v := h2
        rw [← h3] at h2 ⊢; rw [← h2]; rfl
  have hcompU : IsComp (halfᶜ ∪ c.trace)ᶜ (pt '' (IGBlueprint.H \ K)) := by rw [hset]; exact N15_3Ret.isComp_fill hK
  have hconn : IsConnected (c.run '' Ico 0 1) := (isConnected_Ico zero_lt_one).image _ (run_c c).continuousOn
  have hdiff : (halfᶜ ∪ c.trace) \ {pole} = (halfᶜ \ {pole}) ∪ c.run '' Ico 0 1 := by
    rw [union_sdiff_distrib]
    congr 1
    rw [h.trace_eq]
    ext u
    refine ⟨fun h1 => h1.1.resolve_left h1.2, fun h1 => ⟨Or.inr h1, ?_⟩⟩
    obtain ⟨t, ht, rfl⟩ := h1
    intro h2
    have := h.sub t ht
    rw [show c.run t = pole from h2] at this
    exact N1_1.pole_not_mem_half this
  obtain ⟨a, ha⟩ := low_conn.nonempty
  obtain ⟨b, hb⟩ := hconn.nonempty
  have hcomp : componentsOf ((halfᶜ ∪ c.trace) \ {pole}) ⊆
      {connectedComponentIn ((halfᶜ ∪ c.trace) \ {pole}) a, connectedComponentIn ((halfᶜ ∪ c.trace) \ {pole}) b} := by
    rw [hdiff]
    rintro _ ⟨u, hu | hu, rfl⟩
    · left
      exact (connectedComponentIn_eq (low_conn.isPreconnected.subset_connectedComponentIn ha subset_union_left hu)).symm
    · right
      exact (connectedComponentIn_eq (hconn.isPreconnected.subset_connectedComponentIn hb subset_union_right hu)).symm
  have hfin := (Set.toFinite {connectedComponentIn ((halfᶜ ∪ c.trace) \ {pole}) a, connectedComponentIn ((halfᶜ ∪ c.trace) \ {pole}) b}).subset hcomp
  have hle := SectorSeparation.accesses_le hcl hcompU (N46_2Fin.disc_ext hF) pole hfin
  have h2 : (accesses (F ∘ T.symm) pole).encard ≤ 2 :=
    hle.trans ((encard_le_encard hcomp).trans ((encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num)))
  rw [← (T.injective.injOn (s := A)).encard_image]
  refine (encard_le_encard ?_).trans h2
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨h3, h4, h5⟩ := hA u hu
  refine ⟨?_, by rw [Function.comp_apply, T.symm_apply_apply, h5]⟩
  have h6 : T u ∈ closure disc := by rw [← T_image_half, ← T.image_closure]; exact mem_image_of_mem T h3
  obtain ⟨w, hw, h7⟩ := SphereRiemann.closure_disc_subset h6
  refine ⟨w, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun h8 => ?_)), h7⟩
  have h9 : T u ∈ T '' half := by rw [T_image_half, ← h7]; exact ⟨w, mem_ball_zero_iff.2 h8, rfl⟩
  obtain ⟨p', hp', h10⟩ := h9
  rw [T.injective h10] at hp'
  exact h4 hp'

theorem line_fin (x y : ℝ) : (linePiece x y).finish = realPt y := by
  obtain ⟨q, hq, hqu⟩ := N43_3Fin.line_eq x y
  rw [hq, N4_3Rep.finish_ofRaw, hqu]
  show realPt (x + 1 * (y - x)) = _
  rw [one_mul, add_sub_cancel]

theorem real_notMem_half (y : ℝ) : realPt y ∉ half := fun h => by
  have : (0:ℝ) < ((y:ℝ):ℂ).im := N59_2Fin.mem_half.1 h
  simp at this

theorem real_closure (y : ℝ) : realPt y ∈ closure half := N59_2Fin.pt_mem_closure (by simp)

/-- **No seam at the pole**, if the chart exists. -/
theorem Off.no_seam {a : Arrival} (h : Off a.stem) (hs : Solv a.stem) (hK : ∃ K, InteractingSLE.IsFilling K (a.stem.halfCut.track 1)) (p : ℝ) :
    ¬ a.atSeam p := by
  rintro ⟨hp, hsf⟩
  have hy : a.stem.halfCut.hydro 1 (a.stem.halfCut.cap 1) a.stem.hydroChart := Classical.epsilon_spec hs
  have hF : Extended a.stem.hydroChart half (pt '' (IGBlueprint.H \ Classical.epsilon fun K => InteractingSLE.IsFilling K (a.stem.halfCut.track 1))) := hy.1
  have hend : ∀ s, a.stem.hydroChart (realPt (a.port s)) = pole := fun s => by
    obtain ⟨q, hq, h1⟩ := (hsf s).1
    have h2 : (linePiece p (a.port s)).trace ⊆ closure half := by
      rw [N62_7Fin.Slit.line_trace]; rintro _ ⟨u, -, rfl⟩; exact real_closure u
    have h3 : (a.bankArc p s).finish = a.stem.hydroChart (linePiece p (a.port s)).finish := finish_map' (hF.2.mono h2)
    rw [line_fin, ← h1, N1_1J.part_finish] at h3
    exact h3.symm.trans h.fin
  have h1 := h.card_le (Classical.epsilon_spec hK) hF (A := {realPt a.corners.1, realPt a.corners.2, pole}) (by
    rintro u (rfl | rfl | rfl)
    · exact ⟨real_closure _, real_notMem_half _, hend .left⟩
    · exact ⟨real_closure _, real_notMem_half _, hend .right⟩
    · exact ⟨N1_1.pole_mem_closure_half, N1_1.pole_not_mem_half, hy.2.1⟩)
  have h2 : ({realPt a.corners.1, realPt a.corners.2, pole} : Set Sph).encard = 3 := by
    refine encard_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h3
      have := Complex.ofReal_injective (OnePoint.coe_injective h3)
      linarith [hp.1, hp.2]
    · exact OnePoint.coe_ne_infty _
    · exact OnePoint.coe_ne_infty _
  rw [h2] at h1
  exact absurd h1 (by norm_num)

/-! ### End pieces of a curve which are fixed before sampling -/

/-- A curve on two points is constant. -/
theorem const_of_two {r : RawCurve} {x y : Sph} (h : range r ⊆ {x, y}) (h1 : r 1 = x) : Curve.ofRaw r = Curve.const x := by
  have h2 : (range r).Subsingleton := by
    have hfin : (range r).Finite := (Set.toFinite _).subset h
    exact not_nontrivial_iff.1 fun hn => (isPreconnected_range r.continuous).infinite_of_nontrivial hn hfin
  have h3 : ∀ u, r u = x := fun u => (h2 ⟨u, rfl⟩ ⟨1, rfl⟩).trans h1
  exact (N1_2.ofFun_eq_ofRaw h3).symm

theorem suffix_poleM {c : Curve} (h : c.finish = pole) : (Curve.const pole).suffixOf c := by
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  show Curve.ofFun (fun s => c.run (1 + (1 - 1) * s)) = Curve.ofFun fun _ => pole
  congr 1; funext s; rw [sub_self, zero_mul, add_zero]; exact h

theorem suffix_sub {A B : Curve} (h : A.suffixOf B) : A.trace ⊆ B.trace ∧ A.finish = B.finish := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨?_, N1_1J.part_finish _ _ _⟩
  rw [N15_1.trace_part B hp.1 hp.2 le_rfl]
  exact image_mono (Icc_subset_Icc_left hp.1)

/-- The curve of an invalid function. -/
def junkRaw : RawCurve := Classical.epsilon fun _ : RawCurve => False

theorem ofFun_or (g : ℝ → Sph) : (∃ r : RawCurve, (∀ u : unitInterval, r u = g u) ∧ Curve.ofFun g = Curve.ofRaw r) ∨ Curve.ofFun g = Curve.ofRaw junkRaw := by
  by_cases h : ∃ r : RawCurve, ∀ u : unitInterval, r u = g u
  · obtain ⟨r, hr⟩ := h
    exact Or.inl ⟨r, hr, N1_2.ofFun_eq_ofRaw hr⟩
  · right
    unfold Curve.ofFun junkRaw
    congr 2
    funext p
    exact propext ⟨fun h1 => h ⟨p, h1⟩, False.elim⟩

/-- **The end pieces.** The map `F` and the point `q` are fixed before the sample. -/
theorem pole_pieces {k θ : ℝ} {b : Steps} {z : ℂ} (hk : flowing k) (hb : b.valid) (hz : z ∈ IGBlueprint.H) (F : SphereMap) (q : ℝ) :
    ∀ᵐ h ∂b.law, (halfPath k θ b z h).finish = pole → ∀ p, p ≠ q → InjOn F (realPt '' uIoo p q) →
      ((linePiece p q).map F).suffixOf (halfPath k θ b z h) → (linePiece p q).map F = Curve.const pole := by
  have hmiss : ∀ y : Sph, ∀ᵐ h ∂b.law, (halfPath k θ b z h).finish = pole → y ∈ (halfPath k θ b z h).trace → y = pole ∨ y = pt z := fun y => by
    by_cases hy : y = pole
    · exact Eventually.of_forall fun _ _ _ => Or.inl hy
    by_cases hyz : y = pt z
    · exact Eventually.of_forall fun _ _ _ => Or.inr hyz
    obtain ⟨w, rfl⟩ : ∃ w : ℂ, pt w = y := by
      induction y using OnePoint.rec with
      | infty => exact absurd rfl hy
      | coe w => exact ⟨w, rfl⟩
    have hne : z ≠ w := fun h => hyz (by rw [h])
    filter_upwards [N43_4Fin.half_ne (θ := θ) hk hb hz hne, N62_2Fin.ae_wlk (θ := θ) hk hb hz] with h h1 ⟨q', h2⟩ hf hm
    rcases (h2.trace _).1 hm with h3 | h3 | ⟨s, hs, h3⟩
    · exact Or.inl (h3.trans (h2.finish.symm.trans hf))
    · exact Or.inr h3
    · exact absurd (OnePoint.coe_injective h3).symm (h1 s hs)
  -- a point of the junk curve
  have hj : ∀ᵐ h ∂b.law, (halfPath k θ b z h).finish = pole → (Curve.ofRaw junkRaw).suffixOf (halfPath k θ b z h) →
      Curve.ofRaw junkRaw = Curve.const pole := by
    by_cases hcase : range junkRaw ⊆ {pole, pt z}
    · refine Eventually.of_forall fun h hf hs => const_of_two hcase ?_
      have h1 := (suffix_sub hs).2
      rw [N4_3Rep.finish_ofRaw, hf] at h1; exact h1
    · obtain ⟨y, hy, hy'⟩ := Set.not_subset.1 hcase
      filter_upwards [hmiss y] with h h1 hf hs
      refine absurd ?_ hy'
      exact h1 hf ((suffix_sub hs).1 (by rw [N19_2.trace_ofRaw]; exact hy))
  filter_upwards [hj, ae_all_iff.2 fun u : ℚ => hmiss (F (realPt u))] with h h1 h2 hf p hp hi hs
  rcases ofFun_or (F ∘ (linePiece p q).run) with ⟨r, hr, e⟩ | e
  · exfalso
    have hmem : ∀ u ∈ uIoo p q, F (realPt u) ∈ (halfPath k θ b z h).trace := fun u hu => by
      refine (suffix_sub hs).1 ?_
      have h3 : realPt u ∈ (linePiece p q).trace := by rw [N62_7Fin.Slit.line_trace]; exact ⟨u, Ioo_subset_Icc_self hu, rfl⟩
      obtain ⟨v, hv, h4⟩ := h3
      show _ ∈ (Curve.ofFun (F ∘ (linePiece p q).run)).trace
      rw [e, N19_2.trace_ofRaw]
      exact ⟨⟨v, hv⟩, by rw [hr]; show F ((linePiece p q).run v) = _; rw [h4]⟩
    have hlt : min p q < max p q := min_lt_max.2 hp
    obtain ⟨u₁, a1, a2⟩ := exists_rat_btwn hlt
    obtain ⟨u₂, b1, b2⟩ := exists_rat_btwn a2
    obtain ⟨u₃, d1, d2⟩ := exists_rat_btwn b2
    have m1 : (u₁ : ℝ) ∈ uIoo p q := ⟨a1, a2⟩
    have m2 : (u₂ : ℝ) ∈ uIoo p q := ⟨a1.trans b1, b2⟩
    have m3 : (u₃ : ℝ) ∈ uIoo p q := ⟨(a1.trans b1).trans d1, d2⟩
    have hinj : ∀ {u v : ℝ}, u ∈ uIoo p q → v ∈ uIoo p q → u < v → F (realPt u) ≠ F (realPt v) := fun hu hv huv h5 =>
      huv.ne (Complex.ofReal_injective (OnePoint.coe_injective (hi ⟨_, hu, rfl⟩ ⟨_, hv, rfl⟩ h5)))
    have c1 := h2 u₁ hf (hmem _ m1)
    have c2 := h2 u₂ hf (hmem _ m2)
    have c3 := h2 u₃ hf (hmem _ m3)
    have n1 := hinj m1 m2 b1
    have n2 := hinj m2 m3 d1
    have n3 := hinj m1 m3 (b1.trans d1)
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases c3 with c3 | c3
    all_goals first
      | exact n1 (c1.trans c2.symm)
      | exact n2 (c2.trans c3.symm)
      | exact n3 (c1.trans c3.symm)
  · have e' : (linePiece p q).map F = Curve.ofRaw junkRaw := e
    rw [e'] at hs ⊢
    exact h1 hf hs

end IGBlueprint.Lib.N62_6Fin
