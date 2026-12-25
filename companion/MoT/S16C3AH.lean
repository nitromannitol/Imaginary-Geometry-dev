import MoT.S16C3AG

/-!
# Piece 16.C3a, part H: the two shores have the same length (one sample, no probability)

The plane is cut along `A` (list `d`, chords `c` of `B`), and along `B` (list `d'`, chords `C'` of `A`, lists `e` of the pieces of all beads). `sum_list`:
the length of the shore `s` of `A` is the sum of the lengths of the pieces which have `A` on the bank `s`. The two inner banks of the second cut match
(`Matches.seam`), so the two shores agree (`shores_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk16
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal Classical

namespace MoT.S16C3A

variable {γ : ℝ} {h : PlaneField} {A B : Curve} {d d' : CutData} {c c' : ℕ → Curve} {s σ : Side} {C' : ℕ → Fin 1 → Curve} {e : Side → CutData}

theorem side_eq {W : Curve} {w w' : Piece} (hc : Good W) (hw : PieceOn W s w) (hw' : PieceOn W σ w') (hU : w.U = w'.U) : s = σ := by
  obtain ⟨q, hq, hs, h1, -⟩ := bank_base hc hw
  obtain ⟨q', hq', hs', h2, -⟩ := bank_base hc hw'
  rw [← hs, ← hs']
  exact (S12G.same_pocket hc hq hq' (S12E1.dom_eq (h1.trans (hU.trans h2.symm)))).1

section Shore

variable (X : Cfg γ h A B d c)
include X

theorem Cfg.time {m : ℕ} (hm : (d.out m).isSome) (s : Side) {r : ℝ} (hr : 0 < r) :
    (d.piece m).u s r ∈ Ioo ((d.piece m).a s) ((d.piece m).b s) := (piece_run X.slit hm s hr).2.1

theorem Cfg.time_unique {m m' : ℕ} (hm : (d.out m).isSome) (hm' : (d.out m').isSome) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (e : (d.piece m).u s r = (d.piece m').u s r') : m = m' ∧ r = r' := by
  have h1 := X.time hm s hr
  have h2 := X.time hm' s hr'
  rw [← e] at h2
  have h3 : m = m' := by
    rcases lt_trichotomy (lab d.out m) (lab d.out m') with h | h | h
    · exact absurd (X.geo.apart m m' hm hm' h s) (not_le.2 (h2.1.trans h1.2))
    · exact X.geo.labels m m' hm hm' h
    · exact absurd (X.geo.apart m' m hm' hm h s) (not_le.2 (h1.1.trans h2.2))
  subst h3
  exact ⟨rfl, ((X.bead hm).2 s).2.2.2.2.2.1.injOn hr hr' e⟩

end Shore

theorem shore_apply (hc : ∀ m, (d.out m).isSome → ContinuousOn ((d.piece m).u s) (Ioi 0)) {E : Set ℝ} (hE : MeasurableSet E) :
    shoreLen γ d s E = ∑' m, if (d.out m).isSome then bankLen γ (fieldAt d.out m) s ((d.piece m).u s ⁻¹' E ∩ Ioi 0) else 0 := by
  rw [shoreLen, Measure.sum_apply _ hE]
  refine tsum_congr fun m => ?_
  by_cases hm : (d.out m).isSome
  · rw [ite_eq_left hm, ite_eq_left hm]
    have h2 : bankLen γ (fieldAt d.out m) s = (bankLen γ (fieldAt d.out m) s).restrict (Ioi 0) := by
      rw [bankLen, Measure.restrict_restrict measurableSet_Ioi, inter_self]
    have h1 : AEMeasurable ((d.piece m).u s) (bankLen γ (fieldAt d.out m) s) := by rw [h2]; exact (hc m hm).aemeasurable measurableSet_Ioi
    rw [Measure.map_apply_of_aemeasurable h1 hE]
    conv_lhs => rw [h2]
    exact Measure.restrict_apply' measurableSet_Ioi
  · rw [ite_eq_right hm, ite_eq_right hm]; rfl

theorem Cfg.uc (X : Cfg γ h A B d c) (s : Side) (m : ℕ) (hm : (d.out m).isSome) : ContinuousOn ((d.piece m).u s) (Ioi 0) :=
  ((X.bead hm).2 s).2.2.2.2.1

/-- An entry of a list of the second cut. -/
theorem entry (he : IsCut γ (attach (d'.out, C')) e) {j : ℕ} (hj : ((e σ).out j).isSome) :
    (d'.out ((e σ).idx j)).isSome ∧ PieceOn (C' ((e σ).idx j) 0) σ ((e σ).piece j) ∧
      fieldAt (e σ).out j = chg γ hWin (localCoord ((e σ).piece j).F) (fieldAt d'.out ((e σ).idx j)) := by
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hj
  obtain ⟨l, k, u, hr, hp, e1⟩ := (he σ).1 j l' g hg
  obtain ⟨⟨l₁, k₁⟩, h1⟩ : ∃ x, d'.out ((e σ).idx j) = some x := by
    by_contra! hn
    have : d'.out ((e σ).idx j) = none := Option.eq_none_iff_forall_ne_some.2 hn
    simp [attach, this] at hr
  simp only [attach, h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨-, rfl, rfl⟩ := hr
  refine ⟨by rw [h1]; rfl, ?_, by rw [S16C3B.fieldAt_eq hg, e1, S16C3B.fieldAt_eq h1]⟩
  have : (fun _ : Fin 1 => C' ((e σ).idx j) 0) = C' ((e σ).idx j) := funext fun i => by rw [Subsingleton.elim i 0]
  show IsPiece half (walls (sideOf σ) fun _ : Fin 1 => C' ((e σ).idx j) 0) _
  rw [this]; exact hp

theorem lab_attach (i : ℕ) : lab (attach (d'.out, C')) i = lab d'.out i := by
  simp only [lab, attach, Option.map_map]
  cases d'.out i <;> rfl

/-- **The length of a shore is the sum of the lengths of the pieces of the second cut along it.** -/
theorem sum_list (X : Cfg γ h A B d c) (Y : Cfg γ h B A d' fun m => C' m 0) (hR : ∀ m, (d.out m).isSome → Rd γ (fieldAt d.out m))
    (hcon : ∀ m, (d.out m).isSome → qLen γ (fieldAt d.out m) (c m).realTrace = 0)
    (he : IsCut γ (attach (d'.out, C')) e) (hdiff : ∀ σ m l' g, (e σ).out m = some (l', g) → ∀ t, diffuseSupport (Ioi 0) (bankLen γ g t))
    (hcomp : ∀ i l g b, attach (d'.out, C') i = some (l, g, b) → ∀ U, IsComp (half \ (b 0).trace) U →
      ∃ z : Side × ℕ, ((e z.1).out z.2).isSome ∧ (e z.1).idx z.2 = i ∧ ((e z.1).piece z.2).U = U)
    {θ : ℕ → ℝ → ℝ} (hθ : ∀ m, (d'.out m).isSome → Tm (d'.piece m).F (C' m 0) A (θ m)) (s : Side) {E : Set ℝ} (hE : MeasurableSet E) :
    (∑' j, if ((e s.opp).out j).isSome then
      bankLen γ (fieldAt (e s.opp).out j) s ((θ ((e s.opp).idx j) ∘ ((e s.opp).piece j).u s) ⁻¹' E ∩ Ioi 0) else 0) = shoreLen γ d s E := by
  have hr := fun j : {j // ((e s.opp).out j).isSome} =>
    have h1 := entry he j.2
    X.read Y hR h1.1 h1.2.1 (hθ _ h1.1) h1.2.2 ⟨s, by
      obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 j.2
      rw [S16C3B.fieldAt_eq hg]; exact hdiff _ _ _ _ hg s⟩
  choose M w hM hw hU _hc _hi r1 r2 hlen using hr
  let J : {j // ((e s.opp).out j).isSome} → Set ℝ := fun j =>
    Ioo (θ ((e s.opp).idx j) (((e s.opp).piece j).a s)) (θ ((e s.opp).idx j) (((e s.opp).piece j).b s))
  have hJm : ∀ j, MeasurableSet (J j) := fun j => measurableSet_Ioo
  -- one piece
  have one : ∀ j : {j // ((e s.opp).out j).isSome}, bankLen γ (fieldAt (e s.opp).out j) s ((θ ((e s.opp).idx j) ∘ ((e s.opp).piece j).u s) ⁻¹' E ∩ Ioi 0) = shoreLen γ d s (E ∩ J j) := by
    intro j
    rw [hlen j E hE, shore_apply (X.uc s) (hE.inter (hJm j)), tsum_eq_single (M j), ite_eq_left (hM j)]
    intro m hm
    by_cases hms : (d.out m).isSome
    · rw [ite_eq_left hms]
      refine measure_mono_null (t := ∅) (fun r hr => ?_) measure_empty
      obtain ⟨r', hr', e1, -⟩ := r1 j _ hr.1.2
      exact hm (X.time_unique hms (hM j) hr.2 hr' e1.symm).1
    · rw [ite_eq_right hms]
  -- the domains determine the entry
  have inj : ∀ j j', M j = M j' → (w j).U = (w j').U → j = j' := by
    intro j j' h1 h2
    have o1 := entry he j.2
    have o2 := entry he j'.2
    have h3 : (d'.piece ((e s.opp).idx j)).F '' ((e s.opp).piece j).U = (d'.piece ((e s.opp).idx j')).F '' ((e s.opp).piece j').U := by
      rw [← hU j, ← hU j', h1, h2]
    have b1 := ((Y.bead o1.1).2 .left).1.1.1.2.2.1
    have b2 := ((Y.bead o2.1).2 .left).1.1.1.2.2.1
    have s1 := piece_half o1.2.1
    have s2 := piece_half o2.2.1
    obtain ⟨z, hz⟩ := (o1.2.1.2 .left).1.1.1.2.1.2.nonempty
    have h4 := mem_image_of_mem (d'.piece ((e s.opp).idx j)).F hz
    have h5 := h4
    rw [h3] at h5
    obtain ⟨z', hz', e1⟩ := h5
    have hi : (e s.opp).idx j = (e s.opp).idx j' := Y.bead_unique o1.1 o2.1 (b1.mapsTo (s1 hz)) (e1 ▸ b2.mapsTo (s2 hz'))
    rw [← hi] at h3
    exact Subtype.ext ((he s.opp).2.1 j j' j.2 j'.2 hi ((b1.injOn.image_eq_image_iff s1 (piece_half (s := s.opp) o2.2.1)).1 h3))
  have disj : Pairwise fun j j' => Disjoint (E ∩ J j) (E ∩ J j') := fun j j' hne => disjoint_left.2 fun t ht ht' => hne (by
    obtain ⟨r, hr, e1, b1⟩ := r1 j t ht.2
    obtain ⟨r', hr', e2, b2⟩ := r1 j' t ht'.2
    obtain ⟨h1, rfl⟩ := X.time_unique (hM j) (hM j') hr hr' (e1.trans e2.symm)
    have hw' := hw j'
    rw [← h1] at hw'
    exact inj j j' h1 (shared (X.good _ (hM j)) (hw j) hw' b1 b2))
  -- almost every time is in one of the intervals
  have cover : shoreLen γ d s (⋃ j, J j)ᶜ = 0 := by
    rw [shore_apply (X.uc s) (MeasurableSet.iUnion hJm).compl]
    refine ENNReal.tsum_eq_zero.2 fun m => ?_
    by_cases hm : (d.out m).isSome
    swap; · rw [ite_eq_right hm]
    rw [ite_eq_left hm]
    have hsub : (d.piece m).u s ⁻¹' (⋃ j, J j)ᶜ ∩ Ioi 0 ⊆ {r | 0 < r ∧ realPt (s.sign * r) ∈ (c m).trace} := by
      rintro r ⟨hr, hr0⟩
      refine ⟨hr0, by_contra fun hn => hr ?_⟩
      obtain ⟨v, hv, hvb⟩ := ray_cover (X.good m hm) hr0 hn
      obtain ⟨m', v', hm', hv', e1⟩ := X.back Y hm hv
      obtain ⟨⟨l, k⟩, h1⟩ := Option.isSome_iff_exists.1 hm'
      have h2 : attach (d'.out, C') m' = some (l, k, C' m') := by simp [attach, h1]
      have h3 := hv'.1
      rw [S12E1.half_walls] at h3
      obtain ⟨⟨σ, j⟩, h4, rfl, h6⟩ := hcomp m' l k _ h2 _ h3
      have o1 := entry he h4
      obtain rfl : σ = s.opp := side_eq (Y.good _ hm') o1.2.1 hv' h6
      let j' : {j // ((e s.opp).out j).isSome} := ⟨j, h4⟩
      have h7 : (d.piece (M j')).F '' (w j').U = (d.piece m).F '' v.U := by rw [hU j', ← e1]; exact congrArg _ h6
      have b1 := ((X.bead (hM j')).2 .left).1.1.1.2.2.1
      have b2 := ((X.bead hm).2 .left).1.1.1.2.2.1
      obtain ⟨z, hz⟩ := (hv.2 .left).1.1.1.2.1.2.nonempty
      have h8 := mem_image_of_mem (d.piece m).F hz
      rw [← h7] at h8
      obtain ⟨z', hz', e2⟩ := h8
      have hmm : M j' = m := X.bead_unique (hM j') hm (b1.mapsTo (piece_half (hw j') hz')) (e2 ▸ b2.mapsTo (piece_half hv hz))
      have hw2 := hw j'
      have r2' := r2 j' r hr0
      rw [hmm] at h7 hw2 r2'
      have h9 := (b2.injOn.image_eq_image_iff (piece_half hw2) (piece_half hv)).1 h7
      exact mem_iUnion.2 ⟨j', r2' (same_bank (X.good m hm) hv hw2 h9.symm hvb)⟩
    refine measure_mono_null hsub ?_
    have hB : ((c m).realTrace ∩ s.ray) = (fun x => s.sign * x) '' {r | 0 < r ∧ realPt (s.sign * r) ∈ (c m).trace} := by
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        have e1 : s.sign * (s.sign * x) = x := by rw [← mul_assoc, S16C3B.sign_sq, one_mul]
        exact ⟨s.sign * x, ⟨hx', by rw [e1]; exact hx⟩, e1⟩
      · rintro ⟨r, ⟨hr, hr'⟩, rfl⟩; exact ⟨hr', mem_ray s hr⟩
    have hcl : IsClosed (c m).trace := Lib.N9_8.isClosed_trace _
    have hm1 : MeasurableSet {r | 0 < r ∧ realPt (s.sign * r) ∈ (c m).trace} :=
      measurableSet_Ioi.inter (hcl.preimage (Lib.N14_1.isEmbedding_realPt.continuous.comp (continuous_const_mul _))).measurableSet
    rw [S13O.bankLen_apply γ _ s (fun r hr => hr.1) hm1, ← hB]
    exact measure_mono_null inter_subset_left (hcon m hm)
  calc _ = ∑' j : {j // ((e s.opp).out j).isSome}, shoreLen γ d s (E ∩ J j) := by
        rw [← tsum_subtype_eq_of_support_subset (s := {j | ((e s.opp).out j).isSome}) (fun j hj => by by_contra hn; exact hj (ite_eq_right hn))]
        refine tsum_congr fun j => ?_
        rw [ite_eq_left (show ((e s.opp).out j).isSome from j.2)]
        exact one j
    _ = shoreLen γ d s (E ∩ ⋃ j, J j) := by
        rw [inter_iUnion, measure_iUnion disj fun j => hE.inter (hJm j)]
    _ = _ := measure_inter_conull cover

/-- Entries of one list with equal labels are one. -/
theorem list_labels (Y : Cfg γ h B A d' fun m => C' m 0) (he : IsCut γ (attach (d'.out, C')) e) (σ : Side) :
    ∀ j j', ((e σ).out j).isSome → ((e σ).out j').isSome → lab (e σ).out j = lab (e σ).out j' → j = j' := by
  intro j j' hj hj' hl
  obtain ⟨o1, p1, -⟩ := entry he hj
  obtain ⟨o2, p2, -⟩ := entry he hj'
  have k1 := (not_congr ((he σ).2.2.2 j j' hj hj')).1 hl.not_lt
  have k2 := (not_congr ((he σ).2.2.2 j' j hj' hj)).1 hl.not_gt
  simp only [lab_attach] at k1 k2
  push Not at k1 k2
  have hi : (e σ).idx j = (e σ).idx j' := Y.geo.labels _ _ o1 o2 (le_antisymm k2.1 k1.1)
  have ha : ((e σ).piece j).a .left = ((e σ).piece j').a .left := le_antisymm (k2.2 hi.symm) (k1.2 hi)
  rw [← hi] at p2
  have hc := Y.good _ o1
  refine (he σ).2.1 j j' hj hj' hi ?_
  have g1 := (p1.2 σ).2
  have g2 := (p2.2 σ).2
  -- the opening times on the ray agree
  have hσ : ((e σ).piece j).a σ = ((e σ).piece j').a σ := by
    by_cases h1 : σ = .left
    · rw [h1] at ha ⊢; exact ha
    · have h2 : σ.opp = .left := by cases σ <;> simp_all [Side.opp]
      have i1 := (p1.2 σ).1.2.1
      have i2 := (p2.2 σ).1.2.1
      have i3 := (p1.2 σ.opp).1.2.1
      have i4 := (p2.2 σ.opp).1.2.1
      rw [S12E1.wall_out] at i1 i2
      rw [h2] at i3 i4
      refine S13C0.ray_simple σ ⟨g1.1, g1.2.1.le.trans g1.2.2.1⟩ ⟨g2.1, g2.2.1.le.trans g2.2.2.1⟩ ?_
      rw [← i1, ← i2, i3, i4, ha]
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 (lt_min g1.2.1 (hσ ▸ g2.2.1))
  obtain ⟨y, hy, e1⟩ : t ∈ ((e σ).piece j).u σ '' Ioi 0 := g1.2.2.2.2.2.1 ▸ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  obtain ⟨y', hy', e2⟩ : t ∈ ((e σ).piece j').u σ '' Ioi 0 := g2.2.2.2.2.2.1 ▸ ⟨hσ ▸ ht.1, ht.2.trans_le (min_le_right _ _)⟩
  refine shared hc p1 p2 (z := (rayCurve σ).run t) (mem_bank.2 ⟨y, hy, ?_⟩) (mem_bank.2 ⟨y', hy', ?_⟩)
  · rw [(bank_run p1 hy).1, e1]
  · rw [(bank_run p2 hy').1, e2]

/-- **The two shores of `A` have the same length.** -/
theorem shores_eq (X : Cfg γ h A B d c) (Y : Cfg γ h B A d' fun m => C' m 0) (hR : ∀ m, (d.out m).isSome → Rd γ (fieldAt d.out m))
    (hcon : ∀ m, (d.out m).isSome → qLen γ (fieldAt d.out m) (c m).realTrace = 0) (htop : ∀ s, shoreLen γ d s univ = ⊤)
    (he : IsCut γ (attach (d'.out, C')) e) (hM : Matches γ (attach (d'.out, C')) e)
    (hcomp : ∀ i l g b, attach (d'.out, C') i = some (l, g, b) → ∀ U, IsComp (half \ (b 0).trace) U →
      ∃ z : Side × ℕ, ((e z.1).out z.2).isSome ∧ (e z.1).idx z.2 = i ∧ ((e z.1).piece z.2).U = U) :
    shoreLen γ d .left = shoreLen γ d .right := by
  have hex : ∀ m, ∃ θ, (d'.out m).isSome → Tm (d'.piece m).F (C' m 0) A θ := fun m => by
    by_cases hm : (d'.out m).isSome
    · obtain ⟨θ, T⟩ := Y.chord hm; exact ⟨θ, fun _ => T⟩
    · exact ⟨id, fun h => absurd h hm⟩
  choose θ hθ using hex
  have S := fun s {E} hE => sum_list X Y hR hcon he hM.diffuse hcomp hθ s (E := E) hE
  have cont : ∀ s j, ((e s.opp).out j).isSome → ContinuousOn (θ ((e s.opp).idx j) ∘ ((e s.opp).piece j).u s) (Ioi 0) := fun s j hj => by
    obtain ⟨o1, p1, -⟩ := entry he hj
    have T := hθ _ o1
    obtain ⟨l0, -, l2, uc, -, ui, -⟩ := (p1.2 s).2
    exact T.cont.comp uc fun x hx => by
      have : ((e s.opp).piece j).u s x ∈ Ioo _ _ := ui ▸ mem_image_of_mem _ hx
      exact ⟨l0.trans this.1.le, this.2.le.trans l2⟩
  have line : ∀ s, S13M.FinPos γ (e s.opp).out s → Line γ (e s.opp).out s := fun s hf => by
    refine ⟨fun m l g hg => hM.diffuse _ m l g hg s, hf, list_labels Y he s.opp, ?_⟩
    rw [← htop s, ← S s MeasurableSet.univ]
    refine tsum_congr fun j => ?_
    rw [preimage_univ, univ_inter, bankTotal, bankLen, Measure.restrict_apply_self, Measure.restrict_apply_univ]
  have L1 : Line γ (e .left).out .right := line .right hM.seam.1
  have L2 : Line γ (e .right).out .left := line .left hM.seam.2.1
  ext E hE
  rw [← S .left hE, ← S .right hE]
  refine (L1.seam_times L2 (cont .right) (cont .left) (fun m m' x y hm hm' hx hy hp => ?_) hE).symm
  obtain ⟨h1, h2⟩ := (hM.seam.2.2 m m' x y hm hm' hx hy).2 hp
  show θ ((e .left).idx m) (((e .left).piece m).u .right x) = θ ((e .right).idx m') (((e .right).piece m').u .left y)
  rw [h1, h2]

end MoT.S16C3A
