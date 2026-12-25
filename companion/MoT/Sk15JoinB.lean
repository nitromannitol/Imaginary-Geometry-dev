import MoT.Sk15JoinG
import MoT.AncItemsDef
import MoT.Sk13Def

/-!
# Section 15, the join, part B: the sampled beads with the sampled interface are a realization of the length quotient

Deterministic: from the clock of 15.B2, 12.G and `pieces_unique`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk15

open MoT.Anc

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData}

/-- The entry of an output list: its bead and its piece. -/
theorem out_bead (hd : IsCut γ r d) {s : Side} {m : ℕ} (hm : ((d s).out m).isSome) :
    ∃ l h c, r ((d s).idx m) = some (l, h, c) ∧ IsPiece half (walls (sideOf s) c) ((d s).piece m) := by
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h, c, hr, hp, -⟩ := (hd s).1 m l' g hg
  exact ⟨l, h, c, hr, hp⟩

theorem curveAt_eq {i : ℕ} {l : ℝ} {h : HField} {c : Fin 1 → Curve} (hi : r i = some (l, h, c)) : Sk13.curveAt r i 0 = c 0 := by
  simp [Sk13.curveAt, hi]

/-- **15.B2, the realization**: the interface, run in the length clock `ℓ`, with the charts of the pieces, is a realization of the length
quotient of the two sides. -/
theorem sample {k : ℝ} {ws : Side → ℝ} (hd : IsCut γ r d) (hr : S13C0.Labelled r)
    (hg : ∀ i l h c, r i = some (l, h, c) → S12G.ChordGeom k ws (c 0)) {ℓ : ℕ → ℝ → ℝ≥0∞} (hℓ : InterfaceClock γ r d ℓ)
    (ho : ∀ i j, (r i).isSome → (r j).isSome → lab r i < lab r j → ℓ i 1 ≤ ℓ j 0) :
    ∃ p₀ : ℕ → ℝ≥0∞ → Sph,
      LenRealization γ (fun s => (d s).out) {i | (r i).isSome} (fun i => ℓ i 0) (fun i => ℓ i 1) (fun s => (d s).idx) p₀
        (fun s m => ((d s).piece m).F) ∧
      ∀ i l h c, r i = some (l, h, c) → ∀ u ∈ unitInterval, p₀ i (ℓ i u) = (c 0).run u := by
  have hgi : ∀ i, ∃ g : ℝ≥0∞ → ℝ, (r i).isSome → ContinuousOn g (Icc (ℓ i 0) (ℓ i 1)) ∧
      MapsTo g (Icc (ℓ i 0) (ℓ i 1)) unitInterval ∧ (∀ u ∈ unitInterval, g (ℓ i u) = u) := fun i => by
    by_cases hi : (r i).isSome
    · obtain ⟨g, g1, g2, g3, -⟩ := clock_inv (hℓ.1 i hi).1 (hℓ.1 i hi).2
      exact ⟨g, fun _ => ⟨g1, g2, g3⟩⟩
    · exact ⟨fun _ => 0, fun h => (hi h).elim⟩
  choose g hgg using hgi
  have some_of : ∀ i, (r i).isSome → ∃ l h c, r i = some (l, h, c) := fun i hi => by
    obtain ⟨⟨l, h, c⟩, e⟩ := Option.isSome_iff_exists.1 hi
    exact ⟨l, h, c, e⟩
  have isSome_idx : ∀ s m, ((d s).out m).isSome → (r ((d s).idx m)).isSome := fun s m hm => by
    obtain ⟨l, h, c, e, -⟩ := out_bead hd hm
    rw [e]; rfl
  have him : ∀ i, (r i).isSome → (fun y => (Sk13.curveAt r i 0).run (g i y)) '' Icc (ℓ i 0) (ℓ i 1) = (Sk13.curveAt r i 0).trace := fun i hi => by
    obtain ⟨-, g2, g3⟩ := hgg i hi
    rw [show (fun y => (Sk13.curveAt r i 0).run (g i y)) = (Sk13.curveAt r i 0).run ∘ g i from rfl, image_comp,
      clock_image (hℓ.1 i hi).1 g2 g3]
    rfl
  have hch : ∀ i, (r i).isSome → halfChord (Sk13.curveAt r i 0) := fun i hi => by
    obtain ⟨l, h, c, e⟩ := some_of i hi
    rw [curveAt_eq e]; exact (hg i l h c e).chord
  refine ⟨fun i y => (Sk13.curveAt r i 0).run (g i y), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun i hi => (hℓ.1 i hi).1 unitInterval.zero_mem unitInterval.one_mem zero_lt_one
  · intro i hi j hj hij
    have h1 : lab r i ≠ lab r j := fun h => hij (hr i j hi hj h)
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    rcases h1.lt_or_gt with h | h
    · exact lt_irrefl _ ((hy.2.trans_le (ho i j hi hj h)).trans hy'.1)
    · exact lt_irrefl _ ((hy'.2.trans_le (ho j i hj hi h)).trans hy.1)
  · exact fun s m hm => isSome_idx s m hm
  · intro i hi
    obtain ⟨l, h, c, e⟩ := some_of i hi
    obtain ⟨U, hU⟩ := exists_comp (hg i l h c e)
    obtain ⟨⟨s, m⟩, ⟨h1, h2, -⟩, -⟩ := pieces_unique hd e (hg i l h c e) hU
    exact ⟨s, m, h1, h2⟩
  · intro s m x hm hx
    have ht := piece_time (hd s) hm s.opp hx
    have ht' : ((d s).piece m).u s.opp x ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
    have h1 := (hℓ.1 _ (isSome_idx s m hm)).1
    rw [← hℓ.2 s m x hm hx]
    exact ⟨h1 unitInterval.zero_mem ht' ht.1, h1 ht' unitInterval.one_mem ht.2⟩
  · intro i hi
    exact (Lib.N1_2.continuousOn_run _).comp (hgg i hi).1 (hgg i hi).2.1
  · intro i hi
    show (Sk13.curveAt r i 0).run (g i (ℓ i 0)) = _
    rw [(hgg i hi).2.2 0 unitInterval.zero_mem]; exact (hch i hi).1
  · intro i hi
    show (Sk13.curveAt r i 0).run (g i (ℓ i 1)) = _
    rw [(hgg i hi).2.2 1 unitInterval.one_mem]; exact (hch i hi).2.1
  · intro i hi y hy
    exact (hch i hi).2.2 (mem_image_of_mem _ ((hgg i hi).2.1 hy))
  · intro s m hm
    obtain ⟨l, h, c, e, hp⟩ := out_bead hd hm
    have h1 := piece_geom hp
    refine ⟨_, ?_, h1.2.1⟩
    show IsComp (half \ (fun y => (Sk13.curveAt r ((d s).idx m) 0).run (g ((d s).idx m) y)) '' _) _
    rw [him _ (isSome_idx s m hm), curveAt_eq e]
    exact h1.1
  · intro s m s' m' hm hm' ht hG
    obtain ⟨l, h, c, e, hp⟩ := out_bead hd hm
    obtain ⟨l', h', c', e', hp'⟩ := out_bead hd hm'
    have h1 := piece_geom hp
    have h2 := piece_geom hp'
    have := (pieces_unique hd e (hg _ l h c e) h1.1).unique (y₁ := (s, m)) (y₂ := (s', m')) ⟨hm, rfl, rfl⟩
      ⟨hm', ht.symm, by rw [← h2.2.2.2.1, ← h1.2.2.2.1]; exact hG.symm⟩
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · intro i hi
    refine ⟨Ioo (ℓ i 0) (ℓ i 1), Subset.rfl, subset_closure, fun s m x hm hi' hx _ => ?_⟩
    obtain ⟨l, h, c, e, hp⟩ := out_bead hd hm
    have h1 := piece_geom hp
    have ht := piece_time (hd s) hm s.opp hx
    subst hi'
    show Tendsto _ _ (𝓝 ((Sk13.curveAt r ((d s).idx m) 0).run (g ((d s).idx m) (bankPos γ (d s).out s.opp m x))))
    rw [← hℓ.2 s m x hm hx, (hgg _ hi).2.2 _ ⟨ht.1.le, ht.2.le⟩, curveAt_eq e, ← h1.2.2.2.2.1 x hx]
    exact (h1.2.2.1 _ (Lib.N9_8.realPt_mem_closure_half _)).mono_left (nhdsWithin_mono _ subset_closure)
  · intro s m x hm hx
    obtain ⟨l, h, c, e, hp⟩ := out_bead hd hm
    have h1 := piece_geom hp
    exact ⟨_, h1.2.2.2.2.2 x hx,
      (h1.2.2.1 _ (Lib.N9_8.realPt_mem_closure_half _)).mono_left (nhdsWithin_mono _ subset_closure)⟩
  · intro i l h c e u hu
    show (Sk13.curveAt r i 0).run (g i (ℓ i u)) = _
    rw [(hgg i (by rw [e]; rfl)).2.2 u hu, curveAt_eq e]

end MoT.Sk15
