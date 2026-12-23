import IGBlueprint.Lib.N34_5FinPrjGeo
import IGBlueprint.Lib.N34_5FinLifFrm
import IGBlueprint.Lib.N34_5FinLifArm
import IGBlueprint.Lib.N32_3FinPa

/-!
# Node 36.2, step `FieldStep`: the contour from one disk and the order of the points off the disk

`Blk c z D`: `D` is a disk of the future of `z` which the contour visits in one block. `cut`: a seed off `D` is visited before or after the
whole block. `miss`: the rays from such a seed do not meet `D`. `order_in`: the block determines the order of the visits in `D`.
`det`: the past at `z`, the block and the order of the seeds off `D`, and of these seeds and one point of `D`, determine the contour.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N36_2Fin.Fie

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N32_3Fin IGBlueprint.Lib.N34_5Fin

local notation "I" => unitInterval

/-- The disk of `l` at `z` is a component of the open future, and it is visited in one block. -/
structure Blk (c : Contour) (z : ℂ) (l : Lens) : Prop where
  comp : IsComp (points (c.openSide z .right)) (points (l.window z))
  ord : l.orderedBlock z (c.side z .right)

theorem blk_of {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} (G : Geo k q L R c) {i : ℕ} {l : Lens}
    (hl : l.atWalls k (wls (L i) (R i)) .right) : Blk c (q i) l :=
  ⟨G.prj_comp i hl, (mark_block G hl).2.2⟩

variable {k : ℝ} {e e' e₁ e₁' : ℂ → PlaneRay} {S : Set ℂ} {c c₁ : Contour} {z v w u : ℂ} {l : Lens}

/-- The right side is visited after `z` only. -/
theorem after (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c c.through) (hz : z ∈ S) {t : ℝ}
    (h : c.η t ∈ points (c.openSide z .right)) : c.through z < t := by
  obtain ⟨d, hd⟩ := W.alt z hz
  rw [(sideStep k e e' S W hD c _ F z hz d hd).2.1] at h
  by_contra hn
  have h1 : c.η t ∈ closure (Lf e e' d z) := past_eq W (dense_dy.mono hD) F hz hd ▸ mem_image_of_mem _ (not_lt.1 hn)
  exact ((disj_sides W hz hd).closure_left (open_rt W hz d)).le_bot ⟨h1, h⟩

theorem right_of (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c c.through) (hz : z ∈ S) (hv : v ∈ S)
    (h : c.through z < c.through v) : v ∈ points (c.openSide z .right) := by
  obtain ⟨d, hd⟩ := W.alt z hz
  rw [(sideStep k e e' S W hD c _ F z hz d hd).2.1]
  exact rt_of_lt W hv hz hd ((F.thru.lt z hz v hv).2 h)

/-- **A seed off the disk is visited before or after the block.** -/
theorem cut (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c c.through) (hz : z ∈ S) (B : Blk c z l)
    (hv : v ∈ S) (hvD : v ∉ points (l.window z)) :
    (∀ t, c.η t ∈ points (l.window z) → c.through v < t) ∨ ∀ t, c.η t ∈ points (l.window z) → t < c.through v := by
  obtain ⟨x, hx, hC⟩ := B.comp
  have hsub : points (l.window z) ⊆ points (c.openSide z .right) := hC ▸ connectedComponentIn_subset _ _
  rcases le_or_gt (c.through v) (c.through z) with h | h
  · exact Or.inl fun t ht => h.trans_lt (after W hD F hz (hsub ht))
  by_contra hn
  rw [not_or] at hn
  push Not at hn
  obtain ⟨⟨t₁, h1, h1'⟩, t₂, h2, h2'⟩ := hn
  obtain ⟨θ, -, hθm, -, hθv, -, -⟩ := arm_clock F.area z
  have m : ∀ {t}, c.η t ∈ points (l.window z) → t ∈ Ici (c.through z) := fun ht => (after W hD F hz (hsub ht)).le
  have hit : ∀ {t}, c.η t ∈ points (l.window z) → θ t ∈ l.hits z (c.side z .right) := fun {t} ht =>
    ⟨Ico_subset_Icc_self (hθv t (m ht)).1, by rw [(hθv t (m ht)).2]; exact mem_image_of_mem pt ht⟩
  have hcl : θ (c.through v) ∈ closure (l.hits z (c.side z .right)) := by
    rw [B.ord.2.1]
    exact ⟨(csInf_le ⟨0, fun s hs => hs.1.1⟩ (hit h1)).trans (hθm.monotoneOn (m h1) h.le h1'),
      (hθm.monotoneOn h.le (m h2) h2').trans (le_csSup ⟨1, fun s hs => hs.1.2⟩ (hit h2))⟩
  have h3 : pt v ∈ closure (onSphere (l.window z)) := by
    have h4 := (N1_2.continuousOn_run (c.side z .right)).continuousWithinAt (Ico_subset_Icc_self (hθv _ h.le).1)
    have h5 := (h4.mono (fun s hs => hs.1 : l.hits z (c.side z .right) ⊆ I)).mem_closure_image hcl
    rw [(hθv _ h.le).2, F.thru.val v hv] at h5
    exact closure_mono (image_subset_iff.2 fun s hs => hs.2) h5
  have h4 : v ∈ closure (points (l.window z)) := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]; exact h3
  have h5 := right_of W hD F hz hv h
  apply hvD
  have h6 : IsPreconnected (insert v (points (l.window z))) :=
    (hC ▸ isPreconnected_connectedComponentIn : IsPreconnected (points (l.window z))).subset_closure (subset_insert _ _)
      (insert_subset h4 subset_closure)
  have hxD : x ∈ points (l.window z) := hC ▸ mem_connectedComponentIn hx
  rw [hC]
  exact h6.subset_connectedComponentIn (mem_insert_of_mem _ hxD) (insert_subset h5 hsub) (mem_insert _ _)

/-- **The rays from a seed off the disk do not meet the disk.** -/
theorem miss (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c c.through) (hz : z ∈ S) (B : Blk c z l)
    (hv : v ∈ S) (hvD : v ∉ points (l.window z)) :
    Disjoint (tr (pth e v) v ∪ tr (pth e' v) v) (points (l.window z)) := by
  obtain ⟨d, hd⟩ := W.alt v hv
  refine disjoint_left.2 fun p hp hpD => ?_
  have h1 := tr_closure W hv hd hp
  rw [← past_eq W (dense_dy.mono hD) F hv hd, ← future_eq W (dense_dy.mono hD) F hv hd] at h1
  obtain ⟨⟨t₁, h1, rfl⟩, t₂, h2, h3⟩ := h1
  rcases cut W hD F hz B hv hvD with h | h
  · exact (h t₁ hpD).not_ge h1
  · exact (h t₂ (h3 ▸ hpD)).not_ge h2

/-- **Equal parts of two curves without intervals of constancy** differ by an increasing change of the clock. -/
theorem part_clock {A A₁ : Curve} {x y x₁ y₁ : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) (hx₁ : 0 ≤ x₁) (hxy₁ : x₁ < y₁)
    (hy₁ : y₁ ≤ 1) (hA : ∀ s ∈ I, ∀ t ∈ I, s < t → ∃ r ∈ Icc s t, A.run r ≠ A.run s)
    (hA₁ : ∀ s ∈ I, ∀ t ∈ I, s < t → ∃ r ∈ Icc s t, A₁.run r ≠ A₁.run s) (h : A.part x y = A₁.part x₁ y₁) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc x y) ∧ ∀ s ∈ Icc x y, φ s ∈ Icc x₁ y₁ ∧ A₁.run (φ s) = A.run s := by
  have key : ∀ {A : Curve} {x y : ℝ}, 0 ≤ x → x < y → y ≤ 1 → (∀ s ∈ I, ∀ t ∈ I, s < t → ∃ r ∈ Icc s t, A.run r ≠ A.run s) →
      ∃ E : I ≃ₜ I, StrictMono E ∧ StrictMono E.symm ∧ ∀ t : I, (A.part x y).run (E t) = A.run (x + (y-x)*(t:ℝ)) := by
    intro A x y hx hxy hy hA
    have hd : 0 < y - x := sub_pos.2 hxy
    have hm : ∀ t : I, x + (y - x) * (t : ℝ) ∈ I := fun t => ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
    let p : RawCurve := ⟨fun t => A.run (x + (y - x) * (t : ℝ)),
      (N1_2.continuousOn_run A).comp_continuous (by fun_prop) hm⟩
    have e2 : A.part x y = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun t => rfl
    obtain ⟨E, h1, h2, -, -, h3⟩ := N30_1RawClock.exists_raw_clock (p := p) fun s t hst => by
      have hst' : x + (y - x) * (s : ℝ) < x + (y - x) * (t : ℝ) := by nlinarith [show (s : ℝ) < t from hst]
      obtain ⟨q, hq, hne⟩ := hA _ (hm s) _ (hm t) hst'
      have hq1 : (q - x) / (y - x) ∈ Icc (s : ℝ) t := by
        constructor
        · rw [le_div_iff₀ hd]; linarith [hq.1]
        · rw [div_le_iff₀ hd]; linarith [hq.2]
      refine ⟨⟨(q - x) / (y - x), s.2.1.trans hq1.1, hq1.2.trans t.2.2⟩, hq1, ?_⟩
      show A.run (x + (y - x) * ((q - x) / (y - x))) ≠ _
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
      exact hne
    exact ⟨E, h1, h2, fun t => by rw [e2]; exact h3 t⟩
  obtain ⟨E, h1, -, h3⟩ := key hx hxy hy hA
  obtain ⟨E₁, -, h2, h4⟩ := key hx₁ hxy₁ hy₁ hA₁
  have hd : 0 < y - x := sub_pos.2 hxy
  have hd₁ : 0 < y₁ - x₁ := sub_pos.2 hxy₁
  have hq : ∀ s ∈ Icc x y, (s - x) / (y - x) ∈ I := fun s hs =>
    ⟨div_nonneg (by linarith [hs.1]) hd.le, (div_le_one hd).2 (by linarith [hs.2])⟩
  let g : I → I := fun t => E₁.symm (E t)
  refine ⟨fun s => x₁ + (y₁ - x₁) * (g (projIcc 0 1 zero_le_one ((s - x) / (y - x))) : ℝ), fun s hs t ht hst => ?_, fun s hs => ⟨?_, ?_⟩⟩
  · have h5 : projIcc (0:ℝ) 1 zero_le_one ((s - x) / (y - x)) < projIcc 0 1 zero_le_one ((t - x) / (y - x)) := by
      rw [projIcc_of_mem _ (hq s hs), projIcc_of_mem _ (hq t ht)]
      exact (div_lt_div_iff_of_pos_right hd).2 (by linarith)
    have h6 : (g _ : ℝ) < g _ := h2 (h1 h5)
    show x₁ + _ < x₁ + _
    nlinarith
  · have h5 := (g (projIcc 0 1 zero_le_one ((s - x) / (y - x)))).2
    exact ⟨by nlinarith [h5.1], by nlinarith [h5.2]⟩
  · rw [← h4, ← h]
    show (A.part x y).run (E₁ (E₁.symm (E _))) = _
    rw [E₁.apply_symm_apply, h3, projIcc_of_mem _ (hq s hs)]
    show A.run (x + (y - x) * ((s - x) / (y - x))) = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

end IGBlueprint.Lib.N36_2Fin.Fie
