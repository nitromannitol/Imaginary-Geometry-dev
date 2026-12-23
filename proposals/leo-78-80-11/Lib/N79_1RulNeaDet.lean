import IGBlueprint.Lib.N79_1RulNeaCmp

/-!
# `NeatStep`: one tame line

`Frame.unique`: a complete chamber is determined by its region. `exists_frame`: both held lines give a frame whose lower line `f` is a
translate of the held one, and whose upper line is the next translate. `neat_of_tame`: `Neat` for one held line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Rul.Nea

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap below_deck_succ)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (E cover map_facts)

variable {I : AnnularCut} {A B C : Curve} {f g : ℝ → ℂ} {e e' s₀ s₀' H M Y Y' : ℝ} {second : Bool}

/-- The ends of a marked chamber are in its closure. -/
theorem ends_closure {D : Chamber} (h : D.marked) : D.enter ∈ closure D.U ∧ D.leave ∈ closure D.U := by
  obtain ⟨F, ⟨⟨⟨-, -, hbij, -, -⟩, hcont⟩, hx0, hy0⟩, -⟩ := h
  have him : F '' closure half ⊆ closure D.U := hcont.image_closure.trans (closure_mono hbij.image_eq.subset)
  exact ⟨him ⟨pt 0, (congrArg pt Complex.ofReal_zero : realPt 0 = pt 0) ▸ N9_8.realPt_mem_closure_half 0, hx0⟩,
    him ⟨pole, N1_1.pole_mem_closure_half, hy0⟩⟩

/-- **A complete chamber is determined by its region**: there are at most two contacts, and they come in one order. -/
theorem frame_unique (P : N79_1RulHld.Frame I B C f g e e' s₀ s₀' H Y Y') {D D' : Chamber} (hD : D ∈ chambers I B C (Gap f g))
    (hD' : D' ∈ chambers I B C (Gap f g)) (h1 : D.leave ∉ I.oneEdge) (h1' : D'.leave ∉ I.oneEdge) (hDU : D.U = D'.U) : D = D' := by
  obtain ⟨V, x, y⟩ := D
  obtain ⟨V', x', y'⟩ := D'
  have hDU : V = V' := hDU
  subst hDU
  obtain ⟨hc, hm, hG, hx, hy⟩ := hD
  obtain ⟨-, hm', -, hx', hy'⟩ := hD'
  replace hy := hy.resolve_left h1
  replace hy' := hy'.resolve_left h1'
  obtain ⟨U, hUV, hU⟩ := P.read hc
  have hUV : V = pt '' U := hUV
  subst hUV
  have hGU : U ⊆ Gap f g := fun z hz => by
    obtain ⟨w, hw, he⟩ := hG ⟨z, hz, rfl⟩
    rwa [← pt_emb.injective he]
  have hmax : ∀ V : Set ℂ, IsPreconnected V → V ⊆ Duo.room f g s₀ s₀' H I.modulus → (V ∩ U).Nonempty → V ⊆ U := by
    obtain ⟨z, -, hUz⟩ := hU
    rintro V hV hVR ⟨w, hw1, hw2⟩
    rw [hUz] at hw2 ⊢
    rw [connectedComponentIn_eq hw2]
    exact hV.subset_connectedComponentIn hw1 hVR
  have hUp : IsPreconnected U := by obtain ⟨z, -, hUz⟩ := hU; rw [hUz]; exact isPreconnected_connectedComponentIn
  have hUR : U ⊆ Duo.room f g s₀ s₀' H I.modulus := by obtain ⟨z, -, hUz⟩ := hU; rw [hUz]; exact connectedComponentIn_subset _ _
  obtain ⟨p₁, p₂, hp⟩ := P.X.contacts hUp (P.X.comp_gap hUR hGU hmax)
  have key : ∀ x : Sph, x ∈ closure (pt '' U) → x ∈ B.trace ∩ C.trace → x = pt p₁ ∨ x = pt p₂ := by
    intro x hx hxB
    obtain ⟨p, rfl⟩ := exists_pt (fun h => P.B.pole (h ▸ hxB.1) : x ≠ pole)
    exact (hp p (closure_pt.1 hx) ((P.B.mem p).1 hxB.1).1 ((P.C.mem p).1 hxB.2).1).imp (congrArg pt) (congrArg pt)
  have a := key x (ends_closure hm).1 hx
  have b := key y (ends_closure hm).2 hy.1
  have a' := key x' (ends_closure hm').1 hx'
  have b' := key y' (ends_closure hm').2 hy'.1
  have o : B.firstTime {x} < B.firstTime {y} := hy.2
  have o' : B.firstTime {x'} < B.firstTime {y'} := hy'.2
  have fin : x = x' ∧ y = y' := by
    rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> rcases a' with rfl | rfl <;> rcases b' with rfl | rfl <;>
      first
      | exact ⟨rfl, rfl⟩
      | exact absurd o (lt_irrefl _)
      | exact absurd o' (lt_irrefl _)
      | exact absurd (o.trans o') (lt_irrefl _)
  rw [fin.1, fin.2]

/-- The frame of the held line: the lower line is a translate of the held one, the upper line is the next translate. -/
theorem exists_frame {Y₀ : ℝ} (hs : I.separated) (P : Arm A (if !second then I.force else I.driver) I.modulus Y₀) (h : Tame I A second) :
    ∃ (B C : Curve) (f g : ℝ → ℂ) (e e' s₀ s₀' H Y Y' : ℝ) (k : ℤ), N79_1RulHld.Frame I B C f g e e' s₀ s₀' H Y Y' ∧
      I.disks A second = chambers I B C (Gap f g) ∧ ProperLine f ∧ Below f (deck 1 ∘ f) ∧ range g = range (deck 1 ∘ f) ∧
      range f = range (deck k ∘ ext A) := by
  have hb0 : Below (ext A) (deck 1 ∘ ext A) := ⟨h.1.1, h.1.2.1⟩
  cases second
  · obtain ⟨s₀, s₀', F⟩ := frame_second hs P h
    have hr := P.range_shift (-1)
    have hG : I.gap A false = Gap (ext (AnnularCut.liftShift A (-1))) (ext A) := by
      unfold Gap; rw [up_congr hr]; rfl
    have hr1 : range (deck 1 ∘ ext (AnnularCut.liftShift A (-1))) = range (ext A) := by
      rw [range_comp, hr, ← range_comp]
      congr 1; funext t; simp only [Function.comp_apply, deck]; push_cast; ring
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, -1, F, by rw [← hG]; rfl, (P.shift (-1)).proper, ?_, hr1.symm, hr⟩
    have h3 := below_deck_succ P.proper hb0 (-1)
    rw [show (-1 + 1 : ℤ) = 0 by norm_num, N29_5Fin.deck_zero_comp] at h3
    unfold Below; rw [up_congr hr, down_congr hr, up_congr hr1, down_congr hr1]; exact h3
  · have F := frame_first hs P h
    have hr := P.range_shift 1
    have hG : I.gap A true = Gap (ext A) (ext (AnnularCut.liftShift A 1)) := by
      unfold Gap; rw [down_congr hr]; rfl
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, 0, F, by rw [← hG]; rfl, P.proper, hb0, hr, by rw [N29_5Fin.deck_zero_comp]⟩

/-- The translates of a translate are the translates. -/
theorem Rm_congr {k : ℤ} (h : range f = range (deck k ∘ g)) : Rm f M = Rm g M := by
  have key : ∀ (z : ℂ) (n : ℤ), z ∈ range (deck n ∘ f) ↔ z ∈ range (deck (n + k) ∘ g) := by
    intro z n
    rw [range_comp, h, ← range_comp]
    have : deck n ∘ deck k ∘ g = deck (n + k) ∘ g := by
      funext t; simp only [Function.comp_apply, deck]; push_cast; ring
    rw [this]
  ext z
  refine and_congr_right fun _ => ⟨fun hz n hn => hz (n - k) ((key z _).2 (by rwa [sub_add_cancel])), fun hz n hn => hz _ ((key z n).1 hn)⟩

/-- **`Neat` for one held line**, from the two properties of `Tame`. -/
theorem neat_of_tame (hI : I.marked) (hs : I.separated) (h1 : A.Simple) (h2 : A.start = I.start (!second))
    (h3 : A.finish ∈ I.oneEdge) (h4 : A.firstTime I.oneEdge = 1) (h5 : A.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge) (h : Tame I A second) :
    Neat I A second := by
  have P := arm_of hI.2.2.2.1 h1 h2 h3 h4 h5
  obtain ⟨hSo, hSI, hS⟩ := off_spec hI P
  obtain ⟨B, C, f, g, e, e', s₀, s₀', H, Y, Y', k, F, hdisks, hf, hb, hg, hk⟩ := exists_frame hs P h
  rw [← Rm_congr (M := I.modulus) hk] at hS
  have hgap : Gap f g = Gap f (deck 1 ∘ f) := by unfold Gap; rw [down_congr hg]
  have hsub : Rm f I.modulus ⊆ Duo.room f g s₀ s₀' H I.modulus := by
    have old : ∀ {l : ℝ → ℂ} {c s : ℝ}, Dev l c s H → ∀ z : ℂ, 0 < z.re → z ∈ range (dev l s H) → z ∈ range l := by
      intro l c s D z hz hzr
      rcases D.range_iff.1 hzr with h | h | ⟨u, -, h⟩
      · linarith [h.1]
      · linarith [h.1]
      · exact ⟨u, h⟩
    rintro z ⟨hz, hzn⟩
    refine ⟨hz, fun h => hzn 0 ?_, fun h => hzn 1 ?_⟩
    · rw [N29_5Fin.deck_zero_comp]; exact old F.X.D z hz.1 h
    · rw [← hg]; exact old F.X.D' z hz.1 h
  -- each disk, read in the plane
  have read : ∀ D ∈ I.disks A second, ∃ U : Set ℂ, D.U = pt '' U ∧ U ⊆ Gap f (deck 1 ∘ f) ∧ U ⊆ I.openStrip ∧
      IsComp (Rm f I.modulus) U ∧ seat I D = E I '' U := by
    intro D hD
    rw [hdisks] at hD
    obtain ⟨U, hUD, hU⟩ := F.read hD.1
    have hGU : U ⊆ Gap f (deck 1 ∘ f) := fun z hz => by
      obtain ⟨w, hw, he⟩ := hD.2.2.1 (hUD ▸ ⟨z, hz, rfl⟩ : pt z ∈ D.U)
      rw [← hgap, ← pt_emb.injective he]; exact hw
    have hc := comp_free hf hb (O := Duo.room f g s₀ s₀' H I.modulus) (fun z hz => hz.1) hsub hU hGU
    refine ⟨U, hUD, hGU, fun z hz => ?_, hc, ?_⟩
    · obtain ⟨w, -, rfl⟩ := hc; exact (connectedComponentIn_subset _ _ hz).1
    · unfold seat; rw [hUD, preimage_image_eq _ pt_emb.injective]; rfl
  have uniq : ∀ a ∈ I.openStrip, ∀ b ∈ I.openStrip, a ∈ Gap f (deck 1 ∘ f) → b ∈ Gap f (deck 1 ∘ f) → E I a = E I b → a = b := by
    intro a ha b hb' hag hbg he
    obtain ⟨j, hj⟩ := (map_facts hI).2.1 a ha b hb' he
    have hj' : b = deck j a := by rw [hj]; simp only [deck, fullTurn]; push_cast; ring
    rw [hj'] at hbg ⊢
    exact (gap_inj hf hb hag hbg).symm
  refine ⟨fun D hD => ?_, fun D₀ hD₀ D C hD hC hne => ?_⟩
  · obtain ⟨U, hUD, hGU, hUs, hc, hseat⟩ := read D hD
    refine ⟨?_, hseat ▸ comp_image hI hSo hS hSI hc⟩
    rw [hUD, preimage_image_eq _ pt_emb.injective]
    exact fun a ha b hb' he => uniq a (hUs ha) b (hUs hb') (hGU ha) (hGU hb') he
  · have mem : ∀ {D}, (D ∈ complete I A second ∨ D = D₀) → D ∈ I.disks A second := by
      rintro D (h | rfl); exacts [h.1, hD₀.1]
    obtain ⟨U, hUD, hGU, hUs, hc, hseat⟩ := read D (mem hD)
    obtain ⟨V, hVC, hGV, hVs, hc', hseat'⟩ := read C (mem hC)
    rw [hseat, hseat', Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb', he⟩
    obtain rfl := uniq b (hVs hb') a (hUs ha) (hGV hb') (hGU ha) he
    have hUV : U = V := by
      obtain ⟨z, -, rfl⟩ := hc
      obtain ⟨w, -, rfl⟩ := hc'
      exact (connectedComponentIn_eq ha).trans (connectedComponentIn_eq hb').symm
    have hDC : D.U = C.U := by rw [hUD, hVC, hUV]
    have leaves : ∀ {D}, D ∈ I.disks A second → D.leave ∈ closure D.U := fun h => by
      rw [hdisks] at h; exact (ends_closure h.2.1).2
    have m := mem hD
    have m' := mem hC
    rcases hD with hD | rfl <;> rcases hC with hC | rfl
    · refine hne (frame_unique F (hdisks ▸ m) (hdisks ▸ m') (Set.disjoint_left.1 hD.2 (leaves m)) (Set.disjoint_left.1 hC.2 (leaves m')) hDC)
    · exact Set.disjoint_left.1 hD.2 (hDC ▸ leaves m') hD₀.2
    · exact Set.disjoint_left.1 hC.2 (hDC ▸ leaves m) hD₀.2
    · exact hne rfl

end IGBlueprint.Lib.N79_1Rul.Nea
