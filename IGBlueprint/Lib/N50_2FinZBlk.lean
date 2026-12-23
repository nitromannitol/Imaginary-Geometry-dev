import IGBlueprint.Lib.N50_2FinZNea
import IGBlueprint.Lib.N34_5FinLifArm
import IGBlueprint.Lib.N27_3FinPiece
import IGBlueprint.Lib.N48_4FinBwd

/-!
# Node 50.2, step `LastStep`: the block of a disk seen from two points

`block_same`: if a contour visits a bounded disk at the same times after the points `z₁` and `z₂`, then the blocks of the disk in the two sides are
the same curve. `ordered_same`: so `Lens.orderedBlock` moves from one point to the other.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem finish_fun {f : ℝ → Sph} (hf : ContinuousOn f I) : (Curve.ofFun f).finish = f 1 := by
  show (Curve.ofRaw _).finish = f 1
  rw [N4_3Rep.finish_ofRaw]
  exact N1_2.ofFun_spec hf 1

theorem dense_iff {θ : ℝ → ℝ} {α β : ℝ} (hab : α ≤ β) (hc : ContinuousOn θ (Icc α β)) (hm : StrictMonoOn θ (Icc α β)) {Q : Set ℝ} (hQ : Q ⊆ Icc α β) :
    closure (θ '' Q) = Icc (θ α) (θ β) ↔ Icc α β ⊆ closure Q := by
  have hcQ : closure Q ⊆ Icc α β := closure_minimal hQ isClosed_Icc
  constructor
  · intro h x hx
    have h1 : θ x ∈ closure (θ '' Q) := h ▸ ⟨hm.monotoneOn (left_mem_Icc.2 hab) hx hx.1, hm.monotoneOn hx (right_mem_Icc.2 hab) hx.2⟩
    have h2 : IsCompact (θ '' closure Q) := (isCompact_Icc.of_isClosed_subset isClosed_closure hcQ).image_of_continuousOn (hc.mono hcQ)
    obtain ⟨y, hy, e⟩ := closure_minimal (image_mono subset_closure) h2.isClosed h1
    exact hm.injOn (hcQ hy) hx e ▸ hy
  · intro h
    refine Subset.antisymm (closure_minimal ?_ isClosed_Icc) ((intermediate_value_Icc hab hc).trans ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hm.monotoneOn (left_mem_Icc.2 hab) (hQ hx) (hQ hx).1, hm.monotoneOn (hQ hx) (right_mem_Icc.2 hab) (hQ hx).2⟩
    · exact (image_mono h).trans (hc.mono hcQ).image_closure

/-- The visits of a bounded set are at bounded times. -/
theorem bdd_visits {c : Contour} (hc : c.proper) {V : Set ℂ} (hV : Bornology.IsBounded V) : ∃ M, ∀ t, c.η t ∈ V → |t| ≤ M := by
  have h1 := (N24_5.tendsto_cobounded_of_pt hc.2.2).eventually (Bornology.isBounded_def.1 hV)
  have h3 : Tendsto (c.η ∘ Neg.neg) atTop (Bornology.cobounded ℂ) := N24_5.tendsto_cobounded_of_pt (hc.2.1.comp tendsto_neg_atTop_atBot)
  have h4 : Tendsto c.η atBot (Bornology.cobounded ℂ) := by simpa [Function.comp_def] using h3.comp tendsto_neg_atBot_atTop
  have h2 := h4.eventually (Bornology.isBounded_def.1 hV)
  obtain ⟨a, ha⟩ := eventually_atTop.1 h1
  obtain ⟨b, hb⟩ := eventually_atBot.1 h2
  refine ⟨max |a| |b|, fun t ht => abs_le.2 ⟨?_, ?_⟩⟩
  · have : b < t := not_le.1 fun h => hb t h ht
    linarith [neg_abs_le b, le_max_right |a| |b|]
  · have : t < a := not_le.1 fun h => ha t h ht
    linarith [le_abs_self a, le_max_left |a| |b|]

/-- The visits of a disk on the clock of the side. -/
theorem hits_clock {c : Contour} (hA : c.atArea) {z : ℂ} {l : Lens} {V : Set ℂ} (hw : points (l.window z) = V) {Q : Set ℝ}
    (hQ : Q = {t | c.through z ≤ t ∧ c.η t ∈ V}) : ∃ θ : ℝ → ℝ, ContinuousOn θ (Ici (c.through z)) ∧ StrictMonoOn θ (Ici (c.through z)) ∧
      (∀ t ∈ Ici (c.through z), θ t ∈ Ico (0 : ℝ) 1 ∧ (c.side z .right).run (θ t) = pt (c.η t)) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ici (c.through z), θ t = s) ∧ l.hits z (c.side z .right) = θ '' Q := by
  obtain ⟨θ, h1, h2, h3, h4, h5, -⟩ := N34_5Fin.arm_clock hA z
  refine ⟨θ, h1, h2, h4, h5, ?_⟩
  ext s
  constructor
  · rintro ⟨hs, hv⟩
    have hs1 : s < 1 := by
      refine lt_of_le_of_ne hs.2 fun e => ?_
      have : (c.side z .right).run 1 = pole := by
        have h6 : (c.side z .right).finish = pole := by
          rw [N36_2Fin.side_fw, finish_fun (N36_2Fin.fw_cont hA.1), N36_2Fin.fw_one]
        exact h6
      rw [e, this] at hv
      obtain ⟨w, -, h7⟩ := hv
      exact OnePoint.coe_ne_infty _ h7
    obtain ⟨t, ht, rfl⟩ := h5 s ⟨hs.1, hs1⟩
    rw [(h4 t ht).2] at hv
    obtain ⟨w, hw', h7⟩ := hv
    refine ⟨t, ?_, rfl⟩
    rw [hQ]
    exact ⟨ht, by rw [← hw, ← OnePoint.coe_injective h7]; exact hw'⟩
  · rintro ⟨t, ht, rfl⟩
    rw [hQ] at ht
    obtain ⟨h6, h7⟩ := h4 t ht.1
    exact ⟨⟨h6.1, h6.2.le⟩, by rw [h7]; exact ⟨_, by rw [hw]; exact ht.2, rfl⟩⟩

/-- The visits of a bounded disk, on the clock of the side and on the clock of the contour. -/
theorem block_piece {c : Contour} (hA : c.atArea) {z : ℂ} {l : Lens} {V : Set ℂ} (hw : points (l.window z) = V) (hV : Bornology.IsBounded V)
    (hVo : IsOpen V) {Q : Set ℝ} (hQ : Q = {t | c.through z ≤ t ∧ c.η t ∈ V}) (hne : Q.Nonempty) :
    BddBelow Q ∧ BddAbove Q ∧ (l.hits z (c.side z .right)).Nonempty ∧
      (closure (l.hits z (c.side z .right)) = Icc (sInf (l.hits z (c.side z .right))) (sSup (l.hits z (c.side z .right))) ↔
        Icc (sInf Q) (sSup Q) ⊆ closure Q) ∧
      l.block z (c.side z .right) = (⟨univ, c.η, fun _ _ => 0, 0⟩ : Passage).piece (sInf Q) (sSup Q) := by
  obtain ⟨θ, h1, h2, h4, h5, hit⟩ := hits_clock hA (l := l) hw hQ
  obtain ⟨M, hM⟩ := bdd_visits hA.1 hV
  have bb : BddBelow Q := ⟨-M, fun t ht => (abs_le.1 (hM t (by rw [hQ] at ht; exact ht.2))).1⟩
  have ba : BddAbove Q := ⟨M, fun t ht => (abs_le.1 (hM t (by rw [hQ] at ht; exact ht.2))).2⟩
  have hsub : Q ⊆ Icc (sInf Q) (sSup Q) := fun t ht => ⟨csInf_le bb ht, le_csSup ba ht⟩
  obtain ⟨q, hq⟩ := id hne
  have hle : sInf Q ≤ sSup Q := (hsub hq).1.trans (hsub hq).2
  have hT : c.through z ≤ sInf Q := le_csInf hne fun t ht => by rw [hQ] at ht; exact ht.1
  have hI : Icc (sInf Q) (sSup Q) ⊆ Ici (c.through z) := fun t ht => hT.trans ht.1
  have hlt : sInf Q < sSup Q := by
    rw [hQ] at hq
    obtain ⟨δ, hδ, h6⟩ := Metric.mem_nhds_iff.1 ((hVo.preimage hA.1.1).mem_nhds hq.2)
    have h7 : q + δ / 2 ∈ Q := by
      rw [hQ]
      exact ⟨by linarith [hq.1], h6 (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)⟩
    have h8 : q ∈ Q := by rw [hQ]; exact hq
    linarith [(hsub h8).1, (hsub h7).2]
  have c1 := h1.mono hI
  have m1 := h2.mono hI
  have ml := left_mem_Icc.2 hle
  have mr := right_mem_Icc.2 hle
  have mo : MonotoneOn θ Q := (m1.mono hsub).monotoneOn
  have i1 : sInf (θ '' Q) = θ (sInf Q) :=
    ((mo.mono Subset.rfl).map_csInf_of_continuousWithinAt ((c1 _ ml).mono hsub) hne bb).symm
  have i2 : sSup (θ '' Q) = θ (sSup Q) :=
    ((mo.mono Subset.rfl).map_csSup_of_continuousWithinAt ((c1 _ mr).mono hsub) hne ba).symm
  refine ⟨bb, ba, hit ▸ hne.image θ, by rw [hit, i1, i2]; exact dense_iff hle c1 m1 hsub, ?_⟩
  unfold Lens.block
  rw [hit, i1, i2]
  have hlt' : θ (sInf Q) < θ (sSup Q) := m1 ml mr hlt
  have hfin : ∀ s ∈ Icc (θ (sInf Q)) (θ (sSup Q)), s ∈ Ico (0 : ℝ) 1 := fun s hs =>
    ⟨(h4 _ (hI ml)).1.1.trans hs.1, hs.2.trans_lt (h4 _ (hI mr)).1.2⟩
  have hval : ∀ s ∈ Icc (θ (sInf Q)) (θ (sSup Q)), (c.side z .right).run s = pt (value ((c.side z .right).run s)) := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := h5 s (hfin s hs)
    rw [(h4 t ht).2]; rfl
  have e1 : (c.side z .right).part (θ (sInf Q)) (θ (sSup Q)) =
      (⟨univ, fun s => value ((c.side z .right).run s), fun _ _ => 0, 0⟩ : Passage).piece (θ (sInf Q)) (θ (sSup Q)) := by
    refine N1_2.ofFun_congr fun u hu => hval _ ⟨?_, ?_⟩
    · nlinarith [hu.1]
    · nlinarith [hu.2]
  rw [e1]
  refine (N27_3Fin.piece_of_follow hlt hA.1.1.continuousOn ?_ ⟨θ, c1, m1, rfl, rfl, fun t ht => ?_⟩).symm
  · intro s hs
    have h6 := N1_2.continuousOn_run (c.side z .right) s ⟨(hfin s hs).1, (hfin s hs).2.le⟩
    refine ContinuousAt.comp_continuousWithinAt (g := value) ?_ (h6.mono fun s hs => ⟨(hfin s hs).1, (hfin s hs).2.le⟩)
    rw [hval s hs]; exact N1_1.continuousAt_value _
  · show value ((c.side z .right).run (θ t)) = c.η t
    rw [(h4 t (hI ht)).2]; rfl

/-- **The block of a disk from two points.** -/
theorem ordered_same {c₁ c₂ : Contour} (A₁ : c₁.atArea) (A₂ : c₂.atArea) {z₁ z₂ : ℂ} {l₁ l₂ : Lens} {V : Set ℂ} (hw₁ : points (l₁.window z₁) = V)
    (hw₂ : points (l₂.window z₂) = V) (hV : Bornology.IsBounded V) (hVo : IsOpen V) {σ : ℝ} (hσ : ∀ t, c₂.η (t + σ) = c₁.η t)
    (hQ : ∀ t, c₁.η t ∈ V → (c₁.through z₁ ≤ t ↔ c₂.through z₂ ≤ t + σ)) (hch : ∀ x ∈ closure half, l₁.chartAt z₁ x = l₂.chartAt z₂ x)
    (ho : l₁.orderedBlock z₁ (c₁.side z₁ .right)) : l₂.orderedBlock z₂ (c₂.side z₂ .right) := by
  obtain ⟨o1, o2, o3, b, hb, hbu⟩ := ho
  set Q : Set ℝ := {t | c₁.through z₁ ≤ t ∧ c₁.η t ∈ V} with hQd
  have hne : Q.Nonempty := by
    obtain ⟨θ, -, -, -, -, h⟩ := hits_clock A₁ (l := l₁) hw₁ hQd
    rw [h] at o1; exact o1.of_image
  have hQ2 : (fun t => t + σ) '' Q = {t | c₂.through z₂ ≤ t ∧ c₂.η t ∈ V} := by
    ext t
    constructor
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      exact ⟨(hQ s h2).1 h1, by show c₂.η _ ∈ V; rw [hσ]; exact h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : c₁.η (t - σ) ∈ V := by rw [← hσ, sub_add_cancel]; exact h2
      exact ⟨t - σ, ⟨(hQ _ h3).2 (by rw [sub_add_cancel]; exact h1), h3⟩, sub_add_cancel _ _⟩
  obtain ⟨bb, ba, -, p4, p5⟩ := block_piece A₁ (l := l₁) hw₁ hV hVo hQd hne
  obtain ⟨-, -, q3, q4, q5⟩ := block_piece A₂ (l := l₂) hw₂ hV hVo hQ2 (hne.image _)
  have i1 : sInf ((fun t => t + σ) '' Q) = sInf Q + σ := ((OrderIso.addRight σ).map_csInf' hne bb).symm
  have i2 : sSup ((fun t => t + σ) '' Q) = sSup Q + σ := ((OrderIso.addRight σ).map_csSup' hne ba).symm
  have hbl : l₂.block z₂ (c₂.side z₂ .right) = l₁.block z₁ (c₁.side z₁ .right) := by
    rw [q5, p5, i1, i2]
    refine congrArg Curve.ofFun (funext fun u => ?_)
    show pt (c₂.η (sInf Q + σ + (sSup Q + σ - (sInf Q + σ)) * u)) = pt (c₁.η (sInf Q + (sSup Q - sInf Q) * u))
    rw [← hσ]; congr 2; ring
  have hmap : ∀ b : Curve, b.trace = closure half → b.map (l₂.chartAt z₂) = b.map (l₁.chartAt z₁) := fun b h =>
    N1_2.ofFun_congr fun u hu => (hch _ (h ▸ ⟨u, hu, rfl⟩)).symm
  have hwin : onSphere (l₂.window z₂) = onSphere (l₁.window z₁) := by show pt '' points _ = pt '' points _; rw [hw₁, hw₂]
  refine ⟨q3, q4.2 ?_, by rw [hbl, o3, hwin], b, ⟨hb.1, hb.2.1, hb.2.2.1, by rw [hmap b hb.2.2.1, hbl]; exact hb.2.2.2⟩, fun b' hb' => hbu b' ?_⟩
  · have h1 := p4.1 o2
    rw [i1, i2, show closure ((fun t => t + σ) '' Q) = (fun t => t + σ) '' closure Q from ((Homeomorph.addRight σ).image_closure Q).symm]
    intro t ht
    exact ⟨t - σ, h1 ⟨by linarith [ht.1], by linarith [ht.2]⟩, sub_add_cancel _ _⟩
  · exact ⟨hb'.1, hb'.2.1, hb'.2.2.1, by rw [← hmap b' hb'.2.2.1, ← hbl]; exact hb'.2.2.2⟩

end IGBlueprint.Lib.N50_2Fin.LastZ
