import IGBlueprint.Lib.N78_OlfFinArg
import IGBlueprint.Lib.N77_4DeformSqueeze

/-!
# Order of lifts (78.1): from the open strip to the whole lines

`Read`: a crossing `β` of the strip and a line `k` of the plane which is its image under `Λ`, with sides. `below_of_read`: two crossings whose lines are ordered
are ordered, if their starting heights are. `noarc_of_read`: they share no arc, if the lines share none and the ends at the right edge differ.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_OlfFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_4

variable {m h h' : ℝ} {u v k l : ℝ → ℂ} {Λ : ℂ → ℂ}

/-- The open strip of width `m`. -/
def Stp (m : ℝ) : Set ℂ := {w | w.re ∈ Ioo 0 m}

/-- The line `k` is the image of the crossing `u` under `Λ`. -/
structure Read (Λ : ℂ → ℂ) (m h : ℝ) (u k : ℝ → ℂ) : Prop where
  cross : Cross m h u
  first : ∀ t < (1 : ℝ), 0 ≤ t → (u t).re < m
  line : ProperLine k
  side : ∀ w ∈ Stp m, w ∉ range (extPath u) → (w ∈ upSet (extPath u) ↔ Λ w ∈ upSet k)
  off : ∀ w ∈ Stp m, w ∉ range (extPath u) → Λ w ∉ range k
  on : ∀ w ∈ Stp m, w ∈ range (extPath u) → Λ w ∈ range k
  arc : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∃ y z : ℝ, y < z ∧ ∀ r ∈ Icc y z, ∃ q ∈ Icc s t, u q ∈ Stp m ∧ Λ (u q) = k r

theorem isOpen_stp (m : ℝ) : IsOpen (Stp m) := isOpen_Ioo.preimage Complex.continuous_re

theorem Read.down (H : Read Λ m h u k) {w : ℂ} (hw : w ∈ Stp m) (hd : w ∈ downSet (extPath u)) (hm : 0 < m) : Λ w ∈ downSet k := by
  have hf := H.cross.properLine hm
  have h1 := not_range_down hf hd
  have h2 : Λ w ∈ upSet k ∪ downSet k := by rw [H.line.sides.2.2.2.1]; exact H.off w hw h1
  exact h2.resolve_left fun hu => disjoint_left.1 hf.sides.2.2.1 ((H.side w hw h1).2 hu) hd

/-- Only the last point of the crossing is on the right edge. -/
theorem Read.edge (H : Read Λ m h u k) (hm : 0 < m) {z : ℂ} (hz : z ∈ range (extPath u)) (hr : z.re = m) : z = u 1 := by
  rcases mem_range_extPath.1 hz with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩
  · rw [Complex.add_re, H.cross.zero, Complex.ofReal_re] at hr
    simp at hr; linarith
  · rcases ht.2.eq_or_lt with e | e
    · rw [e]
    · exact absurd hr (H.first t e ht.1).ne
  · rw [Complex.add_re, H.cross.one, Complex.ofReal_re] at hr
    rw [show s = 0 by linarith]; simp

/-- **The order of two crossings.** -/
theorem below_of_read (hm : 0 < m) (H : Read Λ m h u k) (H' : Read Λ m h' v l) (hh : h < h') (hb : Below k l) : Below (extPath u) (extPath v) := by
  have hf := H.cross.properLine hm
  have hg := H'.cross.properLine hm
  obtain ⟨oU, oD, dj, cv, -⟩ := hf.sides
  obtain ⟨oU', oD', dj', cv', -⟩ := hg.sides
  set O : Set ℂ := downSet (extPath u) ∩ upSet (extPath v) with hO
  have oO : IsOpen O := oD.inter oU'
  -- nothing in the strip
  have k0 : ∀ z ∈ O, z ∉ Stp m := fun z hz hS =>
    disjoint_left.1 H.line.sides.2.2.1 (hb.2 ((H'.side z hS (not_range_up hg hz.2)).1 hz.2)) (H.down hS hz.1 hm)
  -- moving a little to the side
  have move : ∀ z ∈ O, ∃ ε > (0:ℝ), ∀ s : ℝ, |s| < ε → z + (s : ℂ) ∈ O := fun z hz => by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 oO z hz
    refine ⟨ε, hε, fun s hs => hb ?_⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real]; exact hs
  have k1 : ∀ z ∈ O, ¬ z.re ≤ 0 := fun z hz hr => by
    have a := H.cross.side_left hm hr (not_range_down hf hz.1)
    have b := H'.cross.side_left hm hr (not_range_up hg hz.2)
    have a1 : z.im ≤ h := by by_contra hn; exact disjoint_left.1 dj (a.1 (not_le.1 hn)) hz.1
    have b1 : h' ≤ z.im := by by_contra hn; exact disjoint_left.1 dj' hz.2 (b.2 (not_le.1 hn))
    linarith
  have k2 : ∀ z ∈ O, z.re ≠ m := fun z hz hr => by
    obtain ⟨ε, hε, he⟩ := move z hz
    have hmin : 0 < min (ε / 2) (m / 2) := lt_min (by linarith) (by linarith)
    refine k0 _ (he (-(min (ε / 2) (m / 2))) (by rw [abs_neg, abs_of_pos hmin]; exact (min_le_left _ _).trans_lt (by linarith))) ?_
    show (z + ((-(min (ε / 2) (m / 2)) : ℝ) : ℂ)).re ∈ Ioo 0 m
    rw [Complex.add_re, Complex.ofReal_re, hr]
    exact ⟨by linarith [min_le_right (ε / 2) (m / 2)], by linarith⟩
  have hE : O = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    have h1 : 0 < z.re := not_le.1 (k1 z hz)
    have h2 : m < z.re := by
      by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with e | e
      · exact k2 z hz e
      · exact k0 z hz ⟨h1, e⟩
    have a := H.cross.side_right hm h2.le (not_range_down hf hz.1)
    have b := H'.cross.side_right hm h2.le (not_range_up hg hz.2)
    have a1 : z.im ≤ (u 1).im := by by_contra hn; exact disjoint_left.1 dj (a.1 (not_le.1 hn)) hz.1
    have b1 : (v 1).im ≤ z.im := by by_contra hn; exact disjoint_left.1 dj' hz.2 (b.2 (not_le.1 hn))
    have a2 : z.im ≠ (u 1).im := fun e => not_range_down hf hz.1 (H.cross.right_mem h2.le e)
    have b2 : z.im ≠ (v 1).im := fun e => not_range_up hg hz.2 (H'.cross.right_mem h2.le e)
    -- the same height on the right edge
    set p : ℂ := (m : ℂ) + z.im * Complex.I with hp
    have pr : p.re = m := by simp [hp]
    have pi : p.im = z.im := by simp [hp]
    have c1 : p ∉ range (extPath u) := fun hc => a2 (by rw [← pi, H.edge hm hc pr])
    have c2 : p ∉ range (extPath v) := fun hc => b2 (by rw [← pi, H'.edge hm hc pr])
    refine k2 p ⟨(H.cross.side_right hm pr.ge c1).2 ?_, (H'.cross.side_right hm pr.ge c2).1 ?_⟩ pr
    · rw [pi]; exact lt_of_le_of_ne a1 a2
    · rw [pi]; exact lt_of_le_of_ne b1 b2.symm
  have hcl := hf.subset_closure_sides
  have hcl' := hg.subset_closure_sides
  constructor
  · intro z hz
    by_contra hn
    have h1 : z ∈ closure (upSet (extPath v)) := (mem_closure_upSet hg).2 hn
    obtain ⟨y, h2, h3⟩ := mem_closure_iff.1 h1 _ oD hz
    exact (hE ▸ (⟨h2, h3⟩ : y ∈ O) : y ∈ (∅ : Set ℂ))
  · intro z hz
    by_contra hn
    have h1 : z ∈ closure (downSet (extPath u)) := (mem_closure_downSet hf).2 hn
    obtain ⟨y, h2, h3⟩ := mem_closure_iff.1 h1 _ oU' hz
    exact (hE ▸ (⟨h3, h2⟩ : y ∈ O) : y ∈ (∅ : Set ℂ))

/-- **No shared arc.** -/
theorem noarc_of_read (hm : 0 < m) (H : Read Λ m h u k) (H' : Read Λ m h' v l) (hh : h ≠ h') (h1 : (u 1).im ≠ (v 1).im)
    (hn : ∀ s t : ℝ, s < t → ¬ k '' Icc s t ⊆ range l) {s t : ℝ} (hst : s < t) : ¬ extPath u '' Icc s t ⊆ range (extPath v) := by
  intro hc
  have hin : ∀ r ∈ Icc s t, extPath u r ∈ range (extPath v) := fun r hr => hc (mem_image_of_mem _ hr)
  rcases lt_or_ge s 0 with hs | hs
  · have hr := hin s ⟨le_rfl, hst.le⟩
    have e := H'.cross.im_of_re_neg hr (by rw [H.cross.re_left hs.le]; exact hs)
    rw [extPath_left u hs.le, H.cross.zero] at e
    simp at e
    exact hh e
  rcases lt_or_ge 1 t with ht | ht
  · have hr := hin t ⟨hst.le, le_rfl⟩
    have e := H'.cross.im_of_lt_re hm hr (by rw [H.cross.re_right ht.le]; linarith)
    rw [extPath_right u ht.le] at e
    simp at e
    exact h1 e
  obtain ⟨y, z, hyz, ha⟩ := H.arc s t hs hst ht
  refine hn y z hyz ?_
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨q, hq, hqS, e⟩ := ha r hr
  rw [← e]
  refine H'.on _ hqS ?_
  have := hin q hq
  rwa [extPath_mid u ⟨hs.trans hq.1, hq.2.trans ht⟩] at this

/-- The translate of a crossing and of its line. -/
theorem Read.deck (hΛ : ∀ w ∈ Stp m, Λ (IGBlueprint.deck 1 w) = IGBlueprint.deck 1 (Λ w)) (hm : 0 < m) (H : Read Λ m h u k) :
    Read Λ m (h + fullTurn) (IGBlueprint.deck 1 ∘ u) (IGBlueprint.deck 1 ∘ k) ∧ extPath (IGBlueprint.deck 1 ∘ u) = IGBlueprint.deck 1 ∘ extPath u := by
  have re1 : ∀ z : ℂ, (IGBlueprint.deck 1 z).re = z.re := fun z => by simp [IGBlueprint.deck]
  have re2 : ∀ z : ℂ, (IGBlueprint.deck (-1) z).re = z.re := fun z => by simp [IGBlueprint.deck]
  have c1 : ∀ z : ℂ, IGBlueprint.deck 1 (IGBlueprint.deck (-1) z) = z := fun z => by simp [IGBlueprint.deck]
  have ext : extPath (IGBlueprint.deck 1 ∘ u) = IGBlueprint.deck 1 ∘ extPath u := by
    funext t; simp only [extPath, Function.comp, IGBlueprint.deck]; ring
  have hΛ' : ∀ w ∈ Stp m, Λ w = IGBlueprint.deck 1 (Λ (IGBlueprint.deck (-1) w)) := fun w hw => by
    rw [← hΛ _ (show _ ∈ Ioo 0 m by rw [re2]; exact hw), c1]
  have hinj : Function.Injective (IGBlueprint.deck 1) := fun x y e => add_right_cancel e
  have mr : ∀ (f : ℝ → ℂ) (z : ℂ), z ∈ range (IGBlueprint.deck 1 ∘ f) ↔ IGBlueprint.deck (-1) z ∈ range f := fun f z => by
    rw [range_comp]; exact ⟨fun ⟨y, hy, e⟩ => by rw [← e, N77_2Fin.deck_cancel]; exact hy, fun h => ⟨_, h, c1 z⟩⟩
  have us : ∀ {f : ℝ → ℂ}, ProperLine f → ∀ z : ℂ, z ∈ upSet (IGBlueprint.deck 1 ∘ f) ↔ IGBlueprint.deck (-1) z ∈ upSet f := fun hf z => by
    have := (side_deck hf 0 1 (IGBlueprint.deck (-1) z)).1
    simp only [c1, zero_add, N29_5Fin.deck_zero_comp] at this
    exact this
  have hf := H.cross.properLine hm
  have hs2 : ∀ w ∈ Stp m, IGBlueprint.deck (-1) w ∈ Stp m := fun w hw => by show _ ∈ Ioo 0 m; rw [re2]; exact hw
  refine ⟨⟨⟨?_, hinj.comp_injOn H.cross.inj, ?_, fun t ht => ?_, ?_⟩, fun t h1 h0 => ?_, N77_2Fin.proper_deck H.line 1, fun w hw hn => ?_, fun w hw hn => ?_, fun w hw hn => ?_, fun s t h0 hst h1 => ?_⟩, ext⟩
  · exact (show Continuous (IGBlueprint.deck 1) by unfold IGBlueprint.deck; fun_prop).comp_continuousOn H.cross.cont
  · simp only [Function.comp, H.cross.zero, IGBlueprint.deck]; push_cast; ring
  · simp only [Function.comp, re1]; exact H.cross.re t ht
  · simp only [Function.comp, re1]; exact H.cross.one
  · simp only [Function.comp, re1]; exact H.first t h1 h0
  · rw [ext] at hn ⊢
    rw [us hf, hΛ' w hw, us H.line, N77_2Fin.deck_cancel]
    exact H.side _ (hs2 w hw) (fun h => hn ((mr _ _).2 h))
  · rw [ext] at hn
    rw [hΛ' w hw, mr, N77_2Fin.deck_cancel]
    exact H.off _ (hs2 w hw) (fun h => hn ((mr _ _).2 h))
  · rw [ext] at hn
    rw [hΛ' w hw, mr, N77_2Fin.deck_cancel]
    exact H.on _ (hs2 w hw) ((mr _ _).1 hn)
  · obtain ⟨y, z, hyz, ha⟩ := H.arc s t h0 hst h1
    refine ⟨y, z, hyz, fun r hr => ?_⟩
    obtain ⟨q, hq, hqS, e⟩ := ha r hr
    exact ⟨q, hq, by show _ ∈ Ioo 0 m; simp only [Function.comp, re1]; exact hqS, by simp only [Function.comp]; rw [hΛ _ hqS, e]⟩

end IGBlueprint.Lib.N78_OlfFin
