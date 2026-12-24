import IGBlueprint.Lib.N11_4MiddleChord
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 11.4: the alternative chord carries the reference weights of the far end near that end

`farAlt` is `midAlt` with the weight `r₁ s` on every boundary point of the side `s` whose image lies
in the window `J₁.e.near (D₁ - 12 L)` of the far end, whether or not it is on a flank. So the word
has no mark there (`farAlt_clean`), which is the clause `clean` of the corrected first gates.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Function

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4W

local instance : BorelSpace Sph := ⟨rfl⟩

/-- A jump found by the search is a place near which the function is not constant. -/
theorem not_const_of_mem_jumps {h : ℝ → ℝ} {J : Finset ℝ} (H : N11_4W.Steps h J) (n : ℕ) :
    ∀ a b, N11_4W.At h J a b → ∀ m ∈ jumps h n a b, 0 < m.1 → ¬ ∀ᶠ r in 𝓝 m.1, h r = h m.1 := by
  induction n with
  | zero =>
    intro a b _ m hm
    simp [jumps] at hm
  | succ n ih =>
    intro a b hab m hm hpos hc
    by_cases h0 : (cand h a b).Nonempty
    swap
    · rw [jumps, ite_eq_right h0] at hm
      simp at hm
    obtain ⟨h1, h2, h3⟩ := first_jump H hab h0
    rw [jumps, ite_eq_left h0, List.mem_cons] at hm
    rcases hm with rfl | hm
    swap
    · exact ih _ _ (Or.inr ⟨h1, rfl⟩) m hm hpos hc
    dsimp only at hpos hc
    have ha : a < 0 ∨ 0 ≤ a := lt_or_ge a 0
    set p := sInf (cand h a b) with hp
    have hlt : max a 0 < p := max_lt h2 hpos
    have h4 : ∀ᶠ r in 𝓝[<] p, h r = h p := hc.filter_mono nhdsWithin_le_nhds
    have h5 : ∀ᶠ r in 𝓝[<] p, max a 0 < r :=
      (lt_mem_nhds hlt).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := ((h4.and h5).and self_mem_nhdsWithin).exists
    have h6 : h r = b := eq_before H ((le_max_right _ _).trans hr2.le)
      ((le_max_left _ _).trans hr2.le) fun _ => hr3
    exact h3 (hr1.symm.trans h6)

/-- The word read off `G` has no mark where the weight of that side is constant. -/
theorem notMem_marks_stepWord (N : ℕ) (G : Side → ℝ → ℝ) (w : Word)
    (hN : ∀ s, (w.atSide s).length ≤ N) (hG : ∀ s r, 0 ≤ r → G s r = w.cum s r) {u : ℝ}
    (hu : u ≠ 0) (hc : ∀ s : Side, s.sign * |u| = u → ∀ᶠ r in 𝓝 |u|, G s r = G s |u|) :
    u ∉ (stepWord N G).marks := by
  have key : ∀ s : Side, ∀ m ∈ jumps (G s) N (-1) 0, s.sign * m.1 = u → False := by
    intro s m hm he
    have H := steps_within (h := G s) (w.atSide s) fun r hr => by
      rw [hG s r hr, cum_eq_within]
    have h0 := (jumps_side N G w hN hG s).1 m hm
    have hs : |s.sign| = 1 := by cases s <;> simp [Side.sign]
    have hm1 : m.1 = |u| := by rw [← he, abs_mul, hs, one_mul, abs_of_nonneg h0]
    have hpos : 0 < m.1 := hm1 ▸ abs_pos.2 hu
    refine not_const_of_mem_jumps H N (-1) 0 (Or.inl ⟨rfl, rfl⟩) m hm hpos ?_
    rw [hm1]
    exact hc s (by rw [← hm1, he])
  rintro (h' | h' | h')
  · exact hu h'
  · obtain ⟨i, hi⟩ := h'
    have hmem := List.get_mem (stepWord N G).left i
    obtain ⟨m, hm, e⟩ := List.mem_map.1 hmem
    have e1 : -m.1 = u := by
      have := congrArg Prod.fst e
      exact this.trans hi
    exact key .left m hm (by simpa [Side.sign] using e1)
  · obtain ⟨i, hi⟩ := h'
    have e2 : ((stepWord N G).right.get i).1 = u := hi
    exact key .right _ (List.get_mem (stepWord N G).right i) (by simpa [Side.sign] using e2)

variable (J₀ J₁ : Junction) (κ : Shape) (ρ : Side → Sph → ℝ) (r₀ r₁ : Side → ℝ) (N : ℕ)
  (Φ : MidRec → SphereMap)

/-- The window of the far end which the first gates do not reach. -/
def farWin (z : MidRec) : Set Sph := J₁.e.near (z.1.2 - 12 * J₁.L)

/-- The window of the first end, in which the flanks carry the reading of that end.  The past of a chord may hide pieces of the flanks there
from the chord, and `ρ` says nothing about hidden points. -/
def nearWin (z : MidRec) : Set Sph := J₀.e.near (z.1.1 + (J₀.box κ).off - 20 * J₀.L)

/-- The crossing of the first box, in the coordinates of the path. -/
def movedCross (z : MidRec) : Set Sph :=
  dilation (Real.exp (J₀.e.sign * (z.1.1 + (J₀.box κ).off))) '' z.2.2.trace

/-- The weight at distance `r` from the tip along the side `s`: that of the far end in its window; in the window of the first end that end's
reading in the half plane off the crossing (on the flanks, on the closings and on the completion) and on the flanks, and nothing elsewhere;
and as in `midG` outside both windows. -/
def farG (z : MidRec) (s : Side) (r : ℝ) : ℝ :=
  open Classical in
  if midF J₁ κ Φ z (realPt (s.sign * r)) ∈ farWin J₁ z then r₁ s
  else if midF J₁ κ Φ z (realPt (s.sign * r)) ∈ nearWin J₀ κ z then
    if midF J₁ κ Φ z (realPt (s.sign * r)) ∈ half ∧ midF J₁ κ Φ z (realPt (s.sign * r)) ∉ movedCross J₀ κ z
    then r₀ s else midG J₁ κ (fun s _ => r₀ s) Φ z s r
  else midG J₁ κ ρ Φ z s r

/-- The alternative chord with these weights. -/
def farAlt (z : MidRec) : ChordData :=
  ⟨stepWord N fun s => fromRight (farG J₀ J₁ κ ρ r₀ r₁ Φ z s), midF J₁ κ Φ z⟩

variable {J₀ J₁ κ ρ r₀ r₁ N Φ}

theorem isOpen_endNear (e : End) (d : ℝ) : IsOpen (e.near d) := by
  have h : IsOpen {p : Sph | low (-d) p} := Lib.N14_1.isOpen_low (-d)
  cases e
  · exact h
  · exact h.preimage N17_2Rev.continuous_exchange

/-- The neighbourhoods of an end, jointly in the height and the point, are open. -/
theorem isOpen_nearFam (e : End) (c : ℝ) : IsOpen {q : ℝ × Sph | q.2 ∈ e.near (q.1 - c)} := by
  have e' : {q : ℝ × Sph | q.2 ∈ e.near (q.1 - c)} =
      ⋃ r : ℚ, {q : ℝ × Sph | (r : ℝ) < -(q.1 - c)} ∩ (fun q => q.2) ⁻¹' (e.near (-(r : ℝ))) := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, End.near, neg_neg]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · obtain ⟨r, hr⟩ := exists_rat_lt (-(q.1 - c))
        exact ⟨r, hr, Or.inl h⟩
      · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h2
        exact ⟨r, hr2, Or.inr ⟨h1, hr1⟩⟩
    · rintro ⟨r, hr, h | ⟨h1, h2⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2.trans hr⟩
  rw [e']
  exact isOpen_iUnion fun r => (isOpen_lt continuous_const
    (continuous_fst.sub continuous_const).neg).inter ((isOpen_endNear e _).preimage continuous_snd)

attribute [local irreducible] midF midG

theorem measurable_farG (hρ : ∀ s, Measurable (ρ s))
    (hΦ : Measurable fun x : MidRec × Sph => Φ x.1 x.2) (s : Side) :
    Measurable fun x : MidRec × ℝ => farG J₀ J₁ κ ρ r₀ r₁ Φ x.1 s x.2 := by
  classical
  have hr : Measurable fun r : ℝ => realPt (s.sign * r) :=
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id))).measurable
  have hp : Measurable fun x : MidRec × ℝ => midF J₁ κ Φ x.1 (realPt (s.sign * x.2)) := by
    have h : Measurable fun x : MidRec × ℝ => (x.1, realPt (s.sign * x.2)) :=
      measurable_fst.prodMk (hr.comp measurable_snd)
    exact (measurable_midF (J₁ := J₁) (κ := κ) hΦ).comp h
  have hD : Measurable fun x : MidRec × ℝ => x.1.1.2 :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hm : MeasurableSet {x : MidRec × ℝ |
      midF J₁ κ Φ x.1 (realPt (s.sign * x.2)) ∈ farWin J₁ x.1} :=
    (isOpen_nearFam J₁.e (12 * J₁.L)).measurableSet.preimage (hD.prodMk hp)
  have hD₀ : Measurable fun x : MidRec × ℝ => x.1.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hm₀ : MeasurableSet {x : MidRec × ℝ |
      midF J₁ κ Φ x.1 (realPt (s.sign * x.2)) ∈ nearWin J₀ κ x.1} := by
    have h := (isOpen_nearFam J₀.e (20 * J₀.L - (J₀.box κ).off)).measurableSet.preimage (hD₀.prodMk hp)
    have e : ∀ t : ℝ, t - (20 * J₀.L - (J₀.box κ).off) = t + (J₀.box κ).off - 20 * J₀.L := fun t => by ring
    unfold nearWin
    simpa only [preimage_setOf_eq, e] using h
  have hhalf : MeasurableSet {x : MidRec × ℝ | midF J₁ κ Φ x.1 (realPt (s.sign * x.2)) ∈ half} :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_lt continuous_const Complex.continuous_im)).measurableSet.preimage hp
  have hcross : MeasurableSet {x : MidRec × ℝ |
      midF J₁ κ Φ x.1 (realPt (s.sign * x.2)) ∈ movedCross J₀ κ x.1} := by
    set q : MidRec × ℝ → Sph := fun x => dilation (Real.exp (-(J₀.e.sign * (x.1.1.1 + (J₀.box κ).off))))
      (midF J₁ κ Φ x.1 (realPt (s.sign * x.2))) with hq
    have hqm : Measurable q :=
      measurable_dil (((hD₀.add_const _).const_mul _).neg) hp
    have hc : Measurable fun x : MidRec × ℝ => x.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    have e : {x : MidRec × ℝ | midF J₁ κ Φ x.1 (realPt (s.sign * x.2)) ∈ movedCross J₀ κ x.1} =
        (fun x => (q x, x.1.2.2)) ⁻¹' {c : Sph × Curve | c.1 ∈ c.2.trace} := by
      ext x
      have back : ∀ (a : ℝ) (w : Sph), dilation (Real.exp a) (dilation (Real.exp (-a)) w) = w := by
        intro a w
        induction w using OnePoint.rec with
        | infty => rfl
        | coe v =>
          show ((((Real.exp a : ℝ) : ℂ) * (((Real.exp (-a) : ℝ) : ℂ) * v) : ℂ) : Sph) = (v : Sph)
          rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            Complex.ofReal_one, one_mul]
      have fore : ∀ (a : ℝ) (w : Sph), dilation (Real.exp (-a)) (dilation (Real.exp a) w) = w := by
        intro a w
        simpa only [neg_neg] using back (-a) w
      simp only [movedCross, mem_preimage, mem_ofPred_eq, hq]
      constructor
      · rintro ⟨w, hw, e⟩
        rw [← e, fore]
        exact hw
      · exact fun h => ⟨_, h, back _ _⟩
    rw [e]
    exact Lib.N27_4Fin.measurableSet_mem_trace.preimage (hqm.prodMk hc)
  exact Measurable.ite hm measurable_const (Measurable.ite hm₀
    (Measurable.ite (hhalf.inter hcross.compl) measurable_const
      (measurable_midG (J₁ := J₁) (κ := κ) (ρ := fun s _ => r₀ s) (fun _ => measurable_const) hΦ s))
    (measurable_midG (J₁ := J₁) (κ := κ) hρ hΦ s))

theorem measurable_farAlt (hρ : ∀ s, Measurable (ρ s))
    (hΦ : Measurable fun x : MidRec × Sph => Φ x.1 x.2) :
    Measurable (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ) := by
  have hw : Measurable fun z => stepWord N fun s => fromRight (farG J₀ J₁ κ ρ r₀ r₁ Φ z s) :=
    measurable_stepWord N _ fun s =>
      measurable_fromRight (fun z => farG J₀ J₁ κ ρ r₀ r₁ Φ z s)
        (measurable_farG (J₁ := J₁) (κ := κ) (ρ := ρ) (r₁ := r₁) hρ hΦ s)
  have hf : Measurable (midF J₁ κ Φ) := measurable_pi_iff.2 fun p =>
    (measurable_midF (J₁ := J₁) (κ := κ) hΦ).comp (measurable_id.prodMk measurable_const)
  exact measurable_comap_iff.2 (hw.prodMk hf)

/-- The weights of the chord are those of any word with at most `N` marks on a side which adds up to
the weight of the boundary outside finitely many points. -/
theorem farAlt_cum (z : MidRec) (w : Word) (hN : ∀ s, (w.atSide s).length ≤ N) (F : Finset ℝ)
    (h : ∀ s r, 0 ≤ r → r ∉ F → farG J₀ J₁ κ ρ r₀ r₁ Φ z s r = w.cum s r) (s : Side) {r : ℝ}
    (hr : 0 ≤ r) : (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ z).w.cum s r = w.cum s r :=
  cum_stepWord N _ w hN (fun s _ hx => fromRight_eq w s F (h s) hx) s hr

/-- **No mark in the window of the far end.** -/
theorem farAlt_clean (z : MidRec) (w : Word) (hN : ∀ s, (w.atSide s).length ≤ N) (F : Finset ℝ)
    (h : ∀ s r, 0 ≤ r → r ∉ F → farG J₀ J₁ κ ρ r₀ r₁ Φ z s r = w.cum s r)
    (hf : ContinuousOn (midF J₁ κ Φ z) (closure half)) :
    ∀ u ∈ (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ z).w.marks, u ≠ 0 →
      (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ z).f (realPt u) ∉ farWin J₁ z := by
  intro u hu hu0 hwin
  change midF J₁ κ Φ z (realPt u) ∈ farWin J₁ z at hwin
  refine notMem_marks_stepWord N (fun s => fromRight (farG J₀ J₁ κ ρ r₀ r₁ Φ z s)) w hN
    (fun s r hr => fromRight_eq w s F (h s) hr) hu0 (fun s hs => ?_) hu
  -- near `|u|` the weight of the boundary is `r₁ s`
  have hcont : Continuous fun r : ℝ => midF J₁ κ Φ z (realPt (s.sign * r)) := by
    refine hf.comp_continuous ?_ fun r => ?_
    · exact OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))
    · exact Lib.N4_5.pt_mem_closure_half (by simp)
  have hev : ∀ᶠ r in 𝓝 |u|, midF J₁ κ Φ z (realPt (s.sign * r)) ∈ farWin J₁ z := by
    refine hcont.continuousAt.preimage_mem_nhds ((isOpen_endNear _ _).mem_nhds ?_)
    rw [hs]
    exact hwin
  have hF : ∀ᶠ r in 𝓝[≠] |u|, r ∉ F := by
    have h1 : ((F : Set ℝ) \ {|u|})ᶜ ∈ 𝓝 |u| :=
      (F.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with r hr hne hrF
    exact hr ⟨hrF, hne⟩
  have hpos : ∀ᶠ r in 𝓝 |u|, 0 < r := lt_mem_nhds (abs_pos.2 hu0)
  have hw : ∀ᶠ r in 𝓝[≠] |u|, w.cum s r = r₁ s := by
    filter_upwards [hF, mem_nhdsWithin_of_mem_nhds hev, mem_nhdsWithin_of_mem_nhds hpos]
      with r hr1 hr2 hr3
    rw [← h s r hr3.le hr1]
    exact ite_eq_left hr2
  -- the word is constant from the right of each point, so also at `|u|`
  have hall : ∀ᶠ r in 𝓝 |u|, w.cum s r = r₁ s := by
    obtain ⟨l, b, hlb, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (((eventually_nhdsWithin_iff.1 hw).and hpos))
    refine mem_of_superset (Ioo_mem_nhds hlb.1 hlb.2) fun r hr => ?_
    have hrpos : 0 < r := (hsub hr).2
    have H := steps_within (h := fun x => w.cum s x) (w.atSide s) fun x _ => cum_eq_within w s x
    obtain ⟨q, hq, hqb, hfree⟩ := exists_right
      (J := ((w.atSide s).map fun m => |m.1|).toFinset ∪ {|u|}) hr.2
    have h1 : w.cum s q = w.cum s r := H.flat r q hrpos.le hq.le fun j hj hrj =>
      hfree j (Finset.mem_union_left _ hj) hrj
    have hqu : q ≠ |u| := by
      intro e
      rcases lt_or_ge r |u| with h2 | h2
      · exact (hfree _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)) h2).ne e
      · exact (h2.trans_lt hq).ne' e
    exact h1.symm.trans ((hsub ⟨hr.1.trans hq, hqb⟩).1 hqu)
  have hu' := hall.self_of_nhds
  filter_upwards [hall, hpos] with r hr hr0
  rw [fromRight_eq w s F (h s) hr0.le, fromRight_eq w s F (h s) (abs_nonneg u), hr, hu']

end Lib.N11_4F
end IGBlueprint
