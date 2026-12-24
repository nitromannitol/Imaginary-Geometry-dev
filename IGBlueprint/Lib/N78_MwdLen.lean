import IGBlueprint.Lib.N78_MwdAft
import IGBlueprint.Lib.N78_MxlLaw
import IGBlueprint.Lib.N77_5FinFstSwp

/-!
# Node 78.1: `LensStep`

The lenses of the seeds are the same for both pairs (new words of `lensProp`: some common translate of the two lifts).
`lens_frame`: `lensProp` read in the lift `a` of the held path and the lift `b` of the moving path between `a` and `a + 1`, for both colours.
`carry`: a lens at the translate `k` goes over to the line `b'` with the same tail. **`lensStep`** : `N78_Mwd.LensStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwd
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (lineArc lt Below)
open IGBlueprint.Lib.N77_5Second (Span gap triple_of)
open IGBlueprint.Lib.N77_5FinFst.Len (ex)
open IGBlueprint.Lib.N78_SlnFin (phys ex_translate)
open IGBlueprint.Lib.N78_Muf (Hit lensGate)
open IGBlueprint.Lib.N78_Mxl (LensAt lensProp_lifts lifts_translate ordered_translate translate_translate translate_zero core_next)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- The held path and the moving path have ordered lifts, for both colours. -/
theorem held_frame {u : ℝ} {x : DirectedPair} (hx : Nice u x) (j : Bool) :
    orderedLifts (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))) (pr x j, pr x (!j)) := by
  cases j
  · exact hx.lifts
  · exact N77_5FinFst.ord_lifts ((N77_1Fin.ordered_iff _).2 ⟨_, _, hx.lifts⟩)

/-- The clause of the gap: `s` tells on which side of the moving line `b` the lens is. -/
def Side' (s : Bool) (a b : Passage) (k : ℤ) (l : Lens) : Prop :=
  if s then l.incident (a.translate k) (b.translate k) else l.incident (b.translate k) (a.translate (k + 1))

def Seed' (e : Exp) (i : Bool) (l : Lens) : Prop := (∃ u ∈ H, u.im = 1 ∧ l.liftMap u = e.logSeed i) ∧ e.logSeed i ∈ points l.dom

variable {e : Exp} {δ : Decor} {i j : Bool} {x y : DirectedPair} {γ : Ray × Ray} {a b b' : Passage} {l : Lens}

/-- **`lensProp` in the frame of the held path.** -/
theorem lens_frame (h0 : orderedLifts (liftA x) (liftB x) x) (h : orderedLifts a b (pr x j, pr x (!j))) :
    lensProp e x i l ↔ ∃ k, Side' (e.side i != j) a b k l ∧ Seed' e i l := by
  cases j
  · rw [lensProp_lifts h0 h]
    refine exists_congr fun k => ?_
    simp only [LensAt, Side', Seed', Bool.bne_false]
  · have h : orderedLifts a b (x.2, x.1) := h
    have hc := core_next (SeedM.core_of_ordered h) (-1)
    rw [neg_add_cancel, N29_5Fin.deck_zero_comp] at hc
    have h1 : orderedLifts (b.translate (-1)) a (x.1, x.2) := SeedM.ordered_of_core (lifts_translate h.2.1 (-1)) h.1 hc
    rw [lensProp_lifts h0 (show orderedLifts (b.translate (-1)) a x from h1)]
    cases hs : e.side i
    · refine exists_congr fun k => ?_
      simp only [LensAt, Side', Seed', hs, translate_translate, Bool.false_bne, add_neg_cancel_right]
      simp
    · have key : ∀ k, LensAt e (b.translate (-1)) a i (k + 1) l ↔ Side' (true != true) a b k l ∧ Seed' e i l := fun k => by
        simp only [LensAt, Side', Seed', hs, translate_translate, add_neg_cancel_right]
        simp
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k - 1, (key _).1 (by rwa [sub_add_cancel])⟩
      · rintro ⟨k, hk⟩; exact ⟨k + 1, (key _).2 hk⟩

theorem frame_of {F M : Curve} (h : orderedLifts a b (F, M)) : Frame a b (a.translate 1) := by
  have hc := SeedM.core_of_ordered h
  exact ⟨(triple_of h).1, hc.lo, hc.hi⟩

theorem deck_back (k : ℤ) (z : ℂ) : deck k (deck (-k) z) = z := by simp only [deck]; push_cast; ring

/-- The gap at the translate `k`, read at `0`. -/
theorem gap_back (ha : ProperLine a.pos) {k : ℤ} {z : ℂ} (hz : z ∈ gap (a.translate k) ((a.translate k).translate 1)) :
    deck (-k) z ∈ gap a (a.translate 1) := by
  have h1 := N29_5Fin.side_deck ha 0 k (deck (-k) z)
  have h2 := N29_5Fin.side_deck ha 1 k (deck (-k) z)
  rw [deck_back, zero_add, N29_5Fin.deck_zero_comp] at h1
  rw [deck_back] at h2
  rw [translate_translate] at hz
  exact ⟨h1.1.1 hz.1, h2.2.1 hz.2⟩

theorem continuous_deck' (k : ℤ) : Continuous (deck k) := by unfold deck; fun_prop

/-- `Late` for the component at the translate `k`. -/
theorem late_deck {m : ℝ → ℂ} {σ : ℝ} {k : ℤ} {N N₀ : Set ℂ} (h : Late m σ N₀) (hN : ∀ z ∈ N, deck (-k) z ∈ N₀) : Late (deck k ∘ m) σ N := by
  intro u hu hcl
  refine h u hu ?_
  have h1 := image_closure_subset_closure_image (continuous_deck' (-k)) (mem_image_of_mem _ hcl)
  have e1 : deck (-k) ((deck k ∘ m) (lt u)) = m (lt u) := by
    have := deck_back (-k) (m (lt u))
    rwa [neg_neg] at this
  rw [e1] at h1
  exact closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hN z hz) h1

/-- **A lens of a seed goes over to the line with the same tail.** -/
theorem carry {F M M' : Curve} (h : orderedLifts a b (F, M)) (h' : orderedLifts a b' (F, M')) {σ σ' : ℝ} {φ : ℝ → ℝ} (T : Tail b.pos b'.pos σ σ' φ)
    (hexp : Complex.exp (e.logSeed i) = e.seed i)
    (hlate : ∀ n : Lens, n.incident a (a.translate 1) → pt (e.seed i) ∈ phys n → Late b.pos σ (points n.dom) ∧ Late b'.pos σ' (points n.dom))
    {s : Bool} {k : ℤ} (hl : Side' s a b k l) (hs : e.logSeed i ∈ points l.dom) : Side' s a b' k l := by
  have H := ordered_translate h k
  have H' := ordered_translate h' k
  have f := frame_of H
  have f' := frame_of H'
  have et : (a.translate k).translate 1 = a.translate (k + 1) := by rw [translate_translate, add_comm]
  -- the lens lies in one component of the wide gap
  have hsub : points l.dom ⊆ gap (a.translate k) ((a.translate k).translate 1) ∧ IsPreconnected (points l.dom) := by
    unfold Side' at hl
    split_ifs at hl
    · obtain ⟨q, -, hq⟩ := hl.2.1
      rw [hq]
      exact ⟨fun z hz => ⟨(connectedComponentIn_subset _ _ hz).1, f.hi.1 (connectedComponentIn_subset _ _ hz).2⟩, isPreconnected_connectedComponentIn⟩
    · rw [← et] at hl
      obtain ⟨q, -, hq⟩ := hl.2.1
      rw [hq]
      exact ⟨fun z hz => ⟨f.lo.2 (connectedComponentIn_subset _ _ hz).1, (connectedComponentIn_subset _ _ hz).2⟩, isPreconnected_connectedComponentIn⟩
  have hz := hsub.1 hs
  set N := connectedComponentIn (gap (a.translate k) ((a.translate k).translate 1)) (e.logSeed i) with hNd
  have hN : IsComp (gap (a.translate k) ((a.translate k).translate 1)) N := ⟨_, hz, rfl⟩
  have hlN : points l.dom ⊆ N := hsub.2.subset_connectedComponentIn hs hsub.1
  -- the lens of the held path which holds the seed
  have pa : ProperLine a.pos := N77_5Second.pl h.1.1
  have hz0 := gap_back pa hz
  obtain ⟨-, n, hn, hd⟩ := (triple_of h).2.2.2.2.2.2.1 (connectedComponentIn (gap a (a.translate 1)) (deck (-k) (e.logSeed i))) ⟨_, hz0, rfl⟩
  have hzn : pt (e.seed i) ∈ phys n := by
    refine ⟨_, ⟨deck (-k) (e.logSeed i), by rw [hd]; exact mem_connectedComponentIn hz0, rfl⟩, ?_⟩
    rw [N29_11.exp_deck, hexp]
  obtain ⟨L1, L2⟩ := hlate n hn hzn
  have hback : ∀ z ∈ N, deck (-k) z ∈ points n.dom := fun z hz' => by
    rw [hd]
    refine (isPreconnected_connectedComponentIn.image _ (continuous_deck' (-k)).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hz)) ?_ (mem_image_of_mem _ hz')
    rintro _ ⟨w, hw, rfl⟩
    exact gap_back pa (connectedComponentIn_subset _ _ hw)
  have L1' : Late (b.translate k).pos σ N := late_deck L1 hback
  have L2' : Late (b'.translate k).pos σ' N := late_deck L2 hback
  have T' : Tail (b.translate k).pos (b'.translate k).pos σ σ' φ := T.deck k
  unfold Side' at hl ⊢
  split_ifs at hl ⊢
  · exact move_low f' f.tri.hb T' hN L1' L2' hl hlN
  · rw [← et] at hl ⊢
    exact move_high f' f.tri.hb T' hN L1' L2' hl hlN

/-- The logarithm of a seed: a seed is not `0`, since `0` is on the paths and an auxiliary meets them at its end only. -/
theorem exp_logSeed (hB : Base e x γ) (i : Bool) : Complex.exp (e.logSeed i) = e.seed i := by
  have hne : e.seed i ≠ 0 := fun h0 => by
    obtain ⟨-, c2, -⟩ := N78_Mxi.aux_open hB i
    refine disjoint_left.1 c2 ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩ (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩)
    obtain ⟨a1, -, -, -, -, -, h7, -⟩ := hB
    have e1 : (E3.aux e x γ i).run 0 = pt (e.seed i) := (h7 i).2.2.2.2.1
    rw [e1, h0]; exact a1.1
  unfold Exp.logSeed
  rw [Complex.exp_add, Complex.exp_log hne]
  have : Complex.exp ((e.2.2.2.1 i : ℝ) * (fullTurn : ℝ) * Complex.I) = 1 :=
    Complex.exp_eq_one_iff.2 ⟨e.2.2.2.1 i, by simp only [fullTurn]; push_cast; ring⟩
  rw [this, mul_one]

/-- **`LensStep`.** -/
theorem lensStep : LensStep := by
  intro e δ u D j k i₀ x y γ hx hy hk hH _ i l
  have hB : Base e x γ := hH.1.1
  obtain ⟨-, g2⟩ := N78_Mxi.gate_mem hH
  obtain ⟨k1, -, k3⟩ := kept_tail hx.first hx.second hy.first hy.second hk
  have h := held_frame hx j
  have h' := held_frame hy j
  rw [k1] at h'
  rw [lens_frame (j := j) hx.lifts h, lens_frame (j := j) (a := heldLift (pr x j)) hy.lifts (by rw [k1]; exact h')]
  set a := heldLift (pr x j) with ha
  set b := relativeLift a (pr x (!j)) with hb
  set b' := relativeLift a (pr y (!j)) with hb'
  have hidx : i₀ ∈ lensIdx (pr x j) := hH.2.2.1
  have hm : (lensAt (pr x j) i₀).incident a (a.translate 1) := (Classical.epsilon_spec (p := stubLensAt (pr x j) i₀) hidx).1.1
  have hgate : lensGate (pr x j) i₀ = expPacked (lensAt (pr x j) i₀).entry := rfl
  set m := lensAt (pr x j) i₀
  obtain ⟨⟨α, α₁, A⟩, ⟨c, c₁, C⟩, ⟨β, β₁, B⟩⟩ := N78_Mxi.spans h hm
  obtain ⟨-, -, ⟨β', β₁', B'⟩⟩ := N78_Mxi.spans h' hm
  have eA : ex a α = lensGate (pr x j) i₀ := by rw [hgate, A.entry]
  have eB : ex b β = lensGate (pr x j) i₀ := by rw [hgate, B.entry]
  have eB' : ex b' β' = lensGate (pr x j) i₀ := by rw [hgate, B'.entry]
  have px := pr_proper hx.first hx.second
  have py := pr_proper hy.first hy.second
  have hpole : lensGate (pr x j) i₀ ≠ pole := fun h0 => by
    have h1 : pole ∈ (pr x j).run '' Icc (arrive e x γ j) 1 := ⟨1, ⟨(N78_Mxi.arr hB j).1.2, le_rfl⟩, (px j).2.1⟩
    obtain ⟨t, ht, et⟩ := h1
    exact N78_Mxi.after_off (δ := δ) hB j t ht (by rw [et, ← h0]; exact g2)
  obtain ⟨S, K⟩ := exists_clk h.2.1
  obtain ⟨S', K'⟩ := exists_clk h'.2.1
  obtain ⟨σ, hσ, s1, s2⟩ := gate_start K B.s0 eB hpole
  obtain ⟨σ', hσ', s1', s2'⟩ := gate_start K' B'.s0 eB' hpole
  have hinj := (triple_of h).2.2.2.2.2.1.injOn
  have nx : (pr x (!j)).start ≠ (pr x (!j)).finish := by rw [(px _).1, (px _).2.1]; exact OnePoint.coe_ne_infty _
  have ny : (pr y (!j)).start ≠ (pr y (!j)).finish := by rw [(py _).1, (py _).2.1]; exact OnePoint.coe_ne_infty _
  have ht : (pr y (!j)).part (S' σ') 1 = (pr x (!j)).part (S σ) 1 := by
    rw [s2, s2']
    unfold gateTime at k3
    rwa [k1] at k3
  obtain ⟨φ, Tx⟩ := common_tail K K' nx ny (triple_of h).1 (triple_of h').1 hinj hσ hσ' ht
  obtain ⟨ψ, Ty⟩ := common_tail K' K ny nx (triple_of h').1 (triple_of h).1 hinj hσ' hσ ht.symm
  have hlate : ∀ n : Lens, n.incident a (a.translate 1) → pt (e.seed i) ∈ phys n → Late b.pos σ (points n.dom) ∧ Late b'.pos σ' (points n.dom) :=
    fun n hn hz => by
      obtain ⟨⟨s, t, Sa⟩, -, -⟩ := N78_Mxi.spans h hn
      have hle := seed_after (δ := δ) hB h hn hm A B C Sa (by rw [eA]; exact g2) hz
      exact ⟨late_of h hn hm A B Sa hle s1, late_of h' hn hm A B' Sa hle s1'⟩
  have hexp := exp_logSeed hB i
  exact exists_congr fun k => and_congr_left fun hs =>
    ⟨fun hl => carry h' h Ty hexp (fun n hn hz => (hlate n hn hz).symm) hl hs.2, fun hl => carry h h' Tx hexp hlate hl hs.2⟩

/-- `TwinStep` from the two other plane steps. -/
theorem twinStep_of_rest (hP : PastStep) (hC : CrossStep) : N78_Muf.TwinStep := twinStep_of hP lensStep hC

end IGBlueprint.Lib.N78_Mwd
