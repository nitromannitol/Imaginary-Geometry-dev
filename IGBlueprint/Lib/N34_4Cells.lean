import IGBlueprint.S28Graph
import IGBlueprint.S32Order
import IGBlueprint.S34CellsData
import IGBlueprint.Lib.N34_4RoomDefs
import IGBlueprint.Lib.N34_4NoStall
import IGBlueprint.Lib.N34_4Traces

/-! 34.4 `walk_cells`: with `q` the port of a label on the ray at `z` and `a = 0` or `-1` according
to the gap which contains its lift, `a + q` does not depend on the label. The walk through two
labels is lifted arm by arm, its winding about `z` is computed from the two mergers (`winds_walk`),
and compared with the value given by the ordered cells. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5
  IGBlueprint.Lib.N31_6 IGBlueprint.Lib.WindSwap

/-- The winding number of a curve is unique. -/
lemma windsP_unique {c : Curve} {w : ℂ} {n n' : ℤ} (h : WindsP c w n) (h' : c.winds w n') :
    n = n' := by
  obtain ⟨-, -, a, ha, harg, he⟩ := h
  obtain ⟨-, -, a', ha', harg', he'⟩ := h'
  have hcis : ∀ t ∈ unitInterval, cis (a t) = cis (a' t) := by
    intro t ht
    obtain ⟨h0, h1⟩ := harg t ht
    obtain ⟨-, h2⟩ := harg' t ht
    have hn : ((‖value (c.run t) - w‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (norm_pos_iff.2 h0).ne'
    exact mul_left_cancel₀ hn (h1.symm.trans h2)
  obtain ⟨m, hm⟩ := N28_2.lift_const (J := unitInterval) isPreconnected_Icc
    (f := fun t => (a t : ℂ) * I) (g := fun t => (a' t : ℂ) * I)
    ((continuous_ofReal.comp_continuousOn ha).mul continuousOn_const)
    ((continuous_ofReal.comp_continuousOn ha').mul continuousOn_const)
    (fun t ht => hcis t ht)
  have key : ∀ t ∈ unitInterval, a t = a' t + 2 * π * m := by
    intro t ht
    have h1 := congrArg Complex.im (hm t ht)
    simp [deck, fullTurn] at h1
    linarith
  have h0 := key 0 ⟨le_rfl, zero_le_one⟩
  have h1 := key 1 ⟨zero_le_one, le_rfl⟩
  have h2 : (n : ℝ) * fullTurn = n' * fullTurn := by
    rw [← he, ← he', h0, h1]
    ring
  have h3 : fullTurn ≠ 0 := by
    unfold fullTurn
    positivity
  exact_mod_cast mul_right_cancel₀ h3 h2

/-- A lifted arm gives a lift of the argument up to any time before the end. -/
lemma liftTo_im {c : Curve} {w : ℂ} {l : ℝ → ℂ} (hl : ContinuousOn l (Ico 0 1))
    (he : ∀ v ∈ Ico (0 : ℝ) 1, pt (Complex.exp (l v) + w) = c.run v) {t : ℝ} (ht : t < 1) :
    LiftTo c w (fun v => (l v).im) t := by
  have hsub : Icc (0 : ℝ) t ⊆ Ico 0 1 := fun v hv => ⟨hv.1, hv.2.trans_lt ht⟩
  refine ⟨fun v hv h => ?_, Complex.continuous_im.comp_continuousOn (hl.mono hsub), fun v hv => ?_⟩
  · rw [← he v (hsub hv)] at h
    exact OnePoint.coe_ne_infty _ h
  · have e : value (c.run v) - w = Complex.exp (l v) := by
      rw [← he v (hsub hv)]
      change Complex.exp (l v) + w - w = _
      ring
    rw [e]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- The data of one arm: its lift from `u`, ending on the turn `N` of the line `a`. -/
def ArmTo (c : Curve) (w : ℂ) (a : Passage) (u : ℂ) (N : ℤ) (l : ℝ → ℂ) : Prop :=
  ContinuousOn l (Ico 0 1) ∧ l 0 = u ∧
    (∀ s ∈ Ico (0 : ℝ) 1, pt (Complex.exp (l s) + w) = c.run s) ∧
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ (t : ℝ) (τ : ℝ → ℝ),
      StrictMonoOn τ (Ico s 1) ∧ BijOn τ (Ico s 1) (Ici t) ∧
      ∀ v ∈ Ico s 1, l v = deckLine a N (τ v)

/-- The displacement at the merger of two arms. -/
lemma armTo_merger {c d : Curve} (hc : NoStall c) (hd : NoStall d) {w : ℂ} {a : Passage}
    (ha : a.line) {u u' : ℂ} {N N' : ℤ} {l l' : ℝ → ℂ} (h : ArmTo c w a u N l)
    (h' : ArmTo d w a u' N' l') (hm : IsLeast (c.tailPairs d) (c.merger d)) :
    (l (c.merger d).1).im - (l' (c.merger d).2).im = 2 * π * (N - N' : ℤ) := by
  obtain ⟨hl, -, he, s, hs, t, τ, hτ, hb, ht⟩ := h
  obtain ⟨hl', -, he', s', hs', t', τ', hτ', hb', ht'⟩ := h'
  have hmem := merger_mem hm
  have h1 := merger_const hc hd w a ha hl hl' he he' hs hs' hτ hb hτ' hb' N N' ht ht'
    hmem.1 hmem.2.1 hm.1.2.2
  have h2 := congrArg Complex.im h1
  rw [Complex.sub_im] at h2
  rw [h2]
  simp

/-- **The winding of the walk through two labels**, from the four arms. -/
lemma winds_arms {cA cB dA dB : Curve} {w : ℂ} {a b : Passage} (ha : a.line) (hb : b.line)
    {u v : ℂ} {NA NB MA MB : ℤ} {α β γ δ : ℝ → ℂ}
    (hA : NoStall cA) (hB : NoStall cB) (hC : NoStall dA) (hD : NoStall dB)
    (h1 : ArmTo cA w a u NA α) (h2 : ArmTo cB w a v NB β)
    (h3 : ArmTo dA w b u MA γ) (h4 : ArmTo dB w b v MB δ)
    (hL : cA.start ≠ cB.start) (hR : dB.start ≠ dA.start)
    (hmL : IsLeast (cA.tailPairs cB) (cA.merger cB))
    (hmR : IsLeast (dB.tailPairs dA) (dB.merger dA))
    (hsA : cA.start = dA.start) (hsB : cB.start = dB.start) :
    WindsP ((cA.joinPath cB).join (dB.joinPath dA)) w (NA - NB + (MB - MA)) := by
  have m1 := merger_mem hmL
  have m2 := merger_mem hmR
  refine winds_walk (α := fun t => (α t).im) (β := fun t => (β t).im) (γ := fun t => (γ t).im)
    (δ := fun t => (δ t).im) hL hR hmL hmR hsA hsB
    (liftTo_im h1.1 h1.2.2.1 m1.1.2) (liftTo_im h2.1 h2.2.2.1 m1.2.1.2)
    (liftTo_im h3.1 h3.2.2.1 m2.2.1.2) (liftTo_im h4.1 h4.2.2.1 m2.1.2)
    (by show (α 0).im = (γ 0).im; rw [h1.2.1, h3.2.1])
    (by show (β 0).im = (δ 0).im; rw [h2.2.1, h4.2.1]) ?_
  rw [armTo_merger hA hB ha h1 h2 hmL, armTo_merger hD hC hb h4 h3 hmR]
  unfold fullTurn
  push_cast
  ring

variable {Ω : Type} [MeasurableSpace Ω]

/-- **walk_cells.** `a_i + q_i` is constant over the labels, where `q` is the port on the ray at
`z`, `a = 0` in `gap(A0,B1)` and `a = -1` in `gap(B0,A0)`. -/
theorem walk_cells (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_4 : type_of% @IGBlueprint.n28_4)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hlines : ∀ᵐ x ∂P, ∀ e, CellLines k (wallData L R x) e) :
    ∀ (zz : SeedList) (L' R' : Ω → Tree), zz 0 = z → distinctDense zz →
      (∀ x, L' x 0 = L x) → (∀ x, R' x 0 = R x) →
      planeSamples k (π/2) P zz h L' → planeSamples k (-π/2) P zz h R' →
      ∀ᵐ x ∂P, orderedCells k zz (L' x) (R' x) →
        let A := sheets (Seed.flow k 0 0) (π/2) (wallData L R x).1
        let B := sheets (Seed.flow k 0 0) (-π/2) (wallData L R x).2
        ∃ m : ℤ, ∀ j, j ≠ 0 → ∀ u : ℂ, Complex.exp u + z = zz j →
          (u ∈ (A 0).gapRegion (B 1) → ((port k (π/2) zz (L' x) j 0).val : ℤ) = m) ∧
          (u ∈ (B 0).gapRegion (A 0) → ((port k (π/2) zz (L' x) j 0).val : ℤ) - 1 = m) := by
  intro zz L' R' hz0 hdd hL0 hR0 hsl hsr
  haveI := hp
  have hk0 : (0 : ℝ) < k := by linarith
  have hbrL : ∀ᵐ x ∂P, ∀ j, (planeBranch (zz j) (L' x j)).start = pt (zz j) ∧
      (planeBranch (zz j) (L' x j)).Nontrivial := by
    refine ae_all_iff.2 fun j => ?_
    have hos : ordinarySample P (.plane (period k)) k (zz j) (π/2) h (fun x => L' x j) :=
      ⟨hsl.2.1, hsl.2.2.2.1, hsl.2.2.2.2 j⟩
    filter_upwards [ae_sample_branch k (π/2) hk0 hu P (zz j) h _ hos] with x hx
    refine ⟨hx.1, pt (zz j), ?_, pole, ?_, OnePoint.coe_ne_infty _⟩
    · rw [hx.2]; exact mem_insert _ _
    · rw [hx.2]; exact mem_insert_of_mem _ (mem_insert _ _)
  have hbrR : ∀ᵐ x ∂P, ∀ j, (planeBranch (zz j) (R' x j)).start = pt (zz j) ∧
      (planeBranch (zz j) (R' x j)).Nontrivial := by
    refine ae_all_iff.2 fun j => ?_
    have hos : ordinarySample P (.plane (period k)) k (zz j) (-π/2) h (fun x => R' x j) :=
      ⟨hsr.2.1, hsr.2.2.2.1, hsr.2.2.2.2 j⟩
    filter_upwards [ae_sample_branch k (-π/2) hk0 hu P (zz j) h _ hos] with x hx
    refine ⟨hx.1, pt (zz j), ?_, pole, ?_, OnePoint.coe_ne_infty _⟩
    · rw [hx.2]; exact mem_insert _ _
    · rw [hx.2]; exact mem_insert_of_mem _ (mem_insert _ _)
  filter_upwards [hlines, ae_mergers k (π/2) P zz h L' h28_4 hsl,
    ae_mergers k (-π/2) P zz h R' h28_4 hsr, hbrL, hbrR] with x hln hmL hmR hsL hsR
  intro hoc A B
  obtain ⟨hsd, -, hre, hports, hwind⟩ := hoc
  -- the two base lines
  have hal : (A 0).line := (hln .left).1
  have hbl : (B 0).line := (hln .right).1
  have h1 : Above (A 0).pos (B 1).pos := (hln .left).2.2.1
  have h2 : Above (B 1).pos (deckLine (A 0) 1) := (hln .left).2.2.2
  have h3 : Above (B 0).pos (A 0).pos := (hln .right).2.2.1
  have h4 : Above (A 0).pos (deckLine (B 0) 1) := (hln .right).2.2.2
  have hB1 : (B 1).pos = deckLine (B 0) 1 := by
    funext t
    change deck 1 (Ray.logPath ⊤ (wallData L R x).2 t)
      = deck 0 (Ray.logPath ⊤ (wallData L R x).2 t) + ((2 * π * (1 : ℤ) : ℝ) : ℂ) * I
    simp only [deck, fullTurn]
    push_cast
    ring
  rw [hB1] at h1 h2
  have hfa := properLine_of_line hal
  have hfb := properLine_of_line hbl
  have hfa1 := proper_deckLine hal 1
  have hfb1 := proper_deckLine hbl 1
  have haa : Above (A 0).pos (deckLine (A 0) 1) := Above.trans hfa hfb1 h1 h2
  have hbb : Above (B 0).pos (deckLine (B 0) 1) := Above.trans hfb hfa h3 h4
  have hDA : DeckPair (A 0) ⟨(A 0).I, deckLine (A 0) 1, (A 0).arg, (A 0).offset⟩ :=
    ⟨hal, rfl, haa⟩
  have hDB : DeckPair (B 0) ⟨(B 0).I, deckLine (B 0) 1, (B 0).arg, (B 0).offset⟩ :=
    ⟨hbl, rfl, hbb⟩
  set g := (L x).groundIndex with hg
  have haA : ∀ m, (sheets (Seed.flow k 0 0) (π/2) (L' x 0) m).pos = deckLine (A 0) (m - g) := by
    intro m
    funext t
    have e : (A 0).pos t = deck 0 (deck g (Ray.logPath ⊤ (L x) t)) :=
      congrArg (deck 0) (N27_1.TurnShift.logPath_addIndex ⊤ (L x) g t)
    rw [hL0]
    change deck m (Ray.logPath ⊤ (L x) t) = (A 0).pos t + ((2 * π * (m - g : ℤ) : ℝ) : ℂ) * I
    rw [e]
    simp only [deck, fullTurn]
    push_cast
    ring
  have hbB : ∀ m, (sheets (Seed.flow k 0 0) (-π/2) (R' x 0) m).pos = deckLine (B 0) (m - g) := by
    intro m
    funext t
    have e : (B 0).pos t = deck 0 (deck g (Ray.logPath ⊤ (R x) t)) :=
      congrArg (deck 0) (N27_1.TurnShift.logPath_addIndex ⊤ (R x) g t)
    rw [hR0]
    change deck m (Ray.logPath ⊤ (R x) t) = (B 0).pos t + ((2 * π * (m - g : ℤ) : ℝ) : ℂ) * I
    rw [e]
    simp only [deck, fullTurn]
    push_cast
    ring
  -- a lift of a label in a gap, with its number `a`
  let In : ℂ → ℤ → Prop := fun v a =>
    (a = 0 ∧ v ∈ upSet (A 0).pos ∩ downSet (deckLine (B 0) 1)) ∨
      (a = -1 ∧ v ∈ upSet (B 0).pos ∩ downSet (A 0).pos)
  have inB : ∀ v a, In v a → v ∈ upSet (deckLine (B 0) 0) ∩ downSet (deckLine (B 0) (0 + 1)) := by
    intro v a hv
    rw [deckLine_zero, zero_add]
    rcases hv with ⟨-, hv1, hv2⟩ | ⟨-, hv1, hv2⟩
    · exact ⟨Above.up_subset hfb hfa h3 hv1, hv2⟩
    · exact ⟨hv1, Above.down_subset hfa hfb1 h4 hv2⟩
  have inA : ∀ v a, In v a → v ∈ upSet (deckLine (A 0) a) ∩ downSet (deckLine (A 0) (a + 1)) := by
    intro v a hv
    rcases hv with ⟨rfl, hv1, hv2⟩ | ⟨rfl, hv1, hv2⟩
    · rw [deckLine_zero, zero_add]
      exact ⟨hv1, Above.down_subset hfb1 hfa1 h2 hv2⟩
    · rw [show (-1 : ℤ) + 1 = 0 by norm_num, deckLine_zero]
      refine ⟨?_, hv2⟩
      rw [mem_up_deckLine]
      have h5 : v - ((2 * π * (-1 : ℤ) : ℝ) : ℂ) * I ∈ upSet (deckLine (B 0) 1) := by
        rw [mem_up_deckLine]
        have e : v - ((2 * π * (-1 : ℤ) : ℝ) : ℂ) * I - ((2 * π * (1 : ℤ) : ℝ) : ℂ) * I = v := by
          push_cast; ring
        rw [e]
        exact hv1
      exact Above.up_subset hfa hfb1 h1 h5
  have excl : ∀ v a a', In v a → In v a' → a = a' := by
    intro v a a' h h'
    rcases h with ⟨rfl, hv1, -⟩ | ⟨rfl, -, hv1⟩ <;>
      rcases h' with ⟨rfl, hv1', -⟩ | ⟨rfl, -, hv1'⟩
    · rfl
    · exact (Set.disjoint_left.1 (disjoint_up_down hfa) hv1 hv1').elim
    · exact (Set.disjoint_left.1 (disjoint_up_down hfa) hv1' hv1).elim
    · rfl
  -- the ports
  set q : ℕ → Fin 2 := fun j => port k (π/2) zz (L' x) j 0 with hq
  set p : ℕ → Fin 2 := fun j => port k (-π/2) zz (R' x) j 0 with hpp
  have hzz : ∀ i j : ℕ, i ≠ j → zz i ≠ zz j := fun i j hij h => hij (hdd.2 h)
  have armA : ∀ j, j ≠ 0 → ∀ u a, Complex.exp u + z = zz j → In u a →
      ∃ l, ArmTo (branches zz (L' x) j) z (A 0) u (a + (q j).val) l := by
    intro j hj u a hu' hin
    have hatt : (branches zz (L' x) j).attaches z
        (sheets (Seed.flow k 0 0) (π/2) (L' x 0)) (q j) := by
      rw [← hz0]
      exact Classical.epsilon_spec (p := attachesTo k (π/2) zz (L' x) j 0) (hports j 0 hj).1.exists
    exact arm _ z _ _ _ _ hatt hDA g a haA (inA u a hin)
      (show (planeBranch (zz j) (L' x j)).start = _ by rw [(hsL j).1, hu'])
  have armB : ∀ j, j ≠ 0 → ∀ u a, Complex.exp u + z = zz j → In u a →
      ∃ l, ArmTo (branches zz (R' x) j) z (B 0) u (p j).val l := by
    intro j hj u a hu' hin
    have hatt : (branches zz (R' x) j).attaches z
        (sheets (Seed.flow k 0 0) (-π/2) (R' x 0)) (p j) := by
      rw [← hz0]
      exact Classical.epsilon_spec (p := attachesTo k (-π/2) zz (R' x) j 0)
        (hports j 0 hj).2.exists
    have := arm _ z _ _ _ _ hatt hDB g 0 hbB (inB u a hin)
      (show (planeBranch (zz j) (R' x j)).start = _ by rw [(hsR j).1, hu'])
    rwa [zero_add] at this
  -- `p = 1 - q`
  have hir : ∀ i, ¬ leftOrder k zz (L' x) i i := hsd.1
  have htr : ∀ i j l, leftOrder k zz (L' x) i j → leftOrder k zz (L' x) j l →
      leftOrder k zz (L' x) i l := hsd.2.1
  have htot : ∀ i j, i ≠ j → leftOrder k zz (L' x) i j ∨ leftOrder k zz (L' x) j i := hsd.2.2.1
  have hl0 : ∀ i, i ≠ 0 → (leftOrder k zz (L' x) i 0 ↔ q i = 0) :=
    fun i hi => ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
  have hr0 : ∀ i, i ≠ 0 → (leftOrder k zz (L' x) i 0 ↔ p i = 1) := by
    intro i hi
    rw [hre]
    exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
  have hpq : ∀ i, i ≠ 0 → ((p i).val : ℤ) = 1 - (q i).val := by
    intro i hi
    have h := (hl0 i hi).symm.trans (hr0 i hi)
    have key : ∀ a b : Fin 2, (a = 0 ↔ b = 1) → (b.val : ℤ) = 1 - a.val := by decide
    exact key _ _ h
  -- the winding about `z`
  have main : ∀ i j, i ≠ 0 → j ≠ 0 → leftOrder k zz (L' x) i j → ∀ u v a b,
      Complex.exp u + z = zz i → Complex.exp v + z = zz j → In u a → In v b →
      a + (q i).val = b + (q j).val := by
    intro i j hi hj hr u v a b hu' hv' hin hin'
    have hij : i ≠ j := hr.1
    obtain ⟨α, hα⟩ := armA i hi u a hu' hin
    obtain ⟨β, hβ⟩ := armA j hj v b hv' hin'
    obtain ⟨γ, hγ⟩ := armB i hi u a hu' hin
    obtain ⟨δ, hδ⟩ := armB j hj v b hv' hin'
    have hsi : (branches zz (L' x) i).start = pt (zz i) := (hsL i).1
    have hsj : (branches zz (L' x) j).start = pt (zz j) := (hsL j).1
    have hti : (branches zz (R' x) i).start = pt (zz i) := (hsR i).1
    have htj : (branches zz (R' x) j).start = pt (zz j) := (hsR j).1
    have hne : pt (zz i) ≠ pt (zz j) := fun h => hzz i j hij (OnePoint.coe_injective h)
    have hw := winds_arms hal hbl (noStall_of_nontrivial (hsL i).2)
      (noStall_of_nontrivial (hsL j).2) (noStall_of_nontrivial (hsR i).2)
      (noStall_of_nontrivial (hsR j).2) hα hβ hγ hδ (fun h => hne (hsi.symm.trans (h.trans hsj)))
      (fun h => hne.symm (htj.symm.trans (h.trans hti))) (hmL i j (hzz i j hij))
      (hmR j i (hzz j i hij.symm)) (hsi.trans hti.symm) (hsj.trans htj.symm)
    have hw' := (hwind i j 0 hr hi hj).2
    rw [hz0] at hw'
    have hn := windsP_unique hw hw'
    have h0j : leftOrder k zz (L' x) 0 j ↔ q j ≠ 0 := by
      constructor
      · intro h h'
        exact hir 0 (htr 0 j 0 h ((hl0 j hj).2 h'))
      · intro h
        exact (htot 0 j (Ne.symm hj)).resolve_right fun h' => h ((hl0 j hj).1 h')
    have hbad : ¬ (q i ≠ 0 ∧ q j = 0) := by
      rintro ⟨h5, h6⟩
      have h7 : leftOrder k zz (L' x) 0 i :=
        (htot 0 i (Ne.symm hi)).resolve_right fun h' => h5 ((hl0 i hi).1 h')
      exact (h0j.1 (htr 0 i j h7 hr)) h6
    simp only [hl0 i hi, h0j] at hn
    rw [hpq i hi, hpq j hj] at hn
    have key : ∀ s t : Fin 2, ¬ (s ≠ 0 ∧ t = 0) → ∀ a b : ℤ,
        a + s.val - (b + t.val) + (1 - t.val - (1 - s.val))
          = (if s = 0 ∧ t ≠ 0 then -1 else 0) → a + s.val = b + t.val := by
      intro s t hst a b h
      fin_cases s <;> fin_cases t <;> simp at h hst ⊢ <;> omega
    exact key _ _ hbad a b hn
  have all : ∀ i j, i ≠ 0 → j ≠ 0 → ∀ u v a b,
      Complex.exp u + z = zz i → Complex.exp v + z = zz j → In u a → In v b →
      a + (q i).val = b + (q j).val := by
    intro i j hi hj u v a b hu' hv' hin hin'
    by_cases hij : i = j
    · subst hij
      have huv : u = v := gap_unique hDB 0 (inB u a hin) (inB v b hin')
        (add_right_cancel (hu'.trans hv'.symm))
      subst huv
      rw [excl u a b hin hin']
    rcases htot i j hij with hr | hr
    · exact main i j hi hj hr u v a b hu' hv' hin hin'
    · exact (main j i hj hi hr v u b a hv' hu' hin' hin).symm
  have toIn : ∀ u : ℂ, (u ∈ (A 0).gapRegion (B 1) → In u 0) ∧
      (u ∈ (B 0).gapRegion (A 0) → In u (-1)) := by
    intro u
    refine ⟨fun h => Or.inl ⟨rfl, ?_⟩, fun h => Or.inr ⟨rfl, h⟩⟩
    have h' : u ∈ upSet (A 0).pos ∩ downSet (B 1).pos := h
    rwa [hB1] at h'
  by_cases hex : ∃ j, j ≠ 0 ∧ ∃ u a, Complex.exp u + z = zz j ∧ In u a
  · obtain ⟨j0, hj0, u0, a0, hu0, hin0⟩ := hex
    refine ⟨a0 + (q j0).val, fun j hj u hu' => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have := all j j0 hj hj0 u u0 0 a0 hu' hu0 ((toIn u).1 h) hin0
      rw [zero_add] at this
      exact this
    · have := all j j0 hj hj0 u u0 (-1) a0 hu' hu0 ((toIn u).2 h) hin0
      rw [neg_add_eq_sub] at this
      exact this
  · refine ⟨0, fun j hj u hu' => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (hex ⟨j, hj, u, 0, hu', (toIn u).1 h⟩).elim
    · exact (hex ⟨j, hj, u, -1, hu', (toIn u).2 h⟩).elim

end IGBlueprint.Lib.N34_4
