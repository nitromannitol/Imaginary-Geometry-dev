import IGBlueprint.Lib.N34_4Ports
import IGBlueprint.Lib.N34_4Labels
import IGBlueprint.Lib.N34_4Lifts
import IGBlueprint.Lib.N34_4RoomDefs
import IGBlueprint.Lib.N34_3_Future

/-! 34.4 `orientation_band`, assembled. Two inputs remain as hypotheses: the traces of the two
branches at `z` (`htr`), and the constancy of `cell + port` over the labels (`hwalk`), which is the
winding number of the lifted walk. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

/-- A point between two consecutive translates of a line lies on no translate. -/
lemma notMem_deckLines {a c : Passage} (hs : DeckPair a c) {u : ℂ} (m : ℤ)
    (h1 : u ∈ upSet (deckLine a m)) (h2 : u ∈ downSet (deckLine a (m + 1))) (j : ℤ) :
    u ∉ range (deckLine a j) := by
  intro hj
  have hf := proper_deckLine hs.line j
  have hcl := hf.sides'.2.2.2.2.2.2.2.2 hj
  rcases le_or_gt (m + 1) j with h | h
  · have hsub := closure_mono (above_deck_le hs h).1
    exact Set.disjoint_left.1
      ((disjoint_up_down (proper_deckLine hs.line (m + 1))).symm.closure_right
        (proper_deckLine hs.line (m + 1)).sides.2.1) h2 (hsub hcl.1)
  · have h' : j ≤ m := by omega
    have hsub := closure_mono (above_deck_le hs h').2
    exact Set.disjoint_left.1
      ((disjoint_up_down (proper_deckLine hs.line m)).closure_right
        (proper_deckLine hs.line m).sides.1) h1 (hsub hcl.2)

/-- The two wall lines and their first turns cut the plane into the two gaps. -/
theorem exp_gaps (a b : Passage) (ha : a.line) (hb : b.line) (z : ℂ)
    (h1 : Above a.pos (deckLine b 1)) (h2 : Above (deckLine b 1) (deckLine a 1))
    (h3 : Above b.pos a.pos) :
    let G₁ := upSet a.pos ∩ downSet (deckLine b 1)
    let G₂ := upSet b.pos ∩ downSet a.pos
    let T : Set ℂ := insert z (range (fun t => Complex.exp (a.pos t) + z) ∪
      range (fun t => Complex.exp (b.pos t) + z))
    (fun u => Complex.exp u + z) '' G₁ ∪ (fun u => Complex.exp u + z) '' G₂ = Tᶜ ∧
      Disjoint ((fun u => Complex.exp u + z) '' G₁) ((fun u => Complex.exp u + z) '' G₂) := by
  intro G₁ G₂ T
  have hfa := properLine_of_line ha
  have hfb := properLine_of_line hb
  have hfa1 := proper_deckLine ha 1
  have hfb1 := proper_deckLine hb 1
  have haa : Above a.pos (deckLine a 1) :=
    Above.trans hfa hfb1 h1 h2
  have hbb : Above b.pos (deckLine b 1) :=
    Above.trans hfb hfa h3 h1
  have hA : DeckPair a ⟨a.I, deckLine a 1, a.arg, a.offset⟩ := ⟨ha, rfl, haa⟩
  have hB : DeckPair b ⟨b.I, deckLine b 1, b.arg, b.offset⟩ := ⟨hb, rfl, hbb⟩
  have hexp : ∀ (u : ℂ) (j : ℤ),
      Complex.exp (u + ((2 * π * j : ℝ) : ℂ) * I) = Complex.exp u := by
    intro u j
    have e : ((2 * π * j : ℝ) : ℂ) * I = (j : ℂ) * (2 * π * I) := by push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsame : ∀ u v : ℂ, Complex.exp u = Complex.exp v →
      ∃ j : ℤ, u = v + ((2 * π * j : ℝ) : ℂ) * I := by
    intro u v h
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    exact ⟨j, by rw [hj]; push_cast; ring⟩
  -- the gaps avoid all translates
  have hoff : ∀ u ∈ G₁ ∪ G₂, (∀ j, u ∉ range (deckLine a j)) ∧
      ∀ j, u ∉ range (deckLine b j) := by
    rintro u (⟨hu1, hu2⟩ | ⟨hu1, hu2⟩)
    · refine ⟨notMem_deckLines hA 0 ?_ ?_, notMem_deckLines hB 0 ?_ ?_⟩
      · rwa [deckLine_zero]
      · exact Above.down_subset hfb1 hfa1 h2 hu2
      · rw [deckLine_zero]
        exact Above.up_subset hfb hfa h3 hu1
      · exact hu2
    · refine ⟨notMem_deckLines hA (-1) ?_ ?_, notMem_deckLines hB 0 ?_ ?_⟩
      · rw [mem_up_deckLine]
        have h4 : u - ((2 * π * (-1 : ℤ) : ℝ) : ℂ) * I ∈ upSet (deckLine b 1) := by
          rw [mem_up_deckLine]
          have e : u - ((2 * π * (-1 : ℤ) : ℝ) : ℂ) * I - ((2 * π * (1 : ℤ) : ℝ) : ℂ) * I = u := by
            push_cast; ring
          rw [e]
          exact hu1
        exact Above.up_subset hfa hfb1 h1 h4
      · rw [show (-1 : ℤ) + 1 = 0 by ring, deckLine_zero]
        exact hu2
      · rwa [deckLine_zero]
      · exact Above.down_subset hfa hfb1 h1 hu2
  refine ⟨Subset.antisymm ?_ ?_, ?_⟩
  · intro w hw hT
    have key : ∀ u ∈ G₁ ∪ G₂, Complex.exp u + z ∉ T := by
      intro u hu hmem
      rcases hmem with h | ⟨t, ht⟩ | ⟨t, ht⟩
      · exact Complex.exp_ne_zero u (by linear_combination h)
      · obtain ⟨j, hj⟩ := hsame _ _ (add_right_cancel ht : Complex.exp (a.pos t) = Complex.exp u)
        refine (hoff u hu).1 (-j) ⟨t, ?_⟩
        simp only [deckLine]
        rw [hj]
        push_cast
        ring
      · obtain ⟨j, hj⟩ := hsame _ _ (add_right_cancel ht : Complex.exp (b.pos t) = Complex.exp u)
        refine (hoff u hu).2 (-j) ⟨t, ?_⟩
        simp only [deckLine]
        rw [hj]
        push_cast
        ring
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact key u (Or.inl hu) hT
    · exact key u (Or.inr hu) hT
  · intro w hw
    have hwz : w - z ≠ 0 := sub_ne_zero.2 fun h => hw (Or.inl h)
    set u0 := Complex.log (w - z) with hu0
    have he : Complex.exp u0 + z = w := by rw [hu0, Complex.exp_log hwz]; ring
    have hza : ∀ j, u0 ∉ range (deckLine a j) := by
      rintro j ⟨t, ht⟩
      refine hw (Or.inr (Or.inl ⟨t, ?_⟩))
      change Complex.exp (a.pos t) + z = w
      rw [← he, ← ht]
      simp only [deckLine]
      rw [hexp]
    have hzb : ∀ j, u0 ∉ range (deckLine b j) := by
      rintro j ⟨t, ht⟩
      refine hw (Or.inr (Or.inr ⟨t, ?_⟩))
      change Complex.exp (b.pos t) + z = w
      rw [← he, ← ht]
      simp only [deckLine]
      rw [hexp]
    obtain ⟨n, h⟩ := lift_to_gap a b ha hb u0 hza hzb
    have hen : Complex.exp (u0 - ((2 * π * n : ℝ) : ℂ) * I) + z = w := by
      have e : u0 - ((2 * π * n : ℝ) : ℂ) * I = u0 + ((2 * π * (-n : ℤ) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [e, hexp, he]
    rcases h with h | h
    · exact Or.inl ⟨_, h, hen⟩
    · exact Or.inr ⟨_, h, hen⟩
  · rw [disjoint_left]
    rintro w ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    obtain ⟨j, hj⟩ := hsame _ _ (add_right_cancel hvu : Complex.exp v = Complex.exp u).symm
    have h4 : u ∈ downSet (deckLine a j) := by
      rw [mem_down_deckLine]
      have e : u - ((2 * π * j : ℝ) : ℂ) * I = v := by rw [hj]; ring
      rw [e]
      exact hv.2
    have h5 : u ∈ upSet (deckLine b j) := by
      rw [mem_up_deckLine]
      have e : u - ((2 * π * j : ℝ) : ℂ) * I = v := by rw [hj]; ring
      rw [e]
      exact hv.1
    rcases le_or_gt j 0 with h | h
    · have h6 := (above_deck_le hA h).2 h4
      rw [deckLine_zero] at h6
      exact Set.disjoint_left.1 (disjoint_up_down hfa) hu.1 h6
    · have h' : (1:ℤ) ≤ j := by omega
      exact Set.disjoint_left.1 (disjoint_up_down hfb1) ((above_deck_le hB h').1 h5) hu.2

/-- The two open sides of the contour are disjoint and fill the complement of the branches. -/
theorem sides_compl {c : Contour} (hc : c.atArea) (z : ℂ) (A B : Curve)
    (hcb : c.commonBoundary z A B) (hpole : pole ∈ A.trace) :
    let S₁ := points (c.openSide z .left)
    let S₂ := points (c.openSide z .right)
    S₁ ∪ S₂ = (pt ⁻¹' (A.trace ∪ B.trace))ᶜ ∧ Disjoint S₁ S₂ := by
  intro S₁ S₂
  set T : Set ℂ := pt ⁻¹' (A.trace ∪ B.trace) with hT
  set K₁ : Set ℂ := pt ⁻¹' (c.side z .left).trace with hK1
  set K₂ : Set ℂ := pt ⁻¹' (c.side z .right).trace with hK2
  have hpre : ∀ F : Set Sph, pt ⁻¹' frontier F = frontier (pt ⁻¹' F) := fun F =>
    (OnePoint.isOpenEmbedding_coe.isOpenMap).preimage_frontier_eq_frontier_preimage
      OnePoint.continuous_coe F
  have hS : pt ⁻¹' insert pole (A.trace ∪ B.trace) = T := by
    ext w
    refine ⟨fun h => h.resolve_left (OnePoint.coe_ne_infty w), fun h => Or.inr h⟩
  have hfr : ∀ e, frontier (pt ⁻¹' (c.side z e).trace) = T := fun e => by
    rw [← hpre, hcb.2.1 e, hS]
  have h1 : S₁ = K₁ \ T := by
    change interior K₁ = K₁ \ T
    rw [← hfr .left, self_sdiff_frontier]
  have h2 : S₂ = K₂ \ T := by
    change interior K₂ = K₂ \ T
    rw [← hfr .right, self_sdiff_frontier]
  have hcover : K₁ ∪ K₂ = univ := by
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨t, rfl⟩ := hc.2.1 q
    rcases le_total t (c.through z) with h | h
    · exact Or.inl (mem_side_left hc.1 z h)
    · right
      change pt (c.η t) ∈ (c.side z .right).trace
      rw [side_trace hc.1 z .right]
      exact mem_sideRun_right c z h
  have hint : K₁ ∩ K₂ = T := by
    change pt ⁻¹' ((c.side z .left).trace ∩ (c.side z .right).trace) = T
    rw [hcb.2.2, hS]
  refine ⟨?_, ?_⟩
  · rw [h1, h2, ← union_sdiff_distrib, hcover, compl_eq_univ_sdiff]
  · rw [h1, h2, disjoint_left]
    rintro w ⟨hw1, hwT⟩ ⟨hw2, -⟩
    exact hwT (hint ▸ ⟨hw1, hw2⟩)

set_option maxHeartbeats 800000 in
/-- **orientation_band**, from the traces of the branches and the constancy of `cell + port`. -/
theorem orientation_of_walk (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3) (h32_1 : type_of% @IGBlueprint.n32_1)
    (h32_2 : type_of% @IGBlueprint.n32_2) (h32_3 : type_of% @IGBlueprint.n32_3)
    (hflow : flowing k) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hgood : (Seed.flow k 0 0).good) (hperp : (Seed.flow k 0 0).r = period k)
    (hlines : ∀ᵐ x ∂P, ∀ e, CellLines k (wallData L R x) e)
    (htr : ∀ᵐ x ∂P, (planeBranch z (L x)).trace = insert (pt z) (insert pole
        (range fun t => pt (Complex.exp (Ray.logPath ⊤ (L x).ground t) + z))) ∧
      (planeBranch z (R x)).trace = insert (pt z) (insert pole
        (range fun t => pt (Complex.exp (Ray.logPath ⊤ ((L x).companion (R x)) t) + z))))
    (hwalk : ∀ (zz : SeedList) (L' R' : Ω → Tree), zz 0 = z → distinctDense zz →
      (∀ x, L' x 0 = L x) → (∀ x, R' x 0 = R x) →
      planeSamples k (π/2) P zz h L' → planeSamples k (-π/2) P zz h R' →
      ∀ᵐ x ∂P, orderedCells k zz (L' x) (R' x) →
        let A := sheets (Seed.flow k 0 0) (π/2) (wallData L R x).1
        let B := sheets (Seed.flow k 0 0) (-π/2) (wallData L R x).2
        ∃ m : ℤ, ∀ j, j ≠ 0 → ∀ u : ℂ, Complex.exp u + z = zz j →
          (u ∈ (A 0).gapRegion (B 1) → ((port k (π/2) zz (L' x) j 0).val : ℤ) = m) ∧
          (u ∈ (B 0).gapRegion (A 0) → ((port k (π/2) zz (L' x) j 0).val : ℤ) - 1 = m)) :
    ∀ᵐ x ∂P,
      let p := Seed.flow k 0 0
      let A := sheets p (π/2) (wallData L R x).1
      let B := sheets p (-π/2) (wallData L R x).2
      (fun w => pt (Complex.exp w + z)) '' (A 0).gapRegion (B 1)
          = onSphere ((ordinaryContour k (h x)).openSide z .left) ∧
      (fun w => pt (Complex.exp w + z)) '' (B 0).gapRegion (A 0)
          = onSphere ((ordinaryContour k (h x)).openSide z .right) := by
  obtain ⟨zz, L', R', hz0, hdd, hL0, hR0, hsl, hsr, hlab⟩ :=
    label_sides k P z h L R h28_3 h32_1 h32_2 h32_3 hflow hp hl hr hgood hperp
  have hreal := (h32_2 k hflow).1.2 P zz h L' R' ⟨hdd, hsl, hsr⟩
  filter_upwards [hlab, hreal, hlines, htr, hwalk zz L' R' hz0 hdd hL0 hR0 hsl hsr]
    with x hx hre hln ht hw
  intro p A B
  obtain ⟨hoc, hcb, hports⟩ := hx
  obtain ⟨m, hm⟩ := hw hoc
  set c := ordinaryContour k (h x) with hc
  have hcc : c = planeContour k (reduceField (period k) (h x)) := rfl
  rw [← hcc] at hre
  have harea : c.atArea := hre.1
  set a := A 0 with haA
  set b := B 0 with hbB
  have hB1 : (B 1).pos = deckLine b 1 := by
    funext t
    change deck 1 (Ray.logPath ⊤ (wallData L R x).2 t)
      = deck 0 (Ray.logPath ⊤ (wallData L R x).2 t) + ((2 * π * (1 : ℤ) : ℝ) : ℂ) * I
    simp only [deck, fullTurn]
    push_cast
    ring
  have hapos : ∀ t, a.pos t = Ray.logPath ⊤ (L x).ground t := by
    intro t
    change deck 0 (Ray.logPath ⊤ (wallData L R x).1 t) = _
    simp [deck, wallData]
  have hbpos : ∀ t, b.pos t = Ray.logPath ⊤ ((L x).companion (R x)) t := by
    intro t
    change deck 0 (Ray.logPath ⊤ (wallData L R x).2 t) = _
    simp [deck, wallData]
  have hlft := hln .left
  have hrgt := hln .right
  change a.line ∧ (B 1).line ∧ Above a.pos (B 1).pos ∧ Above (B 1).pos (deckLine a 1) at hlft
  change b.line ∧ a.line ∧ Above b.pos a.pos ∧ Above a.pos (deckLine b 1) at hrgt
  obtain ⟨hal, -, -, h12⟩ := hlft
  obtain ⟨hbl, -, h3, h1⟩ := hrgt
  rw [hB1] at h12
  set f : ℂ → ℂ := fun u => Complex.exp u + z with hf
  set G₁ := upSet a.pos ∩ downSet (deckLine b 1) with hG1
  set G₂ := upSet b.pos ∩ downSet a.pos with hG2
  have hg1 : (A 0).gapRegion (B 1) = G₁ := by
    change upSet a.pos ∩ downSet (B 1).pos = G₁
    rw [hB1]
  have hg2 : (B 0).gapRegion (A 0) = G₂ := rfl
  obtain ⟨hun, hdis⟩ := exp_gaps a b hal hbl z h1 h12 h3
  set A' := planeBranch z (L x) with hA'
  set B' := planeBranch z (R x) with hB'
  have hpole : pole ∈ A'.trace := by
    rw [ht.1]
    exact Or.inr (Or.inl rfl)
  set T : Set ℂ := insert z (range (fun t => Complex.exp (a.pos t) + z) ∪
    range (fun t => Complex.exp (b.pos t) + z)) with hT
  have hmem : ∀ (g : ℝ → ℂ) (w : ℂ),
      pt w ∈ insert (pt z) (insert pole (range fun t => pt (Complex.exp (g t) + z))) ↔
        w = z ∨ w ∈ range fun t => Complex.exp (g t) + z := by
    intro g w
    constructor
    · rintro (h | h | ⟨t, h⟩)
      · exact Or.inl (OnePoint.coe_injective h)
      · exact absurd h (OnePoint.coe_ne_infty w)
      · exact Or.inr ⟨t, OnePoint.coe_injective h⟩
    · rintro (h | ⟨t, h⟩)
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inr ⟨t, congrArg pt h⟩)
  have hTT : pt ⁻¹' (A'.trace ∪ B'.trace) = T := by
    have ea : (fun t => Complex.exp (a.pos t) + z)
        = fun t => Complex.exp (Ray.logPath ⊤ (L x).ground t) + z := by
      funext t; rw [hapos]
    have eb : (fun t => Complex.exp (b.pos t) + z)
        = fun t => Complex.exp (Ray.logPath ⊤ ((L x).companion (R x)) t) + z := by
      funext t; rw [hbpos]
    ext w
    rw [hT, ea, eb, preimage_union, mem_union, mem_preimage, mem_preimage, ht.1, ht.2,
      hmem, hmem, mem_insert_iff, mem_union]
    exact or_or_distrib_left.symm
  obtain ⟨hSun, hSdis⟩ := sides_compl harea z A' B' hcb hpole
  rw [hTT] at hSun
  set S₁ := points (c.openSide z .left) with hS1
  set S₂ := points (c.openSide z .right) with hS2
  change f '' G₁ ∪ f '' G₂ = Tᶜ at hun
  have hS1o : IsOpen S₁ := (c.openSide z .left).isOpen
  have hS2o : IsOpen S₂ := (c.openSide z .right).isOpen
  have hzS : ∀ j, zz j ∈ S₁ ∪ S₂ → j ≠ 0 := by
    intro j hj h0
    rw [hSun, h0, hz0] at hj
    exact hj (Or.inl rfl)
  have hport : ∀ j, j ≠ 0 → ∀ u, f u = zz j →
      (u ∈ G₁ → ((port k (π/2) zz (L' x) j 0).val : ℤ) = m) ∧
      (u ∈ G₂ → ((port k (π/2) zz (L' x) j 0).val : ℤ) - 1 = m) := by
    intro j hj u hu
    have := hm j hj u hu
    rwa [hg1, hg2] at this
  have hleft : ∀ j, j ≠ 0 → zz j ∈ S₁ → port k (π/2) zz (L' x) j 0 = 0 := fun j hj hs =>
    ((hports j hj).1 ⟨zz j, hs, rfl⟩).1
  have hright : ∀ j, j ≠ 0 → zz j ∈ S₂ → port k (π/2) zz (L' x) j 0 = 1 := fun j hj hs =>
    ((hports j hj).2 ⟨zz j, hs, rfl⟩).1
  have hm0 : m = 0 := by
    have hne1 : S₁.Nonempty := by
      obtain ⟨t, -, ht'⟩ := dense_past harea z A' B' hcb
      exact ⟨_, ht'⟩
    have hne2 : S₂.Nonempty := by
      obtain ⟨t, -, ht'⟩ := dense_future harea z A' B' hcb (c.through z) (c.through z + 1)
        le_rfl (by linarith)
      exact ⟨_, ht'⟩
    have hval : ∀ j, j ≠ 0 → zz j ∈ S₁ ∪ S₂ →
        ((port k (π/2) zz (L' x) j 0).val : ℤ) = m ∨
          ((port k (π/2) zz (L' x) j 0).val : ℤ) - 1 = m := by
      intro j hj hs
      have h' : zz j ∈ f '' G₁ ∪ f '' G₂ := by rw [hun, ← hSun]; exact hs
      rcases h' with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
      · exact Or.inl ((hport j hj u e).1 hu)
      · exact Or.inr ((hport j hj u e).2 hu)
    obtain ⟨j, hj⟩ := hdd.1.exists_mem_open hS1o hne1
    obtain ⟨l, hl'⟩ := hdd.1.exists_mem_open hS2o hne2
    have hj0 := hzS j (Or.inl hj)
    have hl0 := hzS l (Or.inr hl')
    have e1 := hval j hj0 (Or.inl hj)
    have e2 := hval l hl0 (Or.inr hl')
    rw [hleft j hj0 hj] at e1
    rw [hright l hl0 hl'] at e2
    simp at e1 e2
    omega
  have hopen : ∀ G : Set ℂ, IsOpen G → IsOpen (f '' G) := fun G hG =>
    ((Homeomorph.addRight z).isOpenMap.comp Complex.isOpenMap_exp) G hG
  have hG1o : IsOpen G₁ :=
    (properLine_of_line hal).sides.1.inter (proper_deckLine hbl 1).sides.2.1
  have hG2o : IsOpen G₂ :=
    (properLine_of_line hbl).sides.1.inter (properLine_of_line hal).sides.2.1
  have key := sides_of_dense (hopen _ hG1o) (hopen _ hG2o) hS1o hS2o hSdis
    (by rw [hun, hSun]) hdd.1 (by
      rintro y ⟨⟨j, rfl⟩, u, hu, e⟩
      have hy : zz j ∈ S₁ ∪ S₂ := by rw [hSun, ← hun]; exact Or.inl ⟨u, hu, e⟩
      have hj := hzS j hy
      refine hy.resolve_right fun h2 => ?_
      have := (hport j hj u e).1 hu
      rw [hright j hj h2, hm0] at this
      simp at this) (by
      rintro y ⟨⟨j, rfl⟩, u, hu, e⟩
      have hy : zz j ∈ S₁ ∪ S₂ := by rw [hSun, ← hun]; exact Or.inr ⟨u, hu, e⟩
      have hj := hzS j hy
      refine hy.resolve_left fun h2 => ?_
      have := (hport j hj u e).2 hu
      rw [hleft j hj h2, hm0] at this
      simp at this)
  have himg : ∀ G : Set ℂ, (fun w => pt (Complex.exp w + z)) '' G = pt '' (f '' G) := fun G => by
    rw [image_image]
  refine ⟨?_, ?_⟩
  · rw [hg1, himg, key.1]
    rfl
  · rw [hg2, himg, key.2]
    rfl

end IGBlueprint.Lib.N34_4
