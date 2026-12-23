import IGBlueprint.Lib.N11_4Rdd2Defs
import IGBlueprint.Lib.N11_4Rdd2Sep
import IGBlueprint.Lib.N11_4Rdd2Ana

/-! # Node 11.4: `MidPart` from its version with an ANALYTIC good set

`MidPartA` is `MidPart` with a good set `G` which is only `Ana` (the projection of a Borel set, `N11_4Rdd2Ana`): a set described by "there
is a stage, a time, a law, ... with". `midPart_of_ana : MidPartA Adm k p → MidPart Adm k p`. The Borel set is found by
`exists_hull`, since the relation `matchEnds` is analytic (`ana_matchEnds`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Geo

/-- `MidData` with an analytic good set. -/
structure MidDataA where
  R : Kernel (Walks × Curve) Curve
  g : (Rec × Curve) × Curve → ℝ
  G : Set ((Rec × Curve) × Curve)
  fin : IsFiniteKernel R
  meas : Measurable g
  ana : Ana G

attribute [instance] MidDataA.fin

/-- `MidHolds` with the good set `G`. -/
structure MidHoldsA {A : Scheme} (Q : MidDataA) (C : Copy A) (p : Profile) (k L D : ℝ) (J₀ J₁ : Junction) (D₀ D₁ M : ℝ) :
    Prop where
  bdd : ∀ z ∈ Q.G, |Q.g z| ≤ M
  law : ∀ w ∈ live C p k L D, ∀ᵐ u ∂frLaw k p J₀ D₀ w,
    midLaw k p J₀ J₁ D₀ D₁ w u = weight (Q.R ((recEnds C p L D w).1, (box₀ J₀).box.crossing u))
      fun m => Real.exp (Q.g ((recEnds C p L D w, u), m))
  full : ∀ w ∈ live C p k L D, ∀ᵐ u ∂frLaw k p J₀ D₀ w,
    ∀ᵐ m ∂Q.R ((recEnds C p L D w).1, (box₀ J₀).box.crossing u), ((recEnds C p L D w, u), m) ∈ Q.G

/-- `MidNear` with the good set `G`. -/
def MidNearA {A : Scheme} (Q : MidDataA) (C : Copy A) (p : Profile) (L D : ℝ) (J₀ : Junction) (D₀ R ε : ℝ) : Prop :=
  ∀ (S S' : Walks) (b : WalkEnds) (u m m' : Curve), (((S, b), u), m) ∈ Q.G → (((S', b), u), m') ∈ Q.G →
    C.matchEnds p L D R (S, glue J₀ D₀ ((box₀ J₀).box.crossing u, m)) (S', glue J₀ D₀ ((box₀ J₀).box.crossing u, m')) →
    |Q.g (((S, b), u), m) - Q.g (((S', b), u), m')| ≤ ε

/-- **The middle of the redrawn chord, with an analytic good set.** -/
def MidPartA (Adm : Profile → ℝ → Scheme → Prop) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A J₀ J₁ →
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → MidDataA), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → MidHoldsA (Q C D) C p k L D J₀ J₁ D₀ D₁ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
        p.clearEnds (D - 2*R) → MidNearA (Q C D) C p L D J₀ D₀ R ε

/-! ### `matchEnds` gets weaker with less depth -/

theorem near_anti (e : End) {a b : ℝ} (h : a ≤ b) : e.near b ⊆ e.near a := by
  intro z hz
  rcases hz with hz | ⟨h1, h2⟩
  · exact Or.inl hz
  · exact Or.inr ⟨h1, lt_of_lt_of_le h2 (by linarith)⟩

theorem sameEnd_anti {Z Z' : Region} (h : Z ⊆ Z') {c d : Curve} (H : SameEndVisits Z' c d) : SameEndVisits Z c d := by
  obtain ⟨a, h1, h2, h3, h4⟩ := H
  exact ⟨a, h1, h2, h3.mono_right h, h4.mono_right h⟩

theorem unint_anti {w : Walks} {p : Profile} {e : End} {a b : ℝ} (h : a ≤ b) (H : w.uninterrupted p e a) : w.uninterrupted p e b := by
  have hZ := near_anti e h
  intro s
  obtain ⟨h1, h2, h3, h4⟩ := H s
  refine ⟨fun hu => sameEnd_anti hZ (h1 hu), fun hu => ?_, fun hu => sameEnd_anti hZ (h3 hu), fun hu => ?_⟩
  · obtain ⟨a1, d, a2, a3, a4⟩ := h2 hu
    exact ⟨(inter_subset_inter_right _ hZ).trans a1, d, a2, a3, a4.mono_right hZ⟩
  · obtain ⟨d, a2, a3, a4⟩ := h4 hu
    exact ⟨d, a2, a3, a4.mono_right hZ⟩

theorem ordered_anti {Z Z' : Region} (h : Z ⊆ Z') {c d : Curve} (H : OrderedMatch Z' c d) : OrderedMatch Z c d := by
  obtain ⟨u, hu⟩ := H
  exact ⟨u, fun t ht => hu t (ht.imp (fun x => h x) fun x => h x)⟩

theorem matchEnds_anti {A : Scheme} {C : Copy A} {p : Profile} {L D R R' : ℝ} (h : R ≤ R') {z t : Output}
    (H : C.matchEnds p L D R' z t) : C.matchEnds p L D R z t := by
  intro e
  obtain ⟨h1, h2, h3, h4⟩ := H e
  have hs : C.shieldHeight L D e - R' ≤ C.shieldHeight L D e - R := by linarith
  exact ⟨fun s i => ordered_anti (near_anti e hs) (h1 s i), unint_anti hs h2, unint_anti hs h3,
    ordered_anti (near_anti e (by linarith)) h4⟩

/-- The heights at the two junctions are determined by the copy. -/
theorem Tied.unique {A : Scheme} {p : Profile} {L : ℝ} {J₀ J₁ : Junction} {C : Copy A} {D D₀ D₁ D₀' D₁' : ℝ}
    (h : Tied p L J₀ J₁ C D D₀ D₁) (h' : Tied p L J₀ J₁ C D D₀' D₁') : D₀ = D₀' := by
  have : h₀ J₀ D₀ = h₀ J₀ D₀' := h.hgt₀.symm.trans h'.hgt₀
  unfold h₀ at this
  linarith

/-! ### The Borel good set -/

/-- The label of the walks and of the middle in a point. -/
def outOf (J₀ : Junction) (D₀ : ℝ) (z : (Rec × Curve) × Curve) : Output := (z.1.1.1, glue J₀ D₀ ((box₀ J₀).box.crossing z.1.2, z.2))

/-- The pairs of points with the same missing ends and the same path whose labels match. -/
def rel {A : Scheme} (C : Copy A) (p : Profile) (L D : ℝ) (J₀ : Junction) (D₀ R : ℝ) :
    Set (((Rec × Curve) × Curve) × ((Rec × Curve) × Curve)) :=
  ({x | x.1.1.1.2 = x.2.1.1.2} ∩ {x | x.1.1.2 = x.2.1.2}) ∩
    (fun x => (outOf J₀ D₀ x.1, outOf J₀ D₀ x.2)) ⁻¹' {y : Output × Output | C.matchEnds p L D R y.1 y.2}

theorem ana_rel {A : Scheme} (C : Copy A) (p : Profile) (L D : ℝ) {J₀ : Junction} (hJ : (box₀ J₀).box.valid) (D₀ R : ℝ) :
    Ana (rel C p L D J₀ D₀ R) := by
  have mc : Measurable (box₀ J₀).box.crossing := N11_3Fin.meas_crossing hJ
  have mg : Measurable (glue J₀ D₀) :=
    CurveMeas.measurable_join.comp (((meas_zoom _ _).comp measurable_fst).prodMk measurable_snd)
  have mo : Measurable (outOf J₀ D₀) := (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (mg.comp ((mc.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  refine Ana.inter (MeasurableSet.ana ((measurableSet_eq_fun ?_ ?_).inter (measurableSet_eq_fun ?_ ?_)))
    ((ana_matchEnds C p L D R).preimage ((mo.comp measurable_fst).prodMk (mo.comp measurable_snd)))
  · exact measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  · exact measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  · exact measurable_snd.comp (measurable_fst.comp measurable_fst)
  · exact measurable_snd.comp (measurable_fst.comp measurable_snd)

/-- `exists_hull` in the words of `Ana`, on a standard Borel space. -/
theorem exists_hull_ana {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {G : Set Z} (hG : Ana G) {g : Z → ℝ}
    (hg : Measurable g) {r : ℕ → Set (Z × Z)} (hr : ∀ j, Ana (r j)) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j)
    (h : ∀ j, ∀ x ∈ G, ∀ y ∈ G, (x, y) ∈ r j → |g x - g y| ≤ ε j) :
    ∃ T : Set Z, MeasurableSet T ∧ G ⊆ T ∧ ∀ j, ∀ x ∈ T, ∀ y ∈ T, (x, y) ∈ r j → |g x - g y| ≤ 3 * ε j := by
  let _ := upgradeStandardBorel Z
  exact exists_hull hG.analyticSet hg (fun j => (hr j).analyticSet) hε h

/-- **`MidPart` from its version with an analytic good set.** -/
theorem midPart_of_ana {Adm : Profile → ℝ → Scheme → Prop} {k : ℝ} {p : Profile} (h : MidPartA Adm k p) : MidPart Adm k p := by
  filter_upwards [h] with L hL A hA J₀ J₁ hB
  obtain ⟨M, Dm, Q, hM, H, N⟩ := hL A hA J₀ J₁ hB
  have hv : (box₀ J₀).box.valid := (box_valid hB.ends.ok₀ (κ := .free) trivial).1
  choose ρ hρ using fun j : ℕ => eventually_atTop.1 (N (1/((j:ℝ)+1)) (by positivity))
  -- the log factor cut off at `M`
  let g' : Copy A → ℝ → (Rec × Curve) × Curve → ℝ := fun C D z => max (-M) (min M ((Q C D).g z))
  have hg' : ∀ C D, Measurable (g' C D) := fun C D => measurable_const.max (measurable_const.min (Q C D).meas)
  have heq : ∀ C D z, |(Q C D).g z| ≤ M → g' C D z = (Q C D).g z := fun C D z hz => by
    have := abs_le.1 hz
    show max (-M) (min M _) = _
    rw [min_eq_right this.2, max_eq_right this.1]
  have key : ∀ (C : Copy A) (D : ℝ), ∃ T : Set ((Rec × Curve) × Curve), MeasurableSet T ∧ (Q C D).G ⊆ T ∧
      ∀ (j : ℕ) (D₀ D₁ : ℝ), Dm ≤ D → Tied p L J₀ J₁ C D D₀ D₁ → p.clearEnds (D - 2*ρ j) →
        ∀ x ∈ T, ∀ y ∈ T, (x, y) ∈ rel C p L D J₀ D₀ (ρ j) → |g' C D x - g' C D y| ≤ 3 * (1/((j:ℝ)+1)) := by
    intro C D
    by_cases ht : Dm ≤ D ∧ ∃ D₀ D₁, Tied p L J₀ J₁ C D D₀ D₁
    · obtain ⟨hD, D₀, D₁, ht⟩ := ht
      have hb := (H C D D₀ D₁ hD ht).bdd
      obtain ⟨T, h1, h2, h3⟩ := exists_hull_ana (Q C D).ana (hg' C D)
        (r := fun j => {x | p.clearEnds (D - 2*ρ j) ∧ x ∈ rel C p L D J₀ D₀ (ρ j)}) (fun j => by
          by_cases hc : p.clearEnds (D - 2*ρ j)
          · simpa [hc] using ana_rel C p L D hv D₀ (ρ j)
          · simpa [hc] using (MeasurableSet.empty (α := ((Rec × Curve) × Curve) × ((Rec × Curve) × Curve))).ana)
        (ε := fun j => 1/((j:ℝ)+1)) (fun j => by positivity) (by
          rintro j ⟨⟨⟨S, b⟩, u⟩, m⟩ hx ⟨⟨⟨S', b'⟩, u'⟩, m'⟩ hy ⟨hc, ⟨h1, h2⟩, h3⟩
          obtain rfl : b = b' := h1
          obtain rfl : u = u' := h2
          rw [heq C D _ (hb _ hx), heq C D _ (hb _ hy)]
          exact hρ j (ρ j) le_rfl C D D₀ D₁ hD ht hc S S' b u m m' hx hy h3)
      refine ⟨T, h1, h2, fun j D₀' D₁' _ ht' hc x hx y hy hxy => h3 j x hx y hy ⟨hc, ?_⟩⟩
      rwa [ht.unique ht']
    · exact ⟨univ, MeasurableSet.univ, subset_univ _, fun j D₀ D₁ hD h => (ht ⟨hD, D₀, D₁, h⟩).elim⟩
  choose T m1 m2 m3 using key
  refine ⟨M, Dm, fun C D => ⟨(Q C D).R, g' C D, T C D, (Q C D).fin, hg' C D, m1 C D⟩, hM, fun C D D₀ D₁ hD ht => ?_, fun ε hε => ?_⟩
  · obtain ⟨hb, hl, hf⟩ := H C D D₀ D₁ hD ht
    refine ⟨fun z => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, fun w hw => ?_, fun w hw => ?_⟩
    · filter_upwards [hl w hw, hf w hw] with u h1 h2
      rw [h1]
      unfold weight
      refine withDensity_congr_ae ?_
      filter_upwards [h2] with m hm
      show ENNReal.ofReal (Real.exp ((Q C D).g _)) = ENNReal.ofReal (Real.exp (g' C D _))
      rw [heq C D _ (hb _ hm)]
    · exact (hf w hw).mono fun u hu => hu.mono fun m hm => m2 C D hm
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε/3 by positivity)
    filter_upwards [eventually_ge_atTop (ρ j)] with R hR C D D₀ D₁ hD ht hc S S' b u m m' hx hy hm
    have hc' : p.clearEnds (D - 2*ρ j) := ⟨hc.1.trans_le (by linarith), fun s i => (hc.2 s i).trans_le (by linarith)⟩
    have := m3 C D j D₀ D₁ hD ht hc' _ hx _ hy ⟨⟨rfl, rfl⟩, matchEnds_anti hR hm⟩
    exact this.trans (by linarith)

end IGBlueprint.Lib.N11_4Rdd2
