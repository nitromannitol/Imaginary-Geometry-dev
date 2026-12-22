import IGBlueprint.Lib.Stm32_1
import IGBlueprint.S32OrderData
import IGBlueprint.Lib.N32_1FinDefs
import IGBlueprint.Lib.N31_6Fin
import IGBlueprint.Lib.N31_2FinNet

/-!
# Node 32.1: the assembly from the steps

`cells_of_world`: deterministic, the frozen `orderedCells` from the steps of `N32_1FinDefs`.
`n32_1_asm`: the frozen statement of 32.1 from the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N31_2Fin (Nets)

/-- The winding number is unique. -/
theorem winds_unique {c : Curve} {a : ℂ} {m n : ℤ} (hm : c.winds a m) (hn : c.winds a n) : m = n := by
  obtain ⟨-, -, α, hα, h1, h2⟩ := hm
  obtain ⟨-, -, β, hβ, h3, h4⟩ := hn
  have h5 := N29_1.arg_lifts_sub_const (A := unitInterval) isPreconnected_Icc hα hβ (fun t ht => ⟨h1 t ht, h3 t ht⟩)
    (s := 0) (t := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have h6 : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have h7 : (m : ℝ) = n := mul_right_cancel₀ h6.ne' (by linarith)
  exact_mod_cast h7

/-- The frozen attachments in the notation of this folder. -/
theorem attachesTo_iff {z : ℕ → ℂ} {L : ℕ → Ray} {e : ℂ → PlaneRay} {J : ℕ → ℤ} (k θ : ℝ)
    (hn : ∀ i, Nice (e (z i))) (hL : ∀ i, L i = ((e (z i)).addIndex (J i)).sequence) (i j : ℕ) (q : Fin 2) :
    attachesTo k θ z L i j q ↔ Idx e (J j) (z i) (z j) q := by
  unfold attachesTo branches planeBranch
  rw [hL i, (hn i).limitPath, hL j]
  exact attaches_iff (hn j) _ _ _ _ _

theorem port_eq_iff {z : ℕ → ℂ} {L : ℕ → Ray} {e : ℂ → PlaneRay} {J : ℕ → ℤ} (k θ : ℝ)
    (hn : ∀ i, Nice (e (z i))) (hL : ∀ i, L i = ((e (z i)).addIndex (J i)).sequence) {i j : ℕ}
    (hs : (∀ c q, Idx e c (z i) (z j) q ↔ Idx e 0 (z i) (z j) q) ∧ ∃! q, Idx e 0 (z i) (z j) q) :
    (∃! q, attachesTo k θ z L i j q) ∧ ∀ q, port k θ z L i j = q ↔ Idx e 0 (z i) (z j) q := by
  have h1 : ∀ q, attachesTo k θ z L i j q ↔ Idx e 0 (z i) (z j) q := fun q =>
    (attachesTo_iff k θ hn hL i j q).trans (hs.1 _ _)
  have h2 : ∃! q, attachesTo k θ z L i j q := by simpa only [h1] using hs.2
  have h3 : attachesTo k θ z L i j (port k θ z L i j) := Classical.epsilon_spec h2.exists
  exact ⟨h2, fun q => ⟨fun h => (h1 q).1 (h ▸ h3), fun h => h2.unique h3 ((h1 q).2 h)⟩⟩

section Cells

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {z : ℕ → ℂ} {L R : ℕ → Ray} {J J' : ℕ → ℤ}

/-- The left order of the frozen statement. -/
theorem leftOrder_eq (h3 : ShiftStep) (W : World k e e' S) (hz : Function.Injective z) (hS : range z ⊆ S)
    (hL : ∀ i, L i = ((e (z i)).addIndex (J i)).sequence) :
    leftOrder k z L = fun i j => Lt e (z i) (z j) := by
  have hm : ∀ i, z i ∈ S := fun i => hS (mem_range_self i)
  funext i j
  refine propext (and_congr hz.ne_iff.symm Iff.rfl |>.trans (and_congr_right fun hij => ?_))
  exact (port_eq_iff k (π / 2) (fun i => W.nL _ (hm i)) hL (h3 k e e' S W _ (hm i) _ (hm j) hij)).2 0

theorem World.swap (W : World k e e' S) : World k e' e S where
  flow := W.flow
  nL := W.nR
  nR := W.nL
  alt := fun u hu => by
    obtain ⟨d, hd⟩ := W.alt u hu
    refine ⟨1 - d, fun m => ?_⟩
    have h1 := (hd (m - d)).2
    have h2 := (hd (m + 1 - d)).1
    rw [show m - d + d = m by ring] at h1
    rw [show m + 1 - d + d = m + 1 by ring] at h2
    rw [show m + (1 - d) = m - d + 1 by ring]
    refine ⟨h1, ?_⟩
    rwa [show m - d + 1 = m + 1 - d by ring]
  cL := W.cR
  cR := W.cL
  oL := W.oR
  oR := W.oL
  neL := W.neR
  neR := W.neL
  mL := W.mR
  mR := W.mL

open scoped Classical in
/-- **The frozen `orderedCells`** from the deterministic steps. -/
theorem cells_of_world (h1 : AntiStep) (h2 : TransStep) (h3 : ShiftStep) (h4 : RightStep) (h5 : BetweenStep)
    (h6 : FarStep) (h7 : WindStep) (h8 : BoundStep) (h9 : BracketStep) (W : World k e e' S)
    (hz : distinctDense z) (hS : S = range z ∪ dyadicSeeds ⊤) (nL : Nets (pth e)) (nR : Nets (pth e'))
    (hL : ∀ i, L i = ((e (z i)).addIndex (J i)).sequence)
    (hR : ∀ i, R i = ((e' (z i)).addIndex (J' i)).sequence) : orderedCells k z L R := by
  have hrS : range z ⊆ S := hS ▸ subset_union_left
  have hm : ∀ i, z i ∈ S := fun i => hrS (mem_range_self i)
  have hne : ∀ {i j}, i ≠ j → z i ≠ z j := fun h => hz.2.ne h
  have nzL : ∀ i, Nice (e (z i)) := fun i => W.nL _ (hm i)
  have nzR : ∀ i, Nice (e' (z i)) := fun i => W.nR _ (hm i)
  have hA := fun i j (h : i ≠ j) => h1 k e e' S W _ (hm i) _ (hm j) (hne h)
  have hT := fun i j l => h2 k e e' S W _ (hm i) _ (hm j) _ (hm l)
  have pL := fun i j (h : i ≠ j) => port_eq_iff k (π / 2) nzL hL (h3 k e e' S W _ (hm i) _ (hm j) (hne h))
  have pR := fun i j (h : i ≠ j) => port_eq_iff k (-π / 2) nzR hR (h3 k e' e S W.swap _ (hm i) _ (hm j) (hne h))
  have eL := leftOrder_eq h3 W hz.2 hrS hL
  unfold orderedCells
  rw [eL]
  refine ⟨⟨fun i h => h.1 rfl, hT, fun i j hij => ?_, fun i j h => ?_, fun i => ?_⟩, ⟨fun i j h => ?_, fun o t ht => ?_⟩, ?_,
    fun i j hij => ⟨(pL i j hij).1, (pR i j hij).1⟩, fun i j l h hil hjl => ?_⟩
  · by_cases h : Lt e (z i) (z j)
    · exact Or.inl h
    · exact Or.inr (not_not.1 fun h' => h ((hA i j hij).2 h'))
  · obtain ⟨_, ⟨l, rfl⟩, h10, h11⟩ := h5 k e e' S W (range z) hrS hz.1 _ (hm i) _ (hm j) h
    exact ⟨l, h10, h11⟩
  · obtain ⟨_, ⟨j, rfl⟩, _, ⟨l, rfl⟩, -, -, h10, h11⟩ := h6 k e e' S W (range z) hrS hz.1 _ (hm i) 0
    exact ⟨j, l, h10, h11⟩
  · refine (h8 k e e' S W _ (hm i) _ (hm j) h).subset ?_
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨hm l, hl⟩
  · obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h10, h11⟩ := h9 k e e' S W (hS ▸ subset_union_right) nL nR (range z) hrS hz.1 o t ht
    exact ⟨i, j, h10, fun l hl => h11 _ (hm l) hl⟩
  · funext i j
    refine propext ⟨fun h => ⟨fun hij => h.1 (congrArg z hij), ?_⟩, fun h => ?_⟩
    · have hij : i ≠ j := fun hij => h.1 (congrArg z hij)
      exact ((pR i j hij).2 1).2 ((h4 k e e' S W _ (hm i) _ (hm j) (hne hij)).2 h)
    · exact (h4 k e e' S W _ (hm i) _ (hm j) (hne h.1)).1 (((pR i j h.1).2 1).1 h.2)
  · obtain ⟨h10, h11⟩ := h7 k e e' S W _ (hm i) _ (hm j) _ (hm l) h.1 (hne hil) (hne hjl)
    have hw : walkAround z L R i j = wlk e e' (z i) (z j) := by
      unfold walkAround treeJoin branches planeBranch wlk
      rw [hL i, hL j, hR i, hR j, (nzL i).limitPath, (nzL j).limitPath, (nzR i).limitPath, (nzR j).limitPath]
    show z l ∉ (walkAround z L R i j).finiteTrace ∧ (walkAround z L R i j).winds (z l) _
    rw [hw]
    refine ⟨h10, ?_⟩
    convert h11 using 1
    by_cases h12 : Lt e (z i) (z l) <;> by_cases h13 : Lt e (z j) (z l)
    · have h14 := (hA j l hjl).1 h13
      simp [h12, h13, h14]
    · have h14 : Lt e (z l) (z j) := not_not.1 fun h => h13 ((hA j l hjl).2 h)
      simp [h12, h13, h14]
    · exact absurd (hT _ _ _ h h13) h12
    · simp [h12, h13]

open scoped Classical in
/-- The order from the winding of the walks. -/
theorem code_eq (h1 : AntiStep) (h2 : TransStep) (h3 : ShiftStep) (h5 : BetweenStep) (h7 : WindStep)
    (W : World k e e' S) (hz : distinctDense z) (hrS : range z ⊆ S)
    (hL : ∀ i, L i = ((e (z i)).addIndex (J i)).sequence)
    (hR : ∀ i, R i = ((e' (z i)).addIndex (J' i)).sequence) :
    orderCode (leftOrder k z L) = code z (geometries ⊤ z L) (geometries ⊤ z R) := by
  have hm : ∀ i, z i ∈ S := fun i => hrS (mem_range_self i)
  have hne : ∀ {i j}, i ≠ j → z i ≠ z j := fun h => hz.2.ne h
  have hA := fun i j (h : i ≠ j) => h1 k e e' S W _ (hm i) _ (hm j) (hne h)
  have hT := fun i j l => h2 k e e' S W _ (hm i) _ (hm j) _ (hm l)
  have lL : ∀ i, lim (geometries ⊤ z L) i = cv e (z i) := fun i => by
    show Ray.limitPath ⊤ (z i) (L i) = _
    rw [hL i]; exact (W.nL _ (hm i)).limitPath _ _
  have lR : ∀ i, lim (geometries ⊤ z R) i = cv e' (z i) := fun i => by
    show Ray.limitPath ⊤ (z i) (R i) = _
    rw [hR i]; exact (W.nR _ (hm i)).limitPath _ _
  rw [leftOrder_eq h3 W hz.2 hrS hL]
  funext i j
  unfold orderCode code
  rw [decide_eq_decide]
  simp only [lL, lR]
  have hw : ∀ a, a ≠ i → a ≠ j → i ≠ j → (wlk e e' (z i) (z j)).winds (z a)
      ((if Lt e (z i) (z a) then 0 else 1) - if Lt e (z j) (z a) then 0 else 1) := fun a hai haj hij =>
    (h7 k e e' S W _ (hm i) _ (hm j) _ (hm a) (hne hij) (hne hai.symm) (hne haj.symm)).2
  constructor
  · intro h
    have hij : i ≠ j := fun hij => h.1 (congrArg z hij)
    obtain ⟨_, ⟨a, rfl⟩, h10, h11⟩ := h5 k e e' S W (range z) hrS hz.1 _ (hm i) _ (hm j) h
    have hai : a ≠ i := fun hh => h10.1 (congrArg z hh.symm)
    have haj : a ≠ j := fun hh => h11.1 (congrArg z hh)
    refine ⟨hij, a, hai, haj, ?_⟩
    have := hw a hai haj hij
    simp only [h10, (hA a j haj).1 h11, ite_true, ite_false, zero_sub] at this
    exact this
  · rintro ⟨hij, a, hai, haj, h10⟩
    have h11 := winds_unique h10 (hw a hai haj hij)
    by_cases h12 : Lt e (z i) (z a) <;> by_cases h13 : Lt e (z j) (z a) <;> simp [h12, h13] at h11
    exact hT _ _ _ h12 (not_not.1 fun h => h13 ((hA j a haj.symm).2 h))

end Cells

theorem recovers_of {Ω X Y Z X' : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
    [MeasurableSpace Z] {P : Measure Ω} {A : Ω → X} {h : Ω → Y} {B : Ω → X'} {C : Ω → Z} (h1 : Recovers P A h)
    (h2 : Recovers P h B) {G : X × X' → Z} (hG : Measurable G) (h3 : ∀ᵐ x ∂P, C x = G (A x, B x)) : Recovers P A C := by
  obtain ⟨hA, f, hf, hf'⟩ := h1
  obtain ⟨-, g, hg, hg'⟩ := h2
  refine ⟨hA, fun a => G (a, g (f a)), hG.comp (measurable_id.prodMk (hg.comp hf)), ?_⟩
  filter_upwards [hf', hg', h3] with x h4 h5 h6
  rw [h6, h4, h5]

/-- One family determines the other one. -/
theorem recovers_code {Ω : Type} [MeasurableSpace Ω] {k θ θ' : ℝ} {P : Measure Ω} {z : ℕ → ℂ} {h : Ω → PlaneField}
    {L R : Ω → ℕ → Ray} {C : Ω → ℕ → ℕ → Bool} (hl : SameField (.plane (sd k).r) k P z (fun _ => θ) h L)
    (hr : SameField (.plane (sd k).r) k P z (fun _ => θ') h R) (hd : denseList (Background.plane (sd k).r).U z)
    {G : (ℕ → OpenPath) × (ℕ → OpenPath) → ℕ → ℕ → Bool} (hG : Measurable G)
    (hc : ∀ᵐ x ∂P, C x = G (geometries ⊤ z (L x), geometries ⊤ z (R x))) :
    Recovers P (fun x => geometries ⊤ z (L x)) C := by
  have h1 : Recovers P (fun x => geometries ⊤ z (L x)) h := by
    have hU : (Background.plane (sd k).r).U = ⊤ := rfl
    exact clause_three (b := .plane (sd k).r) (h := h) (γ := L) hl hU hd
  have h2 : Recovers P h (fun x => geometries ⊤ z (R x)) := 
    clause_one (b := .plane (sd k).r) (h := h) (γ := R) @IGBlueprint.n27_5 @IGBlueprint.n28_2 hr
  exact recovers_of h1 h2 hG hc

/-- **The frozen statement of 32.1 from the steps.** -/
theorem n32_1_asm (h1 : AntiStep) (h2 : TransStep) (h3 : ShiftStep) (h4 : RightStep) (h5 : BetweenStep)
    (h6 : FarStep) (h7 : WindStep) (h8 : BoundStep) (h9 : BracketStep) (h10 : WorldStep) (h11 : NetsStep)
    (h12 : CodeStep) : IGBlueprint.Lib.Stm.n32_1 := by
  intro Ω _ k P z h L R ⟨hz, hl, hr⟩
  have hk : flowing k := hl.1
  have hl' : SameField (.plane (sd k).r) k P z (fun _ => π / 2) h L := by rw [sd_r hk]; exact hl
  have hr' : SameField (.plane (sd k).r) k P z (fun _ => -π / 2) h R := by rw [sd_r hk]; exact hr
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hdc : (dyadicSeeds ⊤).Countable := N31_2Fin.dy_countable
  have hd : denseList (Background.plane (sd k).r).U z :=
    ⟨fun _ _ => trivial, by rw [hz.1.closure_range]; exact subset_univ _⟩
  have key := ((h10 hk hF (range z ∪ dyadicSeeds ⊤) ((countable_range z).union hdc)).and (h11 hk hF (π / 2))).and
    (h11 hk hF (-π / 2))
  have hh := hl'.2.2.2.1
  have hh' : P.map h = plaw (sd k) := hh.2
  rw [← hh'] at key
  have h13 : ∀ᵐ x ∂P, ∃ J J' : ℕ → ℤ, (∀ i, L x i = ((ray F (π / 2) (z i) (h x)).addIndex (J i)).sequence) ∧
      (∀ i, R x i = ((ray F (-π / 2) (z i) (h x)).addIndex (J' i)).sequence) := by
    filter_upwards [ae_all_iff.2 fun i => sample_ray hk hF hh (hl'.2.2.2.2 i),
      ae_all_iff.2 fun i => sample_ray hk hF hh (hr'.2.2.2.2 i)] with x eL eR
    choose J hJ using eL
    choose J' hJ' using eR
    exact ⟨J, J', hJ, hJ'⟩
  have key' := ae_of_ae_map hh.1 key
  have hc : ∀ᵐ x ∂P, orderCode (leftOrder k z (L x)) = code z (geometries ⊤ z (L x)) (geometries ⊤ z (R x)) := by
    filter_upwards [key', h13] with x ⟨⟨W, _⟩, _⟩ ⟨J, J', hJ, hJ'⟩
    exact code_eq h1 h2 h3 h5 h7 W hz subset_union_left hJ hJ'
  refine ⟨?_, recovers_code hl' hr' hd (h12 z) hc, recovers_code hr' hl' hd ((h12 z).comp measurable_swap) hc⟩
  filter_upwards [key', h13] with x ⟨⟨W, nL⟩, nR⟩ ⟨J, J', hJ, hJ'⟩
  exact cells_of_world h1 h2 h3 h4 h5 h6 h7 h8 h9 W hz rfl nL nR hJ hJ'

end IGBlueprint.Lib.N32_1Fin
