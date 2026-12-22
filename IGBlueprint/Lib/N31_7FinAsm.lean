import IGBlueprint.Lib.Stm31_7
import IGBlueprint.Lib.N31_7FinTr
import IGBlueprint.Lib.N31_1FinN5
import IGBlueprint.Lib.N31_2FinAsm
import IGBlueprint.Lib.N9_5FinSob

/-!
# Node 31.7: assembly from the separate steps

`core`: the interfaces for one plane field whose rays from the dyadic points of the disc are the given ones up to the exit from
a larger disc. `n31_7_of_steps`: the frozen statement from the steps of `N31_7FinDefs.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N31_2Fin (dy)

theorem mem_dyU {U : Window} {z : ℂ} : z ∈ dyadicSeeds U ↔ z ∈ dy ∧ z ∈ points U :=
  ⟨fun h => ⟨⟨trivial, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

theorem dimH_fin {ι : Type} {t : ι → Set ℂ} {c : ℝ≥0∞} (hc : 0 < c) {Z : Set ι} (hZ : Z.Finite)
    (h : ∀ u ∈ Z, dimH (t u) < c) : dimH (⋃ u ∈ Z, t u) < c := by
  induction Z, hZ using Set.Finite.induction_on with
  | empty => simpa using hc
  | insert _ _ ih =>
    rw [biUnion_insert, dimH_union]
    exact max_lt (h _ (mem_insert _ _)) (ih fun u hu => h u (mem_insert_of_mem _ hu))

theorem sob_sub {U : Window} {s : ℝ} {S T : Fld U} (hS : NegSobolev s S) (hT : NegSobolev s T) : NegSobolev s (S - T) := by
  rw [sub_eq_add_neg]
  refine N9_5Fin.neg_add hS fun K hK hKc => ?_
  obtain ⟨C, hC, h⟩ := hT K hK hKc
  refine ⟨C, hC, fun φ hφ => ?_⟩
  show (-(T φ)) ^ 2 ≤ _
  rw [neg_sq]; exact h φ hφ

/-- **The interfaces of one plane field.** -/
theorem core (hS : SepStep) (hR : RemStep) {U : Window} {E : ℂ → PlaneRay} {M : ℂ → ℝ → ℂ} (hW : Wld E M)
    (hdim : ∀ u ∈ dy, dimH (tr (M u) u) < ENNReal.ofReal (2 - 2 * (1 / 8))) {w : ℕ → ℂ} (hw : range w = dyadicSeeds U)
    {o : ℂ} {s : ℝ} (hs : 0 < s) (ho : insideCompactly (ballWin o (6 * s)) U) {V : ℕ → Set ℂ} {J : ℕ → ℤ} {q : ℝ}
    (hV : ∀ i, w i ∈ ball o (8 / 5 * s) → V i = pst (pos (E (w i)) (w i)) (w i) o (16 / 5 * s))
    (hJ : ∀ i j, w i ∈ ball o (8 / 5 * s) → w j ∈ ball o (8 / 5 * s) → (V i ∩ V j).Nonempty → J i = J j)
    {T : Fld U} (hT : NegSobolev (1 / 8) T)
    (hh : ∀ (p : ℂ) (r : ℝ), 0 < r → ball p r ⊆ points U → ∀ c : ℤ, (∀ j, w j ∈ ball p r → J j = c) →
      Represents T (ball p r) fun _ => q * c) :
    ∃ Z ⊆ dy, Z.Finite ∧ Disjoint Z (closure (ball o s)) ∧
      let S := ⋃ z ∈ Z, tr (M z) z
      (∀ j, w j ∈ ball o s → w j ∉ S) ∧
      ∃ g : ℂ → ℝ, Measurable g ∧ (∃ C, ∀ z ∈ ball o s, |g z| ≤ C) ∧ Represents T (ball o s) g ∧
        ∀ A, IsComp (ball o s \ S) A →
          ∃ c : ℤ, (∀ j, w j ∈ A → J j = c) ∧ ∀ᵐ z ∂volume.restrict A, g z = q * c := by
  classical
  obtain ⟨Z, hZd, hZf, hZo, hsep⟩ := hS E M hW o s hs
  have h6 : ball o (6 * s) ⊆ points U := by
    refine Subset.trans ?_ (subset_closure.trans ho.2)
    rw [N31_1Fin.points_ball]
  have h8 : ball o (8 / 5 * s) ⊆ points U := (ball_subset_ball (by linarith)).trans h6
  have hsU : ball o s ⊆ ball o (8 / 5 * s) := ball_subset_ball (by linarith)
  have h32 : ball o (3 / 2 * s) ⊆ ball o (8 / 5 * s) := ball_subset_ball (by linarith)
  have hwd : ∀ i, w i ∈ dy := fun i => (mem_dyU.1 (hw ▸ mem_range_self i)).1
  have hex : ∀ z ∈ dy, z ∈ ball o (8 / 5 * s) → ∃ i, w i = z := fun z hz hzo => by
    have : z ∈ range w := by rw [hw]; exact mem_dyU.2 ⟨hz, h8 hzo⟩
    exact this
  set S := ⋃ z ∈ Z, tr (M z) z with hSd
  have hSc : IsClosed S := hZf.isClosed_biUnion fun z hz => tr_closed (hW.ridge z (hZd hz))
  have hSdim : dimH S < ENNReal.ofReal (2 - 2 * (1 / 8)) := by
    exact dimH_fin (by norm_num) hZf fun u hu => hdim u (hZd hu)
  set W := ball o s \ S with hWd
  have hWo : IsOpen W := isOpen_ball.sdiff hSc
  -- the integers are equal in one component
  have hconst : ∀ A, IsPreconnected A → A ⊆ W → ∀ i j, w i ∈ A → w j ∈ A → J i = J j := by
    intro A hA hAW i j hi hj
    obtain ⟨u, ⟨hu, hu'⟩, v, ⟨hv, hv'⟩, m1, m2, m3⟩ := hsep A hA (hAW.trans sdiff_subset)
      (fun u hu => disjoint_left.2 fun p hp hpu => (hAW hp).2 (mem_iUnion₂.2 ⟨u, hu, hpu⟩)) (w i) ⟨hwd i, hi⟩ (w j) ⟨hwd j, hj⟩
    obtain ⟨i', rfl⟩ := hex u hu (h32 hu')
    obtain ⟨j', rfl⟩ := hex v hv (h32 hv')
    have ki := hsU (hAW hi).1
    have kj := hsU (hAW hj).1
    have ki' := h32 hu'
    have kj' := h32 hv'
    refine (hJ i i' ki ki' ?_).trans ((hJ i' j' ki' kj' ?_).trans (hJ j' j kj' kj ?_))
    · rw [hV i ki, hV i' ki']; exact m1
    · rw [hV i' ki', hV j' kj']; exact m2
    · rw [hV j' kj', hV j kj]; exact m3
  -- finitely many values
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ i, w i ∈ ball o s → |(J i : ℝ)| ≤ C := by
    obtain ⟨N, hNf, hNo, hN⟩ := hW.nets o s hs
    have hI : ∀ n ∈ N, ∃ i, w i = n := fun n hn => hex n (hNo hn).1 (h32 (hNo hn).2)
    choose! ι hι using hI
    refine ⟨∑ n ∈ hNf.toFinset, |(J (ι n) : ℝ)|, fun i hi => ?_⟩
    obtain ⟨n, hn, hj⟩ := hN (w i) ⟨hwd i, hi⟩
    have h1 : J i = J (ι n) := by
      have k1 := hsU hi
      have k2 : w (ι n) ∈ ball o (8 / 5 * s) := by rw [hι n hn]; exact h32 (hNo hn).2
      refine hJ _ _ k1 k2 ?_
      rw [hV _ k1, hV _ k2, hι n hn]
      exact meets_of_joined hj (by linarith)
    rw [h1]
    exact Finset.single_le_sum (f := fun n => |(J (ι n) : ℝ)|) (fun _ _ => abs_nonneg _) (hNf.mem_toFinset.2 hn)
  -- one seed for every component
  have hseed : ∀ p ∈ W, ∃ j, w j ∈ connectedComponentIn W p := fun p hp => by
    have h1 : IsOpen (connectedComponentIn W p) := hWo.connectedComponentIn
    have h2 : p ∈ points U := h8 (hsU hp.1)
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 (N31_3Fin.dyadic_dense U h2) _ h1 (mem_connectedComponentIn hp)
    obtain ⟨j, rfl⟩ : z ∈ range w := hw ▸ hz'
    exact ⟨j, hz⟩
  choose! ν hν using hseed
  have hcomp : ∀ p ∈ W, ∀ p' ∈ connectedComponentIn W p, J (ν p') = J (ν p) := fun p hp p' hp' => by
    have h1 := connectedComponentIn_eq hp'
    have h2 := hν p' (connectedComponentIn_subset _ _ hp')
    rw [← h1] at h2
    exact hconst _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) _ _ h2 (hν p hp)
  let g : ℂ → ℝ := W.piecewise (fun p => q * J (ν p)) fun _ => 0
  have hgW : ∀ p ∈ W, g p = q * J (ν p) := fun p hp => W.piecewise_eq_of_mem _ _ hp
  have hg0 : ∀ p ∉ W, g p = 0 := fun p hp => W.piecewise_eq_of_notMem _ _ hp
  have hgm : Measurable g := by
    refine ContinuousOn.measurable_piecewise (fun p hp => ?_) continuousOn_const hWo.measurableSet
    refine (continuousWithinAt_const (b := q * J (ν p))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hWo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hp))] with p' hp'
    rw [hcomp p hp p' hp']
  have hgb : ∀ p, |g p| ≤ |q| * max C 0 := fun p => by
    by_cases hp : p ∈ W
    · rw [hgW p hp, abs_mul]
      refine mul_le_mul_of_nonneg_left ((hC _ ?_).trans (le_max_left _ _)) (abs_nonneg _)
      exact (connectedComponentIn_subset _ _ (hν p hp)).1
    · rw [hg0 p hp, abs_zero]; positivity
  have hcl : closedBall o s ⊆ points U := (closedBall_subset_ball (by linarith)).trans h6
  refine ⟨Z, hZd, hZf, hZo.mono_right closure_ball_subset_closedBall, ?_, g, hgm, ⟨_, fun z _ => hgb z⟩, ?_, ?_⟩
  · intro j hj hjS
    obtain ⟨u, hu, hju⟩ := mem_iUnion₂.1 hjS
    have huj : u ≠ w j := fun h => disjoint_left.1 hZo hu (h ▸ ball_subset_closedBall hj)
    rcases hju with h | ⟨t, ht⟩
    · exact huj h.symm
    · exact hW.off' u (hZd hu) (w j) (hwd j) huj t ht
  · refine hR U T hT o s hs hcl S hSc hSdim g _ hgm hgb fun p hp => ?_
    obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hWo p hp
    have hin : ball p ρ ⊆ connectedComponentIn W p :=
      (convex_ball p ρ).isPreconnected.subset_connectedComponentIn (mem_ball_self hρ) hρW
    refine ⟨ρ, hρ, hρW, fun φ hφ => ?_⟩
    rw [hh p ρ hρ ((hρW.trans sdiff_subset).trans (ball_subset_closedBall.trans hcl)) (J (ν p)) (fun j hj =>
      hconst _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) _ _ (hin hj) (hν p hp)) φ hφ]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show q * (J (ν p) : ℝ) * φ y = g y * φ y
    by_cases hy : y ∈ ball p ρ
    · rw [hgW y (hρW hy), hcomp p hp y (hin hy)]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hφ h), mul_zero, mul_zero]
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨J (ν p), fun j hj => hconst _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) _ _ hj (hν p hp), ?_⟩
    refine ae_restrict_of_forall_mem hWo.connectedComponentIn.measurableSet fun y hy => ?_
    rw [hgW y (connectedComponentIn_subset _ _ hy), hcomp p hp y hy]

/-- **The frozen statement from the steps.** -/
theorem n31_7_of_steps (hW : WorldStep) (hS : SepStep) (hH : HeightStep) (hM : MatchStep) (hD : DimStep) (hB : SobStep)
    (hR : RemStep) : IGBlueprint.Lib.Stm.n31_7 := by
  classical
  intro Ω _ U P m k θ z w a b ha hb hw he o s hs ho V r
  have hk : flowing k := ha.2.2.1.1
  obtain ⟨-, hF', -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  set F := planeVersion (sd k) with hFd
  have hF : PlaneVersion (sd k) F := Classical.epsilon_spec hF'
  obtain ⟨K, hK, hKm⟩ := hM hk hF U o s hs ho
  refine ⟨K, hK, ?_⟩
  have hdy : dy.Countable := N31_2Fin.countable_dy
  let Q : Set PlaneField := {g | Wld (fun z => ray F θ z g) (fun z => ln F (θ + π) z g) ∧
    ∀ u ∈ dy, Nice (ray F (θ + π) u g) ∧ dimH (tr (ln F (θ + π) u g) u) < ENNReal.ofReal (2 - 2 * (1 / 8))}
  have hQ : ∀ᵐ g ∂plaw (sd k), g ∈ Q := by
    filter_upwards [hW hk hF θ, (ae_ball_iff hdy).2 fun u _ => ae_ray hk hF (θ + π) u,
      (ae_ball_iff hdy).2 fun u _ => hD hk hF (θ + π) u] with g h1 h2 h3
    exact ⟨h1, fun u hu => ⟨h2 u hu, h3 u hu⟩⟩
  have h1 := hKm θ Q hQ P m w a.field a.extra ha.1 ha.2.2.2
  have h2 := hKm θ Q hQ P m w b.field b.extra hb.1 hb.2.2.2
  have h3 : ∀ᵐ x ∂P, a.additional w x = b.additional w x := by
    obtain ⟨f, -, hfa⟩ := N31_3Fin.determination U m k θ z w
    filter_upwards [hfa P a ha, hfa P b hb, he] with x h1 h2 h3
    rw [← h1, ← h2, h3]
  have h4 := (N31_3Fin.n31_3 P m k θ z w a ha).2 hw b hb he
  have h5 := hH P m k θ z w a b ha hb h3 o s hs ho
  have h6 := hH P m k θ z w b a hb ha (h3.mono fun _ h => h.symm) o s hs ho
  have hlaw : ∀ {h : Ω → Fld U}, HasLawOn P h (Background.proper U m).law → ∀ᵐ x ∂P, NegSobolev (1 / 8) (h x) := by
    intro h hh
    rw [Background.law, ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from ha.1.2.1)] at hh
    have := hB U m ha.1
    rw [← show P.map h = gffLaw U m from hh.2] at this
    exact ae_of_ae_map hh.1 this
  filter_upwards [h1, h2, h4, h5, h6, hlaw ha.2.2.1.2.2.2.1, hlaw hb.2.2.1.2.2.2.1] with x x1 x2 x4 x5 x6 x7 x8
  -- the interfaces for one completion
  have key : ∀ (γ : ℕ → Ray) (H₀ : Fld U),
      (∀ i j, w i ∈ ball o (8 / 5 * s) → w j ∈ ball o (8 / 5 * s) →
        (seen U o (16 / 5 * s) (w i) (γ i) ∩ seen U o (16 / 5 * s) (w j) (γ j)).Nonempty →
          a.bankIndex w x i - b.bankIndex w x i = a.bankIndex w x j - b.bankIndex w x j) →
      (let g := reduceField (period k) (restrictField (ballWin o (4 * s)) H₀)
        ∀ᵐ f ∂K g, f.part (ballWin o (4 * s)) = g ∧ f.rep ∈ Q ∧ ∀ i, w i ∈ ball o (8 / 5 * s) →
          seen U o (16 / 5 * s) (w i) (γ i) = pst (ln F θ (w i) f.rep) (w i) o (16 / 5 * s)) →
      let g := reduceField (period k) (restrictField (ballWin o (4 * s)) H₀)
      ∀ᵐ f ∂K g, f.part (ballWin o (4 * s)) = g ∧ a.interfaces b w k θ x o s f.rep := by
    intro γ H₀ hγ h g
    filter_upwards [h] with f ⟨f1, ⟨f2, f3⟩, f4⟩
    refine ⟨f1, ?_⟩
    obtain ⟨Z, hZd, hZf, hZo, hw', g₀, g1, g2, g3, g4⟩ := core hS hR f2 (fun u hu => (f3 u hu).2) hw hs ho
      (V := fun i => seen U o (16 / 5 * s) (w i) (γ i))
      (J := a.bankIndex w x - b.bankIndex w x) (q := period k) f4 hγ (sob_sub x7 x8) x4
    have hSe : ⋃ z ∈ Z, (planeGraphAt k (θ + π) f.rep z).finiteTrace = ⋃ z ∈ Z, tr (ln F (θ + π) z f.rep) z :=
      iUnion₂_congr fun z hz => pathStep (ray F (θ + π) z f.rep) z (f3 z (hZd hz)).1
    refine ⟨Z, hZd, hZf, hZo, ?_⟩
    rw [hSe]
    exact ⟨hw', g₀, g1, g2, g3, g4⟩
  intro e
  cases e
  · exact key (a.extra x) (a.field x) x5 x1
  · refine key (b.extra x) (b.field x) (fun i j hi hj hij => ?_) x2
    have := x6 i j hi hj hij
    linarith

end IGBlueprint.Lib.N31_7Fin
