import IGBlueprint.Lib.N28_4FinFresh
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N23_1Final

/-!
# Node 28.4: a countable family of windows and the local graphs of the plane

`cw s`: finite unions of rational discs; `exists_cw`: they separate a connected compact set from
an open set. `ae_plane_local`: one measurable map for each pair of windows reads the stopped plane
trace from the local field; `ae_proper_local` : the same map reads it in every proper window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

def dcenter (i : ℕ × ℕ) : ℂ := TopologicalSpace.denseSeq ℂ i.1
def drad (i : ℕ × ℕ) : ℝ := 1 / ((i.2 : ℝ) + 1)

/-- Finite unions of rational discs. -/
def cw (s : Finset (ℕ × ℕ)) : Window :=
  ⟨⋃ i ∈ s, Metric.ball (dcenter i) (drad i), isOpen_biUnion fun _ _ => Metric.isOpen_ball⟩

theorem points_cw (s : Finset (ℕ × ℕ)) :
    points (cw s) = ⋃ i ∈ s, Metric.ball (dcenter i) (drad i) := rfl

theorem closure_cw (s : Finset (ℕ × ℕ)) :
    closure (points (cw s)) ⊆ ⋃ i ∈ s, Metric.closedBall (dcenter i) (drad i) := by
  rw [points_cw]
  refine closure_minimal (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall) ?_
  exact s.finite_toSet.isClosed_biUnion fun i _ => Metric.isClosed_closedBall

theorem compact_cw (s : Finset (ℕ × ℕ)) : IsCompact (closure (points (cw s))) :=
  (s.isCompact_biUnion fun i _ => isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_cw s)

/-- The rational discs separate a compact connected set from an open set. -/
theorem exists_cw {K O : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) (hO : IsOpen O)
    (hKO : K ⊆ O) : ∃ s : Finset (ℕ × ℕ), K ⊆ points (cw s) ∧ IsConnected (points (cw s)) ∧
      closure (points (cw s)) ⊆ O := by
  classical
  let J : Set (ℕ × ℕ) := {i | Metric.closedBall (dcenter i) (drad i) ⊆ O ∧
    (Metric.ball (dcenter i) (drad i) ∩ K).Nonempty}
  have hcov : K ⊆ ⋃ i ∈ J, Metric.ball (dcenter i) (drad i) := by
    intro v hv
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO v (hKO hv)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
    have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨q, hq, m, rfl⟩ := Metric.dense_iff.1 (TopologicalSpace.denseRange_denseSeq ℂ) v _ hρ
    have hvq : v ∈ Metric.ball (dcenter (m, n)) (drad (m, n)) := by
      rw [Metric.mem_ball, dist_comm]; exact hq
    refine mem_iUnion₂.2 ⟨(m, n), ⟨fun u hu => hεO ?_, v, hvq, hv⟩, hvq⟩
    rw [Metric.mem_closedBall] at hu
    rw [Metric.mem_ball] at hvq ⊢
    have h1 := dist_triangle_right u v (dcenter (m, n))
    have h2 : drad (m, n) < ε / 2 := hn
    linarith
  obtain ⟨t, htJ, htf, htc⟩ := hK.elim_finite_subcover_image
    (fun i (_ : i ∈ J) => Metric.isOpen_ball (x := dcenter i) (ε := drad i)) hcov
  refine ⟨htf.toFinset, ?_, ?_, ?_⟩
  · rw [points_cw]; simpa using htc
  · have he : points (cw htf.toFinset) = K ∪ ⋃ i ∈ t, Metric.ball (dcenter i) (drad i) := by
      rw [points_cw]
      simp only [Finite.mem_toFinset]
      exact (union_eq_right.2 htc).symm
    rw [he]
    obtain ⟨v, hv⟩ := hKc.nonempty
    refine ⟨⟨v, Or.inl hv⟩, ?_⟩
    have h1 : K ∪ ⋃ i ∈ t, Metric.ball (dcenter i) (drad i) =
        ⋃₀ insert K ((fun i => K ∪ Metric.ball (dcenter i) (drad i)) '' t) := by
      ext u; constructor
      · rintro (hu | hu)
        · exact ⟨K, mem_insert _ _, hu⟩
        · obtain ⟨i, hi, hu⟩ := mem_iUnion₂.1 hu
          exact ⟨_, mem_insert_of_mem _ ⟨i, hi, rfl⟩, Or.inr hu⟩
      · rintro ⟨A, hA, hu⟩
        rcases hA with rfl | ⟨i, hi, rfl⟩
        · exact Or.inl hu
        · rcases hu with hu | hu
          · exact Or.inl hu
          · exact Or.inr (mem_iUnion₂.2 ⟨i, hi, hu⟩)
    rw [h1]
    refine isPreconnected_sUnion v _ ?_ ?_
    · rintro A (rfl | ⟨i, -, rfl⟩)
      · exact hv
      · exact Or.inl hv
    · rintro A (rfl | ⟨i, hi, rfl⟩)
      · exact hKc.isPreconnected
      · obtain ⟨u, hu1, hu2⟩ := (htJ hi).2
        exact hKc.isPreconnected.union u hu2 hu1 (convex_ball _ _).isPreconnected
  · refine (closure_cw _).trans (iUnion₂_subset fun i hi => (htJ ?_).1)
    simpa using hi

/-- An admissible pair of windows. -/
def Pr (V O : Window) : Prop :=
  0 ∈ points V ∧ IsConnected (points V) ∧ IsConnected (points O) ∧ insideCompactly V O ∧
    IsCompact (closure (points O))

section Graph

variable {k : ℝ}

theorem exists_graph (hk : flowing k) (hG : PlaneGraph (sd k)) (V O : Window) :
    ∃ G : ModField O (sd k).r → Curve, Measurable G ∧
      (Pr V O → ∀ᵐ x ∂entrance (sd k), G (x.2.part O) = x.1.exitPath V) := by
  by_cases h : Pr V O
  · obtain ⟨-, G, hGm, hGe⟩ := N22_1Local.planeLocal_of_inside (good hk) h.1 h.2.2.2.1 hG
    exact ⟨G, hGm, fun _ => hGe⟩
  · exact ⟨fun _ => default, measurable_const, fun h' => absurd h' h⟩

/-- The local graph of the plane. -/
def lg (hk : flowing k) (hG : PlaneGraph (sd k)) (V O : Window) : ModField O (sd k).r → Curve :=
  (exists_graph hk hG V O).choose

theorem measurable_lg (hk : flowing k) (hG : PlaneGraph (sd k)) (V O : Window) :
    Measurable (lg hk hG V O) := (exists_graph hk hG V O).choose_spec.1

theorem ae_lg (hk : flowing k) (hG : PlaneGraph (sd k)) {V O : Window} (h : Pr V O) :
    ∀ᵐ x ∂entrance (sd k), lg hk hG V O (x.2.part O) = x.1.exitPath V :=
  (exists_graph hk hG V O).choose_spec.2 h

theorem ae_plane_local (hk : flowing k) (hG : PlaneGraph (sd k))
    {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ a b, Pr (cw a) (cw b) →
      lg hk hG (cw a) (cw b) ((nf (sd k).r z (θ * (sd k).σ) h).part (cw b)) =
        (ray F θ z h).exitPath (cw a) := by
  rw [ae_all_iff]; intro a
  rw [ae_all_iff]; intro b
  by_cases h : Pr (cw a) (cw b)
  · have h1 := ae_read (good hk) hF z (θ * (sd k).σ)
      (Q := fun x => lg hk hG (cw a) (cw b) (x.2.part (cw b)) = x.1.exitPath (cw a)) (ae_lg hk hG h)
    exact h1.mono fun _ h2 _ => h2
  · exact ae_of_all _ fun _ h' => absurd h' h

/-- The same map reads the stopped trace in a proper window. -/
theorem ae_exit_local (hk : flowing k) (hG : PlaneGraph (sd k)) {V O U : Window} {m : ℂ → ℝ}
    (hU : properData U m) (h : Pr V O) (hO : insideCompactly O U) :
    ∀ᵐ x ∂exitJoint (sd k) m V U,
      lg hk hG V O (reduceField (sd k).r (restrictField O x.2)) = x.1.exitPath V := by
  have hV' : exitWindow V U := ⟨h.1, h.2.1, h.2.2.2.1.1, h.2.2.2.1.2.trans
    (subset_closure.trans hO.2)⟩
  have hO' : exitWindow O U := ⟨h.2.2.2.1.2 (subset_closure h.1), h.2.2.1, hO⟩
  have hac := N22_1Fin.exit_transfer (sd k) U m (good hk) hk.2 hU V O hV' hO' h.2.2.2.1
  have hent := N24_5.Closed.map_fst_entrance (good hk)
  have hf := measurable_lg hk hG V O
  have hOU : O ≤ U := subset_closure.trans hO.2
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) hU
  have hJ := E.pres V hV'
  have hmeas : MeasurableSet {z : ModField O (sd k).r × Curve | lg hk hG V O z.1 = z.2} :=
    measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd
  have hx : AEMeasurable (fun x : PlanePair (sd k) => x.1.exitPath V) (entrance (sd k)) :=
    ⟨fun x => N22_1Fin.exitCurve V x.1, (N22_1Fin.measurable_exitCurve V).comp measurable_fst,
      (N22_1Fin.ae_entrance_starts (good hk) hent).mono fun x hx =>
        (N22_1Fin.exitCurve_eq V hx.1).symm⟩
  have hA : AEMeasurable (fun x : PlanePair (sd k) => x.2.part O) (entrance (sd k)) :=
    ((N22_1Fin.measurable_part (N21_2.seed_r_pos (good hk)) O).comp measurable_snd).aemeasurable
  have h1 : ∀ᵐ z ∂(entrance (sd k)).map (fun x : PlanePair (sd k) => (x.2.part O, x.1.exitPath V)),
      lg hk hG V O z.1 = z.2 := (ae_map_iff (hA.prodMk hx) hmeas).2 (ae_lg hk hG h)
  have h9 : Measurable fun x : ExitPair U => reduceField (sd k).r (restrictField O x.2) :=
    (N22_1Fin.measurable_reduceField (sd k).r).comp
      ((N2_3R.measurable_restrictField hOU).comp measurable_snd)
  have hJr : AEMeasurable (fun x : ExitPair U =>
      (reduceField (sd k).r (restrictField O x.2), x.1.exitPath V)) (exitJoint (sd k) m V U) :=
    h9.aemeasurable.prodMk ⟨fun x => N22_1Fin.exitCurve V x.1,
        (N22_1Fin.measurable_exitCurve V).comp measurable_fst, (N22_1Fin.ae_adm hJ).mono fun x hx =>
          (N22_1Fin.exitCurve_eq V (N22_1Fin.starts_of hx.good hx.tendsto)).symm⟩
  exact ae_of_ae_map hJr (hac.ae_le h1)

/-- The helper test: the maximal ray is fine and its stopped traces are read by the plane maps. -/
def hb (hk : flowing k) (hG : PlaneGraph (sd k)) : HelperTest := fun V w _ =>
  {y | IsCompact (closure (points V)) → N25_1Fin.Rg (sd k) (around V w) y.1 ∧
    Fine (around V w) y.1 ∧ ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) (around V w) →
      lg hk hG (cw a) (cw b) (reduceField (sd k).r (restrictField (cw b) y.2)) =
        (Ray.stop (around V w) (cw a) y.1).exitPath (cw a)}

theorem typical_hb (hk : flowing k) (hG : PlaneGraph (sd k)) : typicalHelper k (hb hk hG) := by
  intro V w θ hw hV hVc
  by_cases hcpt : IsCompact (closure (points V))
  swap
  · exact ae_of_all _ fun _ h => absurd h hcpt
  have hVt : V ≠ ⊤ := by
    rintro rfl
    rw [show points (⊤ : Window) = univ from rfl, closure_univ] at hcpt
    exact noncompact_univ ℂ hcpt
  set c := θ * chi k with hc
  have hm : Harmonic (points V) (0 : ℂ → ℝ) := fun _ _ => InnerProductSpace.harmonicAt_const 0
  have hU := N30_2Around.properData_around (m := 0) (z := w) c hV hVt hVc hm hw
  have em : (fun u : ℂ => (0 : ℂ → ℝ) (u + w) + c) = fun _ => c := by
    funext u; exact zero_add c
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) hU
  rw [em] at hU E
  have hid : HasLawOn (maximal (sd k) (around V w) fun _ => c)
      (fun y : MaxPair (around V w) => (y.1, y.2)) (maximal (sd k) (around V w) fun _ => c) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h1 := N25_1Fin.rg_proper E (γ := Prod.fst) (X := Prod.snd) hid
  have h2 : ∀ᵐ y ∂maximal (sd k) (around V w) (fun _ => c), ∀ n,
      (y.1 n).ordinaryTo (Ray.endTime (around V w) y.1 n) := ae_all_iff.2 fun n => by
    have h5 := (N23_1Fin.n23_1 (sd k) (good hk) hk.2).2.1 _ (exhauster (around V w) n) _ hU
      (E.ex.1 n).1
    rw [← (E.max.2.2 n).2] at h5
    exact ae_of_ae_map (E.max.2.2 n).1 h5
  have h3 : ∀ᵐ y ∂maximal (sd k) (around V w) (fun _ => c), ∀ a b, Pr (cw a) (cw b) →
      insideCompactly (cw b) (around V w) →
      lg hk hG (cw a) (cw b) (reduceField (sd k).r (restrictField (cw b) y.2)) =
        (Ray.stop (around V w) (cw a) y.1).exitPath (cw a) := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases h : Pr (cw a) (cw b) ∧ insideCompactly (cw b) (around V w)
    · have hW : exitWindow (cw a) (around V w) := ⟨h.1.1, h.1.2.1, h.1.2.2.2.1.1,
        h.1.2.2.2.1.2.trans (subset_closure.trans h.2.2)⟩
      have h4 := N25_1Fin.law_stop E (γ := Prod.fst) (X := Prod.snd) hid hW
      have h5 := ae_exit_local hk hG hU h.1 h.2
      rw [← h4.2] at h5
      exact (ae_of_ae_map h4.1 h5).mono fun _ h6 _ _ => h6
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ h
  show ∀ᵐ y ∂maximal (sd k) (around V w) (fun _ => c), _
  filter_upwards [h1, h2, h3] with y y1 y2 y3 _
  exact ⟨y1, ⟨walks_of_rg y1, y2, y1.ex.2⟩, y3⟩

end Graph

end IGBlueprint.Lib.N28_4Fin
