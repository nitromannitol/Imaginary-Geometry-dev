import IGBlueprint.Lib.N40_4FinWal
import IGBlueprint.Lib.N40_2RepExit

/-!
# Node 40.4: slides off a trace

`exists_wins`: countably many exit windows which separate each compact connected set at `0` from each closed set. `run_far`: a
switched ray does not change, up to the integer of the period, before its trace meets the support of the slide.
`sector_slid`: a slide off the walls moves the field of the sector by the function, and does not move the walls.
`run_slid`: nor does it move the switched ray of the field of the sector, before its trace meets the support.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Rep LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N22_1Fin (SamePast Leaves slide)

variable {p : Seed} {K : ℝ}

/-- **Countably many exit windows are enough.** -/
theorem exists_wins : ∃ V : ℕ → Window, (∀ n, exitWindow (V n) ⊤) ∧ ∀ A L : Set ℂ, IsCompact A → IsConnected A → (0:ℂ) ∈ A →
    IsClosed L → Disjoint A L → ∃ n, A ⊆ points (V n) ∧ Disjoint L (closure (points (V n))) := by
  classical
  let B : Finset (ℕ × ℕ) → Window := fun s => ⟨⋃ i ∈ s, ball (denseSeq ℂ i.1) (1 / (i.2 + 1)), isOpen_biUnion fun _ _ => isOpen_ball⟩
  let B₀ : Window := ⟨ball 0 1, isOpen_ball⟩
  have h0 : exitWindow B₀ ⊤ := by
    refine ⟨mem_ball_self one_pos, (convex_ball _ _).isConnected ⟨0, mem_ball_self one_pos⟩, ?_, fun _ _ => trivial⟩
    exact (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset (ℕ × ℕ))
  refine ⟨fun n => if exitWindow (B (e n)) ⊤ then B (e n) else B₀, fun n => ?_, fun A L hA hAc hA0 hL hAL => ?_⟩
  · dsimp only; split_ifs with h
    · exact h
    · exact h0
  obtain ⟨δ, hδ, hd⟩ := hAL.exists_thickenings hA hL
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < δ / 2 by positivity)
  have hρ : (0:ℝ) < 1 / (j + 1) := by positivity
  have hc : ∀ z ∈ A, ∃ i, z ∈ ball (denseSeq ℂ i) (1 / (j + 1)) := fun z _ => by
    obtain ⟨i, hi⟩ := (denseRange_denseSeq ℂ).exists_dist_lt z hρ
    exact ⟨i, hi⟩
  choose! c hcz using hc
  obtain ⟨t, htA, ht⟩ := hA.elim_nhds_subcover (fun z => ball (denseSeq ℂ (c z)) (1 / (j + 1))) fun z hz => isOpen_ball.mem_nhds (hcz z hz)
  let s : Finset (ℕ × ℕ) := t.image fun z => (c z, j)
  have hBs : points (B s) = ⋃ z ∈ t, ball (denseSeq ℂ (c z)) (1 / (j + 1)) := by
    show (⋃ i ∈ s, ball (denseSeq ℂ i.1) (1 / ((i.2:ℝ) + 1))) = _
    simp only [s, Finset.mem_image, iUnion_exists, biUnion_and', iUnion_iUnion_eq_right]
  have hAs : A ⊆ points (B s) := by rw [hBs]; exact ht
  have hsub : points (B s) ⊆ thickening δ A := by
    rw [hBs]
    refine iUnion₂_subset fun z hz w hw => mem_thickening_iff.2 ⟨z, htA z hz, ?_⟩
    have h1 := mem_ball.1 hw
    have h2 := mem_ball'.1 (hcz z (htA z hz))
    linarith [dist_triangle w (denseSeq ℂ (c z)) z]
  have hcl : closure (points (B s)) ⊆ Lᶜ := by
    have h1 : closure (points (B s)) ⊆ (thickening δ L)ᶜ :=
      closure_minimal (hsub.trans (disjoint_left.1 hd)) isOpen_thickening.isClosed_compl
    exact h1.trans (compl_subset_compl.2 (self_subset_thickening hδ L))
  have hbd : IsCompact (closure (points (B s))) := by
    refine isCompact_of_isClosed_isBounded isClosed_closure (Bornology.IsBounded.closure ?_)
    exact hA.isBounded.thickening.subset hsub
  have hcon : IsConnected (points (B s)) := by
    refine ⟨⟨0, hAs hA0⟩, isPreconnected_of_forall 0 fun y hy => ?_⟩
    rw [hBs] at hy
    obtain ⟨z, hz, hy⟩ := mem_iUnion₂.1 hy
    refine ⟨A ∪ ball (denseSeq ℂ (c z)) (1 / (j + 1)), union_subset hAs ?_, Or.inl hA0, Or.inr hy,
      hAc.isPreconnected.union z (htA z hz) (hcz z (htA z hz)) (convex_ball _ _).isPreconnected⟩
    rw [hBs]; exact subset_biUnion_of_mem (u := fun z => ball (denseSeq ℂ (c z)) (1 / ((j:ℝ) + 1))) hz
  have hex : exitWindow (B s) ⊤ := ⟨hAs hA0, hcon, hbd, fun _ _ => trivial⟩
  obtain ⟨n, hn⟩ := he s
  refine ⟨n, ?_⟩
  simp only [hn, hex, ite_true]
  exact ⟨hAs, disjoint_left.2 fun z hz h => hcl h hz⟩

/-- The trace up to `T` lies in the window, so `T` is before the exit. -/
theorem lt_exit {e : PlaneRay} {V : Window} (hl : Leaves V e) {T : ℝ} (h : e.trace T ⊆ points V) : T < e.exitTime V :=
  not_le.1 fun h1 => hl.1 (h (Or.inr ⟨_, h1, rfl⟩))

/-- A slide with compact support off a closed set. -/
def offSet (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (A : Set ℂ) (h : Disjoint (tsupport f.1) A) : zsSub (Aᶜ : Set ℂ) :=
  ⟨f.1, f.2.1, f.2.2.1, disjoint_left.1 h⟩

theorem trace_facts {e : PlaneRay} (h : e.generated) (T : ℝ) : IsCompact (e.trace T) ∧ IsConnected (e.trace T) := by
  have hc := (N20_0.continuous_of_generated h).2
  exact ⟨N25_1Fin.isCompact_trace' hc (h 0).1 T, N22_1Fin.trace_isConnected (h 0).1 hc.continuousOn⟩

/-- **A switched ray does not change before it meets the support.** -/
theorem run_far (hp : p.sector K) {u : StrictPlan} (hu : u.valid) (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) :
    ∀ᵐ x ∂wpField p.r, ∀ m : ℤ, (slide (regular ⊤ f.1) x).rep = sld p m f.1 x.rep → ∀ T,
      Disjoint (tsupport f.1) ((run u p x.rep).e.trace T) →
      Agr m T (run u p x.rep) (run u p (slide (regular ⊤ f.1) x).rep) ∧
      (run u p (slide (regular ⊤ f.1) x).rep).stages.filter (fun i => decide (i.2 ≤ T)) =
        (run u p x.rep).stages.filter (fun i => decide (i.2 ≤ T)) := by
  have hq : 0 < p.q := hp.2.2.1.1
  obtain ⟨V, hV, hV'⟩ := exists_wins
  have hF := choice_jointDisk (p := p) hq
  have h1 : ∀ᵐ x ∂wpField p.r, ∀ n, Disjoint (tsupport f.1) (closure (points (V n))) → ∀ m : ℤ,
      (slide (regular ⊤ f.1) x).rep = sld p m f.1 x.rep →
      Agr m ((run u p x.rep).e.exitTime (V n)) (run u p x.rep) (run u p (slide (regular ⊤ f.1) x).rep) ∧
      Leaves (V n) (run u p x.rep).e ∧
      (run u p (slide (regular ⊤ f.1) x).rep).atExit (V n) = (run u p x.rep).atExit (V n) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases h : Disjoint (tsupport f.1) (closure (points (V n)))
    · exact (run_slide hp hF hu (hV n) (offSet f _ h)).mono fun x hx _ => hx
    · exact ae_of_all _ fun x h' => absurd h' h
  filter_upwards [h1, run_good hp hF hu] with x h2 ⟨_, S, j, θ, y, hs, hy⟩ m hm T hT
  obtain ⟨c1, c2⟩ := trace_facts hy.held.gen T
  obtain ⟨n, a1, a2⟩ := hV' _ _ c1 c2 (mem_insert _ _) (isClosed_tsupport f.1) hT.symm
  obtain ⟨b1, b2, b3⟩ := h2 n a2 m hm
  have hlt := lt_exit b2 a1
  refine ⟨⟨b1.ray.mono hlt.le, fun r hr => b1.marks r (hr.trans hlt.le)⟩, ?_⟩
  have h3 : (run u p (slide (regular ⊤ f.1) x).rep).stages.filter (fun i => decide (i.2 ≤ _)) =
      (run u p x.rep).stages.filter (fun i => decide (i.2 ≤ _)) := congrArg (fun a : Ex => a.2.2.1) b3
  have h4 : ∀ l : Instructions, ∀ E, T ≤ E → l.filter (fun i => decide (i.2 ≤ T)) =
      (l.filter fun i => decide (i.2 ≤ E)).filter fun i => decide (i.2 ≤ T) := fun l E hE => by
    rw [List.filter_filter]
    refine List.filter_congr fun i _ => ?_
    by_cases h : i.2 ≤ T
    · simp [h, h.trans hE]
    · simp [h]
  have h5 : (run u p (slide (regular ⊤ f.1) x).rep).e.exitTime (V n) = (run u p x.rep).e.exitTime (V n) :=
    congrArg (fun a : Ex => a.1) b3
  rw [h4 _ _ (hlt.le.trans_eq h5.symm), h3, ← h4 _ _ hlt.le]

theorem ae_nice_origin (hp : p.sector K) (θ : ℝ) : ∀ᵐ h ∂wpField p.r, ∃ (e : PlaneRay) (i : ℤ), N28_4Fin.Nice e ∧
    originRay p θ h.rep = e.addIndex i := by
  have hpg := hp.2.2.1
  have hq := sector_q_lt hp
  have hr := N21_2.seed_r_pos hpg
  have hF := planeVersion_spec hpg hq
  have h0 : ∀ᵐ y ∂wpField p.r, N28_4Fin.Nice (planeVersion p y) := by
    have h := N28_4Fin.ae_nice hpg hq
    rw [N29_2Closed.entrance_eq_map hpg hF] at h
    exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable h
  rw [← N29_1.wpField_map_raise hpg (θ * p.σ)] at h0
  exact (ae_of_ae_map (N29_1.measurable_modField_raise hr (θ * p.σ)).aemeasurable h0).mono fun h h1 => ⟨_, _, h1, rfl⟩

/-- **An origin ray does not change under a slide off its trace.** -/
theorem origin_far (hp : p.sector K) (θ : ℝ) (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) :
    ∀ᵐ x ∂wpField p.r, ∀ m : ℤ, (slide (regular ⊤ f.1) x).rep = sld p m f.1 x.rep →
      (∀ T, Disjoint (tsupport f.1) ((originRay p θ x.rep).trace T)) →
      originRay p θ (slide (regular ⊤ f.1) x).rep = (originRay p θ x.rep).addIndex (-m) := by
  obtain ⟨V, hV, hV'⟩ := exists_wins
  have h1 : ∀ᵐ x ∂wpField p.r, ∀ n, Disjoint (tsupport f.1) (closure (points (V n))) → ∀ m : ℤ,
      (slide (regular ⊤ f.1) x).rep = sld p m f.1 x.rep →
      SamePast (originRay p θ (slide (regular ⊤ f.1) x).rep) ((originRay p θ x.rep).addIndex (-m))
        ((originRay p θ x.rep).exitTime (V n)) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases h : Disjoint (tsupport f.1) (closure (points (V n)))
    · exact (origin_slide hp.2.2.1 (sector_q_lt hp) θ (hV n) (offSet f _ h)).mono fun x hx _ => hx
    · exact ae_of_all _ fun x h' => absurd h' h
  filter_upwards [h1, ae_nice_origin hp θ, ae_fine_origin hp θ] with x h2 ⟨e, i, he, hi⟩ hf m hm hT
  have key : ∀ T, SamePast (originRay p θ (slide (regular ⊤ f.1) x).rep) ((originRay p θ x.rep).addIndex (-m)) T := fun T => by
    obtain ⟨c1, c2⟩ := trace_facts hf.gen T
    obtain ⟨n, a1, a2⟩ := hV' _ _ c1 c2 (mem_insert _ _) (isClosed_tsupport f.1) (hT T).symm
    have hl : Leaves (V n) (originRay p θ x.rep) := by
      refine N22_1Fin.leaves_of (hV n).1 (hf.gen 0).1 (N20_0.continuous_of_generated hf.gen).2 ?_
      have hb : (points (V n))ᶜ ∈ Bornology.cobounded ℂ :=
        Bornology.isBounded_def.1 ((hV n).2.2.1.isBounded.subset subset_closure)
      have h3 : Tendsto (originRay p θ x.rep).η atTop (Bornology.cobounded ℂ) := by rw [hi]; exact he.top
      exact (h3.eventually hb).exists
    exact (h2 n a2 m hm).mono (lt_exit hl a1).le
  exact ray_eq (Prod.ext (funext fun t => (key t).U (mem_Iic.2 le_rfl)) (Prod.ext (funext fun t => (key t).X (mem_Iic.2 le_rfl))
    (funext fun t => (key t).η (mem_Iic.2 le_rfl))))

theorem sld_shift (m n : ℤ) (f : ℂ → ℝ) (g : PlaneField) :
    shift (sld p m f g) ((n + m : ℤ) * p.r) = shift g (n * p.r) + regular ⊤ f := by
  unfold sld
  rw [N25_2Pin.shift_shift, ← N22_1Fin.shift_add]
  congr 1; push_cast; ring

/-- **A slide off the walls.** -/
theorem sector_slid (hp : p.sector K) (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) :
    ∀ᵐ x ∂wpField p.r, (∀ T, Disjoint (tsupport f.1) ((originRay p (π/2) x.rep).trace T)) →
      (∀ T, Disjoint (tsupport f.1) ((originRay p (3*π/2) x.rep).trace T)) →
      ∃ m n : ℤ, (slide (regular ⊤ f.1) x).rep = sld p m f.1 x.rep ∧ sectorField p x = shift x.rep (n * p.r) ∧
        sectorField p (slide (regular ⊤ f.1) x) = shift (slide (regular ⊤ f.1) x).rep ((n + m : ℤ) * p.r) ∧
        sectorField p (slide (regular ⊤ f.1) x) = sectorField p x + regular ⊤ f.1 ∧
        walls p (slide (regular ⊤ f.1) x) = walls p x := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp.2.2.1
  filter_upwards [origin_far hp (π/2) f, origin_far hp (3*π/2) f, ae_nice_origin hp (π/2), ray_turned hp (π/2),
    ray_turned hp (3*π/2), slide_ae hr f (ray_turned hp (π/2)), slide_ae hr f (ray_turned hp (3*π/2))]
    with x a1 a2 ⟨e, i, he, hi⟩ a4 a5 a6 a7 b1 b2
  obtain ⟨m, hm⟩ := slide_rep f.1 hr x
  have hm' : (slide (regular ⊤ f.1) x).rep = sld p m f.1 x.rep := hm
  have c1 := a1 m hm' b1
  have c2 := a2 m hm' b2
  have g1 : (originRay p (π/2) x.rep).sequence.groundIndex = -i := by rw [hi]; exact N29_7Fin.groundIndex_sequence he i
  have g2 : (originRay p (π/2) (slide (regular ⊤ f.1) x).rep).sequence.groundIndex = -i + m := by
    rw [c1, hi, PlaneTurn.addIndex_addIndex, N29_7Fin.groundIndex_sequence he]; ring
  have e1 : sectorField p x = shift x.rep ((-i : ℤ) * p.r) := by rw [← g1]; rfl
  have e2 : sectorField p (slide (regular ⊤ f.1) x) = shift (slide (regular ⊤ f.1) x).rep ((-i + m : ℤ) * p.r) := by rw [← g2]; rfl
  refine ⟨m, -i, hm', e1, e2, ?_, ?_⟩
  · rw [e2, e1, hm', sld_shift]
  · have k (θ : ℝ) (h1 : ∀ m : ℤ, originRay p θ (shift x.rep (m * p.r)) = (originRay p θ x.rep).addIndex m)
        (h2 : ∀ m : ℤ, originRay p θ (shift (slide (regular ⊤ f.1) x).rep (m * p.r)) =
          (originRay p θ (slide (regular ⊤ f.1) x).rep).addIndex m)
        (h3 : originRay p θ (slide (regular ⊤ f.1) x).rep = (originRay p θ x.rep).addIndex (-m)) :
        (originRay p θ (sectorField p (slide (regular ⊤ f.1) x))).sequence = (originRay p θ (sectorField p x)).sequence := by
      rw [e1, e2, h1, h2, h3, PlaneTurn.addIndex_addIndex]
      congr 2; ring
    exact Prod.ext (k _ a4 a6 c1) (k _ a5 a7 c2)

/-- **The switched ray of the field of the sector under a slide off the walls.** -/
theorem run_slid (hp : p.sector K) {u : StrictPlan} (hu : u.valid) (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) :
    ∀ᵐ x ∂wpField p.r, (∀ T, Disjoint (tsupport f.1) ((originRay p (π/2) x.rep).trace T)) →
      (∀ T, Disjoint (tsupport f.1) ((originRay p (3*π/2) x.rep).trace T)) →
      ∀ T, Disjoint (tsupport f.1) ((run u p (sectorField p x)).e.trace T) →
        SamePast (run u p (sectorField p x + regular ⊤ f.1)).e (run u p (sectorField p x)).e T ∧
        (∀ t ≤ T, (run u p (sectorField p x + regular ⊤ f.1)).marks t = (run u p (sectorField p x)).marks t) ∧
        (run u p (sectorField p x + regular ⊤ f.1)).stages.filter (fun i => decide (i.2 ≤ T)) =
          (run u p (sectorField p x)).stages.filter (fun i => decide (i.2 ≤ T)) := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp.2.2.1
  filter_upwards [sector_slid hp f, run_far hp hu f, shiftStep K p u hp hu, slide_ae hr f (shiftStep K p u hp hu)]
    with x a1 a2 a3 a4 b1 b2 T hT
  obtain ⟨m, n, h1, h2, h3, h4, -⟩ := a1 b1 b2
  rw [← h4, h3, h2, a3, a4]
  rw [h2, a3] at hT
  obtain ⟨c1, c2⟩ := a2 m h1 T hT
  refine ⟨⟨fun t ht => ?_, fun t ht => c1.ray.X ht, fun t ht => c1.ray.η ht⟩, fun t ht => ?_, c2⟩
  · have := c1.ray.U ht
    show (run u p (slide (regular ⊤ f.1) x).rep).e.U t + ((n + m : ℤ) : ℝ) * fullTurn = (run u p x.rep).e.U t + n * fullTurn
    rw [this]
    show (run u p x.rep).e.U t + ((-m : ℤ) : ℝ) * fullTurn + _ = _
    push_cast; ring
  · show tw (-(2 * π * ((n + m : ℤ) : ℝ))) ((run u p (slide (regular ⊤ f.1) x).rep).marks t) = tw (-(2 * π * n)) ((run u p x.rep).marks t)
    rw [c1.marks t ht, tw_tw]
    congr 1; push_cast; ring

end IGBlueprint.Lib.N40_4Fin
