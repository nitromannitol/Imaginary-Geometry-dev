import IGBlueprint.Lib.Stm31_8
import IGBlueprint.Lib.N31_8FinBall
import IGBlueprint.Lib.N30_2FinAeFine
import IGBlueprint.Lib.N31_3FinDiscs

/-!
# Node 31.8: the frozen statement from the steps

`disc_linked`: on one disc of the domain the difference of the two fields is almost surely constant. `field_eq`: so it is constant in
the domain, and it vanishes by 31.4. `n31_8_of_steps`: the frozen statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

variable {Ω : Type} [MeasurableSpace Ω] {U V : Window} {P : Measure Ω} {m : ℂ → ℝ} {k θ φ : ℝ} {z w : ℕ → ℂ}
  {h₁ h₂ : Ω → Fld U} {γ₁ γ₂ δ₁ δ₂ : Ω → ℕ → Ray}

theorem ball_points (o : ℂ) (s : ℝ) : points (ballWin o s) = ball o s := isOpen_ball.interior_eq

/-- Values of a field on a set are those of its restriction. -/
theorem restrict_apply (hV : V ≤ U) (h : Fld U) {φ : Test U} (hφ : tsupport φ ⊆ points V) :
    ∃ ψ : Test V, (∀ z, ψ z = φ z) ∧ h φ = restrictField V h ψ := by
  let ψ : Test V := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  refine ⟨ψ, fun _ => rfl, ?_⟩
  rw [N25_2.restrictField_eq hV, InteractingSLE.GFF.restrictDist_apply]
  congr 1
  ext v
  exact (congrFun (InteractingSLE.GFF.coe_testIncl hV ψ) v).symm

/-- A completion differs from the local field by a multiple of the period. -/
theorem completed {r : ℝ} (hV : V ≤ U) {f : WPField r} {h : Fld U}
    (he : f.part V = reduceField r (restrictField V h)) :
    ∃ n : ℤ, ∀ φ : PlaneTest, tsupport φ ⊆ points V → ∀ ψ : Test U, (∀ z, ψ z = φ z) →
      f.rep φ = h ψ + n * r * ∫ z, φ z := by
  obtain ⟨n, hn⟩ := N25_2Pin.reduce_eq_iff.1 he.symm
  refine ⟨n, fun φ hφ ψ hψ => ?_⟩
  obtain ⟨a, ha, h1⟩ := restrict_apply (U := ⊤) le_top f.rep hφ
  have hψ' : tsupport ψ ⊆ points V := by
    have : (ψ : ℂ → ℝ) = φ := funext hψ
    rw [this]; exact hφ
  obtain ⟨b, hb, h2⟩ := restrict_apply hV h hψ'
  have hab : a = b := by ext v; rw [ha, hb, hψ]
  rw [h1, h2, hn, N25_2Pin.shift_apply, hab]
  congr 2
  exact integral_congr_ae (ae_of_all _ fun v => by rw [← hab, ha])

theorem exists_test {φ : PlaneTest} (hφ : tsupport φ ⊆ points U) : ∃ ψ : Test U, ∀ z, ψ z = φ z :=
  ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩, fun _ => rfl⟩

/-- Completions of the two fields. -/
theorem linked_one {r : ℝ} (hV : V ≤ U) {f₁ f₂ : WPField r} {a b : Fld U}
    (h1 : f₁.part V = reduceField r (restrictField V a)) (h2 : f₂.part V = reduceField r (restrictField V b)) :
    ∃ j : ℤ, ∀ A ⊆ points V, ∀ c : ℝ, Represents (a - b) A (fun _ => c) →
      Represents (f₁.rep - f₂.rep) A fun _ => c + j * r := by
  obtain ⟨n₁, e1⟩ := completed hV h1
  obtain ⟨n₂, e2⟩ := completed hV h2
  refine ⟨n₁ - n₂, fun A hA c hc φ hφ => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_test (U := U) (hφ.trans (hA.trans hV))
  have hψ' : (ψ : ℂ → ℝ) = φ := funext hψ
  have h3 := hc ψ (by rw [hψ']; exact hφ)
  have h4 : (a - b) ψ = a ψ - b ψ := rfl
  show f₁.rep φ - f₂.rep φ = _
  rw [e1 φ (hφ.trans hA) ψ hψ, e2 φ (hφ.trans hA) ψ hψ, integral_const_mul]
  rw [h4, integral_const_mul, hψ'] at h3
  push_cast
  linear_combination h3

/-- Two completions of one field. -/
theorem linked_two {r : ℝ} (hV : V ≤ U) {f₁ f₂ : WPField r} {a : Fld U}
    (h1 : f₁.part V = reduceField r (restrictField V a)) (h2 : f₂.part V = reduceField r (restrictField V a)) :
    ∃ j : ℤ, ∀ A ⊆ points V, Represents (f₁.rep - f₂.rep) A fun _ => j * r := by
  obtain ⟨j, hj⟩ := linked_one hV h1 h2
  refine ⟨j, fun A hA => ?_⟩
  have := hj A hA 0 fun φ _ => by simp
  simpa using this

/-- **One disc.** -/
theorem disc_const (hSk : Skeleton) (hLL : LocalLaw) (hC : Complete) (hB : PlaneBanks) (hJ : JumpArc)
    (a₁ : denseRays P m k θ z h₁ γ₁) (a₂ : denseRays P m k θ z h₂ γ₂)
    (b₁ : denseRays P m k φ w h₁ δ₁) (b₂ : denseRays P m k φ w h₂ δ₂)
    (ha : ∀ᵐ x ∂P, geometries U z (γ₁ x) = geometries U z (γ₂ x))
    (hb : ∀ᵐ x ∂P, geometries U w (δ₁ x) = geometries U w (δ₂ x))
    (hθ : ((¬ ∃ i : ℤ, 2 / (4 - k) = i) ∧ φ = θ) ∨ differentAngles θ φ) {o : ℂ} {s : ℝ} (hs : 0 < s)
    (ho : insideCompactly (ballWin o (6 * s)) U) :
    ∀ᵐ x ∂P, ∃ c, Represents (h₁ x - h₂ x) (ball o s) fun _ => c := by
  obtain ⟨-, -, hk, -, hPr, -⟩ := id a₁
  have hw := (N22_1Fin.isWPField_wpField (N31_3Fin.period_pos hk)).1
  set V := ballWin o (4 * s) with hVd
  have hVU : V ≤ U := by
    intro v hv
    refine ho.2 (subset_closure ?_)
    have hv' : v ∈ ball o (4 * s) := by rw [← ball_points]; exact hv
    rw [ball_points]
    exact ball_subset_ball (by linarith) hv'
  have hsV : ball o s ⊆ points V := by rw [ball_points]; exact ball_subset_ball (by linarith)
  obtain ⟨K₁, kg1, k1⟩ := hSk P m k θ z h₁ h₂ γ₁ γ₂ a₁ a₂ ha o s hs ho
  obtain ⟨K₂, kg2, k2⟩ := hSk P m k φ w h₁ h₂ δ₁ δ₂ b₁ b₂ hb o s hs ho
  obtain ⟨l1, l1'⟩ := hLL P m k θ z h₁ γ₁ a₁ o s hs ho
  obtain ⟨l2, l2'⟩ := hLL P m k θ z h₂ γ₂ a₂ o s hs ho
  rcases hθ with ⟨hni, rfl⟩ | hdif
  · have key := hC P (wpField (period k)) (fun f => f.part V) K₁ K₂ _ _ kg1 kg2 l1 l2 l1' l2'
      (fun f g => Rules k (φ + π) (φ + π) f.rep g.rep) (hB k (φ + π) (φ + π) hk)
      (fun x f => f.part V = reduceField (period k) (restrictField V (h₁ x)) ∧ Skel k φ (h₁ x - h₂ x) o s f.rep)
      (fun x f => f.part V = reduceField (period k) (restrictField V (h₂ x)) ∧ Skel k φ (h₁ x - h₂ x) o s f.rep)
      (k1.mono fun x hx => hx .left) (k2.mono fun x hx => hx .right)
    filter_upwards [key] with x ⟨f₁, f₂, ⟨e1, s1⟩, ⟨e2, s2⟩, hR⟩
    obtain ⟨j, hj⟩ := linked_one hVU e1 e2
    exact ball_const hJ hk (hsV.trans hVU) s1 s2 hR (.inl ⟨hni, rfl, j, fun A hA => hj A (hA.trans hsV)⟩)
  · have key := hC P (wpField (period k)) (fun f => f.part V) K₁ K₂ _ _ kg1 kg2 l1 l1 l1' l1'
      (fun f g => Rules k (θ + π) (φ + π) f.rep g.rep) (hB k (θ + π) (φ + π) hk)
      (fun x f => f.part V = reduceField (period k) (restrictField V (h₁ x)) ∧ Skel k θ (h₁ x - h₂ x) o s f.rep)
      (fun x f => f.part V = reduceField (period k) (restrictField V (h₁ x)) ∧ Skel k φ (h₁ x - h₂ x) o s f.rep)
      (k1.mono fun x hx => hx .left) (k2.mono fun x hx => hx .left)
    filter_upwards [key] with x ⟨f₁, f₂, ⟨e1, s1⟩, ⟨e2, s2⟩, hR⟩
    obtain ⟨j, hj⟩ := linked_two hVU e1 e2
    exact ball_const hJ hk (hsV.trans hVU) s1 s2 hR (.inr ⟨hdif, j, fun A hA => hj A (hA.trans hsV)⟩)

/-- Countably many discs suffice. -/
theorem exists_disc_near {p : ℂ} (hp : p ∈ points U) :
    ∃ (n : ℕ) (q : ℚ), 0 < (q : ℝ) ∧ insideCompactly (ballWin (TopologicalSpace.denseSeq ℂ n) (6 * q)) U ∧
      ∃ s : ℝ, 0 < s ∧ ball p s ⊆ ball (TopologicalSpace.denseSeq ℂ n) q := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 U.isOpen p hp
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 8 by positivity)
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt p (half_pos hq)
  have h1 : closure (points (ballWin (TopologicalSpace.denseSeq ℂ n) (6 * q))) ⊆ closedBall (TopologicalSpace.denseSeq ℂ n) (6 * q) := by
    rw [ball_points]; exact closure_ball_subset_closedBall
  refine ⟨n, q, hq, ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h1, h1.trans fun v hv => hεU ?_⟩,
    q / 2, half_pos hq, fun v hv => ?_⟩
  · rw [mem_ball]; rw [mem_closedBall] at hv
    have := dist_triangle v (TopologicalSpace.denseSeq ℂ n) p
    rw [dist_comm (TopologicalSpace.denseSeq ℂ n) p] at this
    linarith
  · rw [mem_ball] at hv ⊢
    have := dist_triangle v p (TopologicalSpace.denseSeq ℂ n)
    linarith

/-- **The two fields are equal.** -/
theorem field_eq (hSk : Skeleton) (hLL : LocalLaw) (hC : Complete) (hB : PlaneBanks) (hJ : JumpArc) (hG : Glue)
    (a₁ : denseRays P m k θ z h₁ γ₁) (a₂ : denseRays P m k θ z h₂ γ₂)
    (b₁ : denseRays P m k φ w h₁ δ₁) (b₂ : denseRays P m k φ w h₂ δ₂)
    (ha : ∀ᵐ x ∂P, geometries U z (γ₁ x) = geometries U z (γ₂ x))
    (hb : ∀ᵐ x ∂P, geometries U w (δ₁ x) = geometries U w (δ₂ x))
    (hθ : ((¬ ∃ i : ℤ, 2 / (4 - k) = i) ∧ φ = θ) ∨ differentAngles θ φ) : ∀ᵐ x ∂P, h₁ x = h₂ x := by
  have hm := a₁.1
  have := a₁.2.2.2.2.1
  have hlaw : ∀ {γ : Ω → ℕ → Ray} {h : Ω → Fld U}, denseRays P m k θ z h γ → HasLawOn P h (gffLaw U m) := fun a => by
    have h1 := a.2.2.2.2.2.1
    rwa [Background.law, ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hm.2.1)] at h1
  have e1 := hlaw a₁
  have e2 := hlaw a₂
  have h1 : ∀ᵐ x ∂P, ∀ (n : ℕ) (q : ℚ), 0 < (q : ℝ) → insideCompactly (ballWin (TopologicalSpace.denseSeq ℂ n) (6 * q)) U →
      ∃ c, Represents (h₁ x - h₂ x) (ball (TopologicalSpace.denseSeq ℂ n) q) fun _ => c := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < (q : ℝ) ∧ insideCompactly (ballWin (TopologicalSpace.denseSeq ℂ n) (6 * q)) U
    · exact (disc_const hSk hLL hC hB hJ a₁ a₂ b₁ b₂ ha hb hθ hq.1 hq.2).mono fun x hx _ _ => hx
    · exact .of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hq
  have h2 : ∀ᵐ x ∂P, ∃ c, h₁ x = shift (h₂ x) c := by
    filter_upwards [h1] with x hx
    obtain ⟨c, hc⟩ := hG U (h₁ x - h₂ x) hm.2.2.1.isPreconnected fun p hp => by
      obtain ⟨n, q, hq, ho, s, hs, hsub⟩ := exists_disc_near hp
      obtain ⟨c, hc⟩ := hx n q hq ho
      exact ⟨s, hs, c, fun ψ hψ => hc ψ (hψ.trans hsub)⟩
    refine ⟨c, ?_⟩
    rw [shift, ← hc, add_sub_cancel]
  have h3 := Lib.N31_4.pinning P m hm _ _ (N30_2Fin.gff_mk hm.1 hm.2.2.2 e1) (N30_2Fin.gff_mk hm.1 hm.2.2.2 e2) (by
    filter_upwards [h2, e1.1.ae_eq_mk, e2.1.ae_eq_mk] with x hx hx1 hx2
    rw [← hx1, ← hx2]; exact hx)
  filter_upwards [h3, e1.1.ae_eq_mk, e2.1.ae_eq_mk] with x hx hx1 hx2
  rw [hx1, hx2]; exact hx

/-- **The frozen statement from the steps.** -/
theorem n31_8_of_steps (hSk : Skeleton) (hLL : LocalLaw) (hC : Complete) (hB : PlaneBanks) (hJ : JumpArc) (hG : Glue)
    (hP : Pairs) : IGBlueprint.Lib.Stm.n31_8 := by
  intro Ω _ U P m k θ z h γ ha Y
  have hY : AEMeasurable Y P := N31_3Fin.aem_geometries ha.2.2
  refine ⟨fun hni => ?_, fun φ w δ hdif hb => ?_⟩
  · obtain ⟨Ω', _, Q, h₁, h₂, γ₁, γ₂, δ₁, δ₂, a₁, a₂, b₁, b₂, e1, e2, hrec⟩ := hP P m k θ θ z z h γ γ ha ha
    obtain ⟨-, f, hf, hfe⟩ := hrec (field_eq hSk hLL hC hB hJ hG a₁ a₂ b₁ b₂ e1 e2 (.inl ⟨hni, rfl⟩))
    exact ⟨hY, fun y => f (y, y), hf.comp (measurable_id.prodMk measurable_id), hfe⟩
  · obtain ⟨Ω', _, Q, h₁, h₂, γ₁, γ₂, δ₁, δ₂, a₁, a₂, b₁, b₂, e1, e2, hrec⟩ := hP P m k θ φ z w h γ δ ha hb
    exact hrec (field_eq hSk hLL hC hB hJ hG a₁ a₂ b₁ b₂ e1 e2 (.inr hdif))

end IGBlueprint.Lib.N31_8Fin
