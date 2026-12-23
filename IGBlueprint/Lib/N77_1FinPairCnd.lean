import IGBlueprint.Lib.N77_1FinPairFib
import IGBlueprint.Lib.N24_5K

/-!
# Node 77.1, one parameter: the conditional law of the second curve

`pair_cond`: for a conic pair of rays the curve of the second ray has the conditional law of `pairComponents'` over the curve of the
first ray. This is 29.8, read on the curves: the curve determines the normalized ray, and the companion determines the second curve.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_8Geo (Pair)
open IGBlueprint.Lib.N22_1Fin (StdAe Good)
open IGBlueprint.Lib.N28_2Fin (encR decR measurable_encR measurable_decR decR_encR)

/-- The sequence determines the canonical ray. -/
theorem ray_of_sequence {e e' : PlaneRay} (h : Nice e) (h' : Nice e') {i i' : ℤ} (he : (e.addIndex i).sequence = (e'.addIndex i').sequence) :
    e = e' :=
  eq_of_exitPath h h' fun n => by rw [←geometry_sequence h i n,←geometry_sequence h' i' n,he]

/-- The curve determines the canonical ray. -/
theorem ray_of_path {e e' : PlaneRay} (h : Nice e) (h' : Nice e') (f : Fine e) (f' : Fine e') (he : e.path = e'.path) : e = e' := by
  have hη := N24_5.eta_eq_of_path f.gen f'.gen (fine_inf f) (fine_inf f') he
  refine eq_of_exitPath h h' fun n => ?_
  have ht : e.exitTime (exhauster ⊤ n) = e'.exitTime (exhauster ⊤ n) := by
    unfold PlaneRay.exitTime; rw [hη]
  unfold PlaneRay.exitPath
  rw [ht]
  unfold PlaneRay.prefixTo
  rw [hη]

theorem nice_good {e : PlaneRay} (h : Nice e) (i : ℤ) (n : ℕ) : (e.addIndex i).sequence n ∈ Good :=
  seq_good (N26_1Fin.good_addIndex h.full.st.1 i) n

variable {s : Seed} {p : PairParameters}

theorem aem_path {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → PlaneRay} (hf : AEMeasurable f P) (h : ∀ᵐ x ∂P, Fine (f x)) :
    AEMeasurable (fun x => (f x).path) P :=
  (N24_5.measurable_pathM.comp_aemeasurable hf).congr (h.mono fun _ hx => (N24_5.path_eq_pathM (N24_5.mem_regSet hx.gen (fine_inf hx))).symm)

/-- **The conditional law of the second curve.** -/
theorem pair_cond (hs : s.good) (hk : s.q < 4) (hq : s.q = p.q) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (hstd : StdAe P)
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} (hg : conicPair s P θ h γ) (hd : θ 1 - θ 0 ∈ Ioo 0 (s.r/s.σ))
    (hw : coneWord s ((θ 1-θ 0)*s.σ) = p.word) {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ} (S : N29_8Fin.Smp P s θ h γ e j) :
    Conditional P (fun x => (e x 0).path) (fun x => (e x 1).path) (pairComponents' p) := by
  have hP := S.prob
  have hk0 : 0 < p.q := hq ▸ hs.1
  obtain ⟨K₀,g₀,hL₀⟩ := conditional_graphs (N29_5Closed.n29_5_of N27_5Closed.n27_5 N28_2Proof.n28_2)
    (N29_8Plane.plane_graphs_all N27_5Closed.n27_5 N28_2Proof.n28_2) hs hk hg hd
  obtain ⟨K,hKm,hKp,g1,hKe⟩ := given_borel g₀
  have hL : ∀ᵐ x ∂P, LensGraphs s (θ 0) (θ 1) (γ x 0).ground (K (γ x 0).ground) := by
    filter_upwards [ae_of_ae_map g₀.1 hL₀,hKe] with x h1 h2
    rwa [h2]
  have hA : AEMeasurable (fun x => (e x 0).path) P := aem_path (S.meas_e 0) (S.nice.mono fun x hx => (hx 0).2)
  have hB : AEMeasurable (fun x => (e x 1).path) P := aem_path (S.meas_e 1) (S.nice.mono fun x hx => (hx 1).2)
  have hcomp : AEMeasurable (fun x => (γ x 0).companion (γ x 1)) P := measurable_fst.comp_aemeasurable g1.2.1
  have hgc : ∀ᵐ x ∂P, ∀ n, (γ x 0).companion (γ x 1) n ∈ Good := by
    filter_upwards [S.nice,S.frozen] with x h1 h2 n
    rw [h2.2.1]; exact nice_good (h1 1).1 _ n
  have hgg : ∀ᵐ x ∂P, ∀ n, (γ x 0).ground n ∈ Good := by
    filter_upwards [S.nice,S.frozen] with x h1 h2 n
    have := nice_good (h1 0).1 0 n
    rwa [N26_1Fin.addIndex_zero,←h2.1] at this
  have seq0 (x : Ω) (h : (γ x 0).ground = (e x 0).sequence) : (γ x 0).ground = ((e x 0).addIndex 0).sequence := by
    rw [N26_1Fin.addIndex_zero]; exact h
  -- the second curve from the companion
  obtain ⟨C,hC,hCe⟩ := N26_1Fin.inj_factor hstd (measurable_encR.comp_aemeasurable hcomp) hB (c := id) (d := id) measurable_id measurable_id
    (ae_of_all _ fun _ => rfl) (E := {x | (∀ k, Nice (e x k)) ∧ (∀ n, (γ x 0).companion (γ x 1) n ∈ Good) ∧
      (γ x 0).companion (γ x 1) = (nu e j x).sequence})
    (by filter_upwards [S.nice,S.frozen,hgc] with x h1 h2 h3 using ⟨fun k => (h1 k).1,h3,h2.2.1⟩)
    (fun x hx y hy hxy => by
      have h1 : (γ x 0).companion (γ x 1) = (γ y 0).companion (γ y 1) := by
        rw [←decR_encR hx.2.1,←decR_encR hy.2.1]; exact congrArg decR hxy
      rw [hx.2.2,hy.2.2] at h1
      exact congrArg PlaneRay.path (ray_of_sequence (hx.1 1) (hy.1 1) h1))
  -- the first curve from the ground, and back
  obtain ⟨C₀,hC₀,hC₀e⟩ := N26_1Fin.inj_factor hstd (measurable_encR.comp_aemeasurable g1.1) hA (c := id) (d := id) measurable_id measurable_id
    (ae_of_all _ fun _ => rfl) (E := {x | Nice (e x 0) ∧ (∀ n, (γ x 0).ground n ∈ Good) ∧ (γ x 0).ground = (e x 0).sequence})
    (by filter_upwards [S.nice,S.frozen,hgg] with x h1 h2 h3 using ⟨(h1 0).1,h3,h2.1⟩)
    (fun x hx y hy hxy => by
      have h1 : (γ x 0).ground = (γ y 0).ground := by
        rw [←decR_encR hx.2.1,←decR_encR hy.2.1]; exact congrArg decR hxy
      rw [seq0 x hx.2.2,seq0 y hy.2.2] at h1
      exact congrArg PlaneRay.path (ray_of_sequence hx.1 hy.1 h1))
  obtain ⟨D,hD,hDe⟩ := N26_1Fin.inj_factor hstd hA g1.1 measurable_encR measurable_decR (hgg.mono fun x hx => decR_encR hx)
    (E := {x | Nice (e x 0) ∧ Fine (e x 0) ∧ (γ x 0).ground = (e x 0).sequence})
    (by filter_upwards [S.nice,S.frozen] with x h1 h2 using ⟨(h1 0).1,(h1 0).2,h2.1⟩)
    (fun x hx y hy hxy => by rw [hx.2.2,hy.2.2,ray_of_path hx.1 hy.1 hx.2.1 hy.2.1 hxy])
  let C' : Ray × PlaneField → Curve := fun y => C (encR y.1)
  have hC' : Measurable C' := hC.comp (measurable_encR.comp measurable_fst)
  let k' : Curve → Measure Curve := fun A => (K (D A)).map C'
  have hk' : Measurable k' := (Measure.measurable_map _ hC').comp (hKm.comp hD)
  have hk'p : ∀ A, IsProbabilityMeasure (k' A) := fun A => (Measure.isProbabilityMeasure_map_iff hC'.aemeasurable).2 inferInstance
  have g2 := N73_1Fin.given_map_right g1 hC'
  have g3 : Given P (fun x => (e x 0).path) (C' ∘ fun x => ((γ x 0).companion (γ x 1),(γ x 0).groundField s (h x))) k' :=
    N73_1Fin.given_push g2 (hC₀.comp measurable_encR) hC₀e hk' hk'p (by
      filter_upwards [hC₀e,hDe] with x h1 h2
      show (K (D (C₀ (encR (γ x 0).ground)))).map C' = (K (γ x 0).ground).map C'
      have h1' : (e x 0).path = C₀ (encR (γ x 0).ground) := h1
      rw [←h1',←h2])
  refine ⟨k',RMk.given_congr g3 (EventuallyEq.refl _ _) (hCe.mono fun x hx => hx.symm),?_⟩
  -- the fibres
  let F : Ω → Curve := fun x => (e x 0).path
  have g4 : Given P F (fun x => ((γ x 0).companion (γ x 1),(γ x 0).groundField s (h x))) fun A => K (D A) :=
    N73_1Fin.given_push g1 (hC₀.comp measurable_encR) hC₀e (hKm.comp hD) (fun A => hKp _) (by
      filter_upwards [hC₀e,hDe] with x h1 h2
      show K (D (C₀ (encR (γ x 0).ground))) = K (γ x 0).ground
      have h1' : (e x 0).path = C₀ (encR (γ x 0).ground) := h1
      rw [←h1',←h2])
  have hpair : ∀ᵐ x ∂P, Pair s (θ 0) (θ 1) (e x 0) (nu e j x) := by
    filter_upwards [N29_8Geo.ae_pair (N29_2Closed.n29_1_of N27_5Closed.n27_5 N28_2Proof.n28_2)
      (N29_2Closed.n29_2_of N27_5Closed.n27_5 N28_2Proof.n28_2) hs hk hg hd,S.nice,S.nu_fine,S.frozen] with x h1 h2 h3 h4
    exact h1 _ _ (h2 0).2 h3 h4.1 h4.2.1
  have g5 := given_fibre (S := N28_2Fin.RayStd × PlaneField) (c := fun y => (encR y.1,y.2)) (d := fun z => (decR z.1,z.2))
    ((measurable_encR.comp measurable_fst).prodMk measurable_snd) ((measurable_decR.comp measurable_fst).prodMk measurable_snd)
    hstd g4 (E := Prod.fst ⁻¹' {a : Ray | ∀ n, a n ∈ Good}) (measurable_fst meas_goodSeq) (fun y hy => Prod.ext (decR_encR hy) rfl) hgc
    (q := fun A y => ∀ e₁, Nice e₁ → Fine e₁ → e₁.path = A → ∃ e₂ : PlaneRay, y.1 = e₂.sequence ∧ Pair s (θ 0) (θ 1) e₁ e₂ ∧ C' y = e₂.path) (by
      filter_upwards [S.nice,S.frozen,hpair,hCe] with x h1 h2 h3 h4 e₁ h5 h6 h7
      obtain rfl := ray_of_path h5 (h1 0).1 h6 (h1 0).2 h7
      exact ⟨nu e j x,h2.2.1,h3,h4.symm⟩)
  refine N26_1Fin.ae_push hstd hA (q := fun A => pairComponents' p A (k' A)) ?_
  filter_upwards [g5,hL,hDe,S.nice,S.frozen] with x h1 h2 h3 h4 h5
  rw [h5.1] at h2
  have h6 : D (e x 0).path = (e x 0).sequence := h3.symm.trans h5.1
  show pairComponents' p (e x 0).path ((K (D (e x 0).path)).map C')
  have h7 := h1.1
  have h8 := h1.2
  simp only [F] at h7 h8
  rw [h6] at h7 h8 ⊢
  have := hKp (e x 0).sequence
  exact comp_of hk0 hq hw (h4 0).2 h7 hC' (h8.mono fun y hy => hy.2 _ (h4 0).1 (h4 0).2 rfl) h2

end IGBlueprint.Lib.N77_1Fin
