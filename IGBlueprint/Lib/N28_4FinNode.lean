import IGBlueprint.Lib.N28_4FinCoal
import IGBlueprint.Lib.N28_4FinTrace
import IGBlueprint.Lib.N28_4FinRkE
import IGBlueprint.Lib.N26_3FinPlaneRec
import IGBlueprint.S22
import IGBlueprint.S26Inverse

/-!
# Node 28.4: assembly

* `graph28_3`: the ray is a function of the field (28.3, from the frozen 27.5 and 28.2, `n28_3_of`).
* `aem_geometry`, `recovers_geometry`, `clause_one`: the geometries are read from the field.
* `ae_coalesce`, `clause_two`: two distinct seeds.
* `clause_three`: a dense family determines the field, by the sealed 26.3.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin

theorem chi_pos' {k : ℝ} (hk : flowing k) : 0 < chi k := by
  have h := Real.sqrt_pos.2 hk.1
  have h2 : Real.sqrt k < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2^2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt hk.1.le hk.2
  unfold chi QuantumZipper.chiC
  rw [sub_pos, div_lt_div_iff₀ (by norm_num) h]
  nlinarith

theorem graph28_3 (h27 : Frozen27_5) (h28 : Frozen28_2) {k : ℝ} (hk : flowing k) : PlaneGraph (sd k) ∧ (∃ F, PlaneVersion (sd k) F) ∧
    ∀ U m, properData U m → ProperGraph (sd k) U m := by
  have h := n28_3_of h27 h28 k 0 0 hk (by linarith [chi_pos' hk])
  exact ⟨h.2.2.1, h.2.2.2.1, fun U m hU => (h.2.2.2.2 U m hU).1⟩

variable {Ω : Type} [MeasurableSpace Ω] {k θ : ℝ} {P : Measure Ω}

/-- The geometry of one ray is measurable. -/
theorem aem_geometry {b : Background} {z : ℂ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hk : flowing k)
    (hb : b.fits (sd k)) (hP : IsProbabilityMeasure P) (hh : HasLawOn P h b.law)
    (hs : RaySample b (sd k) P z θ h γ) : AEMeasurable (fun x => Ray.geometry b.U z (γ x)) P := by
  have hS : SameField b k P (fun _ : ℕ => z) (fun _ => θ) h (fun x _ => γ x) :=
    ⟨hk, hb, hP, hh, fun _ => hs⟩
  by_cases hU : b.U = ⊤
  · rcases N25_1Fin.bg_cases hb with ⟨h1, -⟩ | ⟨-, rfl⟩
    · exact absurd hU h1
    · exact aemeasurable_pi_iff.1 (N26_3Fin.aem_plane IGBlueprint.n21_2 (good hk) hS) 0
  · obtain ⟨c, W, V, m, J, H⟩ := N26_3Fin.exists_properRay IGBlueprint.n22_1 hS hU 0
    exact H.aem_geometry

/-- The geometry of one ray is read from the field. -/
theorem recovers_geometry (h27 : Frozen27_5) (h28 : Frozen28_2) {b : Background} {z : ℂ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hk : flowing k)
    (hb : b.fits (sd k)) (hh : HasLawOn P h b.law) (hs : RaySample b (sd k) P z θ h γ) :
    Recovers P h (fun x => Ray.geometry b.U z (γ x)) := by
  obtain ⟨-, ⟨F, hF⟩, hproper⟩ := graph28_3 h27 h28 hk
  refine ⟨hh.1, ?_⟩
  rcases N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨-, rfl⟩
  · obtain ⟨hz, -, hs⟩ := hs
    have hs' : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * (sd k).σ) (h x)))
        (maximal (sd k) (around U z) fun w => m (w + z) + θ * (sd k).σ) :=
      by rw [ite_eq_right hU] at hs; exact hs
    have hU' : U ≠ ⊤ := hU
    obtain ⟨-, f, hf, hfe⟩ := hproper _ _
      (N30_2Around.properData_around (θ * (sd k).σ) h1 hU h3 h2 hz)
    have hmap : Measurable fun Z : OpenPath => fun j => (Z j).map (translate z) :=
      measurable_pi_iff.2 fun j =>
        (N26_3Fin.measurable_mapCurve (N30_2Trace.continuous_translate z)).comp (measurable_pi_apply j)
    have hmv : Measurable (moveField (around U z) z (θ * (sd k).σ) : Fld U → Fld (around U z)) :=
      measurable_moveField fun w hw => by
        rw [N30_2Around.points_around hU'] at hw; exact hw
    refine ⟨_, hmap.comp (hf.comp ((N22_1Fin.measurable_reduceField (sd k).r).comp hmv)), ?_⟩
    rw [← hs'.2] at hfe
    filter_upwards [ae_of_ae_map hs'.1 hfe] with x hx
    funext j
    exact congrArg (fun c : Curve => c.map (translate z)) (congrFun hx j)
  · obtain ⟨S, hSm, hS, hSe⟩ := exists_sample (good hk) hF z θ
    have hl : HasLawOn (plaw (sd k)) id (plaw (sd k)) := ⟨aemeasurable_id, Measure.map_id⟩
    have hg := aem_geometry (b := .plane (sd k).r) hk hb (isProb_plaw (good hk)) hl hS
    obtain ⟨G, hGm, h1⟩ := hg
    refine ⟨G, hGm, ?_⟩
    have hh' : P.map h = plaw (sd k) := hh.2
    rw [← hh'] at h1
    replace h1 := ae_of_ae_map hh.1 h1
    filter_upwards [h1, sample_eq hF hSe hh hs] with x hx hx'
    rw [← hx, hx']

theorem clause_one (h27 : Frozen27_5) (h28 : Frozen28_2) {ι : Type} [Countable ι] {b : Background} {z : ι → ℂ} {h : Ω → Fld b.U}
    {γ : Ω → ι → Ray} (hf : SameField b k P z (fun _ => θ) h γ) :
    Recovers P h (fun x => geometries b.U z (γ x)) := by
  obtain ⟨hk, hb, hP, hh, hs⟩ := hf
  choose f hf hfe using fun i => (recovers_geometry h27 h28 hk hb hh (hs i)).2
  refine ⟨hh.1, fun y i => f i y, measurable_pi_iff.2 hf, ?_⟩
  filter_upwards [ae_all_iff.2 hfe] with x hx
  exact funext hx

/-- The trace misses a fixed point other than the seed. -/
theorem ae_ne (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F)
    (θ : ℝ) {z w : ℂ} (hzw : z ≠ w) : ∀ᵐ h ∂plaw (sd k), ∀ s, ln F θ z h s ≠ w := by
  have h1 : IsEntrance (sd k) (entrance (sd k)) := Classical.epsilon_spec (IGBlueprint.n21_2 _ (good hk)).2
  have h2 : ∀ᵐ y ∂entrance (sd k), w - z ∉ range y.1.η :=
    ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable
      (h1.1.1 ▸ ae_notMem_range (good hk) hk.2 (sub_ne_zero.2 hzw.symm))
  filter_upwards [ae_read (good hk) hF z (θ * (sd k).σ) h2] with h hh s hs
  exact hh ⟨s, eq_sub_of_add_eq hs⟩

/-- **Two distinct seeds**, for the canonical samples. -/
theorem ae_coalesce (h1 : Frozen27_1) (h27 : Frozen27_5) (h28 : Frozen28_2) (hk : flowing k)
    {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (θ : ℝ) {z w : ℂ} (hzw : z ≠ w) :
    ∀ᵐ h ∂plaw (sd k), ∀ i j : ℤ, coalesce k θ z w
      ((ray F θ z h).addIndex i).sequence ((ray F θ w h).addIndex j).sequence := by
  have hG := (graph28_3 h27 h28 hk).1
  have hinj : ∀ v, ∀ᵐ h ∂plaw (sd k), k ≤ 8/3 → Function.Injective (ln F θ v h) := fun v => by
    by_cases hk' : k ≤ 8/3
    · exact (ae_injective hk hk' hF θ v).mono fun h hh _ => hh
    · exact .of_forall fun h hh => absurd hh hk'
  filter_upwards [ae_ray hk hF θ z, ae_ray hk hF θ w, ae_contact h27 h28 hk hG hF θ z w,
    ae_mrg h1 h27 h28 hk hG hF θ z w, ae_ne hk hF θ hzw, ae_ne hk hF θ hzw.symm, hinj z, hinj w]
    with h hz hw hc hm hxw hyz ix iy i j
  have hx : Ridge (ln F θ z h) z := hz.ridge z
  have hy : Ridge (ln F θ w h) w := hw.ridge w
  obtain ⟨s, t, hst, hl⟩ := exists_least hx hy hzw hxw hyz hm
  obtain ⟨hL, hM⟩ := isLeast_merger hx hy hst hl
  have hpx : (Passage.ray ⊤ z ((ray F θ z h).addIndex i).sequence k θ).pos = ln F θ z h :=
    funext fun t => hz.pos_eq t
  have hpy : (Passage.ray ⊤ w ((ray F θ w h).addIndex j).sequence k θ).pos = ln F θ w h :=
    funext fun t => hw.pos_eq t
  have hcx := hz.limitPath i z
  have hcy := hw.limitPath j w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcx]; exact hz.dirLimit i z
  · rw [hcy]; exact hw.dirLimit j w
  · rw [hcx]; exact run_one hx
  · rw [hcy]; exact run_one hy
  · refine cross_empty fun a b hab => ?_
    rw [hpx, hpy] at hab ⊢
    exact (hc a b hab).1
  · rw [hcx, hcy]
    change IsLeast ((crv (ln F θ z h) z).tailPairs (crv (ln F θ w h) w)) _
    rw [show (crv (pos (ray F θ z h) z) z).merger (crv (pos (ray F θ w h) w) w) = _ from hM]
    exact hL
  · intro hk'
    rw [hcx, hcy]
    exact cleanJoin_of hx hy hzw hxw hyz (fun s => hz.ne_seed s) (fun s => hw.ne_seed s) (ix hk') (iy hk')
      (fun a b hab => mat_of_rule hx hy (fun a b hab => (hc a b hab).1) ((hc a b hab).2 hk')) hst hl

/-- The ray of a sample is the lifted ray read from the field. -/
theorem sample_ray (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F)
    {z : ℂ} {h : Ω → PlaneField} {γ : Ω → Ray} (hh : HasLawOn P h (plaw (sd k)))
    (hs : RaySample (.plane (sd k).r) (sd k) P z θ h γ) :
    ∀ᵐ x ∂P, ∃ j : ℤ, γ x = ((ray F θ z (h x)).addIndex j).sequence := by
  obtain ⟨S, -, hS, hSe⟩ := exists_sample (good hk) hF z θ
  obtain ⟨e, he, hal⟩ := (ite_eq_left (show (Background.plane (sd k).r).U = ⊤ from rfl) ▸ hs.2.2 :
    ∃ e : Ω → PlaneRay, _)
  have h1 := graph_entrance (good hk) hF
  have h2 : ∀ᵐ y ∂entrance (sd k), F y.2 = y.1 := hF.2
  rw [← he.2] at h2
  filter_upwards [hal, ae_of_ae_map he.1 h2] with x ⟨j, _, hj⟩ hx
  refine ⟨j, ?_⟩
  rw [hj]
  congr 2
  exact hx.symm

theorem clause_two (h1 : Frozen27_1) (h27 : Frozen27_5) (h28 : Frozen28_2) {ι : Type} [Countable ι]
    {b : Background} {z : ι → ℂ} {h : Ω → Fld b.U} {γ : Ω → ι → Ray}
    (hf : SameField b k P z (fun _ => θ) h γ) (hU : b.U = ⊤) :
    ∀ᵐ x ∂P, ∀ i j, z i ≠ z j → coalesce k θ (z i) (z j) (γ x i) (γ x j) := by
  obtain ⟨hk, hb, hP, hh, hs⟩ := hf
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hk
  rcases N25_1Fin.bg_cases hb with ⟨h1, -⟩ | ⟨-, rfl⟩
  · exact absurd hU h1
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : z i = z j
  · exact .of_forall fun x hx => absurd hij hx
  have hh' : P.map h = plaw (sd k) := hh.2
  have hc := ae_coalesce h1 h27 h28 hk hF θ hij
  rw [← hh'] at hc
  replace hc := ae_of_ae_map hh.1 hc
  filter_upwards [hc, sample_ray hk hF hh (hs i), sample_ray hk hF hh (hs j)] with x hx ⟨a, ha⟩ ⟨c, hc⟩ _
  rw [ha, hc]
  exact hx a c

theorem clause_three {ι : Type} [Countable ι] {b : Background} {z : ι → ℂ} {h : Ω → Fld b.U}
    {γ : Ω → ι → Ray} (hf : SameField b k P z (fun _ => θ) h γ) (hU : b.U = ⊤)
    (hd : denseList b.U z) : Recovers P (fun x => geometries b.U z (γ x)) h := by
  obtain ⟨hk, hb, hP, hh, hs⟩ := id hf
  have : Nonempty ι := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h0 := hd.2 (show (0 : ℂ) ∈ points b.U by rw [hU]; trivial)
    rw [range_eq_empty, closure_empty] at h0
    exact h0
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hr : range (z ∘ e) = range z := he.range_comp z
  obtain ⟨-, f, hfm, hfe⟩ := (IGBlueprint.n26_3 b k P (z ∘ e) θ h (fun x n => γ x (e n))
    (by unfold denseList; rw [hr]; exact hd) ⟨hk, hb, hP, hh, fun n => hs (e n)⟩).1 (Or.inl hU)
  refine ⟨aemeasurable_pi_iff.2 fun i => aem_geometry hk hb hP hh (hs i),
    f ∘ fun Z n => Z (e n), hfm.comp (measurable_pi_iff.2 fun n => measurable_pi_apply (e n)), hfe⟩

end IGBlueprint.Lib.N28_4Fin
