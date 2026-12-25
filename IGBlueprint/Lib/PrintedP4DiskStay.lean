import IGBlueprint.Lib.PrintedP11Window
import IGBlueprint.Lib.N28_2Fresh
import IGBlueprint.Lib.N29_12FinRead
import Batteries.Tactic.OpenPrivate

/-!
# Two disk flow lines of one angle which share a stretch stay together

The flow lines of a travel disk, of the same angle, read from one field whose disks lie compactly
in the domain: a stretch which they share goes on until one of the two leaves its disk. In the
plane this is the merging of flow lines (IG IV 1.7 (ii)) for two distinct points and, for one
point, the fact that a flow line does not retrace itself. The disk flow lines are stopped traces of
the plane lines, and the property passes to the field of a proper domain by local absolute
continuity on the two collars together.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4 IGBlueprint.Lib.N28_2Fin
  IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

open private pc Run run_of_passages from IGBlueprint.Lib.PrintedP11Window

/-- A flow line does not run twice through one stretch. -/
theorem no_retrace {e : PlaneRay} (he : Nice e) {z : ℂ} {A : Passage} (hA : Tame A)
    (eA : A.pos = pos e z) {s t u v : ℝ} (hsu : s < u) (htv : t < v)
    (h : A.piece s u = A.piece t v) : s = t := by
  have key : ∀ s t u v : ℝ, s < u → t < v → A.piece s u = A.piece t v → ¬ s < t := by
    intro s t u v hsu htv h hst
    obtain ⟨-, ψ, hm, hc, hs, -, heq⟩ := match_of_piece hA hA hsu htv h
    set x := min t u with hx
    have hsx : s < x := lt_min hst hsu
    have hxu : x ≤ u := min_le_right _ _
    have hxt : x ≤ t := min_le_left _ _
    have htψ : t < ψ x := hs ▸ hm (left_mem_Icc.2 hsu.le) ⟨hsx.le, hxu⟩ hsx
    have hη : Continuous e.η := by
      have h1 : e.η = fun r => A.pos r - z := by
        rw [eA]; funext r; simp [pos]
      rw [h1]; exact hA.cont.sub continuous_const
    refine ((he.ord (ψ x)).1 t (ψ x) htψ le_rfl).1 ?_
    rw [IGBlueprint.Lib.N28_2.finiteTrace_portion htψ.le hη.continuousOn]
    rintro _ ⟨r, hr, rfl⟩
    have hsub : Icc s x ⊆ Icc s u := Icc_subset_Icc_right hxu
    have hr' : r ∈ Icc (ψ s) (ψ x) := by rwa [hs]
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hsx.le (hc.mono hsub) hr'
    have h1 : A.pos (ψ y) = A.pos y := heq (hsub hy)
    rw [eA] at h1
    have h2 : e.η (ψ y) = e.η y := add_right_cancel h1
    rw [h2]
    exact mem_insert_of_mem _ (mem_image_of_mem _ (hy.2.trans hxt))
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd h1 (key s t u v hsu htv h)
  · exact h1
  · exact absurd h1 (key t s v u htv hsu h.symm)

theorem stayTogether_self {e : PlaneRay} (he : Nice e) {z : ℂ} {A B : Passage} (hA : Tame A)
    (hB : Tame B) (eA : A.pos = pos e z) (eB : B.pos = pos e z) : StayTogether A B := by
  have hpiece : ∀ a b, B.piece a b = A.piece a b := fun a b => by
    unfold Passage.piece; rw [eA, eB]
  rintro s t ⟨u, -, v, -, hsu, htv, hp⟩
  rw [hpiece] at hp
  obtain rfl := no_retrace he hA eA hsu htv hp
  have hT : ∀ T : ℝ, ∃ w ∈ A.I, ∃ w' ∈ B.I, T ≤ w ∧ T ≤ w' ∧ s < w ∧ s < w' ∧
      A.piece s w = B.piece s w' := fun T =>
    ⟨max T (s+1), hA.all ▸ mem_univ _, max T (s+1), hB.all ▸ mem_univ _, le_max_left _ _,
      le_max_left _ _, (lt_add_one s).trans_le (le_max_right _ _),
      (lt_add_one s).trans_le (le_max_right _ _), (hpiece _ _).symm⟩
  refine ⟨fun T _ => ?_, fun T _ => ?_⟩
  · obtain ⟨w, hw, w', hw', h1, -, h2, h3, h4⟩ := hT T
    exact ⟨w, hw, w', hw', h1, h2, h3, h4⟩
  · obtain ⟨w, hw, w', hw', -, h1, h2, h3, h4⟩ := hT T
    exact ⟨w, hw, w', hw', h1, h2, h3, h4⟩

/-- Every stretch shared by the traces `c` and `c'`, read from `w` and `w'` as stopped traces of two
lines, goes on until one of the two traces ends. -/
def Stretches (w w' : ℂ) (c c' : Curve) : Prop :=
  ∃ (e e' : PlaneRay) (T T' : ℝ) (A B : Passage), Tame A ∧ Tame B ∧
    A.pos = pos e w ∧ B.pos = pos e' w' ∧ Stp e T c ∧ Stp e' T' c' ∧
    ∀ s t u₀ v₀ : ℝ, s < u₀ → u₀ ≤ T → t < v₀ → v₀ ≤ T' → A.piece s u₀ = B.piece t v₀ →
      ∃ u v, u ≤ T ∧ v ≤ T' ∧ s < u ∧ t < v ∧ A.piece s u = B.piece t v ∧
        A.pos u = B.pos v ∧ (u = T ∨ v = T')

/-- The flow line of angle `θ` from `w` of the travel disk `D`, read from the field `h`. -/
def diskLine (D : TravelDisk) (k θ : ℝ) (w : ℂ) {U : Window} (h : Fld U) : Curve :=
  D.graph k w (reduceField (sd k).r (moveField (around D.collar w) w (θ * (sd k).σ) h))

/-- The plane: a.s. the stopped traces of the lines from `w` and `w'` run together. -/
private theorem plane_stretches {k : ℝ} (hk : flowing k)
    {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (θ : ℝ) (w w' : ℂ) :
    ∀ᵐ g ∂plaw (sd k), ∀ W₀ W₁ : Window,
      Stretches w w' ((ray F θ w g).exitPath W₀) ((ray F θ w' g).exitPath W₁) := by
  set z : Fin 2 → ℂ := ![w, w'] with hz
  choose S _ hS hSe using fun i : Fin 2 => exists_ray_sample hk hF θ (z i)
  have htame : ∀ i, ∀ᵐ g ∂plaw (sd k), Tame (Passage.ray ⊤ (z i) (S i g) k θ) := fun i =>
    IGBlueprint.Lib.N29_11.ae_tame (b := .plane (sd k).r) hk (fits_plane hk) rfl
      (isProb_plaw (good hk)) ⟨aemeasurable_id, Measure.map_id⟩ (hS i)
  have hstay : ∀ᵐ g ∂plaw (sd k),
      StayTogether (Passage.ray ⊤ (z 0) (S 0 g) k θ) (Passage.ray ⊤ (z 1) (S 1 g) k θ) := by
    by_cases hww : z 0 = z 1
    · filter_upwards [htame 0, htame 1, ae_ray hk hF θ (z 0), ae_ray hk hF θ (z 1), hSe 0, hSe 1]
        with g t₀ t₁ n₀ n₁ ⟨j₀, e₀⟩ ⟨j₁, e₁⟩
      have eA : (Passage.ray ⊤ (z 0) (S 0 g) k θ).pos = pos (ray F θ (z 0) g) (z 0) := by
        rw [e₀]; exact funext fun t => n₀.pos_eq t
      have eB : (Passage.ray ⊤ (z 1) (S 1 g) k θ).pos = pos (ray F θ (z 0) g) (z 0) := by
        rw [e₁, hww]; exact funext fun t => n₁.pos_eq t
      exact stayTogether_self n₀ t₀ t₁ eA eB
    · have hfam : SameField (.plane (sd k).r) k (plaw (sd k)) z (fun _ => θ) id
          (fun g i => S i g) :=
        ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, fun i => hS i⟩
      exact merged_stay_plane (.plane (sd k).r) rfl k (plaw (sd k)) z (fun _ => θ) id
        (fun g i => S i g) hfam hww
  filter_upwards [hstay, htame 0, htame 1, ae_ray hk hF θ (z 0), ae_ray hk hF θ (z 1),
    hSe 0, hSe 1] with g h1 t₀ t₁ n₀ n₁ ⟨j₀, e₀⟩ ⟨j₁, e₁⟩ W₀ W₁
  have eA : (Passage.ray ⊤ (z 0) (S 0 g) k θ).pos = pos (ray F θ (z 0) g) (z 0) := by
    rw [e₀]; exact funext fun t => n₀.pos_eq t
  have eB : (Passage.ray ⊤ (z 1) (S 1 g) k θ).pos = pos (ray F θ (z 1) g) (z 1) := by
    rw [e₁]; exact funext fun t => n₁.pos_eq t
  have s₀ := stp_of_nice n₀ W₀
  have s₁ := stp_of_nice n₁ W₁
  have hrun := run_of_passages t₀ t₁ eA eB h1 s₀ s₁
  refine ⟨_, _, _, _, _, _, t₀, t₁, eA, eB, s₀, s₁, fun s t u₀ v₀ hsu hu htv hv hp => ?_⟩
  have hpA : ∀ a b, (Passage.ray ⊤ (z 0) (S 0 g) k θ).piece a b
      = pc (pos (ray F θ (z 0) g) (z 0)) a b := fun a b => by rw [← eA]; rfl
  have hpB : ∀ a b, (Passage.ray ⊤ (z 1) (S 1 g) k θ).piece a b
      = pc (pos (ray F θ (z 1) g) (z 1)) a b := fun a b => by rw [← eB]; rfl
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7⟩ := hrun _ _ _ _ s₀ s₁ s t u₀ v₀ hsu hu htv hv
    (by rw [← hpA, ← hpB]; exact hp)
  exact ⟨u, v, h1, h2, h3, h4, by rw [hpA, hpB]; exact h5, by rw [eA, eB]; exact h6, h7⟩

private theorem collar_inside {D : TravelDisk} (hr : 0 < D.r) {U : Window}
    (h : insideCompactly D.outer U) (w : ℂ) :
    insideCompactly (around D.collar w) (around U w) := by
  have hc : points D.collar = Metric.ball D.z (2 * D.r) := Metric.isOpen_ball.interior_eq
  have ho : points D.outer = Metric.ball D.z (3 * D.r) := Metric.isOpen_ball.interior_eq
  have hsub : closure (points D.collar) ⊆ points D.outer := by
    rw [hc, ho]
    exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  have hK : IsCompact (closure (points D.collar)) := by
    rw [hc]
    exact (isCompact_closedBall D.z (2 * D.r)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have e : points (around D.collar w) = Homeomorph.addRight w ⁻¹' points D.collar := by
    ext x; exact mem_around
  unfold insideCompactly
  rw [e, ← Homeomorph.preimage_closure]
  refine ⟨(Homeomorph.addRight w).isCompact_preimage.2 hK, fun x hx => ?_⟩
  exact mem_around.2 ((hsub.trans (subset_closure.trans h.2)) hx)

/-- **Lemma c.** Two disk flow lines of one angle, read from a field of the domain on disks which
lie compactly in it, stay together. -/
theorem disk_lines_stretches {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ}
    (hk : flowing k) {b : Background} (hfit : b.fits (sd k)) {h : Ω → Fld b.U}
    (hh : HasLawOn P h b.law) (θ : ℝ) (D D' : TravelDisk)
    (hD : 0 < D.r ∧ ratPoint D.z ∧ (∃ q : ℚ, D.r = q) ∧ insideCompactly D.outer b.U)
    (hD' : 0 < D'.r ∧ ratPoint D'.z ∧ (∃ q : ℚ, D'.r = q) ∧ insideCompactly D'.outer b.U)
    {w w' : ℂ} (hw : w ∈ points D.inside) (hw' : w' ∈ points D'.inside) :
    ∀ᵐ x ∂P, Stretches w w' (diskLine D k θ w (h x)) (diskLine D' k θ w' (h x)) := by
  obtain ⟨hPG, ⟨F, hF⟩, -⟩ := graph28_3 @IGBlueprint.n27_5 @IGBlueprint.n28_2 hk
  have hr := IGBlueprint.Lib.N21_2.seed_r_pos (good hk)
  set z : Fin 2 → ℂ := ![w, w'] with hz
  set B : Fin 2 → Window := ![around D.collar w, around D'.collar w'] with hB
  have hI : ∀ i, insideCompactly (B i) (around b.U (z i)) := by
    intro i; fin_cases i
    exacts [collar_inside hD.1 hD.2.2.2 w, collar_inside hD'.1 hD'.2.2.2 w']
  set O := uw z B with hOdef
  have hO : insideCompactly O b.U := inside_uw hI
  have hOU : O ≤ b.U := subset_closure.trans hO.2
  have hm0 : ∀ u ∈ points (around D.collar w), u + w ∈ points O := maps_uw z B 0
  have hm1 : ∀ u ∈ points (around D'.collar w'), u + w' ∈ points O := maps_uw z B 1
  have hcol : (0:ℂ) ∈ points (around D.collar w) := by
    refine mem_around.2 ?_
    rw [zero_add]
    have hi : points D.inside = Metric.ball D.z D.r := Metric.isOpen_ball.interior_eq
    have hc : points D.collar = Metric.ball D.z (2 * D.r) := Metric.isOpen_ball.interior_eq
    rw [hi] at hw; rw [hc]
    exact Metric.ball_subset_ball (by linarith [hD.1]) hw
  have hne : (points O).Nonempty := ⟨0 + w, hm0 0 hcol⟩
  -- the property of the field on the two collars
  set p : Fld O → Prop := fun H => Stretches w w'
    (D.graph k w (rd k (around D.collar w) w (θ * (sd k).σ) H))
    (D'.graph k w' (rd k (around D'.collar w') w' (θ * (sd k).σ) H)) with hp
  have hrat : ∀ (E : TravelDisk), 0 < E.r → ratPoint E.z → (∃ q : ℚ, E.r = q) →
      ∀ v ∈ points E.inside, ∀ g : PlaneField, Gr F θ v g →
        E.graph k v ((nf (sd k).r v (θ * (sd k).σ) g).part (around E.collar v))
          = (ray F θ v g).exitPath (around E.inside v) := by
    rintro ⟨c, ρ⟩ hρ ⟨qx, qy, hc⟩ ⟨q, hq⟩ v hv g hg
    have hc' : c = ratC (qx, qy) := by
      rw [show c = (qx : ℂ) + (qy : ℂ) * Complex.I from hc]
      apply Complex.ext <;> simp [ratC]
    have hq' : ρ = (q : ℝ) := hq
    subst hc' hq'
    exact hg 0 (qx, qy) q hρ hv
  have key : ∀ᵐ g ∂plaw (sd k), p (pf k O g) := by
    filter_upwards [plane_stretches hk hF θ w w', ae_gr hk hPG hF θ w,
      ae_gr hk hPG hF θ w'] with g g1 g2 g3
    have e0 : rd k (around D.collar w) w (θ * (sd k).σ) (pf k O g)
        = (nf (sd k).r w (θ * (sd k).σ) g).part (around D.collar w) := by
      rw [part_nf hr]
      exact rd_pf hk hne le_top le_top (maps_top w) hm0 g
    have e1 : rd k (around D'.collar w') w' (θ * (sd k).σ) (pf k O g)
        = (nf (sd k).r w' (θ * (sd k).σ) g).part (around D'.collar w') := by
      rw [part_nf hr]
      exact rd_pf hk hne le_top le_top (maps_top w') hm1 g
    simp only [hp]
    rw [e0, e1, hrat D hD.1 hD.2.1 hD.2.2.1 w hw g g2,
      hrat D' hD'.1 hD'.2.1 hD'.2.2.1 w' hw' g g3]
    exact g1 _ _
  have hback : ∀ H : Fld b.U, p (pf k O H) →
      Stretches w w' (diskLine D k θ w H) (diskLine D' k θ w' H) := by
    intro H hH
    have e0 : rd k (around D.collar w) w (θ * (sd k).σ) (pf k O H)
        = reduceField (sd k).r (moveField (around D.collar w) w (θ * (sd k).σ) H) := by
      rw [rd_pf (V := around D.collar w) (U := b.U) hk hne hOU le_rfl
        (fun u hu => hOU (hm0 u hu)) hm0 H, IGBlueprint.Lib.N21_2.restrictField_self]
    have e1 : rd k (around D'.collar w') w' (θ * (sd k).σ) (pf k O H)
        = reduceField (sd k).r (moveField (around D'.collar w') w' (θ * (sd k).σ) H) := by
      rw [rd_pf (V := around D'.collar w') (U := b.U) hk hne hOU le_rfl
        (fun u hu => hOU (hm1 u hu)) hm1 H, IGBlueprint.Lib.N21_2.restrictField_self]
    simp only [hp] at hH
    rw [e0, e1] at hH
    exact hH
  rcases IGBlueprint.Lib.N25_1Fin.bg_cases hfit with ⟨hUt, U, m, rfl, hG, hm, -⟩ | ⟨-, rfl⟩
  · have hh' : HasLawOn P h (gffLaw U m) := by
      have h1 : (Background.proper U m).law = gffLaw U m := ite_eq_right hUt
      rwa [h1] at hh
    have h2 := ae_local hk hG hm hO hne (p := p) key
    rw [← hh'.2] at h2
    filter_upwards [ae_of_ae_map hh'.1 h2] with x hx
    exact hback _ hx
  · have h2 : ∀ᵐ g ∂(plaw (sd k)), Stretches w w' (diskLine (U := ⊤) D k θ w g)
        (diskLine (U := ⊤) D' k θ w' g) := by
      filter_upwards [key] with g hg
      exact hback g hg
    have hh' : HasLawOn P h (plaw (sd k)) := hh
    rw [← hh'.2] at h2
    exact ae_of_ae_map hh'.1 h2

end IGBlueprint.PrintedIV
