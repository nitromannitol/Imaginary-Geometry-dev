import IGBlueprint.Lib.N62_8FinPrMov
import IGBlueprint.Lib.N28_2Proof

/-!
# Node 62.8: a ray followed by fresh rays

`Shadow`: over a larger space there is a countable list of ordinary rays in a field which agrees with the given field in a
window, and every visit of the given ray in this window is a fresh visit of a ray of the list. `shadow_long`: the case in
which the ray may return (node 28.2 after the translation of the root to zero).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

variable {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W] {P : Measure Ω} {k : ℝ}

/-- **The ray `γ` is followed in the window `O` by fresh rays**, for the samples in `E`. -/
structure Shadow (J₀ : Measure W) (X : W → Ω) (k : ℝ) (b : Background) (z : ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → Ray)
    (O : Window) (E : Set Ω) {W' S : Type} [MeasurableSpace W'] [MeasurableSpace S] (J : Measure W') (Z : W' → W) (Y : W' → S)
    (Λ : Measure S) (c : Background) (w : ℕ → ℂ) (g : S → Fld c.U) (δ : S → ℕ → Ray) : Prop where
  prob : IsProbabilityMeasure J
  mZ : Measurable Z
  mY : Measurable Y
  fst : J.map Z = J₀
  snd : J.map Y ≪ Λ
  back : ∀ q : W' → Prop, (∀ᵐ e ∂J, q e) → ∀ᵐ x ∂J₀, ∃ e, Z e = x ∧ q e
  probΛ : IsProbabilityMeasure Λ
  fits : c.fits (sd k)
  law : HasLawOn Λ g c.law
  ray : ∀ i, RaySample c (sd k) Λ (w i) θ g (fun e => δ e i)
  le : O ≤ c.U
  field : ∀ᵐ e ∂J, X (Z e) ∈ E → restrictField O (g (Y e)) = restrictField O (h (X (Z e)))
  near : ∀ᵐ e ∂J, X (Z e) ∈ E → ∀ s ∈ (Passage.ray b.U z (γ (X (Z e))) k θ).I,
    (Passage.ray b.U z (γ (X (Z e))) k θ).pos s ∈ points O → ∃ i s',
      Twin (Passage.ray b.U z (γ (X (Z e))) k θ) (Passage.ray c.U (w i) (δ (Y e) i) k θ) s s' ∧
        (Passage.ray c.U (w i) (δ (Y e) i) k θ).fresh s'

theorem twin_moved {a b : Passage} {c : ℕ → Passage} {s : ℝ} {O' : Set ℂ} (hk : chi k ≠ 0) (pa : IsPath a) (pc : ∀ i, IsPath (c i))
    (ho : ∀ i, a.offset = (c i).offset) (hF : Followed a c k s O') {v : ℂ} {d : ℝ} (hb : mvP v d a = b) :
    ∃ i s', Twin b (mvP v d (c i)) s s' ∧ (mvP v d (c i)).fresh s' := by
  subst hb
  obtain ⟨i, r, u, τ, h1, h2, h3, h4, h5, -⟩ := hF
  have hsm : s ∈ Icc r u := ⟨h1.le, h2.le⟩
  exact ⟨i, τ s, Twin.ofInterior hk (mvP_track h4) (congrArg (· + d) (ho i)) ⟨h1, h2⟩ (mvP_path pa) (mvP_path (pc i)) h3
    (fun y hy => h5.2.1 (h4.maps hy)), mvP_fresh (h5.2.2 _ (h4.maps hsm))⟩

/-- **Rays with returns.** -/
theorem shadow_long (hk : flowing k) (hρ : (sd k).ρ < avoid k) (hP : IsProbabilityMeasure P) {b : Background} (hb : b.fits (sd k)) {z : ℂ} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hh : HasLawOn P h b.law) (hs : RaySample b (sd k) P z θ h γ) {q : ℂ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hqU : closedBall q ρ ⊆ points b.U) (hzq : z ∉ ball q ρ) :
    ∃ n : Ω → ℤ, ∀ (n₀ : ℤ) (J₀ : Measure W) [IsProbabilityMeasure J₀] (X : W → Ω), Measurable X → J₀.map X = P →
      ∃ (W' S : Type) (_ : MeasurableSpace W') (_ : MeasurableSpace S) (J : Measure W') (Z : W' → W) (Y : W' → S)
        (Λ : Measure S) (c : Background) (w : ℕ → ℂ) (g : S → Fld c.U) (δ : S → ℕ → Ray),
        Shadow J₀ X k b z θ h γ (ballWin q (ρ / 2)) {x | n x = n₀} J Z Y Λ c w g δ := by
  obtain ⟨b', h', n, eU, fits', hh', hs', hf⟩ := exists_root hk hb hh hs
  refine ⟨n, fun n₀ J₀ _ X hX hJ₀ => ?_⟩
  have hσ : (sd k).σ ≠ 0 := σ_ne (good hk) hk.2
  set r := (sd k).r with hr
  set V' := ballWin (q - z) ρ with hV'
  set O' := ballWin (q - z) (ρ / 2) with hO'
  set O := ballWin q (ρ / 2) with hO
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := q - z) hρ0
  have mem' : ∀ {y : ℂ} {t : ℝ}, y ∈ points (ballWin (q - z) t) ↔ y + z ∈ ball q t := fun {y t} => by
    rw [points_ball, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub]
  have hOU : O ≤ b.U := by
    show points O ⊆ points b.U
    rw [hO, points_ball]; exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hqU
  have hV'U : V' ≤ b'.U := fun y hy => by
    rw [eU]; exact N25_1Fin.mem_around.2 (hqU (ball_subset_closedBall (mem'.1 hy)))
  have hO'V : insideCompactly O' V' := inside_disc (by linarith)
  have hO'V' : O' ≤ V' := fun w hw => hO'V.2 (subset_closure hw)
  have h0 : (0 : ℂ) ∉ ball (q - z) ρ := fun h => hzq (by
    have := (mem' (y := 0) (t := ρ)).1 (by rw [points_ball]; exact h)
    rwa [zero_add] at this)
  have hl : ∀ N, (discSheet 0 (q - z) N).over V' := fun N => discSheet_over hρ0 h0 N
  obtain ⟨y, hy⟩ := exists_dense_seeds V' g1.1
  have hyV : ∀ i, y i ∈ points V' := fun i => hy.1 (mem_range_self i)
  set φ := θ + ((-n₀ : ℤ) : ℝ) * r / (sd k).σ with hφ
  have hφ' : -θ * (sd k).σ - ((-n₀ : ℤ) : ℝ) * r = -φ * chi k := period_ratio hσ θ (-n₀)
  have hS : OnSheet P k b' (sd k) θ h' (fun x => (γ x).addIndex (n x)) O' (discSheet 0 (q - z) 0) :=
    ⟨good hk, rfl, fits', hh', hs', hO'V'.trans hV'U, over_mono hO'V' (hl 0)⟩
  obtain ⟨Λ, J, C, j₁, back, -⟩ := exists_cast N22_1Fin.n22_1_of hk.2 hS (hl 0) g1 g2 g3 hV'U
    (disc_facts (half_pos hρ0)).1.1 hO'V hyV φ (J₀ := J₀) hX hJ₀
  have hJ := C.prob
  have C' : ∀ N, Cast J P Λ (fun e => X e.1) Prod.snd k b' (sd k) θ h' (fun x => (γ x).addIndex (n x)) O'
      (discSheet 0 (q - z) N) V' y φ Prod.fst raysOf := fun N =>
    cast_sheet hk.1 C rfl (over_mono hO'V' (hl N))
  have rp := ae_all_iff.2 fun N => (C' N).rep N22_1Fin.n22_1_of N23_1Fin.n23_1 N27_5Closed.n27_5 (N28_2Closing.persistence_open hk (N28_2Proof.cone_land hk) (N28_2P9.gate_ahead hk))
    (N27_5Cnl.conicalHelpers hk) hρ rfl hy (-n₀) hφ'
  have fl := C.fine_left N22_1Fin.n22_1_of N23_1Fin.n23_1 hk.2
  have fr := C.fine_right N22_1Fin.n22_1_of N23_1Fin.n23_1
  -- the moved family
  have hV0 : V' = around (around V' (-z)) z := by
    rw [around_around, add_neg_cancel]; exact (N25_6Fin.around_zero V').symm
  have hpV : ∀ x : ℂ, x ∈ points (around V' (-z)) ↔ x ∈ ball q ρ := fun x => by
    rw [N25_1Fin.mem_around, mem', neg_add_cancel_right]
  have hVt : around V' (-z) ≠ ⊤ := fun e => by
    have h1 : z ∈ points (around V' (-z)) := by rw [e]; trivial
    exact hzq ((hpV z).1 h1)
  have hOV : O ≤ around V' (-z) := fun x hx => (hpV x).2 (by
    have : x ∈ ball q (ρ / 2) := by rw [← points_ball]; exact hx
    exact ball_subset_ball (by linarith) this)
  have hback : ∀ w ∈ points (around V' (-z)), w + -z ∈ points V' := fun w hw => N25_1Fin.mem_around.1 hw
  have hOO' : ∀ w ∈ points O, w + -z ∈ points O' := fun w hw => mem'.2 (by
    rw [neg_add_cancel_right, ← points_ball]; exact hw)
  have hreg : IsConnected (points (around V' (-z))) := by
    have : points (around V' (-z)) = ball q ρ := Set.ext hpV
    rw [this, ← points_ball]; exact (disc_facts hρ0).2.2
  have hgr : Greenian (around V' (-z)) := by
    have : around V' (-z) = ballWin q ρ := TopologicalSpace.Opens.ext (by
      show points (around V' (-z)) = points (ballWin q ρ)
      rw [points_ball]; exact Set.ext hpV)
    rw [this]; exact (disc_facts hρ0).1
  refine ⟨W × Std V', Std V', inferInstance, inferInstance, J, Prod.fst, Prod.snd, Λ, .proper (around V' (-z)) (fun _ => 0 + -(n₀ * r)), fun i => y i + z,
    fun e => moveField (around V' (-z)) (-z) (-(n₀ * r)) e.1, raysOf, ⟨hJ, measurable_fst, measurable_snd, j₁, C.lY,
    fun q hq => (back q hq).mono fun x ⟨y, hy⟩ => ⟨(x, y), rfl, hy⟩, C.fam.2.2.1,
    ⟨Or.inl ⟨hgr, hVt, InnerProductSpace.harmonicOnNhd_const _, rfl⟩, hreg, fun e => absurd e hVt⟩, ?_, fun i => ?_, hOV, ?_, ?_⟩⟩
  · have e1 : (Background.proper (around V' (-z)) fun _ => 0 + -(n₀ * r)).law = gffLaw (around V' (-z)) fun _ => 0 + -(n₀ * r) :=
      ite_eq_right hVt
    have e2 : HasLawOn Λ Prod.fst (gffLaw V' 0) := by
      have := C.fam.2.2.2.1
      rwa [show (Background.proper V' 0).law = gffLaw V' 0 from ite_eq_right g2] at this
    have hM : Measurable (moveField (around V' (-z)) (-z) (-(n₀ * r)) : Fld V' → _) := measurable_moveField around_maps
    rw [e1]
    refine ⟨hM.comp_aemeasurable e2.1, ?_⟩
    have := moveField_law (z := -z) (c := -(n₀ * r)) (m := 0) g1 continuousOn_const
    rw [← e2.2, AEMeasurable.map_map_of_aemeasurable hM.aemeasurable e2.1] at this
    exact this
  · have h1 := sample_moved (z := z) hσ g2 hVt hV0 (C.fam.2.2.2.2.1 i) (-(n₀ * r))
    have e1 : φ - -(n₀ * r) / (sd k).σ = θ := by rw [hφ]; push_cast; ring
    rw [e1] at h1
    exact h1
  · filter_upwards [C.field] with e he hE
    have hE' : n (X e.1) = n₀ := hE
    have h1 := hf (X e.1) O hOU
    rw [hE'] at h1
    have a1 : restrictField O (moveField (around V' (-z)) (-z) (-(n₀ * r)) (e.2.1 : Fld V')) = moveField O (-z) (-(n₀ * r)) e.2.1 :=
      restrict_move hback hOV _
    have a2 : moveField O (-z) (-(n₀ * r)) (restrictField O' (e.2.1 : Fld V')) = moveField O (-z) (-(n₀ * r)) e.2.1 :=
      move_restrict hO'V' hOO' _
    have a3 : restrictField O' (e.2.1 : Fld V') = restrictField O' (h' (X e.1)) := he.trans (flow_field hk.1 _ _ _)
    have a4 : moveField O (-z) (-(n₀ * r)) (restrictField O' (h' (X e.1))) = moveField O (-z) (-(n₀ * r)) (h' (X e.1)) :=
      move_restrict (hO'V'.trans hV'U) hOO' _
    exact a1.trans (a2.symm.trans ((congrArg _ a3).trans (a4.trans h1)))
  · filter_upwards [rp, fl, fr] with e e1 e2 e3 hE s hsI hsO
    have hE' : n (X e.1) = n₀ := hE
    have e2' : Fine (around b'.U 0) ((γ (X e.1)).addIndex n₀) := hE' ▸ e2
    have hroot := mvP_root (k := k) b.U z (γ (X e.1)) θ n₀
    rw [← eU] at hroot
    set a' := Passage.fromRay b'.U 0 ((γ (X e.1)).addIndex n₀) (sd k) θ (-n₀) with ha'
    have hsA : s ∈ N25_6Fin.Alive (around b'.U 0) ((γ (X e.1)).addIndex n₀) := by
      have : s ∈ (mvP z (-(n₀ * r)) a').I := by rw [hroot]; exact hsI
      exact this
    have hpos : a'.pos s ∈ points O' := mem'.2 (by
      have : (mvP z (-(n₀ * r)) a').pos s ∈ points O := by rw [hroot]; exact hsO
      rwa [hO, points_ball] at this)
    obtain ⟨N, hN⟩ := exists_marked (z := 0) hρ0 h0 e2' hsA (by
      rw [e2'.atPoint_eq (p := sd k) (θ := θ) (j := -n₀) hsA]; exact hO'V' hpos) (-n₀)
    have hF := e1 N s (by rw [hE']; exact hsA) (by rw [hE']; exact hN) (points O') O'.isOpen subset_rfl (by rw [hE']; exact hpos)
    rw [hE'] at hF
    have hF' : Followed a' (fun i => Passage.ray V' (y i) (raysOf e.2 i) k φ) k s (points O') := hF
    obtain ⟨i, s', h1, h2⟩ := twin_moved (a := a') (c := fun i => Passage.ray V' (y i) (raysOf e.2 i) k φ)
      (chi_pos' hk).ne' e2'.isPath (fun i => (e3 i).isPath) (fun i => show -θ * (sd k).σ - ((-n₀ : ℤ) : ℝ) * r = -φ * chi k - ((0 : ℤ) : ℝ) * _ by
        rw [hφ', Int.cast_zero, zero_mul, sub_zero]) hF' hroot
    have hh : ∀ i, mvP z (-(n₀ * r)) (Passage.ray V' (y i) (raysOf e.2 i) k φ) =
        Passage.ray (around V' (-z)) (y i + z) (raysOf e.2 i) k θ := fun i => by
      refine mvP_helper ?_ _ ?_
      · rw [around_around]; congr 1; ring
      · rw [← hφ']; push_cast; show _ = -θ * (sd k).σ; ring
    exact ⟨i, s', (congrArg (fun p => Twin (Passage.ray b.U z (γ (X e.1)) k θ) p s s') (hh i)).mp h1,
      (congrArg (fun p : Passage => p.fresh s') (hh i)).mp h2⟩

end IGBlueprint.Lib.N62_8Fin
