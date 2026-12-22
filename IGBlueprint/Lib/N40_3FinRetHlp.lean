import IGBlueprint.Lib.N40_3FinRetPln
import IGBlueprint.Lib.N29_12FinRuleC

/-!
# Node 40.3: helpers of a disc with small gate pairs

`Hlq`, `ae_hlq`: as `N29_12Fin.Hlp`, `N29_12Fin.ae_hlp`; at the fresh contacts of a conic line with the ordinary rays of a disc
there are also the small gate pairs of node 52.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N52_1Fin (BoxRule fineTest fresh_boxes typical_fine fineGates)

variable {p : Seed} {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}

/-- The helpers of a label, with the contact rule and small gate pairs at fresh contacts with a conic line. -/
structure Hlq (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (φ : ℝ) (γ : Ray) (H : PlaneField)
    (α : ℝ) (m : ℤ) (L : Lab) (V : Window) (f : Fld V) (δ : ℕ → Ray) : Prop where
  le : L.win ≤ V
  field : restrictField L.win f = L.sh.field L.win p H
  pd : ∀ n, rs n ∈ points V → Pd hk hG φ (rs n) f (δ n)
  rule : ∀ n, rs n ∈ points V → ∀ s t,
    (Passage.fromRay ⊤ 0 γ p α m).freshAt (Passage.fromRay V (rs n) (δ n) (.flow p.q 0 0) φ 0) s t →
    (Passage.fromRay ⊤ 0 γ p α m).pos s ∈ points L.win → L.sh.marked ⊤ γ s m →
      (∃ (O : Window) (T : Fld O), LocalRule p.q (fun _ => univ) T (Passage.fromRay ⊤ 0 γ p α m)
        (Passage.fromRay V (rs n) (δ n) (.flow p.q 0 0) φ 0) s t) ∧
      BoxRule p.q (fineTest p.q) (Passage.fromRay ⊤ 0 γ p α m)
        (Passage.fromRay V (rs n) (δ n) (.flow p.q 0 0) φ 0) s t

/-- The gate pairs in the joint situation of node 28.2, as `N28_2Fin.Cast.rule`. -/
theorem cast_box {Ω W S : Type} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace S] {J : Measure W}
    {P : Measure Ω} {Λ : Measure S} {X : W → Ω} {Y : W → S} {k : ℝ} {b : Background} {p : Seed} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} {O : Window} {l : Sheet} {V : Window} {z : ℕ → ℂ} {φ : ℝ} {g : S → Fld V}
    {δ : S → ℕ → Ray} (C : Cast J P Λ X Y k b p θ h γ O l V z φ g δ) (hk : flowing k)
    {T : GatePair → Set HField} (hT : Typical k T) {B : Window} (hB : B ≤ O) {j : Sheet} {i : ℕ}
    (hjz : j.z = z i) (hj : j.over B) :
    ∀ᵐ w ∂J, ∀ (m n : ℤ) (s t : ℝ),
      (Passage.fromRay b.U l.z (γ (X w)) p θ m).freshAt
        (Passage.fromRay V (z i) (δ (Y w) i) (.flow k 0 0) φ n) s t →
      (Passage.fromRay b.U l.z (γ (X w)) p θ m).pos s ∈ points B → l.marked b.U (γ (X w)) s m →
      j.marked V (δ (Y w) i) t n →
        BoxRule k T (Passage.fromRay b.U l.z (γ (X w)) p θ m)
          (Passage.fromRay V (z i) (δ (Y w) i) (.flow k 0 0) φ n) s t := by
  have h1 := C.transfer (fun Q hQ q1 q2 => fresh_boxes hk Q B b (.proper V 0) p (.flow k 0 0) l j θ φ _ _ _ _
    hQ (C.sheets q1 q2 hB hjz hj).1 (C.sheets q1 q2 hB hjz hj).2 T hT)
  filter_upwards [h1, C.field] with w hw he
  have h2 : l.field B p (h (X w)) = j.field B (.flow k 0 0) (g (Y w)) := by
    have e := congrArg (restrictField B) he
    rw [restrict_field hB C.sheet.2.2.2.2.2.1 C.sheet.2.2.2.2.2.2] at e
    rw [flow_field C.fam.1.1]
    exact e.symm.trans (restrict_restrict hB C.le _)
  have h3 := hw h2
  rw [hjz] at h3
  exact h3

theorem ae_hlq (hp : p.good) (hk : flowing p.q)
    (hG : PlaneGraph (sd p.q)) (hS : ∀ α, Smp p Φ α (S α)) (φ α : ℝ)
    (m : ℤ) : ∀ᵐ H ∂plaw p, ∀ L : Lab, L.ok ⊤ → ∃ (V : Window) (f : Fld V) (δ : ℕ → Ray),
      Hlq hk hG φ (S α H) H α m L V f δ := by
  refine ae_all_iff.2 fun L => ?_
  by_cases hL : L.ok ⊤
  swap
  · exact ae_of_all _ fun _ h => absurd h hL
  obtain ⟨ρ', hρ, hsub⟩ := hL.wider
  have hρ0 : 0 < ρ' := hL.1.trans hρ
  set V := ballWin (ratC L.q) ρ' with hVd
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := ratC L.q) hρ0
  have hin : insideCompactly L.win V := inside_disc hρ
  have hLV : L.win ≤ V := subset_closure.trans hin.2
  have h0 : (0 : ℂ) ∉ Metric.ball (ratC L.q) ρ' := fun h0 =>
    (hsub (Metric.ball_subset_closedBall h0)).2 rfl
  have hprob := isProb_plaw hp
  have hid : HasLawOn (plaw p) (id : PlaneField → PlaneField) (Background.plane p.r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hos : OnSheet (plaw p) p.q (.plane p.r) p α id (S α) L.win L.sh :=
    ⟨hp, rfl, fits_conic hp, hid, (hS α).sample, le_top, hL.over⟩
  classical
  let z : ℕ → ℂ := fun n => if rs n ∈ points V then rs n else ratC L.q
  have hzV : ∀ i, z i ∈ points V := fun i => by
    by_cases h : rs i ∈ points V
    · simp only [z, ite_eq_left h]; exact h
    · simp only [z, ite_eq_right h]
      rw [hVd, points_ball]; exact Metric.mem_ball_self hρ0
  obtain ⟨Λ, J, C, hJ, hJae, hΛ⟩ := exists_cast N22_1Fin.n22_1_of (Ω := PlaneField) (P := plaw p)
    (b := .plane p.r) (h := id) (γ := S α) hk.2 hos (discSheet_over hρ0 h0 L.N) g1 g2 g3 le_top hL.ne hin hzV φ
    (X := id) measurable_id (J₀ := plaw p) Measure.map_id
  -- the helpers are fine
  have a1 : ∀ᵐ e ∂J, ∀ i, Pd hk hG φ (z i) (e.2.1 : Fld V) (raysOf e.2 i) := by
    refine ae_all_iff.2 fun i => ?_
    have h1 := typical_hb hk hG V (z i) φ (hzV i) g1 g3
    rw [← hΛ i] at h1
    have h2 : ∀ᵐ y ∂Λ, (raysOf y i, moveField (around V (z i)) (z i) (φ * chi p.q) y.1) ∈
        hb hk hG V (z i) φ := by
      refine ae_of_ae_map (f := fun y : Std V => (raysOf y i,
        moveField (around V (z i)) (z i) (φ * chi p.q) y.1)) ?_ h1
      exact (((measurable_pi_iff.1 measurable_raysOf i)).prodMk
        ((measurable_moveField around_maps).comp measurable_fst)).aemeasurable
    have h3 := ae_of_ae_map C.mY.aemeasurable (C.lY.ae_le h2)
    filter_upwards [h3] with e he
    obtain ⟨b1, b2, b3⟩ := he (by
      rw [hVd, points_ball]
      exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall)
    exact ⟨b1, b2, b3⟩
  -- the frozen rule for small discs
  have a2 : ∀ᵐ e ∂J, ∀ (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ), 0 < (ρ : ℝ) →
      ballWin (ratC q) ρ ≤ L.win → z i ∉ Metric.ball (ratC q) ρ → ∀ s t,
      (Passage.fromRay ⊤ 0 (S α e.1) p α m).freshAt
        (Passage.fromRay V (z i) (raysOf e.2 i) (.flow p.q 0 0) φ 0) s t →
      (Passage.fromRay ⊤ 0 (S α e.1) p α m).pos s ∈ points (ballWin (ratC q) ρ) →
      L.sh.marked ⊤ (S α e.1) s m → (discSheet (z i) (ratC q) N).marked V (raysOf e.2 i) t 0 →
        (∃ (O : Window) (T : Fld O), LocalRule p.q (fun _ => univ) T
          (Passage.fromRay ⊤ 0 (S α e.1) p α m)
          (Passage.fromRay V (z i) (raysOf e.2 i) (.flow p.q 0 0) φ 0) s t) ∧
        BoxRule p.q (fineTest p.q) (Passage.fromRay ⊤ 0 (S α e.1) p α m)
          (Passage.fromRay V (z i) (raysOf e.2 i) (.flow p.q 0 0) φ 0) s t := by
    simp only [ae_all_iff]
    intro i q ρ N h1 h2 h3
    have h4 := C.rule N29_12Fin.frozen27_5 (T := fun _ => univ) (fun _ _ => ae_of_all _ fun _ => trivial) h2
      (j := discSheet (z i) (ratC q) N) (i := i) rfl (discSheet_over h1 h3 N)
    have h5 := cast_box C hk (typical_fine (fineGates hk)) h2
      (j := discSheet (z i) (ratC q) N) (i := i) rfl (discSheet_over h1 h3 N)
    filter_upwards [h4, h5] with e he he' s t c1 c2 c3 c4
    exact ⟨⟨_, _, he m 0 s t c1 c2 c3 c4⟩, he' m 0 s t c1 c2 c3 c4⟩
  filter_upwards [hJae _ (C.field.and (a1.and a2))] with H ⟨y, b1, b2, b3⟩ _
  have hz : ∀ n, rs n ∈ points V → z n = rs n := fun n hn => ite_eq_left hn
  refine ⟨V, y.1, raysOf y, hLV, b1, fun n hn => ?_, fun n hn s t c1 c2 c3 => ?_⟩
  · have := b2 n
    rwa [hz n hn] at this
  · have d3 := b3 n
    have d2 := b2 n
    rw [hz n hn] at d2 d3
    have htI := c1.2.1.2.1.1
    have hx : (Passage.fromRay V (rs n) (raysOf y n) (.flow p.q 0 0) φ 0).pos t ∈ points L.win := by
      rw [← c1.2.2]; exact c2
    have hne := d2.fine.ray_ne htI p.q φ
    obtain ⟨q, ρ, hρ1, hq1, hq2, hq3⟩ := exists_ratball L.win.isOpen hx hne
    have hmem : (Passage.fromRay V (rs n) (raysOf y n) (.flow p.q 0 0) φ 0).pos t ∈
        points (ballWin (ratC q) ρ) := by rw [points_ball]; exact hq3
    obtain ⟨N, hN⟩ := exists_marked hρ1 hq2 d2.fine htI (by
      rw [d2.fine.ray_atPoint htI p.q φ]; exact hmem) 0
    refine d3 q ρ N hρ1 (fun v hv => hq1 ?_) hq2 s t c1 (by rw [c1.2.2]; exact hmem) c3 hN
    have hv' : v ∈ points (ballWin (ratC q) ρ) := hv
    rwa [points_ball] at hv'

end IGBlueprint.Lib.N40_3Fin
