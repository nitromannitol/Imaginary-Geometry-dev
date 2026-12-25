import IGBlueprint.Lib.PrintedP5A4Rec
import IGBlueprint.Lib.PrintedP5A4Fixed
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N21_2AnchorRestrict

/-!
# IG IV, Theorem 1.7: the pair record of a stopped ray

The record is the pair of the curve and of the ray up to the stop with its turn number (IV p. 12: the curve together
with the driving function). Its set is the curve together with the outside of the disk with radius `3ρ/2`. The turn is
fixed by the field on an annulus in this outside. The point is that the record is local: fields which agree on a window
holding its set have the same record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N27_3Fin (Rcd rcdAt)

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {b : Background}

/-- The annulus between the radii `3ρ/2` and `7ρ/4`. -/
def annWin (q : ℚ × ℚ) (ρ : ℚ) : Window :=
  win (ball (ratC q) (7 / 4 * (ρ : ℝ)) \ closedBall (ratC q) (3 / 2 * (ρ : ℝ)))

theorem points_annWin (q : ℚ × ℚ) (ρ : ℚ) :
    points (annWin q ρ) = ball (ratC q) (7 / 4 * (ρ : ℝ)) \ closedBall (ratC q) (3 / 2 * (ρ : ℝ)) :=
  (isOpen_ball.sdiff isClosed_closedBall).interior_eq

theorem points_shiftWin {A : Set ℂ} (hA : IsOpen A) (z : ℂ) :
    points (around (win A) z) = (fun u => u + z) ⁻¹' A := by
  ext u
  rw [N25_1Fin.mem_around]
  show u + z ∈ interior A ↔ u + z ∈ A
  rw [hA.interior_eq]

theorem asTest_asTest {A M U : Window} (hAM : A ≤ M) (hM : M ≤ U) (φ : Test A) :
    asTest U (asTest M φ) = asTest U φ :=
  DFunLike.ext _ _ fun u => by
    rw [N4_7.asTest_apply hM, N4_7.asTest_apply hAM, N4_7.asTest_apply (hAM.trans hM)]

theorem addIndex_addIndex (e : PlaneRay) (i j : ℤ) : (e.addIndex i).addIndex j = e.addIndex (i + j) := by
  show (⟨fun s => e.U s + i * fullTurn + j * fullTurn, e.X, e.η⟩ : PlaneRay) =
    ⟨fun s => e.U s + ((i + j : ℤ) : ℝ) * fullTurn, e.X, e.η⟩
  congr 1
  funext s
  push_cast
  ring

/-- **The pair record.** -/
theorem pair_record (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w : ℂ) (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ)
    (hL : (cl q ρ N).ok b.U) (hz : sk w i ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩)) (o : Option ℝ)
    {C : Fld b.U → Curve} (hf : ∀ᵐ h ∂b.law, Follows hk hG F φ w i q ρ N o h (C h))
    (hC : AEMeasurable C b.law) :
    ∃ (T0 : Fld (ballWin (ratC q) (5 / 4 * (ρ : ℝ))) → PlaneRay) (ψ : Test (annWin q ρ))
      (G : Set (Fld b.U)),
      mass ψ = 1 ∧ Measurable T0 ∧
      (∀ f (l : ℤ), T0 (shift f (l * (sd p.q).r)) = (T0 f).addIndex l) ∧
      (∀ (b' : Background) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b'.U) (γ : Ω → Ray),
        b'.fits (sd p.q) → RaySample b' (sd p.q) P (sk w i) φ h γ → ballWin (ratC q) (5 / 4 * (ρ : ℝ)) ≤ b'.U →
        ∀ᵐ x ∂P, T0 (restrictField (ballWin (ratC q) (5 / 4 * (ρ : ℝ))) (h x)) =
          Ray.stop (around b'.U (sk w i)) (around (ballWin (ratC q) (9 / 8 * (ρ : ℝ))) (sk w i)) (γ x)) ∧
      SeenRecord b
        (fun f => (C f, rcdAt (seedStop q ρ (sk w i) o) (T0 (restrictField (ballWin (ratC q) (5 / 4 * (ρ : ℝ)))
          (normAt (sd p.q).r (asTest (cl q ρ N).win ψ) ((cl q ρ N).sh.field (cl q ρ N).win p f))))))
        (fun y => points b.U \ (points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) \ y.1.finiteTrace)) G ∧
      ∀ f ∈ G, IsCompact (C f).finiteTrace ∧ (C f).finiteTrace ⊆ closedBall (ratC q) ρ ∧
        ∀ g, Rd hk hG F φ (sk w i) g → Fits p.q p f (cl q ρ N) g →
          C f = seedCut q ρ (sk w i) o (ray F φ (sk w i) g) ∧
          ∃ n : ℤ, rcdAt (seedStop q ρ (sk w i) o) (T0 (restrictField (ballWin (ratC q) (5 / 4 * (ρ : ℝ)))
              (normAt (sd p.q).r (asTest (cl q ρ N).win ψ) ((cl q ρ N).sh.field (cl q ρ N).win p f)))) =
            rcdAt (seedStop q ρ (sk w i) o) ((ray F φ (sk w i) g).addIndex n) := by
  classical
  have hbg : Bgd b p := hb.imp And.left id
  have := hbg.isProb hp hk
  have hr : 0 < (sd p.q).r := N21_2.seed_r_pos (good hk)
  set z := sk w i with hzdef
  have hzρ : z ∈ ball (ratC q) (ρ : ℝ) := by
    have h1 : z ∈ points (ballWin (ratC q) (ρ : ℝ)) := hz
    rwa [N28_2Fin.points_ball] at h1
  have hρ : 0 < (ρ : ℝ) := pos_of_mem_ball hzρ
  have hWpts : points (cl q ρ N).win = ball (ratC q) ((2 * ρ : ℚ) : ℝ) := Lab.points_win _
  have h2ρ : ((2 * ρ : ℚ) : ℝ) = 2 * (ρ : ℝ) := by push_cast; ring
  have hWU : (cl q ρ N).win ≤ b.U := hL.le
  have hDU : ball (ratC q) (2 * (ρ : ℝ)) ⊆ points b.U := by
    rw [← h2ρ, ← hWpts]; exact hWU
  have hO0pts : points (ballWin (ratC q) (5 / 4 * (ρ : ℝ))) = ball (ratC q) (5 / 4 * (ρ : ℝ)) :=
    N28_2Fin.points_ball _ _
  have hD2pts : points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) = ball (ratC q) (3 / 2 * (ρ : ℝ)) :=
    N28_2Fin.points_ball _ _
  have hD2U : points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) ⊆ points b.U := by
    rw [hD2pts]
    exact (ball_subset_ball (by linarith)).trans hDU
  have hO0W : ballWin (ratC q) (5 / 4 * (ρ : ℝ)) ≤ (cl q ρ N).win := by
    show points (ballWin (ratC q) (5 / 4 * (ρ : ℝ))) ⊆ points (cl q ρ N).win
    rw [hO0pts, hWpts, h2ρ]
    exact ball_subset_ball (by linarith)
  have hannW : annWin q ρ ≤ (cl q ρ N).win := by
    show points (annWin q ρ) ⊆ points (cl q ρ N).win
    rw [points_annWin, hWpts, h2ρ]
    exact sdiff_subset.trans (ball_subset_ball (by linarith))
  -- the test of mass one on the annulus
  have hannne : (points (annWin q ρ)).Nonempty := by
    rw [points_annWin]
    refine ⟨ratC q + ((13 / 8 * (ρ : ℝ) : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
  obtain ⟨ψ, hψ⟩ := N25_2Pin.exists_mass_one hannne
  -- the inner window `V0` and the reading from `O0`
  set V0 : Window := around (ballWin (ratC q) (9 / 8 * (ρ : ℝ))) z with hV0
  have hV0pts : points V0 = (fun u => u + z) ⁻¹' ball (ratC q) (9 / 8 * (ρ : ℝ)) := points_shiftWin isOpen_ball z
  have h0V0 : (0 : ℂ) ∈ points V0 := by
    rw [hV0pts, mem_preimage, zero_add]
    exact ball_subset_ball (by linarith) hzρ
  have hshift : ∀ A : Set ℂ, (fun u => u + z) ⁻¹' A = Homeomorph.addRight z ⁻¹' A := fun _ => rfl
  have hV0c : IsConnected (points V0) := by
    rw [hV0pts, hshift, Homeomorph.isConnected_preimage]
    exact (convex_ball _ _).isConnected ⟨z, ball_subset_ball (by linarith) hzρ⟩
  have hV0cl : closure (points V0) ⊆ (fun u => u + z) ⁻¹' closedBall (ratC q) (9 / 8 * (ρ : ℝ)) := by
    rw [hV0pts, hshift, hshift, ← Homeomorph.preimage_closure]
    exact preimage_mono closure_ball_subset_closedBall
  have hV0k : IsCompact (closure (points V0)) :=
    ((Homeomorph.addRight z).isCompact_preimage.2 (isCompact_closedBall (ratC q) _)).of_isClosed_subset
      isClosed_closure hV0cl
  have hV0O : ∀ v ∈ closure (points V0), v + z ∈ points (ballWin (ratC q) (5 / 4 * (ρ : ℝ))) := fun v hv => by
    rw [hO0pts]
    exact closedBall_subset_ball (by linarith) (hV0cl hv)
  obtain ⟨T0, hT0m, hT0l, hT0r⟩ := read_before (V := V0) (O := ballWin (ratC q) (5 / 4 * (ρ : ℝ))) hk φ h0V0 hV0c
    hV0k hV0O
  -- the windows round the curve
  set Us : Finset ((ℚ × ℚ) × ℚ) → Set ℂ := fun s => ⋃ x ∈ s, ball (ratC x.1) x.2 with hUs
  set Ds : Finset ((ℚ × ℚ) × ℚ) → Set ℂ := fun s => ⋃ x ∈ s, ball (ratC x.1) (2 * x.2) with hDs
  have hUso : ∀ s, IsOpen (Us s) := fun s => isOpen_biUnion fun _ _ => isOpen_ball
  have hDso : ∀ s, IsOpen (Ds s) := fun s => isOpen_biUnion fun _ _ => isOpen_ball
  set Good := {s : Finset ((ℚ × ℚ) × ℚ) // z ∈ Us s ∧ IsConnected (Us s) ∧ (∀ x ∈ s, (0 : ℝ) < x.2) ∧
    Ds s ⊆ points (cl q ρ N).win} with hGood
  set Vs : Good → Window := fun s => around (win (Us s.1)) z with hVs
  set Os : Good → Window := fun s => win (Ds s.1) with hOs
  have hVspts : ∀ s : Good, points (Vs s) = (fun u => u + z) ⁻¹' Us s.1 := fun s => points_shiftWin (hUso _) z
  have hOspts : ∀ s : Good, points (Os s) = Ds s.1 := fun s => (hDso _).interior_eq
  have hOsW : ∀ s : Good, Os s ≤ (cl q ρ N).win := fun s => by
    show points (Os s) ⊆ points (cl q ρ N).win
    rw [hOspts]
    exact s.2.2.2.2
  have h0Vs : ∀ s : Good, (0 : ℂ) ∈ points (Vs s) := fun s => by
    rw [hVspts, mem_preimage, zero_add]
    exact s.2.1
  have hVsc : ∀ s : Good, IsConnected (points (Vs s)) := fun s => by
    rw [hVspts, hshift, Homeomorph.isConnected_preimage]
    exact s.2.2.1
  set Ks : Good → Set ℂ := fun s => ⋃ x ∈ s.1, closedBall (ratC x.1) x.2 with hKs
  have hKsk : ∀ s : Good, IsCompact (Ks s) := fun s =>
    s.1.finite_toSet.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have hVscl : ∀ s : Good, closure (points (Vs s)) ⊆ (fun u => u + z) ⁻¹' Ks s := fun s => by
    rw [hVspts, hshift, hshift, ← Homeomorph.preimage_closure]
    refine preimage_mono (closure_minimal ?_ (hKsk s).isClosed)
    exact iUnion₂_mono fun _ _ => ball_subset_closedBall
  have hVsk : ∀ s : Good, IsCompact (closure (points (Vs s))) := fun s =>
    ((Homeomorph.addRight z).isCompact_preimage.2 (hKsk s)).of_isClosed_subset isClosed_closure (hVscl s)
  have hVsO : ∀ s : Good, ∀ v ∈ closure (points (Vs s)), v + z ∈ points (Os s) := fun s v hv => by
    rw [hOspts]
    obtain ⟨x, hx, hxv⟩ := mem_iUnion₂.1 (show v + z ∈ Ks s from hVscl s hv)
    refine mem_iUnion₂.2 ⟨x, hx, closedBall_subset_ball ?_ hxv⟩
    have := s.2.2.2.1 x hx
    linarith
  choose T hTm hTl hTr using fun s : Good =>
    read_before (V := Vs s) (O := Os s) hk φ (h0Vs s) (hVsc s) (hVsk s) (hVsO s)
  -- the plane field: all readings have the same turn
  set e : PlaneField → PlaneRay := fun g => ray F φ z g with he
  set Q : PlaneField → Prop := fun g => (Gd hk hG F φ w g ∧ Gr F φ w g) ∧
    ∃ n : ℤ, T0 (restrictField (ballWin (ratC q) (5 / 4 * (ρ : ℝ))) g) = ((e g).addIndex n).exitRay V0 ∧
      ∀ s : Good, T s (restrictField (Os s) g) = ((e g).addIndex n).exitRay (Vs s) with hQdef
  have hQ : ∀ᵐ g ∂plaw (sd p.q), Q g := by
    let V' : Option Good → Window := fun s => s.elim V0 Vs
    let O' : Option Good → Window := fun s => s.elim (ballWin (ratC q) (5 / 4 * (ρ : ℝ))) Os
    let T' : ∀ s : Option Good, Fld (O' s) → PlaneRay := fun s => match s with
      | none => T0
      | some s => T s
    have h1 := plane_reads hk hG hF z φ V' O'
      (fun s => by cases s with | none => exact h0V0 | some s => exact h0Vs s)
      (fun s => by cases s with | none => exact hV0k | some s => exact hVsk s) T'
      (fun s => by cases s with | none => exact hT0r | some s => exact hTr s)
    have h2 := ((ae_gd frozen27_3 frozen27_5 N28_2Proof.n28_2 hk hG hF φ w).and (ae_gr hk hG hF φ w))
    filter_upwards [h1, h2] with g ⟨n, hn⟩ hg
    exact ⟨hg, n, hn none, fun s => hn (some s)⟩
  set χ : Fld b.U → Fld (cl q ρ N).win := fun f =>
    normAt (sd p.q).r (asTest (cl q ρ N).win ψ) ((cl q ρ N).sh.field (cl q ρ N).win p f) with hχ
  set e0 : Fld b.U → PlaneRay := fun f => T0 (restrictField (ballWin (ratC q) (5 / 4 * (ρ : ℝ))) (χ f)) with he0
  set stop := seedStop q ρ z o with hstop
  set G : Set (Fld b.U) := {f | ∃ g, Q g ∧ Fits p.q p f (cl q ρ N) g ∧
    C f = seedCut q ρ z o (e g)} with hGdef
  have hGae : ∀ᵐ f ∂b.law, f ∈ G := by
    filter_upwards [hbg.lift hp hk hQ, hf] with f h1 h2
    obtain ⟨g, hg, hfit⟩ := h1 (cl q ρ N) hL
    exact ⟨g, hg, hfit, h2 g hg.1.1 hg.1.2 hfit⟩
  have hrd : ∀ g, Q g → Rd hk hG F φ z g := fun g hg => hg.1.1.rd i
  -- the turn of the normalised field
  have hturn : ∀ f g, Fits p.q p f (cl q ρ N) g →
      ∃ m : ℤ, χ f = shift (restrictField (cl q ρ N).win g) (m * (sd p.q).r) := by
    intro f g hfit
    obtain ⟨j, hj⟩ := hfit
    obtain ⟨n, hn⟩ := normAt_eq_shift (sd p.q).r (asTest (cl q ρ N).win ψ)
      ((cl q ρ N).sh.field (cl q ρ N).win p f)
    refine ⟨n - j, hn.trans ?_⟩
    rw [hj, N25_2Pin.shift_shift]
    congr 1
    push_cast
    ring
  have hseen : ∀ (O V : Window) (R : Fld O → PlaneRay), O ≤ (cl q ρ N).win →
      (∀ f (l : ℤ), R (shift f (l * (sd p.q).r)) = (R f).addIndex l) →
      ∀ f g (n m : ℤ), χ f = shift (restrictField (cl q ρ N).win g) (m * (sd p.q).r) →
      R (restrictField O g) = ((e g).addIndex n).exitRay V →
      R (restrictField O (χ f)) = ((e g).addIndex (n + m)).exitRay V := by
    intro O V R hO hR f g n m hχf hRg
    rw [hχf, N29_12Fin.restrict_shift hO, N28_2Fin.restrict_restrict hO le_top, hR, hRg,
      ← addIndex_addIndex]
    rfl
  -- the facts on the stopped path
  have htr : ∀ g, Rd hk hG F φ z g →
      (seedCut q ρ z o (e g)).finiteTrace ⊆ closedBall (ratC q) (ρ : ℝ) :=
    fun g h => (seedCut_facts h.nice hzρ).2.2.1
  have hmem : ∀ g, Rd hk hG F φ z g → ∀ s ≤ stop (e g), (e g).η s + z ∈ (seedCut q ρ z o (e g)).finiteTrace :=
    fun g h s hs => by
      rw [seedCut_trace h.nice]
      exact ⟨(e g).η s, Or.inr ⟨s, hs, rfl⟩, rfl⟩
  have hexit : ∀ g, Rd hk hG F φ z g → ∀ (V : Window), Bornology.IsBounded (points V) →
      ∃ s, (e g).η s ∉ points V :=
    fun g h V hV => (h.nice.top.eventually (Bornology.isBounded_def.1 hV)).exists
  have hDzb : Bornology.IsBounded (points (around (TravelDisk.inside ⟨ratC q, ρ⟩) z)) := by
    refine (isBounded_ball (x := ratC q - z) (r := (ρ : ℝ))).subset fun v hv => ?_
    have h1 := mem_seedWin.1 hv
    rw [mem_ball, dist_eq_norm] at h1 ⊢
    rwa [sub_sub_eq_add_sub]
  have h0Dz : (0 : ℂ) ∈ points (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) := mem_seedWin.2 (by rwa [zero_add])
  -- the record read from an exit of a window which holds the path
  have hread : ∀ g, Rd hk hG F φ z g → ∀ (n : ℤ) (V : Window), (0 : ℂ) ∈ points V →
      Bornology.IsBounded (points V) → (∀ s ≤ stop (e g), (e g).η s ∈ points V) →
      rd o (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) (((e g).addIndex n).exitRay V) =
        rcdAt stop ((e g).addIndex n) := by
    intro g h n V h0 hVb hin
    have hst : Tendsto (e g).η atBot (𝓝 0) := N22_1Fin.Starts.tendsto h.nice.full.st
    exact rd_exit (e := (e g).addIndex n) (W := V) h.nice.cont hst
      h0Dz h0 (hexit g h _ hDzb) (hexit g h V hVb) hin
  have hV0b : Bornology.IsBounded (points V0) := hV0k.isBounded.subset subset_closure
  -- the record of a field in `G`
  have hR : ∀ f g (n m : ℤ), Q g → χ f = shift (restrictField (cl q ρ N).win g) (m * (sd p.q).r) →
      T0 (restrictField (ballWin (ratC q) (5 / 4 * (ρ : ℝ))) g) = ((e g).addIndex n).exitRay V0 →
      e0 f = ((e g).addIndex (n + m)).exitRay V0 ∧ rcdAt stop (e0 f) = rcdAt stop ((e g).addIndex (n + m)) := by
    intro f g n m hg hm hn
    have h1 : e0 f = ((e g).addIndex (n + m)).exitRay V0 := hseen _ V0 T0 hO0W hT0l f g n m hm hn
    refine ⟨h1, ?_⟩
    have h := hrd g hg
    have hin : ∀ s ≤ stop (e g), (e g).η s ∈ points V0 := fun s hs => by
      rw [hV0pts]
      exact closedBall_subset_ball (by linarith) (htr g h (hmem g h s hs))
    have h2 := hread g h (n + m) V0 h0V0 hV0b hin
    have h3 : ∃ s, (e0 f).η s ∉ points (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) := by
      have hst : Tendsto (e g).η atBot (𝓝 0) := N22_1Fin.Starts.tendsto h.nice.full.st
      have h4 : (e g).η ((e g).exitTime V0) ∉ points V0 :=
        (exit_att (e := e g) h.nice.cont hst h0V0 (hexit g h V0 hV0b)).1
      refine ⟨(e g).exitTime V0, fun h5 => h4 ?_⟩
      rw [h1] at h5
      have h6 : (e g).η (min ((e g).exitTime V0) ((e g).exitTime V0)) ∈
          points (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) := h5
      rw [min_self] at h6
      rw [hV0pts]
      exact ball_subset_ball (by linarith) (mem_seedWin.1 h6)
    have h7 : rd o (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) (e0 f) = rcdAt stop (e0 f) := by
      unfold rd rcdAt
      simp only [if_pos h3]
      rfl
    rw [← h7, h1, h2]
  -- the record is a.e. measurable
  have hχm : Measurable χ :=
    (measurable_normAt _ _).comp ((N25_2.measurable_add_fld _).comp (N25_2.measurable_restrictField hWU))
  have he0m : Measurable e0 := hT0m.comp ((N25_2.measurable_restrictField hO0W).comp hχm)
  have he0c : ∀ᵐ f ∂b.law, e0 f ∈ N20_0.planeCont := by
    filter_upwards [hGae] with f hfG
    obtain ⟨g, hg, hfit, -⟩ := hfG
    obtain ⟨n, hn, -⟩ := hg.2
    obtain ⟨m, hm⟩ := hturn f g hfit
    rw [(hR f g n m hg hm hn).1]
    have h := (hrd g hg).nice
    have hc := h.full.can
    have hU : Continuous (e g).U := N24_5.continuous_U_of_generated fun t => (hc.2 t).1
    have hX : Continuous (e g).X :=
      N27_1.ForceBarrier.continuous_X_of_admissible ⟨hc.1, fun t => ⟨(hc.2 t).1, (hc.2 t).2.1⟩⟩
    have hmin : Continuous (min (((e g).addIndex (n + m)).exitTime V0)) := continuous_const.min continuous_id
    exact ⟨⟨(hU.add continuous_const).comp hmin, h.cont.comp hmin⟩, hX.comp hmin⟩
  have hRm : AEMeasurable (fun f => rcdAt stop (e0 f)) b.law := by
    have hE := N22_1.aemeasurable_exitTime he0m he0c (around (TravelDisk.inside ⟨ratC q, ρ⟩) z)
    have hTm : AEMeasurable (fun f => stop (e0 f)) b.law := by
      cases o with
      | none => exact hE
      | some t => exact aemeasurable_const.min hE
    exact hTm.prodMk (N22_1.aemeasurable_absolute he0m he0c hTm)
  -- the facts on the set of the record
  have hfacts : ∀ f ∈ G, IsCompact (C f).finiteTrace ∧ IsConnected (C f).finiteTrace ∧
      (C f).finiteTrace ⊆ closedBall (ratC q) (ρ : ℝ) ∧ (C f).finiteTrace.Nonempty := by
    rintro f ⟨g, hg, -, ec⟩
    rw [ec]
    obtain ⟨f1, f2, f3, f4, -⟩ := seedCut_facts (q := q) (ρ := ρ) (o := o) (hrd g hg).nice hzρ
    exact ⟨f1, f2, f3, z, f4⟩
  have htrD2 : ∀ f ∈ G, (C f).finiteTrace ⊆ points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) := fun f hf' => by
    rw [hD2pts]
    exact (hfacts f hf').2.2.1.trans (closedBall_subset_ball (by linarith))
  have hcompl : ∀ S : Set ℂ, points b.U \ (points b.U \ (points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) \ S)) =
      points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) \ S := fun S =>
    Set.sdiff_sdiff_cancel_left (sdiff_subset.trans hD2U)
  have hSR : SeenRecord b (fun f => (C f, rcdAt stop (e0 f)))
      (fun y => points b.U \ (points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) \ y.1.finiteTrace)) G := by
    refine
      { meas := hC.prodMk hRm
        window := ?_
        away := fun W => ?_
        ae := hGae
        wall := fun f hf' => ?_
        nonempty := fun f hf' => ?_
        allowed := fun f hf' => ?_
        read := fun W hW f hf1 f' hf2 eq hd => ?_ }
    · have e1 : (fun y : Curve × Rcd => win (points b.U \ (points b.U \
          (points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) \ y.1.finiteTrace)))) =
          fun y => win (points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) \ y.1.finiteTrace) :=
        funext fun y => by rw [hcompl]
      rw [e1]
      exact (measurable_traceWin _).comp measurable_fst
    · have e1 : {y : Curve × Rcd | Disjoint (points b.U \
            (points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) \ y.1.finiteTrace)) (points b.U \ points W)} =
          {_y | points b.U \ points W ⊆ points (ballWin (ratC q) (3 / 2 * (ρ : ℝ)))} ∩
            Prod.fst ⁻¹' {c : Curve | Disjoint c.finiteTrace (points b.U \ points W)} := by
        ext y
        constructor
        · intro h
          have h1 : points b.U \ points W ⊆ points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) \ y.1.finiteTrace :=
            fun x hx => by_contra fun h' => Set.disjoint_left.1 h ⟨hx.1, h'⟩ hx
          exact ⟨h1.trans sdiff_subset, Set.disjoint_left.2 fun x hx hx' => (h1 hx').2 hx⟩
        · rintro ⟨h1, h2⟩
          exact Set.disjoint_left.2 fun x hx hx' => hx.2 ⟨h1 hx', fun h => Set.disjoint_left.1 h2 h hx'⟩
      rw [e1]
      exact (MeasurableSet.const _).inter
        (measurable_fst (measurableSet_awayTrace b.U.isOpen W.isOpen))
    · have ho : IsOpen (points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) \ (C f).finiteTrace) :=
        (ballWin (ratC q) (3 / 2 * (ρ : ℝ))).isOpen.sdiff (hfacts f hf').1.isClosed
      show points b.U \ points (win (points b.U \ (points b.U \
        (points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) \ (C f).finiteTrace)))) = _
      rw [hcompl]
      exact congrArg (points b.U \ ·) ho.interior_eq
    · obtain ⟨x, hx⟩ := (hfacts f hf').2.2.2
      exact ⟨x, hD2U (htrD2 f hf' hx), fun h => h.2 hx⟩
    · show b.allowed (win (points b.U \ (points b.U \
        (points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) \ (C f).finiteTrace))))
      rw [hcompl]
      have hD2a := allowed_disc (b := b) (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) (ratC q)
        (r := 3 / 2 * (ρ : ℝ)) (by positivity) hD2U hD2pts
      have hle : win (points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) \ (C f).finiteTrace) ≤
          ballWin (ratC q) (3 / 2 * (ρ : ℝ)) := fun x hx => (interior_subset hx).1
      exact ⟨hle.trans hD2a.1, fun hU => N26_1Fin.adm_mono (hD2a.2 hU) hle⟩
    · -- locality
      have hsubK : points b.U \ points W ⊆
          points (ballWin (ratC q) (3 / 2 * (ρ : ℝ))) \ (C f).finiteTrace := fun x hx =>
        by_contra fun h' => Set.disjoint_left.1 hd ⟨hx.1, h'⟩ hx
      have htrW : (C f).finiteTrace ⊆ points W := fun x hx =>
        by_contra fun h' => (hsubK ⟨hD2U (htrD2 f hf1 hx), h'⟩).2 hx
      set M : Window := (cl q ρ N).win ⊓ W with hMdef
      have hannM : annWin q ρ ≤ M := by
        refine le_inf hannW fun x hx => ?_
        have hxa : x ∈ ball (ratC q) (7 / 4 * (ρ : ℝ)) \ closedBall (ratC q) (3 / 2 * (ρ : ℝ)) := by
          rw [← points_annWin]; exact hx
        refine by_contra fun h' => hxa.2 (ball_subset_closedBall ?_)
        rw [← hD2pts]
        exact (hsubK ⟨hWU (hannW hx), h'⟩).1
      obtain ⟨g, hg, hfit, ec⟩ := hf1
      obtain ⟨g', hg', hfit', ec'⟩ := hf2
      have h := hrd g hg
      have h' := hrd g' hg'
      have htrM : (seedCut q ρ z o (e g)).finiteTrace ⊆ points M := by
        rw [← ec]
        refine fun x hx => ⟨?_, htrW hx⟩
        have h1 := htrD2 f ⟨g, hg, hfit, ec⟩ hx
        rw [hD2pts] at h1
        show x ∈ points (cl q ρ N).win
        rw [hWpts, h2ρ]
        exact ball_subset_ball (by linarith) h1
      have hal := Alike.sheet (alike_of_localize hb hk eq) (N := M) inf_le_right hW (cl q ρ N).sh
      have r1 := Fits.restrict hfit hL (N := M) inf_le_left
      have r2 := Fits.restrict hfit' hL (N := M) inf_le_left
      have hgg : fieldCongr (sd p.q).r (restrictField M g) (restrictField M g') :=
        fc_trans (fc_symm r1) (fc_trans hal r2)
      have ecut : seedCut q ρ z o (e g') = seedCut q ρ z o (e g) := seedCut_agree h h' hzρ hgg htrM
      have eC : C f' = C f := by rw [ec, ec', ecut]
      refine Prod.ext eC ?_
      show rcdAt stop (e0 f') = rcdAt stop (e0 f)
      -- the normalised fields agree on `M`
      have hsheet : ∀ (f1 : Fld b.U) (g1 : PlaneField), Fits p.q p f1 (cl q ρ N) g1 →
          fieldCongr (sd p.q).r (restrictField M ((cl q ρ N).sh.field (cl q ρ N).win p f1))
            (restrictField M g1) := fun f1 g1 h1 => by
        have h2 := fc_restrict (inf_le_left : M ≤ (cl q ρ N).win) h1
        rwa [N28_2Fin.restrict_restrict inf_le_left le_top] at h2
      have hSS : fieldCongr (sd p.q).r (restrictField M ((cl q ρ N).sh.field (cl q ρ N).win p f))
          (restrictField M ((cl q ρ N).sh.field (cl q ρ N).win p f')) :=
        fc_trans (hsheet f g hfit) (fc_trans hgg (fc_symm (hsheet f' g' hfit')))
      have hψM : mass (asTest M ψ) = 1 := (N21_2.mass_asTest hannM ψ).trans hψ
      have hχM : restrictField M (χ f) = restrictField M (χ f') := by
        have h1 := normAt_local hr.ne' (inf_le_left : M ≤ (cl q ρ N).win) (asTest M ψ) hψM hSS
        rwa [asTest_asTest hannM inf_le_left] at h1
      -- a good window round the curve
      have hKW : (C f).finiteTrace ⊆ points M := by rw [ec]; exact htrM
      obtain ⟨s, hs0, hsK, hsc, hsD⟩ := exists_balls (hfacts f ⟨g, hg, hfit, ec⟩).1
        (hfacts f ⟨g, hg, hfit, ec⟩).2.1 M.isOpen hKW
      have hzK : z ∈ (C f).finiteTrace := by rw [ec]; exact (seedCut_facts h.nice hzρ).2.2.2.1
      let t : Good := ⟨s, hsK hzK, hsc, hs0,
        hsD.trans (show points M ⊆ points (cl q ρ N).win from fun x hx => hx.1)⟩
      have hOsM : Os t ≤ M := by
        show points (Os t) ⊆ points M
        rw [hOspts]; exact hsD
      have hOsχ : restrictField (Os t) (χ f) = restrictField (Os t) (χ f') := by
        have h1 := congrArg (restrictField (Os t)) hχM
        rwa [N28_2Fin.restrict_restrict hOsM inf_le_left, N28_2Fin.restrict_restrict hOsM inf_le_left] at h1
      have hVsb : Bornology.IsBounded (points (Vs t)) := (hVsk t).isBounded.subset subset_closure
      have hrec : ∀ (f1 : Fld b.U) (g1 : PlaneField), Q g1 → Fits p.q p f1 (cl q ρ N) g1 →
          seedCut q ρ z o (e g1) = C f →
          rd o (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) (T t (restrictField (Os t) (χ f1))) =
            rcdAt stop (e0 f1) := by
        intro f1 g1 hg1 hfit1 hcut
        obtain ⟨n, hn, hns⟩ := hg1.2
        obtain ⟨m, hm⟩ := hturn f1 g1 hfit1
        have h1 := hseen (Os t) (Vs t) (T t) (hOsW t) (hTl t) f1 g1 n m hm (hns t)
        have hin : ∀ u ≤ stop (e g1), (e g1).η u ∈ points (Vs t) := fun u hu => by
          rw [hVspts]
          have h2 := hmem g1 (hrd g1 hg1) u hu
          rw [hcut] at h2
          exact hsK h2
        rw [h1, hread g1 (hrd g1 hg1) (n + m) (Vs t) (h0Vs t) hVsb hin, (hR f1 g1 n m hg1 hm hn).2]
      have k1 := hrec f g hg hfit ec.symm
      have k2 := hrec f' g' hg' hfit' (ecut.trans ec.symm)
      rw [← k1, ← k2, hOsχ]
  refine ⟨T0, ψ, G, hψ, hT0m, hT0l, hT0r, hSR, fun f hf' => ?_⟩
  refine ⟨(hfacts f hf').1, (hfacts f hf').2.2.1, fun g hgRd hfit => ?_⟩
  obtain ⟨g0, hg0, hfit0, ec⟩ := hf'
  have h0 := hrd g0 hg0
  have hgg : fieldCongr (sd p.q).r (restrictField (cl q ρ N).win g0) (restrictField (cl q ρ N).win g) :=
    fc_trans (fc_symm hfit0) hfit
  have hsub : (seedCut q ρ z o (e g0)).finiteTrace ⊆ points (cl q ρ N).win := by
    rw [hWpts, h2ρ]
    exact (htr g0 h0).trans (closedBall_subset_ball (by linarith))
  have ecut : seedCut q ρ z o (e g) = seedCut q ρ z o (e g0) := seedCut_agree h0 hgRd hzρ hgg hsub
  refine ⟨by rw [ec, ecut], ?_⟩
  obtain ⟨n, hn, -⟩ := hg0.2
  obtain ⟨m, hm⟩ := hturn f g0 hfit0
  have hzW : z ∈ points (cl q ρ N).win := hsub (seedCut_facts h0.nice hzρ).2.2.2.1
  have hη : ∀ s ≤ stop (e g0), (e g).η s = (e g0).η s :=
    ray_agree h0 hgRd hgg hzW fun s hs => hsub (hmem g0 h0 s hs)
  have hT : stop (e g) = stop (e g0) := seedStop_agree h0.nice hgRd.nice hzρ hη
  obtain ⟨k, hk'⟩ := nice_absolute_eq h0.nice hgRd.nice (T := stop (e g0)) fun s hs => (hη s hs).symm
  refine ⟨k + (n + m), ?_⟩
  refine ((hR f g0 n m hg0 hm hn).2).trans (Prod.ext hT.symm ?_)
  show ((e g0).addIndex (n + m)).absolute (stop (e g0)) = ((e g).addIndex (k + (n + m))).absolute (stop (e g))
  rw [hT, ← addIndex_addIndex (e g) k (n + m)]
  show ((e g0).absolute (stop (e g0))).addIndex (n + m) = (((e g).addIndex k).absolute (stop (e g0))).addIndex (n + m)
  rw [hk']

end IGBlueprint.PrintedP5
