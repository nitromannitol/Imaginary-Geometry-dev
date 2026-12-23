import IGBlueprint.Lib.N79_1FedRepFld
import IGBlueprint.Lib.N79_1PosInsRng

/-!
# `follows_edge` of node 79.1, the parts `Stays`: rays of the disk field in the collar

`angular_is_read`: in a small disc of the collar the field of the strip is the disk field, read by the chart of the stub. `ae_apart_ref`: two rays of the
strip, in two such discs, do not branch, for almost every disk field of the reference.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3
open IGBlueprint.Lib.N79_1PosSta (map_facts maps_window turn_facts E)
open IGBlueprint.Lib.N79_1Pos (ApartRays inj_near im_near reads_epsilon)

variable {I : AnnularCut} {p : PairParameters} {x' : ℝ}

/-- The angle term of the disk field in the strip. -/
def stripArg (p : PairParameters) (I : AnnularCut) (w : ℂ) : ℝ := (refWord p I).strength p.q * refArg I w - chi p.q * refTurn I w

theorem ball_flat {c : ℂ} {r : ℝ} (hr : 2 * r < π) : ∀ x ∈ ball c r, ∀ y ∈ ball c r, |x.im - y.im| < 2 * π := fun x hx y hy => by
  have h4 := im_near (x := x) (y := y)
  have h5 := dist_triangle_right x y c
  have h6 := mem_ball.1 hx
  have h7 := mem_ball.1 hy
  linarith [Real.pi_pos]

/-- An open set of the strip on which the map to the annulus is injective is read in the collar. -/
theorem maps_collar' (hI : I.marked) (ht : TipRead I) (hx : x' < I.modulus) {S : Set ℂ} (hS : IsOpen S)
    (hSc : S ⊆ {u : ℂ | u.re ∈ Ioo 0 x'}) (hi : InjOn (E I) S) : MapsTo (E I) S (points (collar I x')) := by
  obtain ⟨-, hLpt, -⟩ := cut_chart I hI ht
  have hs : S ⊆ I.openStrip := fun u hu => ⟨(hSc hu).1, (hSc hu).2.trans hx⟩
  have hop : IsOpen (E I '' S) := isOpen_image_univalent hS ((map_facts hI).1.mono hs) hi hS subset_rfl
  refine fun u hu => interior_maximal ?_ hop (mem_image_of_mem _ hu)
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, hSc hv, (hLpt v (hs hv)).symm⟩

/-- **The field of the strip in a disc of the collar.** -/
theorem angular_is_read (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x' ∈ Ioo 0 I.modulus) {c : ℂ} {η : ℝ}
    (hη : 2 * η < π) (hc : ball c η ⊆ {u : ℂ | u.re ∈ Ioo 0 x'}) {h : Fld I.window} {φ : DiskField}
    (hh : restrictField (collar I x') h = toCollar p I x' φ) :
    I.angularField p h (win (ball c η)) = pullAdd (win (ball c η)) (stubMap I) (stripArg p I) φ := by
  obtain ⟨hcd, hci, hcm, hcc⟩ := ref_chart p I hp hI hs ht x' hx
  have hpt : points (win (ball c η)) = ball c η := N79_1.points_disc _ _
  have hsub : ball c η ⊆ I.openStrip := fun u hu => ⟨(hc hu).1, (hc hu).2.trans hx.2⟩
  have hi : InjOn (E I) (ball c η) := inj_near hI hsub (ball_flat hη)
  have hd : DifferentiableOn ℂ (E I) (ball c η) := (map_facts hI).1.mono hsub
  have hm := maps_collar' hI ht hx.2 isOpen_ball hc hi
  have hang : ContinuousOn (fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) (ball c η) := fun w hw =>
    ((I.angle_of_harmonic p (turn_facts hI).2.1 (turn_facts hI).2.2.1) w (hsub hw)).1.continuousAt.continuousWithinAt
  rw [← hpt] at hi hd hm hang
  have e1 : I.angularField p h (win (ball c η)) = pullAdd (win (ball c η)) (E I) (fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) h := rfl
  rw [e1, ← IGBlueprint.Lib.N27_5.pullAdd_restrict_left (collar_le hI ht hx.2) hd hi hm hang h, hh]
  unfold toCollar
  rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp hcd hci hcm hcc hd hi hm hang φ]
  refine IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on _ (fun w hw => ?_) (fun w hw => ?_)
  · obtain ⟨j, hj⟩ := strip_over hI ht (hsub (hpt ▸ hw))
    show stubMap I (stripPoint I (E I w)) = _
    rw [hj, stub_period]
  · obtain ⟨j, hj⟩ := strip_over hI ht (hsub (hpt ▸ hw))
    have h1 := shift_periodic p I hp hI ht _ (hsub (hpt ▸ hw)) j
    simp only at h1
    show diskShift p I (E I w) + _ = _
    unfold diskShift stripArg
    rw [hj, h1]
    ring

/-- **Two rays of the strip do not branch**, for the field of the reference. -/
theorem ae_apart_ref (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x' ∈ Ioo 0 I.modulus) {c z c' z' : ℂ} {δ η ε δ' η' ε' : ℝ}
    (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ {u : ℂ | u.re ∈ Ioo 0 x'})
    (hz' : z' ∈ ball c' δ') (h1' : δ' < η') (h2' : η' < ε') (h3' : 2 * ε' < π) (hU' : ball c' ε' ⊆ {u : ℂ | u.re ∈ Ioo 0 x'}) :
    ∀ᵐ φ ∂refLaw p I, ∀ h : Fld I.window, restrictField (collar I x') h = toCollar p I x' φ →
      ApartRays (I.localRay p false (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h)
        (I.localRay p false (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' h) := by
  have hq : flowing p.q := hp.1
  obtain ⟨hd, hn, -, hinj, -⟩ := ref_read I hI ht
  obtain ⟨α, -, -, -, -, -, -, ⟨-, -, hah, -, -⟩, ⟨-, hbh, -, -⟩⟩ := ref_data hI ht
  have hsub : ball c ε ⊆ I.openStrip := fun u hu => ⟨(hU hu).1, (hU hu).2.trans hx.2⟩
  have hsub' : ball c' ε' ⊆ I.openStrip := fun u hu => ⟨(hU' hu).1, (hU' hu).2.trans hx.2⟩
  -- the chart of the stub is injective on flat sets
  have hinj' : ∀ S : Set ℂ, S ⊆ I.openStrip → (∀ x ∈ S, ∀ y ∈ S, |x.im - y.im| < 2 * π) → InjOn (stubMap I) S := by
    intro S hS hf x hx y hy e
    obtain ⟨j, hj⟩ := hinj x (hS hx) y (hS hy) e
    refine inj_near hI hS hf hx hy ?_
    show value (I.logPoint x) = value (I.logPoint y)
    rw [show y = _ from hj, log_period]
  have hm : MapsTo (stubMap I) I.openStrip (points dWin) := fun w hw => by
    rw [N21_1Pair.points_diskWin]; exact mem_ball_zero_iff.2 (hn w hw)
  have hβ : Harmonic I.openStrip (stripArg p I) :=
    (hah.const_smul (c := (refWord p I).strength p.q)).sub (hbh.const_smul (c := chi p.q))
  have key := N79_1Angle.ae_noBranch_annulus hq 0 N40_2Rep.greenian_dWin.2 (m := refMean p I) (β := stripArg p I) (φ := stubMap I)
    (show Harmonic (points dWin) _ by rw [N21_1Pair.points_diskWin]; exact collar_ref_harmonic p I)
    hz h1 h2 hz' h1' h2' (hd.mono hsub) (hd.mono hsub') (hinj' _ hsub (ball_flat h3)) (hinj' _ hsub' (ball_flat h3')) (by
      rintro ⟨u, hu, hu'⟩
      refine hinj' _ (union_subset hsub hsub') ?_
      have hu := mem_closedBall.1 hu
      have hu' := mem_closedBall.1 hu'
      have hx : ∀ x ∈ ball c ε ∪ ball c' ε', dist x u < π := by
        rintro x (hx | hx)
        · have h5 := dist_triangle_right x u c
          have h6 := mem_ball.1 hx
          linarith
        · have h5 := dist_triangle_right x u c'
          have h6 := mem_ball.1 hx
          linarith
      intro x hx1 y hy1
      have h4 := im_near (x := x) (y := y)
      have h5 := dist_triangle_right x y u
      linarith [hx x hx1, hx y hy1]) (hm.mono_left hsub) (hm.mono_left hsub') (fun x hx => hβ x (hsub hx)) (fun x hx => hβ x (hsub' hx))
    (reads_epsilon hq hz h1 h2) (reads_epsilon hq hz' h1' h2')
  have e0 : pathAngle p false * chi p.q = 0 := by simp [pathAngle]
  have hread : ∀ (c z : ℂ) (δ η ε : ℝ), η < ε → 2 * ε < π → ball c ε ⊆ {u : ℂ | u.re ∈ Ioo 0 x'} → ∀ (φ : DiskField) (h : Fld I.window),
      restrictField (collar I x') h = toCollar p I x' φ →
      I.localRay p false (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h =
        (Classical.epsilon (N79_1Angle.Reads p.q (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z)
          (moveField (around (win (ball c η)) z) z 0 (pullAdd (win (ball c η)) (stubMap I) (stripArg p I) φ))).map (translate z) := by
    intro c z δ η ε b1 b2 b3 φ h hh
    unfold localRay
    rw [e0, angular_is_read hp hI hs ht hx (by linarith) ((ball_subset_ball b1.le).trans b3) hh]
    rfl
  filter_upwards [key] with φ hφ h hh
  rw [hread c z δ η ε h2 h3 hU φ h hh, hread c' z' δ' η' ε' h2' h3' hU' φ h hh]
  exact hφ

end IGBlueprint.Lib.N79_1Fed
