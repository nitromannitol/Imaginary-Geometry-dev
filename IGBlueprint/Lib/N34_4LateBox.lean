import IGBlueprint.Lib.N34_4ClipHull
import IGBlueprint.Lib.N34_4Reader44
import IGBlueprint.Lib.N27_4Hull

/-! The window of a late contact (node 34.4). `GermAt` is what the germ at the contact gives,
`Pole44` is what the choice of the disk and of the pole gives. From them: the clipped box, the two
clipped arcs, visibility, and all clauses of `LateGeom44` except `near`, `late` and the two sides,
which enter `late_assemble` as hypotheses. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4
open IGBlueprint.Lib.SphereRiemann
open QuantumZipper (H Hbar)

/-- A half-ball chart at a point of `α` ahead of the contact, on the side of `S`; the real line goes
along `α` in the direction of `σ`. -/
def SideGerm (α : ℝ → ℂ) (σ s s' : ℝ) (S : Set ℂ) : Prop :=
  ∃ (f : ℂ → ℂ) (x₀ κ : ℝ) (m : ℝ → ℝ), 0 < κ ∧
    DifferentiableOn ℂ f (H ∩ ball (x₀ : ℂ) κ) ∧ ContinuousOn f (Hbar ∩ ball (x₀ : ℂ) κ) ∧
    InjOn f (Hbar ∩ ball (x₀ : ℂ) κ) ∧ f '' (H ∩ ball (x₀ : ℂ) κ) ⊆ S ∧
    ∀ x ∈ Ioo (x₀ - κ) (x₀ + κ), m x ∈ Ioo s s' ∧ f (x : ℂ) = α (m x) ∧
      ∀ y ∈ Ioo (x₀ - κ) (x₀ + κ), σ * x < σ * y → m x < m y

/-- A connected germ `S` at the contact, inside `N` and off both curves, with both arms and the
continuation of the second line in its closure. -/
structure GermAt (α β : ℝ → ℂ) (σ s t u v : ℝ) (E N S : Set ℂ) (δ : ℝ) : Prop where
  pos : 0 < δ
  fit : δ < s ∧ s + δ < u ∧ δ < t ∧ t + δ < v
  conn : IsPreconnected S
  sub : S ⊆ N ∩ E
  inN : α '' Icc (s - δ) (s + δ) ∪ β '' Icc (t - δ) (t + δ) ⊆ N
  arcs : α '' Icc s (s + δ) ∪ β '' Icc (t - δ) (t + δ) ⊆ closure S
  side : SideGerm α σ s (s + δ) S

/-- The map of the code `c` from the source plane to the half-plane. -/
def lateT (c : Code44) (C : GateChart) (z : ℂ) : ℂ := tipH44 c (C.map z)

/-- The closed window of the code in the source plane. -/
def lateG (c : Code44) (C : GateChart) (M P : Set ℂ) : Set ℂ :=
  {z | z ∈ M ∧ C.map z ∈ P ∧ C.map z + (c.n : ℂ) * I ∈ rotCompactBase c.D.1 (pythUnit c.u)}

/-- The open window of the code in the source plane. -/
def lateU (c : Code44) (C : GateChart) (M P : Set ℂ) : Set ℂ :=
  {z | z ∈ interior M ∧ C.map z ∈ tube44 c P}

/-- What the choice of the disk and of the pole gives. -/
structure Pole44 (c : Code44) (C : GateChart) (a b : Passage) (s t u r δ : ℝ) (M P S : Set ℂ) :
    Prop where
  boxM : Box44 M
  Mcap : M ⊆ points C.cap
  Mball : M ⊆ ball (a.pos s) r
  boxP : Box44 P
  PM : P ⊆ C.map '' interior M
  arcU : a.pos '' Icc (s - δ) (s + δ) ∪ b.pos '' Icc (t - δ) (t + δ) ⊆ lateU c C M P
  SU : S ⊆ lateU c C M P
  disk : ∀ z : ℂ, z + (c.n : ℂ) * I ∈ c.D.1.cball → z ∈ interior P
  out : ∀ z ∈ M, C.map z + (c.n : ℂ) * I ∈ c.D.1.cball → z ≠ a.pos 0 ∧ z ≠ b.pos 0 ∧ z ≠ a.pos u
  pole : ∀ z ∈ M, z ∈ a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t →
    C.map z + (c.n : ℂ) * I ∉ closedBall (rotPole c.D.1 (pythUnit c.u)) (c.D.1.δ : ℝ)
  dom : lateT c C '' S ⊆ H \ InteractingSLE.fillH (obs44 c C M P a b u t)


/-! ### The half-plane map of one disk -/

theorem late_norm_lt {D : SepDisk} {w : ℂ} (hw : ‖w‖ = 1) {z : ℂ} (hz : z ∈ D.ball) :
    ‖rotToNorth D w z - D.center‖ < (D.rad : ℝ) := by
  rw [norm_rotToNorth_sub D hw]
  simpa [SepDisk.ball, mem_ball, dist_eq_norm] using hz

theorem late_sphere {D : SepDisk} (hD : D.valid) {w : ℂ} (hw : ‖w‖ = 1) {z : ℂ} (hz : z ∈ D.cball)
    (hn : z ∉ D.ball) : (rotMobiusDiskToH D w z).im = 0 := by
  have hr : (0:ℝ) < D.rad := hD.1
  have h1 : ‖z - D.center‖ = (D.rad : ℝ) := by
    refine le_antisymm ?_ ?_
    · simpa [SepDisk.cball, mem_closedBall, dist_eq_norm] using hz
    · simpa [SepDisk.ball, mem_ball, dist_eq_norm] using hn
  have h2 : ‖(rotToNorth D w z - D.center) / (((D.rad : ℝ) : ℂ) * I)‖ = 1 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_I, mul_one,
      norm_rotToNorth_sub D hw, h1, div_self hr.ne']
  set W := (rotToNorth D w z - D.center) / (((D.rad : ℝ) : ℂ) * I) with hW
  change (I * ((1 + W) / (1 - W))).im = 0
  rw [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_re]
  have hnum : (1 + W).re * (1 - W).re + (1 + W).im * (1 - W).im = 1 - ‖W‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, sub_re, add_im, sub_im, one_re, one_im, zero_add, zero_sub]
    ring
  rw [← add_div, hnum, h2]
  simp

theorem late_im_nonneg {D : SepDisk} (hD : D.valid) {w : ℂ} (hw : ‖w‖ = 1) {z : ℂ}
    (hz : z ∈ D.cball) : 0 ≤ (rotMobiusDiskToH D w z).im := by
  by_cases h : z ∈ D.ball
  · have h1 : (0:ℝ) < (rotMobiusDiskToH D w z).im := rotMobiusDiskToH_im_pos hD hw h
    exact h1.le
  · exact (late_sphere hD hw hz h).ge

theorem late_diff {D : SepDisk} (hD : D.valid) {w : ℂ} (hw : ‖w‖ = 1) :
    DifferentiableOn ℂ (rotMobiusDiskToH D w) D.ball := by
  have h1 : Differentiable ℂ (rotToNorth D w) := by
    unfold rotToNorth
    fun_prop
  intro z hz
  have hr : (0:ℝ) < D.rad := hD.1
  have hlt := late_norm_lt hw hz
  have hW : 1 - (rotToNorth D w z - D.center) / (((D.rad : ℝ) : ℂ) * I) ≠ 0 := by
    intro h0
    have h3 := congrArg norm (sub_eq_zero.1 h0).symm
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_I, mul_one,
      norm_one, div_eq_one_iff_eq hr.ne'] at h3
    exact hlt.ne h3
  have h2 : DifferentiableAt ℂ (fun y : ℂ => I * ((1 + (y - D.center) / (((D.rad : ℝ) : ℂ) * I)) /
      (1 - (y - D.center) / (((D.rad : ℝ) : ℂ) * I)))) (rotToNorth D w z) := by
    refine DifferentiableAt.const_mul (DifferentiableAt.fun_div (by fun_prop) (by fun_prop) ?_) _
    exact hW
  have h4 : DifferentiableAt ℂ (mobiusDiskToH D.center (D.rad : ℝ)) (rotToNorth D w z) := h2
  exact (DifferentiableAt.comp z h4 (h1 z)).differentiableWithinAt

theorem late_base_ball {D : SepDisk} (hD : D.valid) {w z : ℂ} (hz : z ∈ interior (rotCompactBase D w)) :
    z ∈ D.ball := by
  have hr : (D.rad : ℝ) ≠ 0 := hD.1.ne'
  have h1 : interior (rotCompactBase D w) ⊆ interior D.cball := interior_mono sdiff_subset
  have h2 := h1 hz
  rwa [SepDisk.cball, interior_closedBall _ hr] at h2

theorem late_ball_base {D : SepDisk} {w z : ℂ} (hz : z ∈ D.ball)
    (hp : z ∉ closedBall (rotPole D w) (D.δ : ℝ)) : z ∈ interior (rotCompactBase D w) := by
  have h1 : IsOpen (D.ball \ closedBall (rotPole D w) (D.δ : ℝ)) := isOpen_ball.sdiff isClosed_closedBall
  refine interior_maximal ?_ h1 ⟨hz, hp⟩
  rintro y ⟨hy, hyp⟩
  exact ⟨ball_subset_closedBall hy, fun h => hyp (ball_subset_closedBall h)⟩

/-! ### The window -/

variable {c : Code44} {C : GateChart} {O : Window} {a b : Passage} {s t u r δ : ℝ} {M P S : Set ℂ}

theorem late_obs (c : Code44) (C : GateChart) (M P : Set ℂ) (a b : Passage) (u τ : ℝ) :
    obs44 c C M P a b u τ =
      lateT c C '' (lateG c C M P ∩ (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 τ)) := by
  ext y
  constructor
  · rintro ⟨w, ⟨⟨z', ⟨⟨z, ⟨hzM, hzK⟩, rfl⟩, hzP⟩, rfl⟩, hw⟩, rfl⟩
    exact ⟨z, ⟨⟨hzM, hzP, hw⟩, hzK⟩, rfl⟩
  · rintro ⟨z, ⟨⟨hzM, hzP, hw⟩, hzK⟩, rfl⟩
    exact ⟨_, ⟨⟨C.map z, ⟨⟨z, ⟨hzM, hzK⟩, rfl⟩, hzP⟩, rfl⟩, hw⟩, rfl⟩

theorem late_shift (c : Code44) : Continuous fun z : ℂ => z + (c.n : ℂ) * I := by fun_prop

theorem late_tube_open (c : Code44) (P : Set ℂ) : IsOpen (tube44 c P) :=
  isOpen_interior.inter (isOpen_interior.preimage (late_shift c))

theorem late_US : lateU c C M P ⊆ lateG c C M P := fun _ hz =>
  ⟨interior_subset hz.1, interior_subset hz.2.1, interior_subset hz.2.2⟩

theorem late_up {z : ℂ} (hz : z ∈ lateU c C M P) : 0 < (lateT c C z).im :=
  rotMobiusDiskToH_im_pos c.D.2 (norm_pythUnit c.u) (late_base_ball c.D.2 hz.2.2)

theorem late_back {z : ℂ} (hz : z ∈ lateG c C M P) : back44 c (lateT c C z) = C.map z := by
  have h1 : C.map z + (c.n : ℂ) * I ≠ rotPole c.D.1 (pythUnit c.u) := fun h =>
    rotPole_notMem_rotCompactBase c.D.2 (pythUnit c.u) (h ▸ hz.2.2)
  change rotMobiusHToDisk c.D.1 (pythUnit c.u)
    (rotMobiusDiskToH c.D.1 (pythUnit c.u) (C.map z + (c.n : ℂ) * I)) - (c.n : ℂ) * I = C.map z
  rw [rotMobiusHToDisk_rotMobiusDiskToH c.D.2 (norm_pythUnit c.u) h1]
  ring

theorem late_box (hC : C.good O) (hP : Pole44 c C a b s t u r δ M P S) :
    ClipBox (lateG c C M P) (lateU c C M P) (lateT c C) := by
  obtain ⟨-, -, hCd, hCi, -⟩ := hC
  have hMc : IsCompact M := by
    obtain ⟨x, y, ρ, -, rfl⟩ := hP.boxM
    exact isCompact_closedBall _ _
  have hPc : IsClosed P := by
    obtain ⟨x, y, ρ, -, rfl⟩ := hP.boxP
    exact isClosed_closedBall
  have hcM : ContinuousOn C.map M := hCd.continuousOn.mono hP.Mcap
  have hbase := isCompact_rotCompactBase c.D.1 (pythUnit c.u)
  refine ⟨?_, ?_, late_US, ?_, ?_, ?_⟩
  · have h1 : IsClosed (M ∩ C.map ⁻¹' (P ∩ (fun z : ℂ => z + (c.n : ℂ) * I) ⁻¹'
        rotCompactBase c.D.1 (pythUnit c.u))) :=
      hcM.preimage_isClosed_of_isClosed hMc.isClosed
        (hPc.inter (hbase.isClosed.preimage (late_shift c)))
    exact hMc.of_isClosed_subset h1 inter_subset_left
  · exact (hcM.mono interior_subset).isOpen_inter_preimage isOpen_interior (late_tube_open c P)
  · have h1 := continuousOn_rotMobiusDiskToH c.D.2 (norm_pythUnit c.u)
      (rotPole_notMem_rotCompactBase c.D.2 (pythUnit c.u))
    have h2 : ContinuousOn (fun z => C.map z + (c.n : ℂ) * I) (lateG c C M P) :=
      (hcM.mono fun z hz => hz.1).add continuousOn_const
    exact h1.comp h2 fun z hz => hz.2.2
  · intro z hz w hw h
    have h1 := congrArg (back44 c) h
    rw [late_back hz, late_back hw] at h1
    exact hCi (hP.Mcap hz.1) (hP.Mcap hw.1) h1
  · intro z hz
    exact late_im_nonneg c.D.2 (norm_pythUnit c.u) hz.2.2.1

theorem late_holo (hC : C.good O) (hP : Pole44 c C a b s t u r δ M P S) :
    DifferentiableOn ℂ (lateT c C) (lateU c C M P) := by
  obtain ⟨-, -, hCd, -, -⟩ := hC
  have h1 : DifferentiableOn ℂ (fun z => C.map z + (c.n : ℂ) * I) (lateU c C M P) :=
    (hCd.mono fun z hz => hP.Mcap (interior_subset hz.1)).add_const _
  exact (late_diff c.D.2 (norm_pythUnit c.u)).comp h1 fun z hz => late_base_ball c.D.2 hz.2.2

/-- A point of the window on the two curves is either inside or is sent to the real line. -/
theorem late_edge (hC : C.good O) (hP : Pole44 c C a b s t u r δ M P S) {z : ℂ}
    (hz : z ∈ lateG c C M P) (hK : z ∈ a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t)
    (hU : z ∉ lateU c C M P) : (lateT c C z).im = 0 := by
  obtain ⟨-, -, -, hCi, -⟩ := hC
  refine late_sphere c.D.2 (norm_pythUnit c.u) hz.2.2.1 fun hb => hU ?_
  refine ⟨?_, hP.disk _ hz.2.2.1, late_ball_base hb (hP.pole z hz.1 hK)⟩
  obtain ⟨z', hz', h⟩ := hP.PM hz.2.1
  rwa [← hCi (hP.Mcap (interior_subset hz')) (hP.Mcap hz.1) h]

theorem late_arc (hC : C.good O) (hP : Pole44 c C a b s t u r δ M P S) {γ : ℝ → ℂ} {q : ℝ}
    (hq : 0 ≤ q) (hc : ContinuousOn γ (Icc 0 q)) (hi : InjOn γ (Icc 0 q))
    (h0 : ∀ z ∈ M, C.map z + (c.n : ℂ) * I ∈ c.D.1.cball → z ≠ γ 0)
    (hK : γ '' Icc 0 q ⊆ a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t) :
    ClipArc (lateG c C M P) (lateU c C M P) (lateT c C) γ q where
  nonneg := hq
  cont := hc
  inj := hi
  out := fun h => h0 _ h.1 h.2.2.1 rfl
  edge := fun _ hl hG hU => late_edge hC hP hG (hK (mem_image_of_mem γ hl)) hU

theorem late_arc_a (hC : C.good O) (hP : Pole44 c C a b s t u r δ M P S) (hau : a.gateArc u)
    (hca : ContinuousOn a.pos (Icc 0 u)) :
    ClipArc (lateG c C M P) (lateU c C M P) (lateT c C) a.pos u :=
  late_arc hC hP hau.1.le hca hau.2.2.1 (fun z hz h => (hP.out z hz h).1) subset_union_left

theorem late_arc_b (hC : C.good O) (hP : Pole44 c C a b s t u r δ M P S) {v τ : ℝ}
    (hbv : b.gateArc v) (hcb : ContinuousOn b.pos (Icc 0 v)) (h0 : 0 ≤ τ) (hτ : τ ≤ t) (hv : t < v) :
    ClipArc (lateG c C M P) (lateU c C M P) (lateT c C) b.pos τ :=
  late_arc hC hP h0 (hcb.mono (Icc_subset_Icc_right (hτ.trans hv.le)))
    (hbv.2.2.1.mono (Icc_subset_Icc_right (hτ.trans hv.le))) (fun z hz h => (hP.out z hz h).2.1)
    ((image_mono (Icc_subset_Icc_right hτ)).trans subset_union_right)

theorem late_end (hP : Pole44 c C a b s t u r δ M P S) : a.pos u ∉ lateG c C M P := fun h =>
  (hP.out _ h.1 h.2.2.1).2.2 rfl

/-! ### Visibility -/

theorem late_dom (hP : Pole44 c C a b s t u r δ M P S) {τ : ℝ} (hτ : τ ≤ t) :
    lateT c C '' S ⊆ H \ InteractingSLE.fillH (obs44 c C M P a b u τ) := by
  refine hP.dom.trans (sdiff_subset_sdiff_right (InteractingSLE.fillH_mono ?_))
  rw [late_obs, late_obs]
  exact image_mono (inter_subset_inter_right _
    (union_subset_union_right _ (image_mono (Icc_subset_Icc_right hτ))))

theorem late_visible (hC : C.good O) (hP : Pole44 c C a b s t u r δ M P S) {τ : ℝ} (hτ : τ ≤ t)
    {h : ℂ → ℂ} (hh : Ext44 (obs44 c C M P a b u τ) h) {z : ℂ} (hz : z ∈ closure S)
    (hzU : z ∈ lateU c C M P) : ∃ ζ ∈ Hbar, h ζ = lateT c C z := by
  have h1 : ContinuousWithinAt (lateT c C) S z :=
    ((late_box hC hP).cont z (late_US hzU)).mono (hP.SU.trans late_US)
  exact ob_closure_image hh (closure_mono (late_dom hP hτ) (h1.mem_closure_image hz))

theorem late_real {B : Set ℂ} {h : ℂ → ℂ} (hh : Ext44 B h) {ζ : ℂ} (hζ : ζ ∈ Hbar) (hB : h ζ ∈ B) :
    ζ = ((ζ.re : ℝ) : ℂ) := by
  rcases ob_cases hζ with h0 | h0
  · exfalso
    have h1 : h ζ ∈ H \ InteractingSLE.fillH B := hh.image ▸ mem_image_of_mem h h0
    exact h1.2 (N27_4.mem_fillH_of_mem h1.1 hB)
  · exact h0

/-- A visible point of the two curves is the image of a real point. -/
theorem late_foot (hC : C.good O) (hP : Pole44 c C a b s t u r δ M P S) {h : ℂ → ℂ}
    (hh : Ext44 (obs44 c C M P a b u t) h) {z : ℂ} (hz : z ∈ closure S) (hzU : z ∈ lateU c C M P)
    (hK : z ∈ a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t) : ∃ x : ℝ, h x = lateT c C z := by
  obtain ⟨ζ, hζ, h1⟩ := late_visible hC hP le_rfl hh hz hzU
  have h2 : h ζ ∈ obs44 c C M P a b u t := by
    rw [h1, late_obs]
    exact mem_image_of_mem _ ⟨late_US hzU, hK⟩
  refine ⟨ζ.re, ?_⟩
  rw [← late_real hh hζ h2, h1]

/-- An earlier contact close to `t` is also close to `s` on the first line. -/
theorem late_old (hq : (s,t) ∈ a.gateContacts b) {v : ℝ} (hu : s < u) (hv : t < v)
    (hau : a.gateArc u) (hca : ContinuousOn a.pos (Icc 0 u)) (hcb : ContinuousOn b.pos (Icc 0 v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > (0:ℝ), ∀ s₀ t₁ : ℝ, (s₀,t₁) ∈ a.gateContacts b → t₁ ∈ Ioc (t - δ₁) t → s₀ ≤ s →
      s - ε < s₀ := by
  have hK : IsCompact (a.pos '' Icc 0 (s - ε)) :=
    isCompact_Icc.image_of_continuousOn (hca.mono (Icc_subset_Icc_right (by linarith)))
  have hn : b.pos t ∉ a.pos '' Icc 0 (s - ε) := by
    rintro ⟨x, hx, h⟩
    have h1 : x = s := hau.2.2.1 ⟨hx.1, by linarith [hx.2]⟩ ⟨hq.1.1.le, hu.le⟩ (h.trans hq.2.2.symm)
    linarith [hx.2]
  have h1 : ∀ᶠ y in 𝓝[Icc 0 v] t, b.pos y ∉ a.pos '' Icc 0 (s - ε) :=
    (hcb t ⟨hq.2.1.1.le, hv.le⟩).eventually (hK.isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨δ₁, hδ₁, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨δ₁, hδ₁, fun s₀ t₁ hc ht hs => ?_⟩
  by_contra hlt
  have h3 : t₁ ∈ ball t δ₁ ∩ Icc 0 v := by
    refine ⟨?_, hc.2.1.1.le, ht.2.trans hv.le⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  exact h2 h3 ⟨s₀, ⟨hc.1.1.le, not_lt.1 hlt⟩, hc.2.2⟩

/-! ### The assembly -/

/-- All clauses of `LateGeom44` from the germ, the pole and the three clauses `near`, `late` and
the sides. -/
theorem late_assemble (hC : C.good O) {e : Side} {v : ℝ} (hq : (s,t) ∈ a.gateContacts b)
    (hu : s < u) (hv : t < v) (hau : a.gateArc u) (hbv : b.gateArc v)
    (hca : ContinuousOn a.pos (Icc 0 u)) (hcb : ContinuousOn b.pos (Icc 0 v)) {E : Set ℂ}
    (hG : GermAt a.pos b.pos e.opp.sign s t u v E univ S δ) (hP : Pole44 c C a b s t u r δ M P S)
    (hnear : ∀ ρ > (0:ℝ), ∃ δ₁ > (0:ℝ), ∀ s₀ t₁ : ℝ, (s₀,t₁) ∈ a.gateContacts b →
      t₁ ∈ Ioc (t - δ₁) t → s₀ ≤ s → Isolated44 a b u t₁ →
      InteractingSLE.fillH (obs44 c C M P a b u t) ⊆
        InteractingSLE.fillH (obs44 c C M P a b u t₁) ∪
          Metric.closedBall (tipH44 c (C.map (a.pos s))) ρ)
    (hlate : ∃ δ₁ > (0:ℝ), ∀ s₀ t₁ : ℝ, (s₀,t₁) ∈ a.gateContacts b →
      t₁ ∈ Ioc (t - δ₁) t → s₀ ≤ s → Isolated44 a b u t₁ →
      Obstacle44 (obs44 c C M P a b u t₁) ∧
      ∀ h₁, Ext44 (obs44 c C M P a b u t₁) h₁ → InjOn h₁ Hbar ∧
        (fun z => tipH44 c (C.map z)) ''
          (a.pos '' Icc s₀ (s + δ) ∪ b.pos '' Icc (t - δ) (t + δ)) ⊆ h₁ '' Hbar)
    (hside : ∀ h, Ext44 (obs44 c C M P a b u t) h → InjOn h Hbar → ∀ x ωa ωb : ℝ,
      h x = tipH44 c (C.map (a.pos s)) → h ωa = tipH44 c (C.map (a.pos (s + δ))) →
      h ωb = tipH44 c (C.map (b.pos (t - δ))) →
      0 < e.opp.sign * (ωa - x) ∧ e.opp.sign * (ωb - x) < 0) :
    ∃ g : LateData44, LateGeom44 C e a b s t u v r g := by
  have hst : a.pos s = b.pos t := hq.2.2
  have hs0 : 0 < s := hq.1.1
  have ht0 : 0 < t := hq.2.1.1
  obtain ⟨hδs, hδu, hδt, hδv⟩ := hG.fit
  have hδ := hG.pos
  have hbox := late_box hC hP
  have h1 := late_arc_a hC hP hau hca
  have h2 := late_arc_b hC hP hbv hcb ht0.le le_rfl hv
  have hobs : Obstacle44 (obs44 c C M P a b u t) := by
    rw [late_obs]
    exact clip_obstacle hbox h1 h2
  obtain ⟨h, hh⟩ := ob_ext hobs
  have hinj : InjOn h Hbar := by
    have hh' := hh
    rw [late_obs] at hh'
    exact clip_injOn hbox h1 h2 (late_end hP) (s₀ := s) ⟨hs0.le, hu.le⟩ hst.symm hh'
  have haU : ∀ x ∈ Icc (s - δ) (s + δ), a.pos x ∈ lateU c C M P := fun x hx =>
    hP.arcU (Or.inl (mem_image_of_mem _ hx))
  have hbU : ∀ x ∈ Icc (t - δ) (t + δ), b.pos x ∈ lateU c C M P := fun x hx =>
    hP.arcU (Or.inr (mem_image_of_mem _ hx))
  have haS : ∀ x ∈ Icc s (s + δ), a.pos x ∈ closure S := fun x hx =>
    hG.arcs (Or.inl (mem_image_of_mem _ hx))
  have hbS : ∀ x ∈ Icc (t - δ) (t + δ), b.pos x ∈ closure S := fun x hx =>
    hG.arcs (Or.inr (mem_image_of_mem _ hx))
  have hsU := haU s ⟨by linarith, by linarith⟩
  obtain ⟨x, hx⟩ := late_foot hC hP hh (haS s ⟨le_rfl, by linarith⟩) hsU
    (Or.inl (mem_image_of_mem _ ⟨hs0.le, hu.le⟩))
  obtain ⟨ωa, ha⟩ := late_foot hC hP hh (haS (s + δ) ⟨by linarith, le_rfl⟩)
    (haU (s + δ) ⟨by linarith, le_rfl⟩) (Or.inl (mem_image_of_mem _ ⟨by linarith, hδu.le⟩))
  obtain ⟨ωb, hb⟩ := late_foot hC hP hh (hbS (t - δ) ⟨le_rfl, by linarith⟩)
    (hbU (t - δ) ⟨le_rfl, by linarith⟩) (Or.inr (mem_image_of_mem _ ⟨by linarith, by linarith⟩))
  have hwU := hbU (t + δ) ⟨by linarith, le_rfl⟩
  obtain ⟨ω, hω, hw⟩ := late_visible hC hP le_rfl hh (hbS (t + δ) ⟨by linarith, le_rfl⟩) hwU
  obtain ⟨hsa, hsb⟩ := hside h hh hinj x ωa ωb hx ha hb
  have hax : 0 < |ωa - x| := abs_pos.2 fun h0 => by rw [h0] at hsa; simp at hsa
  have hbx : 0 < |ωb - x| := abs_pos.2 fun h0 => by rw [h0] at hsb; simp at hsb
  have hωx : 0 < ‖ω - x‖ := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h0 => ?_)
    have h3 : lateT c C (b.pos (t + δ)) = lateT c C (b.pos t) := by
      rw [← hw, h0, hx, hst]
    have h4 := hbox.inj (late_US hwU) (late_US (hst ▸ hsU)) h3
    have h5 := hbv.2.2.1 ⟨by linarith, hδv.le⟩ ⟨ht0.le, hv.le⟩ h4
    linarith
  have hback : ContinuousOn (back44 c) H :=
    (differentiableOn_rotMobiusHToDisk c.D.1 (pythUnit c.u)).continuousOn.sub continuousOn_const
  have hWo : IsOpen (H ∩ back44 c ⁻¹' tube44 c P) :=
    hback.isOpen_inter_preimage ob_isOpen_H (late_tube_open c P)
  have hWx : h x ∈ H ∩ back44 c ⁻¹' tube44 c P := by
    rw [hx]
    refine ⟨late_up hsU, ?_⟩
    change back44 c (lateT c C (a.pos s)) ∈ tube44 c P
    rw [late_back (late_US hsU)]
    exact hsU.2
  obtain ⟨κ, hκ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hh.cont x (ob_ofReal_mem x)).preimage_mem_nhdsWithin (hWo.mem_nhds hWx))
  obtain ⟨q, hq0, hqm⟩ := exists_rat_btwn (show (0:ℝ) <
    min (min (κ / 5) (‖ω - x‖ / 2)) (min (|ωa - x| / 5) (|ωb - x| / 5)) by positivity)
  have hq1 : (q:ℝ) < κ / 5 := hqm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hq2 : (q:ℝ) < ‖ω - x‖ / 2 := hqm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hq3 : (q:ℝ) < |ωa - x| / 5 := hqm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hq4 : (q:ℝ) < |ωb - x| / 5 := hqm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨i, hi⟩ := surjective_code44 ⟨c.D, c.u, ⟨q, by exact_mod_cast hq0⟩, c.n⟩
  have E1 : ∀ τ, obs44 (code44 i) C M P a b u τ = obs44 c C M P a b u τ := by
    rw [hi]
    exact fun _ => rfl
  have E2 : tube44 (code44 i) P = tube44 c P := by
    rw [hi]
    rfl
  have E3 : tipH44 (code44 i) = tipH44 c := by
    rw [hi]
    rfl
  have E4 : back44 (code44 i) = back44 c := by
    rw [hi]
    rfl
  have E5 : (((code44 i).q.1 : ℚ) : ℝ) = q := by rw [hi]
  refine ⟨⟨M, P, i, h, x, ωa, ωb, ω, s - δ, s + δ, t - δ, t + δ⟩, ?_⟩
  refine
    { boxM := hP.boxM
      Mcap := hP.Mcap
      Mball := hP.Mball
      boxP := hP.boxP
      PM := hP.PM
      sm_mem := ⟨by linarith, by linarith⟩
      xa_mem := ⟨by linarith, hδu⟩
      xb_mem := ⟨by linarith, by linarith⟩
      w_mem := ⟨by linarith, hδv⟩
      aM := ?_
      bM := ?_
      aP := ?_
      bP := ?_
      obs := ?_
      ext := ?_
      inj := hinj
      tip := ?_
      hx := ?_
      chart := ?_
      ha := ?_
      hb := ?_
      hω := ⟨hω, ?_⟩
      side_a := ⟨hsa, ?_⟩
      side_b := ⟨?_, ?_⟩
      far := ?_
      near := ?_
      late := ?_ }
  · rintro _ ⟨y, hy, rfl⟩
    exact (haU y hy).1
  · rintro _ ⟨y, hy, rfl⟩
    exact (hbU y hy).1
  · change _ ⊆ tube44 (code44 i) P
    rw [E2]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact (haU y hy).2
  · change _ ⊆ tube44 (code44 i) P
    rw [E2]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact (hbU y hy).2
  · change Obstacle44 (obs44 (code44 i) C M P a b u t)
    rw [E1]
    exact hobs
  · change Ext44 (obs44 (code44 i) C M P a b u t) h
    rw [E1]
    exact hh
  · change tipH44 (code44 i) _ ∈ H
    rw [E3]
    exact late_up hsU
  · change h x = tipH44 (code44 i) _
    rw [E3]
    exact hx
  · intro z hz
    have hz1 : z ∈ Hbar ∩ closedBall (0:ℂ) 4 := by
      refine closure_minimal ?_ (ob_isClosed_Hbar.inter isClosed_closedBall) hz
      rintro y ⟨hy1, hy2⟩
      exact ⟨ob_H_sub hy1, ball_subset_closedBall hy2⟩
    have hz2 : ‖z‖ ≤ 4 := by simpa using hz1.2
    have hz3 : 0 ≤ z.im := hz1.1
    have h3 : (x : ℂ) + ((q : ℝ) : ℂ) * z ∈ ball (x : ℂ) κ ∩ Hbar := by
      constructor
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hq0.le]
        nlinarith
      · change 0 ≤ ((x : ℂ) + ((q : ℝ) : ℂ) * z).im
        rw [add_im, ofReal_im, zero_add, im_ofReal_mul]
        exact mul_nonneg hq0.le hz3
    have h4 := hball h3
    change h ((x : ℂ) + ((((code44 i).q.1 : ℚ) : ℝ) : ℂ) * z) ∈ H ∧
      back44 (code44 i) (h ((x : ℂ) + ((((code44 i).q.1 : ℚ) : ℝ) : ℂ) * z)) ∈ tube44 (code44 i) P
    rw [E5, E4, E2]
    exact h4
  · change h ωa = tipH44 (code44 i) _
    rw [E3]
    exact ha
  · change h ωb = tipH44 (code44 i) _
    rw [E3]
    exact hb
  · change h ω = tipH44 (code44 i) _
    rw [E3]
    exact hw
  · change 5 * (((code44 i).q.1 : ℚ) : ℝ) < |ωa - x|
    rw [E5]
    linarith
  · change 0 < e.sign * (ωb - x)
    have h3 : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]
    rw [h3] at hsb
    linarith
  · change 5 * (((code44 i).q.1 : ℚ) : ℝ) < |ωb - x|
    rw [E5]
    linarith
  · change 2 * (((code44 i).q.1 : ℚ) : ℝ) < ‖ω - x‖
    rw [E5]
    linarith
  · change ∀ ρ > (0:ℝ), ∃ δ₁ > (0:ℝ), ∀ s₀ t₁ : ℝ, (s₀,t₁) ∈ a.gateContacts b →
      t₁ ∈ Ioc (t - δ₁) t → s₀ ≤ s → Isolated44 a b u t₁ →
      InteractingSLE.fillH (obs44 (code44 i) C M P a b u t) ⊆
        InteractingSLE.fillH (obs44 (code44 i) C M P a b u t₁) ∪
          Metric.closedBall (tipH44 (code44 i) (C.map (a.pos s))) ρ
    simp only [E1, E3]
    exact hnear
  · change ∃ δ₁ > (0:ℝ), ∀ s₀ t₁ : ℝ, (s₀,t₁) ∈ a.gateContacts b →
      t₁ ∈ Ioc (t - δ₁) t → s₀ ≤ s → Isolated44 a b u t₁ →
      Obstacle44 (obs44 (code44 i) C M P a b u t₁) ∧
      ∀ h₁, Ext44 (obs44 (code44 i) C M P a b u t₁) h₁ → InjOn h₁ Hbar ∧
        (fun z => tipH44 (code44 i) (C.map z)) ''
          (a.pos '' Icc s₀ (s + δ) ∪ b.pos '' Icc (t - δ) (t + δ)) ⊆ h₁ '' Hbar
    simp only [E1, E3]
    exact hlate

end IGBlueprint.Lib.N34_4
