import MoT.S16C4A
import MoT.S08S1B

/-!
# Piece 16.C4, part B: the piece of a cell

`exists_piece`: a cell `(s₀,s₁;t₀,t₁)` between `L` and `L + 2πi` is a piece of the plane cut along the curve; its right bank has the times
`(θ s₀, θ s₁)`, its left bank the times `(θ t₀, θ t₁)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology IGBlueprint IGBlueprint.Lib
open InteractingSLE.WangWu (jordanIn)
open QuantumZipper.CA (cayley cayleyInv)
open scoped Real Classical

namespace MoT.S16C4

open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-- The domain on the sphere of a cell. -/
def cellDom (L : ℝ → ℂ) (s₀ s₁ t₀ t₁ : ℝ) : Region :=
  pt '' (Complex.exp '' (pk ⁻¹' jordanIn (loop L (deck 1 ∘ L) s₀ s₁ t₀ t₁)))

/-! ### The Moebius map of the closed half-plane onto the closed disk -/

/-- `∞ ↦ v`, `0 ↦ v cayley a`. -/
def moeb (v : ℂ) (a : ℝ) (p : Sph) : ℂ := OnePoint.elim p v fun z => v * cayley (z + a)

theorem moeb_pole (v : ℂ) (a : ℝ) : moeb v a pole = v := rfl
theorem moeb_pt (v : ℂ) (a : ℝ) (z : ℂ) : moeb v a (pt z) = v * cayley (z + a) := rfl

theorem add_ne {z : ℂ} {a : ℝ} (hz : 0 ≤ z.im) : z + a + Complex.I ≠ 0 := fun h0 => by
  have := congrArg Complex.im h0; simp at this; linarith

theorem moeb_ball {v : ℂ} (hv : ‖v‖ = 1) (a : ℝ) {z : ℂ} (hz : 0 < z.im) : v * cayley (z + a) ∈ ball (0 : ℂ) 1 := by
  have h1 : cayley (z + a) ∈ ball (0 : ℂ) 1 := QuantumZipper.CA.cayley_mem_ball (by show 0 < (z + a).im; simpa using hz)
  rw [mem_ball_zero_iff] at h1 ⊢; rwa [norm_mul, hv, one_mul]

theorem moeb_closedBall {v : ℂ} (hv : ‖v‖ = 1) (a : ℝ) {p : Sph} (hp : p ∈ closure half) : moeb v a p ∈ closedBall (0 : ℂ) 1 := by
  rcases N1_1.mem_cl_cases hp with rfl | ⟨z, hz, rfl⟩
  · exact mem_closedBall_zero_iff.2 hv.le
  · have h1 : cayley (z + a) ∈ closedBall (0 : ℂ) 1 := QuantumZipper.CA.cayley_mem_closedBall (by show 0 ≤ (z + a).im; simpa using hz)
    rw [moeb_pt]
    rw [mem_closedBall_zero_iff] at h1 ⊢; rwa [norm_mul, hv, one_mul]

theorem moeb_inj {v : ℂ} (hv : ‖v‖ = 1) {a : ℝ} {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (h : v * cayley (z + a) = v * cayley (w + a)) :
    z = w := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  exact add_right_cancel (QuantumZipper.CA.Uniformizer.cayley_injOn_Hbar (show 0 ≤ (z + a).im by simpa using hz)
    (show 0 ≤ (w + a).im by simpa using hw) (mul_left_cancel₀ hv0 h))

theorem moeb_surj {v : ℂ} (hv : ‖v‖ = 1) (a : ℝ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : ∃ z : ℂ, 0 < z.im ∧ v * cayley (z + a) = w := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have h1 : v⁻¹ * w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hw ⊢; rwa [norm_mul, norm_inv, hv, inv_one, one_mul]
  have h2 : v⁻¹ * w ≠ 1 := fun h => by rw [h, mem_ball_zero_iff, norm_one] at h1; exact lt_irrefl _ h1
  refine ⟨cayleyInv (v⁻¹ * w) - a, ?_, ?_⟩
  · have h3 : 0 < (cayleyInv (v⁻¹ * w)).im := QuantumZipper.CA.cayleyInv_mem_H h1
    simpa using h3
  · rw [sub_add_cancel, QuantumZipper.CA.cayley_cayleyInv h2, mul_inv_cancel_left₀ hv0]

theorem moeb_cont (v : ℂ) (a : ℝ) : ContinuousOn (moeb v a) (closure half) := fun p hp => by
  refine ContinuousAt.continuousWithinAt ?_
  rcases N1_1.mem_cl_cases hp with rfl | ⟨z, hz, rfl⟩
  · show ContinuousAt (moeb v a) (OnePoint.infty : OnePoint ℂ)
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have h2 : Tendsto (fun w : ℂ => cayley (w + a)) (cobounded ℂ) (𝓝 1) :=
      QuantumZipper.CA.tendsto_cayley_cobounded.comp (tendsto_add_const_cobounded (a : ℂ))
    have h3 := h2.const_mul v
    rw [mul_one] at h3
    exact h3
  · show ContinuousAt (moeb v a) (z : OnePoint ℂ)
    rw [OnePoint.continuousAt_coe]
    have h1 := (QuantumZipper.CA.differentiableAt_cayley (add_ne (a := a) hz)).continuousAt
    exact continuousAt_const.mul (h1.comp (f := fun w : ℂ => w + a) (by fun_prop))

namespace Clocked
variable {L : ℝ → ℂ} {c : Curve} {θ : ℝ → ℝ} (K : Clocked L c θ)
include K

theorem slit_eq : points (S08S1.off c) = Slit L := Set.ext fun _ => S08S1.mem_off.trans K.mem_trace

/-- The domain of a cell is a component of the slit region. -/
theorem slitComp {s₀ s₁ t₀ t₁ : ℝ} (C : Cell L (deck 1 ∘ L) s₀ s₁ t₀ t₁) :
    IsComp (planeRegion \ (c.trace ∪ c.trace)) (cellDom L s₀ s₁ t₀ t₁) := by
  obtain ⟨w, hw⟩ : (jordanIn (loop L (deck 1 ∘ L) s₀ s₁ t₀ t₁)).Nonempty :=
    closure_nonempty_iff.1 ⟨_, InteractingSLE.WangWu.mem_closure_jordanIn (C.jordan K.line K.line') C.open_mem⟩
  obtain ⟨z, hz, rfl⟩ := C.inside_gap K.line K.line' K.below hw
  obtain ⟨x, hx, he⟩ : IsComp (Slit L) (Complex.exp '' (pk ⁻¹' jordanIn (loop L (deck 1 ∘ L) s₀ s₁ t₀ t₁))) :=
    N29_5Fin.exp_comp K.line K.below ⟨z, hz, (C.comp_eq K.line K.line' K.below hw).symm⟩
  refine S08S1.isComp_iff.2 ⟨x, K.slit_eq ▸ hx, ?_⟩
  show pt '' _ = pt '' connectedComponentIn (points (S08S1.off c)) x
  rw [K.slit_eq, he]

/-- Each component of the slit region is the domain of a cell. -/
theorem exists_cell {U : Region} (hU : IsComp (planeRegion \ (c.trace ∪ c.trace)) U) :
    ∃ s₀ s₁ t₀ t₁, Cell L (deck 1 ∘ L) s₀ s₁ t₀ t₁ ∧ U = cellDom L s₀ s₁ t₀ t₁ := by
  obtain ⟨x, hx, rfl⟩ := S08S1.isComp_iff.1 hU
  have hx' : x ∈ Slit L := K.slit_eq ▸ hx
  obtain ⟨z, hz, rfl⟩ := (bijOn_gap K.line K.below).surjOn hx'
  obtain ⟨s₀, s₁, t₀, t₁, C, hin, -⟩ := N29_5Fin.exists_cell K.line K.line' K.below hz
  refine ⟨s₀, s₁, t₀, t₁, C, ?_⟩
  show pt '' connectedComponentIn (points (S08S1.off c)) _ = pt '' _
  rw [K.slit_eq, ← C.comp_eq K.line K.line' K.below hin,
    image_component Complex.continuous_exp Complex.isOpenMap_exp (isOpen_Gap K.line K.line') (bijOn_gap K.line K.below) hz]

/-- **The piece of a cell.** -/
theorem exists_piece {s₀ s₁ t₀ t₁ : ℝ} (C : Cell L (deck 1 ∘ L) s₀ s₁ t₀ t₁) :
    ∃ p : Piece, IsPiece planeRegion (slitWalls fun _ => c) p ∧ p.U = cellDom L s₀ s₁ t₀ t₁ ∧
      p.a .right = θ s₀ ∧ p.b .right = θ s₁ ∧ p.a .left = θ t₀ ∧ p.b .left = θ t₁ := by
  have hL := K.line
  have hg := K.line'
  have hB := K.below
  have hJ := C.jordan hL hg
  obtain ⟨φ, hφ⟩ := C.exists_disk hL hB
  obtain ⟨w₀, hw₀⟩ : (jordanIn (loop L (deck 1 ∘ L) s₀ s₁ t₀ t₁)).Nonempty :=
    closure_nonempty_iff.1 ⟨_, InteractingSLE.WangWu.mem_closure_jordanIn hJ C.open_mem⟩
  obtain ⟨z₀, hz₀, rfl⟩ := C.inside_gap hL hg hB hw₀
  obtain ⟨v, a, hv, hφ0, hφ1, hb1, hb2⟩ : ∃ (v : ℂ) (a : ℝ), ‖v‖ = 1 ∧ φ (v * cayley a) = lineArc L s₀ ∧ φ v = lineArc L s₁ ∧
      (fun x : ℝ => φ (v * cayley ((x : ℂ) + a))) '' Ioi 0 = lineArc L '' Ioo s₀ s₁ ∧
      (fun x : ℝ => φ (v * cayley ((x : ℂ) + a))) '' Iio 0 = lineArc (deck 1 ∘ L) '' Ioo t₀ t₁ := by
    obtain ⟨s₀', s₁', t₀', t₁', c', hin, hturn⟩ := N29_5Fin.exists_cell hL hg hB hz₀
    obtain ⟨e1, e2, e3, e4⟩ := N37_4Fin.cell_eq hL hg hB C c' hw₀ hin
    subst e1 e2 e3 e4
    exact C.exists_banks hL hg hφ hw₀ hturn
  set J := loop L (deck 1 ∘ L) s₀ s₁ t₀ t₁ with hJd
  have hD : jordanIn J ⊆ Diam := C.inside_Diam
  have himg : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) 1 → φ w ∈ insert (1 : ℂ) (insert (-1) Diam) := fun {w} hw => by
    rw [← ball_union_sphere] at hw
    rcases hw with hw | hw
    · exact Or.inr (Or.inr (hD (hφ.mem hw)))
    · have h1 : φ w ∈ J := hφ.sphere_eq ▸ mem_image_of_mem φ hw
      rcases C.loop_sub h1 with h2 | h2 | h2
      · exact Or.inr (Or.inr h2)
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
  set F : SphereMap := fun p => proj (φ (moeb v a p)) with hF
  have hFc : ContinuousOn F (closure half) := continuousOn_proj.comp (hφ.cont.comp (moeb_cont v a) fun p hp => moeb_closedBall hv a hp)
    fun p hp => himg (moeb_closedBall hv a hp)
  have hFin : ∀ {z : ℂ}, 0 < z.im → F (pt z) = pt (Complex.exp (unpk (φ (v * cayley (z + a))))) := fun {z} hz =>
    proj_mem (hD (hφ.mem (moeb_ball hv a hz)))
  have hcomp := K.slitComp C
  have hregU : IsRegion (cellDom L s₀ s₁ t₀ t₁) := by
    have h1 : IsOpen (pk ⁻¹' jordanIn J) := (InteractingSLE.WangWu.isOpen_jordanIn hJ).preimage continuous_pk
    refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ h1), ?_⟩
    obtain ⟨x, hx, he⟩ := hcomp
    rw [he]; exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  -- the banks
  have hbank : ∀ σ : ℝ, σ * σ = 1 → ∀ (f : ℝ → ℂ) (_ : ProperLine f) {p q : ℝ} (_ : p ∈ Icc (0 : ℝ) 1) (_ : q ∈ Icc (0 : ℝ) 1) (_ : p < q),
      (fun x : ℝ => φ (v * cayley (((σ * x : ℝ) : ℂ) + a))) '' Ioi 0 = lineArc f '' Ioo p q → lineArc L s₀ = lineArc f p →
      (∀ s ∈ Icc (0 : ℝ) 1, proj (lineArc f s) = proj (lineArc L s)) →
      ∃ u : ℝ → ℝ, 0 ≤ θ p ∧ θ p < θ q ∧ θ q ≤ 1 ∧ ContinuousOn u (Ioi 0) ∧ StrictMonoOn u (Ioi 0) ∧ u '' Ioi 0 = Ioo (θ p) (θ q) ∧
        ∀ x > 0, F (realPt (σ * x)) = c.run (u x) := by
    intro σ hσ f hf p q hp hq hpq h1 h2 h3
    have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
    have hsub : Icc p q ⊆ Icc 0 1 := Icc_subset_Icc hp.1 hq.2
    have hre : ∀ x : ℝ, (0 : ℝ) ≤ (((σ * x : ℝ) : ℂ)).im := fun x => (Complex.ofReal_im _).ge
    have hcl : ∀ x : ℝ, realPt (σ * x) ∈ closure half := fun x => N1_1.pt_mem_cl (hre x)
    have hcc : Continuous fun x : ℝ => φ (v * cayley (((σ * x : ℝ) : ℂ) + a)) := by
      refine (hφ.cont.comp (moeb_cont v a) fun p hp => moeb_closedBall hv a hp).comp_continuous
        (f := fun x : ℝ => realPt (σ * x)) ?_ hcl
      exact OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
    obtain ⟨τ, a1, a2, a3, a4⟩ := exists_times (c := fun x : ℝ => φ (v * cayley (((σ * x : ℝ) : ℂ) + a))) (u := lineArc f) hpq hcc.continuousOn
      (fun x _ y _ he => by
        have h4 := hφ.inj (moeb_closedBall hv a (hcl x)) (moeb_closedBall hv a (hcl y)) he
        have h5 : (σ * x : ℝ) = σ * y := by exact_mod_cast moeb_inj hv (hre x) (hre y) h4
        exact mul_left_cancel₀ hσ0 h5)
      ((lineArc_continuousOn hf).mono hsub) ((lineArc_injOn hf).mono hsub) h1 (by
        show φ (v * cayley (((σ * 0 : ℝ) : ℂ) + a)) = _
        rw [mul_zero, Complex.ofReal_zero, zero_add, hφ0, h2])
    have hτI : ∀ x > 0, τ x ∈ Icc (0 : ℝ) 1 := fun x hx =>
      hsub (Ioo_subset_Icc_self (a3 ▸ mem_image_of_mem τ (show x ∈ Ioi 0 from hx)))
    refine ⟨fun x => θ (τ x), (K.mem_Icc hp).1, K.mono hp hq hpq, (K.mem_Icc hq).2, K.cont.comp_continuousOn a1,
      fun x hx y hy hxy => K.mono (hτI x hx) (hτI y hy) (a2 hx hy hxy), ?_, fun x hx => ?_⟩
    · rw [← K.image_Ioo hp hq hpq, ← a3, image_image]
    · rw [K.run _ (hτI x hx), ← h3 _ (hτI x hx), a4 x hx]; rfl
  obtain ⟨ur, hur⟩ := hbank 1 (by norm_num) L hL C.s0I C.s1I C.slt (by rw [← hb1]; simp only [one_mul]) rfl fun _ _ => rfl
  obtain ⟨ul, hul⟩ := hbank (-1) (by norm_num) _ hg C.t0I C.t1I C.tlt (by
    rw [← hb2]
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨-1 * x, by have : (0 : ℝ) < x := hx; show -1 * x < 0; linarith, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, by have : x < 0 := hx; show 0 < -x; linarith, by simp⟩) C.opening fun s hs => proj_deck hs
  have hends : F (pt 0) = proj (lineArc L s₀) ∧ F pole = proj (lineArc L s₁) := by
    refine ⟨?_, ?_⟩
    · show proj (φ (v * QuantumZipper.CA.cayley ((0 : ℂ) + (a : ℂ)))) = _; rw [zero_add, hφ0]
    · show proj (φ v) = _; rw [hφ1]
  have hunif : IsUniformization F half (cellDom L s₀ s₁ t₀ t₁) := by
    refine ⟨N1_2.isRegion_half, hregU, ⟨?_, ?_, ?_⟩, hFc.mono subset_closure, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hFin hz]
      have h1 := hφ.mem (moeb_ball hv a hz)
      exact ⟨_, ⟨_, by rw [mem_preimage, pk_unpk (hD h1)]; exact h1, rfl⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
      rw [hFin hz, hFin hw] at he
      have h1 := hφ.mem (moeb_ball hv a hz)
      have h2 := hφ.mem (moeb_ball hv a hw)
      have hgap : ∀ {x : ℂ}, x ∈ jordanIn J → unpk x ∈ Gap L (deck 1 ∘ L) := fun {x} hx => by
        obtain ⟨y, hy, rfl⟩ := C.inside_gap hL hg hB hx
        rwa [unpk_pk]
      have h3 := (bijOn_gap hL hB).injOn (hgap h1) (hgap h2) (OnePoint.coe_injective he)
      have h4 := hφ.log_inj hD (moeb_ball hv a hz) (moeb_ball hv a hw) h3
      exact congrArg pt (moeb_inj hv (le_of_lt hz) (le_of_lt hw) h4)
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨w, hw, he⟩ : pk y ∈ φ '' ball 0 1 := hφ.ball_eq.symm ▸ hy
      obtain ⟨z, hz, rfl⟩ := moeb_surj hv a hw
      exact ⟨pt z, ⟨z, hz, rfl⟩, by rw [hFin hz, he, unpk_pk]⟩
    · intro z hz _
      have hz' : 0 < z.im := S13C0.pt_mem.1 hz
      have hop : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
      have h1 : DifferentiableAt ℂ (fun z : ℂ => v * cayley (z + a)) z :=
        ((QuantumZipper.CA.differentiableAt_cayley (add_ne (a := a) hz'.le)).comp z
          (f := fun w : ℂ => w + a) (differentiableAt_id.add_const (a : ℂ))).const_mul v
      have h2 : DifferentiableAt ℂ (unpk ∘ φ) (v * cayley (z + a)) :=
        (hφ.diff _ (moeb_ball hv a hz')).differentiableAt (isOpen_ball.mem_nhds (moeb_ball hv a hz'))
      refine ((h2.comp z (f := fun w : ℂ => v * cayley (w + a)) h1).cexp).congr_of_eventuallyEq ?_
      filter_upwards [hop.mem_nhds hz'] with w hw
      exact congrArg value (hFin hw)
  let p : Piece := ⟨cellDom L s₀ s₁ t₀ t₁, F, fun s => match s with | .left => θ t₀ | .right => θ s₀,
    fun s => match s with | .left => θ t₁ | .right => θ s₁, fun s => match s with | .left => ul | .right => ur⟩
  refine ⟨p, ⟨hcomp, fun s => ⟨⟨⟨hunif, hFc⟩, ?_, ?_⟩, ?_⟩⟩, rfl, rfl, rfl, rfl, rfl⟩
  · cases s
    · show F (pt 0) = c.run (θ t₀); rw [K.run _ C.t0I, hends.1, C.opening, proj_deck C.t0I]
    · show F (pt 0) = c.run (θ s₀); rw [K.run _ C.s0I, hends.1]
  · cases s
    · show F pole = c.run (θ t₁); rw [K.run _ C.t1I, hends.2, C.closing, proj_deck C.t1I]
    · show F pole = c.run (θ s₁); rw [K.run _ C.s1I, hends.2]
  · cases s
    · exact hul
    · exact hur

end Clocked

end MoT.S16C4
