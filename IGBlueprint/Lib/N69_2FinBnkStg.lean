import IGBlueprint.Lib.N69_2FinBnkTrk
import IGBlueprint.Lib.N65_4FinC1

/-!
# Node 69.2, `BankStep`: the walks at a real point

`stage_or`: at an inner time at which a walk (`Wlk`) is at a real point `y` off the changes of the data, there is a flow stage `StageAt`, or the walk goes on along the line:
the readings after `y` are at most `-2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (turnW ready_iff turnW_marks)
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N65_4Fin (StageAt Hull stage_at)

variable {k : ℝ} {C : Set Sample} {b : Steps} {s σ : Side} {r : ℝ} {c : Outward} {g ω : HField} {S A : Curve} {N : ℕ} {y t : ℝ}

/-- There is a flow stage of the angle of the side `s` near the time `t`, at which `Y` is the real point `y` of the side `σ`. -/
def Stage0 (E : Set (Word × (Stage × HField))) (k : ℝ) (s σ : Side) (g : HField) (Y : Curve) (t y : ℝ) : Prop :=
  ∃ (w : Word) (X : Stage) (G : HField) (f : ℂ → ℂ) (θ : ℂ → ℝ) (v r ε : ℝ) (κ : ℝ → ℝ), StageAt E k s.θ g Y σ t y w X G f θ v r ε κ

theorem const_near (hbv : b.valid) (hy : y ∉ b.changes) : ∀ᶠ x in 𝓝 y, b.reading k s.θ σ x = b.reading k s.θ σ y := by
  filter_upwards [hbv y hy] with x hx
  unfold Steps.reading; rw [hx]

theorem near_iff (hbv : b.valid) (hy : y ∉ b.changes) {P : ℝ → Prop} (h : Near b k s.θ σ y P) : P (b.reading k s.θ σ y) := by
  have h1 : (𝓝[{x | 0 < σ.sign * (x - y)}] y).NeBot := by
    cases σ
    · have : {x : ℝ | 0 < Side.left.sign * (x - y)} = Iio y := by ext x; simp only [Side.sign, mem_ofPred_eq, mem_Iio]; constructor <;> intro h <;> linarith
      rw [this]; infer_instance
    · have : {x : ℝ | 0 < Side.right.sign * (x - y)} = Ioi y := by ext x; simp only [Side.sign, mem_ofPred_eq, mem_Ioi]; constructor <;> intro h <;> linarith
      rw [this]; infer_instance
  obtain ⟨x, h2, h3⟩ := (h.and ((const_near (k := k) (s := s) (σ := σ) hbv hy).filter_mono nhdsWithin_le_nhds)).exists
  rwa [h3] at h2

/-- **A real point of a walk.** -/
theorem stage_or {E : Set (Word × (Stage × HField))} (h : Wlk k C b s r c g ω S A N)
    (hE : ∀ n, (runOf k [ev s] c n).state.done = false → (runOf k [ev s] c n).state.runs k s.θ →
      ((runOf k [ev s] c n).state.turn k s.θ, ((runOf k [ev s] c n).state.strand k s.θ, shift (runOf k [ev s] c n).state.h (s.θ * chi k))) ∈ E)
    (hbv : b.valid) (ht : t ∈ Ioo (0 : ℝ) 1) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) (hyc : y ∉ b.changes) :
    Stage0 E k s σ ω A t y ∨ b.reading k s.θ σ y ≤ -2 := by
  obtain ⟨n, hn, T, T', h0, h1, htI, hAt, hd, hS⟩ := h.ico N le_rfl 1 zero_le_one le_rfl h.at_end t ⟨ht.1.le, ht.2⟩
  rcases hS with ⟨hr, f₀, θ₀, q₀, κ, hq, hF₀, hm⟩ | ⟨-, f, θ, q, ξ, -, hL⟩
  swap
  · exact Or.inr (near_iff hbv hyc (hL.go htI hy hσ).1)
  rcases htI.1.lt_or_eq with e | e
  · left
    obtain ⟨f, θ, q, hq', hpos, hfld⟩ := h.pos hd hAt
    have hF : Flow k C b (ev s) r g S A T T' (c.state.chart ∘ (runOf k [ev s] c n).state.chart) q (runOf k [ev s] c n).state.w
        (runOf k [ev s] c n).state.last f θ ((runOf k [ev s] c n).state.strand k s.θ) κ :=
      ⟨h.hk, hpos, hF₀.ok, by rw [hfld]; exact h.test n hd hr, hF₀.clk, h.simple⟩
    have htc : t ∈ Ioc T T' := ⟨e, htI.2.le⟩
    obtain ⟨x, hx, h2, h3, h4⟩ := hF.hit htc ht.2 hy hσ
    have hreg := hF.test.reg
    have hinj := inj_path h.hk hF.pos hF.ok
    have hgeo := hF.pos.fit.geo
    have hFc : ContinuousOn (translate (r : ℂ) ∘ (c.state.chart ∘ (runOf k [ev s] c n).state.chart)) (closure half) :=
      (N5_2.continuous_translate _).comp_continuousOn hgeo.cont
    obtain ⟨χ, hχ⟩ := Trk.of_map (reg_simple hreg hF.test.life) (hFc.mono (N4_1.trace_path_subset hreg.gen)) hinj
    rw [hm] at hχ
    obtain ⟨χ', hχ'⟩ := Trk.of_part h.simple ⟨h0, (htI.1.trans ht.2.le)⟩ ⟨h0.trans (e.le.trans htI.2.le), h1⟩ (e.trans htI.2)
    have hid : Trk id A T T' A T T' id := ⟨hχ'.lt, hχ'.hu, hχ'.hv, hχ'.hu, hχ'.hv, continuousOn_id, strictMonoOn_id, rfl, rfl, fun _ _ => rfl⟩
    obtain ⟨ζ, hζ⟩ := N65_4Fin.trk_div (J := id) hid hχ' fun s _ => rfl
    have hψ : Trk (translate (r : ℂ) ∘ (c.state.chart ∘ (runOf k [ev s] c n).state.chart)) ((runOf k [ev s] c n).state.strand k s.θ).path 0 1 A T T' (ζ ∘ χ) :=
      hχ.comp hζ
    have hfy : f (x : ℂ) = (y : ℂ) := by
      refine OnePoint.coe_injective ((hF.pos.eq _ (real_mem x)).trans ?_)
      show translate (r : ℂ) ((c.state.chart ∘ (runOf k [ev s] c n).state.chart) (realPt x)) = _
      rw [h3, translate_real, sub_add_cancel]; rfl
    have hvm : x ∉ (turnW k (runOf k [ev s] c n).state.w ((ev s).θ - (runOf k [ev s] c n).state.last)).marks := fun hx' => by
      rw [turnW_marks] at hx'
      have h5 := hF.pos.marks hx' (N7_2Fin.ray_ne hx) (fun h6 => h4 ((hF.pos.mem_iff (real_mem x)).1 h6))
      rw [hfy, Complex.ofReal_re] at h5
      exact hyc h5
    obtain ⟨r₁, ε, κ', hst⟩ := stage_at (E := E) (k := k) (φ := s.θ) (g := ω) (by rw [← h.shft, hfld]; exact hE n hd hr) hpos.plate
      (by rw [← h.shft]; exact hF.test) (Hull.of_geo hgeo) hpos.eq hinj h3 (h3 ▸ h4) hx hvm hψ ⟨e, htI.2⟩ hy
    exact ⟨_, _, _, _, _, _, _, _, _, hst⟩
  · right
    subst e
    obtain ⟨m, rfl, hd', hr', T₀, hT₀, f', θ', q', ξ, hL⟩ := h.before hn.le ht.1 ht.2.le hAt hr
    have hc : Tendsto (fun u => (value (A.run u)).re) (𝓝[<] T) (𝓝 y) := (re_cont A hy).mono_left nhdsWithin_le_nhds
    have hbn : ∀ᶠ x in 𝓝 y, x ∉ b.changes ∧ b.reading k s.θ σ x = b.reading k s.θ σ y ∧ 0 < σ.sign * (x - r) :=
      (show ∀ᶠ x in 𝓝 y, x ∉ b.changes from b.changes.finite_toSet.isClosed.isOpen_compl.mem_nhds hyc).and ((const_near hbv hyc).and
        ((isOpen_lt continuous_const (by fun_prop : Continuous fun x : ℝ => σ.sign * (x - r))).mem_nhds hσ))
    obtain ⟨u, ⟨h2, h3, h4⟩, h5⟩ := ((hc.eventually hbn).and (Ioo_mem_nhdsLT hT₀)).exists
    obtain ⟨x, h6, -⟩ := hL.real ⟨h5.1, h5.2.le⟩ (h5.2.trans ht.2)
    rw [show (value (A.run u)).re = x from realAt_of h6] at h2 h3 h4
    rw [← h3]
    exact near_iff hbv h2 (hL.go ⟨h5.1.le, h5.2⟩ h6 h4).1

end IGBlueprint.Lib.N69_2Fin
