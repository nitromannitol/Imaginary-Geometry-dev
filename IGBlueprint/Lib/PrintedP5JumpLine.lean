import IGBlueprint.Lib.PrintedP5Jump
import IGBlueprint.Lib.PrintedP5SizePoint

/-!
# IG IV, Theorem 1.7: one integer along the line

`ClearLine` collects what holds for almost every field at the line: the line is a path in `U` with simple arcs, a stopped
ordinary ray covers it at each positive time (`ae_clearLine`), and there are functions with the values of these rays
(`Sample`).

If two such fields have the same line up to the size `S`, then their functions differ at the line, in the limit, by one
multiple `N P` of the period for all times and all rays (`line_jump`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N46_2Fin (Arcy arcy_of_cont size_lt)

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {b : Background} {hk : flowing p.q}
  {hG : PlaneGraph (sd p.q)}

/-- A line `a` of the field `h` in `U` which is covered at each positive time by a stopped ordinary ray. -/
structure ClearLine {U : Window} (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ)
    (w : ℂ) (h : Fld U) (a : OffRay) : Prop where
  arcy : Arcy a
  inU : ∀ t, Complex.exp (a.u t) ∈ points U
  sees : ∀ t > 0, ∃ α, Sees hk hG F φ w h a.u t α

/-- **Almost every field has a clear line.** -/
theorem ae_clearLine (hb : Bgd b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) {u : ℂ} {v : ℝ} (hv : φ * (sd p.q).σ = v) (hu : Complex.exp u ∈ points b.U) :
    ∀ᵐ h ∂b.law, ClearLine hk hG F φ (Complex.exp u) h (offGraph b p u v h) := by
  filter_upwards [ae_short_ray hb hp hk hG hF hv hu, (hb.offGraph hp hk v hu).2] with h h1 h2
  have hc := h2.1
  refine ⟨arcy_of_cont hc, fun t => (hc.1.2.2.1 (mem_range_self t)).1, fun t ht => ?_⟩
  obtain ⟨d, hd, -, hi⟩ := h1.1 t ht
  obtain ⟨i, q, ρ, n, o, g, c, s, r, B, H, hN, -⟩ := h1.2 t ht 1 one_pos _
    (Icc_mem_nhds (show t - d < t by linarith) (show t < t + d by linarith))
  exact ⟨⟨i, q, ρ, n, o⟩, g, c, H.seen hc.1.1 (hi.mono hN)⟩

/-- **One integer along the line.** Two fields with clear lines and the same line up to the size `S`: the functions of the
rays which cover the line at the points of one size differ there in the limit by `N P`, and `N` does not depend on the
size nor on the rays. -/
theorem line_jump {w : ℂ} {U : Window} {h h' : Fld U} {a a' : OffRay} {K K' : Lbl → Set ℂ} {V V' : Lbl → ℂ → ℝ}
    (hS : CommonArc p.q) (s : Sample hk hG F φ w h K V) (s' : Sample hk hG F φ w h' K' V')
    (c : ClearLine hk hG F φ w h a) (c' : ClearLine hk hG F φ w h' a') {S : ℝ} (hS0 : 0 < S)
    (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S) (he : offStopped a S = offStopped a' S) :
    ∃ N : ℤ, ∀ t ∈ Ioo 0 (offTime a S), ∀ α α', Sees hk hG F φ w h a.u t α →
      Sees hk hG F φ w h' a'.u (offTime a' (a.size t)) α' →
        Tendsto (fun z => V α z - V' α' z) (𝓝[(K α)ᶜ] (Complex.exp (a.u t))) (𝓝 (N * (sd p.q).r)) := by
  have hf := follow c.arcy c'.arcy hS0 hs he
  refine jump hS s s' hf (fun t _ => c.inU t) (fun t ht => c.sees t ht.1) fun t ht => c'.sees _ ?_
  have h0 : offTime a' (a.size 0) = 0 := by
    have h := offTime_size c'.arcy (le_refl (0 : ℝ))
    rw [size_start c'.arcy.1] at h
    exact (congrArg (offTime a') (size_start c.arcy.1)).trans h
  have h1 := hf.mono (left_mem_Icc.2 (ht.1.trans ht.2).le) (Ioo_subset_Icc_self ht) ht.1
  exact h0.symm.trans_lt h1

end IGBlueprint.PrintedP5
