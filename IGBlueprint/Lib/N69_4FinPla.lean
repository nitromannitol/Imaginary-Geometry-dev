import IGBlueprint.Lib.N69_1FinNer
import IGBlueprint.Lib.N40_4FinOrd
import IGBlueprint.Lib.N42_4FinTop
import IGBlueprint.Lib.N57_2FinLcr
import IGBlueprint.Lib.N36_2FinReaPl

/-!
# Node 69.4: two rays of the half-plane from an interior point, up to the exit from a window, are rays of the plane

`Sht a c`: two ordered lines of the logarithmic plane, the second below the next sheet of the first, without common arcs. `sheets_ae`: the lines of two rays of
the plane. `pair_ae`: for each of countably many compact connected sets `Q n` of the half-plane around `z` the two rays of the half-plane with the
angles `side.θ` start as the images `z + exp` of two such lines, up to a point outside `Q n`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd nf plaw pos Nice ray)
open IGBlueprint.Lib.N36_2Fin (stp ae_codeO codeO_congr exit_trk)
open IGBlueprint.Lib.N43_1Fin (codeO Pair ratW ratW_basis RatIx Trk)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N64_3Fin (Good)
open IGBlueprint.Lib.N29_1 (ProperLine downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N40_3Fin (wl)

/-- **Two sheets.** -/
structure Sht (a c : Passage) : Prop where
  la : ProperLine a.pos
  lc : ProperLine c.pos
  h1 : Below a.pos c.pos
  h2 : Below c.pos (deck 1 ∘ a.pos)
  fra : ∀ x₁ x₂ : ℝ, x₁ < x₂ → ∃ x ∈ Ioo x₁ x₂, a.pos x ∉ range c.pos ∧ a.pos x ∉ range (deck (-1) ∘ c.pos)
  frc : ∀ x₁ x₂ : ℝ, x₁ < x₂ → ∃ x ∈ Ioo x₁ x₂, c.pos x ∉ range a.pos ∧ c.pos x ∉ range (deck 1 ∘ a.pos)

/-- The line of a bank. -/
def sl (a c : Passage) : Side → ℝ → ℂ
  | .right => a.pos
  | .left => c.pos

/-- The lines of the rays of the plane field with the two angles. -/
def shA (p : Seed) (h : PlaneField) (s : Side) : Passage := sheets p s.θ (originRay p s.θ h).sequence 0

variable {k K : ℝ}

theorem seed_sector (hK : narrow K) : (sd (dual K)).sector K := by
  have hk : flowing (dual K) := N19_1Cor.dual_flow hK.1
  refine ⟨hK.1, rfl, N28_4Fin.good hk, ?_⟩
  have h1 : (sd (dual K)).r = period (dual K) := N29_11Fin.sd_r hk
  have h2 : 0 < (sd (dual K)).r := N21_2.seed_r_pos (N28_4Fin.good hk)
  show period (dual K) / 2 ≤ _
  linarith

/-- **The lines of the two rays of the plane.** -/
theorem sheets_ae (hK : narrow K) : ∀ᵐ x ∂wpField (sd (dual K)).r, Sht (shA (sd (dual K)) x.rep .right) (shA (sd (dual K)) x.rep .left) := by
  set p := sd (dual K) with hp'
  have hp : p.sector K := seed_sector hK
  have hg := hp.2.2.1
  have hq := N40_2Rep.sector_q_lt hp
  have hrσ : p.r / p.σ = 2 * π := by
    rw [div_eq_iff (N40_3Fin.sigma_facts hp).1.ne']; exact N29_11Fin.sd_r (N19_1Cor.dual_flow hK.1)
  have hπ := Real.pi_pos
  have hθ1 : Side.right.θ = -π/2 := by simp [Side.θ, Side.sign]
  have hθ2 : Side.left.θ = π/2 := by simp [Side.θ, Side.sign]
  have i1 : Side.left.θ - Side.right.θ ∈ Ioo 0 (p.r / p.σ) := by rw [hrσ, hθ1, hθ2]; constructor <;> linarith
  have i2 : (Side.right.θ + p.r / p.σ) - Side.left.θ ∈ Ioo 0 (p.r / p.σ) := by rw [hrσ, hθ1, hθ2]; constructor <;> linarith
  have hσ := (N40_3Fin.sigma_facts hp).1
  filter_upwards [N40_3Fin.ae_order hg hq i1, N40_3Fin.ae_order hg hq i2, N40_4Fin.wall_off hg hq i1, N40_4Fin.wall_off hg hq i2,
    N40_4Fin.ae_origin_line hp Side.right.θ, N40_4Fin.ae_fine_origin hp Side.left.θ, N40_4Fin.ae_fine_origin hp (Side.right.θ + p.r / p.σ)]
    with h a1 a2 a3 a4 a5 a6 a7
  have e2 : wl p (Side.right.θ + p.r / p.σ) h.rep = deck 1 ∘ wl p Side.right.θ h.rep := by
    rw [N40_4Fin.wl_eq a7, N40_4Fin.wl_eq a5.1, N40_4Fin.originRay_add hσ, (a5.2 1).1]
    funext t
    rw [N29_1.tipLog_addIndex]; simp [deck]
  have l1 : ProperLine (wl p Side.right.θ h.rep) := N40_4Fin.wl_eq a5.1 ▸ a5.1.line
  have l2 : ProperLine (wl p Side.left.θ h.rep) := N40_4Fin.wl_eq a6 ▸ a6.line
  have l3 : ProperLine (deck 1 ∘ wl p Side.right.θ h.rep) := e2 ▸ (N40_4Fin.wl_eq a7 ▸ a7.line)
  rw [e2] at a2 a4
  have hdd : ∀ z, deck 1 (deck (-1) z) = z := fun z => by simp only [deck]; push_cast; ring
  have l4 : ProperLine (deck (-1) ∘ wl p Side.left.θ h.rep) := N29_2.properLine_deck l2 (-1)
  refine ⟨l1, l2, N40_4Fin.below_of_downSet l1 l2 a1, N40_4Fin.below_of_downSet l2 l3 a2, fun x₁ x₂ hx => ?_, fun x₁ x₂ hx => ?_⟩
  · have h0 : ∀ u v : ℝ, u < v → ¬ wl p Side.right.θ h.rep '' Icc u v ⊆ range (deck (-1) ∘ wl p Side.left.θ h.rep) := fun u v huv hc => by
      refine a4.2 u v huv ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨r, hr⟩ := hc ⟨t, ht, rfl⟩
      exact ⟨r, by rw [Function.comp_apply, ← hr, Function.comp_apply, hdd]⟩
    obtain ⟨s, hs, h1, h2⟩ := N42_4Fin.off_rat l2 l4 l1.cont (fun u v huv => ⟨a3.1 u v huv, h0 u v huv⟩) hx
    exact ⟨s, hs, h1, h2⟩
  · obtain ⟨s, hs, h1, h2⟩ := N42_4Fin.off_rat l1 l3 l2.cont (fun u v huv => ⟨a3.2 u v huv, a4.1 u v huv⟩) hx
    exact ⟨s, hs, h1, h2⟩

/-- **A ray of the half-plane starts as the image of a line**, up to a point outside `Q`. -/
def Starts2 (k : ℝ) (b : Steps) (z : ℂ) (h : HField) (Q : Set ℂ) (a c : Passage) : Prop := ∀ s : Side, ∃ E : ℝ,
  ∃ x : Trk (fun r => z + Complex.exp (sl a c s r)) z E, (∀ r < E, z + Complex.exp (sl a c s r) ∈ H) ∧ z + Complex.exp (sl a c s E) ∉ Q ∧
    x.crv.Prefix (halfPath k s.θ b z h)

/-- **Both rays from an interior point.** -/
theorem pair_ae (hK : narrow K) {b : Steps} (hb : b.valid) {z : ℂ} (hz : z ∈ H) {ι : Type} [Countable ι] {Q : ι → Set ℂ} (hQ : ∀ i, IsCompact (Q i))
    (hQc : ∀ i, IsConnected (Q i)) (hQz : ∀ i, z ∈ Q i) (hQH : ∀ i, Q i ⊆ H) :
    ∀ᵐ h ∂b.law, ∀ i, ∃ a c, Sht a c ∧ Starts2 (dual K) b z h (Q i) a c := by
  have hk : flowing (dual K) := N19_1Cor.dual_flow hK.1
  have hp := seed_sector hK
  have hg := N28_4Fin.good hk
  set p := sd (dual K) with hp'
  have hr : 0 < p.r := N21_2.seed_r_pos hg
  have hF := N40_2Rep.planeVersion_spec hg hk.2
  set F := planeVersion p with hFd
  refine ae_all_iff.2 fun i => ?_
  have hw := ratW_basis (points hWin)
  obtain ⟨l, l1, l2⟩ := hw.ex (Q i) (points hWin) (hQ i) (hQc i) hWin.isOpen (hQH i) subset_rfl
  have hzl : z ∈ points (ratW (points hWin) l).1 := l1 (hQz i)
  set W := ratW (points hWin) l with hW
  have hpr : Pair (points hWin) W := hw.pair l
  have h1 : ∀ᵐ y ∂plaw p, Sht (shA p (nf p.r z 0 y).rep .right) (shA p (nf p.r z 0 y).rep .left) ∧
      ∀ s : Side, N29_7Fin.Fine (originRay p s.θ (nf p.r z 0 y).rep) := by
    have h2 := (sheets_ae hK).and ((N40_4Fin.ae_fine_origin hp Side.right.θ).and (N40_4Fin.ae_fine_origin hp Side.left.θ))
    rw [← N28_4Fin.law_nf hg z 0] at h2
    filter_upwards [ae_of_ae_map (N28_4Fin.measurable_nf _ _ _).aemeasurable h2] with y hy
    exact ⟨hy.1, fun s => by cases s; exacts [hy.2.2, hy.2.1]⟩
  have h2 : ∀ᵐ y ∂plaw p, ∀ s : Side, codeO p z (s.θ * p.σ) W.1 W.2 (restrictField W.2 y) = stp (ray F s.θ z y) W.1 z ∧ Nice (ray F s.θ z y) :=
    ae_all_iff.2 fun s => (ae_codeO hk hF (hpr.mono (subset_univ _)) hzl).and (N28_4Fin.ae_ray hk hF s.θ z)
  have h3 := N53_1Fin.to_half' hk (m := b.mean) (N25_6Fin.mean_spec hb).1 (V := W.2) (hpr.inside subset_rfl) ⟨z, subset_closure.trans hpr.ins.2 hzl⟩
    (Q := fun f => ∃ y : PlaneField, ((Sht (shA p (nf p.r z 0 y).rep .right) (shA p (nf p.r z 0 y).rep .left) ∧
      ∀ s : Side, N29_7Fin.Fine (originRay p s.θ (nf p.r z 0 y).rep)) ∧ ∀ s : Side, codeO p z (s.θ * p.σ) W.1 W.2 (restrictField W.2 y) =
      stp (ray F s.θ z y) W.1 z ∧ Nice (ray F s.θ z y)) ∧ fieldCongr p.r f (restrictField W.2 y)) (fun f f' H => ⟨fun ⟨y, h1, h2⟩ =>
        ⟨y, h1, N29_12Fin.fc_trans (N29_12Fin.fc_symm H) h2⟩, fun ⟨y, h1, h2⟩ => ⟨y, h1, N29_12Fin.fc_trans H h2⟩⟩) (by
      filter_upwards [h1, h2] with y a1 a2
      exact ⟨y, ⟨a1, a2⟩, 0, by simp [N25_2Pin.shift_zero]⟩)
  have h4 : ∀ᵐ h ∂b.law, ∀ s : Side, Good (dual K) s.θ b z h := ae_all_iff.2 fun s => N64_3Fin.ae_good hk hb hz
  filter_upwards [show ∀ᵐ h ∂b.law, _ from h3, h4] with h ⟨y, ⟨⟨a1, a1'⟩, a2⟩, a3⟩ a4
  refine ⟨_, _, a1, fun s => ?_⟩
  obtain ⟨T, hT, -, -, x, e1⟩ := (a4 s).1.2 l hzl
  obtain ⟨T', b1, b2, x', e2⟩ := exit_trk (a2 s).2 hzl hpr.ins.1
  have H2 : x'.crv = x.crv := (e1.symm.trans (((codeO_congr a3).trans (a2 s).1).trans e2)).symm
  -- the line
  have e3 : ray F s.θ z y = planeVersion p (reduceField p.r (shift (nf p.r z 0 y).rep (s.θ * p.σ))) := by
    rw [N69_1Fin.nf_shift hr, zero_add]; rfl
  have e4 : ∀ r, z + Complex.exp (sl (shA p (nf p.r z 0 y).rep .right) (shA p (nf p.r z 0 y).rep .left) s r) = pos (ray F s.θ z y) z r := fun r => by
    have e5 : sl (shA p (nf p.r z 0 y).rep .right) (shA p (nf p.r z 0 y).rep .left) s = wl p s.θ (nf p.r z 0 y).rep := by cases s <;> rfl
    rw [e5, N40_4Fin.wl_eq (a1' s), (a1' s).exp, e3, add_comm]; rfl
  have x'' : Trk (fun r => z + Complex.exp (sl (shA p (nf p.r z 0 y).rep .right) (shA p (nf p.r z 0 y).rep .left) s r)) z T' :=
    (funext e4 : (fun r => _) = pos (ray F s.θ z y) z) ▸ x'
  refine ⟨T', x'', fun r hr' => ?_, fun hq => b2 ?_, ?_⟩
  · rw [e4]; exact hpr.sub (subset_closure (subset_closure.trans hpr.ins.2 (b1 r hr')))
  · rw [← e4]; exact l1 hq
  · have e6 : x''.crv = x'.crv := congrArg Curve.ofRaw (x''.raw_congr x' fun r _ => e4 r)
    rw [e6, H2]
    exact N57_2Fin.crv_prefix hk hb hz (a4 s) hT x

end IGBlueprint.Lib.N69_4Fin
