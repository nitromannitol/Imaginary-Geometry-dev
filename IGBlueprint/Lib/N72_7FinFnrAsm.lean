import IGBlueprint.Lib.N72_7FinFnrFld
import IGBlueprint.Lib.N72_7FinFnrWnd
import IGBlueprint.Lib.N72_7FinAbvAsm

/-!
# Node 72.7, `NearStep`: the assembly

`nearStep_of`: `NearStep` from `SpotStep`. A small picture lies over the open disc and is seen once in the disc, since the foot does (`glued`). The argument of the chart is
`arF`: twice the argument of the embedding, the turn `mm` of the lifted chart, and the turn of the small chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl used72)
open IGBlueprint.Lib.N72_4Fin (fut)
open IGBlueprint.Lib.N72_7Fin.Fot (oc NearStep)
open QuantumZipper (H Hbar)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : ConeCollision} {φ : SphereMap} {e : ℂ → ℝ}

/-- The argument of the chart. -/
def arF (W : Angle) (t : ℝ≥0) (ζ : ℂ → ℂ) (e : ℂ → ℝ) (y : ℂ) : ℝ := 2 * (Fm W t (ζ y)).arg + mm W t (ζ y) + e y

theorem foot_disc (hd : Cur p S x d) : coneProjection (d.embed (realPt d.foot)) ∈ disc := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hd.glu; exact h

/-- A small set of turns lies over the disc and is seen once. -/
theorem small_nhd (hg : Good p x.1) (hd : Cur p S x d) : ∃ N ∈ 𝓝 (realPt d.foot),
    (∀ z ∈ N, z ∈ closure half → coneProjection (d.embed z) ∈ disc) ∧ (∀ z ∈ N, z ≠ pole) ∧ InjOn IGBlueprint.ConeCollision.raw N := by
  have hEc : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h.2
  have h1 := foot_disc hd
  have h0 : d.embed (realPt d.foot) ≠ pt 0 := fun h => by
    have h2 := N72_6Fin.emb_inj hg hd.rcd (real_cl d.foot) N17_2Chart.pole_mem (h.trans (by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1.symm))
    exact OnePoint.coe_ne_infty _ h2
  have h2 : ContinuousWithinAt (fun z => coneProjection (d.embed z)) (closure half) (realPt d.foot) :=
    (cone_cont.continuousAt (isOpen_ne.mem_nhds h0)).comp_continuousWithinAt (hEc _ (real_cl _))
  obtain ⟨N₁, hN₁, h3⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h2 (disc_op.mem_nhds h1))
  have h4 : pt '' ball (d.foot : ℂ) (1 / 2) ∈ 𝓝 (realPt d.foot) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨_, mem_ball_self (by norm_num), rfl⟩
  refine ⟨N₁ ∩ pt '' ball (d.foot : ℂ) (1 / 2), inter_mem hN₁ h4, fun z hz hc => h3 ⟨hz.1, hc⟩, ?_, ?_⟩
  · rintro _ ⟨-, z, -, rfl⟩; exact OnePoint.coe_ne_infty _
  · rintro _ ⟨-, z, hz, rfl⟩ _ ⟨-, w, hw, rfl⟩ h
    rw [N72_3Fin.raw_pt, N72_3Fin.raw_pt] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h)
    have h5 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h6 : z = w + n := by
      refine mul_left_cancel₀ h5 ?_
      unfold fullTurn at hn; push_cast at hn; linear_combination hn
    have h7 : ‖z - w‖ < 1 := by
      have := dist_triangle_right z w (d.foot : ℂ)
      rw [mem_ball] at hz hw
      rw [← dist_eq_norm]; linarith
    rw [h6, add_sub_cancel_left, Complex.norm_intCast] at h7
    have h8 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
    rw [h6, h8, Int.cast_zero, add_zero]

/-- The argument of the lifted chart. -/
theorem fm_turn {W : Angle} {t : ℝ≥0} (g : N23_1Fin.AllGen W) {z : ℂ} (hz : z ∈ H) (h0 : N72_3Fin.Lap.em W t z ≠ 0) :
    DifferentiableAt ℂ (Fm W t) z ∧ ArgOf (2 * (Fm W t z).arg + mm W t z) (deriv (Fm W t) z) := by
  have h1 := ((N72_3Fin.Lap.em_diff (T := t) g).differentiableAt (N59_2Fin.isOpen_uh.mem_nhds hz)).hasDerivAt
  have h2 : HasDerivAt (Fm W t) (Fm W t z * Fm W t z * deriv (N72_3Fin.Lap.em W t) z) z := by
    refine (h1.inv h0).neg.congr_deriv ?_
    unfold Fm; field_simp
  refine ⟨h2.differentiableAt, ?_⟩
  rw [h2.deriv, two_mul]
  exact amul (amul (aarg (fm_ne h0)) (aarg (fm_ne h0))) (mm_arg g hz)

/-- **From the small picture to the picture at the foot.** -/
theorem near_of (hp : Fit p) (hg : Good p x.1) (hs : shape p x (banks p x)) (hd : Cur p S x d) {g : HField} {V : Window} {O : Region} {q v₀ v₁ σ₀ σ₁ : ℝ} {N : Set Sph}
    (n1 : ∀ z ∈ N, z ∈ closure half → coneProjection (d.embed z) ∈ disc) (n2 : ∀ z ∈ N, z ≠ pole) (n3 : InjOn IGBlueprint.ConeCollision.raw N)
    (h : Spot p (x.1.W (T p x.1)) d g φ e V O q v₀ v₁ σ₀ σ₁) (hN : φ '' closure half ⊆ N) :
    Fot.Near p x d g φ (arF x.1.W (T p x.1) (localCoord (φ ∘ exchange)) e) V O q v₀ v₁ σ₀ σ₁ := by
  have G := hg.sound.gen
  have hcl : ∀ z ∈ closure half, φ z ∈ closure half := fun z hz => closure_mono h.sub (h.ext.2.image_closure ⟨z, hz, rfl⟩)
  have hφ : ∀ z ∈ closure half, coneProjection (d.embed (φ z)) ∈ disc := fun z hz => n1 _ (hN ⟨z, hz, rfl⟩) (hcl z hz)
  have hEi := N72_6Fin.emb_inj hg hd.rcd
  have hEp : d.embed pole = pt 0 := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1
  have hK : 0 < p.K := by linarith [hp.1.1]
  set ζ := localCoord (φ ∘ exchange) with hζ
  set W := x.1.W with hW
  set t := T p x.1 with ht
  have hraw : InjOn IGBlueprint.ConeCollision.raw (φ '' half) := n3.mono ((image_mono subset_closure).trans hN)
  have z1 : ∀ y ∈ H, φ (exchange (pt y)) = pt (ζ y) ∧ ζ y ∈ H := fun y hy => zeta_up h.sub hy
  have z2 := zeta_diff h.ext h.sub
  have z3 : ∀ y ∈ H, N72_3Fin.Lap.em W t (ζ y) ≠ 0 := fun y hy => em_nz_of hg hd.rcd (le_of_lt (z1 y hy).2) fun h1 => by
    have h2 := hφ _ (ex_cl (le_of_lt hy))
    rw [(z1 y hy).1, h1, cone_pole] at h2; exact one_disc h2
  have hG : ∀ y ∈ H, localCoord (oc d φ) y = Fm W t (ζ y) := fun y hy => by
    show value (d.embed (φ (exchange (pt y)))) = _
    rw [(z1 y hy).1]; exact emb_val hg hd.rcd (le_of_lt (z1 y hy).2)
  have hF : ∀ y ∈ H, localCoord (coneProjection ∘ oc d φ) y = radialInv W t (om W t (ζ y)) := fun y hy => by
    show value (coneProjection (d.embed (φ (exchange (pt y))))) = _
    rw [(z1 y hy).1, emb_pt hg hd.rcd (le_of_lt (z1 y hy).2), N72_3Fin.Lap.cone_dn, N72_3Fin.Lap.em_exp G (le_of_lt (z1 y hy).2)]; rfl
  have hio : InjOn (fun y => om W t (ζ y)) H := fun y hy y' hy' h1 => by
    have h2 : IGBlueprint.ConeCollision.raw (pt (ζ y)) = IGBlueprint.ConeCollision.raw (pt (ζ y')) := by
      rw [N72_3Fin.raw_pt, N72_3Fin.raw_pt]
      have h3 := mul_left_cancel₀ (show cis (W t) ≠ 0 from Complex.exp_ne_zero _) h1
      unfold fullTurn; push_cast; exact congrArg _ h3
    have hm : ∀ y ∈ H, pt (ζ y) ∈ φ '' half := fun y hy => by
      rw [← (z1 y hy).1]; exact ⟨_, by rw [(ex_up hy).1]; exact ⟨_, (ex_up hy).2, rfl⟩, rfl⟩
    have h4 := hraw (hm y hy) (hm y' hy') h2
    rw [← (z1 y hy).1, ← (z1 y' hy').1] at h4
    exact zeta_inj h.inj (le_of_lt hy) (le_of_lt hy') h4
  have harg : Lift H (localCoord (oc d φ)) (arF W t ζ e) := by
    refine ⟨?_, fun y hy => ?_⟩
    · exact ((continuousOn_const.mul ((fm_arg_cont (T := t) G).comp z2.continuousOn fun y hy => ⟨le_of_lt (z1 y hy).2, z3 y hy⟩)).add
        ((mm_cont G).comp z2.continuousOn fun y hy => (z1 y hy).2)).add h.turn.1
    · obtain ⟨k1, k2⟩ := fm_turn (t := t) G (z1 y hy).2 (z3 y hy)
      have k3 := z2.differentiableAt (N59_2Fin.isOpen_uh.mem_nhds hy)
      have k4 : deriv (localCoord (oc d φ)) y = deriv (Fm W t) (ζ y) * deriv ζ y := by
        rw [Filter.EventuallyEq.deriv_eq (f := Fm W t ∘ ζ) (by filter_upwards [N59_2Fin.isOpen_uh.mem_nhds hy] with w hw using hG w hw)]
        exact deriv_comp y k1 k3
      rw [k4]; exact amul k2 (h.turn.2 y hy)
  have hc : d.cut = t := (N72_5Fin.rec_cut hd.rcd).1
  have hfld : d.field = x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) t x.2 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1
    rw [h1, hc]
  refine ⟨h.ext, h.inj, h.sub, hraw, fun z hz => ?_, h.foot, h.line, h.extr, h.mem, h.path, h.alone, harg, h.opn, h.win, h.here, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have h1 := hφ z hz
    rw [← hu] at h1
    by_cases h0 : u = 0
    · refine n2 _ (hN ⟨z, hz, rfl⟩) (hEi (hcl z hz) N17_2Chart.pole_mem ?_)
      rw [← hu, h0, hEp]; show pt ((0 : ℝ) : ℂ) = _; rw [Complex.ofReal_zero]
    · exact cone_real h0 h1
  · rw [h.field, hfld]
    exact congrArg _ (pass_eq hK (T := t) G z2 hio (fun y hy => (z1 y hy).2) h.turn.1 hG hF (a := arF W t ζ e) fun y _ => rfl).symm
  · exact wind_of hg hs hd h.ext h.inj h.sub h.extr.neg h.foot h.line h.turn h.flat fun z _ => rfl

/-- **`NearStep` from its random part.** -/
theorem nearStep_of (h : SpotStep) : NearStep := by
  intro p hp 𝒢 h𝒢 S _
  filter_upwards [h p hp 𝒢 h𝒢, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good used72 hp)] with x h1 h2 hf hs d hd
  have hg := h2 hf
  obtain ⟨N, hN, n1, n2, n3⟩ := small_nhd hg hd
  obtain ⟨g, hg𝒢, φ, e, V, O, q, v₀, v₁, σ₀, σ₁, h3, h4⟩ := h1 hf d (N72_4Fin.fut_of_record hd.rcd hd.root rfl rfl rfl) N hN
  exact ⟨g, hg𝒢, φ, _, V, O, q, v₀, v₁, σ₀, σ₁, near_of hp hg hs hd n1 n2 n3 h3 h4⟩

end IGBlueprint.Lib.N72_7Fin.Fnr
