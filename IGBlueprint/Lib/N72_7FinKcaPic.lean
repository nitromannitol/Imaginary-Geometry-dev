import IGBlueprint.Lib.N72_7FinKcaFld
import IGBlueprint.Lib.N72_7FinKcaEdg
import IGBlueprint.Lib.N72_7FinFnrAsm

/-!
# Node 72.7, `CarryP`: the picture one turn down

`dph φ` is the picture `φ` near `1 + foot`, moved to the foot. With the same turn `e` it has the argument `arF`, and its passage field is the field of the picture, higher by `π χ`
(`down_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N72_7Fin.Fot (oc)
open IGBlueprint.Lib.N72_7Fin.Fkr (SpotP)
open IGBlueprint.Lib.N72_7Fin.Fnr
open QuantumZipper (H)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : ConeCollision} {g : HField} {φ : SphereMap} {e : ℂ → ℝ} {V : Window} {O : Region} {Q v₀ v₁ σ₀ σ₁ : ℝ}

/-- One turn down. -/
def dph (φ : SphereMap) : SphereMap := translate (-1) ∘ φ

theorem dw_turn : N47_2Fin.Turn (translate (-1 : ℂ)) := by
  have := N47_2Fin.turn_translate (-1); push_cast at this; exact this

theorem dph_pt {y : Sph} {z : ℂ} (h : φ y = pt z) : dph φ y = pt (z - 1) := by
  show translate (-1) (φ y) = _; rw [h, sub_eq_add_neg]; rfl

theorem dph_cht (h : Cht φ) : Cht (dph φ) :=
  ⟨dw_turn.cont.comp_continuousOn h.cont, dw_turn.inj.comp_injOn h.inj, fun y hy => dw_turn.maps (h.up hy),
    (h.diff.sub_const 1).congr fun z hz => by show value (dph φ (pt z)) = _; rw [dph_pt (h.pt_eq hz)]; rfl⟩

/-- **The picture at the foot.** -/
theorem down_of (hp : Fit p) (hc : p.c = crit p.K) (hg : Good p x.1) (hd : Cur p S x d) {N : Set Sph}
    (n1 : ∀ z ∈ N, z ∈ closure half → coneProjection (d.embed z) ∈ disc) (n2 : ∀ z ∈ N, z ≠ pole) (n3 : InjOn IGBlueprint.ConeCollision.raw N)
    (h : SpotP p (x.1.W (T p x.1)) d g φ e V O Q v₀ v₁ σ₀ σ₁) (hN : dph φ '' closure half ⊆ N) :
    Lift H (localCoord (dph φ ∘ exchange)) e ∧ Cht (oc d (dph φ)) ∧ InjOn coneProjection (oc d (dph φ) '' half) ∧
      Lift H (localCoord (oc d (dph φ))) (arF x.1.W (T p x.1) (localCoord (dph φ ∘ exchange)) e) ∧ (∀ z ∈ closure half, d.embed (dph φ z) ∉ range realPt) ∧
        passageField p x (oc d (dph φ)) (arF x.1.W (T p x.1) (localCoord (dph φ ∘ exchange)) e) =
          shift (rootField p (x.1.W (T p x.1)) d.field (localCoord (φ ∘ exchange)) e) (π * chi (dual p.K)) := by
  have G := hg.sound.gen
  have cφ := spot_cht h
  have cψ := dph_cht cφ
  set ψ := dph φ with hψ
  have sψ : ψ '' half ⊆ half := cψ.up.image_subset
  have eψ : Extended ψ half (ψ '' half) := N14_1FinTrcFwd.cht_ext cψ
  have hcl : ∀ z ∈ closure half, ψ z ∈ closure half := fun z hz => closure_mono sψ (eψ.2.image_closure ⟨z, hz, rfl⟩)
  have hφ : ∀ z ∈ closure half, coneProjection (d.embed (ψ z)) ∈ disc := fun z hz => n1 _ (hN ⟨z, hz, rfl⟩) (hcl z hz)
  have hEi := N72_6Fin.emb_inj hg hd.rcd
  have hEp : d.embed pole = pt 0 := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1
  have hK : 0 < p.K := by linarith [hp.1.1]
  set ζ₀ := localCoord (φ ∘ exchange) with hζ₀
  set ζ := localCoord (ψ ∘ exchange) with hζ
  set W := x.1.W with hW
  set t := T p x.1 with ht
  have w1 : ∀ y ∈ H, φ (exchange (pt y)) = pt (ζ₀ y) ∧ ζ₀ y ∈ H := fun y hy => zeta_up h.sub hy
  have ζe : ∀ y ∈ H, ζ y = ζ₀ y - 1 := fun y hy => by
    show value (ψ (exchange (pt y))) = _; rw [hψ, dph_pt (w1 y hy).1]; rfl
  have hraw : InjOn IGBlueprint.ConeCollision.raw (ψ '' half) := n3.mono ((image_mono subset_closure).trans hN)
  have z1 : ∀ y ∈ H, ψ (exchange (pt y)) = pt (ζ y) ∧ ζ y ∈ H := fun y hy => zeta_up sψ hy
  have z2 := zeta_diff eψ sψ
  have z3 : ∀ y ∈ H, N72_3Fin.Lap.em W t (ζ y) ≠ 0 := fun y hy => em_nz_of hg hd.rcd (le_of_lt (z1 y hy).2) fun h1 => by
    have h2 := hφ _ (ex_cl (le_of_lt hy))
    rw [(z1 y hy).1, h1, cone_pole] at h2; exact one_disc h2
  have hG : ∀ y ∈ H, localCoord (oc d ψ) y = Fm W t (ζ y) := fun y hy => by
    show value (d.embed (ψ (exchange (pt y)))) = _
    rw [(z1 y hy).1]; exact emb_val hg hd.rcd (le_of_lt (z1 y hy).2)
  have hF : ∀ y ∈ H, localCoord (coneProjection ∘ oc d ψ) y = radialInv W t (om W t (ζ y)) := fun y hy => by
    show value (coneProjection (d.embed (ψ (exchange (pt y))))) = _
    rw [(z1 y hy).1, emb_pt hg hd.rcd (le_of_lt (z1 y hy).2), N72_3Fin.Lap.cone_dn, N72_3Fin.Lap.em_exp G (le_of_lt (z1 y hy).2)]; rfl
  have hio' : InjOn (fun y => Complex.exp (2 * π * Complex.I * ζ y)) H := fun y hy y' hy' h1 => by
    have h2 : IGBlueprint.ConeCollision.raw (pt (ζ y)) = IGBlueprint.ConeCollision.raw (pt (ζ y')) := by
      rw [N72_3Fin.raw_pt, N72_3Fin.raw_pt]
      unfold fullTurn; push_cast; exact congrArg _ h1
    have hm : ∀ y ∈ H, pt (ζ y) ∈ ψ '' half := fun y hy => by
      rw [← (z1 y hy).1]; exact ⟨_, by rw [(ex_up hy).1]; exact ⟨_, (ex_up hy).2, rfl⟩, rfl⟩
    have h4 := hraw (hm y hy) (hm y' hy') h2
    rw [← (z1 y hy).1, ← (z1 y' hy').1] at h4
    exact zeta_inj cψ.inj (le_of_lt hy) (le_of_lt hy') h4
  have hio : InjOn (fun y => om W t (ζ y)) H := fun y hy y' hy' h1 => hio' hy hy' (mul_left_cancel₀ (show cis (W t) ≠ 0 from Complex.exp_ne_zero _) h1)
  have hio₀ : InjOn (fun y => Complex.exp (2 * π * Complex.I * ζ₀ y)) H := fun y hy y' hy' h1 => hio' hy hy' (by
    dsimp only at h1 ⊢
    rw [ζe y hy, ζe y' hy', mul_sub, mul_sub, Complex.exp_sub, Complex.exp_sub, h1])
  have hturn : Lift H ζ e := by
    refine ⟨h.turn.1, fun y hy => ?_⟩
    have h1 : deriv ζ y = deriv ζ₀ y := by
      rw [Filter.EventuallyEq.deriv_eq (f := fun w => ζ₀ w - 1) (by filter_upwards [N59_2Fin.isOpen_uh.mem_nhds hy] with w hw using ζe w hw), deriv_sub_const]
    rw [h1]; exact h.turn.2 y hy
  have harg : Lift H (localCoord (oc d ψ)) (arF W t ζ e) := by
    refine ⟨?_, fun y hy => ?_⟩
    · exact ((continuousOn_const.mul ((fm_arg_cont (T := t) G).comp z2.continuousOn fun y hy => ⟨le_of_lt (z1 y hy).2, z3 y hy⟩)).add
        ((mm_cont G).comp z2.continuousOn fun y hy => (z1 y hy).2)).add h.turn.1
    · obtain ⟨k1, k2⟩ := fm_turn (t := t) G (z1 y hy).2 (z3 y hy)
      have k3 := z2.differentiableAt (N59_2Fin.isOpen_uh.mem_nhds hy)
      have k4 : deriv (localCoord (oc d ψ)) y = deriv (Fm W t) (ζ y) * deriv ζ y := by
        rw [Filter.EventuallyEq.deriv_eq (f := Fm W t ∘ ζ) (by filter_upwards [N59_2Fin.isOpen_uh.mem_nhds hy] with w hw using hG w hw)]
        exact deriv_comp y k1 k3
      rw [k4]; exact amul k2 (hturn.2 y hy)
  have hcut : d.cut = t := (N72_5Fin.rec_cut hd.rcd).1
  have hfld : d.field = x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) t x.2 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1
    rw [h1, hcut]
  have hEc : ContinuousOn d.embed (closure half) := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h.2
  have hEu : MapsTo d.embed half half := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h2, -⟩ := hd.rcd.1; exact fun y hy => h2 ⟨y, hy, rfl⟩
  have tX := N47_2Fin.turn_exchange
  have cΦ : Cht (oc d ψ) := ⟨hEc.comp (cψ.cont.comp tX.cont.continuousOn tX.maps') fun y hy => cψ.maps (tX.maps' hy),
    hEi.comp (cψ.inj.comp tX.inj.injOn tX.maps') fun y hy => cψ.maps (tX.maps' hy), fun y hy => hEu (cψ.up (tX.maps hy)), Fca.lift_diff harg⟩
  refine ⟨hturn, cΦ, ?_, harg, fun z hz => ?_, ?_⟩
  · -- once over the disc
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ e1
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨u', hu', rfl⟩ := hy'
    have k : ∀ u ∈ H, coneProjection (oc d ψ (pt u)) = pt (radialInv W t (om W t (ζ u))) := fun u hu => by
      show coneProjection (d.embed (ψ (exchange (pt u)))) = _
      rw [(z1 u hu).1, emb_pt hg hd.rcd (le_of_lt (z1 u hu).2), N72_3Fin.Lap.cone_dn, N72_3Fin.Lap.em_exp G (le_of_lt (z1 u hu).2)]; rfl
    rw [k u hu, k u' hu'] at e1
    have e2 := (G.gen0 t).2.2.1.injOn (om_mem (z1 u hu).2) (om_mem (z1 u' hu').2) (OnePoint.coe_injective e1)
    rw [hio hu hu' e2]
  · rintro ⟨u, hu⟩
    have h1 := hφ z hz
    rw [← hu] at h1
    by_cases h0 : u = 0
    · refine n2 _ (hN ⟨z, hz, rfl⟩) (hEi (hcl z hz) N17_2Chart.pole_mem ?_)
      rw [← hu, h0, hEp]; show pt ((0 : ℝ) : ℂ) = _; rw [Complex.ofReal_zero]
    · exact cone_real h0 h1
  · rw [hfld, ← root_shift hK hc (zeta_diff h.ext h.sub) (fun y hy => (w1 y hy).2) hio₀ h.turn.1 ζe]
    exact pass_eq hK (T := t) G z2 hio (fun y hy => (z1 y hy).2) h.turn.1 hG hF (a := arF W t ζ e) fun y _ => rfl

end IGBlueprint.Lib.N72_7Fin.Kca
