import IGBlueprint.Lib.N72_8FinFscFot
import IGBlueprint.Lib.N72_8FinFtrNea

/-!
# Node 72.8: the two stages at the critical weight, if the foot is visited first (not random)

The path after the collision can close the circle in two ways. If it visits `1 + foot` before `foot`, the picture is `Fkr.SpotP` (`N72_8FinFscFot`). If it visits `foot` first, the picture
is `Fnr.Spot`, at the foot, as above the critical weight. The stage at the foot is then that of `N72_8FinFtrMap` (`foot_of_kept`). As the left wall is the right wall one turn up, the same
stage, seen through the picture one turn up in the field which is lower by `π χ`, is the stage at the copy of the foot (`copy_of_kept`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Fsc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N72_5Fin (WalkTests fr turn_fr passageField)
open IGBlueprint.Lib.N72_7Fin (Cur map_tr)
open IGBlueprint.Lib.N72_7Fin.Fot (oc)
open IGBlueprint.Lib.N72_7Fin.Fkr (Copied)
open IGBlueprint.Lib.N72_7Fin.Fnr (rootField Spot arF)
open IGBlueprint.Lib.N72_7Fin.Kca

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {g : HField} {φ : SphereMap} {e : ℂ → ℝ} {V : Window} {O : Region}
  {q v₀ v₁ σ₀ σ₁ t : ℝ} {E : Set (Word × (Stage × HField))}

/-- A stage in `E` follows the end of `A` to `q`, for the bare word and the angle of the right side. -/
def Kept (K : ℝ) (E : Set (Word × (Stage × HField))) (g : HField) (q : ℝ) (A : Curve) : Prop :=
  ∃ x₀ q' w Z G f η y ρ r₁ P, q' + x₀ = -q⁻¹ ∧ (w, (Z, G)) ∈ E ∧
    Ftr.Stg (dual K) (Side.right).θ (moveField hWin ((x₀ : ℝ) : ℂ) 0 (centeredOut (dual K) g)) w Z G f η y q' ρ r₁ P ∧
      ∃ r ∈ Ico (0 : ℝ) 1, ∃ r' ∈ Ico (0 : ℝ) 1, (P.part r' 1).map (fr x₀) = A.part r 1

/-- The chart of a stage on a half disc only. -/
theorem stgS_of {k θ y q ρ r₁ : ℝ} {h : HField} {w : Word} {Z : Stage} {G : HField} {f : ℂ → ℂ} {η : ℂ → ℝ} {P : Curve}
    (T : Ftr.Stg k θ h w Z G f η y q ρ r₁ P) : StgS k θ h w Z G f η y q ρ r₁ P := by
  have hr : ∀ z : ℂ, z.im = 0 → ‖z - y‖ ≤ ρ → z.re ∈ Icc (y - ρ) (y + ρ) ∧ z = ((z.re : ℝ) : ℂ) := fun z h1 h2 => by
    have h3 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h1])
    refine ⟨?_, h3⟩
    rw [h3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at h2
    constructor <;> linarith [h2.1, h2.2]
  have hr' : ∀ z : ℂ, z.im = 0 → ‖z - y‖ ≤ ρ → (f z).im = 0 := fun z h1 h2 => by
    obtain ⟨h3, h4⟩ := hr z h1 h2
    obtain ⟨u, h5⟩ := T.real _ h3
    rw [h4, h5, Complex.ofReal_im]
  refine ⟨T.simple, T.sub, T.time, T.tip, T.rad, T.pos, T.read, T.plate.cont.mono fun z hz => hz.1, ?_, T.plate.hol.mono inter_subset_left,
    ⟨T.plate.lift.1.mono inter_subset_left, fun z hz => T.plate.lift.2 z hz.1⟩, fun z hz _ => T.plate.up hz, fun U hU => ?_, T.real, T.mono, T.at_, T.tail⟩
  · rintro z ⟨h1, h2⟩ z' ⟨h3, h4⟩ h5
    rcases h1.eq_or_lt with h6 | h6 <;> rcases h3.eq_or_lt with h7 | h7
    · obtain ⟨m1, m2⟩ := hr z h6.symm h2
      obtain ⟨m3, m4⟩ := hr z' h7.symm h4
      rw [m2, m4] at h5
      rcases lt_trichotomy z.re z'.re with h8 | h8 | h8
      · exact absurd (congrArg Complex.re h5) (T.mono _ m1 _ m3 h8).ne
      · rw [m2, m4, h8]
      · exact absurd (congrArg Complex.re h5) (T.mono _ m3 _ m1 h8).ne'
    · have h8 : 0 < (f z').im := T.plate.up h7
      rw [← h5, hr' z h6.symm h2] at h8; exact absurd h8 (lt_irrefl _)
    · have h8 : 0 < (f z).im := T.plate.up h6
      rw [h5, hr' z' h7.symm h4] at h8; exact absurd h8 (lt_irrefl _)
    · exact T.plate.inj h6 h7 h5
  · have h1 : U ≤ hWin := fun z hz => by show z ∈ points hWin; rw [N4_1.points_hWin]; exact (hU hz).1
    rw [T.fld]
    have hW : points hWin = H := N4_1.points_hWin
    unfold coordField
    exact N21_2.restrictField_pullAdd h1 (hW ▸ T.plate.hol) (hW ▸ T.plate.inj) (fun z hz => by rw [hW] at hz ⊢; exact T.plate.up hz) (continuousOn_const.mul (hW ▸ T.plate.lift.1)) _

/-- **One turn up**: the angle of the left side in the field which is lower by `π χ`. -/
theorem StgS.lift_up {k x₀ y q ρ r₁ : ℝ} {h : HField} {w : Word} {Z : Stage} {G : HField} {f : ℂ → ℂ} {η : ℂ → ℝ} {P : Curve}
    (T : StgS k (Side.right).θ (moveField hWin (x₀ : ℂ) 0 h) w Z G f η y q ρ r₁ P) :
    StgS k (Side.left).θ (moveField hWin (x₀ : ℂ) 0 (shift h (-(π * chi k)))) w Z G f η y q ρ r₁ P := by
  refine { T with fld := fun U hU => ?_ }
  rw [T.fld U hU, move_shift, N27_3K8.shift_shift]
  congr 2
  simp only [Side.θ, Side.sign]; ring

/-- One turn up. -/
def uph (φ : SphereMap) : SphereMap := translate 1 ∘ φ

theorem up_turn : N47_2Fin.Turn (translate (1 : ℂ)) := by
  have := N47_2Fin.turn_translate 1; push_cast at this; exact this

theorem uph_pt {y : Sph} {z : ℂ} (h : φ y = pt z) : uph φ y = pt (z + 1) := by
  show translate 1 (φ y) = _; rw [h]; rfl

theorem uph_cht (h : N9_3Fin.Cht φ) : N9_3Fin.Cht (uph φ) :=
  ⟨up_turn.cont.comp_continuousOn h.cont, up_turn.inj.comp_injOn h.inj, fun y hy => up_turn.maps (h.up hy),
    (h.diff.add_const 1).congr fun z hz => by show value (uph φ (pt z)) = _; rw [uph_pt (h.pt_eq hz)]; rfl⟩

theorem spot0_cht {w : ℝ} (h : Spot p w d g φ e V O q v₀ v₁ σ₀ σ₁) : N9_3Fin.Cht φ := by
  have hu : MapsTo φ half half := fun y hy => h.sub ⟨y, hy, rfl⟩
  refine ⟨h.ext.2, h.inj, hu, fun z hz => ?_⟩
  refine (h.ext.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun e => ?_).differentiableWithinAt
  obtain ⟨w, -, hw⟩ := hu (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [e] at hw; exact OnePoint.coe_ne_infty _ hw

/-- The turn of the picture one turn up, and its field. -/
theorem up_field (hp : Fit p) (hc : p.c = crit p.K) {N : Set Sph} (n3 : InjOn IGBlueprint.ConeCollision.raw N) {w : ℝ}
    (h : Spot p w d g φ e V O q v₀ v₁ σ₀ σ₁) (hN : φ '' closure half ⊆ N) :
    Lift H (localCoord (uph φ ∘ exchange)) e ∧ rootField p w d.field (localCoord (uph φ ∘ exchange)) e =
      shift (rootField p w d.field (localCoord (φ ∘ exchange)) e) (-(π * chi (dual p.K))) := by
  have hK : 0 < p.K := by linarith [hp.1.1]
  have cφ := spot0_cht h
  have cψ := uph_cht cφ
  have eψ : Extended (uph φ) half (uph φ '' half) := N14_1FinTrcFwd.cht_ext cψ
  have sψ : uph φ '' half ⊆ half := cψ.up.image_subset
  set ζ₀ := localCoord (φ ∘ exchange) with hζ₀
  set ζ := localCoord (uph φ ∘ exchange) with hζ
  have w1 : ∀ y ∈ H, φ (exchange (pt y)) = pt (ζ₀ y) ∧ ζ₀ y ∈ H := fun y hy => N72_7Fin.Fnr.zeta_up h.sub hy
  have z1 : ∀ y ∈ H, uph φ (exchange (pt y)) = pt (ζ y) ∧ ζ y ∈ H := fun y hy => N72_7Fin.Fnr.zeta_up sψ hy
  have ζe : ∀ y ∈ H, ζ₀ y = ζ y - 1 := fun y hy => by
    have : ζ y = ζ₀ y + 1 := by show value (uph φ (exchange (pt y))) = _; rw [uph_pt (w1 y hy).1]; rfl
    rw [this]; ring
  have hio : InjOn (fun y => Complex.exp (2 * π * Complex.I * ζ y)) H := fun y hy y' hy' h1 => by
    have h2 : IGBlueprint.ConeCollision.raw (pt (ζ₀ y)) = IGBlueprint.ConeCollision.raw (pt (ζ₀ y')) := by
      rw [N72_3Fin.raw_pt, N72_3Fin.raw_pt]
      dsimp only at h1
      have h3 : Complex.exp (2 * π * Complex.I * ζ₀ y) = Complex.exp (2 * π * Complex.I * ζ₀ y') := by
        rw [ζe y hy, ζe y' hy', mul_sub, mul_sub, Complex.exp_sub, Complex.exp_sub, h1]
      unfold fullTurn; push_cast; exact congrArg _ h3
    have hm : ∀ y ∈ H, pt (ζ₀ y) ∈ φ '' closure half := fun y hy => by
      rw [← (w1 y hy).1]; exact ⟨_, N3_2.mapsTo_exchange (N14_1.mem_closure_half_of_im (le_of_lt hy)), rfl⟩
    have h4 := n3 (hN (hm y hy)) (hN (hm y' hy')) h2
    rw [← (w1 y hy).1, ← (w1 y' hy').1] at h4
    exact N72_7Fin.Fnr.zeta_inj h.inj (le_of_lt hy) (le_of_lt hy') h4
  refine ⟨⟨h.turn.1, fun y hy => ?_⟩, ?_⟩
  · have h1 : deriv ζ y = deriv ζ₀ y := by
      rw [Filter.EventuallyEq.deriv_eq (f₁ := ζ₀) (f := fun w => ζ w - 1) (by filter_upwards [N59_2Fin.isOpen_uh.mem_nhds hy] with w hw using ζe w hw), deriv_sub_const]
    rw [h1]; exact h.turn.2 y hy
  · rw [root_shift hK hc (N72_7Fin.Fnr.zeta_diff eψ sψ) (fun y hy => (z1 y hy).2) hio h.turn.1 ζe, N27_3K8.shift_shift, add_neg_cancel, N21_2Fin.shift_zero]

/-- **The clock of the old right side over the base, one turn up.** -/
theorem base_up (hg : Good p x.1) (hd : Cur p S x d) {a : ℂ → ℝ} (h : N72_7Fin.Fot.Near p x d g φ a V O q v₀ v₁ σ₀ σ₁) :
    ∃ ε > 0, ∃ M : ℝ → ℝ, M (-q⁻¹) = d.foot ∧ (∀ u ∈ Ioo (-q⁻¹ - ε) (-q⁻¹ + ε), φ (exchange (realPt u)) = realPt (M u)) ∧
      ∀ (u : ℝ → ℝ) (I : Set ℝ), ContinuousOn u I → StrictMonoOn u I → MapsTo u I (Ioo (-q⁻¹ - ε) (-q⁻¹ + ε)) →
        ∃ ν, ContinuousOn ν I ∧ StrictAntiOn ν I ∧ MapsTo ν I (Ioo 0 1) ∧ ∀ v ∈ I, (d.old .right).run (ν v) = d.embed (realPt (M (u v))) := by
  obtain ⟨ε, hε, P, p1, p2, p3, p4⟩ := N72_7Fin.Fca.near_line h
  have hq0 : q < 0 := h.extr.neg
  have hq : 0 < -q⁻¹ := neg_pos.2 (inv_lt_zero.2 hq0)
  have c1 : ∀ᶠ u in 𝓝 (-q⁻¹), 0 < u ∧ -u⁻¹ ∈ Ioo (q - ε) (q + ε) := by
    have c0 : ContinuousAt (fun u : ℝ => -u⁻¹) (-q⁻¹) := (continuousAt_inv₀ hq.ne').neg
    have e0 : -(-q⁻¹)⁻¹ = q := by rw [inv_neg, neg_neg, inv_inv]
    exact (lt_mem_nhds hq).and (c0.eventually (by show Ioo (q - ε) (q + ε) ∈ 𝓝 (-(-q⁻¹)⁻¹); rw [e0]; exact Ioo_mem_nhds (by linarith) (by linarith)))
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 c1
  have h2 : ∀ u ∈ Ioo (-q⁻¹ - δ) (-q⁻¹ + δ), 0 < u ∧ -u⁻¹ ∈ Ioo (q - ε) (q + ε) := fun u hu => h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  refine ⟨δ, hδ, fun u => P (-u⁻¹), by show P (-(-q⁻¹)⁻¹) = _; rw [inv_neg, neg_neg, inv_inv, p3], fun u hu => ?_, fun u I a1 a2 a3 => ?_⟩
  · rw [← (p4 _ (h2 u hu).2).1]
    congr 1
    show exchange (pt (u : ℂ)) = pt _
    rw [N33_1Fin.exchange_pt (by exact_mod_cast (h2 u hu).1.ne')]; push_cast; rfl
  · refine Ftr.old_clock hg hd (m := fun v => P (-(u v)⁻¹)) ?_ (fun v hv v' hv' hvv => ?_) fun v hv => (p4 _ (h2 _ (a3 hv)).2).2
    · exact p1.comp (a1.inv₀ fun v hv => (h2 _ (a3 hv)).1.ne').neg fun v hv => (h2 _ (a3 hv)).2
    · exact p2 (h2 _ (a3 hv)).2 (h2 _ (a3 hv')).2 (neg_lt_neg (inv_strictAnti₀ (h2 _ (a3 hv)).1 (a2 hv hv' hvv)))

/-- **The stage at the foot**, if the foot is visited first. -/
theorem foot_of_kept (hg : Good p x.1) (hs : shape p x (banks p x)) (hd : Cur p S x d) {a : ℂ → ℝ} (hX : (N72_7Fin.Fot.bp p.K g).trace ⊆ closure half)
    (h : N72_7Fin.Fot.Near p x d g φ a V O q v₀ v₁ σ₀ σ₁) (hW : ∀ A, N72_7Fin.Fot.Outer (N72_7Fin.Fot.bp p.K g) q v₁ A → Kept p.K E g q A)
    (ht : t ∈ Ioo (0 : ℝ) 1) (et : (banks p x .right).run t = d.embed (realPt d.foot)) : FootAt p x d E (banks p x .right) t := by
  obtain ⟨A, hO, hAw⟩ := N72_7Fin.Fca.near_outer hd.root hX h
  obtain ⟨x₀, q', w, Z, G, f, η, y, ρ, r₁, P, hqx, hmem, T, r, hr, r', hr', eP⟩ := hW A hO
  have Xs := (bank_half hs .right).1
  obtain ⟨t₀, ht₀, t₁, ht₁, B1, B2, -⟩ := N72_7Fin.Fnr.bank_split hg hs hd
  have ett : t = t₀ := Xs (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht₀) (et.trans B1.symm)
  have wallB : ∀ y ∈ (d.walls .right).trace, d.embed y ∈ (banks p x .right).run '' Icc 0 t := fun y hy => by
    rw [ett, ← N15_1.trace_part _ le_rfl ht₀.1.le ht₀.2.le, B2, map_tr ((N72_7Fin.emb_cont hd.rcd).mono fun z hz => by obtain ⟨s, hs, rfl⟩ := hz; exact N72_7Fin.Fca.wall_cl hd.root hs)]
    exact ⟨y, hy, rfl⟩
  obtain ⟨R, W, l, σ, ν, hfin⟩ := Ftr.foot_of_stg hg hs hd h hqx T ht et ⟨r', hr', fun s hs => wallB _ (hAw _ (end_mem hr hr' eP hs))⟩
  exact ⟨w, Z, G, R, W, l, σ, ν, hmem, hfin⟩

/-- **The stage at the copy of the foot**, if the foot is visited first. -/
theorem copy_of_kept (hp : Fit p) (hc : p.c = crit p.K) (hg : Good p x.1) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hC : Copied d) {N N' : Set Sph}
    (n1 : ∀ z ∈ N', z ∈ closure half → coneProjection (d.embed z) ∈ disc) (n2 : ∀ z ∈ N', z ≠ pole) (n3 : InjOn IGBlueprint.ConeCollision.raw N)
    (n3' : InjOn IGBlueprint.ConeCollision.raw N') (hX : (N72_7Fin.Fot.bp p.K g).trace ⊆ closure half) {a : ℂ → ℝ}
    (h : Spot p (x.1.W (T p x.1)) d g φ e V O q v₀ v₁ σ₀ σ₁) (hn : N72_7Fin.Fot.Near p x d g φ a V O q v₀ v₁ σ₀ σ₁) (hN : φ '' closure half ⊆ N) (hN' : uph φ '' closure half ⊆ N')
    (hW : ∀ A, N72_7Fin.Fot.Outer (N72_7Fin.Fot.bp p.K g) q v₁ A → Kept p.K E g q A) (ht : t ∈ Ioo (0 : ℝ) 1) (et : (banks p x .left).run t = d.embed (realPt (1 + d.foot))) :
    BackAt p x d .left E (banks p x .left) t (d.embed (realPt d.foot)) := by
  obtain ⟨A, hO, hAw⟩ := N72_7Fin.Fca.near_outer hd.root hX hn
  obtain ⟨x₀, q', w, Z, G, f, η, y, ρ, r₁, P, hqx, hmem, T, r, hr, r', hr', eP⟩ := hW A hO
  obtain ⟨hturn, hroot⟩ := up_field hp hc n3 h hN
  obtain ⟨cΦ, hcone, harg, hfree, hpas⟩ := pict_of hp hg hd n1 n2 n3' (uph_cht (spot0_cht h)) hturn hN'
  have hV : V ≤ hWin := fun z hz => by
    have h1 : pt z ∈ O ∩ half := h.win ▸ ⟨z, hz, rfl⟩
    show z ∈ points hWin
    rw [N4_1.points_hWin]; exact N17_2Chart.mem_half.1 h1.2
  have hfld : restrictField V (shift (centeredOut (dual p.K) g) (-(π * chi (dual p.K)))) = restrictField V (passageField p x (oc d (uph φ))
      (arF x.1.W (N72_3Fin.T p x.1) (localCoord (uph φ ∘ exchange)) e)) := by
    rw [hpas, hroot, N14_1.restrictField_shift_H hV, N14_1.restrictField_shift_H hV, h.field]
  have exq : exchange (realPt (-q⁻¹)) = realPt q := by
    show exchange (pt ((-q⁻¹ : ℝ) : ℂ)) = pt _
    rw [N33_1Fin.exchange_pt (by exact_mod_cast (neg_ne_zero.2 (inv_ne_zero h.extr.neg.ne)))]
    congr 1; push_cast; rw [inv_neg, neg_neg, inv_inv]
  have hψ : ∀ u v : ℝ, φ (exchange (realPt u)) = realPt v → oc d (uph φ) (realPt u) = d.embed (realPt (v + 1)) := fun u v h1 => by
    show d.embed (translate 1 (φ (exchange (realPt u)))) = _
    rw [h1]; congr 1; show pt _ = pt _; push_cast; rfl
  have Φ0 : oc d (uph φ) (realPt (-q⁻¹)) = (banks p x .left).run t := by
    rw [hψ _ _ (by rw [exq, h.foot]), et]; congr 2; ring
  have Xs := (bank_half hs .left).1
  have hup := pt_up hs .left ht (by rw [← Φ0]; exact hfree _ (N3_2.mapsTo_exchange (real_cl _)))
  obtain ⟨t₁, ht₁, w1, -, -, w4⟩ := wall_split hp hc hd.root hC
  have wallB := wall_left hg hp hs hd ht et ht₁ w1
  obtain ⟨ε, hε, M, M0, M1, M2⟩ := base_up hg hd hn
  obtain ⟨R, W, l, σ, u, H⟩ := rode_of cΦ harg hcone h.opn h.win h.here hfld Xs ht Φ0 hup hqx hε (stgS_of T).lift_up ⟨r', hr', fun s hs => by
    have h1 : uph φ (fr x₀ s) ∈ (d.walls .left).run '' Icc 0 t₁ := by
      rw [w4]
      exact ⟨_, hAw _ (end_mem hr hr' eP hs), rfl⟩
    obtain ⟨u, hu, h2⟩ := h1
    show d.embed (uph φ (fr x₀ s)) ∈ _
    rw [← h2]; exact wallB u hu⟩
  obtain ⟨ν, o1, o2, o3, o4⟩ := M2 u R.base H.uc H.um H.ui
  have hr0 := H.rad
  have cI : R.center ∈ R.base := ⟨by linarith, by linarith⟩
  refine ⟨w, Z, G, R, W, l, σ, ν, hmem, ⟨H.rad, H.read, H.cont, H.inj, H.diff, H.lift, H.up, H.proj, H.fld, H.time, H.clk, H.mono, H.maps, H.at_, H.run, o1,
    fun a ha b hb hab => o2 ha hb (by rw [H.side] at hab; have : (1 : ℝ) * a < 1 * b := hab; linarith), o3,
    fun v hv => by
      rw [H.line v hv, hψ _ _ (M1 _ (H.ui hv)), o4 v hv]
      have h1 := Cpr.proj_down hd.rcd (M (u v) + 1)
      rw [add_sub_cancel_right] at h1
      exact h1.symm⟩, ?_⟩
  rw [o4 _ cI, H.u0, M0]

/-- **A stage of a given full set follows each outer edge of the bare path**, almost surely. -/
theorem kept_ae (h42 : N72_2Fin.Open42_2L) {K : ℝ} (hK : 4 < K) (hK6 : K < 6) (hE : MeasurableSet E) (hf : ∀ w : Word, w.ready → ∀ᵐ q ∂coupled (dual K) w, (w, q) ∈ E) :
    ∀ᵐ g ∂(Word.bare).field K, (∀ q v₀ v₁ : ℝ, N72_7Fin.Fot.Extreme (N72_7Fin.Fot.bp K g) q v₀ v₁ → ∀ A, N72_7Fin.Fot.Outer (N72_7Fin.Fot.bp K g) q v₁ A → Kept K E g q A) ∧
      (N72_7Fin.Fot.bp K g).trace ⊆ closure half := by
  filter_upwards [Ftr.prog_ae h42 hK hE hf] with g hg
  refine ⟨fun q v₀ v₁ hq A hO => ?_, hg.1⟩
  obtain ⟨D, ⟨he, hv, hP, hL⟩, c, m₀, q', hm, hmx, hmq, eq', harr, r, hr, r', hr', eP⟩ := hg.2 q v₀ v₁ hq A hO
  have hk2 : 2 < dual K := by
    show 2 < 16 / K
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hF : N72_7Fin.Fot.Tu.Far (dual K) (Side.right).θ m₀ (N72_5Fin.bs D K .bare) := fun y hy => N72_7Fin.Fot.bare_reading hK he (by linarith)
  obtain ⟨w, Z, G, f, η, y, ρ, r₁, hmem, hT⟩ := Ftr.stg_of (N47_2Fin.dual_flowing hK) hk2 (N72_5Fin.bs_valid D K .bare) (N72_5Fin.lp_valid hv .right) hm hF hP (harr m₀ le_rfl hmq) hL
  have hqx : q' + D.x = -q⁻¹ := by
    have h1 : fr D.x (realPt q') = pt (-((q' : ℂ) + D.x)⁻¹) := by
      show exchange (pt ((q' : ℂ) + D.x)) = _
      refine N33_1Fin.exchange_pt ?_
      have : (0 : ℝ) < q' + D.x := by linarith
      exact_mod_cast this.ne'
    have h2 : ((-(q' + D.x)⁻¹ : ℝ) : ℂ) = (q : ℂ) := by push_cast; exact OnePoint.coe_injective (h1.symm.trans eq')
    have h3 : -(q' + D.x)⁻¹ = q := by exact_mod_cast h2
    rw [← h3, inv_neg, neg_neg, inv_inv]
  rw [N72_7Fin.Fot.slit_bare he] at hT
  refine ⟨D.x, q', w, Z, G, f, η, y, ρ, r₁, _, hqx, hmem, hT, r, hr, r', hr', ?_⟩
  rw [← N72_7Fin.Fot.slit_bare (K := K) he g]; exact eP

end IGBlueprint.Lib.N72_8Fin.Fsc
