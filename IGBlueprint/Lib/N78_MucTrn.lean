import IGBlueprint.Lib.N78_MucTur
import IGBlueprint.Lib.N78_MucCon
import IGBlueprint.Lib.N78_MhgTrm
import IGBlueprint.Lib.N78_MhgEvt
import IGBlueprint.Lib.N77_1FinMixAna

/-!
# Node 78.1: the turn of a chamber on codes

`Rp f G`: `G` is the coded map `f` on the half plane, in the coordinate of the plane. `CtE`, `SrE`, `PtE`: the clauses of `CtF`, `SrF`, `PtF` on codes
(`ct_code`, `sr_code`, `pt_code`). `turn_ana`: the turns form a projection of a Borel set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real
open QuantumZipper (H)
open IGBlueprint.E3 (SideChart)
open IGBlueprint.Lib.N79_1FedBev (all_pos all_le)
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)
open IGBlueprint.Lib.N78_Mhg (tr_pos trd_meas Zz zz_closed real_cont real_meas Fre fre_ne at_m)
open Function (invFunOn invFunOn_mem invFunOn_eq)

namespace IGBlueprint.Lib.N78_Muc

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- `P` and `Q` hold on a rational interval. -/
def Rt2 (P Q : ℝ → Prop) (a b : ℚ) : Prop := ∀ ξ ∈ Icc (a : ℝ) b, P ξ ∧ Q ξ

theorem arc_rat {P Q : ℝ → Prop} (hQ : ∀ x, Q x → ∀ᶠ ξ in 𝓝 x, Q ξ) : (∃ x, Q x ∧ ∀ᶠ ξ in 𝓝 x, P ξ) ↔ ∃ a b : ℚ, a < b ∧ Rt2 P Q a b := by
  constructor
  · rintro ⟨x, hx, hP⟩
    obtain ⟨a, b, ha, hb, h⟩ := ev_rat (hP.and (hQ x hx))
    exact ⟨a, b, by exact_mod_cast ha.trans hb, h⟩
  · rintro ⟨a, b, hab, h⟩
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    exact ⟨(a + b) / 2, (h _ ⟨by linarith, by linarith⟩).2, by
      filter_upwards [Ioo_mem_nhds (show (a : ℝ) < (a + b) / 2 by linarith) (show ((a : ℝ) + b) / 2 < b by linarith)] with ξ hξ using (h ξ ⟨hξ.1.le, hξ.2.le⟩).1⟩

theorem pos_open : ∀ x : ℝ, 0 < x → ∀ᶠ ξ in 𝓝 x, 0 < ξ := fun _ h => Ioi_mem_nhds h
theorem ne_open : ∀ x : ℝ, x ≠ 0 → ∀ᶠ ξ in 𝓝 x, ξ ≠ 0 := fun _ h => isOpen_ne.mem_nhds h

/-- `G` is the map `f` in the plane. -/
def Rp (f : Maps) (G : Cf) : Prop := ∀ z : HO, dist (f ⟨pt z.1, half_pt z.2⟩) (pt (G z)) ≤ 0

theorem rp_iff {f : Maps} {G : Cf} : Rp f G ↔ ∀ z ∈ H, ext f (pt z) = pt (fx G z) := by
  constructor
  · intro h z hz
    rw [ext_eq f (half_pt hz), fx_mem G hz]
    exact dist_le_zero.1 (h ⟨z, hz⟩)
  · intro h z
    have := h z.1 z.2
    rw [ext_eq f (half_pt z.2), fx_eq] at this
    exact dist_le_zero.2 this

theorem rp_lc {f : Maps} {G : Cf} (h : Rp f G) {z : ℂ} (hz : z ∈ H) : localCoord (ext f) z = fx G z := by
  show value (ext f (pt z)) = _
  rw [rp_iff.1 h z hz]; rfl

theorem rp_ex {f : Maps} (hf : Fre f) (hc : ContinuousOn (localCoord (ext f)) H) : ∃ G, Rp f G := by
  obtain ⟨G, hG⟩ := fx_ex hc
  refine ⟨G, rp_iff.2 fun z hz => ?_⟩
  rw [hG z hz]
  exact (N17_2Chart.pt_value (fre_ne hf _)).symm

/-! ### The pocket turn -/

def onB (f : Maps) (ξ : ℝ) : Prop := ext f (realPt ξ) ∈ Zz

theorem base_iff {I : AnnularCut} {x : Sph} (hx : x ≠ pole) : x ∈ I.base ↔ x ∈ Zz := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  unfold Zz
  constructor
  · rintro ⟨w, hw, e⟩ ⟨v, hv, e'⟩
    rw [show v = w from OnePoint.coe_injective (e'.trans e.symm)] at hv
    exact hv hw
  · intro h
    exact ⟨z, by by_contra hn; exact h ⟨z, hn, rfl⟩, rfl⟩

def PtE (f : Maps) (G : Cf) (τ : Cr) : Prop :=
  ((DifferentiableOn ℂ (fx G) H ∧ InjOn (fx G) H) ∧ Lift H (fx G) (fx τ)) ∧
    (∃ a b : ℚ, a < b ∧ Rt2 (onB f) (· ≠ 0) a b) ∧ Ulim (onB f) (· ≠ 0) (fun z => τ z) (-(π / 2))

theorem lift_congr {F F' : ℂ → ℂ} {τ : ℂ → ℝ} (h : EqOn F F' H) : Lift H F τ ↔ Lift H F' τ := by
  refine and_congr Iff.rfl (forall_congr' fun z => forall_congr' fun hz => ?_)
  rw [(h.eventuallyEq_of_mem (H_isOpen.mem_nhds hz)).deriv_eq]

theorem nr_base {I : AnnularCut} {f : Maps} (hf : Fre f) (x : ℝ) : Nr (ext f) I.base x ↔ ∀ᶠ ξ in 𝓝 x, onB f ξ :=
  eventually_congr (.of_forall fun ξ => base_iff (fre_ne hf _))

/-- An arc of the bank on codes. -/
theorem nb_code {I : AnnularCut} {f : Maps} (hf : Fre f) : (∃ x : ℝ, x ≠ 0 ∧ Nr (ext f) I.base x) ↔ ∃ a b : ℚ, a < b ∧ Rt2 (onB f) (· ≠ 0) a b := by
  rw [← arc_rat ne_open]; simp only [nr_base hf]

theorem pt_code {I : AnnularCut} {f : Maps} {G : Cf} {τ : Cr} (hf : Fre f) (hG : Rp f G) (hd : DifferentiableOn ℂ (fx G) H) (hi : InjOn (fx G) H) :
    PtF I (ext f) (fx τ) ↔ PtE f G τ := by
  have e := nr_base (I := I) hf
  have e1 : (fun z : HO => τ z) = fun z : HO => fx τ z.1 := funext fun z => (fx_eq τ z).symm
  unfold PtF PtE
  rw [lift_congr (fun z hz => rp_lc hG hz), e1, ulim_iff ne_open, ← arc_rat ne_open]
  simp only [e, hd, hi, true_and]

/-! ### The side which is reached -/

def onE (f : Maps) (E : Curve) (ξ : ℝ) : Prop := ext f (realPt ξ) ∈ E.trace

def iO : HO := ⟨Complex.I, i_mem⟩

def SrE (m : ℝ) (E : Curve) (f : Maps) (G : Cf) : Prop :=
  (∃ a b : ℚ, a < b ∧ Rt2 (onE f E) (0 < ·) a b) ∧ ∃ y δ : ℚ, 0 < δ ∧ (∀ s : unitInterval, 0 < infDist (pt (ept m (s * δ) y)) E.trace) ∧
    ept m δ y ∈ connectedComponentIn {z | 0 < gq m E z} (G iO)

theorem sr_code {I : AnnularCut} (hm : 0 < I.modulus) {B C : Curve} {f : Maps} {G : Cf} (hG : Rp f G) :
    SrF I B C (ext f) ↔ SrE I.modulus B f G ∨ SrE I.modulus C f G := by
  have key : ∀ E : Curve, ((∃ x : ℝ, 0 < x ∧ Nr (ext f) E.trace x) ∧ ∃ y : ℝ, pt ((I.modulus : ℂ) + y * Complex.I) ∉ E.trace ∧
      (I.modulus : ℂ) + y * Complex.I ∈ closure (connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) (localCoord (ext f) Complex.I))) ↔ SrE I.modulus E f G := by
    intro E
    refine and_congr (arc_rat pos_open) ?_
    have h := reach_iff hm (tr_closed E) (G iO)
    rw [rp_lc hG i_mem, fx_mem G i_mem, gq_set]
    simp only [tr_pos]
    exact h
  constructor
  · rintro ⟨E, rfl | rfl, h⟩
    · exact .inl ((key _).1 h)
    · exact .inr ((key _).1 h)
  · rintro (h | h)
    · exact ⟨B, .inl rfl, (key _).2 h⟩
    · exact ⟨C, .inr rfl, (key _).2 h⟩

/-! ### The turn against a side chart -/

/-- Codes of a side chart, with the change of coordinates. -/
abbrev Scd := ((Cf × Cr) × Ch) × (ℝ × ℝ)

def CtE (m : ℝ) (E : Curve) (f : Maps) (G : Cf) (τ : Cr) (c : Scd) : Prop :=
  ((DifferentiableOn ℂ (fx G) H ∧ InjOn (fx G) H) ∧ Lift H (fx G) (fx τ)) ∧ (∃ a b : ℚ, a < b ∧ Rt2 (onE f E) (0 < ·) a b) ∧
    (Sc m E c.1.1.1 c.1.1.2 c.2.1 c.2.2 ∧ ∀ z, dist (c.1.1.1 (c.1.2 z)) (G z) ≤ 0) ∧ Ulim (onE f E) (0 < ·) (fun z => τ z - c.1.1.2 (c.1.2 z)) 0

theorem ct_code {I : AnnularCut} (hm : 0 < I.modulus) {B C : Curve} {f : Maps} {G : Cf} {τ : Cr} (hG : Rp f G) (hin : Ins I B C (ext f))
    (hd : DifferentiableOn ℂ (fx G) H) (hi : InjOn (fx G) H) :
    CtF I B C (ext f) (fx τ) ↔ (∃ c, CtE I.modulus B f G τ c) ∨ ∃ c, CtE I.modulus C f G τ c := by
  have key : ∀ E : Curve, (E = B ∨ E = C) → ((Lift H (localCoord (ext f)) (fx τ) ∧ (∃ x : ℝ, 0 < x ∧ Nr (ext f) E.trace x) ∧
      ∃ (Φ : ℂ → ℂ) (α : ℂ → ℝ), SideChart I E (localCoord (ext f) Complex.I) Φ α ∧
        ∀ x : ℝ, 0 < x → Nr (ext f) E.trace x → Tendsto (fun ζ => fx τ ζ - α (invFunOn Φ H (localCoord (ext f) ζ))) (𝓝[H] (x : ℂ)) (𝓝 0)) ↔
      ∃ c, CtE I.modulus E f G τ c) := by
    intro E hE
    rw [lift_congr (fun z hz => rp_lc hG hz), rp_lc hG i_mem]
    have ar := arc_rat (P := onE f E) pos_open
    constructor
    · rintro ⟨h1, h2, Φ, α, h3, h4⟩
      obtain ⟨Φ', hΦ⟩ := fx_ex h3.1.diffOn.continuousOn
      obtain ⟨α', hα⟩ := fx_ex h3.2.2.1.1
      have h5 := side_congr (Φ' := fx Φ') (α' := fx α') (fun z hz => hΦ z hz) (fun z hz => hα z hz) h3
      obtain ⟨-, ξ, y, h6⟩ := (sc_iff hm).1 h5
      have hco : ∀ z ∈ H, fx G z ∈ connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) (fx G Complex.I) := fun z hz => by
        have := comp_base hin hE i_mem hz
        rwa [rp_lc hG i_mem, rp_lc hG hz] at this
      have hinv : ∀ w ∈ connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) (fx G Complex.I), ∃ z ∈ H, Φ z = w := fun w hw => by
        rw [← h3.1.image_eq] at hw; exact hw
      have hcΨ : ContinuousOn (invFunOn Φ H) (connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) (fx G Complex.I)) :=
        (QuantumZipper.K3.isConformalOnto_symm h3.1).diffOn.continuousOn
      let u : Ch := ⟨fun z => ⟨invFunOn Φ H (G z), invFunOn_mem (hinv _ (by have := hco z.1 z.2; rwa [fx_eq] at this))⟩,
        (hcΨ.comp_continuous G.continuous fun z => by have := hco z.1 z.2; rwa [fx_eq] at this).subtype_mk _⟩
      have hu : ∀ z : HO, (u z).1 = invFunOn Φ H (localCoord (ext f) z.1) := fun z => by rw [rp_lc hG z.2, fx_eq]; rfl
      refine ⟨(((Φ', α'), u), (ξ, y)), ⟨⟨hd, hi⟩, h1⟩, ar.1 h2, ⟨h6, fun z => dist_le_zero.2 ?_⟩, ?_⟩
      · show Φ' (u z) = G z
        rw [← fx_eq, hΦ _ (u z).2]
        exact invFunOn_eq (hinv _ (by have := hco z.1 z.2; rwa [fx_eq] at this))
      · have e : (fun z : HO => τ z - α' (u z)) = fun z : HO => (fun ζ => fx τ ζ - α (invFunOn Φ H (localCoord (ext f) ζ))) z.1 := funext fun z => by
          show _ = fx τ z.1 - α (invFunOn Φ H (localCoord (ext f) z.1))
          rw [← hu, ← hα _ (u z).2, fx_eq, fx_eq]
        show Ulim (onE f E) (0 < ·) (fun z => τ z - α' (u z)) 0
        rw [e]; exact (ulim_iff (Q := fun x : ℝ => 0 < x) pos_open).2 h4
    · rintro ⟨⟨⟨⟨Φ, α⟩, u⟩, ξ, y⟩, ⟨-, h1⟩, h2, ⟨h3, h4⟩, h5⟩
      have hΦi : InjOn (fx Φ) H := h3.1.1.2
      have h4' : ∀ z, Φ (u z) = G z := fun z => dist_le_zero.1 (h4 z)
      refine ⟨h1, ar.2 h2, fx Φ, fx α, (sc_iff hm).2 ⟨⟨u iO, by rw [h4', fx_mem G i_mem]; rfl⟩, ξ, y, h3⟩, ?_⟩
      have hu : ∀ z : HO, invFunOn (fx Φ) H (localCoord (ext f) z.1) = (u z).1 := fun z => by
        have hex : ∃ w ∈ H, fx Φ w = localCoord (ext f) z.1 := ⟨(u z).1, (u z).2, by rw [fx_eq, h4', rp_lc hG z.2, fx_eq]⟩
        exact hΦi (invFunOn_mem hex) (u z).2 ((invFunOn_eq hex).trans hex.choose_spec.2.symm |>.trans (by
          rw [hex.choose_spec.2, fx_eq, h4', rp_lc hG z.2, fx_eq]))
      have e : (fun z : HO => τ z - α (u z)) = fun z : HO => (fun ζ => fx τ ζ - fx α (invFunOn (fx Φ) H (localCoord (ext f) ζ))) z.1 := funext fun z => by
        show _ = fx τ z.1 - fx α (invFunOn (fx Φ) H (localCoord (ext f) z.1))
        rw [hu, fx_eq, fx_eq]
      have h5' : Ulim (onE f E) (0 < ·) (fun z => τ z - α (u z)) 0 := h5
      rw [e] at h5'
      exact (ulim_iff (Q := fun x : ℝ => 0 < x) pos_open).1 h5'
  rw [← key B (.inl rfl), ← key C (.inr rfl)]
  constructor
  · rintro ⟨h1, E, rfl | rfl, h2, h3⟩
    · exact .inl ⟨h1, h2, h3⟩
    · exact .inr ⟨h1, h2, h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, B, .inl rfl, h2, h3⟩
    · exact ⟨h1, C, .inr rfl, h2, h3⟩

end IGBlueprint.Lib.N78_Muc
