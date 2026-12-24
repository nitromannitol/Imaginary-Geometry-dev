import IGBlueprint.Lib.N78_MucTan
import IGBlueprint.Lib.N78_MucEdx
import IGBlueprint.Lib.N78_MugWrd
import IGBlueprint.Lib.N78_MugScl
import IGBlueprint.Lib.N78_MugSem
import IGBlueprint.Lib.N78_MhgAna
import IGBlueprint.Lib.N78_MhgFwd

/-!
# Node 78.1: `ChamberAna`, the value read in a chamber on codes

`Cv`: the clauses of `ChamberValueAt` on codes. `cv_of`, `of_cv`: both directions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical
open QuantumZipper (H)
open IGBlueprint.E3 (HeldPath ChamberWord HeldTurn)
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Pth Lk Rd Ze Lgp lgp_std rd_ex ze_ex lgp_ev lk_ex lk_meas read_ana zz)
open IGBlueprint.Lib.N78_Mhg
open IGBlueprint.Lib.N61_1 (wdil)

namespace IGBlueprint.Lib.N78_Muc

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {s : Bool} {D : Chamber}

/-- A chart of a chamber in the strip, in the coordinates of the plane. -/
theorem chart_facts (hD : D.marked) (hs : D.U ⊆ I.strip) {F : SphereMap} (hF : EqOn F D.chart (closure half)) :
    DifferentiableOn ℂ (localCoord F) H ∧ InjOn (localCoord F) H ∧ ∀ z ∈ H, localCoord F z ∈ I.openStrip ∧ pt (localCoord F z) ∈ D.U := by
  obtain ⟨hc, hO⟩ := cht hD hs
  have e : EqOn (localCoord F) (localCoord D.chart) H := fun z hz => congrArg value (hF (half_pt hz))
  refine ⟨(N79_1PosSta.chart_diff hc).congr e, (N79_1PosSta.chart_inj hc).congr e.symm, fun z hz => ?_⟩
  rw [e hz]
  have h1 := (N79_1PosSta.chart_pt hc hz).1
  exact ⟨hO h1, h1⟩

/-- The reading of `logPoint` from its code. -/
def rl (L : Lgp) (m : ℝ) (w : ℂ) : Sph := L (projIcc 0 1 zero_le_one (w.re / m), w.im)

theorem rl_eq {L : Lgp} (hL : Rd I L) {w : ℂ} (hw : w ∈ I.openStrip) : rl L I.modulus w = I.logPoint w := by
  have hw' : 0 < w.re ∧ w.re < I.modulus := hw
  have hm : 0 < I.modulus := hw'.1.trans hw'.2
  unfold rl
  rw [hL]
  congr 1
  have h1 : w.re / I.modulus ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hw'.1.le hm.le, (div_le_one hm).2 hw'.2.le⟩
  unfold zz
  rw [projIcc_of_mem _ h1]
  apply Complex.ext <;> simp [div_mul_cancel₀ _ hm.ne']

theorem rl_meas {Ω : Type} [MeasurableSpace Ω] {L : Ω → Lgp} (hL : Measurable L) {m : Ω → ℝ} (hm : Measurable m) {w : Ω → ℂ} (hw : Measurable w) :
    Measurable fun ω => rl (L ω) (m ω) (w ω) :=
  lgp_ev hL ((continuous_projIcc.measurable.comp ((Complex.measurable_re.comp hw).div hm)).prodMk (Complex.measurable_im.comp hw))

/-- Codes: the held line, the edge, the bases; the chart with the places of the bases; the word with its dense places; the map `logPoint`; the chart in the
plane, the turn, the point. -/
abbrev Vc := ((Bc × (Maps × (Side → ℝ))) × ((Word × (ℕ → ℝ)) × (Lgp × Piece.PhiC))) × ((Cf × Cr) × HO)

/-- The exit is on the outer edge. -/
def Ox (m : ℝ) (f : Maps) : Prop := f o1 ≠ pole ∧ (value (f o1)).re = m

/-- The word which is used. -/
def ww (p : PairParameters) (s : Bool) (I : AnnularCut) (f : Maps) (y : Side → ℝ) (v : Word) : Word :=
  if Ox I.modulus f then v else wd p s I (f o0) y

/-- The Borel clauses. -/
def Cb (p : PairParameters) (s : Bool) (I : AnnularCut) (A : Curve) (x : ℂ) (r : ℝ) (c : Vc) : Prop :=
  let b := c.1.1.1; let f := c.1.1.2.1; let y := c.1.1.2.2; let v := c.1.2.1.1; let L := c.1.2.2.1; let G := c.2.1.1; let τ := c.2.1.2; let ζ := c.2.2
  let m := I.modulus
  (Lk b.1.1 A ∧ (s = false → Bas I b.1.1 b.2.1 b.2.2)) ∧
    (Chb m (bk s I A b.2.1 b.2.2).1 (bk s I A b.2.1 b.2.2).2 (g1 s b.1.1) (g2 s b.1.1) f ∧ Fre f ∧ Ptc s I b.2.1 b.2.2 f y) ∧
    (Ox m f → Trc p s I b.1.2 c.1.2.1.2 f (wd p s I (f o0) y) v ∧ TightWord v) ∧ Rp f G ∧
    (value (rl L m (G ζ)) = x ∧
      r = (ww p s I f y v).mean p.q ζ.1 + chi p.q * τ ζ - (if s then p.d else 0) + AnnularCut.γ p * edx b.1.2 m (G ζ))

/-- All clauses but those on the cut and the path. -/
def Cv (p : PairParameters) (s : Bool) (I : AnnularCut) (A : Curve) (x : ℂ) (r : ℝ) (c : Vc) : Prop :=
  Rdg I c.1.1.1.1.2 ∧ (Rd I c.1.2.2.1 ∧ Ze I c.1.2.2.2) ∧ Cb p s I A x r c ∧
    Tc I.modulus (bk s I A c.1.1.1.2.1 c.1.1.1.2.2).1 (bk s I A c.1.1.1.2.1 c.1.1.1.2.2).2 c.1.1.2.1 c.2.1.1 c.2.1.2

theorem disk_facts (hD : D ∈ I.disks A s) {F : SphereMap} (hF : EqOn F D.chart (closure half)) :
    DifferentiableOn ℂ (localCoord F) H ∧ InjOn (localCoord F) H ∧ Ins I (I.pieces A s).1 (I.pieces A s).2 F := by
  have hs : D.U ⊆ I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace) := by
    obtain ⟨w, -, e⟩ := hD.1; rw [e]; exact connectedComponentIn_subset _ _
  obtain ⟨h1, h2, h3⟩ := chart_facts hD.2.1 (hs.trans sdiff_subset) hF
  exact ⟨h1, h2, h1.continuousOn, fun z hz => ⟨(h3 z hz).1, fun k => (hs (h3 z hz).2).2 (.inl k), fun k => (hs (h3 z hz).2).2 (.inr k)⟩⟩

theorem dil_one {F h : SphereMap} (hF : EqOn F h (closure half)) : EqOn F (h ∘ dilation 1) (closure half) := fun q hq => by
  show _ = h (dilation 1 q)
  rw [N8_1Fin.dilation_one]; exact hF hq

/-- **From the value to codes.** -/
theorem cv_of (hI : I.marked) (o : HeldPath I A s) {x : ℂ} {r : ℝ} (h : ChamberValueAt p I A s x r) : ∃ c, Cv p s I A x r c := by
  have o0' := o
  obtain ⟨A', o⟩ := o
  obtain ⟨D, hD, v, hv, τ, hτ, ζ, hζ, w, hw, hx, hr⟩ := h
  obtain ⟨β, hβ⟩ : ∃ β, Lk β A := by
    have hnp := Root782.ordered_no_pole _ _ o
    cases s
    · exact lk_ex (o.1 true).1 hnp.2
    · exact lk_ex (o.1 false).1 hnp.1
  obtain ⟨E, hE⟩ := rdg_ex hI
  obtain ⟨L, hL⟩ := rd_ex hI
  obtain ⟨Z, hZ⟩ := ze_ex hI
  obtain ⟨f, y, f1, f2, f3, f4, f5, f6⟩ := code_dom (p := p) hI o hD
  have hbas : s = false → Bas I β (I.nearestBase A .right) (I.nearestBase A .left) := fun hs => by
    subst hs
    exact (bas_iff hI.2.2.2.2.2.2.1 hβ (o.1 true).2.1).2 ⟨rfl, rfl⟩
  have hpc := pieces_code hI hβ o0' hbas
  obtain ⟨d1, d2, d3⟩ := disk_facts hD f2
  obtain ⟨G, hG⟩ := rp_ex f5 d3.1
  have hcG : EqOn (localCoord (ext f)) (fx G) H := fun z hz => rp_lc hG hz
  have d1' : DifferentiableOn ℂ (fx G) H := d1.congr hcG.symm
  have d2' : InjOn (fx G) H := d2.congr hcG
  obtain ⟨c1, c2, c3⟩ := disk_facts hD (F := D.chart) fun _ _ => rfl
  have hτc : ContinuousOn τ H := by
    rcases hτ with h | ⟨-, h⟩ | ⟨-, -, h⟩
    · exact h.1.1
    · exact h.1.1
    · exact h.1.1
  obtain ⟨T, hT⟩ := fx_ex hτc
  have ht : HtF I (I.pieces A s).1 (I.pieces A s).2 (ext f) (fx T) :=
    ht_dil one_pos (dil_one f2) (fun z hz => by rw [hT z hz]; simp) c1 c3 (ht_iff.1 hτ)
  obtain ⟨⟨σ, hσ⟩, hσ'⟩ := low_code hI o0' hD
  have hP := low_proper hI o0'
  rw [ht_code hI.2.2.2.1 f5 hG d3 d1' d2' hP ⟨_, st_dil one_pos (dil_one f2) (fun _ _ => rfl) c1 hσ⟩ (stp_dil one_pos (dil_one f2) hσ'), hpc] at ht
  have hon : Ox I.modulus f ↔ D.leave ∈ I.oneEdge := by
    rw [← show f o1 = D.leave from congrArg Chamber.leave f1]; exact edge_mem.symm
  have hoff := off_iff hI o hD
  have hw' : G ⟨ζ, hζ⟩ = w := by
    have h1 := rp_iff.1 hG ζ hζ
    rw [f2 (half_pt hζ), ← hw, fx_mem G hζ] at h1
    exact (OnePoint.coe_injective h1).symm
  have hstr : w ∈ I.openStrip := by
    have := (d3.2 ζ hζ).1
    rwa [rp_lc hG hζ, fx_mem G hζ, hw'] at this
  -- the word
  obtain ⟨xs, hxs⟩ : ∃ xs : ℕ → ℝ, Ox I.modulus f → Trc p s I E xs f (wd p s I (f o0) y) v ∧ TightWord v := by
    by_cases k : Ox I.modulus f
    · rcases hv with ⟨k1, -⟩ | ⟨-, k2, k3⟩
      · exact absurd (hon.1 k) (hoff.1 k1)
      · have h1 := trm_of f2 k2
        rw [f6] at h1
        obtain ⟨xs, h2⟩ := (trm_iff hI hE (fre_ne f5)).1 h1
        exact ⟨xs, fun _ => ⟨h2, k3⟩⟩
    · exact ⟨fun _ => 0, fun k' => absurd k' k⟩
  have hww : ww p s I f y v = v := by
    unfold ww
    by_cases k : Ox I.modulus f
    · exact ite_eq_left k
    · rw [ite_eq_right k, ← f6]
      rcases hv with ⟨-, k2⟩ | ⟨k1, -⟩
      · exact k2.symm
      · exact absurd (hoff.2 fun h => k (hon.2 h)) (not_disjoint_iff_nonempty_inter.2 k1)
  refine ⟨(((((β, E), (I.nearestBase A .right, I.nearestBase A .left)), (f, y)), ((v, xs), (L, Z))), ((G, T), ⟨ζ, hζ⟩)), hE, ⟨hL, hZ⟩,
    ⟨⟨hβ, hbas⟩, ⟨(chb_iff hpc (N78_CcdFin.ln_lin _ _) (N78_CcdFin.ln_lin _ _) (gap_code hβ s) f).1 f3, f5, (ptc_iff hI hβ o0' hbas f y).1 f4⟩, hxs, hG, ?_, ?_⟩, ht⟩
  · show value (rl L I.modulus (G ⟨ζ, hζ⟩)) = x
    rw [hw', rl_eq hL hstr]; exact hx
  · show r = (ww p s I f y v).mean p.q ζ + chi p.q * T ⟨ζ, hζ⟩ - (if s then p.d else 0) + AnnularCut.γ p * edx E I.modulus (G ⟨ζ, hζ⟩)
    rw [hww, hw', edx_eq hE, ← fx_mem T hζ, hT ζ hζ]; exact hr

/-- **From codes to the value.** -/
theorem of_cv (hI : I.marked) (o : HeldPath I A s) {x : ℂ} {r : ℝ} {c : Vc} (h : Cv p s I A x r c) : ChamberValueAt p I A s x r := by
  have o0' := o
  obtain ⟨A', o⟩ := o
  obtain ⟨⟨⟨⟨⟨β, E⟩, u, v'⟩, f, y⟩, ⟨v, xs⟩, L, Z⟩, ⟨G, T⟩, ⟨ζ, hζ⟩⟩ := c
  obtain ⟨hE, ⟨hL, -⟩, ⟨⟨hβ, hbas⟩, ⟨k1, f5, k2⟩, hxs, hG, hx, hr⟩, ht⟩ := h
  dsimp only at hE hL hβ hbas k1 f5 k2 hxs hG hx hr ht
  have hpc := pieces_code hI hβ o0' hbas
  have f3 : Cht I A s f := (chb_iff hpc (N78_CcdFin.ln_lin _ _) (N78_CcdFin.ln_lin _ _) (gap_code hβ s) f).2 k1
  have f4 : Pts I A s (ch f).enter (ext f) y := (ptc_iff hI hβ o0' hbas f y).2 k2
  set D := ch f with hDd
  have hD : D ∈ I.disks A s := f3.1
  obtain ⟨a, ha, he⟩ := exists_dil hD.2.1 (far_pole hI o hD) f3.2
  have he' := dil_symm ha he
  obtain ⟨c1, c2, c3⟩ := disk_facts hD (F := D.chart) fun _ _ => rfl
  have hcG : EqOn (localCoord (ext f)) (fx G) H := fun z hz => rp_lc hG hz
  have e1 : ∀ z ∈ H, localCoord (ext f) z = localCoord D.chart (a * z) := fun z hz => lc_dil he hz
  have d1 : DifferentiableOn ℂ (localCoord (ext f)) H := (c1.comp (f := fun z : ℂ => (a : ℂ) * z) (by fun_prop) fun z hz => mulH ha hz).congr e1
  have d2 : InjOn (localCoord (ext f)) H := fun z hz w hw e => by
    rw [e1 z hz, e1 w hw] at e
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') (c2 (mulH ha hz) (mulH ha hw) e)
  have d3 := ins_dil ha he c3
  obtain ⟨⟨σ, hσ⟩, hσ'⟩ := low_code hI o0' hD
  have ht' : HtF I (I.pieces A s).1 (I.pieces A s).2 (ext f) (fx T) := by
    rw [ht_code hI.2.2.2.1 f5 hG d3 (d1.congr hcG.symm) (d2.congr hcG) (low_proper hI o0') ⟨_, st_dil ha he (fun _ _ => rfl) c1 hσ⟩ (stp_dil ha he hσ'), hpc]
    exact ht
  have hτ : HeldTurn I (I.pieces A s).1 (I.pieces A s).2 D fun z => fx T ((a⁻¹ : ℝ) * z) :=
    ht_iff.2 (ht_dil (inv_pos.2 ha) he' (fun _ _ => rfl) d1 d3 ht')
  have hon : Ox I.modulus f ↔ D.leave ∈ I.oneEdge := edge_mem.symm
  have hoff := off_iff hI o hD
  have hword := word_of (p := p) hD.2.1 ha he f4
  have hv : ChamberWord p I A s D (wdil a (ww p s I f y v)) := by
    unfold ww
    by_cases k : Ox I.modulus f
    · rw [ite_eq_left k]
      obtain ⟨h1, h2⟩ := hxs k
      exact .inr ⟨not_disjoint_iff_nonempty_inter.1 fun k' => hoff.1 k' (hon.1 k), term_of ha he hword ((trm_iff hI hE (fre_ne f5)).2 ⟨xs, h1⟩), N78_Mug.tight_dil ha h2⟩
    · rw [ite_eq_right k]
      exact .inl ⟨hoff.2 fun h => k (hon.2 h), hword.symm⟩
  have hstr : G ⟨ζ, hζ⟩ ∈ I.openStrip := by
    have := (d3.2 ζ hζ).1
    rwa [rp_lc hG hζ, fx_mem G hζ] at this
  refine ⟨D, hD, _, hv, _, hτ, a * ζ, mulH ha hζ, G ⟨ζ, hζ⟩, ?_, ?_, ?_⟩
  · have h1 := rp_iff.1 hG ζ hζ
    rw [he (half_pt hζ), Function.comp, PocketExist.dilation_pt, fx_mem G hζ] at h1
    exact h1.symm
  · rw [← rl_eq hL hstr]; exact hx
  · rw [N78_Mug.mean_dil p.q _ ha hζ, ← edx_eq hE]
    have e2 : ((a⁻¹ : ℝ) : ℂ) * (a * ζ) = ζ := by
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
    show r = _ + chi p.q * fx T (((a⁻¹ : ℝ) : ℂ) * (a * ζ)) - _ + _
    rw [e2, fx_mem T hζ]; exact hr

end IGBlueprint.Lib.N78_Muc
