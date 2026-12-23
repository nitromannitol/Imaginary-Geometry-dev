import IGBlueprint.Lib.N11_4SglDefs
import IGBlueprint.Lib.N11_4SdgTop
import IGBlueprint.Lib.N11_4SgsOff

/-! # Node 11.4, the walk side: `GoodStepW` over the corrected text `LawStepP`

`pole_off`: the end of a pass of `BedOf` is not in the half-plane. `goodStepW`: **`GoodStepW` from `EnvStep`, `SeeStep`, `OffStep`, `DetStep`, `CodeStep`,
`LawStepP`**, as in `N11_4SdgTop`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sdp (goodV mem_goodV pre_good)
open IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ}

/-- The end of a pass beside a middle is not in the half-plane. -/
theorem pole_off {x y : Curve} {w : Wall} {φ : SphereMap} (hx : x ∈ Φ.mids false) (B : BedOf Φ x y w φ) : φ pole ∉ half := by
  obtain ⟨T, hT, -⟩ := exists_disk hx.1 Φ.s
  cases hi : Φ.i
  · obtain ⟨a, v, Be, -, rfl⟩ := B.down hi
    have hS := (side1_incident ⟨Be.chord.1, Be.chord.2.2, Be.off⟩ Be.simple Be.chord.2.1).2
    have h1 : (pch Φ.s x ∘ (incident a Φ.s.opp.sign).chart ∘ exchange) pole = pch Φ.s x (N12_2Fin.bp Φ.s 0) := by
      show pch Φ.s x ((incident a Φ.s.opp.sign).chart (exchange pole)) = pch Φ.s x (realPt (Φ.s.sign * 0))
      rw [N6_3.exchange_pole, hS.ends.1, mul_zero, realPt_zero]
    rw [h1]
    exact N11_4Sgs.rim_not_half (N11_4Sgs.disk_rim hx.1 le_rfl)
  · obtain ⟨-, rfl⟩ := B.up hi
    rw [show pch Φ.s x pole = pole from hT.inf]
    exact N17_2Comp.pole_not_mem_half

section
variable {T : Set ((View × (Curve × Curve)) × Curve)} {G₀ : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {κ₀ : Kernel (View × Curve) Curve}

theorem laws (X : Bed Φ T G₀ w φ κ₀) (O : OffStep) (L : LawStepP) (hk : ordinary Φ.k) (hp : Φ.p.valid)
    (G : Geo Φ) (hD : 40 * Φ.L < Φ.D) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (ok : Φ.OK Dm)
    (hb : Boxed Φ.i Φ.b Φ.u) (x : Curve) (hx : x ∈ Φ.mids false) :
    ∀ᵐ y ∂Φ.pre x, (∀ᵐ z ∂Φ.law₁ x y, ((Φ.view x y, z.1), z.2) ∈ goods Φ T (goodV Φ G₀) w φ) ∧
      Φ.law₂ x y = Φ.law₁ x y ⊗ₘ (((κ₀.comap rd meas_rd).map (zoomEnd Φ.J₁.e (-(ht Φ)))).comap
        (fun z : (Curve × Curve) × Curve => ((Φ.view x y, z.1), z.2)) (by fun_prop)) := by
  have := X.fin
  obtain ⟨bT, bB, bv⟩ := box_ok B₁ hb
  obtain ⟨hh, hg⟩ := gt_eq B₁ ok hb
  filter_upwards [X.law x hx, X.see x hx, pre_good G x] with y ⟨g1, g2⟩ ⟨aS, g3⟩ ⟨hy, hd⟩
  have hv : Φ.view x y ∈ goodV Φ G₀ := mem_goodV G hD hx hy hd g1
  have B := X.bed x y g1 hx hy hd
  obtain ⟨L1, L2⟩ := L Φ hk (sd Φ) (w (Φ.view x y)) (φ (Φ.view x y)) B.valid B.cht (by rw [B.zero]; exact tip_off _) (pole_off hx B) bT bB bv
    (O Φ Dm hp G B₁ ok hb x y _ _ hx hy B)
  rw [← g2] at L1 L2
  have off : ∀ᵐ c ∂Φ.run x y, Φ.Mid y c → Disjoint (Φ.path c).trace (Φ.V Φ.b) :=
    g3.mono fun c h hc => path_off G B₀ hy hb (X.seen x y _ _ hx hy hd (h hc)) rfl
  exact ⟨good_ae G hg X.anaT X.anaC hv aS g3 off L1, good_law G hg hh B₁.at_ hb aS off κ₀
    (L2 (κ₀.comap (Prod.mk (Φ.view x y)) measurable_prodMk_left) inferInstance fun P c z b d U => X.ker _ hv P c z b d U)⟩

end

/-- **`GoodStepW` from its six parts**, with the corrected part 6, for both walks. -/
theorem goodStepW {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (E : EnvStep) (S : SeeStep) (O : OffStep)
    (D : DetStep) (C : CodeStep) (L : LawStepP) : GoodStepW i k p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₀ hL A hA J₀ J₁ hB₀ hB₁ s hb
  refine ⟨80 * L₀, fun Cp D' D₀ D₁ => ?_⟩
  intro Φ ok
  have hv : ∀ e, (A e).valid Φ.p e Φ.L := hA.used.1.redraw.1
  have G : Geo Φ := N11_4Sdc.geo_of hv hB₀ hB₁ le_rfl ok
  have hD : 40 * Φ.L < Φ.D := by
    have h2 : 80 * L₀ ≤ D' := ok.deep
    show 40 * L₀ < D'
    linarith
  obtain ⟨T, G₀, w, φ, κ₀, X⟩ := exists_bed (Φ := Φ) E S D C hk hp h1 G hD hB₁ ok hb
  have := X.fin
  exact ⟨κ₀.comap rd meas_rd, goods Φ T (goodV Φ G₀) w φ, inferInstance, X.anaT.inter (X.anaC.preimage meas_rd),
    laws X O L hk hp G hD hB₀ hB₁ ok hb, X.place hk hB₁.at_⟩

end IGBlueprint.Lib.N11_4Sgl
