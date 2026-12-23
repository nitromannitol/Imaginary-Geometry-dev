import IGBlueprint.Lib.N50_2FinMet
import IGBlueprint.Lib.N50_2FinSte
import IGBlueprint.Lib.N15_7FinGap

/-!
# Node 50.2: the disks behind the common disk are terminal cells

`Bbd.cell_piece`: the part of the path in the image of a late lens is the image of its chord. `late_cell`: hence the image of a late lens is a
terminal cell (`Cell`) of the host.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clk ofFun_reparam)
open IGBlueprint.Lib.N48_4Fin (exch_closure lens_point i0 i1)

local notation "I" => unitInterval

theorem exch_bij : BijOn exchange half half :=
  ⟨fun _ h => exch_half h, fun x _ y _ e => by rw [← N3_2.exchange_exchange x, e, N3_2.exchange_exchange], fun y hy => ⟨exchange y, exch_half hy, N3_2.exchange_exchange y⟩⟩

namespace Bbd
variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {Z : Side → Set ℝ} {u w : Side → Lens → ℝ}
    {P : Side → ℝ → ℝ} {Φ : SphereMap} {H : Wls a c T B φ S Z u w P} {V l : Lens}
    {M : Pct Φ H V} {Z' : BankPair} {ψ : Side → ℝ → ℝ} {X' : Curve} {χ : ℝ → ℝ} (N : Bbd M Z' ψ X' χ)
include N

theorem cell_piece (hl : l ∈ lateT T φ V) : (cham Φ l).piece X' = (B l).map (Φ ∘ l.chart ∘ exchange) := by
  have hT := hl.1
  have hB := H.run.toBase
  set p := χ (Real.sigmoid (φ l 0)) with hp
  set q := χ (Real.sigmoid (φ l 1)) with hq
  have hm : ∀ v ∈ I, Real.sigmoid (φ l v) ∈ Icc (Real.sigmoid (φ V 1)) 1 := fun v hv => M.late_time hl hv
  have hsm : StrictMonoOn (fun v => χ (Real.sigmoid (φ l v))) I := fun x hx y hy hxy =>
    N.path.mono (hm x hx) (hm y hy) (Real.sigmoid_strictMono (hB.mono l hT hx hy hxy))
  have hpq : p < q := hsm i0 i1 one_pos
  have hdq : 0 < q - p := sub_pos.2 hpq
  -- the clock of the lens
  have hsurj : ∀ y ∈ Icc p q, ∃ v ∈ I, χ (Real.sigmoid (φ l v)) = y := fun y hy => by
    obtain ⟨r, hr, rfl⟩ := N.path.surj ⟨(N.path.maps (hm 0 i0)).1.trans hy.1, hy.2.trans (N.path.maps (hm 1 i1)).2⟩
    obtain ⟨v, hv, rfl⟩ := H.tile hT ⟨(N.path.mono.le_iff_le (hm 0 i0) hr).1 hy.1, (N.path.mono.le_iff_le hr (hm 1 i1)).1 hy.2⟩
    exact ⟨v, hv, rfl⟩
  have hc : Clk fun v => (χ (Real.sigmoid (φ l v)) - p) / (q - p) := by
    refine ⟨fun x hx y hy hxy => div_le_div_of_nonneg_right (sub_le_sub_right (hsm.monotoneOn hx hy hxy) _) hdq.le, fun v hv => ⟨?_, ?_⟩, fun y hy => ?_⟩
    · exact div_nonneg (sub_nonneg.2 (hsm.monotoneOn i0 hv hv.1)) hdq.le
    · exact (div_le_one hdq).2 (sub_le_sub_right (hsm.monotoneOn hv i1 hv.2) _)
    · obtain ⟨v, hv, e⟩ := hsurj (p + (q - p) * y) ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
      refine ⟨v, hv, ?_⟩
      show (χ (Real.sigmoid (φ l v)) - p) / (q - p) = y
      rw [e]; field_simp; ring
  show X'.part (X'.firstTime {Φ l.exit}) (X'.firstTime {Φ l.entry}) = _
  rw [(N.firsts hl).1, (N.firsts hl).2]
  refine (ofFun_reparam (g := fun s => X'.run (p + (q - p) * s)) ((N17_2Window.continuous_run X').comp (by fun_prop)).continuousOn hc fun v hv => ?_).symm
  show X'.run (p + (q - p) * ((χ (Real.sigmoid (φ l v)) - p) / (q - p))) = Φ (l.chart (exchange ((B l).run v)))
  rw [show p + (q - p) * ((χ (Real.sigmoid (φ l v)) - p) / (q - p)) = χ (Real.sigmoid (φ l v)) by field_simp; ring, N.path.run _ (hm v hv),
    ← H.run.stp_lens hT hv]
  rfl

end Bbd

variable {d : Host} {Λ : ℂ → ℂ} {j : ℤ} {T : Set Lens} {θ : Lens → I → ℝ} {Q : Lens → ℝ → ℝ} {φ : Lens → ℝ → ℝ} {S' : ℝ → ℂ} {Z : Side → Set ℝ}
  {u w : Side → Lens → ℝ} {P : Side → ℝ → ℝ} {l : Lens}

/-- **The image of a late lens is a terminal cell.** -/
theorem late_cell (hc : d.clean) (S : Site d) (L : Lns d T θ Q) (h : Lam (Mh d) Λ) {H : Wls (wA d) (wP d) T (chdL d) φ S' Z u w P}
    (M : Pct (lamMap h j) H d.V) (hO : OverD (Mh d) (H.lateK d.V)) (hl : l ∈ lateT T φ d.V)
    (hp : (cham (lamMap h j) l).piece (pth d) = (chdL d l).map (lamMap h j ∘ l.chart ∘ exchange)) : Cell d (cham (lamMap h j) l) := by
  have F := L.fact l hl.1
  have hv := F.walls.1.1
  have hcpt := L.lnu.cpt l hl.1
  have e1 : EqOn (d.inC ∘ coverIn d.q ∘ (lamMap h j ∘ l.chart ∘ exchange)) (l.chartAt d.u ∘ exchange) (closure half) := fun y hy => by
    have hy' := exch_closure hy
    obtain ⟨h1, -⟩ := lens_point hv hcpt hy'
    have h2 : l.chart (exchange y) ∈ H.lateK d.V := H.late_cl M.mem hl.1 hl.2 (hv.2.2.2.1.mapsTo hy')
    show d.inC (coverIn d.q (lamMap h j (l.chart (exchange y)))) = l.chartAt d.u (exchange y)
    rw [chart_cl hv hcpt d.u hy']
    have h1 : l.chart (exchange y) = pt (N29_5Fin.pk (unpack (l.chart (exchange y)))) := h1.symm
    rcases hO _ h2 with h3 | ⟨w, h3, h4⟩
    · exact absurd (h1.symm.trans h3) (pk_ne _)
    · have h5 : unpack (l.chart (exchange y)) = w := by rw [h3]; exact N29_5Fin.unpack_pk w
      rw [h5, h3]
      exact (lam_cover hc S h j h4).1
  have hU : (lamMap h j ∘ l.chart ∘ exchange) '' half = lamMap h j '' l.room := by
    have h1 : l.chart '' half = l.room := by
      have h2 := (N38_1Fin.frontier_strip (M.strip l hl))
      refine Subset.antisymm (image_subset_iff.2 hv.2.1) ?_
      rintro _ ⟨v, hv1, rfl⟩
      obtain ⟨y, hy, e⟩ := hv.1.2.2.1.surjOn (show pt v ∈ onSphere l.dom from ⟨v, hv1, rfl⟩)
      refine ⟨y, hy, ?_⟩
      obtain ⟨h3, -⟩ := lens_point hv hcpt (subset_closure hy)
      rw [← h3, show unpack (l.chart y) = v from OnePoint.coe_injective e]
    rw [show lamMap h j ∘ l.chart ∘ exchange = (lamMap h j ∘ l.chart) ∘ exchange from rfl, image_comp, exch_bij.image_eq, image_comp, h1]
  refine ⟨l, F.walls, F.scaled, F.ord, F.low, _, N15_7Fin.chart_exchange (M.strip l hl), e1, ?_, ?_⟩
  · have h1 : BijOn (l.chartAt d.u ∘ exchange) half (onSphere (l.window d.u)) := F.chart.1.1.2.2.1.comp exch_bij
    have h2 := h1.congr fun y hy => (e1 (subset_closure hy)).symm
    show BijOn (d.inC ∘ coverIn d.q) (lamMap h j '' l.room) _
    rw [← hU]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; exact h2.mapsTo hy
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ e
      rw [h2.injOn hy hy' e]
    · intro z hz
      obtain ⟨y, hy, e⟩ := h2.surjOn hz
      exact ⟨_, ⟨y, hy, rfl⟩, e⟩
  · show (cham (lamMap h j) l).piece (pth d) = (jointGraph ((d.K, criticalPair d.K), fldL d l)).map _
    rw [F.joint]; exact hp

end IGBlueprint.Lib.N50_2Fin
