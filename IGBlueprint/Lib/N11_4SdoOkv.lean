import IGBlueprint.Lib.N11_4SdoPkt
import IGBlueprint.Lib.N11_4SdoWay
import IGBlueprint.Lib.N11_4SdcCar

/-! # Node 11.4, the end of a side: part 1, `OkStepV`

`okv_placed`: the clauses of `OKV` for a point of the arrival. `tidy_placed`: `TidyX`. `okStepV`: **part 1** for both walks, for every ordinary `k`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical NNReal

namespace IGBlueprint.Lib.N11_4Sdo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4ProtectedStroke (cont_zoom)
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {u : Curve × Curve} {m : Curve} {d : ChordData} {Dm : ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem dil_aim (e : End) (r : ℝ) : dilation r (e.turn (pt 0)) = e.turn (pt 0) := by
  cases e
  · show pt (_ * 0) = pt 0
    rw [mul_zero]
  · rw [show End.top.turn (pt 0) = pole from N17_2Ends.exchange_pt_zero]; rfl

/-- The common points of the two flanks. -/
theorem flanks_apart (P : PlacedW Φ x y u m d) {q : Sph} (h1 : q ∈ (flk Φ x y Φ.s).trace) (h2 : q ∈ x.trace) : q = pt 0 ∨ q = pole := by
  have hx : Middle x := P.mid.1
  rcases N9_3Fin.trace_split x h2 with h | h | h
  · exfalso
    rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
    · rw [flk_up hi, N10_7Fin.rim_trace] at h1
      exact N11_4Sgs.rim_not_half h1 (hx.2.2 h)
    · rw [flk_down hi] at h1
      exact disjoint_left.1 (P.first hi).2.1 h1 h
  · exact Or.inl (h.trans hx.1.1)
  · exact Or.inr (h.trans hx.1.2.1)

theorem tidy_placed (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (P : PlacedW Φ x y u m d) (Wy : WayV Φ x y u m) :
    TidyX Φ.J₁ (chd Φ x y u m (tid d)) := by
  refine ⟨⟨Wy.half, ?_, ?_⟩, Wy.run⟩
  · show Φ.J₁.e.turn (pt 0) ∉ _
    rw [B₁.at_]; exact Wy.aim
  · have key : ∀ t : Side, ∀ q ∈ (flk Φ x y t).trace, q ∈ (flk Φ x y t.opp).trace → q = pt 0 ∨ q = pole := fun t q h1 h2 => by
      by_cases h : t = Φ.s
      · subst h
        rw [flk_opp Φ x y (opp_ne _)] at h2
        exact flanks_apart P h1 h2
      · have h' : t.opp = Φ.s := by revert h; cases Φ.s <;> cases t <;> intro h <;> first | rfl | exact absurd rfl h
        rw [flk_opp Φ x y h] at h1
        rw [h'] at h2
        exact flanks_apart P h2 h1
    exact key .left

/-- **The clauses of `OKV`.** -/
theorem okv_placed (hk : 0 < Φ.k) (hp : Φ.p.valid) (G : Geo Φ) (BB₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (ok : Φ.OK Dm)
    (hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u) (P : PlacedW Φ x y u m d) (bd : d.bounded N₀ B₀) :
    OKV Φ.J₁ (.walk Φ.s) (chd Φ x y u m (tid d)) (rW Φ) N₀ B₀ := by
  obtain ⟨W, h, φ, V, c, z, b, S⟩ := drawn_placed G hp P
  have C := chart_v hk S
  have Wy := way_placed G BB₀ B₁ ok hb P
  have ho : d.w.ordered := placed_ord P
  have hy : Before Φ y := fun h => (P.first h).1
  have L0 := G.pos
  have eh : ht Φ = Φ.h Φ.b := ok.tied₁.deep.symm
  have eL : Φ.J₁.L = Φ.L := B₁.len
  have ee : Φ.J₁.e = Φ.b := B₁.at_
  have nr : ∀ (q : Sph) (ρ : ℝ), dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) q ∈ Φ.J₁.e.near ρ ↔ q ∈ Φ.b.near (Φ.h Φ.b + ρ) := fun q ρ => by
    rw [N11_4.zoom_mem_near, ee, eh]
  have hl : (zoomData Φ.J₁.e (ht Φ) d).launch = (zoomEnd Φ.J₁.e (ht Φ) m).finish := by
    have e1 : (zoomEnd Φ.J₁.e (ht Φ) m).finish = dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) m.finish :=
      N62_6Fin.finish_map' (cont_zoom _ _).continuousOn
    rw [e1, ← Wy.fin_eq, ← C.tip]; rfl
  obtain ⟨tl, tr, -⟩ := tidy_same hk ho
  refine ⟨⟨tr.2 C.zgood.1, C.zgood.2⟩, fun s => ⟨(tidy_length d.w s).trans (bd s).1, fun r hr => ?_⟩, C.tip, ?_, ?_, Wy.behind.central, Wy.behind.crossing,
    Wy.behind.first, flanks_b G B₁ ok hb hy P.mid, C.region, fun s => ?_, ?_, fun s v hv hN => ?_, fun v hv h0 => ?_, fun a₀ b₀ hab hW => ?_,
    Wy.simple, ?_, Wy.tip_off, ?_, Wy.behind.center⟩
  · show |(tidy d.w).cum s r| ≤ _
    rw [tidy_cum ho]; exact (bd s).2 r hr
  · show (zoomData Φ.J₁.e (ht Φ) d).launch ∈ (Φ.J₁.edgePiece Φ.s).F.box.v
    rw [hl]; exact Wy.tip_v
  · show dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) d.goal = _
    rw [C.goal, ee]; exact dil_aim _ _
  · show bank d.f s ⊆ (flk Φ x y (arriveSide Φ.J₁.e s)).trace ∪ _
    rw [ee]; exact C.banks s
  · obtain ⟨O, O1, O2, O3⟩ := Wy.behind.inner
    rw [← hl] at O3
    obtain ⟨q, q1, q2⟩ := mem_closure_iff.1 (image_closure_of_launch C.zgood) O O1 O3
    exact ⟨q, q2, O2 q1⟩
  · have hN' : d.f (realPt v) ∈ Φ.b.near (Φ.h Φ.b - 20 * Φ.L) := by
      have := (nr _ _).1 hN
      rwa [eL, ← sub_eq_add_neg] at this
    exact readings_v hk ho S L0 hb hy ok.clear hv hN'
  · obtain ⟨t, h1, h2⟩ := tidy_jump ho hv h0
    refine ⟨t, h1, fun h3 => h2 ?_⟩
    filter_upwards [h3] with r hr
    change (tidy d.w).cum t r = (tidy d.w).cum t |v| at hr
    rwa [tidy_cum ho, tidy_cum ho] at hr
  · have hN' : ∀ v ∈ Ioo a₀ b₀, d.f (realPt v) ∈ Φ.b.near (Φ.h Φ.b - 20 * Φ.L) := fun v hv => by
      have := (nr _ _).1 (win_sub (eL ▸ L0) (hW v hv))
      rwa [eL, ← sub_eq_add_neg] at this
    obtain ⟨v, hv, h1⟩ := P.thin (20 * Φ.L) (by linarith) (by rw [show Φ.D - 2 * (20 * Φ.L) = Φ.D - 40 * Φ.L by ring]; exact ok.clear) a₀ b₀ hab
      (fun v hv => by rw [ee, eh]; exact hN' v hv)
    refine ⟨v, hv, h1.elim Or.inl fun h2 => ?_⟩
    by_cases h3 : d.f (realPt v) ∈ ⋃ t, (flk Φ x y t).trace
    swap
    · exact Or.inr h3
    have own : d.f (realPt v) ∉ (flk Φ x y Φ.s).trace := fun h => h2 (flat_b (x := x) hb hy (by linarith) ⟨h, hN' v hv⟩)
    rw [flk_union] at h3
    have hx : Middle x := P.mid.1
    rcases N9_3Fin.trace_split x (h3.resolve_left own) with h4 | h4 | h4
    · exact Or.inl fun h5 => disjoint_left.1 Wy.off h5 h4
    · refine (h2 ?_).elim
      show d.f (realPt v) ∈ _
      rw [h4, hx.1.1]; exact ChartChoice.zero_mem_closure_ray _
    · refine (h2 ?_).elim
      show d.f (realPt v) ∈ _
      rw [h4, hx.1.2.1]; exact ChartChoice.pole_mem_closure_ray _
  · show (way u m).start ∉ half
    rw [Wy.start]
    cases Φ.a
    · rintro ⟨w, hw, e⟩
      rw [show w = 0 from OnePoint.coe_injective e] at hw
      exact lt_irrefl _ (show (0:ℝ) < (0:ℂ).im from hw)
    · rw [show End.top.turn (pt 0) = pole from N17_2Ends.exchange_pt_zero]
      rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e
  · show d.goal ∉ (way u m).trace
    rw [C.goal]; exact Wy.aim

/-- **Part 1**, for both walks. -/
theorem okStepV {i : Bool} {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) : OkStepV i k p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL A hA J₀ J₁ BB₀ B₁ s bx
  let σ : Side := if i then s else s.opp
  let w : ℝ := if i then (endB i).wallValue (p.wall s) else -(endB i).wallValue (p.wall s)
  have w0 : 0 < w := by
    show 0 < if i then _ else _
    unfold N11_4Sde.Boxed at bx
    split_ifs at bx ⊢
    · exact bx
    · linarith
  refine ⟨80 * L, fun t => if t = σ then w - 2 else avoid k, fun t => if t = σ then -2 else avoid k, fun t => if t = σ then w - 2 else avoid k, fun t => ?_, ?_⟩
  · show -2 < if t = σ then w - 2 else avoid k
    split_ifs
    · linarith
    · exact N9_4.conj_avoid_gt hk
  intro C D D₀ D₁ Φ ok N₀ B₀ x y u m d P bd
  have G : Geo Φ := N11_4Sdc.geo_of (Φ := Φ) hA.used.1.redraw.1 BB₀ B₁ le_rfl ok
  have hk0 : 0 < Φ.k := hk.1
  have hy : Before Φ y := fun h => (P.first h).1
  have Wy := way_placed G BB₀ B₁ ok bx P
  refine ⟨okv_placed hk0 hp G BB₀ B₁ ok bx P bd, tidy_placed B₁ P Wy, fun R hR hc => ?_, Wy.behind.slit, ray_b G B₁ ok bx hy⟩
  obtain ⟨W, h, φ, V, c, z, b, S⟩ := drawn_placed G hp P
  have := reads_v hk0 (placed_ord P) S hR hc
  rw [show Φ.J₁.e = Φ.b from B₁.at_, show ht Φ = Φ.h Φ.b from ok.tied₁.deep.symm]
  exact this

/-- The assembly of a side with part 1 proved: what remains are the part of the ends without a box and part 2. -/
theorem arrPart_of_good {i : Bool} {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h0 : StayStep i k p) (h2 : GoodStepV i k p) :
    N11_4Sde.ArrPart N11_4Gek.AdmUsedK i k p :=
  arrPart_of_stepsV hk ⟨h0, okStepV hk hp, h2, N11_4Sdc.carryStepW i k p⟩

end IGBlueprint.Lib.N11_4Sdo
