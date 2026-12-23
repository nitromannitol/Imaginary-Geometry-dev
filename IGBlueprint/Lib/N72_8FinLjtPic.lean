import IGBlueprint.Lib.N72_8FinLjtDefs
import IGBlueprint.Lib.N72_8FinLjtCut

/-!
# Node 72.8: `CutPickT`, from node 42.2

ADAPTED COPY of `Ljs.cutPickR_of`: first the walk through the landing, then the cuts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Good T Rec used72)
open IGBlueprint.Lib.N72_4Fin (rcd)
open IGBlueprint.Lib.N72_5Fin (Full WalkTests)
open Ljs (withOne one_ae old_listw lapT)
open Ljp (qb lastP lastP_meas lastP_eq over_disc cone_fin)

/-- Fewer times and a smaller cap serve as well. -/
theorem timeT_mono {p : ConeProfile} {S : WalkTests} {x : DiskPair} {B : Curve} {τ : ℝ} {A A' : Set ℝ} {K K' : Region} (hA : A' ⊆ A) (hK : ∀ z ∈ K', ∃ z' ∈ K, coneProjection z' = coneProjection z)
    (h : CutTimeT p S x B τ A K) : CutTimeT p S x B τ A' K' := by
  obtain ⟨l, hl, r, hr, h1, U, f, a, b, u, O, V, G, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, n, hn, hθ, h16, h17⟩ := h
  refine ⟨l, hl, r, hr, hA.trans h1, U, f, a, b, u, O, V, G, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, n, hn, hθ, fun z hz => ?_, h17⟩
  obtain ⟨z', hz', e⟩ := hK z hz
  obtain ⟨y, hy, hy1, hy2⟩ := h16 z' hz'
  exact ⟨y, hy, hy1, hy2.trans e⟩

/-- **`CutPickT`, from node 42.2.** -/
theorem cutPickT_of : N72_2Fin.Open42_2L → CutPickT := by
  intro h42 p hp
  obtain ⟨F, hF, h⟩ := old_listw h42 hp
  have := hF.to_subtype
  let A : F × (ℚ × ℚ × ℚ) × ℚ → Set ℂ := fun j => {w | pt w ∈ (fun z => coneProjection (j.1.1 (pt z))) '' qb j.2.1}
  obtain ⟨e, he⟩ := exists_surjective_nat (Option (F × (ℚ × ℚ × ℚ) × ℚ))
  let Y : Option (F × (ℚ × ℚ × ℚ) × ℚ) → Rec → ℝ := fun o => o.elim (fun _ => 0) fun j => lastP (A j) j.2.2
  have hY : ∀ o, Measurable (Y o) := fun o => by
    cases o with
    | none => exact measurable_const
    | some j => exact lastP_meas _ _
  refine ⟨fun n => Y (e n), fun n => hY _, fun S hS => ?_⟩
  have hS1 : Full (dual p.K) (withOne (dual p.K) S) := fun b u hb hu ha => (hS b u hb hu ha).and (one_ae (N72_4Fin.flow hp) hb hu ha)
  filter_upwards [h _ hS1, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good used72 hp)] with x k1 k2 hf hs d hd yc hyc hyn
  have hg := k2 hf
  have hdr := hd.rcd
  obtain ⟨ν, v1, v2, v3, v4⟩ := Lst.old_clock hg hdr
  obtain ⟨-, hBs, -, -, -, -, -, -, hN, -⟩ := hd.lap
  obtain ⟨a₀, a0', ya⟩ := exists_between hyc.1
  obtain ⟨b₀, yb', a2'⟩ := exists_between hyc.2
  have hIo : Icc a₀ b₀ ⊆ Ioo (-1) 0 := fun y hy => ⟨a0'.trans_le hy.1, hy.2.trans_lt a2'⟩
  have hneo : ∀ y ∈ Icc a₀ b₀, d.embed (realPt y) ≠ pt 0 := fun y hy => by
    refine N72_7Fin.old_ne hg hdr .right ?_
    rw [v4 y (hIo hy)]; exact ⟨_, Ioo_subset_Icc_self (v3 (hIo hy)), rfl⟩
  have hab : a₀ < b₀ := ya.trans yb'
  have o0 := hIo ⟨le_rfl, hab.le⟩
  have o1 := hIo ⟨hab.le, le_rfl⟩
  obtain ⟨f, hfF, r, hr, r2, r3, hcut⟩ := cut_existsT (E' := d.embed) ⟨ya, yb'⟩ hBs (v1.mono hIo) (v2.mono hIo) (fun y hy => v4 y (hIo hy)) (Lst.emb_cont hdr) (N72_6Fin.emb_inj hg hdr)
    (fun z hz => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hdr.1; exact h (mem_image_of_mem _ hz)) hyn
    (fun y y' h1 h2 h3 => by
      obtain ⟨e0, e1, r0, r1, r2, r3⟩ := over_disc hdr hN h2
      have r4 : e0 ∈ Icc a₀ b₀ := ⟨h1.trans r0.le, (r1.trans r2).le.trans h3⟩
      exact ⟨e0, ⟨r0, r1.trans r2⟩, Ory.half_of_disc (hneo e0 r4) (r3 e0 ⟨le_rfl, r1.le⟩)⟩) (v3 o1).1 (v3 o0).2
    (k1 hg d hdr .right (ν b₀) (v3 o1) (ν a₀) ⟨v2 o0 o1 hab, (v3 o0).2⟩)
  refine ⟨r, hr, a0'.trans r2, r3.trans a2', fun y₀ y₁ ay a1 yb => ?_⟩
  have ay' : a₀ < y₀ := r2.trans_le ay
  have yb1 : y₁ < b₀ := yb.trans_lt r3
  have a0 : -1 < y₀ := a0'.trans ay'
  have a2 : y₁ < 0 := yb1.trans a2'
  obtain ⟨b0, b1, c0, c1, c2, hD⟩ := over_disc hdr hN a1
  have hI : Icc b0 b1 ⊆ Ioo (-1) 0 := fun y hy => ⟨(a0.trans c0).trans_le hy.1, hy.2.trans_lt (c2.trans a2)⟩
  have hne : ∀ y ∈ Icc b0 b1, d.embed (realPt y) ≠ pt 0 := fun y hy => by
    refine N72_7Fin.old_ne hg hdr .right ?_
    rw [v4 y (hI hy)]; exact ⟨_, Ioo_subset_Icc_self (v3 (hI hy)), rfl⟩
  have m0 := hI ⟨le_rfl, c1.le⟩
  have m1 := hI ⟨c1.le, le_rfl⟩
  obtain ⟨i, b, hb, hK, ζ, hζ, hG, hC⟩ := hcut b0 b1 (ay'.trans c0) c1 (c2.trans yb1) fun y hy => Ory.half_of_disc (hne y hy) (hD y hy)
  obtain ⟨n, hn⟩ := he (some (⟨f, hfF⟩, i, b))
  have mζ : ζ ∈ Icc b0 b1 := ⟨hζ.1.le, (hζ.2.trans hb.2).le⟩
  have key : Y (e n) (rcd p x) = ζ := by
    rw [hn]
    refine lastP_eq hg hdr (hK.isClosed.preimage OnePoint.continuous_coe) ⟨(hI mζ).1, hζ.2⟩ ⟨⟨⟨(hI mζ).1.le, hG.1.1⟩, ?_⟩, fun y hy => hG.2 ⟨hy.1.2, ?_⟩⟩
    · obtain ⟨w, hw⟩ := cone_fin (d.embed (realPt ζ))
      exact ⟨w, by show pt w ∈ (fun z => coneProjection (f (pt z))) '' qb i; rw [← hw]; exact hG.1.2, hw.symm⟩
    · obtain ⟨w, hw, e1⟩ := hy.2
      show coneProjection (d.embed (realPt y)) ∈ (fun z => coneProjection (f (pt z))) '' qb i
      rw [← e1]; exact hw
  show ∃ n, Y (e n) (rcd p x) ∈ _ ∧ _
  refine ⟨n, ?_⟩
  simp only [key]
  refine ⟨⟨c0.trans hζ.1, (hζ.2.trans hb.2).trans c2⟩, fun j => ?_, fun τ hτ e1 => ?_⟩
  · have h1 : coneProjection (d.embed (realPt (ζ + j))) ∈ disc := by rw [Lst.cone_int hdr]; exact hD ζ mζ
    have h2 : d.embed (realPt (ζ + j)) ≠ pt 0 := fun h0 => by
      have h3 := Lst.cone_int hdr ζ j
      rw [h0, N72_5Fin.cone_zero, N72_5Fin.cone_cu (hne ζ mζ)] at h3
      exact Complex.exp_ne_zero _ (OnePoint.coe_injective h3).symm
    exact Ory.half_of_disc h2 h1
  · have h1 : τ = ν ζ := hBs (Ioo_subset_Icc_self hτ) (Ioo_subset_Icc_self (v3 (hI mζ))) (e1.trans (v4 ζ (hI mζ)))
    rw [h1]
    refine timeT_mono ?_ (fun z hz => ⟨z, hz, rfl⟩) hC
    rintro o ⟨ho, y, hy, e2⟩
    have hyI : y ∈ Icc a₀ b₀ := ⟨r2.le.trans hy.1.le, hy.2.le.trans r3.le⟩
    have h2 : o = ν y := hBs (Ioo_subset_Icc_self ho) (Ioo_subset_Icc_self (v3 (hIo hyI))) (e2.trans (v4 y (hIo hyI)))
    rw [h2]; exact ⟨v2 (hIo hyI) o1 (hy.2.trans r3), v2 o0 (hIo hyI) (r2.trans hy.1)⟩

end IGBlueprint.Lib.N72_8Fin.Ljt
