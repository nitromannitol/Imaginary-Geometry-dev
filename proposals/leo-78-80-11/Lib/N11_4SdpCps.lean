import IGBlueprint.Lib.N11_4SdpFlk
import IGBlueprint.Lib.N11_4SdpDes
import IGBlueprint.Lib.N11_4RdpCmp

/-!
# Node 11.4, the departure of a walk: `CompareStep`

`body_walk`: the design of a walk with the alternative chord named, and with room after the rear segments beside a middle which follows its
longer tube. `compareStep`: the comparison of 11.3 with it, and the lower bound of the crossing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Ext IGBlueprint.Lib.N11_3Rmu
open IGBlueprint.Lib.N11_4Wlk (twin twinChord twin_fit twin_chd twin_key twin_zoomed twin_depCut twin_depFlank walkFlankStep)
open IGBlueprint.Lib.N11_4Rdp (DesignBody local_of_body geometry_of_body)
open IGBlueprint.Lib.N14_1FinTrcRom (beyondU)

/-- **The design of a walk, with room beside a long middle.** -/
theorem body_walk {J : Junction} {s : Side} (hL : 64 ≤ J.L) (hs : R11w.Rom.Site J (.walk s)) {r : Side → ℝ} (hr : ∀ s, -2 < r s)
    (N₀ : ℕ) (B₀ : ℝ) :
    ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate), Measurable alt ∧
        DesignBody beyondU J (.walk s) r N₀ B₀ N B δ H alt core gate ∧
        ∀ x : DepChord, x.OK J (.walk s) r N₀ B₀ → LongSide J s x → ∀ u, (J.box (.walk s)).F.rear u →
          beyondU (J.box (.walk s)).F.outer (alt (x.key J)).reverse (r ∘ Side.opp) δ u := by
  have hJ := hs.ok
  obtain ⟨hd, P, Z, γ, hP, hγ, hF⟩ := walkFlankStep J hJ s hs.allows (hs.edge s hs.allows)
  let X : DepChord → Prop := fun x => ∃ y : DepChord, y.OK J (.walk s) r N₀ B₀ ∧ x = twinChord J y
  let Y : DepChord → Prop := fun x => ∃ y : DepChord, y.OK J (.walk s) r N₀ B₀ ∧ LongSide J s y ∧ x = twinChord J y
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, h, hroom⟩ := Rr.design_named (twin_fit hJ hs.allows) hd hP hγ hr
    (N₀ := N₀) (B₀ := B₀) (X := X) (Y := Y) (by rintro _ ⟨y, ok, rfl⟩; exact ⟨twin_chd ok, hF r N₀ B₀ y ok⟩)
    fun r₀ K₁ U₀ S D ε => by
      obtain ⟨δ, hδ, h⟩ := Rr.rear_room (J := twin J s) (n := 12) hL (Rr.spot_walk hs) (Hi := Rr.HiW J s) (Lo := Rr.LoW J s) Rr.HiW_closed Rr.LoW_closed
        (Rr.HiW_near hJ.pos) (Rr.HiW_LoW hJ.pos) D (X := Y) (by rintro _ ⟨y, ok, hl, rfl⟩ t p hp; exact Rr.bars_bad hs ok hl (hF r N₀ B₀ y ok).facts t hp)
        (by rintro _ ⟨y, ok, hl, rfl⟩ t; exact Rr.side_walk hs D ok hl (hF r N₀ B₀ y ok).facts t) r ε
      exact ⟨δ, hδ, fun x _ hy hk U a b ℓ hU ha u hu => h x hy hk U a b ℓ hU ha u hu⟩
  refine ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, fun x ok => ?_, fun x ok hl u hu => ?_⟩
  · have h1 := h _ ⟨x, ok, rfl⟩
    unfold Rr.Design1 at h1
    rw [twin_key, twin_zoomed, twin_depCut] at h1
    simp only [twin_depFlank] at h1
    obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b, c, d, e⟩ := h1
    exact ⟨⟨a1, a2, a3, a4, a5, fun k => absurd k (by simp), a6⟩, b, c, d, e⟩
  · have h1 := hroom _ ⟨x, ok, rfl⟩ ⟨x, ok, hl, rfl⟩ u hu
    rwa [twin_key] at h1

/-- **`CompareStep`.** -/
theorem compareStep : CompareStep := by
  intro J s hL hs k hk r hr N₀ B₀
  have hJ := hs.ok
  obtain ⟨N₁, B₁, δ, H₁, hB₁, hδ, hH₁, alt, core, gate, hm, hb, hrear⟩ := body_walk hL hs hr N₀ B₀
  obtain ⟨N, B, H, hB, hH, hv, h⟩ := local_of_body hJ hs.allows hB₁ hδ hH₁ (geometry_of_body hJ hs.allows hb)
  obtain ⟨p, M, hp, hM, -, hd⟩ := n11_3WU k δ B H hk hδ hB hH N r hr _ hv (R11w.Crl.launch_far hv (hJ.models.edgeInner J.h s hs.allows))
  refine ⟨N, B, δ, H, p * Real.exp (-M), hB, hδ, hH, by positivity, hv, alt, fun k i z => (alt k).f (gate k i z), hm, fun x ok => ?_⟩
  obtain ⟨A, a1, a2, a3, a4, -, a6⟩ := h x ok
  refine ⟨A, a1, a2, a3, a4, (a1.1.2.2.2.1 true).1, a6, fun hl => ?_⟩
  exact (N11_4Rdp.front_cross (valid_of_boxValid hv) hd a1 a4).2 fun c u hu _ => by
    rw [a3]; exact hrear x ok hl u hu

end IGBlueprint.Lib.N11_4Sdp
