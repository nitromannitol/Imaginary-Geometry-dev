import IGBlueprint.Lib.N11_4SdpStr
import IGBlueprint.Lib.N11_4SdpLnc
import IGBlueprint.Lib.N11_4GekTop

/-!
# Node 11.4, the departure of a walk: the assembly

`depPart_of_steps`: `N11_4Sde.DepPart AdmUsedK i k p`, for both walks, from the open steps of `N11_4SdpDefs`.
`MeetStep` (`N11_4SdpDefs`) is false and not used: `N11_4SdpRec` reads from the record of the middle whether the lane meets the box.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.R11w

/-- The site of the box of a walk. -/
theorem site_of {p : Profile} {L : ℝ} {A : Scheme} (hA : N11_4Gek.AdmUsedK p L A) {e : End} {J : Junction} (hJ : Strand.Based p L A e J)
    {s : Side} (hs : e.wallValue (p.wall s) ≠ 0) : Rom.Site J (.walk s) := by
  have al : J.allows (.walk s) := by
    show J.e.wallValue (J.p.wall s) ≠ 0
    rw [hJ.at_, hJ.prof]; exact hs
  refine ⟨hJ.ok, ?_, ?_, by simp, al, ⟨s, al⟩, hJ.mid, hJ.edge⟩
  · rw [hJ.lab, hJ.prof, hJ.at_, hJ.len]; exact hA.kept.1.guarded e
  · rw [hJ.lab, hJ.prof, hJ.at_, hJ.len]; exact hA.2 e

/-- **`DepPart` for the walk `i` from the open steps.** -/
theorem depPart_of_four {i : Bool} (hK : CarryStep i) (hFr : FrontStep) (hLi : LineStep) (hC : CompareStep)
    {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) : DepPart N11_4Gek.AdmUsedK i k p := by
  filter_upwards [eventually_ge_atTop (64 : ℝ)] with L hL A hA J₀ J₁ B₀ B₁ s
  have L0 : 0 < L := by linarith
  have val : ∀ e, (A e).valid p e L := hA.used.1.redraw.1
  obtain ⟨n, B, R, hR, hcar⟩ := hK k hk p hp h1 s
  have car : ∀ (C : Copy A) (D D₀ D₁ : ℝ), 80 * L ≤ D → p.clearEnds (D - 40 * L) →
      ∃ G, Carried (⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩ : Strand A) n B R G := fun C D D₀ D₁ hD hcl => by
    obtain ⟨G, g1, g2, g3⟩ := hcar A L D C J₀ J₁ D₀ D₁ L0 val (by linarith) hcl
    exact ⟨G, hR, g1, g2, g3⟩
  by_cases hb : N11_4Sde.Boxed i (endA i) (p.wall s)
  · have hs : (endA i).wallValue (p.wall s) ≠ 0 := by
      unfold N11_4Sde.Boxed at hb
      split_ifs at hb
      · exact hb.ne'
      · exact hb.ne
    have st := site_of hA B₀ hs
    have hL' : 64 ≤ J₀.L := by rw [B₀.len]; exact hL
    have hr : ∀ t, -2 < rdg k i s (p.wall s) t := fun t => by
      unfold rdg
      split_ifs
      · have : 0 < wv i (endA i) (p.wall s) := by
          unfold N11_4Sde.Boxed at hb; unfold wv
          split_ifs at hb ⊢
          · exact hb
          · exact lt_max_of_lt_right (by linarith)
        linarith
      · exact N9_4.conj_avoid_gt hk
    obtain ⟨N, H, M₀, c, ν, cl, bx⟩ := boxd_of hC hL' st hk hr (n + 1) (2 + |B| + |avoid k|)
    have hM : 0 < max (3 * M₀) (1 / (c * Real.exp (-M₀))) := lt_max_iff.2 (Or.inl (by linarith [bx.posM]))
    refine part_of_found (Dm := 80 * L) (ρ := fun ε => 40 * L + |cl ε|) hM fun C D D₀ D₁ ok => ?_
    obtain ⟨G, Kr⟩ := car C D D₀ D₁ ok.deep ok.clear
    exact box_found hFr laneStep ⟨hk, B₀, ok, geo_of val B₀ B₁ le_rfl ok, hb⟩ (by have := ok.deep; show 40 * L < D; linarith) Kr bx
  · refine part_of_found (Dm := 80 * L) (ρ := fun _ => 40 * L) one_pos fun C D D₀ D₁ ok => ?_
    obtain ⟨G, Kr⟩ := car C D D₀ D₁ ok.deep ok.clear
    exact wall_found hLi hk (geo_of val B₀ B₁ le_rfl ok) (by have := ok.deep; show 40 * L < D; linarith) ok.clear hb Kr

/-- The same with `MeetStep`, which is false and not used; for the files which call it so. -/
theorem depPart_of_steps {i : Bool} (hK : CarryStep i) (hFr : FrontStep) (hLi : LineStep) (hC : CompareStep) (_ : MeetStep)
    {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) : DepPart N11_4Gek.AdmUsedK i k p :=
  depPart_of_four hK hFr hLi hC hk hp h1

end IGBlueprint.Lib.N11_4Sdp
