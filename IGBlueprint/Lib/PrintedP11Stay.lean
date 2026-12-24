import IGBlueprint.S28Graph
import IGBlueprint.Lib.N34_4TwoSeed

/-!
# IV 1.7 in the whole plane: two flow lines from distinct points do not separate after merging

arXiv 1302.4738v2, Theorem 1.7 (ii) and (ii) of the statement after Proposition 3.5, for two lines from
distinct interior points in the whole plane. The contact rule at every meeting (`two_seed_rule`) gives that
a common incoming piece has a common outgoing piece, and `no_split_of_rule` carries the common piece to all
later times.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_4

/-- If `a` and `b` leave the pair of times `(s, t)` along a common piece, then the common piece
from `(s, t)` reaches every later time of `a` and every later time of `b`. -/
def StayTogether (a b : Passage) : Prop :=
  ∀ s t, a.sameOut b s t →
    (∀ T ∈ a.I, ∃ u ∈ a.I, ∃ v ∈ b.I, T ≤ u ∧ s < u ∧ t < v ∧ a.piece s u = b.piece t v) ∧
    (∀ T ∈ b.I, ∃ u ∈ a.I, ∃ v ∈ b.I, T ≤ v ∧ s < u ∧ t < v ∧ a.piece s u = b.piece t v)

private theorem contRule_of_meetAt {k : ℝ} {a b : Passage} (ha : Tame a) (hb : Tame b)
    (h : MeetRuleAt k a b) : ContRule a b := by
  intro s t hp hin
  obtain ⟨A, B, hA, hB, ea, eb, -, hrule, -⟩ := h s t hp.2.2
  have pa : ∀ u v, A.piece u v = a.piece u v := fun u v => by unfold Passage.piece; rw [ea]
  have pb : ∀ u v, B.piece u v = b.piece u v := fun u v => by unfold Passage.piece; rw [eb]
  have hin' : A.sameIn B s t := by
    unfold Passage.sameIn at hin ⊢
    simpa only [ha.all, hb.all, hA.all, hB.all, pa, pb] using hin
  obtain ⟨u, hu, v, hv, hsu, htv, hagree⟩ := (hrule hin').2
  exact (sameOut_congr ha hb hA hB ea eb s t).1 ⟨u, hu, v, hv, hsu, htv, hagree.1⟩

private theorem stayTogether_of_contRule {a b : Passage} (ha : Tame a) (hb : Tame b)
    (hab : ContRule a b) (hba : ContRule b a) : StayTogether a b := by
  intro s t hout
  refine ⟨no_split_of_rule ha hb hab s t hout, fun T hT => ?_⟩
  have hout' : b.sameOut a t s := by
    obtain ⟨u, hu, v, hv, hsu, htv, hp⟩ := hout
    exact ⟨v, hv, u, hu, htv, hsu, hp.symm⟩
  obtain ⟨u, hu, v, hv, hTu, htu, hsv, hp⟩ := no_split_of_rule hb ha hba t s hout' T hT
  exact ⟨v, hv, u, hu, hTu, hsv, htu, hp.symm⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- Whole plane, two distinct points, any two angles. -/
theorem merged_stay_plane (b : Background) (hb : b.U = ⊤) (k : ℝ) (P : Measure Ω)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray)
    (hg : SameField b k P z θ h γ) (hz : z 0 ≠ z 1) :
    ∀ᵐ x ∂P, StayTogether (Passage.ray b.U (z 0) (γ x 0) k (θ 0))
      (Passage.ray b.U (z 1) (γ x 1) k (θ 1)) := by
  obtain ⟨hk, hfit, hP, hh, hγ⟩ := hg
  have h01 := IGBlueprint.Lib.N34_4.two_seed_rule n27_5 n28_2 hk (θ 0) (θ 1) b P h hfit hb hP hh (z 0) (z 1)
    (fun x => γ x 0) (fun x => γ x 1) hz (hγ 0) (hγ 1)
  have h10 := IGBlueprint.Lib.N34_4.two_seed_rule n27_5 n28_2 hk (θ 1) (θ 0) b P h hfit hb hP hh (z 1) (z 0)
    (fun x => γ x 1) (fun x => γ x 0) hz.symm (hγ 1) (hγ 0)
  filter_upwards [h01, h10] with x hx hy
  obtain ⟨ha, hc, hm⟩ := hx
  obtain ⟨-, -, hm'⟩ := hy
  rw [hb]
  exact stayTogether_of_contRule ha hc (contRule_of_meetAt ha hc hm) (contRule_of_meetAt hc ha hm')

end IGBlueprint.PrintedIV
