import IGBlueprint.Lib.N14_4FinPrOrd
import IGBlueprint.Lib.N14_4FinPrDefs

/-!
# Node 14.4: curves read in the pocket right of a curve (parts 1b and 1c of `hPair`)

`Pull f d d'`: `d'` is the curve `d` read in the chart `f`. `pull_of`: a chord in the image of the closed half-plane has one.
`curveRd`: the reading is Borel, and the chart takes the read curve back. `pairRd`: an ordered pair right of `c`, read in
the chart of the region right of `c`, is ordered.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinPr
open IGBlueprint IGBlueprint.Lib.N14_4 IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem)

variable {a b c d : Curve} {f : SphereMap}

/-- `d'` is a chord, and its image under the chart is `d`. -/
structure Pull (f : SphereMap) (d d' : Curve) : Prop where
  chord : halfChord d'
  simple : d'.Simple
  back : d'.map f = d
  opn : f '' d'.openTrace = d.openTrace

theorem isCompact_K : IsCompact (closure half) := isClosed_closure.isCompact

theorem pull_of (hf : Emb f) (h0 : f (pt 0) = pt 0) (hc : halfChord d) (hs : d.Simple) (hd : d.trace ⊆ f '' closure half) :
    Pull f d (rd f d) := by
  have hg : ContinuousOn (InverseOn f (closure half)) (f '' closure half) := N14_1.continuousOn_inverseOn isCompact_K hf.cont hf.inj
  have hs' : ∀ q ∈ f '' closure half, InverseOn f (closure half) q ∈ closure half ∧ f (InverseOn f (closure half) q) = q :=
    fun q hq => N14_1.inverseOn_spec hq
  have hl : ∀ q ∈ closure half, InverseOn f (closure half) (f q) = q := fun q hq =>
    hf.inj (hs' _ ⟨q, hq, rfl⟩).1 hq (hs' _ ⟨q, hq, rfl⟩).2
  have hi : InjOn (InverseOn f (closure half)) (f '' closure half) := fun x hx y hy h => by
    rw [← (hs' x hx).2, ← (hs' y hy).2, h]
  have hL := isCompact_K.image_of_continuousOn hf.cont
  obtain ⟨m1, m2, m3, m4, m5⟩ := N14_1.map_inj hL hd hg hi hs
  have hsub : (d.map (InverseOn f (closure half))).trace ⊆ closure half := by
    rw [m5]; rintro _ ⟨q, hq, rfl⟩; exact (hs' q (hd hq)).1
  rw [rd, mapOnTrace_apply hd]
  refine ⟨⟨?_, ?_, hsub⟩, m1, ?_, ?_⟩
  · refine m3.trans ?_
    rw [show d.run 0 = pt 0 from hc.1]
    exact (congrArg _ h0.symm).trans (hl _ N17_2Chart.pt_zero_mem)
  · refine m4.trans ?_
    rw [show d.run 1 = pole from hc.2.1]
    exact (congrArg _ hf.inf.symm).trans (hl _ N17_2Chart.pole_mem)
  · rw [N17_2Chart.map_map hL isCompact_K hd hg (fun q hq => (hs' q hq).1) hf.cont,
      N17_2Chart.map_congr (f := f ∘ InverseOn f (closure half)) (g := id) hd fun q hq => (hs' q hq).2]
    exact N1_1.map_id d
  · rw [m2, ← image_comp]
    refine (image_congr fun q hq => ?_).trans (image_id _)
    exact (hs' q (hd (N14_1.openTrace_subset_trace d hq))).2

/-- The right curve of an ordered pair, read right of the left one. -/
theorem pull_rgt (h : OrderedPair c b) : Pull (rgt c) b (rd (rgt c) b) :=
  pull_of (btw_right (lft_of h)).emb (btw_right (lft_of h)).zero h.1.2.1 h.1.2.2.2.1 (right_sub h)

/-- **Part 1c.** -/
theorem curveRd : CurveRd := by
  intro c a h
  have B := btw_right (lft_of h)
  refine ⟨measurable_mapOnTrace (isCompact_K.image_of_continuousOn B.emb.cont)
    (N14_1.continuousOn_inverseOn isCompact_K B.emb.cont B.emb.inj), measurable_mapOnTrace isCompact_K B.emb.cont, fun b hb => ?_⟩
  have P := pull_rgt hb
  exact ⟨P.chord.2.2, P.back⟩

/-- A read curve is off the left wall. -/
theorem off_left (h : OrderedPair c b) : Disjoint (rd (rgt c) b).openTrace Side.left.physicalRay := by
  have B := btw_right (lft_of h)
  refine disjoint_left.2 fun p hp hr => ?_
  have h1 : rgt c p ∈ b.openTrace := by rw [← (pull_rgt h).opn]; exact ⟨p, hp, rfl⟩
  have h2 : rgt c p ∈ c.openTrace := by rw [← B.left]; exact ⟨p, hr, rfl⟩
  exact disjoint_left.1 h.2.1 h2 h1

/-- A read curve is off the right wall if the curve is. -/
theorem off_right (h : OrderedPair c a) (h' : Disjoint a.openTrace Side.right.physicalRay) :
    Disjoint (rd (rgt c) a).openTrace Side.right.physicalRay := by
  have B := btw_right (lft_of h)
  refine disjoint_left.2 fun p hp hr => ?_
  have h1 : rgt c p ∈ a.openTrace := by rw [← (pull_rgt h).opn]; exact ⟨p, hp, rfl⟩
  have h2 : rgt c p ∈ Side.right.physicalRay := by
    rw [← ray_open_trace .right, ← B.right]; exact ⟨p, hr, rfl⟩
  exact disjoint_left.1 h' h1 h2

theorem open_sub {x : Curve} (hx : halfChord x) : x.openTrace ⊆ closure half :=
  (N14_1.openTrace_subset_trace x).trans hx.2.2

theorem ray_sub (s : Side) : s.physicalRay ⊆ closure half := by
  rintro _ ⟨x, -, rfl⟩; exact realPt_mem x

/-- **Part 1b.** -/
theorem pairRd : PairRd := by
  intro c a b h1 h2 h3
  have B := btw_right (lft_of h1)
  have A := N13_1Fin.btw_of_usable h3.1
  have Pa := pull_rgt h1
  have Pb := pull_rgt h2
  obtain ⟨ψ, hψ, e⟩ := N12_1Fin.cht_lift B.emb.cht A.emb.cht (region_sub h1 h3)
  have h0 : ψ (pt 0) = pt 0 := B.emb.inj (hψ.maps N17_2Chart.pt_zero_mem) N17_2Chart.pt_zero_mem (by
    rw [e _ N17_2Chart.pt_zero_mem, B.zero]; exact A.zero)
  have hp : ψ pole = pole := B.emb.inj (hψ.maps N17_2Chart.pole_mem) N17_2Chart.pole_mem (by
    rw [e _ N17_2Chart.pole_mem, B.emb.inf]; exact A.emb.inf)
  have hE : Emb ψ := ⟨hψ.cont, hψ.inj, hp, hψ.up, hψ.diff⟩
  have hbank : ∀ (s : Side) (x x' : Curve), Pull (rgt c) x x' → bank (betweenChart a b) s = x.openTrace →
      bank ψ s = x'.openTrace := by
    intro s x x' P h
    have h4 : rgt c '' (ψ '' s.physicalRay) = rgt c '' x'.openTrace := by
      rw [P.opn, ← h, ← image_comp]
      exact image_congr fun p hp => e p (ray_sub s hp)
    exact (B.emb.inj.image_eq_image_iff ((image_mono (ray_sub s)).trans hψ.maps.image_subset) (open_sub P.chord)).1 h4
  have hS := hE.strip h0
  refine ⟨⟨Pa.chord, Pb.chord, Pa.simple, Pb.simple, ψ '' half, hE.up.image_subset, ψ, ?_⟩, ?_, off_right h1 h3.2.2.1, off_left h2⟩
  · refine ⟨?_, Pb.chord.1.trans Pa.chord.1.symm, Pb.chord.2.1.trans Pa.chord.2.1.symm, hbank _ _ _ Pa A.left, hbank _ _ _ Pb A.right⟩
    change StripChart ψ (ψ '' half) (rd (rgt c) a).start (rd (rgt c) a).finish
    rw [Pa.chord.1, Pa.chord.2.1]; exact hS
  · refine disjoint_left.2 fun p hp hq => ?_
    have h4 : rgt c p ∈ a.openTrace := by rw [← Pa.opn]; exact ⟨p, hp, rfl⟩
    have h5 : rgt c p ∈ b.openTrace := by rw [← Pb.opn]; exact ⟨p, hq, rfl⟩
    exact disjoint_left.1 h3.2.1 h4 h5

end IGBlueprint.Lib.N14_4FinPr
