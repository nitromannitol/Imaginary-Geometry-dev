import IGBlueprint.Lib.N47_4FinMsr

/-!
# Node 47.4: the starts agree at one field

`word_same`: two valid cells of one disk have the same inner word. `drawn_same`: if one of them draws the piece, then so does the other. `start_fix`: at one field, a
good candidate with a nearby cell gives the start of the piece of the whole path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_3Nest (semiNest)
open IGBlueprint (jointGraph)

variable {K : ℝ} {w : Word} {u : ℂ} {z : BankPair} {X : Curve} {t : Sph} {R R' Q : RoundCell} {T T' : Chamber} {B : Set Candidate} {d : Candidate} {g : HField}

theorem Rnd.cov (h : Rnd K u z X t) (hT : T ∈ z.disks) : T.covered X := (h.band.1.2.2.2.2.2.1.1 T hT).2

/-- A valid cell of a disk is strong if there is a strong one. -/
theorem Rnd.strong_of (h : Rnd K u z X t) (hT : T ∈ z.disks) (hg : ∃ R : RoundCell, R.valid K w u z T ∧ Strong R u z) (hR : R.valid K w u z T) : Strong R u z := by
  obtain ⟨R₀, h1, h2⟩ := hg
  exact (valid_uniq (fun hp => h.no_pole hT hp) hR h1 h2).strong h2

/-- **Two valid cells of one disk have the same word.** -/
theorem word_same (hK : 0 < K) (h : Rnd K u z X t) {ν : Measure HField} [IsProbabilityMeasure ν] {mf : ℂ → ℝ} (hm : MeanOf K w u z mf) (hG : GauC K u z mf ν)
    (hT : T ∈ z.disks) (h1 : R.valid K w u z T) (h2 : R'.valid K w u z T) (hs : SameCell R R') : R.b.innerWord K = R'.b.innerWord K := by
  have a1 := field_of_gau h hK hm hG hT h1
  have a2 := field_of_gau h hK hm hG hT h2
  refine N64_6Fin.norms_inj hK (N64_6Fin.inner_norm hK _ h1.2.2.2.1) (N64_6Fin.inner_norm hK _ h2.2.2.2.1) ?_
  rw [← a1.2, ← a2.2]
  exact congrArg (fun f => ν.map f) (funext fun g => hs.field g)

/-- **Drawing does not depend on the valid cell.** -/
theorem drawn_same (hs : SameCell R R') (hw : R.b.innerWord K = R'.b.innerWord K) (hJ : (jointGraph ((K, R.b.innerWord K), R.field K u g)).trace ⊆ closure half)
    (hd : N47_2Fin.drawn R' K u T X g) : N47_2Fin.drawn R K u T X g := by
  refine ⟨hd.1.trans ?_, hd.2⟩
  rw [← hw, ← hs.field g]
  exact N60_4Fin.map_congr fun x hx => (hs.map (exch_half (hJ hx))).symm

/-- The target is not in the band of a good candidate. -/
theorem Gut.off (G : Gut K w u z B g) (hd : d ∈ B) (hv : d.valid K w) (hG : Good d K w u g) : pt 0 ∉ (d.banks K w u g).closed := by
  have hc := G.cnd d hd hG.1
  have hmk := mark_mem G.rnd.hu hv.1
  have h1 := (hc.rnd.jo_iff (hc.rnd.band.2.2.2 G.hK) hmk.1 hmk.2 (mk_eq G.rnd.hu hv.1 hv.2.1)).1 hG.2
  have h2 := h1.2.1
  rwa [N60_4Fin.part_all, hc.rnd.band.2.2.2 G.hK] at h2

/-- **The start of the piece of the whole path at one field.** -/
theorem start_fix (G : Gut K w u z B g) (hd : d ∈ B) (hv : d.valid K w) (hGd : Good d K w u g) (hT : T ∈ z.disks) (hTl : T.leave = pt 0)
    (hR : R.valid K w u z T) {ν : Measure HField} [IsProbabilityMeasure ν] (hgau : GauC K u (d.banks K w u g) (mZ K w u (d.banks K w u g)) ν) {r m ρ : ℝ}
    (N : Near K w u (d.banks K w u g) t R T' Q r m) (hρ : 0 < ρ) (h3 : 3 * ρ < m⁻¹)
    (hcell : ∃ Q' : RoundCell, Q'.valid K w u (d.banks K w u g) T' ∧ N47_2Fin.drawn Q' K u T' (cut d K w u g) g) {G₀ : Curve}
    (hread : Gph (jointGraph ((K, Q.b.innerWord K), Q.field K u g)) ∧ G₀ = (mate K R Q).segment (semiNest ρ) (jointGraph ((K, Q.b.innerWord K), Q.field K u g))) :
    (T.piece (radialPath K w u g)).through (Arc R ρ) = G₀.map (R.f ∘ exchange) := by
  have hK : 0 < K := by linarith [G.hK]
  have hc := G.cnd d hd hGd.1
  have hm : MeanOf K w u (d.banks K w u g) (mZ K w u (d.banks K w u g)) := Classical.epsilon_spec (exists_mean hc.rnd hc.good)
  obtain ⟨Q', q1, q2⟩ := hcell
  have hQs := hc.rnd.strong_of N.mem (hc.good T' N.mem) q1
  have hsame : SameCell Q Q' := valid_uniq (fun hp => hc.rnd.no_pole N.mem hp) N.valid q1 hQs
  have hdr := drawn_same hsame (word_same hK hc.rnd hm hgau N.mem N.valid q1 hsame) hread.1.half q2
  obtain ⟨s, hs, hcut⟩ := G.pre d hd hGd
  have hRc : ContinuousOn R.f (closure half) := hR.1.1.1.1.2
  have hQc : ContinuousOn Q.f (closure half) := N.valid.1.1.1.1.2
  have he : T'.enter = T.enter := by
    have h1 := N.enter hRc hQc
    rw [show R.f pole = T.enter from hR.1.1.1.2.2, show Q.f pole = T'.enter from N.valid.1.1.1.2.2] at h1
    exact h1.symm
  have hcov := hc.rnd.cov N.mem
  have hl : T.leave ∉ (T'.piece (cut d K w u g)).trace := fun h => G.off hd hv hGd (by
    rw [← hTl]; exact N47_2Fin.disk_closed N.mem (hcov.2.2.2.1 h))
  rw [hcut] at hcov hl hdr
  exact (N.start_eq (G.rnd.crt hT hR) (hc.rnd.crt N.mem N.valid) (N5_2.ready_of_legal N.valid.2.2.2.2.1) hρ h3 hRc hQc N.valid.1.1.2 he hs (G.rnd.cov hT) hcov hl
    hread.1 hread.2 hdr.1).1

end IGBlueprint.Lib.N47_4Fin
