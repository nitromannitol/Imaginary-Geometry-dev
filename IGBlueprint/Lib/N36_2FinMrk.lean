import IGBlueprint.Lib.N36_2FinBra
import IGBlueprint.Lib.N36_2FinBlo

/-!
# Node 36.2, step `MarkStep`: the components of a mark

`sv_disk`: off the past of the traversal of a disk, in the plane. `sv_branch`: off the past of the branch, in the levels of the chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N33_1Fin (dh hd)

local notation "I" => unitInterval

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i m n : ℕ} {l : Lens} {γ : I → I} {y : ℂ}

/-- The time of the contour at the time `v` of the future path. -/
def tm (c : Contour) (z : ℂ) (v : ℝ) : ℝ := c.through z + v/(1-v)

theorem fw_tm {v : ℝ} (h : v < 1) : fw c (q i) v = pt (c.η (tm c (q i) v)) := fw_lt h

theorem window_rm (hS : Sites q u) (G : Geo k q L R c) (hl : l.atWalls k (wls (L i) (R i)) .right) (hu : u ∈ points (l.window (q i))) :
    points (l.window (q i)) = rm c u (c.through (q i)) := by
  obtain ⟨x, hx, e⟩ := G.prj_comp i hl
  have h5 : u ∈ connectedComponentIn (points (c.openSide (q i) .right)) x := e ▸ hu
  rw [e, connectedComponentIn_eq h5, G.future hS i]; rfl

/-- **The component of a mark in the disk** is the component in the plane. -/
theorem sv_disk (K : Lnk (tvl c q i l) (l.chartAt (q i)) (fw c (q i)) (vis l (q i)) γ)
    (hu : IsUniformization (l.chartAt (q i)) half (vis l (q i))) (hw : points (l.window (q i)) = rm c u (c.through (q i)))
    (hy : At l (q i) u y) {s : I} (hs : (γ s : ℝ) < 1) (hin : u ∈ rm c u (tm c (q i) (γ s))) {p : Sph} (hp : p ∈ half) {w : ℂ}
    (hpw : l.chartAt (q i) p = pt w) :
    p ∈ Sv (Past (tvl c q i l) s) (pt y) ↔ w ∈ rm c u (tm c (q i) (γ s)) := by
  set A := tvl c q i l with hA
  set f := l.chartAt (q i) with hf
  have hyh : pt y ∈ half := ⟨y, hy.1, rfl⟩
  have hT : c.through (q i) ≤ tm c (q i) (γ s) := le_add_of_nonneg_right (inv_nonneg (γ s).2.1 hs)
  have hT' : ∀ s' : I, s' ≤ s → (γ s' : ℝ) < 1 ∧ tm c (q i) (γ s') ≤ tm c (q i) (γ s) := fun s' h => by
    have h1 : (γ s' : ℝ) ≤ γ s := K.mono.monotone h
    refine ⟨h1.trans_lt hs, add_le_add_right ?_ _⟩
    rcases h1.lt_or_eq with h2 | h2
    · exact (inv_lt h2 hs).le
    · rw [h2]
  -- a point of the component in the plane is not visited
  have k1 : ∀ p' ∈ half, f p' ∈ pt '' rm c u (tm c (q i) (γ s)) → p' ∉ Past A s := by
    rintro p' h1 ⟨w', hw', e⟩ ⟨s', hs', rfl⟩
    have hI : s' ∈ I := ⟨hs'.1, hs'.2.trans s.2.2⟩
    obtain ⟨h2, h3⟩ := hT' ⟨s', hI⟩ hs'.2
    have h4 : f (A.run s') = pt (c.η (tm c (q i) (γ ⟨s', hI⟩))) := (K.eq ⟨s', hI⟩).trans (fw_tm h2)
    refine rm_sub u _ hw' ⟨_, h3, ?_⟩
    exact OnePoint.coe_injective (h4.symm.trans e.symm)
  have hC := isClosed_past A s
  have hy0 : pt y ∈ half \ Past A s := ⟨hyh, k1 _ hyh ⟨u, hin, hy.2.symm⟩⟩
  have cc := exists_cell hC (subset_closure hyh) hy0.2
  obtain ⟨N, -, n2, n3⟩ := cc.near
  have hyS : pt y ∈ Sv (Past A s) (pt y) := n3 ⟨n2, hyh⟩
  have hV : pole ∉ vis l (q i) := pole_vis (q i)
  constructor
  · intro h
    have h1 : IsPreconnected (f '' Sv (Past A s) (pt y)) :=
      cc.conn.image _ (K.cf.mono fun x hx => subset_closure (cc.sub hx).1)
    have h2 : f '' Sv (Past A s) (pt y) ⊆ vis l (q i) := by
      rintro _ ⟨x, hx, rfl⟩; exact hu.2.2.1.mapsTo (cc.sub hx).1
    have h3 : IsPreconnected (pt ⁻¹' (f '' Sv (Past A s) (pt y))) := h1.preimage_of_isOpenMap OnePoint.coe_injective
      OnePoint.isOpenEmbedding_coe.isOpenMap (h2.trans (image_subset_range _ _))
    refine (h3.subset_connectedComponentIn (x := u) ⟨pt y, hyS, hy.2⟩ ?_) ⟨p, h, hpw⟩
    rintro w' ⟨x, hx, e⟩ ⟨t, ht, e2⟩
    have hxh := (cc.sub hx).1
    have h4 : w' ∈ rm c u (c.through (q i)) := by
      rw [← hw]
      obtain ⟨w'', h5, h6⟩ := hu.2.2.1.mapsTo hxh
      exact OnePoint.coe_injective (h6.trans e) ▸ h5
    have h5 : c.through (q i) < t := by
      by_contra hn
      exact rm_sub u _ h4 ⟨t, not_lt.1 hn, e2⟩
    have h6 := usr_mem (sub_pos.2 h5).le
    have h7 : fw c (q i) (usr (t - c.through (q i))) = f x := by
      rw [fw_usr h5.le, e2]; exact e.symm
    obtain ⟨s', h8, h9⟩ := K.hit hxh (u := ⟨_, h6.1⟩) h7
    refine (cc.sub hx).2 ⟨s', ⟨s'.2.1, ?_⟩, h9⟩
    refine K.mono.le_iff_le.1 ?_
    rw [h8]
    show usr (t - c.through (q i)) ≤ γ s
    have h10 : t - c.through (q i) ≤ (γ s : ℝ)/(1-γ s) := sub_le_iff_le_add'.2 ht
    rcases h10.lt_or_eq with h11 | h11
    · rw [← inv_usr hs]; exact (usr_lt (sub_pos.2 h5).le h11).le
    · rw [h11, inv_usr hs]
  · intro h
    have h0 : pt '' rm c u (tm c (q i) (γ s)) ⊆ vis l (q i) := by
      rw [vis_eq, hw]; exact image_mono (rm_anti u hT)
    have h1 : IsPreconnected (half ∩ f ⁻¹' (pt '' rm c u (tm c (q i) (γ s)))) :=
      pull hu hV (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn) h0
    rw [cc.comp_eq hyS]
    refine (h1.subset_connectedComponentIn ⟨hyh, u, hin, hy.2.symm⟩ ?_) ⟨hp, w, h, hpw.symm⟩
    exact fun x hx => ⟨hx.1, k1 x hx.1 hx.2⟩

/-- The component of a mark off the past of the branch, in the levels of the chain. -/
theorem sv_branch {K s₀ : ℝ} {g : HField} {e : Inward} {z : ℂ} (hy : y ∈ H) (V : Lev c u e)
    (M : Match K e s₀ z u y l g) (hg : Good (radialTarget K .bare y g))
    {E : I ≃o I} (hE : ∀ v : I, ((radialTarget K .bare y g).path.map (diskToHalf y)).run (E v) = diskToHalf y (pth (radialTarget K .bare y g) v))
    {v : I} (hv : (v:ℝ) < 1) {p : Sph} (hp : p ∈ half) {w : ℂ} (hpw : l.chartAt z p = pt w) :
    p ∈ Sv (Past ((radialTarget K .bare y g).path.map (diskToHalf y)) (E v)) (pt y) ↔ w - u ∈ points (e.U (s₀ + (v:ℝ)/(1-v))) := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨ζ, hζ, hζy, hζu⟩ := exists_hd hy hx
  have h1 := M.dom V ((v:ℝ)/(1-v)).toNNReal hζ (hζy ▸ hpw)
  rw [Real.coe_toNNReal _ (inv_nonneg v.2.1 hv)] at h1
  rw [h1, branch_sv hg hy hE hv]
  constructor
  · rintro ⟨ζ', h2, h3⟩
    rw [← hζu ζ' (hg.sub _ h2).1 h3]; exact h2
  · exact fun h => ⟨ζ, h, hζy⟩

end IGBlueprint.Lib.N36_2Fin
