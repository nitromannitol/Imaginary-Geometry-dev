import IGBlueprint.Lib.N68_4FinNxt

/-!
# Node 68.4: from one cut of a branch to the next

`Two.step`: if the winding is zero near the two ends of the first block, then also near the two ends of the second block, for close cuts. `Two.split`: if the mark is not
near the driver, a time before the second block and a time in it have no winding.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N68_4Fin.Two

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (Cu)

variable {A : Curve} {u : ℂ} {r r' : Radial} {i : ℕ} {T t : ℝ≥0} {Q₁ Q₂ : ℝ → ℂ} {κ : ℝ} (h : Two A u r r' i T t Q₁ Q₂ κ)
include h

/-- **The data of the lemma on close cuts.** -/
theorem win (hκ : κ ≤ 1 / 1400) (hv : |r.V i (T + t) - r.V i T| ≤ κ) : Win h.ph Q₁ Q₂ (A.firstIn (⟨u, r, i, T⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T⟩ : OneCut).U)
    (A.firstIn (⟨u, r, i, T + t⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T + t⟩ : OneCut).U) (cis ((r.W T + r.V i T) / 2)) (cis ((r.W (T + t) + r.V i (T + t)) / 2))
    ((r.V i T - r.W T) / 2) ((r.V i (T + t) - r.W (T + t)) / 2) := by
  have s1 : r.V i T - r.W T ∈ Ioo 0 fullTurn := h.C₁.sep
  have s2 : r.V i (T + t) - r.W (T + t) ∈ Ioo 0 fullTurn := h.C₂.sep
  obtain ⟨a1, a2, a3⟩ := dirs s1
  obtain ⟨b1, b2, b3⟩ := dirs s2
  obtain ⟨-, e1, e2⟩ := h.L₁.ends h.C₁.sep
  have qs : Q₁ (A.firstIn (⟨u, r, i, T⟩ : OneCut).U) = cis (r.W T) := h.L₁.qs
  have ql : Q₁ (A.lastIn (⟨u, r, i, T⟩ : OneCut).U) = cis (r.V i T) := h.L₁.ql
  have hw : |r.W (T + t) - r.W T| ≤ κ := by have := h.ho t ⟨t.2, le_rfl⟩; rwa [Real.toNNReal_coe] at this
  refine ⟨norm_cis _, norm_cis _, a1, b1, h.L₁.blk.Qc, h.L₁.blk.Q1, qs.trans a2, ql.trans a3, e1, e2, h.hs, h.L₂.lt, h.hl, h.ph_cont, h.ph_inj,
    fun z hz => mem_closedBall_zero_iff.1 (h.ph_cl hz), h.ph_sep, h.L₂.blk.Qc, h.L₂.blk.Q1, h.lift, h.off, h.L₂.qs.trans b2, h.L₂.ql.trans b3,
    fun x hx => ?_, fun x hx => ?_, fun z hz => ?_, ?_⟩
  · rw [qs]; linarith [h.pre x hx]
  · have hκ0 := h.κ0
    rcases h.post with e | hp
    · rw [e] at hx
      rw [le_antisymm hx.2 hx.1, sub_self, norm_zero]; norm_num
    · have k1 := hp x hx
      have k2 := hp _ ⟨h.hl, le_rfl⟩
      have k3 := norm_sub_le_norm_sub_add_norm_sub (Q₁ x) (cis (r.W T)) (Q₁ (A.lastIn (⟨u, r, i, T⟩ : OneCut).U))
      rw [norm_sub_rev (cis (r.W T))] at k3
      linarith
  · linarith [h.ph_near hz]
  · refine (N20_1T.norm_cis_sub_le _ _).trans ?_
    have h1 := abs_le.1 hv
    have h2 := abs_le.1 hw
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit h in
/-- The points of a block which are in the domain. -/
theorem mem_io {c : OneCut} {Q : ℝ → ℂ} (L : Lif A c Q) {x : ℝ} (hx : x ∈ unitInterval) (hg : crv A x ∈ gD c.u c.r c.t '' ball 0 1) :
    x ∈ Ioo (A.firstIn c.U) (A.lastIn c.U) ∧ ‖Q x‖ < 1 := by
  have h1 := L.blk.off x hx hg
  have h2 := L.blk.lift x h1
  have h3 : ‖Q x‖ < 1 := mem_ball_zero_iff.1 (L.blk.sep _ (mem_closedBall_zero_iff.2 (L.blk.Q1 x h1)) (by rw [← h2]; exact hg))
  refine ⟨⟨lt_of_le_of_ne h1.1 fun e => ?_, lt_of_le_of_ne h1.2 fun e => ?_⟩, h3⟩
  · rw [← e, L.blk.ns] at h3; exact lt_irrefl _ h3
  · rw [e, L.blk.nl] at h3; exact lt_irrefl _ h3

theorem dens : Ioo (A.firstIn (⟨u, r, i, T⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T⟩ : OneCut).U) ⊆
    closure (one A ∩ {x | crv A x ∈ gD u r T '' ball 0 1}) := dense_in h.C₁ h.hA h.b₁ h.sA fun _ hx => (one_mem hx).1

/-- **From one cut to the next.** -/
theorem step (hκ : κ ≤ 1 / 1400) (hv : |r.V i (T + t) - r.V i T| ≤ κ)
    (hZ : Zer (crv A) (one A) (gD u r T) (A.firstIn (⟨u, r, i, T⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T⟩ : OneCut).U)) :
    Zer (crv A) (one A) (gD u r (T + t)) (A.firstIn (⟨u, r, i, T + t⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T + t⟩ : OneCut).U) := by
  obtain ⟨b₀, hb₀, c₀, hc₀, -, hW⟩ := (h.win hκ hv).zero
  refine ⟨b₀, hb₀, c₀, hc₀, fun b hb c hc bS cS qb qc hbc => ?_⟩
  obtain ⟨b2, b3⟩ := mem_io h.L₂ (one_mem bS).1 qb
  obtain ⟨c2, c3⟩ := mem_io h.L₂ (one_mem cS).1 qc
  obtain ⟨b1, -⟩ := mem_io h.L₁ (one_mem bS).1 (h.img_sub qb)
  obtain ⟨c1, -⟩ := mem_io h.L₁ (one_mem cS).1 (h.img_sub qc)
  exact h.L₁.blk.carry (gD_diff h.C₁.u h.C₁.gen) (h.L₁.ends h.C₁.sep).1 (fun x hx => one_reg h.hA hx) h.dens hZ bS cS (h.img_sub qb) (h.img_sub qc) b1 c1 hbc
    (hW b hb c hc b3 c3)

/-- **A separation which keeps the mark.** -/
theorem split (hd : 42 * κ < ‖cis (r.V i T) - cis (r.W T)‖)
    (hZ : Zer (crv A) (one A) (gD u r T) (A.firstIn (⟨u, r, i, T⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T⟩ : OneCut).U)) {b c : ℝ} (bS : b ∈ one A) (cS : c ∈ one A)
    (qb : crv A b ∈ gD u r T '' ball 0 1) (qc : crv A c ∈ gD u r (T + t) '' ball 0 1) (hb : b < A.firstIn (⟨u, r, i, T + t⟩ : OneCut).U) :
    box (qx (crv A)) (-1) b (qx (crv A)) c 2 = 0 := by
  have el : A.lastIn (⟨u, r, i, T + t⟩ : OneCut).U = A.lastIn (⟨u, r, i, T⟩ : OneCut).U := by
    rcases h.post with e | hp
    · exact e
    · have k := hp _ ⟨h.hl, le_rfl⟩
      rw [h.L₁.ql] at k
      exact absurd k (not_le.2 hd)
  obtain ⟨c2, c3⟩ := mem_io h.L₂ (one_mem cS).1 qc
  obtain ⟨b1, -⟩ := mem_io h.L₁ (one_mem bS).1 qb
  obtain ⟨c1, -⟩ := mem_io h.L₁ (one_mem cS).1 (h.img_sub qc)
  obtain ⟨e0, e1, e2⟩ := h.L₁.ends h.C₁.sep
  have hbc : b < c := hb.trans c2.1
  refine h.L₁.blk.carry (gD_diff h.C₁.u h.C₁.gen) e0 (fun x hx => one_reg h.hA hx) h.dens hZ bS cS qb (h.img_sub qc) b1 c1 hbc ?_
  have X1 := h.L₂.blk.Qc
  have X2 := h.L₂.blk.Q1
  have X3 := h.lift
  rw [show A.lastIn (⟨u, r, i, T + t⟩ : OneCut).U = _ from el] at X1 X2 X3
  refine sep_zero h.L₁.blk.Qc e1 e2 h.ph_cont X1 X2 X3 (fun x hx hm => (h.off x hx hm).1) b1.1 hb c2.1 c1.2 c3 fun x hx e => ?_
  have xI : x ∈ Icc (A.firstIn (⟨u, r, i, T⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T⟩ : OneCut).U) := ⟨c1.1.le.trans hx.1, hx.2⟩
  have k1 := h.L₁.blk.lift x xI
  have k2 := h.L₁.blk.lift b ⟨b1.1.le, b1.2.le⟩
  rw [e, ← k2] at k1
  have k3 := (one_reg h.hA bS).2 x (h.L₁.blk.sub01 xI) k1
  linarith [hx.1]

end IGBlueprint.Lib.N68_4Fin.Two
