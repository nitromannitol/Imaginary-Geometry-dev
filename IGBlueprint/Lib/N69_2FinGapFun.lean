import IGBlueprint.Lib.N69_2FinGapNst
import IGBlueprint.Lib.N69_2FinStem
import IGBlueprint.Lib.N69_2FinUnf
import IGBlueprint.Lib.N47_2FinLawOut

/-!
# Node 69.2, `GapStep`: the walks of the copies are read from the lifted banks

`reg_gen`: if the lower ray lands regularly, the lifted bank meets the frontier before its end. `rec_same`: the record of the landing is a function of the stem.
**`vee_same`**: on a set of full measure, fields with the same lifted banks have the same record and the same walks in the copies (from `BankStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Fusion (joined parentArm)
open IGBlueprint.Lib.N65_4Fin (joined_bank out_joined)
open IGBlueprint.Lib.N67_1Fin (Pic run_p1)

variable {K : ℝ} {w : Word} {u : ℂ} {c : Curve} {φ : ℝ → ℝ}

/-- If the bank meets the frontier only at its end, so does its image. -/
theorem pole_lift (hu : u ∈ H) (hc : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole) (hs : c.trace ⊆ closure half)
    (p : Pic (coverOut u) c φ) (hn : (c.through (frontier half \ {pt 0})).finish = pole) : ((c.map (coverOut u)).through (frontier half)).finish = pole := by
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have cl : ∀ r ∈ Icc (0 : ℝ) 1, c.run r ∈ closure half := fun r hr => hs (mem_image_of_mem _ hr)
  have nz : ∀ r ∈ Ioc (0 : ℝ) 1, c.run r ≠ pt 0 := N67_1Fin.ne_of_start hc h0
  set X := c.map (coverOut u) with hX
  have x1 : X.run 1 = pole := by rw [(N67_1Fin.map_ends p.cont).2, h1, N65_4Fin.out_pole hu]
  have x0 : X.run 0 ∈ half := by rw [(N67_1Fin.map_ends p.cont).1, h0, N67_1Fin.out_zero hu]; exact ⟨_, N67_1Fin.inv_uh hu, rfl⟩
  obtain ⟨f2, f1, -, -⟩ := N47_4Fin.run_firstTime_mem (Y := X) (A := frontier half) isClosed_frontier I1 (by rw [x1]; exact N17_2Far.pole_mem_frontier)
  set τ := X.firstTime (frontier half) with hτ
  obtain ⟨t₀, ht₀, e⟩ := p.surj le_rfl zero_le_one le_rfl (x := τ) (by rw [p.zero, p.one]; exact f1)
  have h0' : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun e0 => by
    have h2 : X.run 0 ∈ frontier half := by rw [← p.zero, e0, e]; exact f2
    rw [N36_2Fin.isOpen_half.frontier_eq] at h2; exact h2.2 x0
  have hfr : c.run t₀ ∈ frontier half := by
    rw [← e, p.run t₀ ht₀] at f2
    rw [frontier_iff (cl t₀ ht₀)]
    rw [frontier_iff (N59_2Fin.coverOut_half hu (cl t₀ ht₀) (nz t₀ ⟨h0', ht₀.2⟩)), N49_5Fin.cover_half hu (cl t₀ ht₀) (nz t₀ ⟨h0', ht₀.2⟩)] at f2
    exact f2
  have hle : c.firstTime (frontier half \ {pt 0}) ≤ t₀ :=
    csInf_le ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩ (Or.inr ⟨ht₀, hfr, nz t₀ ⟨h0', ht₀.2⟩⟩)
  have h3 : c.run (c.firstTime (frontier half \ {pt 0})) = pole := by
    have h4 : (c.part 0 (c.firstTime (frontier half \ {pt 0}))).run 1 = pole := hn
    rwa [run_p1] at h4
  have h5 : c.firstTime (frontier half \ {pt 0}) = 1 := hc (N4_1.firstTime_mem _ _) I1 (h3.trans h1.symm)
  have h6 : t₀ = 1 := le_antisymm ht₀.2 (h5 ▸ hle)
  show (X.part 0 (X.firstTime (frontier half))).run 1 = pole
  rw [run_p1, ← hτ, ← e, h6, p.one]; exact x1

/-- **A regular landing is a landing of the lifted bank.** -/
theorem reg_gen (I : N68_1Fin.Inps) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, g ∈ Reg K w u → lowerFirstGenuine K w u g := by
  filter_upwards [I.inp.banks_ae hK hw hu, I.inp.fact_ae hK hw hu, N65_4Fin.rooted_ae I.inp K w u hK hw hu, I.stem K w u hK hw hu] with g g1 g2 g3 g4 hreg
  have hgl : N65_3Fin.glue (fusedAt K w g u) := g2.1.glue
  obtain ⟨b1, b2, b3, b4, b5⟩ := joined_bank (d := fusedAt K w g u) hu hgl g3 .right
  have hcO : ContinuousOn (coverOut u) (joined (fusedAt K w g u) .right).trace := out_joined (d := fusedAt K w g u) hu hgl g3 .right
  have hZ : geometricBanks K w u g .right = joined (fusedAt K w g u) .right := congrFun g1.2 .right
  have hPa : parentArm (fusedAt K w g u) .right = (joined (fusedAt K w g u) .right).map (coverOut u) := rfl
  have g4' := g4 .right
  rw [hPa] at g4'
  set J := joined (fusedAt K w g u) .right with hJ
  change ((geometricBanks K w u g .right).through (frontier half \ {pt 0})).finish ≠ pole
  rw [show (geometricBanks K w u g .right).through (frontier half \ {pt 0}) = J.through (frontier half \ {pt 0}) by rw [← hZ]]
  intro hp
  obtain ⟨φ, p, -⟩ := N67_1Fin.cover_pic hu b1 (N67_1Fin.ne_of_start b1 b2) hcO
  have h1 := pole_lift hu b1 b2 b3 b4 p hp
  rw [g4'] at h1
  have h2 : (low K w u g).stem.finish = realPt (low K w u g).x := (show (low K w u g).regularHit from hreg).1.2.2
  exact OnePoint.coe_ne_infty _ (h2.symm.trans h1)

/-! ### The record is a function of the stem -/

section Stem

variable {a a' : Arrival} {S : Curve} {l l' : ℝ} {Ψ : SphereMap}

theorem corners_stem (h : a.stem = a'.stem) : a.corners = a'.corners := by unfold Arrival.corners Arrival.atCorners Arrival.x; simp only [h]
theorem port_stem (h : a.stem = a'.stem) (s : Side) : a.port s = a'.port s := by unfold Arrival.port; rw [corners_stem h]
theorem seam_stem (h : a.stem = a'.stem) : a.seam = a'.seam := by unfold Arrival.seam Arrival.atSeam Arrival.bankArc; simp only [h, corners_stem h, port_stem h]

theorem rec_same (h : StemGood u a S l) (h' : StemGood u a' S l') : a.record = a'.record ∧ l = l' := by
  have e1 : a.stem = a'.stem := h.image.symm.trans h'.image
  have e2 : l = l' := by rw [← lapOf_lap l, ← lapOf_lap l', ← h.finish, h'.finish]
  have e3 : a.index = a'.index := by
    have h1 := h.lap
    have h2 := h'.lap
    rw [← e2] at h2
    have c1 : (a.index : ℝ) < a'.index + 1 := by linarith [h1.1, h2.2]
    have c2 : (a'.index : ℝ) < a.index + 1 := by linarith [h1.2, h2.1]
    have c3 : a.index < a'.index + 1 := by exact_mod_cast c1
    have c4 : a'.index < a.index + 1 := by exact_mod_cast c2
    omega
  refine ⟨?_, e2⟩
  unfold Arrival.record
  rw [e1, e3, seam_stem e1]

theorem Unfold.same (h : Unfold u a S l Ψ) (e1 : a.stem = a'.stem) (e2 : a.index = a'.index) : Unfold u a' S l Ψ := by
  have p := fun s => port_stem e1 s
  have q := seam_stem e1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only [e1, e2, p, q] at h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

end Stem

/-! ### The walks -/

/-- What is used of a good field. -/
structure Gd (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Prop where
  gen : g ∈ Reg K w u → lowerFirstGenuine K w u g
  stem : lowerFirstGenuine K w u g → ∃ l, StemGood u (low K w u g) (stm K w u g) l
  bank : lowerFirstGenuine K w u g → ∀ l Ψ, StemGood u (low K w u g) (stm K w u g) l → Unfold u (low K w u g) (stm K w u g) l Ψ →
    ∀ i ≤ (low K w u g).index.natAbs, BankAt K (low K w u g) i Ψ (geometricBanks K w u g)
  own : (low K w u g).regularHit → ∀ i ≤ (low K w u g).index.natAbs, N47_2Fin.TriAt K (stp (low K w u g) i) (ofV (low K w u g) i)

theorem gd_ae (I : N68_1Fin.Inps) (hB : BankStep) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, Gd K w u g := by
  filter_upwards [reg_gen I hK hw hu, stemStep_of I K w u hK hw hu, hB K w u hK hw hu, ownStep hK hw hu] with g g1 g2 g3 g4 using ⟨g1, g2, g3, g4⟩

/-- On a good field a regular landing has a lift. -/
theorem Gd.lift {g : HField} (h : Gd K w u g) (hu : u ∈ H) (hg : g ∈ Reg K w u) : lowerFirstGenuine K w u g ∧ ∃ l Ψ,
    StemGood u (low K w u g) (stm K w u g) l ∧ Unfold u (low K w u g) (stm K w u g) l Ψ := by
  obtain ⟨l, hl⟩ := h.stem (h.gen hg)
  obtain ⟨Ψ, hΨ⟩ := unfoldStep u _ _ l hu hl
  exact ⟨h.gen hg, l, Ψ, hl, hΨ⟩

theorem outF_same {a a' : Arrival} (h : SameRecord.sameSetting a a') (i : ℕ) (Ψ : SphereMap) : outF a i Ψ = outF a' i Ψ := by
  unfold outF chtV shfV; rw [Rm_same h, SameRecord.index_eq h]

/-- **Fields with the same banks have the same walks in the copies.** -/
theorem vee_same (hu : u ∈ H) {g g' : HField} (h : Gd K w u g) (h' : Gd K w u g') (e : geometricBanks K w u g = geometricBanks K w u g') (i : ℕ) :
    vee K w u i g = vee K w u i g' := by
  have hst : stm K w u g = stm K w u g' := by unfold stm; rw [e]
  have hiff : lowerFirstGenuine K w u g ↔ lowerFirstGenuine K w u g' := by
    change ((geometricBanks K w u g .right).through (frontier half \ {pt 0})).finish ≠ pole ↔
      ((geometricBanks K w u g' .right).through (frontier half \ {pt 0})).finish ≠ pole
    rw [e]
  by_cases hg : g ∈ Reg K w u
  · obtain ⟨hgen, l, Ψ, hS, hU⟩ := h.lift hu hg
    obtain ⟨l', hS'⟩ := h'.stem (hiff.1 hgen)
    have hg' : g' ∈ Reg K w u := hS'.hit
    rw [hst] at hS hU
    obtain ⟨hr, rfl⟩ := rec_same hS hS'
    have hs : SameRecord.sameSetting (low K w u g) (low K w u g') := ⟨rfl, rfl, rfl, hr⟩
    have hU' := hU.same (congrArg Prod.fst hr) (SameRecord.index_eq hs)
    obtain ⟨es, ec⟩ := stC_same (i := i) hr
    rw [vee_in hg, vee_in hg', hr]
    have hi : cpyN (low K w u g) i ≤ (low K w u g).index.natAbs := min_le_right _ _
    have hi' : cpyN (low K w u g') i ≤ (low K w u g').index.natAbs := min_le_right _ _
    have b1 := h.bank hgen l Ψ (hst ▸ hS) (hst ▸ hU) _ hi
    have b2 := h'.bank (hiff.1 hgen) l Ψ hS' hU' _ hi'
    have t1 := own_tri rfl (h.own hg _ hi)
    have t2 := own_tri rfl (h'.own hg' _ hi')
    have hF := outF_strip (i := cpyN (low K w u g) i) (gap_ne hS.slit.mid) hU
    have key : ∀ s, wlkV K (low K w u g) (cpyN (low K w u g) i) s = wlkV K (low K w u g') (cpyN (low K w u g') i) s := fun s => by
      have c1 := (b1 s).2
      have c2 := (b2 s).2
      have eF : outF (low K w u g') (cpyN (low K w u g') i) Ψ = outF (low K w u g) (cpyN (low K w u g) i) Ψ := by rw [← ec, outF_same hs]
      have eC : chtV (low K w u g') (cpyN (low K w u g') i) Ψ = chtV (low K w u g) (cpyN (low K w u g) i) Ψ := by
        unfold chtV shfV; rw [← ec, Rm_same hs, SameRecord.index_eq hs]
      rw [eF, eC, ← e, ← c1] at c2
      have d1 : (wlkV K (low K w u g) (cpyN (low K w u g) i) s).trace ⊆ closure half := by cases s; exacts [t1.hL.2.2, t1.hR.2.2]
      have d2 : (wlkV K (low K w u g') (cpyN (low K w u g') i) s).trace ⊆ closure half := by cases s; exacts [t2.hL.2.2, t2.hR.2.2]
      rw [← N47_2FinLaw.map_back (hF.1.1.2.mono d1) hF.2 d1, ← c2, N47_2FinLaw.map_back (hF.1.1.2.mono d2) hF.2 d2]
    have kl := key .left
    have kr := key .right
    exact congrArg (fun p : Curve × Curve => (true, ((low K w u g').record, p))) (Prod.ext kl kr)
  · have hg' : g' ∉ Reg K w u := fun h1 => hg (by
      obtain ⟨l, hS⟩ := h.stem (hiff.2 (h'.gen h1)); exact hS.hit)
    unfold vee; rw [ite_eq_right hg, ite_eq_right hg']

end IGBlueprint.Lib.N69_2Fin
