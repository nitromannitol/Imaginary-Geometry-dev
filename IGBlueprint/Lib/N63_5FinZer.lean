import IGBlueprint.Lib.N63_5FinFot

/-!
# Node 63.5: the loop at a later point, for the images of the arms

`Aft d p`: the point `p` of the upper disk is over a point which is not on the rays from the second label, nor in a lens to the left of these rays. Then the loop
of the stopped arms at the target of `d` has index `0` at `p` (`idx_zero`), so after the exchange of the ends it has index `1` (`prec_two`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N68_2Fin (Lft path exists_lft path_cont)
open IGBlueprint.Lib.N68_3Fin (Foot Idx Occ bks_of)

variable {d : Host} {s : Side} {F : Sph → ℂ} {p : ℂ}

/-- A point of the upper disk which is after the target. -/
structure Aft (d : Host) (p : ℂ) : Prop where
  mem : p ∈ H
  dsk : d.inC (pt p) ∉ closure (onSphere (d.V.window d.u))
  ray : ∀ s, d.inC (pt p) ∉ (d.b.arm d.j s).trace
  cel : ∀ l : Lens, l.atWalls d.k (d.b.walls d.j) .left → d.inC (pt p) ∉ onSphere (l.window d.u)

/-- The disks between the two banks are over lenses to the left of the rays from the second label. -/
def Dsk (d : Host) : Prop := ∀ T ∈ (geometricBanks d.K .bare d.q d.g).disks,
  MapsTo (Ch d) T.U (onSphere (d.V.window d.u)) ∨ ∃ l : Lens, l.atWalls d.k (d.b.walls d.j) .left ∧ MapsTo (Ch d) T.U (onSphere (l.window d.u))

theorem Aft.off (A : Aft d p) (h : Hs d) {y : Sph} (hy : y ∈ closure half) : Cmd d y ≠ pt p := fun e => by
  refine A.dsk ?_
  rw [← e, cmd_out h hy]
  exact closure_mono inter_subset_right (N63_1Fin.outD_cl h.R hy)

/-- The banks do not come over `p`. -/
theorem Aft.rim (A : Aft d p) (h : Hs d) (hF : Lif d F) {ρ : Side → ℝ → ℝ} {T e : Side → ℝ}
    (P : ∀ s, Par d s F (geometricBanks d.K .bare d.q d.g s) (ρ s) (T s) (e s)) : pt p ∉ coverIn d.q '' (geometricBanks d.K .bare d.q d.g).rim := by
  have key : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, coverIn d.q ((geometricBanks d.K .bare d.q d.g s).run t) ≠ pt p := fun s t ht e => by
    rcases le_total t (T s) with h1 | h1
    · have h2 := (P s).ray t ⟨ht.1, h1⟩
      refine A.ray s ?_
      rw [← e]
      show Ch d _ ∈ _
      rw [← h2]
      have h3 := (P s).rho_mem ⟨ht.1, h1⟩
      exact ⟨_, ⟨h3.1, h3.2.trans (P s).e1.le⟩, rfl⟩
    · obtain ⟨y, hy, e1⟩ := (P s).aft t ⟨h1, ht.2⟩
      refine A.off h hy ?_
      rw [← e, ← (P s).lg_run ⟨(P s).T0.trans_le h1, ht.2⟩, e1, hF.ovr _ hy]; rfl
  rintro ⟨x, hx, e⟩
  rcases hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact key .left t ht e
  · exact key .right t ht e

/-- **The index at a later point is `0`.** -/
theorem idx_zero (h : Hs d) (h2 : ∀ s, N63_1Fin.twoShores d s) (R : ∀ s, Rd d s) (St : Stx d.K d.q d.g) (hD : Dsk d) (A : Aft d p) :
    Idx d.K .bare d.g p d.q 0 ∧ pt p ∉ coverIn d.q '' (geometricBanks d.K .bare d.q d.g).rim := by
  have hq := h.S.q_mem
  obtain ⟨F, hF⟩ := exists_lif h
  choose ρ T e P hT ha using fun s => par_of h hF (h2 s) (R s) St.stp
  choose hs x hx hf using fun s => foot_at h hF (P s) (hT s) (ha s)
  have hz := A.rim h hF P
  have hB := bks_of hq St.stp.shape
  obtain ⟨n, hn, ht⟩ := N68_3Fin.index_sum hB hf A.mem St.awy hz
  refine ⟨?_, hz⟩
  have hne : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, path (geometricBanks d.K .bare d.q d.g) d.q s t ≠ p := fun s t ht e =>
    hz ⟨_, N68_2Fin.run_rim _ s ht, by rw [← N68_2Fin.path_pt St.awy s ht, e]⟩
  have hn0 : ∀ s, n s = 0 := fun s => by
    obtain ⟨a, ha⟩ := exists_lft (path_cont hq hB.occ St.awy s).2 (hne s)
    have ha' := ha.mono (P s).T0.le le_rfl
    have h3 := ht s a ha'
    rw [rest_turn h hF (P s) (hs s) (hx s) A.mem (fun y hy => A.off h hy) ha', sub_self, mul_zero] at h3
    have hpi : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
    have h4 := (mul_eq_zero.1 h3.symm).resolve_right hpi.ne'
    exact_mod_cast h4
  have hO : ¬ Occ d.K .bare d.g p d.q := by
    rintro ⟨y, hy, e1⟩
    obtain ⟨W, hW, hyW⟩ := mem_iUnion₂.1 hy
    have e2 : Ch d y = d.inC (pt p) := congrArg d.inC e1
    rcases hD W hW with h5 | ⟨l, hl, h5⟩
    · exact A.dsk (subset_closure (e2 ▸ h5 hyW))
    · exact A.cel l hl (e2 ▸ h5 hyW)
  rw [ite_eq_right hO, hn0, hn0] at hn
  simpa using hn

/-- **For the images of the arms the target of `d` is before the later point.** -/
theorem prec_two (h : Hs d) (h2 : ∀ s, N63_1Fin.twoShores d s) (R : ∀ s, Rd d s) (St : Stx d.K d.q d.g) (hD : Dsk d) (A : Aft d p) :
    stoppedPrecedes d.K (criticalPair d.K) (exchangeSigned d.K d.g) (localCoord exchange p) (localCoord exchange d.q) := by
  obtain ⟨h1, hz⟩ := idx_zero h h2 R St hD A
  have hc := N36_2Fin.bare_compl d.K
  have h3 := N68_3Fin.flipStep d.K .bare d.q p d.g 0 h.S.q_mem A.mem St.stp.shape St.stp.law St.awy hz St.stp.exch (by rw [hc]; exact St.arm) h1
  rw [hc] at h3
  exact (N68_3Fin.precedes_iff (N68_3Fin.closeStep _ _ _ _ St.law) h3).2 (by norm_num)

end IGBlueprint.Lib.N63_5Fin
