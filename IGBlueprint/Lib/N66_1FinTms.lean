import IGBlueprint.Lib.N66_1FinOrd

/-!
# Node 66.1: the glued banks are ordered (deterministic)

`joined_ordered`: the times of the path at a point of a disk of the glued banks are in the passage of this disk. Before `y` this is the clause of the
old banks, after `p` the clause of the intrinsic banks, and the two parts of the path meet the old part of the lap only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (first_run run_mem front_cases across_sub open_sub walk_closed disk_ne prec_iff contact_on contact_of pre_of_ordered trace_closed front_rim)
open IGBlueprint.Lib.N60_4Fin (ft ft_mem ft_inj Bk disk_same)
open IGBlueprint.Fusion (old rPlus Γ oldBanks)
open IGBlueprint.Fusion (intrinsic)
open IGBlueprint.Lib.N64_6Fin (Base Clk Pts Mid Mb)
open IGBlueprint.Fusion (Y newPart ahead T q)
open IGBlueprint.Fusion (X inclusion retained back lap p y)

local notation "I" => unitInterval

/-! ### Times in one ordered band -/

section One
variable {Z : BankPair} {c : Curve}

theorem ord_bk (h : Z.ordered c) : Bk c Z := ⟨fun s => (h.1 s).1, h.2.2.2.2.2.2.1⟩

theorem ord_once (h : Z.ordered c) {z : Sph} (hz : z ∈ Z.contacts) {t : ℝ} (ht : t ∈ c.times z) : t = ft c z := by
  obtain ⟨a, ha⟩ := encard_eq_one.1 (h.2.2.2.2.2.2.2.2.1 z hz)
  have h1 : ft c z ∈ c.times z := ⟨ft_mem _ _, first_run ((ord_bk h).sub hz.1)⟩
  rw [ha] at ht h1; rw [mem_singleton_iff.1 ht, mem_singleton_iff.1 h1]

theorem ord_bounds (h : Z.ordered c) (hf : Z.closed = coverFill c.trace) (ha : ∀ x ∈ Z.rim, ∃ A : Curve, A.start = x ∧ A.finish = north (-1) ∧
    Disjoint A.openTrace Z.closed) : N64_6Fin.bounds Z c :=
  ⟨h.1, union_subset ((ord_bk h).back .left).1 ((ord_bk h).back .right).1, hf, h.2.2.2.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.2.2.2.2.1, ha, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- All visits of a point in the closure of a disk are during its passage. -/
theorem visit_in (h : Z.ordered c) {C : Chamber} (hC : C ∈ Z.disks) {z : Sph} (hz : z ∈ closure C.U) {t : ℝ} (ht : t ∈ c.times z) :
    ft c C.enter ≤ t ∧ t ≤ ft c C.leave := by
  have K := ord_bk h
  have hP := pre_of_ordered h
  have hf : frontier Z.closed = Z.rim := h.2.2.2.2.2.2.2.2.2.2.2.2
  by_cases hn : z ∈ Z.contacts
  · rw [ord_once h hn ht]
    have h1 : z ∈ frontier C.U := by
      rw [(N60_4Fin.disk_open hC).frontier_eq]; exact ⟨hz, fun hU => disjoint_left.1 (off_rim hf hC) hU (Or.inl hn.1)⟩
    rcases front_cases hC h1 with rfl | rfl | ⟨s, h2⟩
    · exact ⟨(K.lt hC).le, le_rfl⟩
    · exact ⟨le_rfl, (K.lt hC).le⟩
    · obtain ⟨-, h3, h4⟩ := (K.mem_edge hC).1 h2; exact ⟨h3.le, h4.le⟩
  · obtain ⟨D, ⟨hD, h2, h3⟩, -⟩ := hP.inside z ⟨⟨t, ht.1, ht.2⟩, hn⟩
    have h4 := h3 ht
    have hDC : D = C := by
      by_contra hne
      have hd := hP.apart D hD C hC hne
      have b1 : z ∉ D.U := fun h => by
        obtain ⟨v, v1, v2⟩ := mem_closure_iff.1 hz _ (N60_4Fin.disk_open hD) h; exact disjoint_left.1 hd v1 v2
      have b2 : z ∉ C.U := fun h => by
        obtain ⟨v, v1, v2⟩ := mem_closure_iff.1 h2 _ (N60_4Fin.disk_open hC) h; exact disjoint_left.1 hd v2 v1
      have key : ∀ {E : Chamber}, E ∈ Z.disks → z ∈ closure E.U → z ∉ E.U → ∃ s, z ∈ (Z.across E s).openTrace := fun hE h h' => by
        rcases front_cases hE (by rw [(N60_4Fin.disk_open hE).frontier_eq]; exact ⟨h, h'⟩) with rfl | rfl | h
        · exact absurd hE.2.1 hn
        · exact absurd hE.1 hn
        · exact h
      obtain ⟨s, c1⟩ := key hD h2 b1
      obtain ⟨s', c2⟩ := key hC hz b2
      have hs : s = s' := by
        by_contra hs; exact hn (contact_of (across_sub hD (open_sub _ c1)) (across_sub hC (open_sub _ c2)) hs)
      subst hs
      exact hne ((hP.edge s z ⟨across_sub hD (open_sub _ c1), hn⟩).unique ⟨hD, c1⟩ ⟨hC, c2⟩)
    exact hDC ▸ h4

end One

/-! ### The two parts of the path -/

variable {d : Fusion} {θ m r : ℝ} {z : Sph}

theorem time_old (hk : Clk d θ) {t : ℝ} (ht : t ∈ I) (hle : t ≤ θ) : ∃ v ∈ I, (X d).run t = (old d).run v ∧ ∀ x ∈ (old d).trace,
    (ft (old d) x ≤ v ↔ ft (X d) x ≤ t) ∧ (v ≤ ft (old d) x ↔ t ≤ ft (X d) x) := by
  have h0 := fun x (hx : x ∈ (old d).trace) => hk.ft_old hx
  have h1 := fun x (hx : x ∈ (old d).trace) => hk.old_sub hx
  obtain ⟨-, τ, τ', r1, -⟩ := hk
  have htI : t ∈ Icc 0 θ := ⟨ht.1, hle⟩
  refine ⟨τ t, r1.mem htI, (r1.run t htI).symm, fun x hx => ?_⟩
  rw [show ft (old d) x = τ (ft (X d) x) from r1.first (h1 x hx) (h0 x hx)]
  exact ⟨r1.mono.le_iff_le (h0 x hx) htI, r1.mono.le_iff_le htI (h0 x hx)⟩

theorem time_new (h : Base d) (hk : Clk d θ) {t : ℝ} (ht : t ∈ I) (hle : θ ≤ t) : ∃ v ∈ I, (X d).run t = inclusion d ((Y d).run v) ∧
    ∀ x ∈ (Y d).trace, inclusion d x ∉ (old d).trace → (ft (Y d) x ≤ v ↔ ft (X d) (inclusion d x) ≤ t) ∧ (v ≤ ft (Y d) x ↔ t ≤ ft (X d) (inclusion d x)) := by
  have h1 := fun x (hx : x ∈ (Y d).trace) => hk.mem_new h hx
  have h2 := fun x (hx : x ∈ (Y d).trace) (ho : inclusion d x ∉ (old d).trace) => hk.ft_new (h1 x hx) ho
  obtain ⟨σ, hσ⟩ := h.seen
  obtain ⟨-, τ, τ', -, r1⟩ := hk
  have htI : t ∈ Icc θ 1 := ⟨hle, ht.2⟩
  have hr := r1.mem htI
  obtain ⟨v, hv, ev⟩ : ∃ v ∈ I, σ v = τ' t := by
    have := intermediate_value_Icc (zero_le_one) hσ.cont.continuousOn
    rw [hσ.zero, hσ.one] at this
    exact this hr
  refine ⟨v, hv, ?_, fun x hx ho => ?_⟩
  · rw [← hσ.run v hv, ev, r1.run t htI]
  · have e1 : ft (X d) (inclusion d x) ∈ Icc θ 1 := ⟨(h2 x hx ho).le, (ft_mem _ _).2⟩
    have e2 : σ (ft (Y d) x) = τ' (ft (X d) (inclusion d x)) := (hσ.first hx).symm.trans (r1.first (h1 x hx) e1)
    rw [← hσ.mono.le_iff_le (ft_mem _ _) hv, ← hσ.mono.le_iff_le hv (ft_mem _ _), ev, e2]
    exact ⟨r1.mono.le_iff_le e1 htI, r1.mono.le_iff_le htI e1⟩

section
variable (h : Base d) (hp : Pts d m r)
include h hp

omit hp in
theorem back_side : (back d).trace ⊆ (oldBanks d (Fusion.side d)).trace := by
  obtain ⟨-, -, l3, l4, l5, l6, -, l8, l9, -⟩ := h.glue.2.2.1
  obtain ⟨m, r, hp⟩ := N64_6Fin.exists_pts h
  have h1 : (back d).trace = (changed d).closed ∩ (oldBanks d).closed := h.glue.2.2.2.2.2.2.2.2.2.1.symm
  intro z hz
  have hlp := h.glue.2.2.2.2.1
  have hc : ∀ b : ℝ, (N64_6Fin.lapArc (N64_6Fin.lapOf (N64_6Fin.foot d)) b).trace ⊆ closure half := fun b => by
    rw [(N64_6Fin.lapArc_trace _ _).1]; rintro _ ⟨x, -, rfl⟩; exact N64_6Fin.front_cl (N64_6Fin.lapAt_front x)
  have e1 : ∀ b : ℝ, ((N64_6Fin.lapArc (N64_6Fin.lapOf (N64_6Fin.foot d)) b).map (N64_6Fin.up d)).start = N64_6Fin.up d (N64_6Fin.lapAt (N64_6Fin.lapOf (N64_6Fin.foot d))) := fun b =>
    (N7_4Fin.map_facts' (h.up_cont.mono (hc b))).1.trans (congrArg _ (N64_6Fin.lapArc_trace _ _).2.1)
  have hb : (back d).rev.finish = (ahead d).start := (N60_4Fin.part_finish _ _ _).trans ((e1 0).trans (e1 (-1)).symm)
  have h2 : z ∈ (lap d).trace := by
    rw [hlp, N7_3Fin.trace_join hb, N14_1.trace_rev_eq]; exact Or.inl hz
  rw [l8, N7_3Fin.trace_join (l4.trans l5.symm)]; exact Or.inl h2

variable (hk : Clk d θ)
include hk

/-- The points of the old matching side before the joint are retained. -/
theorem to_ret (hz : z ∈ (oldBanks d (Fusion.side d)).trace) (ht : ft (X d) z ≤ ft (X d) (q d)) : z ∈ (retained d).trace := by
  rw [Pts.ret_trace h hp]
  obtain ⟨t, ht', rfl⟩ := hz
  refine ⟨t, ⟨not_lt.1 fun hlt => ?_, ht'.2⟩, rfl⟩
  have := hk.old_dn h (Fusion.side d) ht' (Pts.rI hp) hlt
  dsimp only at this
  rw [hp.retRun] at this
  exact absurd this (not_lt.2 ht)

/-- A point of the new part of the path on the old band is on the lap behind the joint. -/
theorem new_old {v : ℝ} (hv : v ∈ I) (ho : inclusion d ((Y d).run v) ∈ (oldBanks d).closed) : inclusion d ((Y d).run v) ∈ (back d).trace := by
  rw [← h.glue.2.2.2.2.2.2.2.2.2.1]
  exact ⟨h.glue.2.2.2.2.2.2.2.2.2.2.2 ⟨_, trace_closed (pre_of_ordered h.inn.1) (run_mem _ hv), rfl⟩, ho⟩

/-- A contact of the glued banks on the new part is off the old part. -/
theorem con_off (hz : z ∈ (joined d).contacts) {v : ℝ} (hv : v ∈ I) (e : inclusion d ((Y d).run v) = z) : z ∉ (old d).trace := fun ho => by
  have M := N64_6Fin.exists_mid h hp hk
  rcases M.cases z hz with h1 | h1
  · exact absurd (M.pTime.trans_le h1.1) (not_lt.2 (hk.ft_old ho).2)
  · have h2 := new_old h hp hk hv (by rw [e]; exact h.old_closed ho)
    rw [e] at h2
    have := N64_6Fin.back_ret h h2 h1.2.1
    exact h.foot (this ▸ h1.2.2)

theorem con_times (hz : z ∈ (joined d).contacts) {t : ℝ} (ht : t ∈ (X d).times z) : t = ft (X d) z := by
  have M := N64_6Fin.exists_mid h hp hk
  have oldO := h.oldShape.2.1.1
  rcases le_total t θ with hle | hle
  · obtain ⟨v, hv, e, hx⟩ := time_old hk ht.1 hle
    rw [ht.2] at e
    have hzo : z ∈ (old d).trace := e ▸ run_mem _ hv
    rcases M.cases z hz with h1 | h1
    · exact absurd (M.pTime.trans_le h1.1) (not_lt.2 (hk.ft_old hzo).2)
    · have h2 : z ∈ (oldBanks d).contacts := contact_of (Pts.ret_old h hp h1.2.1) h1.2.2 (N64_6Fin.side_ne d)
      have h3 := ord_once oldO h2 ⟨hv, e.symm⟩
      exact le_antisymm ((hx z hzo).2.1 h3.le) ((hx z hzo).1.1 h3.ge)
  · obtain ⟨v, hv, e, hx⟩ := time_new h hk ht.1 hle
    rw [ht.2] at e
    have hzo := con_off h hp hk hz hv e.symm
    obtain ⟨w, w1, w2, -⟩ := N64_6Fin.con_new h hp hz hzo
    have hwY := (ord_bk h.inn.1).sub w1.1
    have : (Y d).run v = w := h.incl_inj (h.Y_cl (run_mem _ hv)) (h.Y_cl hwY) (e.symm.trans w2.symm)
    have h3 := ord_once h.inn.1 w1 ⟨hv, this⟩
    have h4 := hx w hwY (w2 ▸ hzo)
    rw [w2] at h4
    exact le_antisymm (h4.2.1 h3.le) (h4.1.1 h3.ge)

end

end IGBlueprint.Lib.N66_1Fin
