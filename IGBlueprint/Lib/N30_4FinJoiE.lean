import IGBlueprint.Lib.N30_4FinJoiD
import IGBlueprint.Lib.N30_4FinJoiDefs

/-!
# Node 30.4, `OneMoreJoin`: runs with one more request

`Reg.pcs`: the pieces of a compact run are closed pieces with marked points, `sc_iff`: `sameComponent` in
these terms. `snoc_iff`: the components after one more cut `t` of a ray. `J_sub`: relative integers as
differences of indices. `seed_rec`: the relative integers of the requests from one seed are read from the record.
`Kn.window`: the cut at the exit of a window which is used on an event of the older record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinJoi

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv
  IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_4Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}
  {r : SurveyRun d m Ω} {l : Ω → Fin n} {a b c : Ω → RayCut} {x : Ω}

section Geom

omit [MeasurableSpace Ω]

theorem active_iff (H : Reg r x) (i : Fin m) : r.active x i ↔ (r.pieces x i).Nonempty := by
  constructor
  · intro hi
    rw [show r.pieces x i = (r.s x i).seen d.b.U d.z (r.γ x) from ite_eq_left hi]
    exact ⟨_, (N30_2FinE.seen_connected (H.rg _) (H.fits i) hi (H.full i)).2.1⟩
  · rintro ⟨y, hy⟩
    by_contra hi
    rw [show r.pieces x i = ∅ from ite_eq_right hi] at hy
    exact hy

theorem _root_.IGBlueprint.Lib.N30_4Fin.Reg.pcs (H : Reg r x) : Pcs (r.pieces x) (r.anchor x) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · by_cases hi : r.active x i
    · rw [show r.pieces x i = (r.s x i).seen d.b.U d.z (r.γ x) from ite_eq_left hi]; exact H.closed_seen i
    · rw [show r.pieces x i = ∅ from ite_eq_right hi]; exact isClosed_empty
  · have hi := (active_iff H i).2 hi
    rw [show r.pieces x i = (r.s x i).seen d.b.U d.z (r.γ x) from ite_eq_left hi]
    have h1 := N30_2FinE.seen_connected (H.rg _) (H.fits i) hi (H.full i)
    exact ⟨h1.1.isPreconnected, h1.2.1⟩

theorem piece_sub (H : Reg r x) (i : Fin m) : r.pieces x i ⊆ points d.b.U := by
  by_cases hi : r.active x i
  · rw [show r.pieces x i = (r.s x i).seen d.b.U d.z (r.γ x) from ite_eq_left hi]
    exact seen_sub (H.rg _) (H.seeds _) (H.fits i)
  · rw [show r.pieces x i = ∅ from ite_eq_right hi]; exact empty_subset _

theorem sc_iff (i j : Fin m) : r.sameComponent x i j ↔ r.active x i ∧ r.active x j ∧
    Cc (r.pieces x) ∅ (r.anchor x i) (r.anchor x j) := by
  unfold SurveyRun.sameComponent Cc; rw [union_empty]

theorem sc_self (H : Reg r x) (i : Fin m) : r.sameComponent x i i ↔ r.active x i := by
  refine (sc_iff i i).trans ⟨fun h => h.1, fun h => ⟨h, h, ?_⟩⟩
  have h1 := (H.pcs.conn i ((active_iff H i).1 h)).2
  exact Cc.of_piece H.pcs h1 h1

theorem sc_symm {i j : Fin m} (h : r.sameComponent x i j) : r.sameComponent x j i := by
  rw [sc_iff] at *; exact ⟨h.2.1, h.1, h.2.2.symm⟩

theorem sc_trans {i j k : Fin m} (h : r.sameComponent x i j) (h' : r.sameComponent x j k) : r.sameComponent x i k := by
  rw [sc_iff] at *; exact ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

/-- Two pieces with a common point. -/
theorem sc_of (H : Reg r x) {i j : Fin m} {y : ℂ} (hi : y ∈ r.pieces x i) (hj : y ∈ r.pieces x j) :
    r.sameComponent x i j := by
  refine (sc_iff i j).2 ⟨(active_iff H i).2 ⟨y, hi⟩, (active_iff H j).2 ⟨y, hj⟩, ?_⟩
  exact (Cc.of_piece H.pcs (H.pcs.conn i ⟨y, hi⟩).2 hi).trans (Cc.of_piece H.pcs hj (H.pcs.conn j ⟨y, hj⟩).2)

/-- The index of the lift at the cut. -/
def idx (r : SurveyRun d m Ω) (x : Ω) (i : Fin m) : ℤ := (r.s x i).index d.b.U d.z (r.γ x)

theorem J_sub {i j : Fin m} (hi : r.active x i) (hj : r.active x j) : r.J x i - r.J x j = idx r x i - idx r x j := by
  unfold SurveyRun.J idx
  rw [ite_eq_left hi, ite_eq_left hj]; ring

/-! ### One more request -/

theorem sn_piece {t : ℝ} (hc : c x = .cut t) : (snocRun r l c).pieces x (Fin.last m) =
    Sn d.b.U (d.z (l x)) (r.γ x (l x)) t := by
  have h1 : (snocRun r l c).active x (Fin.last m) := by unfold SurveyRun.active; rw [snoc_last, hc]; simp
  rw [show (snocRun r l c).pieces x (Fin.last m) = _ from ite_eq_left h1, snoc_last, hc]; rfl

theorem sn_piece' (i : Fin m) : (snocRun r l c).pieces x i.castSucc = r.pieces x i := by
  unfold SurveyRun.pieces SurveyRun.active; rw [snoc_s]; rfl

theorem sn_active (i : Fin m) : (snocRun r l c).active x i.castSucc ↔ r.active x i := by
  unfold SurveyRun.active; rw [snoc_s]

theorem sn_active' : (snocRun r l c).active x (Fin.last m) ↔ c x ≠ .seed := by
  unfold SurveyRun.active; rw [snoc_last]

theorem sn_anchor (i : Fin m) : (snocRun r l c).anchor x i.castSucc = r.anchor x i := by
  unfold SurveyRun.anchor; rw [snoc_s]

theorem sn_anchor' : (snocRun r l c).anchor x (Fin.last m) = d.z (l x) := by
  unfold SurveyRun.anchor; rw [snoc_last]

theorem sn_idx (i : Fin m) : idx (snocRun r l c) x i.castSucc = idx r x i := by
  unfold idx; rw [snoc_s]; rfl

theorem sn_union {t : ℝ} (hc : c x = .cut t) : (⋃ i, (snocRun r l c).pieces x i) =
    (⋃ i, r.pieces x i) ∪ Sn d.b.U (d.z (l x)) (r.γ x (l x)) t := by
  ext y
  simp only [mem_iUnion, mem_union, Fin.exists_fin_succ', sn_piece', sn_piece hc]

/-- The requests whose component meets what the new ray has seen. -/
def Ht (r : SurveyRun d m Ω) (x : Ω) (B : Set ℂ) (i : Fin m) : Prop :=
  ∃ i', r.sameComponent x i i' ∧ (r.pieces x i' ∩ B).Nonempty

theorem ht_iff (H : Reg r x) (B : Set ℂ) {i : Fin m} (hi : r.active x i) :
    Ht r x B i ↔ Hits (r.pieces x) (r.anchor x) B i := by
  constructor
  · rintro ⟨i', h1, h2⟩; exact ⟨i', ((sc_iff _ _).1 h1).2.2, h2⟩
  · rintro ⟨i', h1, h2⟩
    exact ⟨i', (sc_iff _ _).2 ⟨hi, (active_iff H i').2 (h2.mono inter_subset_left), h1⟩, h2⟩

/-- **The components after one more request**: two old requests. -/
theorem snoc_iff (H : Reg r x) {t : ℝ} (hc : c x = .cut t) (i j : Fin m) :
    (snocRun r l c).sameComponent x i.castSucc j.castSucc ↔ r.sameComponent x i j ∨
      (Ht r x (Sn d.b.U (d.z (l x)) (r.γ x (l x)) t) i ∧ Ht r x (Sn d.b.U (d.z (l x)) (r.γ x (l x)) t) j) := by
  have hB := sn_geo (H.rg (l x)) t
  unfold SurveyRun.sameComponent
  rw [sn_active, sn_active, sn_anchor, sn_anchor, sn_union hc]
  constructor
  · rintro ⟨hi, hj, h⟩
    rcases (comp_add H.pcs hB.1.isClosed hB.2.1.isPreconnected ((active_iff H i).1 hi) ((active_iff H j).1 hj)).1 h with h | h
    · exact Or.inl ⟨hi, hj, by have := h; unfold Cc at this; rwa [union_empty] at this⟩
    · exact Or.inr ⟨(ht_iff H _ hi).2 h.1, (ht_iff H _ hj).2 h.2⟩
  · intro h
    have hij : r.active x i ∧ r.active x j := by
      rcases h with h | ⟨⟨_, h1, -⟩, _, h2, -⟩
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h1.1, h2.1⟩
    refine ⟨hij.1, hij.2, (comp_add H.pcs hB.1.isClosed hB.2.1.isPreconnected ((active_iff H i).1 hij.1)
      ((active_iff H j).1 hij.2)).2 ?_⟩
    rcases h with h | h
    · exact Or.inl ((sc_iff i j).1 h).2.2
    · exact Or.inr ⟨(ht_iff H _ hij.1).1 h.1, (ht_iff H _ hij.2).1 h.2⟩

/-- **The components after one more request**: an old request and the new one. -/
theorem snoc_iff' (H : Reg r x) {t : ℝ} (hc : c x = .cut t) (i : Fin m) :
    (snocRun r l c).sameComponent x i.castSucc (Fin.last m) ↔ Ht r x (Sn d.b.U (d.z (l x)) (r.γ x (l x)) t) i := by
  have hB := sn_geo (H.rg (l x)) t
  have h0 : (snocRun r l c).active x (Fin.last m) := by rw [sn_active', hc]; simp
  unfold SurveyRun.sameComponent
  rw [sn_active, sn_anchor, sn_anchor', sn_union hc]
  constructor
  · rintro ⟨hi, -, h⟩
    exact (ht_iff H _ hi).2 ((comp_new H.pcs hB.1.isClosed hB.2.1.isPreconnected ((active_iff H i).1 hi) hB.2.2).1 h)
  · intro h
    have hi : r.active x i := h.elim fun _ h => h.1.1
    exact ⟨hi, h0, (comp_new H.pcs hB.1.isClosed hB.2.1.isPreconnected ((active_iff H i).1 hi) hB.2.2).2 ((ht_iff H _ hi).1 h)⟩

end Geom

/-! ### Integers of the requests from one seed -/

/-- The relative integers of the active requests with a common seed. -/
def sd (r : SurveyRun d m Ω) (x : Ω) (i j : Fin m) : ℤ :=
  if r.active x i ∧ r.active x j ∧ d.z (r.s x i).label = d.z (r.s x j).label then r.J x i - r.J x j else 0

theorem seed_rec [NeZero n] (h : Geo P r) : Recovers P r.Z (sd r) := by
  obtain ⟨-, hcs⟩ := N30_2Fin.n30_2_of P r ⟨h.1, Or.inl h.2.1⟩ h.2.2
  choose _ f hf hfe using fun i j => hcs i j
  refine ⟨h.meas, fun L i j => f i j [entry L i, entry L j], measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
    (hf i j).comp (measurable_pairOf i j), ?_⟩
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (hfe i)] with x h1
  funext i j
  have hp : [entry (r.Z x) i, entry (r.Z x) j] = r.pairData i j x :=
    (pair_eq_of_record d.b.U d.z (r.γ x) (r.s x) i j).symm
  rw [hp]; exact h1 i j

/-- Which requests are active, and their labels. -/
theorem act_rec [NeZero n] (h : Geo P r) : Recovers P r.Z fun x i => ((r.s x i).label, decide (r.active x i)) := by
  refine ⟨h.meas, fun L i => (lb (m := m) L i, !fl (m := m) L i), measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).comp measurable_lb).prodMk ((measurable_of_countable Bool.not).comp
      ((measurable_pi_apply i).comp measurable_fl)), ae_of_all _ fun x => funext fun i => Prod.ext (lb_run r x i) ?_⟩
  show (!fl (m := m) (r.Z x) i) = _
  rw [fl_run]
  unfold flags SurveyRun.active
  by_cases h : (r.s x i).atCut = .seed <;> simp [h]

/-! ### The cut at the exit of a window -/

/-- The cut `c` or the exit of the window `W k`, whichever is first, on the event `G`; otherwise no cut. -/
def wc (r : SurveyRun d m Ω) (l : Ω → Fin n) (W : ℕ → Fin n → Window) (c : Ω → RayCut) (G : Set Ω) (k : ℕ) (x : Ω) :
    RayCut := if x ∈ G then .cut (min (tcv (c x)) (ex d.b.U d.z W (r.γ x) (l x) k)) else .seed

variable {W : ℕ → Fin n → Window} {G : Set Ω}

omit [MeasurableSpace Ω] in
theorem wc_bef (k : ℕ) {s : ℝ} : Bef (wc r l W c G k x) s ↔ x ∈ G → tcv (c x) ≤ s ∨ ex d.b.U d.z W (r.γ x) (l x) k ≤ s := by
  unfold wc
  split_ifs with h
  · simp [Bef, tcv, h]
  · simp [Bef, h]

/-- The exit of a window comes not after the time `t`: this is read from the record cut at `t`. -/
theorem rd_exit [NeZero n] (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hW : ∀ k i, exitWindow (W k i) (around d.b.U (d.z i))) (k : ℕ) (t : ℝ) :
    Rd P (snocRun r l fun _ => .cut t).Z {x | ex d.b.U d.z W (r.γ x) (l x) k ≤ t} := by
  refine ⟨(fun M => entry M m) ⁻¹' OutE d.b.U d.z W k, (measurable_entry m) (measurableSet_OutE d.b.U d.z W k), ?_⟩
  filter_upwards [hrg] with x hx
  rw [mem_preimage, entry_snocZ]
  exact (mem_OutE hx hW k t 0).symm

theorem Kn.window [NeZero n] (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hW : ∀ k i, exitWindow (W k i) (around d.b.U (d.z i))) (h : Kn P r l c) (h0 : ∀ᵐ x ∂P, c x ≠ .seed)
    (hG : Rd P r.Z G) (k : ℕ) : Kn P r l (wc r l W c G k) := by
  refine ⟨h.lab, hG.compl.congr (ae_of_all _ fun x => ?_), fun t => ?_, ae_of_all _ fun x => ?_, ?_⟩
  · show x ∉ G ↔ wc r l W c G k x = .seed
    unfold wc; split_ifs with h1 <;> simp [h1]
  · have h1 : Rd P (snocRun r l fun _ => .cut t).Z G := hG.comp (measurable_take m) (ae_of_all _ fun x => take_snocZ x)
    refine ((h1.inter ((h.time t).compl.inter (rd_exit hrg hW k t).compl)).compl).congr ?_
    filter_upwards [h0] with x hx
    show ¬ (x ∈ G ∧ ¬ Bef (c x) t ∧ ¬ _ ≤ t) ↔ Bef _ t
    rw [wc_bef]
    simp only [Bef, hx, false_or]
    show ¬ (x ∈ G ∧ ¬ _ ∧ ¬ (ex _ _ _ _ _ _ ≤ t)) ↔ _
    tauto
  · unfold wc; split_ifs <;> simp
  · filter_upwards [h.valid, h.full, h0] with x h1 h2 h3
    unfold wc
    split_ifs
    · rw [cut_of h2 h3] at h1
      exact live_mono h1 (min_le_left _ _)
    · trivial

end IGBlueprint.Lib.N30_4FinJoi
