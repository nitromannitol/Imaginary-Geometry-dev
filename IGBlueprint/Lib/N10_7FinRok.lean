import IGBlueprint.Lib.N10_7FinSmi
import IGBlueprint.Lib.N12_1FinRem
import IGBlueprint.Lib.N7_3Fin

/-!
# Node 10.7: both passes of a side run

`dat_up`, `dat_dn`: the walls of both passes have their values and jumps in one finite set. `run_ok`: a side
run satisfies the standing facts almost surely. `run_fam`: both passes are families with the outer charts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_1Fin (bk fill_bk measurable_bk bk_congr arcH measurable_arcH mvU mvM mvU_valid top_eq
  flip_eq flip_valid)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim cht_congr dnMap measurable_dnMap Two two_of remaining_length
  count_le middle_side1 opp_opp)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart)

/-- The values that can occur on the wall of the first pass. -/
def A0 (b : ℝ) (js : List ℝ) : Set ℝ :=
  insert 0 ((fun l : List ℝ => b + l.sum) '' {l | l ∈ js.sublists} ∪ {x | x ∈ js})

/-- Values and differences of values. -/
def Ap (A : Set ℝ) : Set ℝ := A ∪ image2 (fun x y => x - y) A A

theorem finite_A0 (b : ℝ) (js : List ℝ) : (A0 b js).Finite :=
  (((js.sublists.finite_toSet).image _).union js.finite_toSet).insert 0

theorem finite_Ap {A : Set ℝ} (h : A.Finite) : (Ap A).Finite := h.union (h.image2 _ h)

theorem dat_mono {A A' : Set ℝ} {N N' : ℕ} {u : Wall} (h : WData A N u) (hA : A ⊆ A') (hN : N ≤ N') :
    WData A' N' u :=
  ⟨h.valid, hA h.bot, fun r hr => hA (h.val r hr), fun m hm => hA (h.jump m hm), h.len.trans hN⟩

theorem val_filter (u : Wall) (r : ℝ) :
    u.val r = u.bottom + ((u.steps.filter fun m => m.1 ≤ r).map Prod.snd).sum := by
  rw [N7_3Fin.val_eq]
  congr 1
  induction u.steps with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h : a.1 ≤ r
    · simp [h]
    · simp [h]

theorem dat_up {u : Wall} (hu : u.valid) {b : ℝ} {js : List ℝ} (hb : u.bottom = b)
    (hj : u.steps.map Prod.snd = js) : WData (A0 b js) js.length u where
  valid := hu
  bot := Or.inr (Or.inl ⟨[], List.mem_sublists.2 (List.nil_sublist js), by simp [hb]⟩)
  val r _ := by
    refine Or.inr (Or.inl ⟨_, ?_, by rw [val_filter u r, hb]⟩)
    show _ ∈ js.sublists
    rw [List.mem_sublists, ← hj]
    exact List.filter_sublist.map _
  jump m hm := by
    refine Or.inr (Or.inr ?_)
    show m.2 ∈ js
    rw [← hj]
    exact List.mem_map_of_mem hm
  len := by rw [← hj, List.length_map]

theorem exists_before {M : ℝ} (hM : 0 < M) (l : List (ℝ × ℝ)) (h : ∀ i ∈ l, i.1 < M) :
    ∃ r, 0 ≤ r ∧ r < M ∧ ∀ i ∈ l, i.1 ≤ r := by
  induction l with
  | nil => exact ⟨0, le_rfl, hM, fun i hi => absurd hi List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨r, h1, h2, h3⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    refine ⟨max r a.1, h1.trans (le_max_left _ _), max_lt h2 (h a List.mem_cons_self), fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact le_max_right _ _
    · exact (h3 i hi).trans (le_max_left _ _)

/-- A jump is the difference of two values. -/
theorem jump_val {u : Wall} (hu : u.valid) {m : ℝ × ℝ} (hm : m ∈ u.steps) :
    ∃ r, 0 ≤ r ∧ m.2 = u.val m.1 - u.val r := by
  obtain ⟨h1, h2⟩ := (valid_iff u).1 hu
  have hm0 := h2 m hm
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hm
  rw [hl, List.pairwise_append] at h1
  obtain ⟨-, h3, h4⟩ := h1
  have h5 := (List.pairwise_cons.1 h3).1
  have h6 : ∀ i ∈ l₁, i.1 < m.1 := fun i hi => h4 i hi m List.mem_cons_self
  obtain ⟨r, r1, r2, r3⟩ := exists_before hm0 l₁ h6
  refine ⟨r, r1, ?_⟩
  have e1 : (u.steps.filter fun i => i.1 ≤ m.1) = l₁ ++ [m] := by
    rw [hl, List.filter_append, List.filter_cons]
    rw [List.filter_eq_self.2 fun i hi => decide_eq_true (h6 i hi).le,
      List.filter_eq_nil_iff.2 fun i hi => by simpa using h5 i hi]
    simp
  have e2 : (u.steps.filter fun i => i.1 ≤ r) = l₁ := by
    rw [hl, List.filter_append, List.filter_cons]
    rw [List.filter_eq_self.2 fun i hi => decide_eq_true (r3 i hi),
      List.filter_eq_nil_iff.2 fun i hi => by simpa using r2.trans (h5 i hi)]
    simp [r2]
  rw [val_filter, val_filter, e1, e2, List.map_append, List.sum_append]
  simp

theorem flip_ends {u : Wall} (hu : u.valid) : u.flip.bottom = -u.top ∧ u.flip.top = -u.bottom := by
  have e := flip_eq hu
  refine ⟨by rw [e], ?_⟩
  rw [top_eq, e]
  have h := top_eq u
  show -u.top + ((u.steps.reverse.map fun x => ((x.1)⁻¹, x.2)).map Prod.snd).sum = _
  rw [List.map_map, show (Prod.snd ∘ fun x : ℝ × ℝ => ((x.1)⁻¹, x.2)) = Prod.snd from rfl, List.map_reverse,
    List.sum_reverse, h]
  ring

/-- **The wall of the second pass.** -/
theorem dat_dn {p : Pass} (hk : ordinary p.k) (hR : Regular p) (hg : p.good) {A : Set ℝ} (h0 : (0 : ℝ) ∈ A)
    {N : ℕ} (h : WData A N p.data) : WData (Ap A) (4 * N + 9) p.remaining.flip := by
  have hv : p.remaining.valid := (data_of_remaining hg).1
  have hval : ∀ r, 0 ≤ r → p.remaining.val r ∈ A := fun r hr => by
    refine val_of_ae (p := fun v => v ∈ A) ?_ hr
    filter_upwards [hg.2.2.2.2.2.2.1.2.2] with x hx
    rw [hx]
    unfold Pass.exposed
    split_ifs
    · exact h.val _ (abs_nonneg _)
    · exact h0
  have hneg : ∀ x ∈ A, -x ∈ Ap A := fun x hx => Or.inr ⟨0, h0, x, hx, zero_sub x⟩
  have hfv := flip_valid hv
  have htop : p.remaining.top ∈ A := by
    obtain ⟨r, h1, h2⟩ := ((val_top (u := p.remaining)).and (eventually_ge_atTop 0)).exists
    rw [← h1]; exact hval r h2
  refine ⟨hfv, by rw [(flip_ends hv).1]; exact hneg _ htop, fun r hr => ?_, fun m hm => ?_, ?_⟩
  · refine val_of_ae (p := fun v => v ∈ Ap A) ?_ hr
    have hfin : (((p.remaining.steps.map fun m => (m.1)⁻¹).toFinset : Finset ℝ) : Set ℝ).Finite :=
      Finset.finite_toSet _
    have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (((p.remaining.steps.map fun m => (m.1)⁻¹).toFinset : Finset ℝ) : Set ℝ) :=
      compl_mem_ae_iff.2 (hfin.measure_zero _)
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Ioi] with x hx hx0
    rw [flip_val' hv hx0 fun m hm he => hx ?_]
    · exact hneg _ (hval _ (inv_nonneg.2 (le_of_lt hx0)))
    · rw [Finset.mem_coe, List.mem_toFinset]
      exact List.mem_map.2 ⟨m, hm, by rw [he, inv_inv]⟩
  · rw [flip_eq hv] at hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    have hi := List.mem_reverse.1 hi
    obtain ⟨r, h1, h2⟩ := jump_val hv hi
    exact Or.inr ⟨_, hval _ (((valid_iff _).1 hv).2 i hi).le, _, hval r h1, h2.symm⟩
  · rw [flip_eq hv, List.length_map, List.length_reverse]
    have := remaining_length hk h.valid hR
    have := h.len
    omega

/-- A bound for the values. -/
theorem dat_bound {A : Set ℝ} (hA : A.Finite) : ∃ B, 0 ≤ B ∧ ∀ {N : ℕ} {u : Wall}, WData A N u →
    ∀ r, 0 ≤ r → u.val r ≤ B := by
  obtain ⟨B, hB⟩ := hA.bddAbove
  exact ⟨max B 0, le_max_right _ _, fun h r hr => (hB (h.val r hr)).trans (le_max_left _ _)⟩

/-- The number of pieces. -/
theorem dat_len {p : Pass} (hk : ordinary p.k) (hR : Regular p) {A : Set ℝ} {N : ℕ} (h : WData A N p.data)
    {n : ℕ} (hn : (p.cursor n).done = false) : n ≤ N + 1 := by
  have h1 := (st_all hk h.valid hR n hn).2
  have h2 : (ahead (p.cursor 0).w p.side).card ≤ p.data.steps.length + 1 := count_le p.k p.side h.valid
  have := h.len
  omega

/-! ### Side runs -/

/-- What the comparison fixes about a side run: the last value `b` at the bottom and the list of jumps. -/
structure Drn (k : ℝ) (s : Side) (b : ℝ) (js : List ℝ) (r : SideRun) : Prop where
  hk : r.k = k
  hs : r.s = s
  val : r.u.valid
  mid : Middle r.M
  bot : r.u.bottom = b
  jmp : r.u.steps.map Prod.snd = js

/-- The common finite set of values. -/
def Av (b : ℝ) (js : List ℝ) : Set ℝ := A0 b js ∪ Ap (A0 b js)

/-- The common bound for the number of steps. -/
def Nv (js : List ℝ) : ℕ := 4 * js.length + 9

theorem finite_Av (b : ℝ) (js : List ℝ) : (Av b js).Finite := (finite_A0 b js).union (finite_Ap (finite_A0 b js))

/-- The almost sure facts of a side run. -/
structure RunAE (b : ℝ) (js : List ℝ) (r : SideRun) (h : HField) : Prop where
  mid : Side1 r.s.opp r.M r.disk
  reg : ∀ c, Regular (psg r h c)
  dat : ∀ c, WData (Av b js) (Nv js) (psg r h c).data
  ub : (psg r h false).data.bottom = b
  ut : (psg r h false).data.top = b + js.sum
  db : (psg r h true).data.bottom = -min (b + js.sum) 0
  dt : (psg r h true).data.top = -min b 0

variable {k : ℝ} {s : Side} {b : ℝ} {js : List ℝ} {r : SideRun}

theorem Drn.side (hr : Drn k s b js r) : Side1 r.s.opp r.M r.disk := by
  have := middle_side1 hr.mid r.s.opp
  rwa [opp_opp] at this

/-- The wall in the side disk. -/
theorem Drn.wall (hr : Drn k s b js r) : (r.u.inSide r.disk).valid ∧ (r.u.inSide r.disk).bottom = b ∧
    (r.u.inSide r.disk).steps.map Prod.snd = js := by
  obtain ⟨T, hT, h⟩ := exists_disk hr.mid r.s
  have e : r.u.inSide r.disk = mvU T r.u := h r.u hr.val
  rw [e]
  refine ⟨mvU_valid hT.t0 hr.val, hr.bot, ?_⟩
  rw [← hr.jmp]
  show (r.u.steps.map fun m => (T m.1, m.2)).map Prod.snd = _
  rw [List.map_map]; rfl

theorem Drn.two (hk : ordinary k) (hr : Drn k s b js r) : Two r.k r.s (r.u.inSide r.disk) := by
  have hk' : ordinary r.k := by rw [hr.hk]; exact hk
  obtain ⟨-, -, -, h1, h2, -⟩ := N7_3Fin.n7_3_of r.k r.s (r.u.inSide r.disk) hk' hr.wall.1
  exact two_of hk' hr.wall.1 h1 h2 (N8_1Fin.dbl_of (N8_1Fin.base_of N7_3Fin.n7_3_of hk' hr.wall.1)).meas

theorem Drn.ae (hk : ordinary k) (hr : Drn k s b js r) : ∀ᵐ h ∂r.law, RunAE b js r h := by
  have hk' : ordinary r.k := by rw [hr.hk]; exact hk
  have hT := hr.two hk
  obtain ⟨w1, w2, w3⟩ := hr.wall
  filter_upwards [hT.regU, hT.regD, N12_1Fin.rem_ae hk' w1] with h h1 h2 h3
  have hup : WData (A0 b js) js.length (psg r h false).data := dat_up w1 w2 w3
  obtain ⟨m, a0, a1⟩ := exists_end (p := psg r h false) hk' w1 h1
  have hg := (end_at (p := psg r h false) hk' w1 h1 a0 a1).1
  have hdn := dat_dn (p := psg r h false) hk' h1 hg (Or.inl rfl) hup
  have hv := (data_of_remaining hg).1
  have htop : (r.u.inSide r.disk).top = b + js.sum := by rw [top_eq, w2, w3]
  refine ⟨hr.side, fun c => ?_, fun c => ?_, w2, htop, ?_, ?_⟩
  · cases c
    · exact h1
    · exact h2
  · cases c
    · exact dat_mono hup subset_union_left (by unfold Nv; omega)
    · exact dat_mono hdn subset_union_right le_rfl
  · show (upPass _ _ _ h).remaining.flip.bottom = _
    rw [← htop, ← h3.2]; exact (flip_ends hv).1
  · show (upPass _ _ _ h).remaining.flip.top = _
    rw [← w2, ← h3.1]; exact (flip_ends hv).2

theorem outside_eq (hr : Drn k s b js r) (c : Bool) (n : ℕ) : r.outside (c, n) = if c then s.opp else s := by
  rw [← hr.hs]; rfl

theorem displacement_eq (hr : Drn k s b js r) (e : End) : e.displacement r.u = if aw e then -(b + js.sum) else b := by
  have h : r.u.top = b + js.sum := by rw [top_eq, hr.bot, hr.jmp]
  cases e
  · exact hr.bot
  · show -r.u.top = _; rw [h]; rfl

/-- **A side run satisfies the standing facts almost surely.** -/
theorem Drn.ok (hk : ordinary k) (hr : Drn k s b js r) (e : End) : ∀ᵐ h ∂r.law, RunOK r e h := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hk' : ordinary r.k := by rw [hr.hk]; exact hk
  have hP : IsProbabilityMeasure r.law := N7_1F.isProb_word r.k _
  have hT := hr.two hk
  obtain ⟨B, hB0, hB⟩ := dat_bound (finite_Av b js)
  have hae := hr.ae hk
  have hn0 : b + js.sum ≤ 0 → ∀ᵐ h ∂r.law, ∀ m, Act (psg r h false) m → (stg (psg r h false) m).life ≠ ⊤ :=
    fun hle => never_complete (s := r.s) (F := fun h => psg r h false) hk' hT.up (fun _ => rfl) (fun _ => rfl) hB0
      (hae.mono fun h hh => ⟨hh.reg _, (hh.dat _).valid, hB (hh.dat _)⟩)
      (hae.mono fun h hh => by rw [hh.ut]; exact hle)
  have hn1 : 0 ≤ b → ∀ᵐ h ∂r.law, ∀ m, Act (psg r h true) m → (stg (psg r h true) m).life ≠ ⊤ :=
    fun hle => never_complete (s := r.s.opp) (F := fun h => psg r h true) hk' hT.dn (fun _ => rfl) (fun _ => rfl) hB0
      (hae.mono fun h hh => ⟨hh.reg _, (hh.dat _).valid, hB (hh.dat _)⟩)
      (hae.mono fun h hh => by rw [hh.dt, min_eq_right hle, neg_zero])
  have hn : ∀ᵐ h ∂r.law, ∀ c, (psg r h c).data.top ≤ 0 → ∀ m, Act (psg r h c) m → (stg (psg r h c) m).life ≠ ⊤ := by
    refine ae_all_iff.2 fun c => ?_
    cases c
    · by_cases hle : b + js.sum ≤ 0
      · exact (hn0 hle).mono fun h hh _ => hh
      · exact hae.mono fun h hh h2 => absurd (hh.ut ▸ h2) hle
    · by_cases hle : 0 ≤ b
      · exact (hn1 hle).mono fun h hh _ => hh
      · refine hae.mono fun h hh h2 => absurd h2 ?_
        rw [hh.dt, min_eq_left (not_le.1 hle).le]
        linarith [not_le.1 hle]
  filter_upwards [hae, hn] with h hh hnn
  refine ⟨hk', hh.mid, hh.reg, fun c => (hh.dat c).valid, ⟨B, hB0, fun c => hB (hh.dat c)⟩, hnn, ?_, ?_⟩
  · rw [displacement_eq hr]
    cases e
    · show 0 < (psg r h false).data.bottom ↔ _; rw [hh.ub]; rfl
    · show 0 < (psg r h true).data.bottom ↔ 0 < -(b + js.sum)
      rw [hh.db]
      rcases min_cases (b + js.sum) 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> constructor <;> intro h3 <;> linarith
  · rw [displacement_eq hr]
    cases e
    · show 0 < (psg r h true).data.top ↔ b < 0
      rw [hh.dt]
      rcases min_cases b 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> constructor <;> intro h3 <;> linarith
    · show 0 < (psg r h false).data.top ↔ -(b + js.sum) < 0
      rw [hh.ut]; constructor <;> intro h3 <;> linarith

/-- The bound for the number of pieces. -/
def Mv (js : List ℝ) : ℕ := Nv js + 1

/-- **The common bounds of all side runs.** -/
theorem exists_bounds (hk : ordinary k) (b : ℝ) (js : List ℝ) :
    ∃ (B : ℝ) (G : Set (List ℝ)), 0 ≤ B ∧ G.Finite ∧ ∀ {s : Side} {r : SideRun}, Drn k s b js r →
      ∀ (e : End) (c : Bool), Fam k (if c then s.opp else s) B G (Mv js) r.law (prr r c) (fun h => psg r h c) id
        (outF r.s (f0 r e)) := by
  obtain ⟨B, hB0, hB⟩ := dat_bound (finite_Av b js)
  have h0 : (0 : ℝ) ∈ Av b js := Or.inl (Or.inl rfl)
  choose G hG hGm using fun σ : Side => wts_mem k hk σ (finite_Av b js) h0 (Nv js) (Mv js)
  refine ⟨B, G .left ∪ G .right, hB0, (hG _).union (hG _), fun {s r} hr e c => ?_⟩
  have hk' : ordinary r.k := by rw [hr.hk]; exact hk
  have hT := hr.two hk
  refine ⟨?_, fun h => by rw [psg_k, hr.hk], fun h => by rw [psg_side, hr.hs], measurable_id, measurable_outF _ _, ?_⟩
  · rw [← hr.hk]
    cases c
    · exact fresh_embed hT.up embed_none
    · exact fresh_embed hT.dn embed_some
  · filter_upwards [hr.ae hk, hr.ok hk e] with h hh H
    refine ⟨hh.reg c, (hh.dat c).valid, hB (hh.dat c), cht_congr (H.out_cht c) (outF_out H c), fun m hm h0 σ => ?_⟩
    have := hGm (psg r h c).side (psg r h c) (by rw [psg_k, hr.hk]) rfl (hh.reg c) (hh.dat c) m hm h0 σ
    cases h2 : (psg r h c).side <;> rw [h2] at this
    · exact Or.inl this
    · exact Or.inr this

/-- The totals of the words of a pass. -/
theorem totals {e : End} {h : HField} (H : RunOK r e h) (c : Bool) {m : ℕ}
    (h0 : ((psg r h c).cursor m).done = false) :
    ((psg r h c).cursor m).w.total (psg r h c).side = -2 + (psg r h c).data.top ∧
      ((psg r h c).cursor m).w.total (psg r h c).side.opp = avoid r.k := by
  have := total_eq (H.ord c) (st_all (H.ord c) (H.val c) (H.reg c) m h0).1
  rwa [psg_k] at this

end IGBlueprint.Lib.N10_7Fin
