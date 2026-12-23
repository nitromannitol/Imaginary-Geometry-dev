import IGBlueprint.Lib.N57_2FinDet
import IGBlueprint.Lib.N57_2FinCls
import IGBlueprint.Lib.N57_2FinAer

/-!
# Node 57.2: the facts at one field, and the late cells on a fibre

`Pth`: the facts which hold at almost every field. `past_eq`, `Pth.det'`: two fields with the same past and the same later banks have the same banks and the
same field map. `late_ev`: finitely many disks are late for all large indices. `fib_cells`: the late cells under a law on a fibre.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N49_2Fin (RR JR FineR fineRStep word_ok cr tl ix lvl ul gq markovR timeStep ResR)
open IGBlueprint.Lib.N49_1Fin (RT qs qs_ex Cu)
open IGBlueprint.Lib.N36_2Fin (J)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N59_2Fin (wc)

variable {K : ℝ} {s : Side} {v : ℂ} {n : ℕ} {g g₂ : HField}

/-- The gap at the time `tl n` is the level `n`. -/
def Sn (K : ℝ) (s : Side) (v : ℂ) (n : ℕ) : Set HField := {g | gq (ix s) (RR K s v g) (tl K s v n g) = lvl s n}

/-- The past of the time `tl n`, read at the times `qs`. -/
def Fp (K : ℝ) (s : Side) (v : ℂ) (n : ℕ) (g : HField) : ℝ≥0 × (ℕ → ℝ × ℝ) := (tl K s v n g, fun k => oneMark (RR K s v g) (ix s) (tl K s v n g) (qs k))

/-- The banks of the later path. -/
def Zb (K : ℝ) (s : Side) (n : ℕ) : HField → BankPair := geometricBanks K .bare (ul s n)

theorem Sn_v (h : g ∈ Sn K s v n) : (cr K s v g (tl K s v n g)).separated ∧ (cr K s v g (tl K s v n g)).v = ul s n := by
  have e : (cr K s v g (tl K s v n g)).gap = lvl s n := h
  exact ⟨by unfold OneCut.separated; rw [e]; exact N49_2Fin.lvl_mem s n, by unfold OneCut.v ul; rw [e]⟩

structure Pth (K : ℝ) (s : Side) (v : ℂ) (g : HField) : Prop where
  fine : FineR s v (RR K s v g)
  gen : AllGen (RR K s v g).W
  lift : fullLift K (s.rootWord K) v g = liftC (RR K s v g)
  isb : Is (geometricBanks K (s.rootWord K) v g) (liftC (RR K s v g))
  occ : (geometricBanks K (s.rootWord K) v g).occupiedAt v (liftC (RR K s v g))
  cuts : ∀ ε > 0, ∃ t < ε, Rcut (RR K s v g) t
  step : ∀ n, g ∈ Sn K s v n → Stp (RR K s v g) (tl K s v n g) (RT K (ul s n) (gN K s v n g)) (ul s n) (Zb K s n (gN K s v n g)) ∧
    fullLift K .bare (ul s n) (gN K s v n g) = liftC (RT K (ul s n) (gN K s v n g))
  ev : ∀ᶠ n in atTop, g ∈ Sn K s v n
  tends : Tendsto (fun n => tl K s v n g) atTop (𝓝 0)

theorem pth_ae (h35 : Open35_3) (h50 : Used50_2) (hK : narrow K) (s : Side) (hv : v ∈ H) : ∀ᵐ g ∂JR K s, Pth K s v g := by
  obtain ⟨ht1, ht2⟩ := timeStep (fineRStep h35) K s hK v hv
  have h1 : ∀ n, ∀ᵐ g ∂(JR K s).restrict {g | (cr K s v g (tl K s v n g)).separated}, Plain K (ul s n) (gN K s v n g) ∧
      ResR (ix s) (RR K s v g) (RT K (cr K s v g (tl K s v n g)).v (gN K s v n g)) (tl K s v n g) := fun n => by
    have hM := markovR h35 K s hK v hv _ (ht1 n)
    filter_upwards [const_ae hM.1 (plain_ae h35 h50 hK (N49_2Fin.ul_mem s n)), hM.2] with g h2 h3
    exact ⟨h2, h3.2⟩
  have h2 : ∀ᵐ g ∂JR K s, ∀ n, (cr K s v g (tl K s v n g)).separated → Plain K (ul s n) (gN K s v n g) ∧
      ResR (ix s) (RR K s v g) (RT K (cr K s v g (tl K s v n g)).v (gN K s v n g)) (tl K s v n g) :=
    ae_all_iff.2 fun n => (ae_restrict_iff'₀ (N49_2Fin.mapMeasR h35 K s hK v hv _ (ht1 n).1).1).1 (h1 n)
  filter_upwards [h2, ht2, good_ae h35 hK s hv, cuts_ae h35 hK s hv, geo_ae h35 h50 hK s hv] with g h3 h4 h5 h6 h7
  obtain ⟨F, hA⟩ := h5
  obtain ⟨e, Z, hZ, hp, eZ, -⟩ := h7
  refine ⟨F, hA, e, eZ ▸ hZ, ?_, h6, fun n hn => ?_, h4.1, h4.2.2⟩
  · rw [eZ, ← e]; exact hp.2.2.2.2
  · obtain ⟨hs, ev⟩ := Sn_v hn
    obtain ⟨hP, hR⟩ := h3 n hs
    rw [ev] at hR
    exact ⟨⟨⟨_, fun t => (hR t).1⟩, hP.whole, hP.gen, hP.fine.start, N49_2Fin.ul_mem s n, hP.occ⟩, hP.lift⟩

/-! ### The same past -/

theorem past_eq (h : Pth K s v g) (h₂ : Pth K s v g₂) (e : Fp K s v n g = Fp K s v n g₂) : tl K s v n g = tl K s v n g₂ ∧
    (∀ u ≤ tl K s v n g, (RR K s v g).W u = (RR K s v g₂).W u) ∧ ∀ u ≤ tl K s v n g, (RR K s v g).V (ix s) u = (RR K s v g₂).V (ix s) u := by
  have eT : tl K s v n g = tl K s v n g₂ := congrArg Prod.fst e
  have hc : ∀ {r : Radial}, FineR s v r → ∀ T : ℝ≥0, Continuous fun u => oneMark r (ix s) T u := fun F T =>
    (F.cW.comp (continuous_const.min continuous_id)).prodMk ((F.cV (ix s)).comp (continuous_const.min continuous_id))
  have key : oneMark (RR K s v g) (ix s) (tl K s v n g) = oneMark (RR K s v g₂) (ix s) (tl K s v n g₂) :=
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer (hc h.fine _) (hc h₂.fine _) (congrArg Prod.snd e)
  refine ⟨eT, fun u hu => ?_, fun u hu => ?_⟩
  · have h1 := congrArg Prod.fst (congrFun key u)
    simp only [oneMark, min_eq_right hu, min_eq_right (hu.trans eT.le)] at h1; exact h1
  · have h1 := congrArg Prod.snd (congrFun key u)
    simp only [oneMark, min_eq_right hu, min_eq_right (hu.trans eT.le)] at h1; exact h1

theorem field_past (h : Pth K s v g) (h₂ : Pth K s v g₂) (e : Fp K s v n g = Fp K s v n g₂) (k : HField) :
    (cr K s v g (tl K s v n g)).field K k = (cr K s v g₂ (tl K s v n g₂)).field K k := by
  obtain ⟨eT, eW, eV⟩ := past_eq h h₂ e
  have e1 : (cr K s v g (tl K s v n g)).W = (cr K s v g₂ (tl K s v n g₂)).W := by
    show (RR K s v g).W (tl K s v n g) = (RR K s v g₂).W (tl K s v n g₂); rw [eW _ le_rfl, eT]
  have e2 : (cr K s v g (tl K s v n g)).V = (cr K s v g₂ (tl K s v n g₂)).V := by
    show (RR K s v g).V (ix s) (tl K s v n g) = (RR K s v g₂).V (ix s) (tl K s v n g₂); rw [eV _ le_rfl, eT]
  have e3 : (cr K s v g (tl K s v n g)).v = (cr K s v g₂ (tl K s v n g₂)).v := by unfold OneCut.v OneCut.gap; rw [e1, e2]
  have e4 : (cr K s v g (tl K s v n g)).F = (cr K s v g₂ (tl K s v n g₂)).F := by unfold OneCut.F; rw [e2, e3]
  have e5 : (cr K s v g (tl K s v n g)).α = (cr K s v g₂ (tl K s v n g₂)).α := by funext z; unfold OneCut.α; rw [e2, e3]
  unfold OneCut.field
  rw [e4, e5]
  show coordField hWin _ _ _ ((RR K s v g).rechart 0 (chi K) 0 (tl K s v n g) (diskTargetField K v k)) =
    coordField hWin _ _ _ ((RR K s v g₂).rechart 0 (chi K) 0 (tl K s v n g₂) (diskTargetField K v k))
  rw [← eT, N24_2Fin.rechart_congr (N23_1.radialInv_eq_of_prefix fun u hu => eW u hu)]

/-- **The banks are a function of the past and the later banks.** -/
theorem Pth.det' (h : Pth K s v g) (h₂ : Pth K s v g₂) (hn : g ∈ Sn K s v n) (hn₂ : g₂ ∈ Sn K s v n) (e : Fp K s v n g = Fp K s v n g₂)
    (eZ : Zb K s n (gN K s v n g) = Zb K s n (gN K s v n g₂)) : geometricBanks K (s.rootWord K) v g = geometricBanks K (s.rootWord K) v g₂ := by
  obtain ⟨eT, eW, -⟩ := past_eq h h₂ e
  have S₁ := (h.step n hn).1
  have S₂ := (h₂.step n hn₂).1
  rw [← eT, ← eZ] at S₂
  exact det h.fine.start h₂.fine.start h.fine.whole' h.gen h₂.fine.whole' h₂.gen eW S₁ S₂ h.isb h₂.isb

/-! ### Late disks -/

/-- A cut of the path after the time `tl n`, with clocks. -/
structure Cl (K : ℝ) (s : Side) (v : ℂ) (n : ℕ) (g : HField) (t : ℝ≥0) (κ κ' : ℝ≥0 → ℝ) : Prop where
  mem : g ∈ Sn K s v n
  k : Kap (RR K s v g) κ
  L : Lo (RR K s v g) (tl K s v n g) t (RT K (ul s n) (gN K s v n g)) (ul s n) (Zb K s n (gN K s v n g)) κ'

/-- The part of the later banks. -/
def Bl (K : ℝ) (s : Side) (v : ℂ) (n : ℕ) (g : HField) (t : ℝ≥0) (κ' : ℝ≥0 → ℝ) : BankPair :=
  Tb (Zb K s n (gN K s v n g)) (liftC (RT K (ul s n) (gN K s v n g))) (κ' t)

/-- The disks which are images of late disks. -/
def Ld (K : ℝ) (s : Side) (v : ℂ) (n : ℕ) (g : HField) (t : ℝ≥0) (κ' : ℝ≥0 → ℝ) : Set Chamber :=
  (fun C : Chamber => C.image (Ph (RR K s v g).W (tl K s v n g))) '' (Bl K s v n g t κ').disks

/-- **Finitely many disks are late** for all large indices. -/
theorem late_ev (h : Pth K s v g) (A : Finset Chamber) (hA : ∀ C ∈ A, C ∈ (geometricBanks K (s.rootWord K) v g).disks) :
    ∀ᶠ n in atTop, ∃ t κ κ', Cl K s v n g t κ κ' ∧ ∀ C ∈ A, C ∈ Ld K s v n g t κ' := by
  obtain ⟨κ, k⟩ := exists_kap h.fine.whole' h.gen
  have hP := pre_of_ordered h.isb.ord
  have hpos : ∀ C ∈ A, 0 < C.last (liftC (RR K s v g)) := fun C hC =>
    (N4_1.firstTime_mem _ _).1.trans_lt (hP.tiled.1 C (hA C hC)).2.2.2.1
  obtain ⟨ε, hε, hεA⟩ : ∃ ε > 0, ∀ C ∈ A, ε ≤ C.last (liftC (RR K s v g)) := by
    clear hA
    induction A using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun C hC => absurd hC (Finset.notMem_empty C)⟩
    | insert C A _ ih =>
      obtain ⟨ε, h1, h2⟩ := ih fun D hD => hpos D (Finset.mem_insert_of_mem hD)
      refine ⟨min ε (C.last (liftC (RR K s v g))), lt_min h1 (hpos C (Finset.mem_insert_self C A)), fun D hD => ?_⟩
      rcases Finset.mem_insert.1 hD with rfl | hD
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h2 D hD)
  obtain ⟨u, hu⟩ := k.surj (min ε (1/2)) ⟨(lt_min hε (by norm_num)).le, (min_le_right _ _).trans_lt (by norm_num)⟩
  have hu0 : 0 < u := by rw [← k.mono.lt_iff_lt, k.zero, hu]; exact lt_min hε (by norm_num)
  obtain ⟨t, ht, hct⟩ := h.cuts u hu0
  filter_upwards [h.ev, h.tends.eventually_lt_const hct.1] with n hn hT
  have S := (h.step n hn).1
  obtain ⟨κ', k'⟩ := exists_kap S.whole S.gen
  have e : tl K s v n g + (t - tl K s v n g) = t := add_tsub_cancel_of_le hT.le
  have L : Lo (RR K s v g) (tl K s v n g) (t - tl K s v n g) (RT K (ul s n) (gN K s v n g)) (ul s n) (Zb K s n (gN K s v n g)) κ' :=
    ⟨S, k', tsub_pos_of_lt hT, by rw [e]; exact hct⟩
  refine ⟨_, κ, κ', ⟨hn, k, L⟩, fun C hC => ?_⟩
  have G := img h.fine.whole' h.gen h.isb k L
  have h1 : κ (tl K s v n g + (t - tl K s v n g)) < C.last (liftC (RR K s v g)) := by
    rw [e]; exact ((k.mono ht).trans_le (hu ▸ min_le_left _ _)).trans_le (hεA C hC)
  have h2 := disk_early h.isb G.cut (hA C hC) h1
  rw [G.disks] at h2
  exact h2

end IGBlueprint.Lib.N57_2Fin
