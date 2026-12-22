import IGBlueprint.Lib.N7_4FinAG
import IGBlueprint.Lib.N7_4FinZ

/-!
# Node 7.4: walls without their zero steps

`nzw u`: the wall `u` without its zero steps; it has the same values. `Zrel`: the words of a pass along the
two walls have the same partial sums, and the marks of the second one are genuine. `Zrel.act`: this passes
through an active piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Fit)
open IGBlueprint.Lib.N8_1Fin (sit rdr)

variable {k : ℝ} {s : Side} {u : Wall}

/-! ### Walls -/

/-- The wall without its zero steps. -/
def nzw (u : Wall) : Wall := ⟨u.bottom, u.steps.filter fun m => decide (m.2 ≠ 0)⟩

theorem mem_nzw {m : ℝ × ℝ} : m ∈ (nzw u).steps ↔ m ∈ u.steps ∧ m.2 ≠ 0 := by
  unfold nzw
  rw [List.mem_filter, decide_eq_true_iff]

/-- Removing vanishing terms does not change a sum. -/
theorem sum_nz (l : Marks) (f : ℝ × ℝ → ℝ) (h : ∀ m : ℝ × ℝ, m.2 = 0 → f m = 0) :
    ((l.filter fun m => decide (m.2 ≠ 0)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.2 = 0
    · rw [List.filter_cons_of_neg (by simpa using ha), List.map_cons, List.sum_cons, h a ha, zero_add, ih]
    · rw [List.filter_cons_of_pos (by simpa using ha), List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons, ih]

theorem nzw_valid (hu : u.valid) : (nzw u).valid := by
  rw [N7_3Fin.valid_iff] at hu ⊢
  exact ⟨hu.1.sublist List.filter_sublist, fun m hm => hu.2 m (mem_nzw.1 hm).1⟩

theorem nzw_diff (u : Wall) : ∀ i, (nzw u).diff i ≠ 0 :=
  (N7_3Fin.diff_iff _).2 fun _ hm => (mem_nzw.1 hm).2

theorem nzw_val (u : Wall) (r : ℝ) : (nzw u).val r = u.val r := by
  rw [N7_3Fin.val_eq, N7_3Fin.val_eq]
  exact congrArg (u.bottom + ·) (sum_nz u.steps _ fun m hm => by rw [hm, ite_self])

theorem nzw_top (u : Wall) : (nzw u).top = u.top := by
  rw [N8_1Fin.top_eq, N8_1Fin.top_eq]
  exact congrArg (u.bottom + ·) (sum_nz u.steps _ fun m hm => hm)

theorem nzw_ends (h : u.endsOK) : (nzw u).endsOK := ⟨h.1, by rw [nzw_top]; exact h.2⟩

theorem nzw_inSide (u : Wall) (p : Pocket) : (nzw u).inSide p = nzw (u.inSide p) := by
  unfold nzw Wall.inSide
  rw [List.filter_map]
  rfl

/-! ### Words -/

theorem pass_opp (k : ℝ) (s : Side) (u : Wall) : (passWord k s u).atSide s.opp = [(0, avoid k)] := by
  cases s <;> rfl

theorem pass_cum (hu : u.valid) (r : ℝ) : (passWord k s (nzw u)).cum s r = (passWord k s u).cum s r := by
  rw [N14_1.cum_list', N14_1.cum_list', N8_4Fin.pass_side hu, N8_4Fin.pass_side (nzw_valid hu)]
  simp only [List.map_cons, List.sum_cons, List.map_map]
  exact congrArg _ (sum_nz u.steps _ fun m hm => by simp [hm])

/-- Two words of a pass with the same partial sums, the marks of the second one being genuine. -/
structure Zrel (k : ℝ) (s : Side) (w w' : Word) : Prop where
  ord : w.ordered
  ord' : w'.ordered
  cum : ∀ σ r, 0 ≤ r → w.cum σ r = w'.cum σ r
  opp : ∀ r, 0 ≤ r → avoid k ≤ w.cum s.opp r
  gen : Gen s w'

/-- **The words of the pass along a wall and along the wall without its zero steps.** -/
theorem zrel_pass (hk : ordinary k) (hu : u.valid) : Zrel k s (passWord k s u) (passWord k s (nzw u)) := by
  refine ⟨(inw_ini (s := s) hk hu).ord, (inw_ini (s := s) hk (nzw_valid hu)).ord, fun σ r _ => ?_,
    (inw_ini hk hu).rel.opp, gen_pass (nzw_valid hu) (nzw_diff u)⟩
  rcases N8_1Fin.side_cases s σ with rfl | rfl
  · exact (pass_cum hu r).symm
  · rw [N14_1.cum_list', N14_1.cum_list', pass_opp, pass_opp]

variable {w w' : Word}

theorem Zrel.ready_iff (h : Zrel k s w w') : w.ready ↔ w'.ready := by
  rw [N42_1Fin.ready_iff, N42_1Fin.ready_iff]
  exact and_congr ⟨fun _ => h.ord', fun _ => h.ord⟩ (forall_congr' fun σ => by rw [h.cum σ 0 le_rfl])

/-- The genuine marks are marks of both words. -/
theorem Zrel.sub (h : Zrel k s w w') : sit s w' ⊆ sit s w := by
  rintro x ⟨hx, hr⟩
  have hx0 : 0 < s.sign * x := hr
  refine ⟨?_, hr⟩
  by_contra hn
  refine (site_iff h.ord' h.gen hx0).1 hx ?_
  have h0 : ((w.atSide s).map fun p => if p.1 = x then p.2 else 0).sum = 0 := by
    rw [List.map_congr_left (g := fun _ => (0 : ℝ)) fun p hp =>
      ite_eq_right fun h5 => hn ⟨p.2, by rw [← h5]; exact hp⟩]
    simp
  filter_upwards [cum_jump (s := s) h.ord x, Ioo_mem_nhdsLT hx0] with r hr1 hr2
  rw [← h.cum s r hr2.1.le, ← h.cum s _ hx0.le, hr1, h0, add_zero]

/-- **The relation passes through an active piece.** -/
theorem Zrel.act (h : Zrel k s w w') (hk : ordinary k) {a b : Stage} (ha : Fit s w a) (hb : Fit s w' b)
    (hS : N8_3Fin.Same a b) (hl : a.life ≠ ⊤) :
    Zrel k s (a.reword w a.life.toNNReal) (b.reword w' b.life.toNNReal) := by
  have hl' : b.life ≠ ⊤ := hS.1 ▸ hl
  obtain ⟨x, Sa, wa, oa⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  obtain ⟨x', Sb, wb, ob⟩ := hb.stop_at (lt_top_iff_ne_top.2 hl')
  have ed : b.toDrive.realDriver = a.toDrive.realDriver := by
    unfold Drive.realDriver
    rw [hS.2.2]
  have o1 := oa h.ord
  have o2 := ob h.ord'
  have g2 := gen_pushed h.gen h.ord' Sb.drv Sb.lnd
  rw [wa] at o1 ⊢
  rw [wb] at o2 ⊢
  rw [ed, ← hS.1] at o2 g2 ⊢
  exact ⟨o1, o2, fun σ r _ => (N8_2Fin.pushed_cum Sa.drv h.ord h.ord' h.cum σ r).1,
    ((N8_2Fin.Rel.refl h.ord h.opp).act hk Sa.drv Sa.lnd o1 o1).opp, g2⟩

/-- **The stages read off the same path.** -/
theorem Zrel.stages (h : Zrel k s w w') (hk : ordinary k) (hr : w.ready) :
    chordal k w = chordal k w' ∧ ∀ᵐ c ∂chordal k w, (rdr k w c).path = c ∧ (rdr k w' c).path = c ∧
      N8_3Fin.Same (rdr k w c) (rdr k w' c) ∧ Fit s w (rdr k w c) ∧ Fit s w' (rdr k w' c) := by
  have he := N14_1.chordal_eq_of_cum hk.1 h.ord h.ord' h.cum
  refine ⟨he, ?_⟩
  have key : ∀ {v : Word}, v.ready → (∀ r, 0 ≤ r → avoid k ≤ v.cum s.opp r) →
      ∀ᵐ c ∂chordal k v, (rdr k v c).path = c ∧ N7_3Fin.Facts v (rdr k v c) ∧ Fit s v (rdr k v c) := by
    intro v hv hv2
    obtain ⟨h1, h2, h3, -⟩ := N8_1Fin.rdr_spec hk hv
    have h4 := N8_1Fin.aeFit hk s v hv hv2
    rw [← h2] at h4
    filter_upwards [h3, ae_of_ae_map h1.aemeasurable h4] with c h5 h6 using ⟨h5.1, h5.2, h6⟩
  have h2 := key (h.ready_iff.1 hr) fun r hr => h.cum _ r hr ▸ h.opp r hr
  rw [← he] at h2
  filter_upwards [key hr h.opp, h2] with c hc hc'
  exact ⟨hc.1, hc'.1, N8_3Fin.same_of_path hc.2.1 hc'.2.1 (hc.1.trans hc'.1.symm), hc.2.2, hc'.2.2⟩

end IGBlueprint.Lib.N7_4Fin
