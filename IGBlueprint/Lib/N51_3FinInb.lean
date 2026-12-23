import IGBlueprint.Lib.N51_3FinIna
import IGBlueprint.Lib.N17_3FinPath
import IGBlueprint.Lib.N49_3FinCrv
import IGBlueprint.Fillings

/-!
# Node 51.3: the curve with the blocks

`Blk.insert`: the path with the loops, in the clock of the curve, has each block as one block of the curve, and the erasure of the blocks is the
curve `Z`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)

local notation "I" => unitInterval

theorem ofFun_run (c : Curve) : Curve.ofFun c.run = c :=
  N1_2.ofFun_run (Quot.inductionOn c fun p => N4_3Rep.hasRep_ofRaw p)

/-- The inverse of a strict clock. -/
theorem clock_inv {φ : ℝ → ℝ} (h1 : StrictMonoOn φ I) (h2 : MapsTo φ I I) (h3 : SurjOn φ I I) :
    ∃ ψ : ℝ → ℝ, MapsTo ψ I I ∧ (∀ s ∈ I, φ (ψ s) = s) ∧ (∀ s ∈ I, ψ (φ s) = s) ∧ StrictMonoOn ψ I ∧ ContinuousOn ψ I ∧ ψ '' I = I := by
  have h3' : ∀ s ∈ I, ∃ u, u ∈ I ∧ φ u = s := fun s hs => h3 hs
  choose! ψ h4 h5 using h3'
  have h6 : ∀ s ∈ I, ψ (φ s) = s := fun s hs => h1.injOn (h4 _ (h2 hs)) hs (h5 _ (h2 hs))
  have h7 : StrictMonoOn ψ I := fun s hs s' hs' hss => (h1.lt_iff_lt (h4 _ hs) (h4 _ hs')).1 (by rw [h5 _ hs, h5 _ hs']; exact hss)
  have h8 : ψ '' I = I := Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact h4 _ hs) fun s hs => ⟨φ s, h2 hs, h6 s hs⟩
  refine ⟨ψ, fun s hs => h4 _ hs, h5, h6, h7, ?_, h8⟩
  have a1 : Monotone fun s : I => (⟨ψ s, h4 _ s.2⟩ : I) := fun s s' hs => h7.monotoneOn s.2 s'.2 hs
  have a2 : Function.Surjective fun s : I => (⟨ψ s, h4 _ s.2⟩ : I) := fun x => ⟨⟨φ x, h2 x.2⟩, Subtype.ext (h6 x x.2)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (a1.continuous_of_surjective a2)

variable {Z : Curve} {t : ℕ → ℝ} {C : ℕ → Region} {b : ℕ → Curve} {T L R : ℝ → ℝ}

namespace Blk
variable (h : Blk Z t C b)
include h

theorem isOpen (i : ℕ) : IsOpen (C i) := by
  obtain ⟨x, -, hC⟩ := h.cell i
  rw [hC]
  exact (N49_3Fin.isOpen_off Z).connectedComponentIn

theorem sub (i : ℕ) : C i ⊆ half \ Z.trace := by
  obtain ⟨x, -, hC⟩ := h.cell i
  rw [hC]; exact connectedComponentIn_subset _ _

theorem eq_of_mem {i j : ℕ} {y : Sph} (hi : y ∈ C i) (hj : y ∈ C j) : C i = C j := by
  obtain ⟨x, -, hC⟩ := h.cell i
  obtain ⟨x', -, hC'⟩ := h.cell j
  rw [hC] at hi ⊢; rw [hC'] at hj ⊢
  rw [connectedComponentIn_eq hi, connectedComponentIn_eq hj]

theorem eq_of_closure {i j : ℕ} {y : Sph} (hi : y ∈ C i) (hj : y ∈ closure (C j)) : C i = C j := by
  obtain ⟨x, h1, h2⟩ := mem_closure_iff.1 hj _ (h.isOpen i) hi
  exact h.eq_of_mem h1 h2

variable (hT : Clk t T L R)
include hT

theorem LR (i : ℕ) : L (t i) < R (t i) ∧ L (t i) ∈ I ∧ R (t i) ∈ I := by
  obtain ⟨h1, h2, h3⟩ := hT.rng _ (h.mem i)
  exact ⟨(hT.jump _ (h.mem i)).2 ⟨i, rfl⟩, ⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩⟩

/-- The path in the flat interval. -/
theorem fl_in (i : ℕ) {u : ℝ} (hu : u ∈ I) : fl Z t b T L R (L (t i) + (R (t i) - L (t i)) * u) = (b i).run u := by
  obtain ⟨h1, h2, h3⟩ := h.LR hT i
  have h4 : 0 < R (t i) - L (t i) := by linarith
  have h5 : L (t i) + (R (t i) - L (t i)) * u ∈ Icc (L (t i)) (R (t i)) := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have h6 := (hT.iff ⟨h2.1.trans h5.1, h5.2.trans h3.2⟩ (h.mem i)).2 h5
  unfold fl
  rw [h6, h.bl_eq]
  congr 1
  unfold frq
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h4.ne']

/-- The path is in a cell only during the flat interval. -/
theorem fl_cell {i : ℕ} {s : ℝ} (hs : s ∈ I) (hm : fl Z t b T L R s ∈ C i) : s ∈ Icc (L (t i)) (R (t i)) := by
  rw [← hT.iff hs (h.mem i)]
  by_cases hx : ∃ j, t j = T s
  · obtain ⟨j, hj⟩ := hx
    have h1 : fl Z t b T L R s ∈ closure (C j) := by
      unfold fl; rw [← hj, h.bl_eq, ← h.btr, hj]; exact ⟨_, fr_mem hT hs, rfl⟩
    rw [← hj]; exact ((h.same i j).2 (h.eq_of_closure hm h1)).symm
  · unfold fl at hm
    rw [bl_no hx, const_run] at hm
    exact absurd ⟨_, hT.maps s hs, rfl⟩ (h.sub i hm).2

/-- A point of a cell which its loop visits once is visited once by the path. -/
theorem fl_once {i : ℕ} {u : ℝ} (hu : u ∈ I) (hm : (b i).run u ∈ C i) (ho : ∀ u' ∈ I, (b i).run u' = (b i).run u → u' = u) {s : ℝ}
    (hs : s ∈ I) (he : fl Z t b T L R s = (b i).run u) : s = L (t i) + (R (t i) - L (t i)) * u := by
  obtain ⟨h1, h2, h3⟩ := h.LR hT i
  have h4 : 0 < R (t i) - L (t i) := by linarith
  have h5 := h.fl_cell hT hs (he ▸ hm)
  have h6 : (s - L (t i)) / (R (t i) - L (t i)) ∈ I := ⟨div_nonneg (by linarith [h5.1]) h4.le, (div_le_one h4).2 (by linarith [h5.2])⟩
  have h7 : s = L (t i) + (R (t i) - L (t i)) * ((s - L (t i)) / (R (t i) - L (t i))) := by rw [mul_div_cancel₀ _ h4.ne']; ring
  rw [h7, h.fl_in hT i h6] at he
  rw [← ho _ h6 he]; exact h7

/-- Between two times there is a point of a cell which is visited once. -/
theorem fl_between {s s' : ℝ} (hs : s ∈ I) (hs' : s' ∈ I) (hss : s < s') : ∃ i, ∃ u ∈ I, (b i).run u ∈ C i ∧
    (∀ u' ∈ I, (b i).run u' = (b i).run u → u' = u) ∧ L (t i) + (R (t i) - L (t i)) * u ∈ Ioo s s' := by
  obtain ⟨i, a, a', h1, h2, h3, h4⟩ := hT.flat h.dns hs hs' hss
  obtain ⟨h5, -, -⟩ := h.LR hT i
  have h6 : 0 < R (t i) - L (t i) := by linarith
  have h7 := h4 (left_mem_Icc.2 h2.le)
  have h8 := h4 (right_mem_Icc.2 h2.le)
  obtain ⟨u, hu, hm, ho⟩ := h.once i ((a - L (t i)) / (R (t i) - L (t i))) ((a' - L (t i)) / (R (t i) - L (t i)))
    (div_nonneg (by linarith [h7.1]) h6.le) ((div_lt_div_iff_of_pos_right h6).2 (by linarith)) ((div_le_one h6).2 (by linarith [h8.2]))
  have h9 := (div_lt_iff₀ h6).1 hu.1
  have h10 := (lt_div_iff₀ h6).1 hu.2
  refine ⟨i, u, ⟨(div_nonneg (by linarith [h7.1]) h6.le).trans hu.1.le, hu.2.le.trans ((div_le_one h6).2 (by linarith [h8.2]))⟩, hm, ho, ?_, ?_⟩
  · nlinarith
  · nlinarith

end Blk

/-- What the insertion gives. -/
structure Insd (Z : Curve) (t : ℕ → ℝ) (C : ℕ → Region) (b : ℕ → Curve) (X : Curve) (T : ℝ → ℝ) : Prop where
  clock : erasureClock T
  block : ∀ i, X.singleBlock (C i) ∧ X.inBlock (C i) = b i ∧ ∀ s ∈ I, T s = t i ↔ s ∈ Icc (X.firstIn (C i)) (X.lastIn (C i))
  run : ∀ s ∈ I, ¬ flatInterior T s → X.run s = Z.run (T s)
  flat : ∀ s ∈ I, ∀ r ∈ I, s < r → T s = T r → T s ∈ range t
  once : ∀ i, ∀ u ∈ I, (b i).run u ∈ C i → (∀ u' ∈ I, (b i).run u' = (b i).run u → u' = u) → ∃! s, s ∈ X.times ((b i).run u)
  dense : ∀ s ∈ I, ∀ s' ∈ I, s < s' → ∃ i, ∃ u ∈ I, (b i).run u ∈ C i ∧ (∀ u' ∈ I, (b i).run u' = (b i).run u → u' = u) ∧
    ∃ r ∈ Ioo s s', X.run r = (b i).run u

theorem closure_strict {φ ψ : ℝ → ℝ} (h1 : StrictMonoOn φ I) (h2 : MapsTo φ I I) (h4 : MapsTo ψ I I) (h5 : ∀ s ∈ I, φ (ψ s) = s)
    (h7 : StrictMonoOn ψ I) {l r : ℝ} (hl : l ∈ I) (hr : r ∈ I) (hlr : l < r) {A : Set ℝ} (hA : A ⊆ Icc (φ l) (φ r))
    (hd : ∀ s ∈ I, ∀ s' ∈ I, l ≤ s → s < s' → s' ≤ r → ∃ v ∈ Ioo s s', φ v ∈ A) :
    A.Nonempty ∧ closure A = Icc (φ l) (φ r) ∧ sInf A = φ l ∧ sSup A = φ r := by
  have h8 : φ l < φ r := h1 hl hr hlr
  have e : closure A = Icc (φ l) (φ r) := by
    refine Subset.antisymm (closure_minimal hA isClosed_Icc) ?_
    rw [← closure_Ioo h8.ne]
    refine closure_minimal (fun x hx => ?_) isClosed_closure
    rw [Metric.mem_closure_iff]
    intro ε hε
    set y := min (φ r) (x + ε) with hy
    have hxy : x < y := lt_min hx.2 (by linarith)
    have hxI : x ∈ I := ⟨(h2 hl).1.trans hx.1.le, hx.2.le.trans (h2 hr).2⟩
    have hyI : y ∈ I := ⟨hxI.1.trans hxy.le, (min_le_left _ _).trans (h2 hr).2⟩
    have b1 : l ≤ ψ x := (h1.le_iff_le hl (h4 hxI)).1 (by rw [h5 x hxI]; exact hx.1.le)
    have b2 : ψ y ≤ r := (h1.le_iff_le (h4 hyI) hr).1 (by rw [h5 y hyI]; exact min_le_left _ _)
    obtain ⟨v, hv, hvA⟩ := hd _ (h4 hxI) _ (h4 hyI) b1 (h7 hxI hyI hxy) b2
    have hvI : v ∈ I := ⟨(h4 hxI).1.trans hv.1.le, hv.2.le.trans (h4 hyI).2⟩
    refine ⟨φ v, hvA, ?_⟩
    have b3 := h1 (h4 hxI) hvI hv.1
    have b4 := h1 hvI (h4 hyI) hv.2
    rw [h5 x hxI] at b3
    rw [h5 y hyI] at b4
    have b5 : y ≤ x + ε := min_le_right _ _
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]; linarith
  have hne : A.Nonempty := by
    rw [← closure_nonempty_iff, e]; exact nonempty_Icc.2 h8.le
  refine ⟨hne, e, ?_, ?_⟩
  · exact (isGLB_of_mem_closure (fun x hx => (hA hx).1) (e ▸ left_mem_Icc.2 h8.le)).csInf_eq hne
  · exact (isLUB_of_mem_closure (fun x hx => (hA hx).2) (e ▸ right_mem_Icc.2 h8.le)).csSup_eq hne

/-- **The insertion.** -/
theorem Blk.insert (h : Blk Z t C b) (hT : Clk t T L R) : ∃ X T', Insd Z t C b X T' := by
  have hfc := h.fl_cont hT
  obtain ⟨φ, hφ⟩ := clocked_fun hfc
  set q := fl Z t b T L R with hq
  set X := Curve.ofFun q with hX
  have hs : StrictMonoOn φ I := by
    intro s hs s' hs' hss
    refine lt_of_le_of_ne (hφ.mono hs hs' hss.le) fun e => ?_
    -- the path is constant between `s` and `s'`
    have h1 : ∀ v ∈ Icc s s', q v = q s := fun v hv => by
      have hvI : v ∈ I := ⟨hs.1.trans hv.1, hv.2.trans hs'.2⟩
      have h2 : φ v = φ s := le_antisymm (e ▸ hφ.mono hvI hs' hv.2) (hφ.mono hs hvI hv.1)
      rw [← hφ.run v hvI, ← hφ.run s hs, h2]
    obtain ⟨i, u, hu, hm, ho, h3⟩ := h.fl_between hT hs hs' hss
    have h4 := h1 _ ⟨h3.1.le, h3.2.le⟩
    rw [hq, h.fl_in hT i hu] at h4
    have h5 := h.fl_once hT hu hm ho hs h4.symm
    linarith [h3.1]
  obtain ⟨ψ, p1, p2, p3, p4, p5, p6⟩ := clock_inv hs hφ.maps hφ.surj
  have hrun : ∀ s ∈ I, X.run s = q (ψ s) := fun s hs' => by rw [← hφ.run _ (p1 hs'), p2 s hs']
  -- the cells
  have hcell : ∀ i, X.inRegion (C i) ⊆ Icc (φ (L (t i))) (φ (R (t i))) := fun i s hs' => by
    have h1 := h.fl_cell hT (p1 hs'.1) (by have := hs'.2; rw [hrun s hs'.1] at this; exact this)
    obtain ⟨-, h2, h3⟩ := h.LR hT i
    rw [← p2 s hs'.1]
    exact ⟨hφ.mono h2 (p1 hs'.1) h1.1, hφ.mono (p1 hs'.1) h3 h1.2⟩
  have hall : ∀ i, (X.inRegion (C i)).Nonempty ∧ closure (X.inRegion (C i)) = Icc (φ (L (t i))) (φ (R (t i))) ∧
      X.firstIn (C i) = φ (L (t i)) ∧ X.lastIn (C i) = φ (R (t i)) := fun i => by
    obtain ⟨h1, h2, h3⟩ := h.LR hT i
    refine closure_strict hs hφ.maps p1 p2 p4 h2 h3 h1 (hcell i) fun s hs1 s' hs2 a1 a2 a3 => ?_
    have h6 : 0 < R (t i) - L (t i) := by linarith
    obtain ⟨u, hu, hm, -⟩ := h.once i ((s - L (t i)) / (R (t i) - L (t i))) ((s' - L (t i)) / (R (t i) - L (t i)))
      (div_nonneg (by linarith) h6.le) ((div_lt_div_iff_of_pos_right h6).2 (by linarith)) ((div_le_one h6).2 (by linarith))
    have h9 := (div_lt_iff₀ h6).1 hu.1
    have h10 := (lt_div_iff₀ h6).1 hu.2
    have h11 : u ∈ I := ⟨(div_nonneg (by linarith) h6.le).trans hu.1.le, hu.2.le.trans ((div_le_one h6).2 (by linarith))⟩
    have h12 : L (t i) + (R (t i) - L (t i)) * u ∈ Ioo s s' := ⟨by nlinarith, by nlinarith⟩
    have h13 : L (t i) + (R (t i) - L (t i)) * u ∈ I := ⟨hs1.1.trans h12.1.le, h12.2.le.trans hs2.2⟩
    refine ⟨_, h12, hφ.maps h13, ?_⟩
    rw [hφ.run _ h13, hq, h.fl_in hT i h11]; exact hm
  have hblock : ∀ i, X.inBlock (C i) = b i := fun i => by
    obtain ⟨h1, h2, h3⟩ := h.LR hT i
    unfold Curve.inBlock
    rw [(hall i).2.2.1, (hall i).2.2.2, hφ.part hfc h2 h3 h1.le (hs h2 h3 h1)]
    rw [N1_2.ofFun_congr (g := (b i).run) fun u hu => h.fl_in hT i hu, ofFun_run]
  -- the points
  have hpt : ∀ i, ∀ u ∈ I, L (t i) + (R (t i) - L (t i)) * u ∈ I ∧ X.run (φ (L (t i) + (R (t i) - L (t i)) * u)) = (b i).run u := fun i u hu => by
    obtain ⟨h1, h2, h3⟩ := h.LR hT i
    have h4 : L (t i) + (R (t i) - L (t i)) * u ∈ I := ⟨by nlinarith [hu.1, h2.1], by nlinarith [hu.2, h3.2]⟩
    exact ⟨h4, by rw [hφ.run _ h4, hq, h.fl_in hT i hu]⟩
  refine ⟨X, T ∘ ψ, ⟨hT.cont.comp p5 p1, fun s hs1 s' hs2 hss => hT.mono (p1 hs1) (p1 hs2) (p4.monotoneOn hs1 hs2 hss), by
    rw [image_comp, p6, hT.onto]⟩, fun i => ⟨⟨(hall i).1, ?_, ?_⟩, hblock i, fun s hs1 => ?_⟩, fun s hs1 hn => ?_, fun s hs1 r hr hsr he => ?_,
    fun i u hu hm ho => ?_, fun s hs1 s' hs2 hss => ?_⟩
  · rw [(hall i).2.1, (hall i).2.2.1, (hall i).2.2.2]
  · rw [hblock i, h.btr i]
  · obtain ⟨h1, h2, h3⟩ := h.LR hT i
    rw [(hall i).2.2.1, (hall i).2.2.2]
    show T (ψ s) = t i ↔ _
    rw [hT.iff (p1 hs1) (h.mem i)]
    constructor
    · intro h4; rw [← p2 s hs1]; exact ⟨hφ.mono h2 (p1 hs1) h4.1, hφ.mono (p1 hs1) h3 h4.2⟩
    · intro h4
      exact ⟨(hs.le_iff_le h2 (p1 hs1)).1 (by rw [p2 s hs1]; exact h4.1), (hs.le_iff_le (p1 hs1) h3).1 (by rw [p2 s hs1]; exact h4.2)⟩
  · rw [hrun s hs1]
    show fl Z t b T L R (ψ s) = Z.run (T (ψ s))
    by_cases hx : ∃ j, t j = T (ψ s)
    · obtain ⟨j, hj⟩ := hx
      obtain ⟨h1, h2, h3⟩ := h.LR hT j
      have h4 := (hT.iff (p1 hs1) (h.mem j)).1 hj.symm
      have h5 : ψ s = L (t j) ∨ ψ s = R (t j) := by
        by_contra! h6
        have h7 : L (t j) < ψ s := lt_of_le_of_ne h4.1 (Ne.symm h6.1)
        have h8 : ψ s < R (t j) := lt_of_le_of_ne h4.2 h6.2
        refine hn ⟨φ (L (t j)), hφ.maps h2, φ (R (t j)), hφ.maps h3, ?_, ?_, ?_⟩
        · rw [← p2 s hs1]; exact hs h2 (p1 hs1) h7
        · rw [← p2 s hs1]; exact hs (p1 hs1) h3 h8
        · show T (ψ _) = T (ψ _)
          rw [p3 _ h2, p3 _ h3, hT.at_L (h.mem j), hT.at_R (h.mem j)]
      have h9 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
      have h10 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
      rcases h5 with h5 | h5
      · have h6 := h.fl_in hT j h9
        rw [mul_zero, add_zero] at h6
        rw [h5, h6, hT.at_L (h.mem j), h.beg]
      · have h6 := h.fl_in hT j h10
        rw [mul_one, add_sub_cancel] at h6
        rw [h5, h6, hT.at_R (h.mem j), h.fin]
    · unfold fl
      rw [bl_no hx, const_run]
  · have h1 := p4 hs1 hr hsr
    have h2 := hT.mem _ (p1 hs1)
    have h3 := hT.mem _ (p1 hr)
    have he' : T (ψ s) = T (ψ r) := he
    rw [← he'] at h3
    exact (hT.jump _ (hT.maps _ (p1 hs1))).1 (h2.1.trans_lt (h1.trans_le h3.2))
  · obtain ⟨h1, h2⟩ := hpt i u hu
    refine ⟨_, ⟨hφ.maps h1, h2⟩, fun s hs1 => ?_⟩
    rw [← h.fl_once hT hu hm ho (p1 hs1.1) (by rw [← hq, ← hrun s hs1.1]; exact hs1.2), p2 s hs1.1]
  · obtain ⟨i, u, hu, hm, ho, h3⟩ := h.fl_between hT (p1 hs1) (p1 hs2) (p4 hs1 hs2 hss)
    obtain ⟨h1, h2⟩ := hpt i u hu
    refine ⟨i, u, hu, hm, ho, _, ⟨?_, ?_⟩, h2⟩
    · have := hs (p1 hs1) h1 h3.1; rwa [p2 s hs1] at this
    · have := hs h1 (p1 hs2) h3.2; rwa [p2 s' hs2] at this

end IGBlueprint.Lib.N51_3Fin
