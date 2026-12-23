import IGBlueprint.Lib.N72_3FinCfgBnd
import IGBlueprint.Lib.N72_3FinDefs
import IGBlueprint.Lib.N43_3FinSliCrv
import IGBlueprint.Lib.N64_5FinLap

/-!
# Node 72.3, `CfgStep`: the band from the root

`Zb`: the walls (`Fl` up to the foot, `Gl` up to the root). `filled_eq`: with the segment from the foot to the root they are the two lines up to the root. `exists_last`: the last disk.
`conn`: the complement of the closed band is connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap Cell loop pk lineArc lineArc_mid Diam)
open IGBlueprint.Lib.N48_4Fin (Str Con sig_mem lt_sig arc_sig sig_lt)
open IGBlueprint.Lib.N64_5Fin (Weak)
open Real (sigmoid)

local notation "I" => unitInterval

theorem wf_sig (f : ℝ → ℂ) (x : ℝ) : wf f (sigmoid x) = pt (sc (f x)) := by rw [wf_mid f (sig_mem x), lt_sig]

theorem sig_iff {x y : ℝ} : sigmoid x < sigmoid y ↔ x < y := by
  rw [← N29_5Fin.lt_strictMono.lt_iff_lt (sig_mem x) (sig_mem y), lt_sig, lt_sig]
theorem sig_le {x y : ℝ} : sigmoid x ≤ sigmoid y ↔ x ≤ y := by rw [← not_lt, ← not_lt, sig_iff]

/-- A disk of a shorter pair is a disk of a longer pair. -/
theorem disk_ext {f g : ℝ → ℂ} {σ σ' τ : ℝ} (S : Str (Pa f) (Pa g)) (hσ : σ ∈ Ioo (0:ℝ) 1) (hσ' : σ' ∈ Ioo (0:ℝ) 1) (hτ : τ ∈ Ioo (0:ℝ) 1) (hle : σ' ≤ σ) :
    (BP f g σ' τ).disks ⊆ (BP f g σ τ).disks := by
  intro C hC
  obtain ⟨ψ, W⟩ := exists_wc (f := f) S.la hσ
  obtain ⟨φ, V⟩ := exists_wc (f := f) S.la hσ'
  obtain ⟨ψ', W'⟩ := exists_wc (f := g) S.lc hτ
  obtain ⟨l, hl, r, hr, hlr, e1, e2, e3⟩ := N47_2Fin.edge_times (Z := BP f g σ' τ) (s := .right) V.simple hC
  obtain ⟨l', hl', r', hr', hlr', e1', e2', e3'⟩ := N47_2Fin.edge_times (Z := BP f g σ' τ) (s := .left) W'.simple hC
  obtain ⟨l, hl0, rfl⟩ := V.surj l hl
  obtain ⟨r, hr0, rfl⟩ := V.surj r hr
  clear hl hr
  rename' hl0 => hl, hr0 => hr
  obtain ⟨-, -, -, F, hF, hb⟩ := hC
  have m0 : l ∈ Icc 0 σ := ⟨hl.1, hl.2.trans hle⟩
  have m1 : r ∈ Icc 0 σ := ⟨hr.1, hr.2.trans hle⟩
  refine (N64_5Fin.disk_new (Z := BP f g σ τ) (f := F) (fun s => by cases s; exacts [W'.simple, W.simple]) (l := fun s => s.select l' (ψ l)) (e := fun s => s.select r' (ψ r))
    (fun s => by cases s; exacts [hl', W.mem _ m0]) (fun s => by cases s; exacts [hr', W.mem _ m1])
    (fun s => by cases s; exacts [hlr', W.mono m0 m1 ((V.mono.lt_iff_lt hl hr).1 hlr)])
    (fun s => by
      cases s
      · exact e1'
      · exact (W.run _ m0).trans ((V.run _ hl).symm.trans e1))
    (fun s => by
      cases s
      · exact e2'
      · exact (W.run _ m1).trans ((V.run _ hr).symm.trans e2)) hF
    fun s => by
      rw [hb s]
      cases s
      · exact e3'
      · rw [e3]; exact (V.image hl hr).trans (W.image m0 m1).symm).1

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ t₁ q : ℝ}

/-- **The walls from the root.** -/
def Zb (a b : Passage) (E : ℂ → ℂ) (x₀ y₁ q : ℝ) : BankPair := BP (Fl a b E y₁ q) (Gl b E x₀) (sigmoid y₁) (sigmoid x₀)
/-- The two lines up to the root. -/
def Zf (a b : Passage) (E : ℂ → ℂ) (x₀ y₁ q : ℝ) : BankPair := BP (Fl a b E y₁ q) (Gl b E x₀) (sigmoid (y₁ + 1)) (sigmoid x₀)

namespace Cy

variable (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q)
include h

theorem root_con : lineArc (Fl a b E y₁ q) (sigmoid (y₁ + 1)) = lineArc (Gl b E x₀) (sigmoid x₀) := by rw [arc_sig, arc_sig, fl_root, gl_x₀]

theorem weakF : Weak (Zf a b E x₀ y₁ q) := (weak_bp h.str (sig_mem _) (sig_mem _) h.root_con).1
theorem disksF : (Zf a b E x₀ y₁ q).disks = Gc (Fl a b E y₁ q) (Gl b E x₀) (sigmoid (y₁ + 1)) := (weak_bp h.str (sig_mem _) (sig_mem _) h.root_con).2
theorem closedF : (Zf a b E x₀ y₁ q).closed = Qs '' (pt '' Sd (Pa (Fl a b E y₁ q)) (Pa (Gl b E x₀)) true (sigmoid (y₁ + 1)) (sigmoid x₀)) :=
  closed_bp h.str (sig_mem _) (sig_mem _) h.root_con

/-- The segment from the foot to the root on the lower line. -/
theorem seg {r : ℝ} (hr : r ∈ Icc q 0) : 0 ≤ 1 - r / q ∧ 1 - r / q ≤ 1 ∧ Fl a b E y₁ q (y₁ + (1 - r / q)) = ax r := by
  have hq := h.hq.2
  have h1 : r / q ≤ 1 := (div_le_one_of_neg hq).2 hr.1
  have h2 : 0 ≤ r / q := div_nonneg_of_nonpos hr.2 hq.le
  refine ⟨by linarith, by linarith, ?_⟩
  rw [fl_ge (by linarith), add_sub_cancel_left, tl_axis (by linarith), sub_sub_cancel, mul_div_cancel₀ _ hq.ne]

theorem filled_eq : filled (Zb a b E x₀ y₁ q) q = Zf a b E x₀ y₁ q := by
  funext s
  cases s
  · rfl
  have hq := h.hq.2
  have hf := h.line_f
  obtain ⟨ψ, W⟩ := exists_wc hf (sig_mem y₁)
  obtain ⟨ψ', W'⟩ := exists_wc hf (sig_mem (y₁ + 1))
  obtain ⟨l1, l2, l3, l4⟩ := N43_3Fin.line_facts hq
  show (wp (Fl a b E y₁ q) (sigmoid y₁)).join (linePiece q 0) = wp (Fl a b E y₁ q) (sigmoid (y₁ + 1))
  have e1 : (wp (Fl a b E y₁ q) (sigmoid y₁)).finish = realPt q := by
    have := W.run _ ⟨(sig_mem y₁).1.le, le_rfl⟩
    rw [W.one, wf_sig, fl_y₁, sc_ax] at this; exact this
  have e2 : (wp (Fl a b E y₁ q) (sigmoid (y₁ + 1))).finish = realPt 0 := by
    have := W'.run _ ⟨(sig_mem (y₁ + 1)).1.le, le_rfl⟩
    rw [W'.one, wf_sig, fl_root, ← ax_zero, sc_ax] at this; exact this
  have e3 : ∀ {τ : ℝ}, τ ∈ Ioo (0:ℝ) 1 → (wp (Fl a b E y₁ q) τ).start = pole := fun {τ} hτ => by
    obtain ⟨φ, V⟩ := exists_wc hf hτ
    have := V.run 0 ⟨le_rfl, hτ.1.le⟩; rw [V.zero, wf_zero] at this; exact this
  have hj : (wp (Fl a b E y₁ q) (sigmoid y₁)).finish = (linePiece q 0).start := e1.trans l2.symm
  have hr : ∀ r ∈ Icc q 0, realPt r = wf (Fl a b E y₁ q) (sigmoid (y₁ + (1 - r / q))) := fun r hr => by rw [wf_sig, (h.seg hr).2.2, sc_ax]; rfl
  have hs := N7_3Fin.simple_join hj W.simple l1 fun p hp hp' => by
    rw [l4] at hp'
    obtain ⟨r, hr', rfl⟩ := hp'
    rw [W.trace] at hp
    obtain ⟨t, ht, e4⟩ := hp
    rw [hr r hr'] at e4
    have h1 := wf_inj hf ⟨ht.1, ht.2.trans_lt (sig_mem y₁).2⟩ ⟨(sig_mem _).1.le, (sig_mem _).2⟩ e4
    have h2 := ht.2
    rw [h1, sig_le] at h2
    have h3 : 1 - r / q = 0 := le_antisymm (by linarith) (h.seg hr').1
    have h4 : r = q := by rw [sub_eq_zero] at h3; exact (div_eq_one_iff_eq hq.ne).1 h3.symm
    rw [l2, h4]
  refine N64_5Fin.same_of_sub hs W'.simple ?_ ?_ ?_
  · rw [e3 (sig_mem _), N42_1Fin.start_join hj, e3 (sig_mem _)]
  · rw [N8_4Fin.finish_join' hj, l3, e2]
  · rw [N7_3Fin.trace_join hj, W.trace, W'.trace, l4]
    have h1 : sigmoid y₁ ≤ sigmoid (y₁ + 1) := sig_le.2 (by linarith)
    refine union_subset (image_mono (Icc_subset_Icc_right h1)) ?_
    rintro _ ⟨r, hr', rfl⟩
    rw [hr r hr']
    exact ⟨_, ⟨(sig_mem _).1.le, sig_le.2 (by linarith [(h.seg hr').2.1])⟩, rfl⟩

/-- A contact of the two lines on the compact clocks. -/
theorem con_clock {u t : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (e1 : lineArc (Fl a b E y₁ q) u = lineArc (Gl b E x₀) t) :
    t ∈ Ioo (0:ℝ) 1 ∧ (N29_5Fin.lt u < y₁ ∧ N29_5Fin.lt t < x₀ ∧ a.pos (N29_5Fin.lt u) = b.pos (N29_5Fin.lt t) ∨ u = sigmoid (y₁ + 1) ∧ t = sigmoid x₀) := by
  rw [lineArc_mid hu] at e1
  have h5 := N29_5Fin.mem_Ioo_of_Diam ht (e1 ▸ N29_5Fin.pk_mem _)
  rw [lineArc_mid h5] at e1
  refine ⟨h5, (h.con_cases (N29_5Fin.pk_injective e1)).imp id fun ⟨h1, h2⟩ => ?_⟩
  exact ⟨by rw [← sig_lt hu, h1], by rw [← sig_lt h5, h2]⟩

/-- **The last disk.** -/
theorem exists_last : ∃ s₀ t₀, Cell (Fl a b E y₁ q) (Gl b E x₀) s₀ (sigmoid (y₁ + 1)) t₀ (sigmoid x₀) ∧ s₀ < sigmoid y₁ ∧
    (Zf a b E x₀ y₁ q).disks = insert (ch (Fl a b E y₁ q) (Gl b E x₀) s₀ (sigmoid (y₁ + 1)) t₀ (sigmoid x₀)) (Zb a b E x₀ y₁ q).disks := by
  have S := h.str
  -- a cell which passes the foot ends at the root
  have key : ∀ {s₀ s₁ t₀ t₁ : ℝ}, Cell (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ t₀ t₁ → sigmoid y₁ < s₁ → s₁ ≤ sigmoid (y₁ + 1) → s₁ = sigmoid (y₁ + 1) ∧ t₁ = sigmoid x₀ ∧ s₀ < sigmoid y₁ := by
    intro s₀ s₁ t₀ t₁ hc h1 h2
    have m1 : s₁ ∈ Ioo (0:ℝ) 1 := ⟨(sig_mem _).1.trans h1, h2.trans_lt (sig_mem _).2⟩
    have h3 : ∀ {u : ℝ}, u ∈ Ioo (0:ℝ) 1 → N29_5Fin.lt u < y₁ → u < sigmoid y₁ := fun {u} hu h4 => by rw [← sig_lt hu, sig_iff]; exact h4
    obtain ⟨-, h4⟩ := h.con_clock m1 hc.t1I hc.closing
    rcases h4 with ⟨h4, -⟩ | ⟨h4, h5⟩
    · exact absurd (h3 m1 h4) (not_lt.2 h1.le)
    refine ⟨h4, h5, ?_⟩
    rcases hc.s0.eq_or_lt with h6 | h6
    · rw [← h6]; exact (sig_mem _).1
    have m0 : s₀ ∈ Ioo (0:ℝ) 1 := ⟨h6, hc.slt.trans m1.2⟩
    obtain ⟨-, h7⟩ := h.con_clock m0 hc.t0I hc.opening
    rcases h7 with ⟨h7, -⟩ | ⟨h7, -⟩
    · exact h3 m0 h7
    · exact absurd hc.slt (by rw [h7, h4]; exact lt_irrefl _)
  set m := sigmoid (y₁ + 1 / 2)
  have hm1 : sigmoid y₁ < m := sig_iff.2 (by linarith)
  have hm2 : m < sigmoid (y₁ + 1) := sig_iff.2 (by linarith)
  have hmc : m ∉ Con (Pa (Fl a b E y₁ q)) (Pa (Gl b E x₀)) := by
    rintro ⟨-, t, ht, e1⟩
    obtain ⟨-, h1⟩ := h.con_clock (sig_mem _) ht e1.symm
    rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [lt_sig] at h1; linarith
    · exact hm2.ne h1
  obtain ⟨s₀, s₁, t₀, t₁, hc, hms⟩ := S.cell_a (Ioo_subset_Icc_self (sig_mem (y₁ + 1 / 2))) hmc
  have h2 : s₁ ≤ sigmoid (y₁ + 1) := by
    by_contra h7
    exact hc.free _ ⟨hms.1.trans hm2, not_le.1 h7⟩ _ (Ioo_subset_Icc_self (sig_mem x₀)) h.root_con
  obtain ⟨rfl, rfl, h3⟩ := key hc (hm1.trans hms.2) h2
  refine ⟨s₀, t₀, hc, h3, ?_⟩
  apply Subset.antisymm
  · rw [h.disksF]
    rintro _ ⟨s₀', s₁', t₀', t₁', hc', h4, rfl⟩
    rcases le_or_gt s₁' (sigmoid y₁) with h5 | h5
    · refine Or.inr (disk_bp S (sig_mem _) (sig_mem _) hc' h5 ?_).1
      rw [← not_lt, ← S.lt_iff (Ioo_subset_Icc_self (sig_mem (y₁ + 1))) hc'.s1I (Ioo_subset_Icc_self (sig_mem x₀)) hc'.t1I h.root_con hc'.closing]
      exact not_lt.2 h4
    · obtain ⟨h6, h7, h8⟩ := key hc' h5 h4
      obtain ⟨rfl, -, rfl, -⟩ := S.same_a hc hc' hms ⟨h8.trans hm1, h6 ▸ hm2⟩
      left; rw [h6, h7]
  · refine insert_subset ?_ (disk_ext S (sig_mem _) (sig_mem _) (sig_mem _) (sig_le.2 (by linarith)))
    exact (disk_bp S (sig_mem _) (sig_mem _) hc le_rfl le_rfl).1

end Cy

end IGBlueprint.Lib.N72_3Fin.Cfg
