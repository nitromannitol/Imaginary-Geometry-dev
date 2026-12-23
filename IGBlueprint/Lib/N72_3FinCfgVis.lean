import IGBlueprint.Lib.N72_3FinCfgClk

/-!
# Node 72.3, `CfgStep`: the visits of the walls

`vis`, `vis_iff`: the later path visits a new wall point exactly when the ray does. `con_one`: one visit of a contact. `sep_before`, `sep_after`: the later path is above a contact before its visit and below after it.
`Ck.wall_back`: the walls run backwards on the later path. `Ck.once`.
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
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N60_4Fin (ft)
open Real (sigmoid)

local notation "I" => unitInterval

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ t₁ q : ℝ}

namespace Cy

variable (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q)
include h

theorem vis {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) : ∃ t > s, d.L t = u ∧ Y t = Fw b E u := by
  have h1 : u ∈ Wl a b := by rcases hu with ⟨y, -, rfl⟩ | ⟨x, -, rfl⟩; exacts [Or.inl ⟨y, rfl⟩, Or.inr ⟨x, rfl⟩]
  obtain ⟨t, ht⟩ := h.sf.wall u h1
  exact ⟨t, (h.fw_visit hu ht).1, ht, (h.fw_visit hu ht).2⟩

theorem vis_iff {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) {t : ℝ} (ht : s ≤ t) : Y t = Fw b E u ↔ d.L t = u :=
  ⟨fun e1 => by rw [← h.tim t ht, e1, (h.fw_spec hu).2], fun e1 => (h.fw_visit hu e1).2⟩

theorem con_one {y x t t' : ℝ} (e1 : a.pos y = b.pos x) (h1 : d.L t = a.pos y) (h2 : d.L t' = a.pos y) : t = t' :=
  h.sf.con (a.pos y) ⟨⟨y, rfl⟩, x, e1.symm⟩ 0 t t' (by rw [dz, h1]) (by rw [dz, h2])

/-- The times of a contact. -/
theorem con_time {y x : ℝ} (hy : y < y₁) (e1 : a.pos y = b.pos x) : ∃ tc > s, Y tc = Fl a b E y₁ q y ∧ d.L tc = a.pos y ∧ ∀ t ≥ s, Y t = Fl a b E y₁ q y → t = tc := by
  obtain ⟨tc, h1, h2, h3⟩ := h.vis (h.nwa hy)
  refine ⟨tc, h1, by rw [fl_lt hy, h3], h2, fun t ht e2 => ?_⟩
  rw [fl_lt hy, h.vis_iff (h.nwa hy) ht] at e2
  exact h.con_one e1 e2 h2

section
variable {y x : ℝ} (hy : y < y₁) (hx : x < x₀) (e1 : a.pos y = b.pos x) {tc : ℝ} (hc : Y tc = Fl a b E y₁ q y) (hL : d.L tc = a.pos y) (hu : ∀ t ≥ s, Y t = Fl a b E y₁ q y → t = tc)
include hy hx e1 hc hL hu

omit hy hx e1 hc hL hu in
theorem pk_ne {t y : ℝ} (e2 : Y t ≠ Fl a b E y₁ q y) : pk (Y t) ≠ lineArc (Fl a b E y₁ q) (sigmoid y) := by
  rw [arc_sig]; exact fun e3 => e2 (N29_5Fin.pk_injective e3)

theorem con_eq : lineArc (Pa (Fl a b E y₁ q)).pos (sigmoid y) = lineArc (Pa (Gl b E x₀)).pos (sigmoid x) := by
  show lineArc (Fl a b E y₁ q) _ = lineArc (Gl b E x₀) _
  rw [arc_sig, arc_sig, h.con_of hy hx e1]

theorem sep_before (hs : s < tc) : ∀ t ∈ Ico s tc, pk (Y t) ∈ Sd (Pa (Fl a b E y₁ q)) (Pa (Gl b E x₀)) false (sigmoid y) (sigmoid x) := by
  refine path_sep h.str (Ioo_subset_Icc_self (sig_mem y)) (Ioo_subset_Icc_self (sig_mem x)) (h.con_eq hy hx e1 hc hL hu) isPreconnected_Ico h.cY.continuousOn
    (fun t ht => h.bn_sub (h.y_bn ht.1)) (fun t ht => h.pk_ne fun e2 => ht.2.ne (hu t ht.1 e2)) false ⟨s, ⟨le_rfl, hs⟩, ?_⟩
  refine Or.inr (Or.inl ⟨sigmoid (y₁ + 1), ⟨sig_le.2 (by linarith), (sig_mem _).2.le⟩, ?_⟩)
  show lineArc (Fl a b E y₁ q) _ = _
  rw [arc_sig, fl_root, h.Ys]

theorem sep_after (hs : s < tc) : ∀ t ∈ Ioi tc, pk (Y t) ∈ Sd (Pa (Fl a b E y₁ q)) (Pa (Gl b E x₀)) true (sigmoid y) (sigmoid x) := by
  obtain ⟨t', h1, h2, h3⟩ := h.vis (h.nwa (show y - 1 < y₁ by linarith))
  obtain ⟨r, h4, h5⟩ := h.sf.bka (y - 1) y (by linarith) t' h2
  obtain rfl := h.con_one e1 h5 hL
  refine path_sep h.str (Ioo_subset_Icc_self (sig_mem y)) (Ioo_subset_Icc_self (sig_mem x)) (h.con_eq hy hx e1 hc hL hu) isPreconnected_Ioi h.cY.continuousOn
    (fun t ht => h.bn_sub (h.y_bn (hs.trans ht).le)) (fun t ht => h.pk_ne fun e2 => (ne_of_gt ht) (hu t (hs.trans ht).le e2)) true ⟨t', h4, ?_⟩
  refine Or.inr (Or.inl ⟨sigmoid (y - 1), ⟨(sig_mem _).1.le, sig_le.2 (by linarith)⟩, ?_⟩)
  show lineArc (Fl a b E y₁ q) _ = _
  rw [arc_sig, fl_lt (by linarith), h3]

/-- In a cell on the root side of the contact the path is not later than the contact. -/
theorem le_of_cell (hs : s < tc) {s₀ s₁ τ₀ τ₁ t : ℝ} (hC : Cell (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁) (h1 : sigmoid y ≤ s₀)
    (h2 : pk (Y t) ∈ closure (jordanIn (loop (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁))) : t ≤ tc := by
  by_contra hn
  have h3 := sd_cell h.str (Ioo_subset_Icc_self (sig_mem y)) (Ioo_subset_Icc_self (sig_mem x)) (h.con_eq hy hx e1 hc hL hu) (b := false) hC (Icc_subset_Icc h1 hC.s1) h2
  have h4 := sd_inter h.str (Ioo_subset_Icc_self (sig_mem y)) (Ioo_subset_Icc_self (sig_mem x)) (h.con_eq hy hx e1 hc hL hu) (h.sep_after hy hx e1 hc hL hu hs t (not_le.1 hn)) h3
  have h5 : Y t = Fl a b E y₁ q y := by
    by_contra h6; exact h.pk_ne h6 h4
  exact hn (hu t (hs.trans (not_le.1 hn)).le h5).le

/-- In a cell on the pole side of the contact the path is not earlier than the contact. -/
theorem ge_of_cell (hs : s < tc) {s₀ s₁ τ₀ τ₁ t : ℝ} (ht : s ≤ t) (hC : Cell (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁) (h1 : s₁ ≤ sigmoid y)
    (h2 : pk (Y t) ∈ closure (jordanIn (loop (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁))) : tc ≤ t := by
  by_contra hn
  have h3 := sd_cell h.str (Ioo_subset_Icc_self (sig_mem y)) (Ioo_subset_Icc_self (sig_mem x)) (h.con_eq hy hx e1 hc hL hu) (b := true) hC (Icc_subset_Icc hC.s0 h1) h2
  have h4 := sd_inter h.str (Ioo_subset_Icc_self (sig_mem y)) (Ioo_subset_Icc_self (sig_mem x)) (h.con_eq hy hx e1 hc hL hu) h3 (h.sep_before hy hx e1 hc hL hu hs t ⟨ht, not_le.1 hn⟩)
  have h5 : Y t = Fl a b E y₁ q y := by
    by_contra h6; exact h.pk_ne h6 h4
  exact hn (hu t ht h5).ge

end

/-- The contacts of the walls. -/
theorem con_zb {x' : Sph} : x' ∈ (Zb a b E x₀ y₁ q).contacts ↔ x' = pole ∨ ∃ y x, y < y₁ ∧ x < x₀ ∧ a.pos y = b.pos x ∧ x' = pt (sc (Fl a b E y₁ q y)) := by
  rw [Zb, con_bp h.str (sig_mem y₁) (sig_mem x₀)]
  constructor
  · rintro ⟨t, ht, u, hu, e1, rfl⟩
    rcases ht.1.eq_or_lt with h1 | h1
    · left; rw [← h1, wf_zero]
    · have h2 : t ∈ Ioo (0:ℝ) 1 := ⟨h1, ht.2.trans_lt (sig_mem _).2⟩
      obtain ⟨h3, ⟨h4, h5, h6⟩ | ⟨h4, -⟩⟩ := h.con_clock h2 ⟨hu.1, hu.2.trans (sig_mem _).2.le⟩ e1
      · exact Or.inr ⟨_, _, h4, h5, h6, wf_mid _ h2⟩
      · exact absurd ht.2 (not_le.2 (by rw [h4]; exact sig_iff.2 (by linarith)))
  · rintro (rfl | ⟨y, x, h1, h2, h3, rfl⟩)
    · exact ⟨0, ⟨le_rfl, (sig_mem _).1.le⟩, 0, ⟨le_rfl, (sig_mem _).1.le⟩, by rw [N29_5Fin.lineArc_zero, N29_5Fin.lineArc_zero], (wf_zero _).symm⟩
    · exact ⟨sigmoid y, ⟨(sig_mem _).1.le, sig_le.2 h1.le⟩, sigmoid x, ⟨(sig_mem _).1.le, sig_le.2 h2.le⟩, by rw [arc_sig, arc_sig, h.con_of h1 h2 h3], (wf_sig _ _).symm⟩

theorem cl_cell {s₀ s₁ τ₀ τ₁ : ℝ} {z : ℂ} (h1 : pt (sc z) ∈ closure (ch (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁).U) :
    pk z ∈ closure (jordanIn (loop (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁)) := by
  have h2 : IsOpenEmbedding fun z => pt (sc z) := OnePoint.isOpenEmbedding_coe.comp sch.isOpenEmbedding
  have h3 : (ch (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁).U = (fun z => pt (sc z)) '' (pk ⁻¹' jordanIn (loop (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁)) := image_image _ _ _
  rw [h3] at h1
  have h4 : z ∈ closure (pk ⁻¹' jordanIn (loop (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁)) := by
    rw [h2.isInducing.closure_eq_preimage_closure_image]; exact h1
  have h5 : pk ⁻¹' jordanIn (loop (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁) ⊆ pk ⁻¹' closure (jordanIn (loop (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁)) := fun w hw => subset_closure hw
  exact closure_minimal h5 (isClosed_closure.preimage N29_5Fin.continuous_pk) h4

end Cy

namespace Ck

variable {X : Curve} {θ : ℝ → ℝ} (k : Ck X s Y θ) (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q)
include k h

/-- **The path visits each contact once.** -/
theorem once : ∀ u ∈ I, X.run u ∈ (Zb a b E x₀ y₁ q).contacts → u = ft X (X.run u) := by
  intro u hu h1
  rcases hu.2.eq_or_lt with rfl | h2
  · rw [k.one, k.first_pole]
  obtain ⟨t, ht, rfl⟩ := k.surj u hu h2
  rw [k.run t ht] at h1 ⊢
  rcases h.con_zb.1 h1 with h3 | ⟨y, x, hy, hx, e1, h3⟩
  · exact absurd h3 (OnePoint.coe_ne_infty _)
  · obtain ⟨tc, -, -, -, h4⟩ := h.con_time hy e1
    have h5 := ptsc_inj h3
    exact (k.first ht fun t' ht' e2 => (h4 t ht h5).trans_le (h4 t' ht' (e2.trans h5)).ge).symm

/-- The first visit of a contact. -/
theorem ft_con {y tc : ℝ} (hs : s < tc) (hc : Y tc = Fl a b E y₁ q y) (hu : ∀ t ≥ s, Y t = Fl a b E y₁ q y → t = tc) : ft X (wf (Fl a b E y₁ q) (sigmoid y)) = θ tc := by
  rw [wf_sig, ← hc]
  exact k.first hs.le fun t' ht' e2 => (hu t' ht' (e2.trans hc)).ge

end Ck

end IGBlueprint.Lib.N72_3Fin.Cfg
