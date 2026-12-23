import IGBlueprint.Lib.N72_3FinCfgVis

/-!
# Node 72.3, `CfgStep`: the time clauses of `Root`

`Ck.inC`, `Ck.inV`: the times in the closed disks. `Ck.walls`: the walls run backwards on the later path.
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
open IGBlueprint.Lib.N60_4Fin (ft)
open Real (sigmoid)

local notation "I" => unitInterval

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ t₁ q : ℝ}

theorem exists_first {s : ℝ} {Y : ℝ → ℂ} (hc : Continuous Y) {z : ℂ} (h : ∃ t ≥ s, Y t = z) : ∃ t ≥ s, Y t = z ∧ ∀ t' ≥ s, Y t' = z → t ≤ t' := by
  set S := {t | s ≤ t ∧ Y t = z}
  have h1 : IsClosed S := (isClosed_le continuous_const continuous_id).inter (isClosed_eq hc continuous_const)
  have h2 : BddBelow S := ⟨s, fun t ht => ht.1⟩
  have h3 := h1.csInf_mem h h2
  exact ⟨sInf S, h3.1, h3.2, fun t' h4 h5 => csInf_le h2 ⟨h4, h5⟩⟩

namespace Ck

variable {X : Curve} {θ : ℝ → ℝ} (k : Ck X s Y θ)
include k

/-- A line which the path visits backwards. -/
theorem back_of {f : ℝ → ℂ} (hY : Continuous Y) (hf : ProperLine f) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) (hv : ∀ x, sigmoid x ≤ σ → ∃ t ≥ s, Y t = f x)
    (ho : ∀ x x', x < x' → sigmoid x' ≤ σ → ∀ t ≥ s, Y t = f x → ∃ r ≥ s, r < t ∧ Y r = f x') : BackwardsOn X (wp f σ) := by
  obtain ⟨ψ, W⟩ := exists_wc hf hσ
  have hI : ∀ {α}, α ∈ Icc 0 σ → α ≠ 0 → α ∈ Ioo (0:ℝ) 1 := fun {α} h1 h2 => ⟨lt_of_le_of_ne h1.1 (Ne.symm h2), h1.2.trans_lt hσ.2⟩
  have hm : ∀ {α}, α ∈ Icc 0 σ → wf f α ∈ X.trace := fun {α} h1 => by
    rw [k.trace]
    by_cases h2 : α = 0
    · left; rw [h2, wf_zero]
    · obtain ⟨t, ht, e1⟩ := hv (N29_5Fin.lt α) (by rw [sig_lt (hI h1 h2)]; exact h1.2)
      right; rw [wf_mid f (hI h1 h2)]
      exact ⟨t, ht, congrArg (fun z => pt (sc z)) e1⟩
  have hlt : ∀ {α β}, α ∈ Icc 0 σ → β ∈ Icc 0 σ → α < β → ft X (wf f β) < ft X (wf f α) := fun {α β} h1 h2 h3 => by
    have h4 := hI h2 (h1.1.trans_lt h3).ne'
    obtain ⟨t', ht', e1⟩ := hv (N29_5Fin.lt β) (by rw [sig_lt h4]; exact h2.2)
    by_cases h5 : α = 0
    · rw [h5, wf_zero, k.first_pole, wf_mid f h4, ← e1]
      exact (k.first_le ht').trans_lt (k.mem t' ht').2
    · have h6 := hI h1 h5
      obtain ⟨t, ht, e2, h7⟩ := exists_first hY (hv (N29_5Fin.lt α) (by rw [sig_lt h6]; exact h1.2))
      obtain ⟨r, hr, h8, e3⟩ := ho _ _ (N29_5Fin.lt_strictMono h6 h4 h3) (by rw [sig_lt h4]; exact h2.2) t ht e2
      refine lt_of_le_of_ne ?_ fun e4 => ?_
      · rw [wf_mid f h6, wf_mid f h4, ← e3, ← e2, k.first ht fun t' h9 h10 => h7 t' h9 (h10.trans e2)]
        exact (k.first_le hr).trans (k.mono _ _ hr h8.le)
      · exact h3.ne' (W.inj h2 h1 (N60_4Fin.ft_inj (hm h2) (hm h1) e4))
  have ht := W.trace
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [ht] at hx; obtain ⟨α, h1, rfl⟩ := hx; exact hm h1
  rw [ht] at hx hy
  obtain ⟨α, h1, rfl⟩ := hx
  obtain ⟨β, h2, rfl⟩ := hy
  rw [W.prec h1 h2]
  constructor
  · intro h3
    refine ⟨hm h2, hm h1, ?_⟩
    rcases h3.eq_or_lt with h4 | h4
    · rw [h4]
    · exact (hlt h1 h2 h4).le
  · rintro ⟨-, -, h3⟩
    exact not_lt.1 fun h4 => absurd h3 (not_le.2 (hlt h2 h1 h4))

variable (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q)
include h

/-- **The walls run backwards on the path.** -/
theorem walls (j : Side) : BackwardsOn X (Zb a b E x₀ y₁ q j) := by
  cases j
  · refine k.back_of h.cY h.line_g (sig_mem x₀) (fun x hx => ?_) fun x x' hx hx' t ht e1 => ?_
    · rcases (sig_le.1 hx).eq_or_lt with h1 | h1
      · exact ⟨s, le_rfl, by rw [h1, gl_x₀, h.Ys]⟩
      · obtain ⟨t, h2, -, h3⟩ := h.vis (h.nwb h1)
        exact ⟨t, h2.le, by rw [h3, gl_lt h1]⟩
    · have h2 := sig_le.1 hx'
      have hx0 := hx.trans_le h2
      rw [gl_lt hx0, h.vis_iff (h.nwb hx0) ht] at e1
      rcases h2.eq_or_lt with h1 | h1
      · exact ⟨s, le_rfl, (h.fw_visit (h.nwb hx0) e1).1, by rw [h1, gl_x₀, h.Ys]⟩
      · obtain ⟨r, h3, h4⟩ := h.sf.bkc x x' hx t e1
        obtain ⟨h5, h6⟩ := h.fw_visit (h.nwb h1) h4
        exact ⟨r, h5.le, h3, by rw [h6, gl_lt h1]⟩
  · refine k.back_of h.cY h.line_f (sig_mem y₁) (fun x hx => ?_) fun x x' hx hx' t ht e1 => ?_
    · rcases (sig_le.1 hx).eq_or_lt with h1 | h1
      · exact ⟨t₁, h.t1.le, by rw [h1, fl_y₁, h.Yt]⟩
      · obtain ⟨t, h2, -, h3⟩ := h.vis (h.nwa h1)
        exact ⟨t, h2.le, by rw [h3, fl_lt h1]⟩
    · have h2 := sig_le.1 hx'
      have hx0 := hx.trans_le h2
      rw [fl_lt hx0, h.vis_iff (h.nwa hx0) ht] at e1
      rcases h2.eq_or_lt with h1 | h1
      · exact ⟨t₁, h.t1.le, h.first t x hx0 e1, by rw [h1, fl_y₁, h.Yt]⟩
      · obtain ⟨r, h3, h4⟩ := h.sf.bka x x' hx t e1
        obtain ⟨h5, h6⟩ := h.fw_visit (h.nwa h1) h4
        exact ⟨r, h5.le, h3, by rw [h6, fl_lt h1]⟩

/-- **A path point in a closed cell is not later than the end of the cell next to the pole.** -/
theorem leave_ok {s₀ s₁ τ₀ τ₁ t : ℝ} (hC : Cell (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁) (h1 : s₀ < sigmoid y₁) (ht : s ≤ t)
    (h2 : pk (Y t) ∈ closure (jordanIn (loop (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁))) : θ t ≤ ft X (wf (Fl a b E y₁ q) s₀) := by
  rcases hC.s0.eq_or_lt with h3 | h3
  · rw [← h3, wf_zero, k.first_pole]; exact (k.mem t ht).2.le
  have h4 : s₀ ∈ Ioo (0:ℝ) 1 := ⟨h3, h1.trans (sig_mem _).2⟩
  obtain ⟨-, ⟨hy, hx, e1⟩ | ⟨h5, -⟩⟩ := h.con_clock h4 hC.t0I hC.opening
  · obtain ⟨tc, hs, hc, hL, hu⟩ := h.con_time hy e1
    have h6 := k.ft_con h hs hc hu
    rw [sig_lt h4] at h6
    rw [h6]
    exact k.mono _ _ ht (h.le_of_cell hy hx e1 hc hL hu hs hC (sig_lt h4).le h2)
  · exact absurd h1 (not_lt.2 (by rw [h5]; exact sig_le.2 (by linarith)))

/-- **The times in a closed disk.** -/
theorem inC (hsub : (Zb a b E x₀ y₁ q).disks ⊆ (Zf a b E x₀ y₁ q).disks) : ∀ C ∈ (Zb a b E x₀ y₁ q).disks, ∀ u ∈ I, X.run u ∉ (Zb a b E x₀ y₁ q).contacts →
    X.run u ∈ closure C.U → u ∈ C.interval X := by
  intro C hC u hu h1 h2
  have h3 := hsub hC
  rw [h.disksF] at h3
  obtain ⟨s₀, s₁, τ₀, τ₁, hc, -, rfl⟩ := h3
  obtain ⟨ψ, W⟩ := exists_wc h.line_f (sig_mem y₁)
  have h4 : s₁ ≤ sigmoid y₁ := by
    obtain ⟨-, -, r, hr, -, -, e1, -⟩ := N47_2Fin.edge_times (Z := Zb a b E x₀ y₁ q) (s := .right) W.simple hC
    obtain ⟨t, ht, rfl⟩ := W.surj r hr
    have e2 : wf (Fl a b E y₁ q) t = wf (Fl a b E y₁ q) s₁ := (W.run t ht).symm.trans e1
    have h5 : s₁ < 1 := by
      refine lt_of_le_of_ne hc.s1 fun h6 => ?_
      have h7 := hc.closing
      have h8 : wf (Fl a b E y₁ q) s₁ = pole := by
        rw [h6]; unfold wf; rw [N29_5Fin.lineArc_one]; exact Qs_off N29_5Fin.one_notMem_Diam
      rw [h8, ← wf_zero (Fl a b E y₁ q)] at e2
      have h9 := wf_inj h.line_f ⟨ht.1, ht.2.trans_lt (sig_mem _).2⟩ ⟨le_rfl, one_pos⟩ e2
      -- enter = pole = leave
      obtain ⟨l, hl, r', hr', h10, e3, e4, -⟩ := N47_2Fin.edge_times (Z := Zb a b E x₀ y₁ q) (s := .right) W.simple hC
      have e5 : (Zb a b E x₀ y₁ q .right).run r' = (Zb a b E x₀ y₁ q .right).run 0 := by
        rw [e4]; show wf _ s₁ = _; rw [h8]; exact (W.zero ▸ (W.run 0 ⟨le_rfl, (sig_mem _).1.le⟩).trans (wf_zero _)).symm
      have := W.simple hr' ⟨le_rfl, zero_le_one⟩ e5
      exact absurd h10 (not_lt.2 (this ▸ hl.1))
    rw [← wf_inj h.line_f ⟨ht.1, ht.2.trans_lt (sig_mem _).2⟩ ⟨hc.s0.trans hc.slt.le, h5⟩ e2]
    exact ht.2
  have h5 : s₁ ∈ Ioo (0:ℝ) 1 := ⟨hc.s0.trans_lt hc.slt, h4.trans_lt (sig_mem _).2⟩
  have h6 : u < 1 := lt_of_le_of_ne hu.2 fun h7 => h1 (h.con_zb.2 (Or.inl (by rw [h7, k.one])))
  obtain ⟨t, ht, rfl⟩ := k.surj u hu h6
  rw [k.run t ht] at h2
  have h7 := h.cl_cell h2
  refine ⟨?_, k.leave_ok h hc (hc.slt.trans_le h4) ht h7⟩
  obtain ⟨-, ⟨hy, hx, e1⟩ | ⟨h8, -⟩⟩ := h.con_clock h5 hc.t1I hc.closing
  · obtain ⟨tc, hs, hq, hL, hv⟩ := h.con_time hy e1
    have h8 := k.ft_con h hs hq hv
    rw [sig_lt h5] at h8
    show ft X (wf (Fl a b E y₁ q) s₁) ≤ _
    rw [h8]
    exact k.mono _ _ hs.le (h.ge_of_cell hy hx e1 hq hL hv hs ht hc (sig_lt h5).ge h7)
  · exact absurd h4 (not_le.2 (by rw [h8]; exact sig_iff.2 (by linarith)))

/-- **The times in the last disk.** -/
theorem inV {s₀ s₁ τ₀ τ₁ : ℝ} (hc : Cell (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁) (h0 : s₀ < sigmoid y₁) : ∀ u ∈ I, X.run u ∉ (Zb a b E x₀ y₁ q).contacts →
    X.run u ∈ closure (ch (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁).U → u ≤ ft X (ch (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁).leave := by
  intro u hu h1 h2
  have h6 : u < 1 := lt_of_le_of_ne hu.2 fun h7 => h1 (h.con_zb.2 (Or.inl (by rw [h7, k.one])))
  obtain ⟨t, ht, rfl⟩ := k.surj u hu h6
  rw [k.run t ht] at h2
  exact k.leave_ok h hc h0 ht (h.cl_cell h2)

end Ck

end IGBlueprint.Lib.N72_3Fin.Cfg
