import IGBlueprint.Lib.N72_3FinCfgCrv

/-!
# Node 72.3, `CfgStep`: the band between two lines up to a contact

`BP f g σ τ`: the two lines up to a contact, as curves from `pole`. `Wc`: such a curve on the clock of the line. `weak_bp`: the pair is a band in the sense of `Weak`, its disks are
the chambers of the cells before the contact (`Gc`). `closed_bp`: the closed band is the part `Sd` of the band before the contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap Cell loop pk lineArc lineArc_mid Diam Par)
open IGBlueprint.Lib.N48_4Fin (Str Con)
open IGBlueprint.Lib.N64_5Fin (Weak)

local notation "I" => unitInterval

/-! ### A piece of a line as a curve -/

/-- The curve `X` runs along `F` on `[0, σ]`, in the clock `ψ`. -/
structure Wc (X : Curve) (F : ℝ → Sph) (σ : ℝ) (ψ : ℝ → ℝ) : Prop where
  simple : X.Simple
  zero : ψ 0 = 0
  one : ψ σ = 1
  mono : StrictMonoOn ψ (Icc 0 σ)
  mem : ∀ t ∈ Icc 0 σ, ψ t ∈ I
  surj : ∀ u ∈ I, ∃ t ∈ Icc 0 σ, ψ t = u
  run : ∀ t ∈ Icc 0 σ, X.run (ψ t) = F t

theorem exists_wc {f : ℝ → ℂ} (hf : ProperLine f) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) : ∃ ψ, Wc (wp f σ) (wf f) σ ψ := by
  obtain ⟨φ, h⟩ := wp_par hf hσ
  have hd : ∀ t ∈ Icc 0 σ, t / σ ∈ I := fun t ht => ⟨div_nonneg ht.1 hσ.1.le, (div_le_one hσ.1).2 ht.2⟩
  refine ⟨fun t => φ (t / σ), h.simple, by simp [h.zero], by simp only [div_self hσ.1.ne', h.one], fun s hs t ht hst => ?_, fun t ht => h.mem _ (hd t ht), fun u hu => ?_, fun t ht => ?_⟩
  · exact h.mono (hd s hs) (hd t ht) (div_lt_div_of_pos_right hst hσ.1)
  · obtain ⟨t, ht, rfl⟩ := h.surj u hu
    exact ⟨σ * t, piece_mem hσ ht, by simp only [mul_div_cancel_left₀ _ hσ.1.ne']⟩
  · have := h.run _ (hd t ht)
    rwa [mul_div_cancel₀ _ hσ.1.ne'] at this

namespace Wc

variable {X : Curve} {F : ℝ → Sph} {σ : ℝ} {ψ : ℝ → ℝ} (h : Wc X F σ ψ)
include h

theorem trace : X.trace = F '' Icc 0 σ := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨t, ht, rfl⟩ := h.surj u hu
    exact ⟨t, ht, (h.run t ht).symm⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, h.mem t ht, h.run t ht⟩

theorem image {s t : ℝ} (hs : s ∈ Icc 0 σ) (ht : t ∈ Icc 0 σ) : X.run '' Ioo (ψ s) (ψ t) = F '' Ioo s t := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨q, hq, rfl⟩ := h.surj u ⟨(h.mem s hs).1.trans hu.1.le, hu.2.le.trans (h.mem t ht).2⟩
    exact ⟨q, ⟨(h.mono.lt_iff_lt hs hq).1 hu.1, (h.mono.lt_iff_lt hq ht).1 hu.2⟩, (h.run q hq).symm⟩
  · rintro ⟨q, hq, rfl⟩
    have hqI : q ∈ Icc 0 σ := ⟨hs.1.trans hq.1.le, hq.2.le.trans ht.2⟩
    exact ⟨ψ q, ⟨(h.mono.lt_iff_lt hs hqI).2 hq.1, (h.mono.lt_iff_lt hqI ht).2 hq.2⟩, h.run q hqI⟩

theorem prec {s t : ℝ} (hs : s ∈ Icc 0 σ) (ht : t ∈ Icc 0 σ) : X.precedes (F s) (F t) ↔ s ≤ t := by
  rw [← h.run s hs, ← h.run t ht, N47_2Fin.prec_iff h.simple (h.mem s hs) (h.mem t ht), h.mono.le_iff_le hs ht]

theorem inj {s t : ℝ} (hs : s ∈ Icc 0 σ) (ht : t ∈ Icc 0 σ) (e : F s = F t) : s = t :=
  h.mono.injOn hs ht (h.simple (h.mem s hs) (h.mem t ht) (by rw [h.run s hs, h.run t ht, e]))

end Wc

/-! ### The pair -/

def BP (f g : ℝ → ℂ) (σ τ : ℝ) : BankPair := fun s => s.select (wp g τ) (wp f σ)

/-- The chambers of the cells up to `σ`. -/
def Gc (f g : ℝ → ℂ) (σ : ℝ) : Set Chamber := {C | ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧ s₁ ≤ σ ∧ C = ch f g s₀ s₁ t₀ t₁}

variable {f g : ℝ → ℂ} {σ τ : ℝ}

section
variable (S : Str (Pa f) (Pa g)) (hσ : σ ∈ Ioo (0:ℝ) 1) (hτ : τ ∈ Ioo (0:ℝ) 1)
include S hσ hτ

theorem wall_iff {t u : ℝ} (ht : t ∈ Icc 0 σ) (hu : u ∈ Icc 0 τ) : wf f t = wf g u ↔ lineArc f t = lineArc g u :=
  wf_iff ⟨ht.1, ht.2.trans_lt hσ.2⟩ ⟨hu.1, hu.2.trans_lt hτ.2⟩

theorem con_bp (x : Sph) : x ∈ (BP f g σ τ).contacts ↔ ∃ t ∈ Icc 0 σ, ∃ u ∈ Icc 0 τ, lineArc f t = lineArc g u ∧ x = wf f t := by
  show x ∈ (wp g τ).trace ∩ (wp f σ).trace ↔ _
  rw [wp_trace (f := f) S.la hσ, wp_trace (f := g) S.lc hτ]
  constructor
  · rintro ⟨⟨u, hu, e1⟩, t, ht, rfl⟩
    exact ⟨t, ht, u, hu, (wall_iff S hσ hτ ht hu).1 e1.symm, rfl⟩
  · rintro ⟨t, ht, u, hu, e1, rfl⟩
    exact ⟨⟨u, hu, ((wall_iff S hσ hτ ht hu).2 e1).symm⟩, t, ht, rfl⟩

/-- A cell of the lines with ends in the pieces gives a disk. -/
theorem disk_bp {s₀ s₁ t₀ t₁ : ℝ} (h : Cell f g s₀ s₁ t₀ t₁) (h1 : s₁ ≤ σ) (h2 : t₁ ≤ τ) : ch f g s₀ s₁ t₀ t₁ ∈ (BP f g σ τ).disks ∧
    ((BP f g σ τ).across (ch f g s₀ s₁ t₀ t₁) .right).openTrace = wf f '' Ioo s₀ s₁ ∧
    ((BP f g σ τ).across (ch f g s₀ s₁ t₀ t₁) .left).openTrace = wf g '' Ioo t₀ t₁ := by
  obtain ⟨F, hF, b1, b2⟩ := ch_strip S h (h1.trans_lt hσ.2)
  obtain ⟨ψ, W⟩ := exists_wc (f := f) S.la hσ
  obtain ⟨ψ', W'⟩ := exists_wc (f := g) S.lc hτ
  have m0 : s₀ ∈ Icc 0 σ := ⟨h.s0, h.slt.le.trans h1⟩
  have m1 : s₁ ∈ Icc 0 σ := ⟨h.s0.trans h.slt.le, h1⟩
  have n0 : t₀ ∈ Icc 0 τ := ⟨h.t0, h.tlt.le.trans h2⟩
  have n1 : t₁ ∈ Icc 0 τ := ⟨h.t0.trans h.tlt.le, h2⟩
  have hs : ∀ s, (BP f g σ τ s).Simple := fun s => by cases s; exacts [W'.simple, W.simple]
  obtain ⟨h3, h4⟩ := N64_5Fin.disk_new (Z := BP f g σ τ) (D := ch f g s₀ s₁ t₀ t₁) (f := F) hs (l := fun s => s.select (ψ' t₀) (ψ s₀)) (e := fun s => s.select (ψ' t₁) (ψ s₁))
    (fun s => by cases s; exacts [W'.mem _ n0, W.mem _ m0]) (fun s => by cases s; exacts [W'.mem _ n1, W.mem _ m1])
    (fun s => by cases s; exacts [W'.mono n0 n1 h.tlt, W.mono m0 m1 h.slt])
    (fun s => by
      cases s
      · exact (W'.run _ n0).trans ((wall_iff S hσ hτ m0 n0).2 h.opening).symm
      · exact W.run _ m0)
    (fun s => by
      cases s
      · exact (W'.run _ n1).trans ((wall_iff S hσ hτ m1 n1).2 h.closing).symm
      · exact W.run _ m1) hF
    (fun s => by
      cases s
      · exact b2.trans (W'.image n0 n1).symm
      · exact b1.trans (W.image m0 m1).symm)
  exact ⟨h3, (h4 .right).trans (W.image m0 m1), (h4 .left).trans (W'.image n0 n1)⟩

theorem start_bp (s : Side) : (BP f g σ τ s).start = pole := by
  obtain ⟨ψ, W⟩ := exists_wc (f := f) S.la hσ
  obtain ⟨ψ', W'⟩ := exists_wc (f := g) S.lc hτ
  cases s
  · have := W'.run 0 ⟨le_rfl, hτ.1.le⟩; rw [W'.zero, wf_zero] at this; exact this
  · have := W.run 0 ⟨le_rfl, hσ.1.le⟩; rw [W.zero, wf_zero] at this; exact this

theorem finish_bp : (BP f g σ τ .right).finish = wf f σ ∧ (BP f g σ τ .left).finish = wf g τ := by
  obtain ⟨ψ, W⟩ := exists_wc (f := f) S.la hσ
  obtain ⟨ψ', W'⟩ := exists_wc (f := g) S.lc hτ
  constructor
  · have := W.run σ ⟨hσ.1.le, le_rfl⟩; rw [W.one] at this; exact this
  · have := W'.run τ ⟨hτ.1.le, le_rfl⟩; rw [W'.one] at this; exact this

/-- The order of the contacts on the two pieces. -/
theorem order_bp : ∀ x ∈ (BP f g σ τ).contacts, ∀ y ∈ (BP f g σ τ).contacts, (BP f g σ τ .left).precedes x y ↔ (BP f g σ τ .right).precedes x y := by
  obtain ⟨ψ, W⟩ := exists_wc (f := f) S.la hσ
  obtain ⟨ψ', W'⟩ := exists_wc (f := g) S.lc hτ
  intro x hx y hy
  obtain ⟨t, ht, u, hu, e1, rfl⟩ := (con_bp S hσ hτ x).1 hx
  obtain ⟨t', ht', u', hu', e2, rfl⟩ := (con_bp S hσ hτ y).1 hy
  have c0 : ∀ {r ρ : ℝ}, ρ < 1 → r ∈ Icc 0 ρ → r ∈ Icc (0:ℝ) 1 := fun hρ hr => ⟨hr.1, hr.2.trans hρ.le⟩
  show (wp g τ).precedes _ _ ↔ (wp f σ).precedes _ _
  rw [W.prec ht ht', (wall_iff S hσ hτ ht hu).2 e1, (wall_iff S hσ hτ ht' hu').2 e2, W'.prec hu hu', ← not_lt, ← not_lt,
    (S.lt_iff (c0 hσ.2 ht') (c0 hσ.2 ht) (c0 hτ.2 hu') (c0 hτ.2 hu) e2 e1)]

variable (e : lineArc f σ = lineArc g τ)
include e

/-- **The pair up to a contact is a band.** -/
theorem weak_bp : Weak (BP f g σ τ) ∧ (BP f g σ τ).disks = Gc f g σ := by
  obtain ⟨ψ, W⟩ := exists_wc (f := f) S.la hσ
  obtain ⟨ψ', W'⟩ := exists_wc (f := g) S.lc hτ
  have hσI := Ioo_subset_Icc_self hσ
  have hτI := Ioo_subset_Icc_self hτ
  have ht : ∀ {s₀ s₁ t₀ t₁ : ℝ}, Cell f g s₀ s₁ t₀ t₁ → (s₁ ≤ σ ↔ t₁ ≤ τ) := fun h => by
    rw [← not_lt, ← not_lt, S.lt_iff hσI h.s1I hτI h.t1I e h.closing]
  -- free points
  have fa : ∀ x y, 0 ≤ x → x < y → y ≤ σ → ∃ t ∈ Ioo x y, t ∉ Con (Pa f) (Pa g) := fun x y h1 h2 h3 => by
    by_contra hn
    push Not at hn
    obtain ⟨u, hu⟩ := exists_between h2
    obtain ⟨v, hv⟩ := exists_between hu.2
    have hI : ∀ t ∈ Icc u v, t ∈ Ioo (0:ℝ) 1 := fun t ht => ⟨h1.trans_lt (hu.1.trans_le ht.1), (ht.2.trans_lt (hv.2.trans_le h3)).trans hσ.2⟩
    refine S.na _ _ (N29_5Fin.lt_strictMono (hI u ⟨le_rfl, hv.1.le⟩) (hI v ⟨hv.1.le, le_rfl⟩) hv.1) ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt r
    have h4 : t ∈ Icc u v := ⟨(N29_5Fin.lt_strictMono.le_iff_le (hI u ⟨le_rfl, hv.1.le⟩) ht).1 hr.1, (N29_5Fin.lt_strictMono.le_iff_le ht (hI v ⟨hv.1.le, le_rfl⟩)).1 hr.2⟩
    obtain ⟨-, t', ht', e1⟩ := hn t ⟨hu.1.trans_le h4.1, h4.2.trans_lt hv.2⟩
    rw [lineArc_mid ht] at e1
    have h5 := N29_5Fin.mem_Ioo_of_Diam ht' (e1 ▸ N29_5Fin.pk_mem _)
    rw [lineArc_mid h5] at e1
    exact ⟨_, N29_5Fin.pk_injective e1⟩
  have fc : ∀ x y, 0 ≤ x → x < y → y ≤ τ → ∃ t ∈ Ioo x y, t ∉ Con (Pa g) (Pa f) := fun x y h1 h2 h3 => by
    by_contra hn
    push Not at hn
    obtain ⟨u, hu⟩ := exists_between h2
    obtain ⟨v, hv⟩ := exists_between hu.2
    have hI : ∀ t ∈ Icc u v, t ∈ Ioo (0:ℝ) 1 := fun t ht => ⟨h1.trans_lt (hu.1.trans_le ht.1), (ht.2.trans_lt (hv.2.trans_le h3)).trans hτ.2⟩
    refine S.nc _ _ (N29_5Fin.lt_strictMono (hI u ⟨le_rfl, hv.1.le⟩) (hI v ⟨hv.1.le, le_rfl⟩) hv.1) ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt r
    have h4 : t ∈ Icc u v := ⟨(N29_5Fin.lt_strictMono.le_iff_le (hI u ⟨le_rfl, hv.1.le⟩) ht).1 hr.1, (N29_5Fin.lt_strictMono.le_iff_le ht (hI v ⟨hv.1.le, le_rfl⟩)).1 hr.2⟩
    obtain ⟨-, t', ht', e1⟩ := hn t ⟨hu.1.trans_le h4.1, h4.2.trans_lt hv.2⟩
    rw [lineArc_mid ht] at e1
    have h5 := N29_5Fin.mem_Ioo_of_Diam ht' (e1 ▸ N29_5Fin.pk_mem _)
    rw [lineArc_mid h5] at e1
    exact ⟨_, N29_5Fin.pk_injective e1⟩
  have ca : ∀ t ∈ Icc 0 σ, wf f t ∈ (BP f g σ τ).contacts → t ∈ Con (Pa f) (Pa g) := fun t ht h1 => by
    obtain ⟨t', ht', u, hu, e1, e2⟩ := (con_bp S hσ hτ _).1 h1
    rw [W.inj ht ht' e2]
    exact ⟨⟨ht'.1, ht'.2.trans hσ.2.le⟩, u, ⟨hu.1, hu.2.trans hτ.2.le⟩, e1.symm⟩
  have cc : ∀ t ∈ Icc 0 τ, wf g t ∈ (BP f g σ τ).contacts → t ∈ Con (Pa g) (Pa f) := fun t ht h1 => by
    obtain ⟨t', ht', u, hu, e1, e2⟩ := (con_bp S hσ hτ _).1 h1
    rw [(wall_iff S hσ hτ ht' hu).2 e1] at e2
    rw [W'.inj ht hu e2]
    exact ⟨⟨hu.1, hu.2.trans hτ.2.le⟩, t', ⟨ht'.1, ht'.2.trans hσ.2.le⟩, e1⟩
  refine N64_5Fin.weak_mk (Gc f g σ) (fun s => by cases s; exacts [W'.simple, W.simple]) (fun s => by rw [start_bp S hσ hτ, start_bp S hσ hτ]) (fun s => ?_)
    (order_bp S hσ hτ) (fun s x hx y hy hxy => ?_) ?_ (fun s t ht' hn => ?_) ?_
  · obtain ⟨e1, e2⟩ := finish_bp S hσ hτ
    cases s
    · rfl
    · rw [e1, e2]; exact (wall_iff S hσ hτ ⟨hσ.1.le, le_rfl⟩ ⟨hτ.1.le, le_rfl⟩).2 e
  · cases s
    · obtain ⟨x, hx', rfl⟩ := W'.surj x hx
      obtain ⟨y, hy', rfl⟩ := W'.surj y hy
      obtain ⟨t, h1, h2⟩ := fc x y hx'.1 ((W'.mono.lt_iff_lt hx' hy').1 hxy) hy'.2
      have h3 : t ∈ Icc 0 τ := ⟨hx'.1.trans h1.1.le, h1.2.le.trans hy'.2⟩
      refine ⟨ψ' t, ⟨W'.mono hx' h3 h1.1, W'.mono h3 hy' h1.2⟩, fun h4 => h2 (cc t h3 ?_)⟩
      rw [show (BP f g σ τ .left).run (ψ' t) = wf g t from W'.run t h3] at h4; exact h4
    · obtain ⟨x, hx', rfl⟩ := W.surj x hx
      obtain ⟨y, hy', rfl⟩ := W.surj y hy
      obtain ⟨t, h1, h2⟩ := fa x y hx'.1 ((W.mono.lt_iff_lt hx' hy').1 hxy) hy'.2
      have h3 : t ∈ Icc 0 σ := ⟨hx'.1.trans h1.1.le, h1.2.le.trans hy'.2⟩
      refine ⟨ψ t, ⟨W.mono hx' h3 h1.1, W.mono h3 hy' h1.2⟩, fun h4 => h2 (ca t h3 ?_)⟩
      rw [show (BP f g σ τ .right).run (ψ t) = wf f t from W.run t h3] at h4; exact h4
  · rintro _ ⟨s₀, s₁, t₀, t₁, h, h1, rfl⟩
    exact (disk_bp S hσ hτ h h1 ((ht h).1 h1)).1
  · cases s
    · obtain ⟨t, h3, rfl⟩ := W'.surj t ht'
      have e1 : (BP f g σ τ .left).run (ψ' t) = wf g t := W'.run t h3
      rw [e1] at hn ⊢
      have h4 : t ∉ Con (Pa g) (Pa f) := fun ⟨h5, u, hu, e2⟩ => hn ((con_bp S hσ hτ _).2 ⟨u, by
        refine ⟨hu.1, not_lt.1 fun h6 => ?_⟩
        exact absurd ((S.lt_iff hσI hu hτI h5 e e2).1 h6) (not_lt.2 h3.2), t, h3, e2, ((wall_iff S hσ hτ (by
          refine ⟨hu.1, not_lt.1 fun h6 => ?_⟩
          exact absurd ((S.lt_iff hσI hu hτI h5 e e2).1 h6) (not_lt.2 h3.2)) h3).2 e2).symm⟩)
      obtain ⟨s₀, s₁, t₀, t₁, h, h5⟩ := S.cell_c ⟨h3.1, h3.2.trans hτ.2.le⟩ h4
      have h6 : t₁ ≤ τ := by
        by_contra h7
        exact S.free_c h τ ⟨h5.1.trans_le h3.2, not_le.1 h7⟩ σ hσI e
      have h7 := (ht h).2 h6
      exact ⟨_, ⟨s₀, s₁, t₀, t₁, h, h7, rfl⟩, by rw [(disk_bp S hσ hτ h h7 h6).2.2]; exact ⟨t, h5, rfl⟩⟩
    · obtain ⟨t, h3, rfl⟩ := W.surj t ht'
      have e1 : (BP f g σ τ .right).run (ψ t) = wf f t := W.run t h3
      rw [e1] at hn ⊢
      have h4 : t ∉ Con (Pa f) (Pa g) := fun ⟨h5, u, hu, e2⟩ => hn ((con_bp S hσ hτ _).2 ⟨t, h3, u, by
        refine ⟨hu.1, not_lt.1 fun h6 => ?_⟩
        exact absurd ((S.lt_iff hσI h5 hτI hu e e2.symm).2 h6) (not_lt.2 h3.2), e2.symm, rfl⟩)
      obtain ⟨s₀, s₁, t₀, t₁, h, h5⟩ := S.cell_a ⟨h3.1, h3.2.trans hσ.2.le⟩ h4
      have h6 : s₁ ≤ σ := by
        by_contra h7
        exact h.free σ ⟨h5.1.trans_le h3.2, not_le.1 h7⟩ τ hτI e
      exact ⟨_, ⟨s₀, s₁, t₀, t₁, h, h6, rfl⟩, by rw [(disk_bp S hσ hτ h h6 ((ht h).1 h6)).2.1]; exact ⟨t, h5, rfl⟩⟩
  · rintro _ ⟨s₀, s₁, t₀, t₁, h, h1, rfl⟩
    rw [start_bp S hσ hτ, (finish_bp S hσ hτ).2, wf_mid _ hτ]
    refine ⟨by rintro ⟨z, -, e1⟩; exact OnePoint.coe_ne_infty _ e1, ?_⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, e1⟩
    rw [sc_inj (OnePoint.coe_injective e1)] at hz
    have := N29_5Fin.pk_image_iff.1 (h.inside_gap S.la S.lc S.h1 hz)
    exact (N29_5Fin.range_notMem_sides S.lc _).2 this.2

/-- **The closed band.** -/
theorem closed_bp : (BP f g σ τ).closed = Qs '' (pt '' Sd (Pa f) (Pa g) true σ τ) := by
  have hr : (BP f g σ τ).rim = Qs '' (pt '' (lineArc f '' Icc 0 σ ∪ lineArc g '' Icc 0 τ)) := by
    show (wp g τ).trace ∪ (wp f σ).trace = _
    rw [wp_trace (f := f) S.la hσ, wp_trace (f := g) S.lc hτ, image_union, image_union, union_comm]
    simp only [image_image]; rfl
  unfold BankPair.closed BankPair.occupied
  rw [(weak_bp S hσ hτ e).2, hr]
  unfold Sd
  have hsp : ∀ A B : Set ℂ, Qs '' (pt '' (A ∪ B)) = Qs '' (pt '' A) ∪ Qs '' (pt '' B) := fun A B => by rw [image_union, image_union]
  refine Eq.trans ?_ (hsp _ _).symm
  congr 1
  have hc : ∀ {s₀ s₁ t₀ t₁ : ℝ}, Cell f g s₀ s₁ t₀ t₁ → pt '' (sc '' (pk ⁻¹' jordanIn (loop f g s₀ s₁ t₀ t₁))) = Qs '' (pt '' jordanIn (loop f g s₀ s₁ t₀ t₁)) := fun h => by
    conv_rhs => rw [← image_preimage_eq_of_subset (N29_5Fin.range_pk ▸ h.inside_Diam : jordanIn _ ⊆ range pk)]
    simp only [image_image, Qs_pk]
  ext x
  rw [mem_iUnion₂]
  constructor
  · rintro ⟨_, ⟨s₀, s₁, t₀, t₁, h, h1, rfl⟩, hx⟩
    rw [show (ch f g s₀ s₁ t₀ t₁).U = _ from hc h] at hx
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hx
    exact ⟨_, ⟨w, ⟨s₀, s₁, t₀, t₁, h, Icc_subset_Icc h.s0 h1, hw⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, ⟨s₀, s₁, t₀, t₁, h, h1, hw⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨s₀, s₁, t₀, t₁, h, (h1 ⟨h.slt.le, le_rfl⟩).2, rfl⟩, ?_⟩
    rw [show (ch f g s₀ s₁ t₀ t₁).U = _ from hc h]
    exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩

end

end IGBlueprint.Lib.N72_3Fin.Cfg
