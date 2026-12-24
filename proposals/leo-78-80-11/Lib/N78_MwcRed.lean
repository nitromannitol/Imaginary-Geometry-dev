import IGBlueprint.Lib.N78_MwcLft
import IGBlueprint.Lib.N78_FlfFinCor

/-!
# Node 78.1, `CoverStep`: the reading of the crossing pair in the log plane

One logarithm `Λ` of the strip reading serves the closed strip (continuity, banks of the stub) and the open strip (sides). A lift of a path is sent by `Λ` to
one turn of the line of the path (`read_line`), and the sides of the lift to the sides of that turn (`held_sides`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwc
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_CrossPath IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N78_FlfFin (Fine)

variable {I : AnnularCut}

/-- What is used of the logarithm of the strip reading. -/
structure Lg (I : AnnularCut) (Λ : ℂ → ℂ) : Prop where
  cont : ContinuousOn Λ (Fine I)
  exp : ∀ w ∈ Fine I, Complex.exp (Λ w) = value (I.logPoint w)
  turn : ∀ w ∈ Fine I, ∀ n : ℤ, Λ (deck n w) = deck n (Λ w)
  diff : DifferentiableOn ℂ Λ I.openStrip
  inj : InjOn Λ I.openStrip

theorem Lg.read {Λ : ℂ → ℂ} (h : Lg I Λ) (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) : Complex.exp (Λ w) = N79_1PosSta.E I w := by
  rw [h.exp w (N78_FlfFin.open_fine hI hw), ← (I.logPoint_read hI).1 w hw]; rfl

theorem exists_lg (hI : I.marked) : ∃ Λ, Lg I Λ := by
  obtain ⟨Λ, c, e, t⟩ := N78_FlfFin.exists_log hI
  obtain ⟨Λ', d, e', -, i⟩ := N78_OlfFin.exists_logMap hI
  have sub := N78_FlfFin.open_fine hI
  have conv : Convex ℝ I.openStrip := (convex_Ioo 0 I.modulus).linear_preimage Complex.reLm
  have hm : 0 < I.modulus := hI.2.2.2.1
  set w₀ : ℂ := ((I.modulus / 2 : ℝ) : ℂ) with hw₀
  have h0 : w₀ ∈ I.openStrip := by
    show w₀.re ∈ Ioo 0 I.modulus
    rw [hw₀, Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
  have key : ∀ w ∈ I.openStrip, ∃ n : ℤ, Λ w₀ = deck n (Λ' w₀) ∧ Λ w = deck n (Λ' w) := by
    intro w hw
    have hl : ∀ r ∈ Icc (0:ℝ) 1, AffineMap.lineMap w₀ w r ∈ I.openStrip := fun r hr => conv.lineMap_mem h0 hw hr
    have hc : ContinuousOn (fun r : ℝ => AffineMap.lineMap (k := ℝ) w₀ w r) (Icc 0 1) := AffineMap.lineMap_continuous.continuousOn
    obtain ⟨n, hn⟩ := N78_FlfFin.turns_const (S := Icc (0:ℝ) 1) isPreconnected_Icc (x := fun r => Λ (AffineMap.lineMap w₀ w r))
      (y := fun r => Λ' (AffineMap.lineMap w₀ w r)) (c.comp hc fun r hr => sub (hl r hr)) (d.continuousOn.comp hc fun r hr => hl r hr) fun r hr => by
        rw [e _ (sub (hl r hr)), e' _ (hl r hr), ← (I.logPoint_read hI).1 _ (hl r hr)]; rfl
    exact ⟨n, by simpa using hn 0 ⟨le_rfl, zero_le_one⟩, by simpa using hn 1 ⟨zero_le_one, le_rfl⟩⟩
  obtain ⟨n, hn, -⟩ := key w₀ h0
  have all : ∀ w ∈ I.openStrip, Λ w = deck n (Λ' w) := fun w hw => by
    obtain ⟨m, h1, h2⟩ := key w hw
    rw [N78_FlfFin.deck_inj_int (h1.symm.trans hn)] at h2; exact h2
  refine ⟨Λ, c, e, t, DifferentiableOn.congr (f := fun w => deck n (Λ' w)) (by unfold deck; exact d.add_const _) all, fun w hw z hz h => i hw hz ?_⟩
  rw [all w hw, all z hz] at h
  exact N78_FlfFin.deck_inj n h

variable {X : Curve} {s : Bool} {t₁ t₂ : ℝ} {β : ℝ → ℂ} {f : ℝ → ℂ} {σ : ℝ → ℝ} {Λ : ℂ → ℂ}

/-- The path is read by the line `f` at the time `σ`. -/
structure Tm (X : Curve) (f : ℝ → ℂ) (σ : ℝ → ℝ) : Prop where
  cont : ContinuousOn σ (Ioo 0 1)
  mono : StrictMonoOn σ (Ioo 0 1)
  run : ∀ τ ∈ Ioo (0:ℝ) 1, X.run τ = pt (Complex.exp (f (σ τ)))

/-- The place on the whole path of a time of the piece. -/
def plc (t₁ t₂ u : ℝ) : ℝ := t₁ + (t₂ - t₁) * u

/-- The times of the piece at which the path is not at the origin: all, or all but the first one. -/
def dom (t₁ t₂ : ℝ) : Set ℝ := {u | u ∈ Ico (0:ℝ) 1 ∧ 0 < plc t₁ t₂ u}

theorem plc_mem (h12 : t₁ < t₂) (h1 : t₂ ≤ 1) {u : ℝ} (hu : u ∈ dom t₁ t₂) : plc t₁ t₂ u ∈ Ioo (0:ℝ) 1 := by
  have h2 : 0 < t₂ - t₁ := sub_pos.2 h12
  refine ⟨hu.2, ?_⟩
  unfold plc; nlinarith [mul_lt_mul_of_pos_left hu.1.2 h2]

theorem dom_of (h0 : 0 ≤ t₁) (h12 : t₁ < t₂) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : u ∈ dom t₁ t₂ := by
  have h2 : 0 < t₂ - t₁ := sub_pos.2 h12
  refine ⟨Ioo_subset_Ico_self hu, ?_⟩
  unfold plc; nlinarith [mul_pos h2 hu.1]

theorem dom_all (h0 : 0 < t₁) (h12 : t₁ < t₂) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) : u ∈ dom t₁ t₂ := by
  have h2 : 0 < t₂ - t₁ := sub_pos.2 h12
  refine ⟨hu, ?_⟩
  unfold plc; nlinarith [mul_nonneg h2.le hu.1]

theorem plc_mono (h12 : t₁ < t₂) : StrictMono (plc t₁ t₂) := fun a b h => by
  have h2 : 0 < t₂ - t₁ := sub_pos.2 h12
  unfold plc; nlinarith

theorem dom_conn (h12 : t₁ < t₂) : IsPreconnected (dom t₁ t₂) := by
  refine OrdConnected.isPreconnected ⟨fun a ha b hb z hz => ⟨⟨ha.1.1.trans hz.1, hz.2.trans_lt hb.1.2⟩, ha.2.trans_le ((plc_mono h12).monotone hz.1)⟩⟩

/-- The time on the line of a time of the piece is increasing. -/
theorem Tm.up (T : Tm X f σ) (h12 : t₁ < t₂) (h1 : t₂ ≤ 1) : StrictMonoOn (fun u => σ (plc t₁ t₂ u)) (dom t₁ t₂) := fun _ ha _ hb hab =>
  T.mono (plc_mem h12 h1 ha) (plc_mem h12 h1 hb) (plc_mono h12 hab)

theorem Tm.con (T : Tm X f σ) (h12 : t₁ < t₂) (h1 : t₂ ≤ 1) : ContinuousOn (fun u => σ (plc t₁ t₂ u)) (dom t₁ t₂) :=
  T.cont.comp (by unfold plc; fun_prop) fun _ hu => plc_mem h12 h1 hu

/-- **A lift is read on one turn of the line.** -/
theorem read_line (hΛ : Lg I Λ) (hf : Continuous f) (T : Tm X f σ) (l : Lifted I s X t₁ t₂ β) (h12 : t₁ < t₂) :
    ∃ n : ℤ, ∀ u ∈ dom t₁ t₂, β u ∈ Fine I ∧ Λ (β u) = deck n (f (σ (plc t₁ t₂ u))) := by
  obtain ⟨h1, n, h2⟩ := N78_FlfFin.along hΛ.cont hΛ.exp (dom_conn h12) (l.cont.mono fun _ h => Ico_subset_Icc_self h.1)
    (hf.comp_continuousOn (T.con h12 l.times.2.2)) (fun u hu => l.closed u (Ico_subset_Icc_self hu.1)) fun u hu => by
      rw [l.reads u (Ico_subset_Icc_self hu.1)]; exact T.run _ (plc_mem h12 l.times.2.2 hu)
  exact ⟨n, fun u hu => ⟨h1 u hu, h2 u hu⟩⟩

/-- **The sides of the held lift are read on the sides of its turn.** -/
theorem held_sides (hI : I.marked) (hsm : I.stubMark) (hΛ : Lg I Λ) {a : Passage} (hc : Cuts a.pos) (hl : a.lifts X) (T : Tm X a.pos σ)
    (l : Lifted I s X t₁ t₂ β) (h12 : t₁ < t₂) (hT : ∀ r ∈ Ioo (0:ℝ) 1, X.run r ∈ I.region → r ∈ Ioo t₁ t₂)
    (free : ∀ v w : ℝ, t₁ ≤ v → v < w → w ≤ t₂ → ∃ r ∈ Ioo v w, X.run r ∉ I.stub.trace) {n : ℤ}
    (hn : ∀ u ∈ dom t₁ t₂, β u ∈ Fine I ∧ Λ (β u) = deck n (a.pos (σ (plc t₁ t₂ u)))) :
    ∀ w ∈ I.openStrip, (w ∈ upSet (N77_4.extPath β) → Λ w ∈ upSet (deck n ∘ a.pos)) ∧
      (w ∈ downSet (N77_4.extPath β) → Λ w ∈ downSet (deck n ∘ a.pos)) := by
  have hm := hI.2.2.2.1
  obtain ⟨-, o, -, cl⟩ := N78_OlfFin.clock_of hc hl
  have sub := N78_FlfFin.open_fine hI
  have edge : ∀ z : ℂ, z.re = 0 → I.logPoint z ∉ I.region := fun z hz h => h.2 (N78_OlfFin.trace_fill I (N78_OlfFin.edge_trace hsm hz))
  have fr : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → ∃ u ∈ Ioo p q, β u ∈ I.openStrip := fun p q h1 h2 h3 => N78_OlfFin.free_of hsm l h12 free h1 h2 h3
  obtain ⟨m, R⟩ := N78_OlfFin.read_of_lifted hI hΛ.diff (fun w hw => hΛ.read hI hw) (fun w hw => hΛ.turn w (sub hw) 1) hΛ.inj edge hc.line cl l h12
    (fun y hy => hT _ (cl.mem y) (by rw [cl.run]; exact hy)) fr
  have e : m = n := by
    obtain ⟨u₀, hu₀, hS⟩ := fr 0 1 le_rfl zero_lt_one le_rfl
    have hev : ∀ᶠ u in 𝓝 u₀, u ∈ Ioo (0:ℝ) 1 ∧ β u ∈ I.openStrip :=
      (show ∀ᶠ r in 𝓝 u₀, r ∈ Ioo (0:ℝ) 1 from isOpen_Ioo.mem_nhds hu₀).and
        (((l.cont u₀ (Ioo_subset_Icc_self hu₀)).continuousAt (Icc_mem_nhds hu₀.1 hu₀.2)).eventually ((N78_Member.isOpen_openStrip I).mem_nhds hS))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hin : ∀ u ∈ Icc u₀ (u₀ + ε / 2), u ∈ Ioo (0:ℝ) 1 ∧ β u ∈ I.openStrip := fun u hu => hb u (by
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hlt : u₀ < u₀ + ε / 2 := by linarith
    have m1 := hin u₀ ⟨le_rfl, hlt.le⟩
    have m2 := hin _ ⟨hlt.le, le_rfl⟩
    have up := T.up h12 l.times.2.2 (dom_of l.times.1 h12 m1.1) (dom_of l.times.1 h12 m2.1) hlt
    obtain ⟨t, ht, ho⟩ := hc.thin _ _ up
    obtain ⟨u, hu, eu⟩ := intermediate_value_Icc hlt.le ((T.con h12 l.times.2.2).mono fun v hv => dom_of l.times.1 h12 (hin v hv).1) (Ioo_subset_Icc_self ht)
    have hu' := hin u hu
    have h1 := R.on (β u) hu'.2 (N77_4.mem_range_extPath.2 (Or.inr (Or.inl ⟨u, Ioo_subset_Icc_self hu'.1, rfl⟩)))
    rw [(hn u (dom_of l.times.1 h12 hu'.1)).2] at h1
    have eu : σ (plc t₁ t₂ u) = t := eu
    obtain ⟨r, hr⟩ := h1
    rw [eu] at hr
    by_contra hne
    refine ho (m - n) (sub_ne_zero.2 hne) ⟨r, ?_⟩
    have h2 := congrArg (deck (-n)) hr
    simp only [Function.comp_apply, N78_FlfFin.deck_deck] at h2
    rw [neg_add_cancel, N78_FlfFin.deck_zero] at h2
    rw [← h2, Function.comp_apply]; congr 1; ring
  subst e
  refine fun w hw => ⟨fun h => (R.side w hw (N78_OlfFin.not_range_up (R.cross.properLine hm) h)).1 h, fun h => R.down hw h hm⟩

end IGBlueprint.Lib.N78_Mwc
