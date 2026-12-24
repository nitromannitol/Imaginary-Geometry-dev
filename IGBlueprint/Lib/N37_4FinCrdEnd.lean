import IGBlueprint.Lib.N37_4FinCrdChd

/-!
# Node 37.4: `ChordStep`, the end

`room_closure`: between the opening and the closing the line of the second ray is in the closed lens. `chord_eq`: the chordal path of the field in
the lens is the path of the ray through the face. `chordStep`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Prop
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_6Fin Ray

variable {U V : Window} {a q B : Ray} {T s t σ σ₀ b s₀ s₁ t₀ t₁ : ℝ} {e : PlaneRay} {v u : ℝ × ℝ} {d : SlitFace} {p : Seed} {l : Lens} {θ φ : ℝ} {M : ℤ}
  {h : Fld U} {g : PlaneField}

/-- **Between the opening and the closing the line is in the closed lens.** -/
theorem room_closure (H : Two U a q) (hd : d.valid p U a) (hv : d.closes = some v) (hh : Hit U a q v σ) (hb : b < σ)
    (ho : ∀ u, d.opens = some u → ∃ σ' ≤ b, Hit U a q u σ') (w : Twin p θ φ h a q V e B g M) (hA : Apart p θ φ e.sequence B)
    (W : Moved p θ a U d v l e M T h g s₀ s₁ t₀ t₁) (hph : points d.C = l.physical)
    (hr : ∀ t ≤ σ, cexp ((sheets p φ B 0).pos t) = posAt U q t) :
    ∀ t ∈ Icc b σ, pt (pk ((sheets p φ B 0).pos t)) ∈ closure (tl l (tn M)).room := by
  have hc : Continuous fun t => pt (pk ((sheets p φ B 0).pos t)) := OnePoint.continuous_coe.comp (continuous_pk.comp w.line.cont)
  have h1 : {t | t ≤ σ ∧ posAt U q t ∈ points d.C} ⊆ (fun t => pt (pk ((sheets p φ B 0).pos t))) ⁻¹' closure (tl l (tn M)).room := by
    rintro t ⟨h2, h3⟩
    refine subset_closure ⟨_, lift_room w hA W.based (t := t) ?_, rfl⟩
    rw [hr t h2, tl_physical (exp_tn M), ← hph]; exact h3
  exact fun t ht => closure_minimal h1 (isClosed_closure.preimage hc) (H.dense_face hd hv hh hb ho ht)

/-- **The chordal path of the field in the lens is the path of the ray through the face.** -/
theorem chord_eq (H : Two U a q) (hd : d.valid p U a) (hv : d.closes = some v) (hh : Hit U a q v σ)
    (h1 : v.1 ≤ T) (m : Mate U a T (e.addIndex M))
    (w : Twin p θ φ h a q V e B g M) (hA : Apart p θ φ e.sequence B)
    (W : Moved p θ a U d v l e M T h g s₀ s₁ t₀ t₁) (hph : points d.C = l.physical)
    (hr : ∀ t ≤ σ, logPath U q t = (sheets p φ B 0).pos t + tn M) :
    (graphPath p.q (coneWord p ((φ - θ) * p.σ)) (l.field p φ (restrictField d.C h))).map (l.chartAt 0) =
      Ray.betweenCuts U q (entry U q d.C) σ := by
  set β : ℝ → ℂ := (sheets p φ B 0).pos with hβ
  have hline : ProperLine β := w.line
  have hr' : ∀ t ≤ σ, cexp (β t) = posAt U q t := fun t ht => by
    have h3 := N28_2Fin.low_alive hh.1 ht
    rw [← H.fine.walks.exp_logPath h3 (H.fine.ne_zero h3), hr t ht, Complex.exp_add, exp_tn, mul_one]
  -- a hit of a contact is a common point of the lines
  have key : ∀ {w' : ℝ × ℝ} {τ : ℝ}, Hit U a q w' τ → w'.1 ≤ T → τ ≤ σ → β τ = e.tipLog w'.1 := fun {w' τ} hw hT hτ => by
    have h3 := hw.2
    rw [hr τ hτ, m.pos _ hT, tipLog_turn] at h3
    exact add_right_cancel h3
  have hcell := W.pck.cell
  have hs1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨hcell.s0.trans_lt hcell.slt, W.pck.s1⟩
  have hvs : v.1 = lt s₁ := by rw [W.closes]
  obtain ⟨r₁, hr1, hrσ⟩ := N29_5Fin.exists_lt σ
  have hex : (tl l (tn M)).exit = pt (lineArc β r₁) := by
    rw [W.exit, lineArc_mid hs1, lineArc_mid hr1, hrσ, key hh h1 le_rfl, hvs]
  -- the path in the lens
  have hgr : graphPath p.q (coneWord p ((φ - θ) * p.σ)) (l.field p φ (restrictField d.C h)) =
      ((sheets p φ B 0).packedLine.between (tl l (tn M)).entry (tl l (tn M)).exit).map (InverseOn (tl l (tn M)).chart (closure half)) := by
    rw [W.field φ, ← w.graph _ W.based W.scaled]; rfl
  rw [hgr, hex]
  by_cases h0 : s₀ = 0
  · have ho : d.opens = none := W.opens.trans (ite_eq_left h0)
    have hen : (tl l (tn M)).entry = pt (lineArc β 0) := by rw [W.entry, h0, lineArc_zero, lineArc_zero]
    obtain ⟨c1, c2⟩ := head_curve H.fine hh.1 hr' hr1 hrσ
    rw [hen, between_fun hline le_rfl hr1.2.le hr1.1, H.entry_none hd ho hv hh, cut_none H.fine hh.1 (head_cont H.fine hh.1), ← c2]
    refine pull_curve W.tame (tn_re M) (exp_tn M) (arcF_cont hline le_rfl hr1.2.le hr1.1) (fun x hx => ?_) c1
    have hx1 := arc_par hr1.1 hx
    unfold arcF
    rcases hx1.1.eq_or_lt with h3 | h3
    · rw [← h3, ← hen]
      exact (W.tame.tl_valid (tn_re M)).2.2.2.1.mapsTo N17_2Chart.pt_zero_mem
    · have h4 : (0 : ℝ) + (r₁ - 0) * x ∈ Ioo (0 : ℝ) 1 := ⟨h3, hx1.2.trans_lt hr1.2⟩
      have h5 : lt (0 + (r₁ - 0) * x) ≤ σ := hrσ ▸ lt_strictMono.monotoneOn h4 hr1 hx1.2
      rw [lineArc_mid h4]
      exact room_closure H hd hv hh (b := lt (0 + (r₁ - 0) * x) - 1) (by linarith) (fun u hu => by simp [ho] at hu) w hA W hph hr' _ ⟨by linarith, h5⟩
  · have ho : d.opens = some (lt s₀, lt t₀) := W.opens.trans (ite_eq_right h0)
    have hs0 : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hcell.s0 (Ne.symm h0), hcell.slt.trans W.pck.s1⟩
    obtain ⟨σ₀, hlt, hh0⟩ := H.open_hit hd ho hv hh
    obtain ⟨r₀, hr0, hrσ0⟩ := N29_5Fin.exists_lt σ₀
    have h01 : r₀ < r₁ := (lt_strictMono.lt_iff_lt hr0 hr1).1 (by rw [hrσ, hrσ0]; exact hlt)
    have hT0 : lt s₀ ≤ T := (lt_strictMono hs0 hs1 hcell.slt).le.trans (hvs ▸ h1)
    have hen : (tl l (tn M)).entry = pt (lineArc β r₀) := by
      rw [W.entry, lineArc_mid hs0, lineArc_mid hr0, hrσ0, key hh0 hT0 hlt.le]
    obtain ⟨c1, c2⟩ := mid_curve H.fine hh.1 hr' hr0 hr1 h01 hrσ
    rw [hen, between_fun hline hr0.1.le hr1.2.le h01, H.entry_some hd ho hv hh hh0 hlt, cut_some H.fine hh.1 hlt.le, ← hrσ0, ← c2]
    refine pull_curve W.tame (tn_re M) (exp_tn M) (arcF_cont hline hr0.1.le hr1.2.le h01) (fun x hx => ?_) c1
    have hx1 := arc_par h01 hx
    have h4 : r₀ + (r₁ - r₀) * x ∈ Ioo (0 : ℝ) 1 := ⟨hr0.1.trans_le hx1.1, hx1.2.trans_lt hr1.2⟩
    unfold arcF
    rw [lineArc_mid h4]
    refine room_closure H hd hv hh hlt (fun u hu => ?_) w hA W hph hr' _
      ⟨hrσ0 ▸ lt_strictMono.monotoneOn hr0 h4 hx1.1, hrσ ▸ lt_strictMono.monotoneOn h4 hr1 hx1.2⟩
    obtain rfl := Option.some.inj (ho.symm.trans hu)
    exact ⟨σ₀, le_rfl, hh0⟩

/-- **`ChordStep`.** -/
theorem chordStep : ChordStep := by
  intro p U Ω _ d m P hd
  have h3 := ae_windows d m P hd (Q := fun a b _ => Apart p (d.θ 0) (d.θ 1) a b)
    fun P' h' γ' hg' => ae_apart hd.1 hd.2.1.2 ⟨by linarith [hd.2.2.2.2.1], by linarith [hd.2.2.2.1, hd.2.2.2.2.2.1]⟩ P' h' γ' hg'
  filter_upwards [ae_pairs d m P hd, ae_two d m P hd, h3] with x a1 H a3 D hD hi he v l hv hs
  have H := H.1
  have hx := (a1.1 0).1
  have hy := (a1.1 1).1
  have hpv := (hD.2.2.1 v hv).1
  obtain ⟨σ, hh⟩ := H.closing hD hi he hv
  have hT : max v.1 v.2 ∈ Alive U (d.first x) := Two.live_max hpv.1 hpv.2.1
  obtain ⟨K, hKU, hK, h4⟩ := past_log p hx H.r.fine hT
  obtain ⟨K', hKU', hK', h4'⟩ := past_log p hy H.fine hh.1
  obtain ⟨a, b, hab, hb, hKa⟩ := exists_window hx.ex ((hK.union hi.1).union hK') (union_subset (union_subset hKU hi.2) hKU')
  obtain ⟨e, B, g, M, w, hA⟩ := a3 a b hab hb
  have hV : ∀ u ≤ max v.1 v.2, cexp (logPath U (d.first x) u) ∈ points (cw a) := fun u hu => hKa (Or.inl (Or.inl (h4 u hu)))
  obtain ⟨s₀, s₁, t₀, t₁, W⟩ := turned H.r hD hv hs hi w hT (le_max_left _ _) (le_max_right _ _) hV
    fun z hz => hKa (Or.inl (Or.inr (subset_closure hz)))
  rw [chord_eq H hD hv hh (le_max_left _ _) (mate_of_twin w hT hV) w hA W (physical_eq W.tame.ok hD hs hi)
    (reads w hh.1 fun u hu => hKa (Or.inr (h4' u hu)))]
  exact H.resp_ends hD hv hh

end IGBlueprint.Lib.N37_4Fin
