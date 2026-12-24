import IGBlueprint.Lib.N11_4ShgOvr

/-! # Node 11.4, the rule of a walk: the paths of the rule meet the path before the gate only at the gate

`hist_inv`: whatever strokes the walk makes, a path of the rule starts at the first gate and meets `u.2.join u.1` only there. Strokes: `Cut.meet`; ways along the
flank: they start outside the window of the first end, or behind the first gate. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Ref Env see Over Rule)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd Under)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)
open IGBlueprint.Lib.N12_2Fin (tip)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {n : ℕ} {B Dm : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {f : View × Sph → Sph}
  {y y' : Env} {Y : Curve} {u : Curve × Curve} {K : Ref → Curve}

theorem start_join {c m : Curve} (h : c.finish = m.start) : (c.join m).start = c.start := by
  obtain ⟨F, cF, e1, -, -, e4⟩ := join_seg h
  rw [e1, (seg_ends cF I0 I1).1]
  have := e4 0 I0
  rwa [zero_div] at this

theorem finish_join {c m : Curve} (h : c.finish = m.start) : (c.join m).finish = m.finish := by
  obtain ⟨F, cF, e1, -, e3, -⟩ := join_seg h
  rw [e1, (seg_ends cF I0 I1).2, ← e3, (seg_ends cF ⟨by norm_num, by norm_num⟩ I1).2]

/-- The path before the gate lies before the end of the path. -/
theorem before_end {c m : Curve} (hc : c.Simple) (h : c.finish = m.start) (hd : ∀ p ∈ c.trace, p ∈ m.trace → p = m.start) :
    c.trace ⊆ ((c.join m).through {m.finish}).trace := by
  have hf := finish_join h
  obtain ⟨F, cF, e1, -, -, e4⟩ := join_seg h
  obtain ⟨x, hx, -, h2, h3⟩ := seg_through cF I0 I1 (isClosed_singleton (x := m.finish))
  rw [sub_zero, one_mul, zero_add] at h2 h3
  rw [e1, h3]
  rintro p ⟨s, hs, rfl⟩
  rw [seg_mem cF I0 hx hx.1]
  refine ⟨s / 2, ⟨by linarith [hs.1], not_lt.1 fun hlt => ?_⟩, e4 s hs⟩
  have hx1 : x < 1 := by linarith [hs.2]
  have hI : 2 * x ∈ I := ⟨by linarith [hx.1], by linarith [hs.2]⟩
  have h5 : c.run (2 * x) = m.finish := by
    rw [← e4 _ hI, mul_div_cancel_left₀ x two_ne_zero]; exact h2 hx1
  have h6 : c.run (2 * x) = c.run 1 := (hd _ (mem_image_of_mem _ hI) (h5 ▸ mem_image_of_mem _ I1)).trans h.symm
  linarith [hc hI I1 h6, hs.2]

/-- The way along the flank from a point outside the windows does not come back to the path before the gate. -/
theorem leg_off (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hK : RecOK Φ G K) (hy : y ∈ envS Φ G w φ) {r₀ q : ℝ} (h0 : 0 ≤ r₀)
    (hn : fp (sd Φ) (φ y.1) r₀ ∉ wnd Φ Φ.a) (hq : r₀ ≤ q) : fp (sd Φ) (φ y.1) q ∉ (y.2.2.join y.2.1).trace := by
  intro hp
  have H := head T X hK hy
  have gy : y.1 ∈ goodV Φ G := hy.1
  obtain ⟨g, P⟩ := par_at X gy
  have h0q := h0.trans hq
  by_cases hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u
  · refine leave gy.2.1 hb (g r₀) (P.mem h0) (g q) (P.mem h0q) (P.mono.monotoneOn h0 h0q hq) ?_ ?_
    · rw [(P.at_ r₀ h0).2]; exact hn
    · rw [(P.at_ q h0q).2]; exact H.near hp
  · obtain ⟨-, r, k0, -, -, e⟩ := head_free T X hK hy hb
    have L := lane_of gy.1.1 (X.bed _ gy).1.bed
    have k3 := (leg_facts (sd Φ) L.chart.2 0 r).2.2 k0
    have k1 : r < r₀ := not_le.1 fun h => hn (H.near (by rw [e, k3]; exact ⟨r₀, ⟨h0, h⟩, rfl⟩))
    rw [e, k3] at hp
    obtain ⟨q', hq', e'⟩ := hp
    have k4 : g q' = g q := (flk gy.2.1).inj (P.mem hq'.1) (P.mem h0q) (by rw [(P.at_ q' hq'.1).2, (P.at_ q h0q).2, e'])
    have k5 := P.mono.injOn hq'.1 h0q k4
    linarith [hq'.2]

theorem hist_inv (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hK : RecOK Φ G K) (hy : y ∈ envS Φ G w φ) {r : Rule Ref}
    (box : N11_4Sde.Boxed Φ.i Φ.a Φ.u → r.ini (see y) = Curve.const y.2.1.finish)
    (free : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u → ∀ r₀, 0 ≤ r₀ → fp (sd Φ) (φ y.1) r₀ ∈ Φ.W Φ.a →
      (∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) (φ y.1) q ∉ Φ.W Φ.a) → ∃ r₁, Stop Φ (w y.1) (φ y.1) r₀ r₁ ∧ r.ini (see y) = leg (sd Φ) (φ y.1) r₀ r₁)
    (gate : ∀ m σ, σ.finish ∈ Φ.V Φ.b → r.nx ((see y, m), σ) = m.join σ)
    (foot : ∀ m σ, σ.finish ∈ wal Φ (resY Φ.i y.1) → σ.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b → ∃ r₀ r₁, 0 ≤ r₀ ∧
      fp (sd Φ) (φ y.1) r₀ = σ.finish ∧ Stop Φ (w y.1) (φ y.1) r₀ r₁ ∧ r.nx ((see y, m), σ) = (m.join σ).join (leg (sd Φ) (φ y.1) r₀ r₁)) :
    ∀ n m, Hist Φ r y n m → m.start = y.2.1.finish ∧ ∀ p ∈ (y.2.2.join y.2.1).trace, p ∈ m.trace → p = m.start := by
  have H := head T X hK hy
  have gy : y.1 ∈ goodV Φ G := hy.1
  have L := lane_of gy.1.1 (X.bed _ gy).1.bed
  have LF := leg_facts (sd Φ) L.chart.2
  intro n m h
  induction h with
  | zero =>
    by_cases hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u
    · rw [box hb]
      have ht : (Curve.const y.2.1.finish).trace = {y.2.1.finish} := DefectA06.trace_const _
      have hs : (Curve.const y.2.1.finish).start = y.2.1.finish := by
        have : (Curve.const y.2.1.finish).start ∈ (Curve.const y.2.1.finish).trace := mem_image_of_mem _ I0
        rwa [ht] at this
      exact ⟨hs, fun p _ hp => by rw [ht] at hp; exact hp.trans hs.symm⟩
    · obtain ⟨-, r₀, k0, k1, k2, e⟩ := head_free T X hK hy hb
      obtain ⟨r₁, S, e1⟩ := free hb r₀ k0 k1 k2
      rw [e1, (LF r₀ r₁).1]
      have ef : fp (sd Φ) (φ y.1) r₀ = y.2.1.finish := by rw [← (LF 0 r₀).2.1, ← e]; exact H.fin
      refine ⟨ef, fun p h1 h2 => ?_⟩
      rw [e, (LF 0 r₀).2.2 k0] at h1
      rw [(LF r₀ r₁).2.2 S.le] at h2
      obtain ⟨q, hq, rfl⟩ := h1
      obtain ⟨q', hq', e'⟩ := h2
      obtain ⟨g, P⟩ := par_at X gy
      have k3 : 0 ≤ q' := k0.trans hq'.1
      have k4 : g q' = g q := (flk gy.2.1).inj (P.mem k3) (P.mem hq.1) (by rw [(P.at_ q' k3).2, (P.at_ q hq.1).2, e'])
      have k5 := P.mono.injOn k3 hq.1 k4
      rw [show q = r₀ by linarith [hq.2, hq'.1]]
  | succ n m σ hm hV hk C ih =>
    obtain ⟨i1, i2⟩ := ih
    have hs := C.start.symm
    have hc : (y.2.2.join y.2.1).finish = m.start := H.fin.trans i1.symm
    have j1 : ∀ p ∈ (y.2.2.join y.2.1).trace, p ∈ (m.join σ).trace → p = m.start := fun p h1 h2 => by
      rw [N7_3Fin.trace_join hs] at h2
      rcases h2 with h2 | h2
      · exact i2 p h1 h2
      · have h3 : p = σ.start := C.meet ⟨h2, before_end H.simple hc i2 h1⟩
        exact i2 p h1 (by rw [h3, C.start]; exact mem_image_of_mem _ I1)
    by_cases hf : σ.finish ∈ Φ.V Φ.b
    · rw [gate m σ hf, start_join hs]; exact ⟨i1, j1⟩
    · obtain ⟨hw, -, ho, -⟩ := C.stop.resolve_left fun h => hf h.2.1
      obtain ⟨r₀, r₁, k0, k1, S, e⟩ := foot m σ hw ho
      have hl : (m.join σ).finish = (leg (sd Φ) (φ y.1) r₀ r₁).start := by rw [finish_join hs, (LF r₀ r₁).1, k1]
      rw [e, start_join hl, start_join hs]
      refine ⟨i1, fun p h1 h2 => ?_⟩
      rw [N7_3Fin.trace_join hl] at h2
      rcases h2 with h2 | h2
      · exact j1 p h1 h2
      · rw [(LF r₀ r₁).2.2 S.le] at h2
        obtain ⟨q, hq, rfl⟩ := h2
        exact absurd h1 (leg_off T X hK hy k0 (by rw [k1]; exact fun h => ho (Or.inl h)) hq.1)

/-- The path of a walk is `Good`. -/
theorem good_of (H : Head Φ Y u) {m : Curve} (h1 : m.start = u.1.finish) (h2 : ∀ p ∈ (u.2.join u.1).trace, p ∈ m.trace → p = m.start) : Good u m := by
  refine ⟨h1, fun hs => ?_⟩
  have hc : (u.2.join u.1).finish = m.start := H.fin.trans h1.symm
  rcases (join_cases h1.symm hs).2 with h | h
  · exact N7_3Fin.simple_join hc H.simple h h2
  · unfold way
    have e : m.start = m.finish := by
      have h3 : m.start ∈ m.trace := mem_image_of_mem _ I0
      rw [h, show (Curve.const m.finish).trace = {m.finish} from DefectA06.trace_const _] at h3
      rw [← h] at h3; exact h3
    rw [h, ← e, ← hc, N8_4Fin.join_const]; exact H.simple

end IGBlueprint.Lib.N11_4Shg
