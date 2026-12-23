import IGBlueprint.Lib.N30_4FinCodRay

/-!
# Node 30.4, `CodeRead`: the state before contact, on codes

A code is the list of labels and cuts of the requests with the stages of the rays. `precontact_iff`: the condition
`precontact` on the code. `front_eq`: the front at a live time is read from any stage which lasts until this time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N30_4FinCod
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_4Fin

variable {n m : ℕ} {p : Seed} {U V : Window} {z : ℂ} {g : Ray}

/-- Two stages of a ray agree as long as both last. -/
theorem levels_eq (h : Rg p V g) {a b : ℕ} {s : ℝ} (ha : s ≤ Ray.endTime V g a) (hb : s ≤ Ray.endTime V g b) :
    (g a).η s = (g b).η s := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hab)).symm
  have h1 := consistent_read h.ex h.cons h.adm hab
  have h2 : (g a).exitTime (exhauster V a) = (g b).exitTime (exhauster V a) := by
    conv_lhs => rw [← h1]
    exact (h.adm b).exitTime_restrict (h.ex.1 a).1.1 (exhausts_mono h.ex hab)
  have h3 : s ≤ (g b).exitTime (exhauster V a) := h2 ▸ ha
  conv_lhs => rw [← h1]
  show (g b).η (min _ s) = _
  rw [min_eq_right h3]

theorem clock_eq (h : Rg p V g) {a : ℕ} {s t : ℝ} (hst : s ≤ t) (ht : Ray.live V g t) (ha : s ≤ Ray.endTime V g a) :
    (Ray.atClock V g t).η s = (g a).η s := by
  show (g _).η (min t s) = _
  rw [min_eq_right hst]
  exact levels_eq h (hst.trans (Rg.clock_le ht)) ha

/-- The front at a live time, from a stage which lasts until this time. -/
theorem front_eq (h : Rg p (around U z) g) {a : ℕ} {t : ℝ} (ha : t ≤ Ray.endTime (around U z) g a) :
    Ray.front U z g t = ((g a).prefixTo t).map (translate z) :=
  congrArg (fun c : Curve => c.map (translate z))
    (N29_6Fin.prefixTo_congr (fun _ hu => clock_eq h hu ⟨a, ha⟩ (hu.trans ha)) le_rfl)

/-- The points of the front at a live time. -/
theorem mem_front (h : Rg p (around U z) g) {t : ℝ} (ht : Ray.live (around U z) g t) {w : ℂ} :
    w ∈ (Ray.front U z g t).finiteTrace ↔
      w = z ∨ ∃ u ≤ t, ∃ b, t ≤ Ray.endTime (around U z) g b ∧ w = (g b).η u + z := by
  rw [N30_2Cpl.front_finiteTrace (h.adm _).continuous_η (h.adm _).tendsto]
  constructor
  · rintro ⟨y, rfl | ⟨u, hu, rfl⟩, rfl⟩
    · exact Or.inl (zero_add z)
    · exact Or.inr ⟨u, hu, _, Rg.clock_le ht, rfl⟩
  · rintro (rfl | ⟨u, hu, b, hb, rfl⟩)
    · exact ⟨0, mem_insert _ _, zero_add _⟩
    · refine ⟨_, Or.inr ⟨u, hu, rfl⟩, ?_⟩
      show (g _).η u + z = _
      rw [levels_eq h (hu.trans (Rg.clock_le ht)) (hu.trans hb)]

/-! ### Codes -/

/-- Labels, kinds and times of the cuts, and the stages of the rays. -/
abbrev Cd (n m : ℕ) := (Fin m → Fin n × ℕ × ℝ) × (Fin n → ℕ → C(ℝ, ℂ))

/-- The kind of a cut. -/
def kind (c : RayCut) : ℕ := if c = .seed then 0 else if c = .full then 2 else 1

variable (U) (z : Fin n → ℂ)

/-- The stage `a` of the ray `i` lasts until `t`. -/
def ok (w : Cd n m) (i : Fin n) (a : ℕ) (t : ℝ) : Prop :=
  ∀ s : ℚ, (s : ℝ) < t → w.2 i a s ∈ points (exhauster (around U (z i)) a)

/-- `advancing` on codes. -/
def adv (w : Cd n m) (i : Fin n) (t : ℝ) : Prop :=
  ∀ j, (w.1 j).1 = i → (w.1 j).2.1 = 0 ∨ ((w.1 j).2.1 = 1 ∧ (w.1 j).2.2 ≤ t)

/-- At the time `y.1 ≤ q` the ray `i` is at a point seen by another ray, at its time `y.2` or at its seed. -/
def hit (w : Cd n m) (i : Fin n) (q : ℝ) (y : ℝ × ℝ) : Prop :=
  y.1 ≤ q ∧ adv w i y.1 ∧ ∃ a, ok U z w i a y.1 ∧ ∃ j l, (w.1 j).1 = l ∧ l ≠ i ∧
    (w.2 i a y.1 + z i = z l ∨ ((w.1 j).2.1 = 1 ∧ y.2 ≤ (w.1 j).2.2 ∧
      ∃ b, ok U z w l b (w.1 j).2.2 ∧ w.2 i a y.1 + z i = w.2 l b y.2 + z l))

variable {U z} {Ω : Type} {d : Survey n} {r : SurveyRun d m Ω} {x : Ω}

/-- The code of a sample. -/
def cd (r : SurveyRun d m Ω) (x : Ω) : Cd n m :=
  (fun j => ((r.s x j).label, kind (r.s x j).atCut, N30_2Meas.tcv (r.s x j).atCut), fun i a => cη (r.γ x i a))

theorem ok_iff [MeasurableSpace Ω] (H : Reg r x) (i : Fin n) (a : ℕ) (t : ℝ) :
    ok d.b.U d.z (cd r x) i a t ↔ t ≤ Ray.endTime (around d.b.U (d.z i)) (r.γ x i) a := by
  have hA := (H.rg i).adm a
  have e : ∀ s : ℝ, (cd r x).2 i a s = (r.γ x i a).η s := cη_apply hA.good
  unfold ok
  simp only [e]
  constructor
  · intro h
    by_contra hh
    obtain ⟨s, h1, h2⟩ := exists_rat_btwn (not_le.1 hh)
    exact (hA.exit_le_iff s).1 h1.le (h s h2)
  · intro h s hs
    by_contra hh
    exact absurd ((hA.exit_le_iff s).2 hh) (not_le.2 (hs.trans_le h))

theorem live_iff [MeasurableSpace Ω] (H : Reg r x) (i : Fin n) (t : ℝ) :
    Ray.live (around d.b.U (d.z i)) (r.γ x i) t ↔ ∃ a, ok d.b.U d.z (cd r x) i a t :=
  exists_congr fun a => (ok_iff H i a t).symm

theorem adv_iff (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) (t : ℝ) : r.advancing x i t ↔ adv (cd r x) i t := by
  refine forall_congr' fun j => imp_congr Iff.rfl ?_
  show _ ↔ kind (r.s x j).atCut = 0 ∨ (kind (r.s x j).atCut = 1 ∧ N30_2Meas.tcv (r.s x j).atCut ≤ t)
  cases (r.s x j).atCut <;> simp [kind, N30_2Meas.tcv]

/-- What a request has seen, on codes. -/
theorem seen_iff [MeasurableSpace Ω] (H : Reg r x) (j : Fin m) (w : ℂ) :
    w ∈ (r.s x j).seen d.b.U d.z (r.γ x) ↔ w = d.z (r.s x j).label ∨ (kind (r.s x j).atCut = 1 ∧
      ∃ u ≤ N30_2Meas.tcv (r.s x j).atCut, ∃ b, ok d.b.U d.z (cd r x) (r.s x j).label b (N30_2Meas.tcv (r.s x j).atCut) ∧
        w = (cd r x).2 (r.s x j).label b u + d.z (r.s x j).label) := by
  have hf := H.fits j
  have hn := H.full j
  simp only [ok_iff H]
  have e : ∀ b (u : ℝ), (cd r x).2 (r.s x j).label b u = (r.γ x (r.s x j).label b).η u := fun b =>
    cη_apply ((H.rg _).adm b).good
  simp only [e]
  unfold Request.seen
  generalize hc : (r.s x j).atCut = c at hf hn
  cases c with
  | seed => simp [RayCut.pointsSeen, kind]
  | full => exact absurd rfl hn
  | cut t =>
    refine (mem_front (H.rg _) hf).trans ?_
    simp [kind, N30_2Meas.tcv]

/-- **The state before contact, on codes.** -/
theorem precontact_iff [MeasurableSpace Ω] (H : Reg r x) (i : Fin n) (q : ℝ) :
    r.precontact x i q ↔ (∃ a, ok d.b.U d.z (cd r x) i a q) ∧ adv (cd r x) i q ∧
      ¬∃ y, hit d.b.U d.z (cd r x) i q y := by
  unfold SurveyRun.precontact
  rw [live_iff H, adv_iff]
  refine and_congr_right fun hl => and_congr_right fun ha => ?_
  have hl' := (live_iff H i q).2 hl
  have e : ∀ b (u : ℝ), (cd r x).2 i b u = (r.γ x i b).η u := fun b => cη_apply ((H.rg _).adm b).good
  have hpos : ∀ v ≤ q, ∀ a, ok d.b.U d.z (cd r x) i a v → r.position x i v = (cd r x).2 i a v + d.z i :=
    fun v hv a h => by
      rw [e]
      exact congrArg (· + d.z i) (clock_eq (H.rg i) le_rfl (hl'.imp fun _ => hv.trans) ((ok_iff H i a v).1 h))
  constructor
  · rintro h ⟨⟨v, u⟩, hv, h1, a, h2, j, l, rfl, h4, h5⟩
    refine h v hv ((adv_iff r x i v).2 h1) (mem_iUnion₂.2 ⟨j, h4, (seen_iff H j _).2 ?_⟩)
    rw [hpos v hv a h2]
    exact h5.imp id fun h6 => ⟨h6.1, u, h6.2.1, h6.2.2⟩
  · intro h v hv h1 h2
    obtain ⟨j, h3, h4⟩ := mem_iUnion₂.1 h2
    obtain ⟨a, h5⟩ := (live_iff H i v).1 (hl'.imp fun _ => hv.trans)
    rw [hpos v hv a h5] at h4
    rcases (seen_iff H j _).1 h4 with h6 | ⟨h6, u, h7, h8⟩
    · exact h ⟨(v, 0), hv, (adv_iff r x i v).1 h1, a, h5, j, _, rfl, h3, Or.inl h6⟩
    · exact h ⟨(v, u), hv, (adv_iff r x i v).1 h1, a, h5, j, _, rfl, h3, Or.inr ⟨h6, h7, h8⟩⟩

end IGBlueprint.Lib.N30_4FinCod
