import IGBlueprint.Lib.N30_5FinDefs
import IGBlueprint.Lib.N30_4FinCod

/-!
# Node 30.5, `CodeFull`: the state before contact, on codes, with complete requests

The codes are those of node 30.4: labels, kinds and times of the cuts, and the stages of the rays. A complete ray has seen the
points at the times which some stage reaches. `precontact_iff`: the condition `precontact` on the code.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N30_5FinCod
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_4Fin N30_4FinCod

variable {n m : ℕ} {Ω : Type} {d : Survey n} {r : SurveyRun d m Ω} {x : Ω}

/-- What is used of almost every sample. -/
structure Rl (r : SurveyRun d m Ω) (x : Ω) : Prop where
  rg : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)
  fits : d.cutsFit (r.γ x) (r.s x)
  seeds : ∀ i, d.z i ∈ points d.b.U

theorem ae_rl [MeasurableSpace Ω] {P : Measure Ω} (hs : d.samples P r.h r.γ)
    (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) : ∀ᵐ x ∂P, Rl r x := by
  filter_upwards [(N30_2FinG.ae_rays hs).2, ae_valid ha] with x h1 h2
  exact ⟨h1, h2, fun i => (hs.2.2.2.2.2.2.1 i).1⟩

/-- The same rays without requests. -/
def noReq (r : SurveyRun d m Ω) : SurveyRun d 0 Ω := ⟨r.h, r.γ, fun _ j => j.elim0⟩

theorem Rl.reg (H : Rl r x) : Reg (noReq r) x := ⟨H.rg, fun j => j.elim0, fun j => j.elim0, H.seeds⟩

theorem ok_iff' (H : Rl r x) (i : Fin n) (a : ℕ) (t : ℝ) :
    ok d.b.U d.z (cd r x) i a t ↔ t ≤ Ray.endTime (around d.b.U (d.z i)) (r.γ x i) a :=
  letI : MeasurableSpace Ω := ⊤
  ok_iff H.reg i a t

theorem live_iff' (H : Rl r x) (i : Fin n) (t : ℝ) :
    Ray.live (around d.b.U (d.z i)) (r.γ x i) t ↔ ∃ a, ok d.b.U d.z (cd r x) i a t :=
  exists_congr fun a => (ok_iff' H i a t).symm

/-- The points of a complete ray. -/
theorem mem_range {p : Seed} {U : Window} {z : ℂ} {g : Ray} (h : Rg p (around U z) g) {w : ℂ} :
    w ∈ Ray.rangeAt U z g ↔ w = z ∨ ∃ u b, u ≤ Ray.endTime (around U z) g b ∧ w = (g b).η u + z := by
  unfold Ray.rangeAt
  rw [mem_iUnion]
  constructor
  · rintro ⟨b, hb⟩
    rw [h.geometry_trace] at hb
    obtain ⟨y, rfl | ⟨u, hu, rfl⟩, rfl⟩ := hb
    · exact Or.inl (zero_add z)
    · exact Or.inr ⟨u, b, hu, rfl⟩
  · rintro (rfl | ⟨u, b, hb, rfl⟩)
    · exact ⟨0, by rw [h.geometry_trace]; exact ⟨0, mem_insert _ _, zero_add _⟩⟩
    · exact ⟨b, by rw [h.geometry_trace]; exact ⟨_, mem_insert_of_mem _ ⟨u, hb, rfl⟩, rfl⟩⟩

/-- At the time `y.1 ≤ q` the ray `i` is at a point seen by another ray, at its time `y.2` or at its seed. -/
def hit (U : Window) (z : Fin n → ℂ) (w : Cd n m) (i : Fin n) (q : ℝ) (y : ℝ × ℝ) : Prop :=
  y.1 ≤ q ∧ adv w i y.1 ∧ ∃ a, ok U z w i a y.1 ∧ ∃ j l, (w.1 j).1 = l ∧ l ≠ i ∧
    (w.2 i a y.1 + z i = z l ∨ ((w.1 j).2.1 = 1 ∧ y.2 ≤ (w.1 j).2.2 ∧
      ∃ b, ok U z w l b (w.1 j).2.2 ∧ w.2 i a y.1 + z i = w.2 l b y.2 + z l) ∨
      ((w.1 j).2.1 = 2 ∧ ∃ b, ok U z w l b y.2 ∧ w.2 i a y.1 + z i = w.2 l b y.2 + z l))

/-- What a request has seen, on codes. -/
theorem seen_iff (H : Rl r x) (j : Fin m) (w : ℂ) :
    w ∈ (r.s x j).seen d.b.U d.z (r.γ x) ↔ w = d.z (r.s x j).label ∨ ∃ u,
      ((kind (r.s x j).atCut = 1 ∧ u ≤ N30_2Meas.tcv (r.s x j).atCut ∧
        ∃ b, ok d.b.U d.z (cd r x) (r.s x j).label b (N30_2Meas.tcv (r.s x j).atCut) ∧
          w = (cd r x).2 (r.s x j).label b u + d.z (r.s x j).label) ∨
      (kind (r.s x j).atCut = 2 ∧ ∃ b, ok d.b.U d.z (cd r x) (r.s x j).label b u ∧
          w = (cd r x).2 (r.s x j).label b u + d.z (r.s x j).label)) := by
  have hf := H.fits j
  simp only [ok_iff' H]
  have e : ∀ b (u : ℝ), (cd r x).2 (r.s x j).label b u = (r.γ x (r.s x j).label b).η u := fun b =>
    cη_apply ((H.rg _).adm b).good
  simp only [e]
  unfold Request.seen
  generalize hc : (r.s x j).atCut = c at hf
  cases c with
  | seed => simp [RayCut.pointsSeen, kind]
  | full =>
    refine (mem_range (H.rg _)).trans ?_
    simp [kind]
  | cut t =>
    refine (mem_front (H.rg _) hf).trans ?_
    simp [kind, N30_2Meas.tcv]

/-- **The state before contact, on codes.** -/
theorem precontact_iff (H : Rl r x) (i : Fin n) (q : ℝ) :
    r.precontact x i q ↔ (∃ a, ok d.b.U d.z (cd r x) i a q) ∧ adv (cd r x) i q ∧
      ¬∃ y, hit d.b.U d.z (cd r x) i q y := by
  unfold SurveyRun.precontact
  rw [live_iff' H, adv_iff]
  refine and_congr_right fun hl => and_congr_right fun ha => ?_
  have hl' := (live_iff' H i q).2 hl
  have e : ∀ b (u : ℝ), (cd r x).2 i b u = (r.γ x i b).η u := fun b => cη_apply ((H.rg _).adm b).good
  have hpos : ∀ v ≤ q, ∀ a, ok d.b.U d.z (cd r x) i a v → r.position x i v = (cd r x).2 i a v + d.z i :=
    fun v hv a h => by
      rw [e]
      exact congrArg (· + d.z i) (clock_eq (H.rg i) le_rfl (hl'.imp fun _ => hv.trans) ((ok_iff' H i a v).1 h))
  constructor
  · rintro h ⟨⟨v, u⟩, hv, h1, a, h2, j, l, rfl, h4, h5⟩
    refine h v hv ((adv_iff r x i v).2 h1) (mem_iUnion₂.2 ⟨j, h4, (seen_iff H j _).2 ?_⟩)
    rw [hpos v hv a h2]
    exact h5.imp id fun h6 => ⟨u, h6⟩
  · intro h v hv h1 h2
    obtain ⟨j, h3, h4⟩ := mem_iUnion₂.1 h2
    obtain ⟨a, h5⟩ := (live_iff' H i v).1 (hl'.imp fun _ => hv.trans)
    rw [hpos v hv a h5] at h4
    rcases (seen_iff H j _).1 h4 with h6 | ⟨u, h6⟩
    · exact h ⟨(v, 0), hv, (adv_iff r x i v).1 h1, a, h5, j, _, rfl, h3, Or.inl h6⟩
    · exact h ⟨(v, u), hv, (adv_iff r x i v).1 h1, a, h5, j, _, rfl, h3, Or.inr h6⟩

end IGBlueprint.Lib.N30_5FinCod
