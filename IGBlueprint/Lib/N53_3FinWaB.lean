import IGBlueprint.Lib.N53_3FinWaA
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N40_3FinWall

/-!
# Node 53.3: the heights of a conic line at each of its visits

`ae_seat`: for almost every conic field the origin line of an angle has the flow line heights at every time, on the sheet of every label. Below the
threshold the helpers of 28.2 are used, above it each visit is fresh.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Wa

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N66_1Fin (Seat fresh_sheet)

variable {p : Seed} {Φ : WPField p.r → PlaneRay} {S : PlaneField → Ray} {α : ℝ}

/-- What is said about one line. -/
def SeatAt (p : Seed) (α : ℝ) (γ : Ray) (H : PlaneField) : Prop := ∀ L : Lab, L.ok ⊤ → ∀ (m : ℤ) (s : ℝ),
  L.sh.marked ⊤ γ s m → (Passage.fromRay ⊤ 0 γ p α m).pos s ∈ points L.win →
    Seat p.q (L.sh.field L.win p H) (Passage.fromRay ⊤ 0 γ p α m) s

theorem fine_smp (hp : p.good) (hk : p.q < 4) (hS : Smp p Φ α S) : ∀ᵐ H ∂plaw p, Fine (around ⊤ 0) (S H) := by
  have := isProb_plaw hp
  exact ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hk (fits_conic hp) hS.sample

theorem live_smp (hp : p.good) (hk : p.q < 4) (hΦ : PlaneVersion p Φ) (hS : Smp p Φ α S) :
    ∀ᵐ H ∂plaw p, ∀ s, s ∈ N25_6Fin.Alive (around ⊤ 0) (S H) := by
  filter_upwards [hS.seq, ae_con hp hk hΦ α] with h ⟨j, hj⟩ hn s
  rw [hj, hn.alive]; trivial

theorem seat_below (hp : p.good) (hk : flowing p.q) (hΦ : PlaneVersion p Φ) (hS : Smp p Φ α S) (hav : p.ρ < avoid p.q) :
    ∀ᵐ H ∂plaw p, SeatAt p α (S H) H := by
  have hprob := isProb_plaw hp
  have hX : Measurable fun h : PlaneField => (h, S h) := measurable_id.prodMk hS.meas
  set P := (plaw p).map fun h : PlaneField => (h, S h) with hP
  have hPp : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hprob
  have hfst : P.map Prod.fst = plaw p := by
    rw [hP, Measure.map_map measurable_fst hX]; exact Measure.map_id
  have hgr : ∀ᵐ y ∂P, y.2 = S y.1 := by
    refine ae_graph hS.meas ?_
    filter_upwards [hS.seq, ae_con hp hk.2 hΦ α] with h ⟨j, hj⟩ hn n
    rw [hj]; exact hn.good_seq j n
  have hs1 := raySample_comp (J := P) (X := Prod.fst) measurable_fst hfst hS.sample
  have hs2 : RaySample (.plane p.r) p P 0 α Prod.fst Prod.snd := by
    obtain ⟨h1, -, h3⟩ := hs1
    refine ⟨h1, measurable_snd.aemeasurable, ?_⟩
    simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true] at h3 ⊢
    obtain ⟨e, he, hal⟩ := h3
    refine ⟨e, he, ?_⟩
    filter_upwards [hal, hgr] with y ⟨i, y1, y2⟩ y3
    exact ⟨i, y1, y3.trans y2⟩
  have h1 := (N28_2Proof.n28_2 p hp hk.2 hav).1 (.plane p.r) (fits_conic hp) P α hPp hfst hs2 rs rs_denseList (seatTest p.q) (typical_seat hk)
  filter_upwards [ae_of_ae_map hX.aemeasurable h1, fine_smp hp hk.2 hS, live_smp hp hk.2 hΦ hS] with H x1 x2 x3 L hL m s hm hx
  exact seat_of_helper hk x2 (x1 s (x3 s) m) hL hm hx

theorem seat_above (hp : p.good) (hk : flowing p.q) (hΦ : PlaneVersion p Φ) (hS : Smp p Φ α S) (hav : avoid p.q ≤ p.ρ) :
    ∀ᵐ H ∂plaw p, SeatAt p α (S H) H := by
  have hprob := isProb_plaw hp
  have h1 : ∀ L : Lab, ∀ᵐ H ∂plaw p, L.ok ⊤ → ∀ (m : ℤ) (s : ℝ), let A := Passage.fromRay ⊤ 0 (S H) p α m
      A.fresh s → A.pos s ∈ points L.win → L.sh.marked ⊤ (S H) s m → Seat p.q (L.sh.field L.win p H) A s := fun L => by
    by_cases hL : L.ok ⊤
    swap
    · exact ae_of_all _ fun _ h => absurd h hL
    exact (fresh_sheet hk hprob (b := .plane p.r) (l := L.sh) (h := id) (γ := S)
      ⟨hp, rfl, fits_conic hp, ⟨aemeasurable_id, Measure.map_id⟩, hS.sample, le_top, hL.over⟩).mono fun H h _ => h
  filter_upwards [ae_all_iff.2 h1, fine_smp hp hk.2 hS, live_smp hp hk.2 hΦ hS, hS.seq, ae_con hp hk.2 hΦ α, ae_con_inj hp hk.2 hΦ hav α]
    with H x1 x2 x3 ⟨i, hi⟩ hn hinj L hL m s hm hx
  refine x1 L hL m s ?_ hx hm
  rw [hi]
  refine hn.fresh_iff.2 (fr_of_ridge (hn.ridge 0) (hn.ne_seed s) fun r hr h => hr.ne (hinj ?_))
  simpa [pos] using h

theorem ae_seat (hp : p.good) (hk : flowing p.q) (hΦ : PlaneVersion p Φ) (hS : Smp p Φ α S) : ∀ᵐ H ∂plaw p, SeatAt p α (S H) H :=
  (lt_or_ge p.ρ (avoid p.q)).elim (seat_below hp hk hΦ hS) (seat_above hp hk hΦ hS)

end IGBlueprint.Lib.N53_3Fin.Wa
